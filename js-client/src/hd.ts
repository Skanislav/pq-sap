/**
 * Hierarchical (BIP-39 rooted) derivation of the recipient seed triplet —
 * mirrors `python/pq_stealth/hd.py` byte for byte.
 *
 * Today a recipient identity is three independent 32-byte seeds: `zeta`
 * (ML-DSA key expansion), `kemD` and `kemZ` (ML-KEM keygen), see
 * `deriveMetaAddress` in `keygen.ts` / `deriveClassicalKeys` in `classical.ts`.
 * This module replaces the *draw* with a *path*: one BIP-39 mnemonic roots a
 * tree, and every identity is `deriveRecipientSeeds(root, 'm/5564h/0h/0h')`.
 *
 * Nothing downstream moves: the seeds are still 32 bytes each, still feed the
 * same keygen, and the meta-address is byte-identical to a hand-supplied
 * triplet.
 *
 * ```
 * bip39Seed  = PBKDF2-HMAC-SHA512(NFKD(mnemonic), 'mnemonic'||NFKD(pass), 2048, 64)
 * root       = HKDF-SHA256(ikm=bip39Seed, salt='pq-stealth/hd/v0', info='root', 32)
 * node(path) = HKDF-SHA256(ikm=node(parent), salt='pq-stealth/hd/v0/segment',
 *                          info=ascii('<index>h'), 32)          // per segment
 * secret(role) = HKDF-SHA256(ikm=node, salt='pq-stealth/hd/v0/role',
 *                            info=roleLabel, 32)
 * ```
 *
 * Each segment hashes only its own index, so derivation is composable:
 * `deriveNode(deriveNode(root, p), q) === deriveNode(root, p + q)`. A subtree
 * node (`m/5564h/0h`) reproduces every identity below itself and nothing
 * outside it — including every `spend/*` role, so a node is a spending
 * delegation. A scan-only device gets the per-identity `view/kem-d` and
 * `view/kem-z` secrets, never a node.
 *
 * Every index carries the hardened marker because no public derivation exists
 * for ML-KEM/ML-DSA keys — a non-hardened spelling would be a lie.
 */

import { hkdf } from '@noble/hashes/hkdf.js';
import { sha256, sha512 } from '@noble/hashes/sha2.js';
import { pbkdf2 } from '@noble/hashes/pbkdf2.js';

import { WORDLIST } from './bip39-wordlist.ts';

// ---------------------------------------------------------------------------
// BIP-39 (English wordlist, generated from python/pq_stealth/data)
// ---------------------------------------------------------------------------

const WORD_INDEX = new Map(WORDLIST.map((w, i) => [w, i]));

const VALID_ENTROPY_BYTES = [16, 20, 24, 28, 32] as const;
const PBKDF2_ITERATIONS = 2048;

/** BIP-39 normalizes both inputs to NFKD; one encoder is reused per call site. */
const TEXT = new TextEncoder();

function concat(...parts: Uint8Array[]): Uint8Array {
  const out = new Uint8Array(parts.reduce((n, p) => n + p.length, 0));
  let off = 0;
  for (const p of parts) {
    out.set(p, off);
    off += p.length;
  }
  return out;
}

/** BIP-39 encode: entropy -> space-separated mnemonic. */
export function entropyToMnemonic(entropy: Uint8Array): string {
  if (!VALID_ENTROPY_BYTES.includes(entropy.length as (typeof VALID_ENTROPY_BYTES)[number])) {
    throw new Error(`entropy must be 16, 20, 24, 28 or 32 bytes, got ${entropy.length}`);
  }
  const checksumBits = (entropy.length * 8) / 32;
  const checksum = sha256(entropy)[0]! >> (8 - checksumBits);
  const bits = (bytesToBigInt(entropy) << BigInt(checksumBits)) | BigInt(checksum);
  const wordCount = (entropy.length * 8 + checksumBits) / 11;
  const words: string[] = [];
  for (let i = 0; i < wordCount; i++) {
    const shift = BigInt(11 * (wordCount - 1 - i));
    words.push(WORDLIST[Number((bits >> shift) & 0x7ffn)]!);
  }
  return words.join(' ');
}

/** BIP-39 decode, verifying the checksum. Throws on any malformed phrase. */
export function mnemonicToEntropy(mnemonic: string): Uint8Array {
  const words = mnemonic
    .normalize('NFKD')
    .split(/\s+/)
    .filter((w) => w.length > 0);
  if (![12, 15, 18, 21, 24].includes(words.length)) {
    throw new Error(`mnemonic must be 12/15/18/21/24 words, got ${words.length}`);
  }
  let bits = 0n;
  for (const w of words) {
    const index = WORD_INDEX.get(w);
    if (index === undefined) throw new Error(`word ${JSON.stringify(w)} is not in the BIP-39 wordlist`);
    bits = (bits << 11n) | BigInt(index);
  }
  const totalBits = words.length * 11;
  const checksumBits = Math.floor(totalBits / 33);
  const entropyBits = totalBits - checksumBits;
  const entropy = bigIntToBytes(bits >> BigInt(checksumBits), entropyBits / 8);
  const expected = sha256(entropy)[0]! >> (8 - checksumBits);
  if (Number(bits & ((1n << BigInt(checksumBits)) - 1n)) !== expected) {
    throw new Error('mnemonic checksum does not match');
  }
  return entropy;
}

/**
 * BIP-39 seed derivation: 64 bytes, PBKDF2-HMAC-SHA512, 2048 rounds.
 *
 * The passphrase is an optional second factor and NOT a strong one — with
 * 2048 rounds an attacker holding the words guesses it cheaply. It protects a
 * lost paper backup, it is not a security boundary.
 */
export function mnemonicToSeed(mnemonic: string, passphrase = ''): Uint8Array {
  mnemonicToEntropy(mnemonic); // reject invalid phrases before deriving
  // Hash the canonical single-space phrase: the decoder accepts any whitespace,
  // so hashing the raw string would turn a stray double space or trailing
  // newline into a different, silently valid identity.
  const password = mnemonic
    .normalize('NFKD')
    .split(/\s+/)
    .filter((w) => w.length > 0)
    .join(' ');
  const salt = `mnemonic${passphrase.normalize('NFKD')}`;
  return pbkdf2(sha512, TEXT.encode(password), TEXT.encode(salt), {
    c: PBKDF2_ITERATIONS,
    dkLen: 64,
  });
}

// ---------------------------------------------------------------------------
// HKDF-SHA256 tree
// ---------------------------------------------------------------------------

const ROOT_SALT = TEXT.encode('pq-stealth/hd/v0');
const ROOT_INFO = TEXT.encode('root');
const SEGMENT_SALT = TEXT.encode('pq-stealth/hd/v0/segment');
const ROLE_SALT = TEXT.encode('pq-stealth/hd/v0/role');

/** ERC-5564 — the scheme's coin type in this tree. */
export const COIN_TYPE = 5564 as const;

export const SEGMENT_BYTES = 32;
export const ROOT_BYTES = 32;

/** Spending seeds; the scheme name is in the label because ML-DSA-44 and
 *  ML-DSA-65 expand the same seed into different keys. */
export const SPEND_ROLE_ML_DSA_65 = 'spend/ml-dsa-65';
export const SPEND_ROLE_ML_DSA_44 = 'spend/ml-dsa-44';
export const SPEND_ROLE_SECP256K1 = 'spend/secp256k1';

/** Viewing (ML-KEM) seeds, shared by every spending profile. */
export const VIEW_ROLE_KEM_D = 'view/kem-d';
export const VIEW_ROLE_KEM_Z = 'view/kem-z';

export const DEFAULT_PATH = `m/${COIN_TYPE}h/0h/0h`;

/** Role labels are hashed into the derivation — their spelling is a
 *  compatibility surface: lowercase ASCII, one slash, no whitespace. */
const ROLE_RE = /^[a-z0-9][a-z0-9-]*\/[a-z0-9][a-z0-9-]*$/;

const PATH_RE = /^m(?:\/(?:0|[1-9][0-9]{0,9})h)+$/;

function bytesToBigInt(b: Uint8Array): bigint {
  let v = 0n;
  for (const x of b) v = (v << 8n) | BigInt(x);
  return v;
}

function bigIntToBytes(v: bigint, length: number): Uint8Array {
  const out = new Uint8Array(length);
  let value = v;
  for (let i = length - 1; i >= 0; i--) {
    out[i] = Number(value & 0xffn);
    value >>= 8n;
  }
  return out;
}

/** Parse `m/5564h/0h/0h` into its indices. Every segment MUST be hardened:
 *  no public derivation exists, so the marker carries no information and
 *  accepting both spellings would only let two paths collide on one key. */
export function parsePath(path: string): readonly number[] {
  if (typeof path !== 'string' || !PATH_RE.test(path)) {
    throw new Error(`invalid derivation path ${JSON.stringify(path)}: expected m/<index>h/<index>h/...`);
  }
  const indices = path
    .split('/')
    .slice(1)
    .map((seg) => Number.parseInt(seg.slice(0, -1), 10));
  for (const [i, index] of indices.entries()) {
    if (index > 0xffffffff) {
      throw new Error(`segment ${i} of ${JSON.stringify(path)} exceeds u32`);
    }
  }
  return indices;
}

export function formatPath(indices: readonly number[]): string {
  if (indices.length === 0) throw new Error('a derivation path needs at least one segment');
  return `m${indices.map((i) => `/${i}h`).join('')}`;
}

/** Tree root from a 64-byte BIP-39 seed (or any 32..64-byte secret) — the
 *  entry point for a caller that already holds key material. */
export function rootFromSeed(seed: Uint8Array): Uint8Array {
  if (seed.length < 32) throw new Error('seed must be at least 32 bytes');
  return hkdf(sha256, seed, ROOT_SALT, ROOT_INFO, ROOT_BYTES);
}

export function rootFromMnemonic(mnemonic: string, passphrase = ''): Uint8Array {
  return rootFromSeed(mnemonicToSeed(mnemonic, passphrase));
}

/** Walk the tree to `path` and return that node's 32-byte secret. */
export function deriveNode(root: Uint8Array, path: string): Uint8Array {
  if (root.length !== ROOT_BYTES) throw new Error(`root must be ${ROOT_BYTES} bytes, got ${root.length}`);
  let node = root;
  for (const index of parsePath(path)) {
    node = hkdf(sha256, node, SEGMENT_SALT, TEXT.encode(`${index}h`), SEGMENT_BYTES);
  }
  return node;
}

/** Derive one 32-byte secret for `role` from a node secret. */
export function deriveRoleSecret(node: Uint8Array, role: string): Uint8Array {
  if (node.length !== SEGMENT_BYTES) throw new Error(`node must be ${SEGMENT_BYTES} bytes, got ${node.length}`);
  if (typeof role !== 'string' || !ROLE_RE.test(role)) {
    throw new Error(`unknown role ${JSON.stringify(role)}: expected '<group>/<name>'`);
  }
  return hkdf(sha256, node, ROLE_SALT, TEXT.encode(role), SEGMENT_BYTES);
}

// ---------------------------------------------------------------------------
// Triplets
// ---------------------------------------------------------------------------

/** Mirrors `RecipientSeeds` in keygen.ts and `RecipientSeeds` in hd.py. */
export interface DerivedRecipientSeeds {
  zeta: Uint8Array;
  kemD: Uint8Array;
  kemZ: Uint8Array;
}

/** Mirrors `ClassicalSeeds` in classical.ts and hd.py. */
export interface DerivedClassicalSeeds {
  spendSeed: Uint8Array;
  kemD: Uint8Array;
  kemZ: Uint8Array;
}

/** Derive the (spend, view-d, view-z) triplet for one identity. */
export function deriveRecipientSeeds(
  root: Uint8Array,
  path: string = DEFAULT_PATH,
  spendRole: string = SPEND_ROLE_ML_DSA_65,
): DerivedRecipientSeeds {
  const node = deriveNode(root, path);
  return {
    zeta: deriveRoleSecret(node, spendRole),
    kemD: deriveRoleSecret(node, VIEW_ROLE_KEM_D),
    kemZ: deriveRoleSecret(node, VIEW_ROLE_KEM_Z),
  };
}

const SECP256K1_N = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141n;

/**
 * A secp256k1 spending secret in `[1, n-1]` for the classical hybrid.
 *
 * Derived with a rejection counter (`info = label || be32(counter)`) so the
 * value stays a pure function of the node; no state is stored and no other
 * role's bytes are consumed. Retry probability ~2^-128 per attempt.
 */
export function deriveSecp256k1Secret(
  node: Uint8Array,
  label: string = SPEND_ROLE_SECP256K1,
): Uint8Array {
  if (node.length !== SEGMENT_BYTES) throw new Error(`node must be ${SEGMENT_BYTES} bytes, got ${node.length}`);
  if (typeof label !== 'string' || !ROLE_RE.test(label)) {
    throw new Error(`unknown role ${JSON.stringify(label)}: expected '<group>/<name>'`);
  }
  const labelBytes = TEXT.encode(label);
  for (let counter = 0; counter <= 0xffffffff; counter++) {
    const info = concat(labelBytes, bigIntToBytes(BigInt(counter), 4));
    const candidate = hkdf(sha256, node, ROLE_SALT, info, SEGMENT_BYTES);
    const value = bytesToBigInt(candidate);
    if (value >= 1n && value < SECP256K1_N) return candidate;
  }
  throw new Error('secp256k1 rejection sampling exhausted its counter space');
}

export function deriveClassicalSeeds(
  root: Uint8Array,
  path: string = DEFAULT_PATH,
): DerivedClassicalSeeds {
  const node = deriveNode(root, path);
  return {
    spendSeed: deriveSecp256k1Secret(node),
    kemD: deriveRoleSecret(node, VIEW_ROLE_KEM_D),
    kemZ: deriveRoleSecret(node, VIEW_ROLE_KEM_Z),
  };
}

/** Fresh mnemonic from `crypto.getRandomValues`. 256 bits -> 24 words by
 *  default; 128 bits (12 words) is the BIP-39 floor and below ML-DSA-65's
 *  security level, so it is a deliberate downgrade. */
export function generateMnemonic(strengthBits: 128 | 160 | 192 | 224 | 256 = 256): string {
  return entropyToMnemonic(crypto.getRandomValues(new Uint8Array(strengthBits / 8)));
}
