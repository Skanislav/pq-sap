/**
 * Conformance: replay python/vectors/v0/hd_vectors.json through the TS
 * hierarchical-derivation mirror. The Python reference owns the tree; this
 * port must agree on every byte, including the subtree-delegation property.
 */

import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';

import {
  DEFAULT_PATH,
  SPEND_ROLE_ML_DSA_44,
  deriveClassicalSeeds,
  deriveNode,
  deriveRecipientSeeds,
  deriveRoleSecret,
  deriveSecp256k1Secret,
  entropyToMnemonic,
  formatPath,
  generateMnemonic,
  mnemonicToEntropy,
  mnemonicToSeed,
  parsePath,
  rootFromMnemonic,
  rootFromSeed,
} from '../src/hd.ts';
import { WORDLIST } from '../src/bip39-wordlist.ts';

const VECTORS_PATH = fileURLToPath(
  new URL('../../python/vectors/v0/hd_vectors.json', import.meta.url),
);

interface Triplet { zeta: string; kem_d: string; kem_z: string }
interface Bip39Case {
  entropy: string; mnemonic: string; words: number;
  seed?: string; roundtrip_entropy: string; encodes_back: string;
}
interface Tree {
  name: string; entropy: string; mnemonic: string; passphrase: string; path: string;
  bip39_seed: string; root: string; node: string;
  seeds: Triplet; seeds_ml_dsa_44: Triplet;
  roles: Record<string, string>;
  classical: { spend_seed: string };
}
interface Subtree {
  mnemonic: string; root: string; node_path: string; node: string;
  under: Record<string, Triplet>;
  under_from_node: Record<string, Triplet>;
}
interface Doc {
  tree: { coin_type: number; default_path: string };
  roles: Record<string, string>;
  bip39: Bip39Case[];
  trees: Tree[];
  subtrees: Subtree[];
}

const doc = JSON.parse(readFileSync(VECTORS_PATH, 'utf8')) as Doc;

const hex = (b: Uint8Array): string =>
  `0x${Array.from(b, (x) => x.toString(16).padStart(2, '0')).join('')}`;
const unhex = (s: string): Uint8Array =>
  new Uint8Array(Buffer.from(s.startsWith('0x') ? s.slice(2) : s, 'hex'));

test('the generated wordlist matches the BIP-39 list', () => {
  assert.equal(WORDLIST.length, 2048);
  assert.equal(WORDLIST[0], 'abandon');
  assert.equal(WORDLIST[2047], 'zoo');
  assert.equal(formatPath(parsePath(doc.tree.default_path)), doc.tree.default_path);
  assert.equal(doc.tree.coin_type, 5564);
});

test('BIP-39 reference vector (published seed) matches', () => {
  const c = doc.bip39[0]!;
  assert.equal(hex(mnemonicToSeed(c.mnemonic)), c.seed);
  assert.equal(hex(mnemonicToEntropy(c.mnemonic)), c.entropy);
  assert.equal(entropyToMnemonic(unhex(c.entropy)), c.mnemonic);
});

for (const c of doc.bip39) {
  test(`BIP-39 round-trip at ${c.words} words`, () => {
    const entropy = unhex(c.entropy);
    assert.equal(entropyToMnemonic(entropy), c.mnemonic);
    assert.equal(hex(mnemonicToEntropy(c.mnemonic)), c.entropy);
    assert.equal(c.mnemonic.split(' ').length, c.words);
  });
}

test('an invalid checksum is rejected, not silently normalized', () => {
  const words = doc.bip39[0]!.mnemonic.split(' ');
  words[words.length - 1] = 'abandon';
  assert.throws(() => mnemonicToEntropy(words.join(' ')), /checksum/);
  assert.throws(() => mnemonicToEntropy('abandon abandon'), /12\/15\/18\/21\/24/);
  assert.throws(() => mnemonicToEntropy('abandon '.repeat(11) + 'notaword'), /not in the BIP-39/);
  assert.throws(() => mnemonicToSeed('abandon '.repeat(13)), /12\/15\/18\/21\/24/);
});

for (const t of doc.trees) {
  test(`tree "${t.name}": root, node and triplets match Python`, () => {
    const root = rootFromMnemonic(t.mnemonic, t.passphrase);
    assert.equal(hex(root), t.root);
    assert.equal(hex(mnemonicToSeed(t.mnemonic, t.passphrase)), t.bip39_seed);
    assert.equal(hex(deriveNode(root, t.path)), t.node);

    const seeds = deriveRecipientSeeds(root, t.path);
    assert.equal(hex(seeds.zeta), t.seeds.zeta);
    assert.equal(hex(seeds.kemD), t.seeds.kem_d);
    assert.equal(hex(seeds.kemZ), t.seeds.kem_z);

    const mlDsa44 = deriveRecipientSeeds(root, t.path, SPEND_ROLE_ML_DSA_44);
    assert.equal(hex(mlDsa44.zeta), t.seeds_ml_dsa_44.zeta);
    assert.notEqual(hex(mlDsa44.zeta), hex(seeds.zeta));

    // the viewing seeds are shared across spending profiles
    assert.equal(hex(mlDsa44.kemD), t.seeds.kem_d);

    assert.equal(hex(deriveClassicalSeeds(root, t.path).spendSeed), t.classical.spend_seed);
  });
}

for (const s of doc.subtrees) {
  test(`subtree ${s.node_path}: a node reproduces everything below it`, () => {
    const root = rootFromMnemonic(s.mnemonic);
    const node = deriveNode(root, s.node_path);
    assert.equal(hex(node), s.node);
    assert.equal(s.root, hex(root));

    for (const [path, expected] of Object.entries(s.under)) {
      // from the root
      const fromRoot = deriveRecipientSeeds(root, path);
      assert.equal(hex(fromRoot.zeta), expected.zeta);

      // from the node alone — the delegation property
      const relative = `m${path.slice(s.node_path.length)}`;
      const fromNode = deriveRecipientSeeds(node, relative);
      assert.equal(hex(fromNode.zeta), expected.zeta);
      assert.equal(hex(fromNode.kemD), expected.kem_d);
      assert.equal(hex(fromNode.kemZ), expected.kem_z);
      assert.deepEqual(fromNode, fromRoot);
    }
  });
}

test('a subtree node does not open a sibling subtree', () => {
  const root = rootFromMnemonic(doc.bip39[0]!.mnemonic);
  const node = deriveNode(root, 'm/5564h/0h');
  const sibling = deriveNode(root, 'm/5564h/1h');
  // naming the sibling from `node` just descends further; it never reaches it
  const viaNode = deriveRecipientSeeds(node, 'm/5564h/1h/0h');
  const target = deriveRecipientSeeds(root, 'm/5564h/1h/0h');
  assert.notDeepEqual(viaNode, target);
  assert.notEqual(hex(deriveNode(node, 'm/1h')), hex(sibling));
});

test('roles are domain-separated and their spelling is validated', () => {
  const node = deriveNode(rootFromMnemonic(doc.bip39[0]!.mnemonic), DEFAULT_PATH);
  const labels = Object.values(doc.roles);
  const derived = labels.map((label) => hex(deriveRoleSecret(node, label)));
  assert.equal(new Set(derived).size, labels.length);

  for (const bad of ['spend', '/x', 'spend/', 'spend/a/b', 'spend/ML-DSA', 'SPEND/x']) {
    assert.throws(() => deriveRoleSecret(node, bad), /unknown role/);
  }
});

test('the secp256k1 spend seed is a valid scalar and is deterministic', () => {
  const root = rootFromMnemonic(doc.bip39[0]!.mnemonic);
  const node = deriveNode(root, DEFAULT_PATH);
  const secret = deriveSecp256k1Secret(node);
  const value = BigInt(hex(secret));
  const n = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141n;
  assert.ok(value >= 1n && value < n);
  assert.deepEqual(deriveSecp256k1Secret(node), secret);
  assert.deepEqual(deriveClassicalSeeds(root, DEFAULT_PATH).spendSeed, secret);
});

test('bad paths and wrong-size inputs are rejected', () => {
  for (const bad of ['', 'm', 'm/0', 'M/0h', 'm/0h/', 'm//0h', 'm/01h', 'm/4294967296h', '0h/1h']) {
    assert.throws(() => parsePath(bad), /derivation path|exceeds u32|u32/);
  }
  assert.deepEqual([...parsePath('m/5564h/0h/0h')], [5564, 0, 0]);
  assert.throws(() => formatPath([]), /at least one segment/);
  assert.throws(() => rootFromSeed(new Uint8Array(31)), /at least 32 bytes/);
  assert.throws(() => deriveNode(new Uint8Array(16), DEFAULT_PATH), /root must be 32 bytes/);
});

test('a fresh mnemonic is random and well formed', () => {
  const a = generateMnemonic();
  const b = generateMnemonic();
  assert.notEqual(a, b);
  assert.equal(a.split(' ').length, 24);
  assert.equal(mnemonicToEntropy(a).length, 32);
  assert.equal(generateMnemonic(128).split(' ').length, 12);
});

test('distinct paths and roots never collide', () => {
  const root = rootFromMnemonic(doc.bip39[0]!.mnemonic);
  const zetas = new Set(
    Array.from({ length: 8 }, (_, i) => hex(deriveRecipientSeeds(root, `m/5564h/0h/${i}h`).zeta)),
  );
  assert.equal(zetas.size, 8);
  const other = rootFromMnemonic(entropyToMnemonic(new Uint8Array(32)));
  assert.notDeepEqual(deriveRecipientSeeds(root, DEFAULT_PATH), deriveRecipientSeeds(other, DEFAULT_PATH));
});
