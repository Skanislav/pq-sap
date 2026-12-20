import PqStealth.Erc8441ReplayBytes

/-! FIPS 202 hashes for executable replay only. These computations are not security proofs. -/

namespace PqStealth.Erc8441.VectorReplay.Hash

open PqStealth.Crypto.Keccak

/-- Squeeze an arbitrary number of bytes, permuting between rate-sized blocks. -/
def squeeze (initial : Array UInt64) (rate len : Nat) : ByteArray := Id.run do
  let mut state := initial
  let mut result := ByteArray.emptyWithCapacity len
  for block in [0:(len + rate - 1) / rate] do
    if block > 0 then state := f1600 state
    let count := min rate (len - block * rate)
    for i in [0:count] do
      result := result.push (((state[i / 8]! >>> ((i % 8) * 8).toUInt64) &&& 0xff).toUInt8)
  return result

/-- SHA3-512, with the FIPS 202 SHA-3 domain suffix. -/
def sha3_512 (input : ByteArray) : ByteArray :=
  squeeze (absorb input 72 0x06) 72 64

/-- SHAKE128 with the FIPS 202 extendable-output domain suffix. -/
def shake128 (input : ByteArray) (len : Nat) : ByteArray :=
  squeeze (absorb input 168 0x1f) 168 len

/-- SHAKE256 with the FIPS 202 extendable-output domain suffix. -/
def shake256 (input : ByteArray) (len : Nat) : ByteArray :=
  squeeze (absorb input 136 0x1f) 136 len

/-- Empty-input FIPS 202 known answers, including output beyond one SHAKE block.
Expected bytes were independently obtained using OpenSSL's SHA-3 and SHAKE implementations. -/
theorem empty_known_answers :
    sha3_512 ByteArray.empty = hexBA "a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a615b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26" ∧
    shake128 ByteArray.empty 200 = hexBA "7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef263cb1eea988004b93103cfb0aeefd2a686e01fa4a58e8a3639ca8a1e3f9ae57e235b8cc873c23dc62b8d260169afa2f75ab916a58d974918835d25e6a435085b2badfd6dfaac359a5efbb7bcc4b59d538df9a04302e10c8bc1cbf1a0b3a5120ea17cda7cfad765f5623474d368ccca8af0007cd9f5e4c849f167a580b14aabdefaee7eef47cb0fca9767be1fda69419dfb927e9df07348b196691abaeb580b32def58538b8d23f877" ∧
    shake256 ByteArray.empty 200 = hexBA "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762fd75dc4ddd8c0f200cb05019d67b592f6fc821c49479ab48640292eacb3b7c4be141e96616fb13957692cc7edd0b45ae3dc07223c8e92937bef84bc0eab862853349ec75546f58fb7c2775c38462c5010d846c185c15111e595522a6bcd16cf86f3d122109e3b1fdd943b6aec468a2d621a7c06c6a957c62b54dafc3be87567d677231395f6147293b68ceab7a9e0c58d864e8efde4e1b9a46cbe854713672f5caaae314ed9083dab" := by
  native_decide

/-- Known answers for multiblock absorption and one-byte padding at each rate. -/
theorem absorption_known_answers :
    let zeros := fun n => ByteArray.mk (Array.replicate n 0)
    sha3_512 (zeros 200) = hexBA
      "fee1198b89e041af5a26a217e4217a66c628c78d11c1fbb482b3643153f3cf0c04ae421c7e530e19584a494c1f3bd4713ca169a98b937ddf0b9d4d09fadecde9" ∧
    shake128 (zeros 200) 32 =
      hexBA "1db48e2950be60092775d6d225e12af8d892486160f26c5c8d1815d9fb81e40a" ∧
    shake256 (zeros 200) 32 =
      hexBA "f5b4aefe08723672c27a362592cde8d257953de0fcfc254f2a35c97e71cd4b35" ∧
    sha3_512 (zeros 71) = hexBA
      "cd87417194c917561a59c7f2eb4b95145971e32e8e4ef3b23b0f190bfd29e3692cc7975275750a27df95d5c6a99b7a341e1b8a38a750a51aca5b77bae41fbbfc" ∧
    shake128 (zeros 167) 32 =
      hexBA "959c3093774a513e807a36f3b23e508c10a5d78cc387266b5676ccbfbacc244f" ∧
    shake256 (zeros 135) 32 =
      hexBA "4a6c0970c326babfaeef17f91988d1b4c5e95ed584c21b55b9f92e0d3671ddf9" := by
  native_decide

end PqStealth.Erc8441.VectorReplay.Hash
