import PqStealth.Erc8441HashReplay
import PqStealth.Erc8441MLKEMValidationReplay

/-! Replay-only FIPS 203 primitives using the pure-Lean FIPS 202 sponge. -/

namespace PqStealth.Erc8441.VectorReplay.KEMHash

open MLKEM MLKEM.Concrete PqStealth.Crypto.Keccak

/-- Extend the SHAKE128 stream until rejection sampling yields 256 coefficients. -/
partial def sampleBytes (state : Array UInt64) (stream : ByteArray) : ByteArray :=
  if (rejectionSample stream).size ≥ 256 then stream
  else sampleBytes (f1600 state) (stream ++ Hash.squeeze state 168 168)

/-- FIPS 203 SampleNTT with an unbounded SHAKE128 stream. -/
def sampleNTT (rho : Seed32) (j i : Nat) : Tq :=
  let input := (vectorToByteArray rho).push j.toUInt8 |>.push i.toUInt8
  let stream := sampleBytes (absorb input 168 0x1f) ByteArray.empty
  rejectionSampleForTest stream

/-- FIPS 203 PRF followed by the pinned pure-Lean centered binomial sampler. -/
def prfCBD (eta : Nat) (seed : Seed32) (counter : Nat) : Rq :=
  samplePolyCBD eta (Hash.shake256 ((vectorToByteArray seed).push counter.toUInt8) (64 * eta))

/-- SHA3-512 split into the two 32-byte outputs used by ML-KEM. -/
def hashG (input : ByteArray) : Seed32 × Seed32 :=
  let digest := Hash.sha3_512 input
  (byteArrayToVector digest 0 32, byteArrayToVector digest 32 32)

/-- FFI-free primitive bundle used only by the scanner replay. -/
def primitives : Primitives mlkem1024 mlkem1024Encoding where
  gKeygen := fun d => hashG ((vectorToByteArray d).push mlkem1024.k.toUInt8)
  sampleNTT := fun rho j i => sampleNTT rho j.val i.val
  prfEta1 := prfCBD mlkem1024.eta1
  prfEta2 := prfCBD mlkem1024.eta2
  gEncaps := fun m h => hashG (vectorToByteArray m ++ vectorToByteArray h)
  hEncapsulationKey := fun t rho =>
    byteArrayToVector (sha3_256 ((show ByteArray from t) ++ vectorToByteArray rho)) 0 32
  jReject := fun z u v =>
    byteArrayToVector (Hash.shake256 (vectorToByteArray z ++
      (show ByteArray from u) ++ (show ByteArray from v)) 32) 0 32

end PqStealth.Erc8441.VectorReplay.KEMHash
