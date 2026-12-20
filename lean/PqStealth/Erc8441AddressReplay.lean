import PqStealth.Erc8441VectorReplay

/-! Published V3-13 Ethereum address and EIP-55 checksum replay. -/

namespace PqStealth.Erc8441.VectorReplay

open PqStealth.Crypto.Keccak


/-- V3-13 derives the exact twenty-byte address and EIP-55 rendering from its supplied point. -/
theorem v313_full_address :
    let point := hexBA "04f9a19084947b2e9d7ff76e2fe04657f7add01b6816cf5cf904064459e2d677dfb51f7b778392cdab010c0343e28b4f4cb7eb5d2f58e69f2ec254ae4ae26e8262"
    addressFromUncompressed point = some (hexBA "ab406ee684c8c7c1df9bc48f1704a1de3cc0b5b7") ∧
      (addressFromUncompressed point).map eip55 = some "0xAB406EE684c8C7c1df9BC48f1704A1de3CC0B5b7" := by
  native_decide

end PqStealth.Erc8441.VectorReplay
