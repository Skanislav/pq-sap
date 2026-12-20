import PqStealth.Erc8441VectorReplay

/-! Published V3-13 Ethereum address and EIP-55 checksum replay. -/

namespace PqStealth.Erc8441.VectorReplay

open PqStealth.Crypto.Keccak


/-- V3-13 derives the exact twenty-byte address and EIP-55 rendering from its supplied point. -/
theorem v313_full_address :
    let point := hexBA "049941deafc792c5eb388cc67340915f641ab29bff4c4ca0858254d14035e613f58b23892ee88f15989458410af6a706ca87c1571f3e368160aab09ccbf809dee8"
    addressFromUncompressed point = some (hexBA "1c41f46a98415cd7d6db5d3dc110f658ab04ef22") ∧
      (addressFromUncompressed point).map eip55 = some "0x1c41F46a98415CD7d6dB5d3dc110F658AB04ef22" := by
  native_decide

end PqStealth.Erc8441.VectorReplay
