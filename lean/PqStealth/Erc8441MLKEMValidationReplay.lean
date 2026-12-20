import PqStealth.MLKEM
import PqStealth.Erc8441ReplayBytes

/-! Published ERC-8441 V3-19 ACVP ML-KEM-768 encapsulation-key canonicality replay.

This checks the full valid and invalid encapsulation-key fixtures against the pinned
ML-KEM key validator and gates a sender continuation. It does not execute encapsulation,
validate elliptic-curve points, or construct an announcement. The fixture proofs use
`native_decide` and thus depend on its per-theorem native evaluation axiom; they are not
kernel-only axiom guards.
-/
namespace PqStealth.Erc8441MLKEMValidationReplay
open MLKEM MLKEM.Concrete PqStealth.Erc8441.VectorReplay
open PqStealth.Crypto.Keccak

/-- V3-19 ACVP case 137, the full 1184-byte invalid ML-KEM encapsulation key. -/
def invalidEK : ByteArray := hexBA "026dbca9319a20dcbd8aa0ae721344710493091c20de43273a821043b0ca062a37af3a4dbe33b503d01375ba11f06a4f10c7a961746f68456b013449f3e416d0e63a40740a1123c5c1051ffdc8ac8bf9c5ea1246ca16a9f7fc1c8e750cd0c40f18584a473a0719591f1040c2d7db72add962ac278a96b4836c1b6f2c33b6acc30e4865487b1cb2ea609cef60cd7715715ecc1d0a541a7286962c26adbad87f216c5c6073c579153371a767172784f5eabae70773102b0728d422b1a8b51e09ac56f8a11f4b40f70b9d7e7380130c977563c6f50ba07641c3633363d102a11d3956cb363ecdfac9e82467715319de73bd82931803b09b9e52315f3b9e90d634e7b43a097b020f20613fe42ad941a88e7461d831cce093cdb88331e8283cc0e18be0c40f89523ebf09ad35c5c4c44708d4e028e6269bbd7721c8f5c2dfc5570f6cb9721b6d9bc303d7c525646539a809200bf3cc30f902eac04471fb79744cb82beacc31d97eec934caa13bd607717c811241e4379762464713630d4fcadc9e890a6a96450a786b5849108602951960ac9da84f10a97b04b66e7304cf234804edaab8c9355bf05af2c6346a694c87a90013779904e183d8cf7bda6950b58fa4a78195bcc7659bb040e6a642741b90e4e27292340a7224b2cd6d53f21311a497516030606eb206ee9625fb0db621ba10efc604f2f696d11e667efb24319193e16c45e317ba0e7120a0012cdd33a62356135f3e18af837ca868294e7a92f2670492c0996538360b375294e47313af78418aa262c96cc2986332f7107afd50c53443c97161858363bb821625ba209dd40aac3bc48f4c8069a2535040436f799421da205f5b729f31a7e1469883d07bac1b62a6cbc7811646b51134cf27b307fa3a61cf9cc0b6393c0859f91abc734ec9aa573375674134de65bfedb39f5e546cbf0cd98fc5c16b36408ec058a5142035abae46594bb2a5fb1bacfb648515b6672ad04a88239bcfe4c4dcab768ab9294cda37716e62fc08c4e0c1aba58565919e19b17b795f3a37a3475a499131fee57b7aaf8b7fae64207d4b2e32632e4632920278edb864d61d4b1e8c62a2bd42dc980475e1ccf9061c64b573bad7ba2f799c5a37054ef3586be94056a49712ce94743c3236937053974c9b8e274f6d7a0b0d427f565a37c9aacb0242e7c2c86d01630c8627373ea951325476c1a617a845749582e93c724b4c032b8106fe4f101d99baa5e4b9f3dfa8205279c2927834b6412b73c84e9f3a5e398aa5f0456de89a10f381d840c19ef92b4ffd96da90566c51ab5e8eb7adc5444a76b59a61cbfde1b889e744d1e389b90eb5bf1888e7c42accf28c5c34a63e0e36e64e99636b07ae6255f1bf980a887cd65f2467eab30071533f4d0b1f454811c3303176a9e8d4140f57b538d89b794d7c069050637f9a7ed6badb2a910064b21cdda813fd4cf2cdccdf58cbad33c3777a930eb9aa4a2bb1cd22c7b3ba17b6905a8fe96875de00c34757202581823250133915acc659559215e5490263975225f29ac8aca24cc6888a4d77927687a69344a57ac819e7780a7aba782ba0af0886826d20040b537719c87d99aa4b4601acfa7cfa61bba07ecc9c3a75ce3b01e0a163f1b8ed4d9ad2ae714111a25290cdd167d42f6f56b767583f78cac"

/-- V3-19 ACVP case 136, the full 1184-byte valid ML-KEM encapsulation key. -/
def validEK : ByteArray := hexBA "0616cac3a41e537c5b0ae0a6113215a0aa8d2b12855107232d532c4a494f0661c3ac0a417db950f0f38b47912eff36615f2311cb3438b825426ee20d2624759ae95d54155eb11cb41ac81ead028c1ebaa6297a208e9c0418f3954bc981e84080967145a67922764964bfa413c359c398f12889c0429477647b53be55268e40ea76fae5aa92720083ec7117c2b14d4a986d9948af818e67144148dcc85f5704c3924b6640365f5076efb1aeec692dd0c57ee2493df0cb3ac7341cad495b71553487a868d7e3a26eba81b93c1867840e7d6064d77b20f08303e3533466446bec697996b2ca973720e50a3b09daac1cd06d5b73077cd803181692abf80a8ffc415f5089ceab51bdd60375955fa46caf282b9e240b3faa998b5e84a9f5d935214c5de1a97bf45619cf632ed9ea0ed2e09c6151aa211aa381b57f1537b8802c41f3e5085a4a6d191386a6f6a6506105021c878c4803728228071c3b11e571db15cf709518c79286d835b462eb7ccbb00e420142dd44c7ceb201df83343ba28357b9313ffbc21523182c6443c2dab19f0903c14cc3816787a15c06076a8535536b15e44a00b8b76a0bb2597959c503b1b7753837c9a15a415636f1012404c61e2979f2e3b26cc8294de779bdfb3c985970f0d64343f0104061c23844b0b81b7f26c895587164a59469087b80f373a882002c8c73b901d61e529682abc86f87a33e6af985c0c43adfa0364f8290c2a923cf7b60d072af8c94495f439520eb81e4576485002415079ab705cb4c5b3f652b605f915daba81d71ec667b03c0a7f77f3c7ab188641f3a334c3e8030977bb52fd4c54f39baa4153e49c832f836940eb3caeae0bdae634241718671d43e57ca24cbe6081ed28fcb180a419297138a4e90a49269a502a940b3f2cb5efe1261f17b376f839805951413e3100c84c17a576f731c6ffdda02c69652ffa40e324804c916cf3d511905626a1ad4cf25b52cac5b0f919bbf19dc37431365f15c6b523540f81321f8a9c02109cafbc4b7e0c19fc89b9080aac952306f6632866efa5cb0d0c53c49921f5996516a7bd95149890a4fd7bb7382033dfd2b5b5d010d859cc79c9a68e41855744832ce2b5916f301b7a5a627e3858b9512cbe4afbd9049a229972520673efc9adbea700334725f7cc256fc0b74eaaf0cf1bad802bfd57a737b52748c009f46db4a74611da8f8a549d6baaec6ac51a14422c1834d199e30d210fde062402b7ed2a46de6a54075d1c15e8082a11cce4fe19289a85a309a371f620398e169c75b7e4405623a5901a7f94de7b1c240713688e36ed81c971bcb50a5e17b053b37a2d79e724cbbc2eb856fb66b997cc94d8b17c4a9729338022e1636e63ba7dd66ba288793ac72bf1ef36cb9439b19f9a2861340db711909eba6dd4c2219347cd68435c6b634101c4f52ca08dc3c939d509fc5382dd5512210609d51246f2d832dec00bdf4c1ad89b45333e14403ab5a2c51ccc353427eec746284b8acb963ac765290417e7cf9ce9849940d1189ad55a12e3c90de718f1fa0621f7389360b2f5b6923f841b0d58a9a5ca0cf8af4be7bb689e2039141fa7e67938630b55bd65c0630f1405e6c760d890ec64752dba36b23f483770ba563b368a916cfda68fda5d35991b632af5c8d8f2caca112f926b6"

/-- Decode components only after the caller has checked the exact byte length. -/
private def decodeKey (raw : ByteArray) : EncapsulationKey mlkem768 mlkem768Encoding :=
  { tHatEncoded := raw.extract 0 1152
    rho := byteArrayToVector raw 1152 32 }

/-- Check the exact EK width and the pinned canonicality check over all encoded coefficients. -/
def parseEK (raw : ByteArray) : Option (EncapsulationKey mlkem768 mlkem768Encoding) :=
  if raw.size = 1184 then
    let ek := decodeKey raw
    if encapsulationKeyCheck mlkem768Encoding ek then some ek else none
  else none

/-- Parse exactly 960 bytes of u followed by 128 bytes of v. -/
def parseCT (raw : ByteArray) : Option (Ciphertext mlkem768 mlkem768Encoding) :=
  if raw.size = 1088 then
    some { uEncoded := raw.extract 0 960, vEncoded := raw.extract 960 1088 }
  else none

/-- Parse a DK and check its embedded EK and SHA3-256 hash against the supplied EK.

This checks the serialized layout and hash, not that the secret polynomial was generated
with the EK. A producer must ensure that key relation; consumers must separately validate
ciphertext width with `parseCT`. The digest is the pure-Lean FIPS 202 implementation;
its agreement with the pinned opaque external SHA3 primitive is not proved here. -/
def parseDK (raw ekBytes : ByteArray) :
    Option (DecapsulationKey mlkem768 mlkem768Encoding) := do
  if raw.size != 2400 || raw.extract 1152 2336 != ekBytes ||
      raw.extract 2336 2368 != sha3_256 ekBytes then
    none
  else
    let ek ← parseEK ekBytes
    some { dkPKE := { sHatEncoded := raw.extract 0 1152 }
           ekPKE := ek
           ekHash := byteArrayToVector raw 2336 32
           z := byteArrayToVector raw 2368 32 }

/-- Sender gate: an announcement-producing continuation is reached only for a valid EK. -/
def checkedSender {α : Type} (raw : ByteArray)
    (announce : EncapsulationKey mlkem768 mlkem768Encoding → α) : Option α :=
  (parseEK raw).map announce

/-- Gate a full meta-address before invoking the announcement-producing continuation.

This validates the envelope width and EK, not elliptic-curve point encodings. -/
def checkedSenderMeta {α : Type} (raw : ByteArray)
    (announce : EncapsulationKey mlkem768 mlkem768Encoding → α) : Option α := do
  let (_, _, ek) ← parseMeta raw
  checkedSender ek announce

/-- The two fixture keys have the FIPS 203 ML-KEM-768 key length. -/
theorem fixture_lengths : invalidEK.size = 1184 ∧ validEK.size = 1184 := by
  native_decide

/-- ACVP case 137 starts with a noncanonical twelve-bit coefficient, 3330 ≥ 3329. -/
theorem v319_noncanonical_coefficient :
    (invalidEK[0]!.toNat + 256 * (invalidEK[1]!.toNat % 16)) = 3330 ∧
    3329 ≤ invalidEK[0]!.toNat + 256 * (invalidEK[1]!.toNat % 16) := by
  native_decide

/-- The actual pinned ML-KEM key check rejects the ACVP invalid key and accepts the valid key. -/
theorem v319_key_checks :
    encapsulationKeyCheck mlkem768Encoding (decodeKey invalidEK) = false ∧
    encapsulationKeyCheck mlkem768Encoding (decodeKey validEK) = true := by
  native_decide

/-- Case 137 cannot reach an announcement; case 136 passes the same gate. -/
theorem v319_checked_sender :
    checkedSender invalidEK (fun _ => true) = none ∧
    checkedSender validEK (fun _ => true) = some true := by
  native_decide

/-- Exact widths are enforced independently of the semantic ciphertext check. -/
theorem malformed_widths_rejected :
    parseEK (validEK.extract 0 1183) = none ∧
    parseEK (validEK.push 0) = none ∧
    parseCT (ByteArray.mk (Array.replicate 1087 0)) = none ∧
    parseCT (ByteArray.mk (Array.replicate 1089 0)) = none ∧
    (parseDK (ByteArray.mk (Array.replicate 2399 0)) validEK).isNone = true ∧
    (parseDK (ByteArray.mk (Array.replicate 2401 0)) validEK).isNone = true := by
  native_decide

/-- Exercise the DK layout, embedded-key comparison, and independently recomputed digest. -/
theorem dk_layout_checks :
    let secretBytes := ByteArray.mk (Array.replicate 1152 0)
    let z := ByteArray.mk (Array.replicate 32 0)
    let dk := secretBytes ++ validEK ++ sha3_256 validEK ++ z
    (parseDK dk validEK).map (fun key =>
      ((show ByteArray from key.dkPKE.sHatEncoded), vectorToByteArray key.ekHash,
        vectorToByteArray key.z)) = some (secretBytes, sha3_256 validEK, z) ∧
    (parseDK (secretBytes ++ invalidEK ++ sha3_256 validEK ++ z) validEK).isNone = true ∧
    (parseDK (secretBytes ++ validEK ++ z ++ z) validEK).isNone = true := by
  native_decide

end PqStealth.Erc8441MLKEMValidationReplay
