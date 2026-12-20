import PqStealth.MLKEM
import PqStealth.Erc8441ReplayBytes

/-! Published ERC-8441 V3-19 ACVP ML-KEM-1024 encapsulation-key canonicality replay.

This checks the full valid and invalid encapsulation-key fixtures against the pinned
ML-KEM key validator and gates a sender continuation. It does not execute encapsulation,
validate elliptic-curve points, or construct an announcement. The fixture proofs use
`native_decide` and thus depend on its per-theorem native evaluation axiom; they are not
kernel-only axiom guards.
-/
namespace PqStealth.Erc8441MLKEMValidationReplay
open MLKEM MLKEM.Concrete PqStealth.Erc8441.VectorReplay
open PqStealth.Crypto.Keccak

/-- V3-19 ACVP case 156, the full 1568-byte invalid ML-KEM encapsulation key. -/
def invalidEK : ByteArray := hexBA "022d44b9e10fabe0a164f30f72f8c96efa9423b80fc9c7b2a535a56ca26537e6a21af79a8596cbf696b6d9558ce589a7ca30287486b5f304315d083566d9a96c6b76aec6c0461c0f9a411a48b265f160c48dd83373226634437b04b9b9b42cc45c69a8c55b194680764dd9174a2a1f32dc0f9ea8005fb43669457fc4e926d6d64a65977a29b52ff1aa057e7b935e34c38bf12f3f9b9dd5f7406f5aca2d6c700c801b52eb5841d50331d19ee9c57a8682bed1fa773329b0ea991ba0e501e12c971921356a11517a621a4ccc2ec5b47c83d73c26e2abdc83a6ec902c081b28d2047517d6cf8e1488d454adbd3546fa903ecff07c24d48a2ec160a5b09d1088a100ac815c0ab5495538477118e900055b2965a66b054ee816ca408ae2e58a30e4915ae3474dfbbd9ab25c712196afe13b73d1cdf706b5e9d07ec59a75039080bb5b377c505e326803e4b58184118c152637515c1924f71a2a4843024bbe2c5463134a37bbd457bb50c1d144b8ac242613d1113696bf0f9a2d70690be0ca88059a6d8711b5ffd8664691cd07011726e4215beb30bb8371b39475cbb98dd184cf23ab3d6eac3502d63bd2a3becbb92c55d1c75cb70ed6dca281e08e02a31a49e83ce7e2beb624ae9cc06b9811c7a5890b48d0ae0c434039eb50576163bc985eecc53045bb8518dac7cea375a637900210c4540a974cacb7a6682b6582894229abae2781704a403c10c0eda1b61534cc9407c11a93077f953491c24564795031e2b52ed22e1505c72ee70343434bdd5ab3a9ea43b927403e901a0d16013498cee7dab3401c160be3ac9735b487557ed83a3ba3841b4da716fae626640967ff4a36a92b5edf5444799542018658b9ca019b092b7a92858474078d613d7ff4787c973b41f60a4fdbca10441979e68f717b3547a9bfa64057bfc9417f025bb653395066836582bb62d3caa577cd39ec3470c86c4da76eb440859b1468eb3bbbf96c4b5fc00119ea6b18b372d268aa665325d559058bd50fddf1c23c4472a3218173f28d5ab4298a0045cc943c28e70ee878723d9c860757c6f9118dafca42f20126e44150b5f82c73850483522aa5f39b577237a0f182b001429c06994e352119257bf65936c329cdb6f79ca7bc7db04338c6e7afdc64cfbc1778a7d4519498bec46127d86a9c6b14a71915516145c50bc3c19fd64341b7c8137b73d3291b3c8b958e6509329a25edb1614a9b68ba9c846123acb42a922b5ca177d13852e19c419911ca87b6900071ccb62681314f75c74f14e7bcba83a5d9554d2b280c1b352de3b00b3136526086a0ba0b5acc0228e70382f60742a0ba124b26056d23aa6ca76faf781bed52411306470f10117b805742f848be0079dd1191bfc028dce487d722cc58f19eece260f3a745e0713307458337494871b1603e04c3eb868f8d96c30d60cc8253cabc8176d5eb4c95b0b3215693d9ea009157132e48a2a82894b5f69d13419c05c09cda02390d36bd31a95b20158d85515243a3b95aa7126e8b09c1991437f62bc7b5363e76111eec22eed15892229c8b3cc99a18841f235b0404a57ce5a69fc92d803162cba80bbcf58fd2225989aaa1dcd6cbc206923320006b31260bf2cc0a127995261ecca3a4064a575846980ed26d5172c91e423fdabc456b266c2d571fad9607737953a5b00b918c2812fa584d54ba4687697a992d5e856bedfa0583a64f0b773b3cea65d84270e794c7680a75cc877bc91a6571d31a983118a49c09a3a97f44abb4acfab8e3e436d6134e779b13e8b9c822db13d53c2617f3b4bcfa5abe952bb6b88da8b92641520419ca3bf867395f646c8aba06e8e78028fc809ab84cfeca9ea8b224ab543ac8810b81ac221c2c44fdbb2449c46cb2b27515f81e7b4abd6c8201731377cee43a8360149e69ad4ff236513cb5e3da953d774b0b3514e2d25053f944534c398af4b41b8100920892ca4501b1a878eb633039a4926f530b94052bce682727c3aadc43c207e3be51a63c8289384e5c28ce46cd4ab79ee4d15a4990029b3237d9ec5ddd603bd5a07c3c8717ae4294d9c61da7762dbce2bfdb64b9400382056078f5a72a618bc88c56c0e0a12f4c08c414896bdcf856e1b16cb3425757ec31b801ba25c044add949f35c80220722524a148f1782710c5b6d3fc13b7dab68f2e2edec5b768eacb07e9ef5275983ec03d0a7f83515c21ac6"

/-- V3-19 ACVP case 158, the full 1568-byte valid ML-KEM encapsulation key. -/
def validEK : ByteArray := hexBA "d1b8a94782987b5590f4a2800374a6ee27393d9c3ef7e349edfbc3d89961d1728f4d38738f758c9530c4dff71948c131b4f6ae52cb8b7f733d0d9bb46a9772b6a6a34164a06676b3d97352b5784252131383a21ce7e083d6d602d77a166ab982a2dc601350a649b96321d99f67e0c5a2e9cd4538424f589000fc24e10124931862a1b32121907a44b653a41b6fc4bac1b791c2bbe31aae3667935a5afdb6a479e3998387ab424200a7e836ad5c68929a3bad9604dc34878a3449a964afc3a6631bd9cd866a601a108e04c0797b05b051cc1c839737a6765679f74935974ebcc7a2285c3614ea369668a39368203a7104a8585d27b235d837c15d16aff045238ab3c13e974f6d4b97989c94d67a3c12166513941fc11aa991bab5785146000c3daee9bd0b9b1616d54c024010faa2c670e35335110096d464ccd95f30b6c1962759bd14570d93947b047aececa2c5fb25d466552066aa019cb64ca0a73dfb9035184932386d79f524709023819a8daf92290876993b08c956445ab67078957c5dd2815b8273bb05c83ce10c4c33d933ee1508bb615047453c4f4882a0123fdf00c3aa138899b081c6266be0a8aef3ebba8da834507651e67b4102b293f50b1857f25c81691c3a5c82dcd0469ba457a5f0838d2515ea5900e2650c825c827feb23f2d889254c758c541b9a250243881b90b119927b7bfe30881f6a7252c5bbed2c7081f92c33828895462694f4ce35a88f524858d240c21c860943f09814c7bd089a784cc869733654784b5b01acc0f32894c4689b7259cf4f126488ac3c62897fb4a51ecdd5a00af514e6d69225e134ae7243db3358fcf936131c925805bdef936128e143ea06bac408cca425c3a4b2496c6c7c224ac43494c130c79b5e5c3c6516ad94b9c43d37273cc64651814d20d9014105ba885c1e8e4ccc3376183a7803b711078a10a22e616510b8c634a33b1e569e292234953461a955968701ab22f9551faac67843924c3479e030cf2658885294a7b330a6f936997084c1fb0029d981c7f18b777c80aa89922805561528b93b7b165c9393b2ddc852d90c7d6d771e77e7c0f27b6f65d0abb45595a5ea1096848da97c38954368ef94943300bead312e4f2447e45abeb672687cf77bbe8356a3fbb1639ca46aac014e5978485a306ce3b9ce14c968a7a3e0154f55b4a7ebfc5a735260f46695a5f008cc5abe3796cf45845ce71a3f4a956e8898ca9fbc78a724a531a58fbcaa7d32b3b14cb359fec7637c732a2305b85d285d7eda72d0e08da7fb0a95c71fd42a362165ccd10160eb82158a214c8a245b3328b636d7b753da6d5f3097a6f80aed6259013b9170825cab14719db84a4035cd729c936a4c4cc3f4c2b796149c56480d310f0489083fd3a1176772d37918ccf4ceb3c14da261589ae73836b697a96b284525613ccbc029b31a2b7b6032b97932ca4630cb5823845370c25460c7412b187832d1974b0b930fdcb6310696327114e2a2b59a4a209e29750be78599c6a1ae30cf56e2c9b6617b5aeb896e47a2e2547fa1d09d7cfa5638dc144abc82eba94a025b46b68b77e1d2c71b0304dea98c66fc07691bcbeb8c0d59ca727de5934a822fe86267681cba86e22f0bcc1e4f835231e2008255b653216a1265405497bd21747733a73496548990e75d67738dde91b7f0756e30fbc314aa9f1f00b2f0080f8631114cd2800ae74c6909af1ab410ec9b81d7a40b23d557de3bb3f58259ec497d051a334a50591cb35291c930bbc8518bc55a1a03956bc29ad6785b0cfc85f2a96afee2280f4c47d2e56563874f5b8a68fb9649bf42bb52ec057df0519f0ca286f191bb87779c654bf4bcbcd4ea988814a641e615173a95faf15378e3173a19b6f3414b9a68cbc23c31a3ea845e7bc822f6bba23c75c59a0289fb85a79a4c377a272016b3fef93b51625695853b29f036ea566931344ce1a3bd0253323ec75d57e32cb7c106d3fc08d60148bcc230308733ae3259468c2f872719f3c4b41f37a7f52507177669ca11a9559a31abfa2a0fd65d572b35d6823032e41a2627ba1bf16c5b202c61c97c54835faee49b9a97392321c9fb1859cd1977831b769ed25fa6817b41ba70cda0516ff8b4f083aa1bfba5fefa561b0c9c411020cd11ae9b2796f9876949ea7e28bdb9f91f7c4ad38b28861b7b7132af1117fa462ee1034d1e358153d4fad597"

/-- Decode components only after the caller has checked the exact byte length. -/
private def decodeKey (raw : ByteArray) : EncapsulationKey mlkem1024 mlkem1024Encoding :=
  { tHatEncoded := raw.extract 0 1536
    rho := byteArrayToVector raw 1536 32 }

/-- Check the exact EK width and the pinned canonicality check over all encoded coefficients. -/
def parseEK (raw : ByteArray) : Option (EncapsulationKey mlkem1024 mlkem1024Encoding) :=
  if raw.size = 1568 then
    let ek := decodeKey raw
    if encapsulationKeyCheck mlkem1024Encoding ek then some ek else none
  else none

/-- Parse exactly 1408 bytes of u followed by 160 bytes of v. -/
def parseCT (raw : ByteArray) : Option (Ciphertext mlkem1024 mlkem1024Encoding) :=
  if raw.size = 1568 then
    some { uEncoded := raw.extract 0 1408, vEncoded := raw.extract 1408 1568 }
  else none

/-- Parse a DK and check its embedded EK and SHA3-256 hash against the supplied EK.

This checks the serialized layout and hash, not that the secret polynomial was generated
with the EK. A producer must ensure that key relation; consumers must separately validate
ciphertext width with `parseCT`. The digest is the pure-Lean FIPS 202 implementation;
its agreement with the pinned opaque external SHA3 primitive is not proved here. -/
def parseDK (raw ekBytes : ByteArray) :
    Option (DecapsulationKey mlkem1024 mlkem1024Encoding) := do
  if raw.size != 3168 || raw.extract 1536 3104 != ekBytes ||
      raw.extract 3104 3136 != sha3_256 ekBytes then
    none
  else
    let ek ← parseEK ekBytes
    some { dkPKE := { sHatEncoded := raw.extract 0 1536 }
           ekPKE := ek
           ekHash := byteArrayToVector raw 3104 32
           z := byteArrayToVector raw 3136 32 }

/-- Sender gate: an announcement-producing continuation is reached only for a valid EK. -/
def checkedSender {α : Type} (raw : ByteArray)
    (announce : EncapsulationKey mlkem1024 mlkem1024Encoding → α) : Option α :=
  (parseEK raw).map announce

/-- Gate a full meta-address before invoking the announcement-producing continuation.

This validates the envelope width and EK, not elliptic-curve point encodings. -/
def checkedSenderMeta {α : Type} (raw : ByteArray)
    (announce : EncapsulationKey mlkem1024 mlkem1024Encoding → α) : Option α := do
  let (_, _, ek) ← parseMeta raw
  checkedSender ek announce

/-- The two fixture keys have the FIPS 203 ML-KEM-1024 key length. -/
theorem fixture_lengths : invalidEK.size = 1568 ∧ validEK.size = 1568 := by
  native_decide

/-- ACVP case 156 starts with a noncanonical twelve-bit coefficient, 3330 ≥ 3329. -/
theorem v319_noncanonical_coefficient :
    (invalidEK[0]!.toNat + 256 * (invalidEK[1]!.toNat % 16)) = 3330 ∧
    3329 ≤ invalidEK[0]!.toNat + 256 * (invalidEK[1]!.toNat % 16) := by
  native_decide

/-- The actual pinned ML-KEM key check rejects the ACVP invalid key and accepts the valid key. -/
theorem v319_key_checks :
    encapsulationKeyCheck mlkem1024Encoding (decodeKey invalidEK) = false ∧
    encapsulationKeyCheck mlkem1024Encoding (decodeKey validEK) = true := by
  native_decide

/-- Case 156 cannot reach an announcement; case 158 passes the same gate. -/
theorem v319_checked_sender :
    checkedSender invalidEK (fun _ => true) = none ∧
    checkedSender validEK (fun _ => true) = some true := by
  native_decide

/-- Exact widths are enforced independently of the semantic ciphertext check. -/
theorem malformed_widths_rejected :
    parseEK (validEK.extract 0 1567) = none ∧
    parseEK (validEK.push 0) = none ∧
    parseCT (ByteArray.mk (Array.replicate 1567 0)) = none ∧
    parseCT (ByteArray.mk (Array.replicate 1569 0)) = none ∧
    (parseDK (ByteArray.mk (Array.replicate 3167 0)) validEK).isNone = true ∧
    (parseDK (ByteArray.mk (Array.replicate 3169 0)) validEK).isNone = true := by
  native_decide

/-- Exercise the DK layout, embedded-key comparison, and independently recomputed digest. -/
theorem dk_layout_checks :
    let secretBytes := ByteArray.mk (Array.replicate 1536 0)
    let z := ByteArray.mk (Array.replicate 32 0)
    let dk := secretBytes ++ validEK ++ sha3_256 validEK ++ z
    (parseDK dk validEK).map (fun key =>
      ((show ByteArray from key.dkPKE.sHatEncoded), vectorToByteArray key.ekHash,
        vectorToByteArray key.z)) = some (secretBytes, sha3_256 validEK, z) ∧
    (parseDK (secretBytes ++ invalidEK ++ sha3_256 validEK ++ z) validEK).isNone = true ∧
    (parseDK (secretBytes ++ validEK ++ z ++ z) validEK).isNone = true := by
  native_decide

end PqStealth.Erc8441MLKEMValidationReplay
