import PqStealth.Erc8441VectorReplay

/-! Byte-envelope checks for ERC-8441 published vectors V3-01 and V3-11. -/
namespace PqStealth.Erc8441.VectorReplay

/-- Accept exactly 128-byte seed envelopes and split into four 32-byte components. -/
def parseSeed (b : ByteArray) : Option (ByteArray × ByteArray × ByteArray × ByteArray) :=
  if b.size = 128 then
    some (b.extract 0 32, b.extract 32 64, b.extract 64 96, b.extract 96 128)
  else none

/-- Accept exactly 1250-byte meta-address envelopes, splitting two points and an ML-KEM key. -/
def parseMeta (b : ByteArray) : Option (ByteArray × ByteArray × ByteArray) :=
  if b.size = 1250 then
    some (b.extract 0 33, b.extract 33 66, b.extract 66 1250)
  else none

/-- An accepted seed has exactly the required envelope length. -/
theorem parseSeed_sound (b : ByteArray) (parts : ByteArray × ByteArray × ByteArray × ByteArray)
    (h : parseSeed b = some parts) : b.size = 128 := by
  unfold parseSeed at h
  split at h
  · assumption
  · cases h

/-- An accepted meta-address has exactly the required envelope length. -/
theorem parseMeta_sound (b : ByteArray) (parts : ByteArray × ByteArray × ByteArray)
    (h : parseMeta b = some parts) : b.size = 1250 := by
  unfold parseMeta at h
  split at h
  · assumption
  · cases h

/-- V3-01's published 128-byte seed, shared with V3-09. -/
def seedV301 : ByteArray := hexBA "11111111111111111111111111111111111111111111111111111111111111113333333333333333333333333333333333333333333333333333333333333333e582b7d75e6c80b05ae392a1fc9f7153b12390fd99930368cc67a768baebc8a01cdacb8740c0b87c4a379575f187b367cbfa3b300bf591b109f79816e9cbe8f0"

/-- V3-01 accepts 128 bytes and rejects its published 96- and 127-byte prefixes. -/
theorem v301_seed_lengths :
    (parseSeed seedV301).isSome = true ∧
    parseSeed (seedV301.extract 0 96) = none ∧
    parseSeed (seedV301.extract 0 127) = none := by
  native_decide

/-- V3-11's published 1250-byte meta-address (V3-09 output). -/
def metaV311 : ByteArray := hexBA "034f355bdcb7cc0af728ef3cceb9615d90684bb5b2ca5f859ab0f0b704075871aa023c72addb4fdf09af94f0c94d7fe92a386a7e70cf8a1d85916386bb2535c7b1b128c793778741b80b02b4339f2aa4347255b099f17264e1b8cc0a2c7c2a1a79f7997b907fd0496c6e6c8ad7714f5f339d75f11f625591a869be1175ae47f05fd4313468232ba6957d7807b824f445ac99a0d568ab1ad54dca8249d1482e61275f52248c77f61a4248753188cd1794cd0a465ec0dc4b025985c461b74e76286e4c37e77405695cc9fd0654374b427a20343aec0ff1a187768273bfc4905472a1da387f14559d6ce87313f6a5b6138434539f9a13684055b177e543f8b40f432abd7cc49989a50a9084c660913f45a8593b17499bc4cf936c2bc1851421cb986808a0ef30afe97aab5b8b8eb3f0b3506a95b91563a0e57db7231044987ef141bdab3537c316ad16f17805a81f29329879a94e96157e4b7447f7d59603b21bd896cc47b7cd4e232322eb9c5d2215696bcffca3a04efcc4c5d9cc39ac9a6e8700d38c244b0169e7fa1fe81b4b10365e74e6a1f7f756d11acdc84043f81006d62995376c22535958feb53f78117ee0f61c4c862640d06dc57a2b8be62a41a642af3bc63f6bac98bbbbff70570f37b8f8d9572f2735657a6c98f96caf57a849868720b2640b8bb2732237a1f984c18872d10289ce43c952c9257e06529aeb76afd127b17596fd25c5216c9cabd9b18efc50e87bbb04568bb7d5c4e9288c006483af5912e19108573700bd10cd77224b80659ea75aa74270b33ac4008b738bfee271e78658c8742ff13c96ad0781a03c7576ca26dd58b52980ba58c0505e446afa140cdcea0490db1f9b18815d4314b2459cacc562441c91f4084e5426c88e632cf7482e79907911d06473260835d7b85e7856a829aea0381707b939ce86882cc09c4448c6ae94a9c303107c5667eefb8df7763cc21189a3c590c40aa51f491503a7935ec08f4fc300cbe607ed8c9100c29fbf45584b13c8d780069337aec76c36ceb70373e2ab6e7b934b466f53fb32eaf040055496b8540e23a2a277e534468608d5ec0f8d38cea5bbb806c1bf4f164f6ac826fe733f95461e29dcc11200c0aada1b8332023eab329718ce25cc0a09555903f3578bbc863b1752ca94365da556df54c3b7e05cbb7115fbc1b6c57a172c31b9906560c8fb54f3c563a2256cc073243b8179b4a28d60e086cf51082ee429272996f0aabe03ba0eafd3c8e7d954bd0933e2f60ed0c32cede7b820a28e48f3ca3c40913cccae2337abfc59843f08c9863325d65a4e9e15c1f46172b118b2b5eb0f1d5158a00134f27b085488c3a0621fe4e5678698250fb74ee5152e3e35a66544a05d279ea99131fbc15165060b90f88eeb7b20892a4de4cb1683495bd7da037966b47cc040f1764c5deb06b5499d4267391cebbb47f734d8539e39528436a1858182854bf20b1f93279afb706464c65ccc5ae099b37cc03556c26abf4c3f8b9ba3a936707211a49a59b268f5284f7970c77612719450377417428c4ba47c9ca115cf95304c4759c5d8859b44985c06a6c924689237ba320d610960d61c53e85431789e67a40113f167ff93429c264f6cabc95448c903437d39a6577be0cf0012852aa476351a9046a110a1a625a3d74c910b78bce9cfca735e4f91b8a4c57dbe489e849446098aacf73070aee638fcc8896473d3c159d3afb4b687b40dfbf371a9c2644b605187b71a14bc4c8678fe8247"

/-- V3-11 rejects the shortened and appended forms and splits the exact envelope. -/
theorem v311_meta_lengths :
    parseMeta (metaV311.extract 0 1249) = none ∧
    (parseMeta metaV311).map (fun p => (p.1.size, p.2.1.size, p.2.2.size)) =
      some (33, 33, 1184) ∧
    parseMeta (metaV311.push 0) = none := by
  native_decide

/-- The two point fields are the published V3-11/V3-09 compressed keys. -/
theorem v311_point_bytes :
    (parseMeta metaV311).map (fun p => (p.1, p.2.1)) =
      some (hexBA "034f355bdcb7cc0af728ef3cceb9615d90684bb5b2ca5f859ab0f0b704075871aa",
            hexBA "023c72addb4fdf09af94f0c94d7fe92a386a7e70cf8a1d85916386bb2535c7b1b1") := by
  native_decide

end PqStealth.Erc8441.VectorReplay
