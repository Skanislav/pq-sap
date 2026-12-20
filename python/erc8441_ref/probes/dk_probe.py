"""Inspect the pinned ML-KEM-1024 expanded-key layout for V3-14/17."""
import hashlib
import json
from pathlib import Path

root = Path(__file__).resolve().parents[1]
acvp = json.loads((root / "data/encapDecap.json").read_bytes())
sec2 = json.loads((root / "data/section-2.json").read_bytes())["vectors"]
group = next(g for g in acvp["testGroups"]
             if g.get("parameterSet") == "ML-KEM-1024"
             and g.get("function") == "decapsulation" and g.get("tgId") == 6)
for tcid, row_id in ((97, "V3-14"), (96, "V3-17")):
    case = next(test for test in group["tests"] if test["tcId"] == tcid)
    given = sec2[row_id]["given"]
    dk = bytes.fromhex(case["dk"])
    ek = bytes.fromhex(given["ek"])
    assert given["acvp_decapsulation_tcId"] == tcid
    assert len(dk) == 3168 and len(ek) == 1568
    assert dk[1536:3104] == ek == bytes.fromhex(case["ek"])
    assert dk[3104:3136] == hashlib.sha3_256(ek).digest()
    assert len(dk[3136:3168]) == 32
    print(f"tcId {tcid}: expanded dk={len(dk)} B; EK and SHA3-256(EK) match")
    print("  z occupies final 32 bytes; EK/hash do not bind z")
