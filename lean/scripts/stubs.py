#!/usr/bin/env python3
"""Write a proof stub `Obfuscation/Proofs/<L>.lean` (`theorem <L> : Statements.<L> := sorry`) for every
statement that has no proof file yet, and add every Statements, Sanity and Proofs module to
Obfuscation.lean. Never overwrites an existing proof file."""
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Obfuscation"
made = 0
for st in sorted((SRC / "Statements").glob("*.lean")):
    name = st.stem
    proof = SRC / "Proofs" / f"{name}.lean"
    if proof.exists():
        continue
    proof.parent.mkdir(parents=True, exist_ok=True)
    proof.write_text(f"""module

public import Obfuscation.Statements.{name}

/-! Proof of `{name}`: open (a stub, `sorry`). -/

@[expose] public section

namespace Obfuscation

theorem {name} : Statements.{name} := sorry

end Obfuscation

end
""")
    made += 1
mods = sorted(".".join(f.relative_to(ROOT).with_suffix("").parts) for f in SRC.rglob("*.lean"))
(ROOT / "Obfuscation.lean").write_text("module\n\n" + "".join(f"public import {m}\n" for m in mods))
print(f"stubs: {made} new stubs; Obfuscation.lean imports {len(mods)} modules")
