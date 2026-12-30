"""Check that Lean reports exactly the expected declarations and standard axioms."""
from pathlib import Path
import re
import subprocess

sources = [Path(name + ".lean").read_text() for name in ("Johnson", "Reduction", "Reconstruction", "Triangle", "Slice", "Margins", "TripleArithmetic")]
names = ["Johnson." + n for s in sources for n in re.findall(r"^theorem (\w+)", s, re.M)]
assert len(names) == 39 == len(set(names))
audit = Path("Audit.lean").read_text()
assert audit.splitlines() == ["import TripleArithmetic"] + ["#print axioms " + n for n in names]
assert not any(re.search(r"\b(sorry|sorryAx|admit|native_decide|axiom)\b", s) for s in sources)
res = subprocess.run(["lake","env","lean","-DwarningAsError=true","Audit.lean"],
                     check=True, stdout=subprocess.PIPE, text=True)
print(res.stdout, end="")
seen = []
for line in res.stdout.splitlines():
    m = re.fullmatch(r"'([\w.]+)' depends on axioms: \[(.*)\]", line)
    if m is None:
        clean = re.fullmatch(r"'([\w.]+)' does not depend on any axioms", line)
        assert clean, line
        seen.append(clean.group(1))
        continue
    seen.append(m.group(1))
    assert set(m.group(2).split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}
assert seen == names
print("PASS", len(seen), "explicit declarations")
