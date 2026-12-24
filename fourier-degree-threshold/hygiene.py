from pathlib import Path
import json
import re

files = [p for p in Path(".").rglob("*") if ".lake" not in p.parts and p.is_file()]
lean = [p for p in files if p.suffix == ".lean"]
challenge = Path("Challenge.lean")
prefix = "FourierDegreeThreshold."
names = json.loads(Path("comparator.json").read_text())["theorem_names"]
# Labels of internal working notes, which do not belong in the public tree.
codename = re.compile(r"\bEX_[A-Z0-9_]+|\bW\d{2}[A-Z]?\b|\bwave[ _-]?\d+", re.I)
for p in files:
    s = p.read_text()
    assert "/home/" + "ddbb/" not in s, p
    assert not codename.search(s), p
    if p not in lean:
        continue
    assert s.lstrip().splitlines()[0] == "module", p
    assert len(s.splitlines()) <= (1000 if p == challenge else 10000), p
    if p == challenge:
        assert p.stat().st_size <= 100 * 1024
        assert s.count(":= by sorry") == len(names)
        assert all(m.startswith("Mathlib.") for m in re.findall(r"import (\S+)", s))
        s = s.replace(":= by sorry", "")
    assert not re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe)\b", s), p
for p in (challenge, Path("Solution.lean")):
    assert names == [prefix + n for n in re.findall(r"^theorem (\w+)", p.read_text(), re.M)]
assert names == re.findall(r"^#print axioms (\S+)", Path("CheckAxioms.lean").read_text(), re.M)
metadata = Path("formalization.yaml").read_text()
assert names == re.findall(r"^  - declaration: (\S+)", metadata, re.M)
assert names == re.findall(r"^    lean: (\S+)", metadata, re.M)
source = challenge.read_text()
public = source[source.index("namespace FourierDegreeThreshold"):].replace(" := by sorry", "")
readme = Path("README.md").read_text()
assert readme.split("```lean\n", 1)[1].split("```", 1)[0] == public
assert names == [prefix + n for n in re.findall(r"^\| `(\w+)` \|", readme, re.M)]
print(f"Hygiene passed for {len(files)} files, {len(lean)} Lean modules and {len(names)} theorems.")
