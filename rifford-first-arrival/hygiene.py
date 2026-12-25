from pathlib import Path
import json
import re

ns = "RiffordFirstArrival."
files = [p for p in Path(".").rglob("*") if ".lake" not in p.parts and p.is_file()]
lean = [p for p in files if p.suffix == ".lean"]
challenge = Path("Challenge.lean")
config = json.loads(Path("comparator.json").read_text())
names = config["theorem_names"]
assert config["definition_names"] == []
assert len(names) == len(set(names))
for p in files:
    s = p.read_text()
    assert "/home/" + "ddbb/" not in s, p
    # Labels of the private research log have no place in a public package.
    assert not re.search(r"\bwave[-_ ]?\d|\bW\d\d[A-Za-z]\b|\bTHM_|\bworktrees?/", s, re.I), p
    if p not in lean:
        continue
    assert s.lstrip().splitlines()[0] == "module", p
    assert len(s.splitlines()) <= (1000 if p == challenge else 10000), p
    if p == challenge:
        assert p.stat().st_size <= 100 * 1024
        assert s.count(":= by sorry") == len(names)
        assert len(re.findall(r"\bsorry\b", s)) == len(names)
        assert all(m.startswith("Mathlib.") for m in re.findall(r"import (\S+)", s))
        s = s.replace(":= by sorry", "")
    assert not re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe)\b", s), p
for p in (challenge, Path("Solution.lean")):
    assert names == [ns + n for n in re.findall(r"^theorem (\w+)", p.read_text(), re.M)]
assert names == re.findall(r"^#print axioms (\S+)", Path("CheckAxioms.lean").read_text(), re.M)
metadata = Path("formalization.yaml").read_text()
assert names == re.findall(r"^  - declaration: (\S+)", metadata, re.M)
assert set(names) == set(re.findall(r"^    lean: (\S+)", metadata, re.M))
source = challenge.read_text()
public = source[source.index("namespace RiffordFirstArrival"):].replace(" := by sorry", "")
readme = Path("README.md").read_text()
assert readme.split("```lean\n", 1)[1].split("```", 1)[0] == public
assert names == [ns + n for n in re.findall(r"^\| `(\w+)` \|", readme, re.M)]
print(f"Hygiene passed for {len(files)} files, {len(lean)} Lean modules and {len(names)} theorems.")
