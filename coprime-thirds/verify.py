"""Audit the built solution, validate the v0.4 metadata and replay with Nanoda."""

import json
import re
import subprocess
import sys
import tempfile
import urllib.request
from pathlib import Path

import jsonschema
import yaml

SCHEMA = "https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/v0.4.schema.json"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]


def require(test, message):
    if not test:
        raise ValueError(message)


def main():
    config = json.loads(Path("comparator.json").read_text())
    names = config["theorem_names"]
    require(config["definition_names"] == [], "Comparator expects an empty definition list")
    require(config["enable_nanoda"] is True, "Nanoda must be enabled")
    require(sorted(config["permitted_axioms"]) == sorted(AXIOMS), "Unexpected axiom list")
    for file in [*Path(".").glob("*.lean"), *Path("CoprimeThirds").rglob("*.lean")]:
        source = file.read_text()
        require(source.startswith("module\n"), f"Missing module header in {file}")
        require(len(source.splitlines()) < 10000, f"File too long: {file}")
        if file.name != "Challenge.lean":
            match = re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b", source)
            require(match is None, f"Disallowed token in {file}: {match}")
    meta = yaml.safe_load(Path("formalization.yaml").read_text())
    if len(sys.argv) > 1:
        schema = json.loads(Path(sys.argv[1]).read_text())
    else:
        with urllib.request.urlopen(SCHEMA, timeout=30) as response:
            schema = json.load(response)
    jsonschema.validate(meta, schema)
    require([r["declaration"] for r in meta["status"]["main_results"]] == names,
            "Metadata and comparator disagree")
    subprocess.run(["lake", "env", "lean", "--run", "CheckSignatures.lean"], check=True)
    output = subprocess.check_output(["lake", "env", "lean", "CheckAxioms.lean"], text=True)
    for name in names:
        require(f"'{name}' depends on axioms: [{', '.join(AXIOMS)}]" in output, name)
    print(f"Validated metadata and axioms for {len(names)} theorems", flush=True)
    with tempfile.TemporaryDirectory(dir=".lake") as directory:
        export = Path(directory) / "export.jsonl"
        settings = Path(directory) / "nanoda.json"
        settings.write_text(json.dumps({
            "export_file_path": str(export),
            "num_threads": 8,
            "stack_size_bytes": 268435456,
            "permitted_axioms": config["permitted_axioms"],
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "print_success_message": True,
            "pp_to_stdout": True,
        }))
        with export.open("wb") as stream:
            subprocess.run(["lake", "env", "leanexport", "Solution", "--", *names],
                           stdout=stream, check=True)
        subprocess.run(["lake", "env", "nanoda_bin", str(settings)], check=True)


if __name__ == "__main__":
    main()
