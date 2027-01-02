"""Stream an export and enforce the intended roots and axiom policy."""
import hashlib
import json
import pathlib
import sys

path = pathlib.Path(sys.argv[1])
roots = set(sys.argv[2:])
names = {0: ""}
seen = set()
axioms = []
digest = hashlib.sha256()
with path.open("rb") as src:
    for line in src:
        digest.update(line)
        obj = json.loads(line)
        if "in" in obj:
            entry = obj.get("str", obj.get("num"))
            suffix = entry["str"] if "str" in entry else str(entry["i"])
            names[obj["in"]] = (names[entry["pre"]] + "." + suffix).strip(".")
        if "thm" in obj:
            name = names[obj["thm"]["name"]]
            if name in roots:
                seen.add(name)
        if "axiom" in obj:
            axioms.append(names[obj["axiom"]["name"]])
allowed = ["propext","Classical.choice","Quot.sound"]
print(path.name, digest.hexdigest(), sorted(seen), sorted(axioms))
if not roots or not roots.issubset(seen) or sorted(axioms) != sorted(allowed):
    raise SystemExit("Unexpected theorem or axiom set")
config = dict(export_file_path=path.name, num_threads=2, stack_size_bytes=67108864,
              permitted_axioms=allowed, unpermitted_axiom_hard_error=True,
              nat_extension=True, string_extension=True)
path.with_suffix(".json").write_text(json.dumps(config))
