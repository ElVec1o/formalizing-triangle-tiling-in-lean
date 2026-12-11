#!/usr/bin/env bash
# axioms_gate.sh <Part>   e.g. Core, Laczkovich, Beeson, BeesonRosuZhang, Erdos633, ThirdPartyBeeson, Optional
# Runs Erdos634/Release/<Part>Axioms.lean (one `#print axioms` per headline declaration) and fails unless every
# printed declaration depends only on a subset of propext, Classical.choice, Quot.sound, and the number of results
# equals the number of `#print axioms` lines. Lean wraps a long axiom list onto continuation lines that start with a
# space, and a declaration name may end in a prime; both are handled by joining continuation lines first.
set -euo pipefail
part="$1"
file="Erdos634/Release/${part}Axioms.lean"
expected=$(grep -c '^#print axioms' "$file" || true)
out="axioms-${part}.txt"
lake env lean "$file" > "$out" 2>&1 || { cat "$out"; echo "lean failed on $file"; exit 1; }
python3 - "$out" "$expected" "$part" <<'PY'
import re, sys
out, expected, part = sys.argv[1], int(sys.argv[2]), sys.argv[3]
text = open(out, encoding="utf-8").read()
errs = [l for l in text.splitlines() if re.search(r":\d+:\d+: error", l)]
if errs:
    print("\n".join(errs[:20])); print("errors in the axiom file"); sys.exit(1)
entries = []
for line in text.splitlines():
    if line.startswith("'"):
        entries.append(line)
    elif line.startswith(" ") and entries and not entries[-1].rstrip().endswith("axioms"):
        entries[-1] += line
std = {"propext", "Classical.choice", "Quot.sound"}
bad, unparsed = [], []
for e in entries:
    m = re.fullmatch(r"'(.+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", e)
    if not m:
        unparsed.append(e[:160]); continue
    if m.group(2) is not None:
        extra = {a.strip() for a in m.group(2).split(",")} - std
        if extra: bad.append((m.group(1), sorted(extra)))
print(f"part {part}: {expected} #print lines, {len(entries)} results")
if unparsed:
    print("unparsed result lines:"); print("\n".join(unparsed[:10])); sys.exit(1)
if len(entries) != expected:
    print(f"count mismatch: expected {expected}, got {len(entries)}"); sys.exit(1)
if bad:
    print("non-standard axioms:")
    for n, x in bad[:20]: print(" ", n, x)
    sys.exit(1)
print(f"axiom gate passed for {part}")
PY
