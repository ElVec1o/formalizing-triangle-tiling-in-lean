#!/usr/bin/env bash
# axioms_gate.sh <Part>   e.g. Core, Laczkovich, Beeson, BeesonRosuZhang, Erdos633, ThirdPartyBeeson, Optional
# Runs Erdos634/Release/<Part>Axioms.lean (one `#print axioms` per headline declaration) and fails unless every
# printed declaration depends only on a subset of propext, Classical.choice, Quot.sound.
set -euo pipefail
part="$1"
file="Erdos634/Release/${part}Axioms.lean"
expected=$(grep -c '^#print axioms' "$file" || true)
out="axioms-${part}.txt"
lake env lean "$file" > "$out" 2>&1 || { cat "$out"; echo "lean failed on $file"; exit 1; }
printed=$(grep -cE "^'[^']+' (depends on axioms|does not depend on any axioms)" "$out" || true)
bad=$(grep -E "^'[^']+' depends on axioms" "$out" \
  | sed -E "s/.*depends on axioms: \[(.*)\]/\1/" | tr ',' '\n' | sed 's/^ *//; s/ *$//' \
  | grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)
echo "part $part: $expected #print lines, $printed results"
if grep -qE "error" "$out"; then grep -nE "error" "$out" | head -20; echo "errors in the axiom file"; exit 1; fi
if [ "$printed" -ne "$expected" ]; then echo "count mismatch: expected $expected, got $printed"; exit 1; fi
if [ -n "$bad" ]; then echo "non-standard axioms:"; echo "$bad" | sort | uniq -c; exit 1; fi
echo "axiom gate passed for $part"
