#!/usr/bin/env bash
# build_part.sh <module-list> <budget-minutes>
# Builds the modules of one release part ONE AT A TIME, in the given (dependencies-first) order, so that at most one
# `lean` process runs (memory: several modules need several GB). Progress is kept in .lake/release-progress/, so a
# job that stops at its time budget can be continued by the next job after the build cache is restored.
# Exit 0: all modules built. Exit 75: budget reached, more to do (the workflow continues in the next job).
# Exit 1: a module failed, or a build log reports `sorry`.
set -euo pipefail
list="$1"; budget_min="${2:-330}"
part="$(basename "$list" .txt)"
prog_dir=".lake/release-progress"; mkdir -p "$prog_dir"
done_file="$prog_dir/$part.done"; touch "$done_file"
log_dir="build-logs/$part"; mkdir -p "$log_dir"
start=$(date +%s)
total=$(grep -c . "$list" || true); i=0
while IFS= read -r m; do
  [ -z "$m" ] && continue
  i=$((i + 1))
  if grep -qxF "$m" "$done_file"; then continue; fi
  now=$(date +%s)
  if [ $(( (now - start) / 60 )) -ge "$budget_min" ]; then
    echo "budget of $budget_min min reached at $i/$total ($m); continuing in the next job"
    exit 75
  fi
  t0=$(date +%s)
  # PEAKS=1 (runner-probe.yml): record the peak RSS of the build (GNU time, Linux runners) in peaks.tsv.
  # Since dependencies were built before, `lake build m` runs a single lean process, so the peak is that module's.
  if [ "${PEAKS:-0}" = 1 ]; then
    if ! /usr/bin/time -v -o "$log_dir/$m.time" lake build "$m" > "$log_dir/$m.log" 2>&1; then
      echo "FAILED: $m"; tail -n 60 "$log_dir/$m.log"; cat "$log_dir/$m.time" 2>/dev/null; exit 1
    fi
    printf '%s\t%s\n' "$m" "$(awk -F': ' '/Maximum resident set size/{print $2}' "$log_dir/$m.time")" >> "$log_dir/peaks.tsv"
  elif ! lake build "$m" > "$log_dir/$m.log" 2>&1; then
    echo "FAILED: $m"; tail -n 60 "$log_dir/$m.log"; exit 1
  fi
  if grep -q "declaration uses 'sorry'" "$log_dir/$m.log"; then
    echo "SORRY in $m"; grep -n "declaration uses 'sorry'" "$log_dir/$m.log"; exit 1
  fi
  echo "$m" >> "$done_file"
  echo "[$i/$total] $m $(( $(date +%s) - t0 ))s"
done < "$list"
echo "part $part: all $total modules built"
