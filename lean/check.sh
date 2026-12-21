#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:-}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lean --version
test "$(lean --short-version)" = "4.19.0"
while IFS= read -r mod; do
  echo "Checking $mod.lean"
  lean -t0 -o "$out/$mod.olean" "$mod.lean" | tee "$out/$mod.log"
  if grep -E 'sorryAx|declaration uses .sorry.|error:' "$out/$mod.log"; then exit 1; fi
done < modules.txt
for name in Sharp.extrapolation Sharp.erdelyi Sharp.erdelyi_sharp Sharp.zhang Sharp.zhang_exactly_q StatementAudit.endpoint StatementAudit.finite_interval StatementAudit.fourier_positive_iff StatementAudit.zhang_supremum StatementAudit.endpoint_control StatementAudit.fourier_control; do
  grep -Fqx "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/Main.log" "$out/Audit.log" || exit 1
done
echo "The eleven final axiom checks passed."
lean --run ReplayProject.lean "$out"
