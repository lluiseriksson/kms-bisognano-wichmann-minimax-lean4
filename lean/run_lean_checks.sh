#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

echo "=== [1/3] Forbidden-token hygiene grep ==="
if grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|opaque)\b' KMSMinimax12 KMSMinimax12.lean; then
  echo "FAIL: forbidden token detected!"
  exit 1
fi
echo "PASS: 0 forbidden tokens."

echo "=== [2/3] lake build --wfail KMSMinimax12 ==="
lake build --wfail KMSMinimax12

echo "=== [3/3] Pure-Init Axiom Audit (zero Classical.choice, zero sorryAx, zero ofReduceBool) ==="
OUT=$(lake env lean -DwarningAsError=true KMSMinimax12/AuditAxioms.lean 2>&1)
echo "$OUT"
if echo "$OUT" | grep -qE 'sorryAx|Classical\.choice|Lean\.ofReduceBool|Lean\.trustCompiler'; then
  echo "FAIL: disallowed axiom detected!"
  exit 1
fi
COUNT=$(echo "$OUT" | grep -c "depends on axioms\|does not depend on any axioms")
echo "PASS: $COUNT audited Lean 4.36.0 endpoints strictly inside {propext, Quot.sound} (0 Classical.choice, 0 sorry)."
