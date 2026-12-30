#!/usr/bin/env bash
# Lists the axioms behind each result of the note, and runs Comparator on Challenge.lean and
# Solution.lean. Run `lake exe cache get && lake build` first. Needs Linux with bubblewrap.
set -euo pipefail
cd "$(dirname "$0")"

names=(
  main_theorem
  # Theorem 1, Lemmas 2 and 3
  existsUnique_fixed IsFixed.hasDerivAt IsFixed.attracting_iff R_strictMonoOn multiplier_gt_one
  # Theorem 4 and Corollary 5
  exists_cycle IsCycle.unique IsCycle.repelling no_cycle continuousOn_b IsB.strictAntiOn
  IsB.hasDerivAt IsB.hasDerivAt_a IsB.continuousOn_deriv tendsto_b_zero tendsto_b_c1 tendsto_fixed_all
  # Theorem 6
  existsUnique_crisis K_invariant K_not_tendsto crit_tendsto crit_iff Kbar_invariant
  Kbar_not_invariant trap_apart trap_maps trap_enter trap_dist crit_meets_iff
  # Theorem 7
  continuous_fhat entropy_crisis entropy_below entropy_between
  # Section 8
  crisis_digits t0_digits c1_digits crit_digits
  # Section 6 and Lemma 15
  expansion Transfer.Good.lasota_yorke uniform reg_omL reg_omR reg_omI Transfer.minor
  Transfer.Good.escape_cone attractor milnor existsUnique_q below_crisis lifetime_bounds
)
out=$({ echo "import MainTheorem"; echo "open Crisis"; printf '#print axioms %s\n' "${names[@]}"; } |
  lake env lean --stdin)
echo "$out"
# only the three standard axioms, in particular no `sorryAx` and no `Lean.ofReduceBool`
if echo "$out" | tr -d '\n' | grep -oE '\[[^]]*\]' | tr -d '[] ' | tr ',' '\n' |
  grep -vxE 'propext|Classical\.choice|Quot\.sound'; then
  echo "error: a result uses another axiom" >&2; exit 1
fi
[ "$(echo "$out" | grep -c 'axioms')" -eq "${#names[@]}" ] || { echo "error: a name is missing" >&2; exit 1; }

# Comparator, with the two independent proof checkers that come with Lean
prefix=$(lean --print-prefix)
config=$(mktemp); trap 'rm -f "$config"' EXIT
python3 - "$prefix" > "$config" <<'PY'
import json, sys
c = json.load(open("comparator.json"))
c["external_kernels"] = {"nanoda": [sys.argv[1] + "/bin/nanoda_bin"],
                         "con-ron": [sys.argv[1] + "/bin/con-ron"]}
json.dump(c, sys.stdout)
PY
lake comparator --config "$config"
