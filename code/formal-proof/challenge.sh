#!/bin/bash
# Writes, or checks, the Comparator challenge, split as the statement is:
#   BcoDim/Challenge/Statement.lean  BcoDim/Statement.lean verbatim;
#   BcoDim/Challenge/Theorem.lean    BcoDim/Theorem.lean verbatim, its import of BcoDim.Statement replaced by
#                                    BcoDim.Challenge.Statement;
#   BcoDim/Challenge.lean            the two theorems of config.json proved by `sorry`: Theorem 1.1 and the witness that
#                                    its hypotheses can be met.
# The statement files import Mathlib only. One file holding both would not do: Lean names the auxiliary proofs of a
# module in order, so `RegretBound` would share one with the earlier `TheoremOct30` of the same file, and Comparator
# would find it different from the solution's.
# Usage, from the root of the repository: code/formal-proof/challenge.sh [--write]
#   prints `CHALLENGE OK` (exit 0), or the differences and `CHALLENGE DIFFERS` (exit 1); --write writes the three files.
set -eu
st=BcoDim/Statement.lean th=BcoDim/Theorem.lean ch=BcoDim/Challenge.lean
cst=BcoDim/Challenge/Statement.lean cth=BcoDim/Challenge/Theorem.lean
! grep -q '^public import BcoDim' "$st" || { echo "$st: imports a module of the package"; exit 1; }
[ "$(grep -c '^public import ' "$th")" = 1 ] && grep -qx 'public import BcoDim.Statement' "$th" ||
  { echo "$th: imports something other than BcoDim.Statement"; exit 1; }
theorem() { sed 's/^public import BcoDim\.Statement$/public import BcoDim.Challenge.Statement/' "$th"; }
challenge() {
  printf '/-\nCopyright (c) 2026 mt0-svg. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\nAuthors: mt0-svg\n-/\n'
  cat <<'EOT'
-- Comparator challenge of config.json: the theorem and the witness that its hypotheses can be met, proved by `sorry`,
-- over copies of the two statement files (BcoDim/Challenge/, written by code/formal-proof/challenge.sh). Nothing
-- imports this module; the warnings `declaration uses sorry` are expected.
module

public import BcoDim.Challenge.Theorem

@[expose] public section

namespace BcoDim

/-- Theorem 1.1 of the paper: the theorem that the solution module `BcoDim.Solution` proves. -/
theorem theoremOct18 : TheoremOct18 := by
  sorry

/-- The hypotheses of `TheoremOct18` can be met together at every `D ≥ 1` and `n ≥ 2`: the solution proves it in
`BcoDim/Sanity.lean`. -/
theorem Sanity.hyps_satisfiable : ∀ D : ℕ, 1 ≤ D → ∀ n : ℕ, 2 ≤ n →
    (Flip D).Nonempty ∧ ∃ ν : ℕ → MeasureTheory.ProbabilityMeasure ℝ, ∀ t, SubG1 (ν t) := by
  sorry

end BcoDim
EOT
}
if [ "${1:-}" = --write ]; then
  mkdir -p BcoDim/Challenge
  cp "$st" "$cst"; theorem > "$cth"; challenge > "$ch"
  echo "wrote $cst, $cth, $ch"; exit 0
fi
ok=1
cmp -s "$st" "$cst" || { diff "$st" "$cst" || true; ok=0; }
diff <(theorem) "$cth" || ok=0
diff <(challenge) "$ch" || ok=0
if [ $ok = 1 ]; then echo "CHALLENGE OK"; else echo "CHALLENGE DIFFERS"; exit 1; fi
