#!/bin/bash
# Writes, or checks, the Comparator challenge, split as the statement is:
#   BcoDim/Challenge/Statement.lean     BcoDim/Statement.lean verbatim;
#   BcoDim/Challenge/Theorem.lean       BcoDim/Theorem.lean verbatim, its import of BcoDim.Statement replaced by
#                                       BcoDim.Challenge.Statement;
#   BcoDim/Challenge/TheoremOct12.lean  BcoDim/TheoremOct12.lean verbatim, its import of BcoDim.Theorem replaced by
#                                       BcoDim.Challenge.Theorem;
#   BcoDim/Challenge/TheoremField.lean  BcoDim/TheoremField.lean verbatim, its import of BcoDim.Statement replaced by
#                                       BcoDim.Challenge.Statement;
#   BcoDim/Challenge.lean               the four theorems of config.json proved by `sorry`: Theorem 1.1, Theorem 10.1
#                                       and, for each, the witness that its hypotheses can be met.
# The statement files import Mathlib only. One file holding them all would not do: Lean names the auxiliary proofs of
# a module in order, so `RegretBound` would share one with a later declaration of the same file, and Comparator would
# find it different from the solution's.
# Usage, from the root of the repository: code/formal-proof/challenge.sh [--write]
#   prints `CHALLENGE OK` (exit 0), or the differences and `CHALLENGE DIFFERS` (exit 1); --write writes the five files.
set -eu
st=BcoDim/Statement.lean th=BcoDim/Theorem.lean t12=BcoDim/TheoremOct12.lean tf=BcoDim/TheoremField.lean
ch=BcoDim/Challenge.lean
cst=BcoDim/Challenge/Statement.lean cth=BcoDim/Challenge/Theorem.lean ct12=BcoDim/Challenge/TheoremOct12.lean
ctf=BcoDim/Challenge/TheoremField.lean
! grep -q '^public import BcoDim' "$st" || { echo "$st: imports a module of the package"; exit 1; }
[ "$(grep -c '^public import ' "$th")" = 1 ] && grep -qx 'public import BcoDim.Statement' "$th" ||
  { echo "$th: imports something other than BcoDim.Statement"; exit 1; }
[ "$(grep -c '^public import ' "$t12")" = 1 ] && grep -qx 'public import BcoDim.Theorem' "$t12" ||
  { echo "$t12: imports something other than BcoDim.Theorem"; exit 1; }
[ "$(grep -c '^public import ' "$tf")" = 1 ] && grep -qx 'public import BcoDim.Statement' "$tf" ||
  { echo "$tf: imports something other than BcoDim.Statement"; exit 1; }
theorem() { sed 's/^public import BcoDim\.Statement$/public import BcoDim.Challenge.Statement/' "$th"; }
theorem12() { sed 's/^public import BcoDim\.Theorem$/public import BcoDim.Challenge.Theorem/' "$t12"; }
theoremF() { sed 's/^public import BcoDim\.Statement$/public import BcoDim.Challenge.Statement/' "$tf"; }
challenge() {
  printf '/-\nCopyright (c) 2026 mt0-svg. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\nAuthors: mt0-svg\n-/\n'
  cat <<'EOT'
-- Comparator challenge of config.json: the two theorems and the witnesses that their hypotheses can be met, proved
-- by `sorry`, over copies of the four statement files (BcoDim/Challenge/, written by code/formal-proof/challenge.sh).
-- Nothing imports this module; the warnings `declaration uses sorry` are expected.
module

public import BcoDim.Challenge.TheoremOct12
public import BcoDim.Challenge.TheoremField

@[expose] public section

namespace BcoDim

/-- Theorem 1.1 of the paper: the theorem that the solution module `BcoDim.Solution` proves. -/
theorem theoremOct12 : TheoremOct12 := by
  sorry

/-- The hypotheses of `TheoremOct12` can be met together at every `D ≥ 1` and `n ≥ 2`: the solution proves it in
`BcoDim/Sanity.lean`. -/
theorem Sanity.hyps_satisfiable : ∀ D : ℕ, 1 ≤ D → ∀ n : ℕ, 2 ≤ n →
    (Flip D).Nonempty ∧ ∃ ν : ℕ → MeasureTheory.ProbabilityMeasure ℝ, ∀ t, SubG1 (ν t) := by
  sorry

/-- Theorem 10.1 of the paper, for losses drawn at random: the theorem that the solution module proves. -/
theorem theoremField12 : TheoremField12 := by
  sorry

/-- The hypotheses of `TheoremField12` can be met at every `D ≥ 1` and `n ≥ 2` by a loss that is random indeed: the
solution proves it in `BcoDim/SanityField.lean`. -/
theorem SanityField.fieldHyps_satisfiable : ∀ D : ℕ, 1 ≤ D → ∀ n : ℕ, 2 ≤ n →
    ∃ (Θ : Type) (_ : MeasurableSpace Θ) (P : MeasureTheory.ProbabilityMeasure Θ) (L : Θ → (Fin D → ℝ) → ℝ),
      FieldLoss D L ∧ ∃ x ∈ ball D, ∃ θ₁ θ₂ : Θ, L θ₁ x ≠ L θ₂ x ∧ 0 < P {θ₁} ∧ 0 < P {θ₂} := by
  sorry

end BcoDim
EOT
}
if [ "${1:-}" = --write ]; then
  mkdir -p BcoDim/Challenge
  cp "$st" "$cst"; theorem > "$cth"; theorem12 > "$ct12"; theoremF > "$ctf"; challenge > "$ch"
  echo "wrote $cst, $cth, $ct12, $ctf, $ch"; exit 0
fi
ok=1
cmp -s "$st" "$cst" || { diff "$st" "$cst" || true; ok=0; }
diff <(theorem) "$cth" || ok=0
diff <(theorem12) "$ct12" || ok=0
diff <(theoremF) "$ctf" || ok=0
diff <(challenge) "$ch" || ok=0
if [ $ok = 1 ]; then echo "CHALLENGE OK"; else echo "CHALLENGE DIFFERS"; exit 1; fi
