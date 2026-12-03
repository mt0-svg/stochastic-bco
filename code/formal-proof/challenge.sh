#!/bin/bash
# Writes, or checks, the Comparator challenge BcoDim/Challenge.lean: BcoDim/Statement.lean verbatim, importing
# Mathlib only, and the two theorems of config.json (Theorem 1.1 and the witness that its hypotheses can be met) proved
# by `sorry`.
# Usage, from the root of the repository: code/formal-proof/challenge.sh [--write]
#   prints `CHALLENGE OK` (exit 0), or the differences and `CHALLENGE DIFFERS` (exit 1); --write writes it.
set -eu
st=BcoDim/Statement.lean ch=BcoDim/Challenge.lean
[ "$(tail -1 "$st")" = "end BcoDim" ] || { echo "$st: last line is not the end of its namespace"; exit 1; }
# The body of the statement file: without its header, `module`, its imports and the line that opens the public section.
body() { sed '1,/^-\/$/d' "$1" | sed '/^module$/d; /^public import /d; /^@\[expose\] public section$/d' | sed '/./,$!d'; }
imports() { sed -n 's/^public import \(Mathlib\..*\)$/public import \1/p' "$1"; }
challenge() {
  printf '/-\nCopyright (c) 2026 mt0-svg. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\nAuthors: mt0-svg\n-/\n'
  cat <<'EOT'
-- Comparator challenge of config.json: BcoDim/Statement.lean verbatim, its theorem and the witness that its hypotheses
-- can be met, proved by `sorry` (code/formal-proof/challenge.sh). Nothing imports this module; the warnings
-- `declaration uses sorry` are expected.
module

EOT
  imports "$st"
  printf '\n@[expose] public section\n\n'
  body "$st"
  cat <<'EOT'

namespace BcoDim

/-- Theorem 1.1 of the paper: the theorem that the solution module `BcoDim.Solution` proves. -/
theorem Oct30.theoremOct30 : TheoremOct30 := by
  sorry

/-- The hypotheses of `TheoremOct30` can be met together at every `D ≥ 1` and `n ≥ 2`: the solution proves it in
`BcoDim/Sanity.lean`. -/
theorem Sanity.hyps_satisfiable : ∀ D : ℕ, 1 ≤ D → ∀ n : ℕ, 2 ≤ n →
    (Flip D).Nonempty ∧ ∃ ν : ℕ → MeasureTheory.ProbabilityMeasure ℝ, ∀ t, SubG1 (ν t) := by
  sorry

end BcoDim
EOT
}
if [ "${1:-}" = --write ]; then challenge > "$ch"; echo "wrote $ch"; exit 0; fi
if diff <(challenge) "$ch"; then echo "CHALLENGE OK"; else echo "CHALLENGE DIFFERS"; exit 1; fi
