/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.Theorem
public import BcoDim.Sanity
public import BcoDim.Field.PMain.Theorem
public import BcoDim.SanityField

/-!
# The solution of the Comparator challenge

`BcoDim.theoremOct12 : BcoDim.TheoremOct12`, Theorem 1.1 of the paper, in `BcoDim/PMain/Theorem.lean` over the
statement files `BcoDim/Statement.lean`, `BcoDim/Theorem.lean` and `BcoDim/TheoremOct12.lean`, and
`BcoDim.Sanity.hyps_satisfiable`, which shows that its hypotheses can be met (`BcoDim/Sanity.lean`);
`BcoDim.theoremField12 : BcoDim.TheoremField12`, Theorem 10.1 of the paper, in `BcoDim/Field/PMain/Theorem.lean`
over the statement files `BcoDim/Statement.lean` and `BcoDim/TheoremField.lean`, and
`BcoDim.SanityField.fieldHyps_satisfiable`, which shows that its hypotheses can be met by a loss that is random
indeed (`BcoDim/SanityField.lean`). Comparator checks the four against `BcoDim/Challenge.lean` (config.json).
-/
