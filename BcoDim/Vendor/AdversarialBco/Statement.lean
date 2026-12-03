/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
Ported from adversarial-bco, https://github.com/mt0-svg/adversarial-bco, commit 12ea203c8d15d60c1bd81ac7d4e89d227705ea24, file AdversarialBco/Statement.lean.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-!
# The ambient space and the class of losses

The definitions that the statement files and the proofs build on, repeated verbatim by the challenges.

* `E d = EuclideanSpace ℝ (Fin d)`, the ambient space `ℝ^d`.
* `AdmLoss K f`: `f` is convex on `K` with values in `[0, 1]` on `K` (values off `K` play no role).
* `Advs K n`: the sequences of losses whose first `n` terms are in `AdmLoss K`. The proof of `TheoremConj1Upper`
  states the machine layer for every sequence of this class, and the losses that a strategy chose on a run are one.
-/

open MeasureTheory Real

namespace BcoDim.Vendor.AdversarialBco

/-- The ambient space `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

end BcoDim.Vendor.AdversarialBco
