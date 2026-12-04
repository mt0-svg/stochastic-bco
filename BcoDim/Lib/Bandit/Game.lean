/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

@[expose] public section

/-!
# The game of Theorem 1.1 of the paper on `EuclideanSpace ℝ (Fin D)`

The frozen statement (BcoDim/Statement.lean) lives on `Fin D → ℝ` with the dot product. The proof works on
`Euc D = EuclideanSpace ℝ (Fin D)`, where the norm is the Euclidean one; `toEuc` and `ofEuc` translate, and
`Compile.lean` carries the final learner back to the frozen format.

* `LossB D`: convex and `1`-Lipschitz on the closed unit ball (the class `Flip D`, read on `Euc D`).
* Every play is radial: a point `x ∈ ℝ^D` is played as `retr x = x / max 1 ‖x‖`, in the ball. The physical oracle of
  `f` at `x` is `f (retr x)` (`physOracle`), its bill the excess `f (retr x) - minB f` (`excess`, `physBill`).
* The radial extension of Lemma 2.2 of the paper (`L = ρ = 1`): `ext f x = f (retr x) + β (max 1 ‖x‖)` with
  `β t = 2 (t - 1) + (t - 1)² / (2 t)`; a read of `ext f` at `x` is a physical read at `retr x` plus the known number
  `β (max 1 ‖x‖)`.
* `LossR D L`: the `ℝ^D` model, convex `L`-Lipschitz losses on `ℝ^D` with a minimiser in the unit ball.
* `noise`: the law of the noise sequence, i.i.d. `N(0, 1)`.
-/

open MeasureTheory ProbabilityTheory Real Metric

namespace BcoDim.Lib.Bandit

/-- The Euclidean space of the proof. -/
abbrev Euc (D : ℕ) := EuclideanSpace ℝ (Fin D)

/-- From the frozen coordinates to `Euc D`. -/
def toEuc {D : ℕ} (x : Fin D → ℝ) : Euc D := WithLp.toLp 2 x

/-- From `Euc D` to the frozen coordinates. -/
def ofEuc {D : ℕ} (x : Euc D) : Fin D → ℝ := WithLp.ofLp x

/-- The radial retraction onto the closed unit ball. -/
noncomputable def retr {D : ℕ} (x : Euc D) : Euc D := (max 1 ‖x‖)⁻¹ • x

/-- The physical class: convex and `1`-Lipschitz on the closed unit ball. -/
def LossB (D : ℕ) : Set (Euc D → ℝ) :=
  {f | ConvexOn ℝ (closedBall (0 : Euc D) 1) f ∧ LipschitzOnWith 1 f (closedBall (0 : Euc D) 1)}

/-- The minimum over the closed unit ball. -/
noncomputable def minB {D : ℕ} (f : Euc D → ℝ) : ℝ := sInf (f '' closedBall (0 : Euc D) 1)

/-- The excess of a play at `x`, which is physically played at `retr x`. -/
noncomputable def excess {D : ℕ} (f : Euc D → ℝ) (x : Euc D) : ℝ := f (retr x) - minB f

/-- The value a physical read of `f` at `x` returns before noise. -/
noncomputable def physOracle {D : ℕ} (f : Euc D → ℝ) (x : Euc D) : ℝ := f (retr x)

/-- The physical bill of a play at `x`: its excess (nonnegative on `LossB D`). -/
noncomputable def physBill {D : ℕ} (f : Euc D → ℝ) (x : Euc D) : ENNReal := ENNReal.ofReal (excess f x)

/-- The radial penalty of Lemma 2.2 of the paper at `L = 1`. -/
noncomputable def betaR (t : ℝ) : ℝ := 2 * (t - 1) + (t - 1) ^ 2 / (2 * t)

/-- The radial extension of Lemma 2.2 of the paper at `L = ρ = 1`. -/
noncomputable def ext {D : ℕ} (f : Euc D → ℝ) (x : Euc D) : ℝ := f (retr x) + betaR (max 1 ‖x‖)

/-- The law of the noise sequence: i.i.d. `N(0, 1)`. -/
noncomputable def noise : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1

instance : IsProbabilityMeasure noise := by unfold noise; infer_instance

end BcoDim.Lib.Bandit
