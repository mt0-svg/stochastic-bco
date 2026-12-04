/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.Spec
public import Mathlib.Tactic.Lemma

/-!
# Dual averaging: the closed form of the iterate

The iteration `X (t+1) = X t - (X t - a + γ t)/(t + ts)` from `X 1 = 0` satisfies
`(t + ts) X (t+1) = t a - ∑_{s ≤ t} γ s`, the dual averaging identity of Nesterov (2009).
The proof is an induction on `t`.
-/

public section

namespace BcoDim.Lib

/-- Scaling `x - k⁻¹ y` by a nonzero scalar `k` gives `k x - y`. -/
private lemma smul_sub_inv_smul {E : Type} [AddCommGroup E] [Module ℝ E] {k : ℝ} (hk : k ≠ 0)
    (x y : E) : k • (x - k⁻¹ • y) = k • x - y := by
  rw [smul_sub, smul_inv_smul₀ hk]

/-- Dual averaging: the iteration `X (t+1) = X t - (X t - a + γ t)/(t + ts)` from `X 1 = 0`
satisfies `(t + ts) X (t+1) = t a - ∑_{s ≤ t} γ s`. -/
theorem smul_iterate_eq_dualAverage : DualAveragingSpec := by
  intro E _ _ a γ X ts h1 hrec t ht
  induction t, ht using Nat.le_induction with
  | base =>
    have hk : ((1 + ts : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Finset.Icc_self, Finset.sum_singleton, hrec 1 le_rfl, smul_sub_inv_smul hk, h1,
      Nat.cast_one, one_smul, smul_zero]
    abel
  | succ t ht ih =>
    have hc : ((t + 1 + ts : ℕ) : ℝ) = ((t + ts : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    have hk : ((t + 1 + ts : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hrec (t + 1) (by omega), smul_sub_inv_smul hk, Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1),
      hc, add_smul, one_smul, ih, Nat.cast_add, Nat.cast_one]
    module

end BcoDim.Lib
