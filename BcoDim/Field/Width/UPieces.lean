/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.UPieces
public import BcoDim.Field.Width.UStep
public import BcoDim.Field.Anchor.Learner.Bias

@[expose] public section

/-!
# Lemma C.4 of the paper under a field noise: the pieces at one frozen state

The declarations of `BcoDim/Width/UPieces.lean` that read the law of a round, ported from `nuN d ν₀` to `nuF d κ` for a
noise law `κ : NoiseLaw (Euc d)` (`BcoDim/Field/Anchor/Setting.lean`): the integrability of the untruncated increment,
the truncation bound `ν(J = 0) ≤ n⁻³`, the truncation bias and the mean of `u`. The two Fubini steps that used the
product structure of `nuN d ν₀` are the F lemmas of the bias file (`BcoDim.Anchor.integral_nu_fstF`,
`BcoDim.Anchor.integrable_nu_fstF`), which need the integrand to be measurable (`by fun_prop`) or integrable. Every
deterministic declaration of the N3 file is used under its original name.
-/

open MeasureTheory ProbabilityTheory Real Finset ContinuousLinearMap
open scoped RealInnerProductSpace
open BcoDim.Anchor

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Probability

namespace BcoDim.Width

variable {d : ℕ}

variable (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ) (s : LGState d) (xs : Euc d) (κ : NoiseLaw (Euc d))

theorem integrable_xClF {φ : Euc d → ℝ} (hφ : Continuous φ) (hD : 0 ≤ p.Dmax) (hW : 0 ≤ p.Wmax) (hk : 0 ≤ kap p)
    (hl : 0 ≤ p.lam) (he : 0 ≤ p.eta) (hα : ‖alV s xs‖ ≤ p.D1) :
    Integrable (fun q : Euc d × ℝ => xCl p φ σ t s xs q.1 q.2) (nuF d κ) :=
  Integrable.of_bound (measurable_xCl p σ t s xs hφ).aestronglyMeasurable _
    (ae_of_all _ fun q => norm_xCl_le p φ σ t s xs hD hW hk hl he hα q.1 q.2)

/-- **The truncation**: `ν(J = 0) ≤ n⁻³`. -/
theorem integral_one_sub_jInd_leF (n : ℕ) (hn : 1 ≤ n) :
    ∫ q, (1 - jInd n s xs q.1) ∂(nuF d κ) ≤ 1 / (n : ℝ) ^ 3 := by
  have hJm := measurable_jInd n s xs
  by_cases hα : alV s xs = 0
  · have h0 : ∀ w, jInd n s xs w = 1 := fun w => by simp [jInd, hα]
    simp only [h0, sub_self, integral_zero]
    positivity
  have hpos : 0 < ‖alV s xs‖ := norm_pos_iff.2 hα
  set A : Set ℝ := {x | sJ n ≤ |x|} with hA
  have hAm : MeasurableSet A := measurableSet_le measurable_const measurable_id.abs
  have hGm : Measurable (fun q : Euc d × ℝ => ⟪q.1, alV s xs⟫ / ‖alV s xs‖) := by fun_prop
  have hle : ∀ q : Euc d × ℝ, 1 - jInd n s xs q.1 ≤
      ((fun q : Euc d × ℝ => ⟪q.1, alV s xs⟫ / ‖alV s xs‖) ⁻¹' A).indicator 1 q := by
    intro q
    unfold jInd
    split_ifs with hJ
    · rw [sub_self]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) q
    · have hmem : q ∈ (fun q : Euc d × ℝ => ⟪q.1, alV s xs⟫ / ‖alV s xs‖) ⁻¹' A := by
        change sJ n ≤ |⟪q.1, alV s xs⟫ / ‖alV s xs‖|
        rw [abs_div, abs_of_pos hpos, le_div_iff₀ hpos, real_inner_comm]
        exact (not_le.mp hJ).le
      rw [Set.indicator_of_mem hmem, Pi.one_apply, sub_zero]
  have hint1 : Integrable (fun q : Euc d × ℝ => 1 - jInd n s xs q.1) (nuF d κ) :=
    Integrable.of_bound (measurable_const.sub (hJm.comp measurable_fst)).aestronglyMeasurable 1
      (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [(jInd_mem s xs n q.1).1, (jInd_mem s xs n q.1).2])
  have hint2 : Integrable (((fun q : Euc d × ℝ => ⟪q.1, alV s xs⟫ / ‖alV s xs‖) ⁻¹' A).indicator 1) (nuF d κ) :=
    (integrable_const (1 : ℝ)).indicator (hGm hAm)
  calc ∫ q, (1 - jInd n s xs q.1) ∂(nuF d κ)
      ≤ ∫ q, ((fun q : Euc d × ℝ => ⟪q.1, alV s xs⟫ / ‖alV s xs‖) ⁻¹' A).indicator 1 q ∂(nuF d κ) :=
        integral_mono hint1 hint2 hle
    _ = (nuF d κ).real ((fun q : Euc d × ℝ => ⟪q.1, alV s xs⟫ / ‖alV s xs‖) ⁻¹' A) := integral_indicator_one (hGm hAm)
    _ = (gaussianReal 0 1).real A := by
        rw [← map_nu_inner_divF κ hα, measureReal_def, measureReal_def, Measure.map_apply hGm hAm]
    _ ≤ 2 * exp (-sJ n ^ 2 / 2) := gaussianReal_abs_ge_le (sJ_nonneg n)
    _ = 1 / (n : ℝ) ^ 3 := two_mul_exp_neg_sJ_sq n hn

/-- **The truncation bias**: `|⟨ν, E[(1 - J) X]⟩| ≤ X̄ ‖S ν‖ / n³`. -/
theorem abs_inner_integral_tail_leF {φ : Euc d → ℝ} (hφ : Continuous φ) (hD : 0 ≤ p.Dmax) (hW : 0 ≤ p.Wmax)
    (hk : 0 ≤ kap p) (hl : 0 ≤ p.lam) (he : 0 ≤ p.eta) (hα : ‖alV s xs‖ ≤ p.D1) (hn : 1 ≤ p.n) (ν : Euc d) :
    |⟪ν, ∫ q, (1 - jInd p.n s xs q.1) • xCl p φ σ t s xs q.1 q.2 ∂(nuF d κ)⟫| ≤
      xBar p * ‖s.S ν‖ / (p.n : ℝ) ^ 3 := by
  have hD1 : 0 ≤ p.D1 := (norm_nonneg _).trans hα
  have hX : 0 ≤ xBar p := by unfold xBar; positivity
  have hJm := measurable_jInd p.n s xs
  have hm : Measurable (fun q : Euc d × ℝ => (1 - jInd p.n s xs q.1) • xCl p φ σ t s xs q.1 q.2) :=
    (measurable_const.sub (hJm.comp measurable_fst)).smul (measurable_xCl p σ t s xs hφ)
  have hint : Integrable (fun q : Euc d × ℝ => (1 - jInd p.n s xs q.1) • xCl p φ σ t s xs q.1 q.2) (nuF d κ) :=
    Integrable.of_bound hm.aestronglyMeasurable (xBar p * ‖s.S‖) (ae_of_all _ fun q => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (jInd_mem s xs p.n q.1).1]
      calc (1 - jInd p.n s xs q.1) * ‖xCl p φ σ t s xs q.1 q.2‖ ≤ 1 * ‖xCl p φ σ t s xs q.1 q.2‖ :=
            mul_le_mul_of_nonneg_right (jInd_mem s xs p.n q.1).2 (norm_nonneg _)
        _ ≤ xBar p * ‖s.S‖ := by
            rw [one_mul]
            exact norm_xCl_le p φ σ t s xs hD hW hk hl he hα q.1 q.2)
  have hint1 : Integrable (fun q : Euc d × ℝ => 1 - jInd p.n s xs q.1) (nuF d κ) :=
    Integrable.of_bound (measurable_const.sub (hJm.comp measurable_fst)).aestronglyMeasurable 1
      (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [(jInd_mem s xs p.n q.1).1, (jInd_mem s xs p.n q.1).2])
  rw [← integral_inner hint ν]
  calc |∫ q, ⟪ν, (1 - jInd p.n s xs q.1) • xCl p φ σ t s xs q.1 q.2⟫ ∂(nuF d κ)|
      ≤ ∫ q, |⟪ν, (1 - jInd p.n s xs q.1) • xCl p φ σ t s xs q.1 q.2⟫| ∂(nuF d κ) := abs_integral_le_integral_abs
    _ ≤ ∫ q, xBar p * ‖s.S ν‖ * (1 - jInd p.n s xs q.1) ∂(nuF d κ) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun q => abs_nonneg _) (hint1.const_mul _)
          (ae_of_all _ fun q => ?_)
        simp only
        rw [inner_smul_right, abs_mul, abs_of_nonneg (jInd_mem s xs p.n q.1).1, mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_inner_xCl_le p φ σ t s xs hD hW hk hl he hα q.1 q.2 ν)
          (jInd_mem s xs p.n q.1).1
    _ = xBar p * ‖s.S ν‖ * ∫ q, (1 - jInd p.n s xs q.1) ∂(nuF d κ) := integral_const_mul _ _
    _ ≤ xBar p * ‖s.S ν‖ * (1 / (p.n : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left (integral_one_sub_jInd_leF s xs κ p.n hn) (by positivity)
    _ = xBar p * ‖s.S ν‖ / (p.n : ℝ) ^ 3 := by ring

/-- **The mean of `u`**: with `S A = I`, `|⟨ν, E u⟩| ≤ κηλ D_max² · 2d · ‖S ν‖`. -/
theorem abs_inner_integral_uVec_leF (hSA : ∀ x, s.S (s.A x) = x) (hD : 0 ≤ p.Dmax) (hk : 0 ≤ kap p)
    (hl : 0 ≤ p.lam) (he : 0 ≤ p.eta) (hd : 1 ≤ d) (ν : Euc d) :
    |⟪ν, ∫ q, uVec p φ σ t s q.1 q.2 ∂(nuF d κ)⟫| ≤ kap p * p.eta * p.lam * p.Dmax ^ 2 * (2 * d) * ‖s.S ν‖ := by
  have hc : 0 ≤ kap p * p.eta * p.lam := by positivity
  by_cases hint : Integrable (fun q : Euc d × ℝ => uVec p φ σ t s q.1 q.2) (nuF d κ)
  swap
  · rw [integral_undef hint, inner_zero_right, abs_zero]
    positivity
  rw [← integral_inner hint ν]
  have hup := integrable_nu_fstF κ ((integrable_abs_norm_sq_sub_one_mul_abs_inner (s.S ν)).const_mul
    (kap p * p.eta * p.lam * p.Dmax ^ 2))
  calc |∫ q, ⟪ν, uVec p φ σ t s q.1 q.2⟫ ∂(nuF d κ)|
      ≤ ∫ q, |⟪ν, uVec p φ σ t s q.1 q.2⟫| ∂(nuF d κ) := abs_integral_le_integral_abs
    _ ≤ ∫ q, kap p * p.eta * p.lam * p.Dmax ^ 2 * (|‖q.1‖ ^ 2 - 1| * |⟪q.1, s.S ν⟫|) ∂(nuF d κ) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun q => abs_nonneg _) hup (ae_of_all _ fun q => ?_)
        simp only
        rw [inner_uVec p φ σ t hSA, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hc, abs_pow]
        have hDa := abs_rdD_le p hD φ σ t s q.1 q.2
        have hD2 : |rdD p φ σ t s q.1 q.2| ^ 2 ≤ p.Dmax ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hDa 2
        have h0 : 0 ≤ |‖q.1‖ ^ 2 - 1| * |⟪q.1, s.S ν⟫| := by positivity
        calc kap p * p.eta * p.lam * |rdD p φ σ t s q.1 q.2| ^ 2 * |‖q.1‖ ^ 2 - 1| * |⟪q.1, s.S ν⟫|
            = kap p * p.eta * p.lam * |rdD p φ σ t s q.1 q.2| ^ 2 * (|‖q.1‖ ^ 2 - 1| * |⟪q.1, s.S ν⟫|) := by ring
          _ ≤ kap p * p.eta * p.lam * p.Dmax ^ 2 * (|‖q.1‖ ^ 2 - 1| * |⟪q.1, s.S ν⟫|) := by gcongr
    _ = kap p * p.eta * p.lam * p.Dmax ^ 2 * ∫ w, |‖w‖ ^ 2 - 1| * |⟪w, s.S ν⟫| ∂(gam d) := by
        rw [integral_const_mul,
          integral_nu_fstF κ (by fun_prop : Continuous fun w : Euc d => |‖w‖ ^ 2 - 1| * |⟪w, s.S ν⟫|).aestronglyMeasurable]
    _ ≤ kap p * p.eta * p.lam * p.Dmax ^ 2 * (2 * d * ‖s.S ν‖) :=
        mul_le_mul_of_nonneg_left (integral_abs_norm_sq_sub_one_mul_abs_inner_le hd (s.S ν)) (by positivity)
    _ = kap p * p.eta * p.lam * p.Dmax ^ 2 * (2 * d) * ‖s.S ν‖ := by ring

end BcoDim.Width
