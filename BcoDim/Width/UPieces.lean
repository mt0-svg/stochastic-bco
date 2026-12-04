/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Learner.Read
public import BcoDim.Width.UStep

@[expose] public section

/-!
# Lemma C.4 of the paper: the pieces at one frozen state

Step (iii) of Lemma C.4 of the paper for one frozen state `s` with `‖α‖ ≤ D₁`, `α = S(μ - x⋆)`.

* The increment without truncation: `|⟨ν, X⟩| ≤ X̄ ‖S ν‖` (`abs_inner_xCl_le`), the paper's `X̄`
  `= D_max(W_max(η + κλ W_max D₁ + κηλ D_max(W_max² + 1)) + κλ D₁)` (`xBar`).
* The truncation: `ν(J = 0) ≤ n⁻³` (`integral_one_sub_jInd_le`, the Gaussian tail `2e^{-s²/2}` at `s = s_J`), so the
  truncation bias has `|⟨ν, E[(1 - J) X]⟩| ≤ X̄ ‖S ν‖ / n³` (`abs_inner_integral_tail_le`).
* The mean of `u`: with `S A = I`, `u = -κηλ D² (‖w‖² - 1) Sᵀ w` (`inner_uVec`), and
  `|⟨ν, E u⟩| ≤ κηλ D_max² · 2d · ‖S ν‖` (`abs_inner_integral_uVec_le`): the paper's `m_d/2` is replaced by `2d`, from
  `E[|‖W‖² - 1| |⟨W, β⟩|] ≤ 2d ‖β‖` (`integral_abs_norm_sq_sub_one_mul_abs_inner_le`, by the arithmetic and geometric
  means and `E(‖W‖² - 1)² = d² + 1`, from `BcoDim.Vendor.AdversarialBco.Body.gauss_moments`).
-/

open MeasureTheory ProbabilityTheory Real Finset ContinuousLinearMap
open scoped RealInnerProductSpace
open BcoDim.Anchor

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Width

variable {d : ℕ}

/-! ## Gaussian facts -/

theorem integral_nuN_fst (ν₀ : ProbabilityMeasure ℝ) (f : Euc d → ℝ) : ∫ q, f q.1 ∂(nuN d ν₀) = ∫ w, f w ∂(gam d) := by
  change ∫ q, f q.1 ∂((gam d).prod (ν₀ : Measure ℝ)) = _
  rw [integral_fun_fst]
  simp

theorem integrable_nuN_fst (ν₀ : ProbabilityMeasure ℝ) {f : Euc d → ℝ} (hf : Integrable f (gam d)) :
    Integrable (fun q : Euc d × ℝ => f q.1) (nuN d ν₀) := by
  change Integrable _ ((gam d).prod (ν₀ : Measure ℝ))
  exact hf.comp_fst _

theorem hasSubgaussianMGF_gaussianReal_std : HasSubgaussianMGF (fun x : ℝ => x) 1 (gaussianReal 0 1) := by
  refine ⟨fun t => integrable_exp_mul_gaussianReal t, fun t => ?_⟩
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  change mgf id (gaussianReal 0 1) t ≤ _
  rw [h]
  simp

/-- The Gaussian tail: `P(|G| ≥ r) ≤ 2 e^{-r²/2}`. -/
theorem gaussianReal_abs_ge_le {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal 0 1).real {x | r ≤ |x|} ≤ 2 * exp (-r ^ 2 / 2) := by
  have h := subG_abs_tail hasSubgaussianMGF_gaussianReal_std hr
  simpa using h

theorem two_mul_exp_neg_sJ_sq (n : ℕ) (hn : 1 ≤ n) : 2 * exp (-sJ n ^ 2 / 2) = 1 / (n : ℝ) ^ 3 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn'
  have hpos : 0 < 2 * (n : ℝ) ^ 3 := by positivity
  have hlog : 0 ≤ log (2 * (n : ℝ) ^ 3) := log_nonneg (by linarith)
  rw [sJ, sq_sqrt (by positivity), show -(2 * log (2 * (n : ℝ) ^ 3)) / 2 = -log (2 * (n : ℝ) ^ 3) by ring,
    exp_neg, exp_log hpos]
  field_simp

theorem integrable_norm_sq_sub_sq (c : ℝ) : Integrable (fun w : Euc d => (‖w‖ ^ 2 - c) ^ 2) (gam d) := by
  have h := ((integrable_norm_pow_gam (d := d) 4).sub ((integrable_norm_pow_gam (d := d) 2).const_mul (2 * c))).add
    (integrable_const (μ := gam d) (c ^ 2))
  refine h.congr (ae_of_all _ fun w => ?_)
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- `E(‖W‖² - 1)² = d² + 1`. -/
theorem integral_norm_sq_sub_one_sq : ∫ w, (‖w‖ ^ 2 - 1) ^ 2 ∂(gam d) = (d : ℝ) ^ 2 + 1 := by
  have h2 : ∫ w, (‖w‖ ^ 2 - ((d : ℝ) + 1)) ^ 2 ∂(gam d) = 2 * (d : ℝ) + 1 := by
    rw [← (BcoDim.Vendor.AdversarialBco.Body.gauss_moments d).2]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only
    ring
  have e : (fun w : Euc d => (‖w‖ ^ 2 - 1) ^ 2) =
      fun w => ((‖w‖ ^ 2 - ((d : ℝ) + 1)) ^ 2 + (2 * d) * ‖w‖ ^ 2) + (-(2 * d * (d + 1)) + (d : ℝ) ^ 2) := by
    funext w
    ring
  have hi1 := integrable_norm_sq_sub_sq (d := d) ((d : ℝ) + 1)
  have hi2 := (integrable_norm_pow_gam (d := d) 2).const_mul (2 * (d : ℝ))
  have hi12 : Integrable (fun w : Euc d => (‖w‖ ^ 2 - ((d : ℝ) + 1)) ^ 2 + (2 * d) * ‖w‖ ^ 2) (gam d) := hi1.add hi2
  rw [e, integral_add hi12 (integrable_const _), integral_add hi1 hi2, integral_const_mul, h2,
    integral_norm_sq_gam, integral_const]
  simp
  ring

theorem integrable_abs_norm_sq_sub_one_mul_abs_inner (β : Euc d) :
    Integrable (fun w : Euc d => |‖w‖ ^ 2 - 1| * |⟪w, β⟫|) (gam d) := by
  have hA := integrable_norm_sq_sub_sq (d := d) 1
  have hB : Integrable (fun w : Euc d => ⟪w, β⟫ ^ 2) (gam d) :=
    (integrable_inner_mul_inner_gam β β).congr (ae_of_all _ fun w => by simp only; ring)
  refine (hA.add hB).mono' (by fun_prop) (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_abs, Pi.add_apply]
  nlinarith [sq_nonneg (|‖w‖ ^ 2 - 1| - |⟪w, β⟫|), sq_abs (‖w‖ ^ 2 - 1), sq_abs ⟪w, β⟫,
    abs_nonneg (‖w‖ ^ 2 - 1), abs_nonneg ⟪w, β⟫]

/-- `E[|‖W‖² - 1| |⟨W, β⟩|] ≤ 2d ‖β‖`. -/
theorem integral_abs_norm_sq_sub_one_mul_abs_inner_le (hd : 1 ≤ d) (β : Euc d) :
    ∫ w, |‖w‖ ^ 2 - 1| * |⟪w, β⟫| ∂(gam d) ≤ 2 * d * ‖β‖ := by
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  by_cases hβ : β = 0
  · simp [hβ]
  have hc : 0 < ‖β‖ := norm_pos_iff.2 hβ
  set c := ‖β‖ with hcdef
  have hA := integrable_norm_sq_sub_sq (d := d) 1
  have hB : Integrable (fun w : Euc d => ⟪w, β⟫ ^ 2) (gam d) :=
    (integrable_inner_mul_inner_gam β β).congr (ae_of_all _ fun w => by simp only; ring)
  have hBint : ∫ w, ⟪w, β⟫ ^ 2 ∂(gam d) = c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← integral_inner_mul_inner_gam β β]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only
    ring
  have hsum : Integrable (fun w : Euc d => c / (4 * d) * (‖w‖ ^ 2 - 1) ^ 2 + d / c * ⟪w, β⟫ ^ 2) (gam d) :=
    (hA.const_mul _).add (hB.const_mul _)
  have hpt : ∀ w : Euc d, |‖w‖ ^ 2 - 1| * |⟪w, β⟫| ≤ c / (4 * d) * (‖w‖ ^ 2 - 1) ^ 2 + d / c * ⟪w, β⟫ ^ 2 := by
    intro w
    have hx : (‖w‖ ^ 2 - 1) ^ 2 = |‖w‖ ^ 2 - 1| ^ 2 := (sq_abs _).symm
    have hy : ⟪w, β⟫ ^ 2 = |⟪w, β⟫| ^ 2 := (sq_abs _).symm
    rw [hx, hy]
    set x := |‖w‖ ^ 2 - 1|
    set y := |⟪w, β⟫|
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_add_div _ _ (by positivity) hc.ne', le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (x * c - 2 * d * y)]
  calc ∫ w, |‖w‖ ^ 2 - 1| * |⟪w, β⟫| ∂(gam d)
      ≤ ∫ w, (c / (4 * d) * (‖w‖ ^ 2 - 1) ^ 2 + d / c * ⟪w, β⟫ ^ 2) ∂(gam d) :=
        integral_mono_of_nonneg (ae_of_all _ fun w => by positivity) hsum (ae_of_all _ hpt)
    _ = c / (4 * d) * ((d : ℝ) ^ 2 + 1) + d / c * c ^ 2 := by
        rw [integral_add (hA.const_mul _) (hB.const_mul _), integral_const_mul, integral_const_mul,
          integral_norm_sq_sub_one_sq, hBint]
    _ ≤ c / (4 * d) * (4 * (d : ℝ) ^ 2) + d / c * c ^ 2 := by
        gcongr
        nlinarith
    _ = 2 * d * c := by
        field_simp
        ring

/-! ## The frozen state -/

/-- `X̄ = D_max(W_max(η + κλ W_max D₁ + κηλ D_max(W_max² + 1)) + κλ D₁)`, the bound of the untruncated increment. -/
noncomputable def xBar (p : LGPar d) : ℝ :=
  p.Dmax * (p.Wmax * (p.eta + kap p * p.lam * (p.Wmax * p.D1) +
    kap p * p.eta * p.lam * (p.Dmax * (p.Wmax ^ 2 + 1))) + kap p * p.lam * p.D1)

variable (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ) (s : LGState d) (xs : Euc d) (ν₀ : ProbabilityMeasure ℝ)

/-- `|⟨ν, X⟩| ≤ X̄ ‖S ν‖` for the increment without truncation. -/
theorem abs_inner_xCl_le (hD : 0 ≤ p.Dmax) (hW : 0 ≤ p.Wmax) (hk : 0 ≤ kap p) (hl : 0 ≤ p.lam) (he : 0 ≤ p.eta)
    (hα : ‖alV s xs‖ ≤ p.D1) (w : Euc d) (z : ℝ) (ν : Euc d) :
    |⟪ν, xCl p φ σ t s xs w z⟫| ≤ xBar p * ‖s.S ν‖ := by
  have hD1 : 0 ≤ p.D1 := (norm_nonneg _).trans hα
  have hX : 0 ≤ xBar p := by unfold xBar; positivity
  by_cases h0 : rdD p φ σ t s w z = 0
  · rw [xCl_of_rdD_eq_zero p φ σ t s xs h0, inner_zero_right, abs_zero]
    positivity
  have hw := norm_le_Wmax_of_rdD p h0
  rw [inner_xCl]
  obtain ⟨D, hDdef⟩ : ∃ D, D = rdD p φ σ t s w z := ⟨_, rfl⟩
  rw [← hDdef]
  have hDa : |D| ≤ p.Dmax := hDdef ▸ abs_rdD_le p hD φ σ t s w z
  have hDW : |D| * |‖w‖ ^ 2 - 1| ≤ p.Dmax * (p.Wmax ^ 2 + 1) := hDdef ▸ abs_rdD_mul_le p φ σ t s hD w z
  have hc : |⟪w, alV s xs⟫| ≤ p.Wmax * p.D1 :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hw hα (norm_nonneg _) hW)
  have hwS : |⟪w, s.S ν⟫| ≤ p.Wmax * ‖s.S ν‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  have hc' : |⟪s.S ν, alV s xs⟫| ≤ ‖s.S ν‖ * p.D1 :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hα (norm_nonneg _))
  have hF : |xFac p φ σ t s xs w z| ≤
      p.eta + kap p * p.lam * |⟪w, alV s xs⟫| + kap p * p.eta * p.lam * (|D| * |‖w‖ ^ 2 - 1|) := by
    unfold xFac
    rw [← hDdef]
    have e1 : |-p.eta + kap p * p.lam * ⟪w, alV s xs⟫| ≤ p.eta + kap p * p.lam * |⟪w, alV s xs⟫| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_of_nonneg he, abs_mul, abs_of_nonneg (mul_nonneg hk hl)]
    have e2 : |kap p * p.eta * p.lam * D * (‖w‖ ^ 2 - 1)| =
        kap p * p.eta * p.lam * (|D| * |‖w‖ ^ 2 - 1|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ kap p * p.eta * p.lam)]
      ring
    refine (abs_sub _ _).trans ?_
    rw [e2]
    linarith
  have hFb : 0 ≤ p.eta + kap p * p.lam * (p.Wmax * p.D1) + kap p * p.eta * p.lam * (p.Dmax * (p.Wmax ^ 2 + 1)) := by
    positivity
  have hF' : |xFac p φ σ t s xs w z| ≤
      p.eta + kap p * p.lam * (p.Wmax * p.D1) + kap p * p.eta * p.lam * (p.Dmax * (p.Wmax ^ 2 + 1)) := by
    refine hF.trans ?_
    gcongr
  have hkl : 0 ≤ kap p * p.lam := mul_nonneg hk hl
  calc |D * xFac p φ σ t s xs w z * ⟪w, s.S ν⟫ - kap p * p.lam * D * ⟪s.S ν, alV s xs⟫| ≤
      |D * xFac p φ σ t s xs w z * ⟪w, s.S ν⟫| + |kap p * p.lam * D * ⟪s.S ν, alV s xs⟫| := abs_sub _ _
    _ = |D| * |xFac p φ σ t s xs w z| * |⟪w, s.S ν⟫| + kap p * p.lam * |D| * |⟪s.S ν, alV s xs⟫| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hk, abs_of_nonneg hl]
    _ ≤ p.Dmax * (p.eta + kap p * p.lam * (p.Wmax * p.D1) +
          kap p * p.eta * p.lam * (p.Dmax * (p.Wmax ^ 2 + 1))) * (p.Wmax * ‖s.S ν‖) +
        kap p * p.lam * p.Dmax * (‖s.S ν‖ * p.D1) := by
        gcongr
    _ = xBar p * ‖s.S ν‖ := by unfold xBar; ring

theorem norm_xCl_le (hD : 0 ≤ p.Dmax) (hW : 0 ≤ p.Wmax) (hk : 0 ≤ kap p) (hl : 0 ≤ p.lam) (he : 0 ≤ p.eta)
    (hα : ‖alV s xs‖ ≤ p.D1) (w : Euc d) (z : ℝ) :
    ‖xCl p φ σ t s xs w z‖ ≤ xBar p * ‖s.S‖ := by
  have hD1 : 0 ≤ p.D1 := (norm_nonneg _).trans hα
  have hX : 0 ≤ xBar p := by unfold xBar; positivity
  set v := xCl p φ σ t s xs w z
  have h1 := abs_inner_xCl_le p φ σ t s xs hD hW hk hl he hα w z v
  have h4 : ‖v‖ ^ 2 ≤ xBar p * ‖s.S‖ * ‖v‖ := by
    rw [← real_inner_self_eq_norm_sq]
    calc ⟪v, v⟫ ≤ |⟪v, v⟫| := le_abs_self _
      _ ≤ xBar p * ‖s.S v‖ := h1
      _ ≤ xBar p * (‖s.S‖ * ‖v‖) := mul_le_mul_of_nonneg_left (s.S.le_opNorm v) hX
      _ = xBar p * ‖s.S‖ * ‖v‖ := by ring
  by_cases hv : ‖v‖ = 0
  · rw [hv]
    positivity
  · have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
    nlinarith

theorem measurable_xCl {φ : Euc d → ℝ} (hφ : Continuous φ) :
    Measurable (fun q : Euc d × ℝ => xCl p φ σ t s xs q.1 q.2) := by
  have hD := measurable_rdD p hφ σ t s
  unfold xCl xFac
  fun_prop

theorem integrable_xCl {φ : Euc d → ℝ} (hφ : Continuous φ) (hD : 0 ≤ p.Dmax) (hW : 0 ≤ p.Wmax) (hk : 0 ≤ kap p)
    (hl : 0 ≤ p.lam) (he : 0 ≤ p.eta) (hα : ‖alV s xs‖ ≤ p.D1) :
    Integrable (fun q : Euc d × ℝ => xCl p φ σ t s xs q.1 q.2) (nuN d ν₀) :=
  Integrable.of_bound (measurable_xCl p σ t s xs hφ).aestronglyMeasurable _
    (ae_of_all _ fun q => norm_xCl_le p φ σ t s xs hD hW hk hl he hα q.1 q.2)

theorem jInd_mem (n : ℕ) (w : Euc d) : 0 ≤ 1 - jInd n s xs w ∧ 1 - jInd n s xs w ≤ 1 := by
  unfold jInd
  split_ifs <;> norm_num

/-- **The truncation**: `ν(J = 0) ≤ n⁻³`. -/
theorem integral_one_sub_jInd_le (n : ℕ) (hn : 1 ≤ n) :
    ∫ q, (1 - jInd n s xs q.1) ∂(nuN d ν₀) ≤ 1 / (n : ℝ) ^ 3 := by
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
  have hint1 : Integrable (fun q : Euc d × ℝ => 1 - jInd n s xs q.1) (nuN d ν₀) :=
    Integrable.of_bound (measurable_const.sub (hJm.comp measurable_fst)).aestronglyMeasurable 1
      (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [(jInd_mem s xs n q.1).1, (jInd_mem s xs n q.1).2])
  have hint2 : Integrable (((fun q : Euc d × ℝ => ⟪q.1, alV s xs⟫ / ‖alV s xs‖) ⁻¹' A).indicator 1) (nuN d ν₀) :=
    (integrable_const (1 : ℝ)).indicator (hGm hAm)
  calc ∫ q, (1 - jInd n s xs q.1) ∂(nuN d ν₀)
      ≤ ∫ q, ((fun q : Euc d × ℝ => ⟪q.1, alV s xs⟫ / ‖alV s xs‖) ⁻¹' A).indicator 1 q ∂(nuN d ν₀) :=
        integral_mono hint1 hint2 hle
    _ = (nuN d ν₀).real ((fun q : Euc d × ℝ => ⟪q.1, alV s xs⟫ / ‖alV s xs‖) ⁻¹' A) := integral_indicator_one (hGm hAm)
    _ = (gaussianReal 0 1).real A := by
        rw [← map_nu_inner_div ν₀ hα, measureReal_def, measureReal_def, Measure.map_apply hGm hAm]
    _ ≤ 2 * exp (-sJ n ^ 2 / 2) := gaussianReal_abs_ge_le (sJ_nonneg n)
    _ = 1 / (n : ℝ) ^ 3 := two_mul_exp_neg_sJ_sq n hn

/-- **The truncation bias**: `|⟨ν, E[(1 - J) X]⟩| ≤ X̄ ‖S ν‖ / n³`. -/
theorem abs_inner_integral_tail_le {φ : Euc d → ℝ} (hφ : Continuous φ) (hD : 0 ≤ p.Dmax) (hW : 0 ≤ p.Wmax)
    (hk : 0 ≤ kap p) (hl : 0 ≤ p.lam) (he : 0 ≤ p.eta) (hα : ‖alV s xs‖ ≤ p.D1) (hn : 1 ≤ p.n) (ν : Euc d) :
    |⟪ν, ∫ q, (1 - jInd p.n s xs q.1) • xCl p φ σ t s xs q.1 q.2 ∂(nuN d ν₀)⟫| ≤
      xBar p * ‖s.S ν‖ / (p.n : ℝ) ^ 3 := by
  have hD1 : 0 ≤ p.D1 := (norm_nonneg _).trans hα
  have hX : 0 ≤ xBar p := by unfold xBar; positivity
  have hJm := measurable_jInd p.n s xs
  have hm : Measurable (fun q : Euc d × ℝ => (1 - jInd p.n s xs q.1) • xCl p φ σ t s xs q.1 q.2) :=
    (measurable_const.sub (hJm.comp measurable_fst)).smul (measurable_xCl p σ t s xs hφ)
  have hint : Integrable (fun q : Euc d × ℝ => (1 - jInd p.n s xs q.1) • xCl p φ σ t s xs q.1 q.2) (nuN d ν₀) :=
    Integrable.of_bound hm.aestronglyMeasurable (xBar p * ‖s.S‖) (ae_of_all _ fun q => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (jInd_mem s xs p.n q.1).1]
      calc (1 - jInd p.n s xs q.1) * ‖xCl p φ σ t s xs q.1 q.2‖ ≤ 1 * ‖xCl p φ σ t s xs q.1 q.2‖ :=
            mul_le_mul_of_nonneg_right (jInd_mem s xs p.n q.1).2 (norm_nonneg _)
        _ ≤ xBar p * ‖s.S‖ := by
            rw [one_mul]
            exact norm_xCl_le p φ σ t s xs hD hW hk hl he hα q.1 q.2)
  have hint1 : Integrable (fun q : Euc d × ℝ => 1 - jInd p.n s xs q.1) (nuN d ν₀) :=
    Integrable.of_bound (measurable_const.sub (hJm.comp measurable_fst)).aestronglyMeasurable 1
      (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [(jInd_mem s xs p.n q.1).1, (jInd_mem s xs p.n q.1).2])
  rw [← integral_inner hint ν]
  calc |∫ q, ⟪ν, (1 - jInd p.n s xs q.1) • xCl p φ σ t s xs q.1 q.2⟫ ∂(nuN d ν₀)|
      ≤ ∫ q, |⟪ν, (1 - jInd p.n s xs q.1) • xCl p φ σ t s xs q.1 q.2⟫| ∂(nuN d ν₀) := abs_integral_le_integral_abs
    _ ≤ ∫ q, xBar p * ‖s.S ν‖ * (1 - jInd p.n s xs q.1) ∂(nuN d ν₀) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun q => abs_nonneg _) (hint1.const_mul _)
          (ae_of_all _ fun q => ?_)
        simp only
        rw [inner_smul_right, abs_mul, abs_of_nonneg (jInd_mem s xs p.n q.1).1, mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_inner_xCl_le p φ σ t s xs hD hW hk hl he hα q.1 q.2 ν)
          (jInd_mem s xs p.n q.1).1
    _ = xBar p * ‖s.S ν‖ * ∫ q, (1 - jInd p.n s xs q.1) ∂(nuN d ν₀) := integral_const_mul _ _
    _ ≤ xBar p * ‖s.S ν‖ * (1 / (p.n : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left (integral_one_sub_jInd_le s xs ν₀ p.n hn) (by positivity)
    _ = xBar p * ‖s.S ν‖ / (p.n : ℝ) ^ 3 := by ring

variable {s} in
/-- With `S A = I`, `⟨ν, u⟩ = -κηλ D² (‖w‖² - 1) ⟨w, S ν⟩`. -/
theorem inner_uVec (hSA : ∀ x, s.S (s.A x) = x) (w : Euc d) (z : ℝ) (ν : Euc d) :
    ⟪ν, uVec p φ σ t s w z⟫ =
      -(kap p * p.eta * p.lam) * rdD p φ σ t s w z ^ 2 * (‖w‖ ^ 2 - 1) * ⟪w, s.S ν⟫ := by
  simp only [uVec, inner_smul_right]
  rw [sigma_rdG p φ σ t w z hSA, map_smul, inner_smul_right, inner_rdH, hSA w, real_inner_self_eq_norm_sq,
    real_inner_comm (s.S ν) w]
  ring

/-- **The mean of `u`**: with `S A = I`, `|⟨ν, E u⟩| ≤ κηλ D_max² · 2d · ‖S ν‖`. -/
theorem abs_inner_integral_uVec_le (hSA : ∀ x, s.S (s.A x) = x) (hD : 0 ≤ p.Dmax) (hk : 0 ≤ kap p)
    (hl : 0 ≤ p.lam) (he : 0 ≤ p.eta) (hd : 1 ≤ d) (ν : Euc d) :
    |⟪ν, ∫ q, uVec p φ σ t s q.1 q.2 ∂(nuN d ν₀)⟫| ≤ kap p * p.eta * p.lam * p.Dmax ^ 2 * (2 * d) * ‖s.S ν‖ := by
  have hc : 0 ≤ kap p * p.eta * p.lam := by positivity
  by_cases hint : Integrable (fun q : Euc d × ℝ => uVec p φ σ t s q.1 q.2) (nuN d ν₀)
  swap
  · rw [integral_undef hint, inner_zero_right, abs_zero]
    positivity
  rw [← integral_inner hint ν]
  have hup := integrable_nuN_fst ν₀ ((integrable_abs_norm_sq_sub_one_mul_abs_inner (s.S ν)).const_mul
    (kap p * p.eta * p.lam * p.Dmax ^ 2))
  calc |∫ q, ⟪ν, uVec p φ σ t s q.1 q.2⟫ ∂(nuN d ν₀)|
      ≤ ∫ q, |⟪ν, uVec p φ σ t s q.1 q.2⟫| ∂(nuN d ν₀) := abs_integral_le_integral_abs
    _ ≤ ∫ q, kap p * p.eta * p.lam * p.Dmax ^ 2 * (|‖q.1‖ ^ 2 - 1| * |⟪q.1, s.S ν⟫|) ∂(nuN d ν₀) := by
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
          integral_nuN_fst ν₀ (fun w : Euc d => |‖w‖ ^ 2 - 1| * |⟪w, s.S ν⟫|)]
    _ ≤ kap p * p.eta * p.lam * p.Dmax ^ 2 * (2 * d * ‖s.S ν‖) :=
        mul_le_mul_of_nonneg_left (integral_abs_norm_sq_sub_one_mul_abs_inner_le hd (s.S ν)) (by positivity)
    _ = kap p * p.eta * p.lam * p.Dmax ^ 2 * (2 * d) * ‖s.S ν‖ := by ring

end BcoDim.Width
