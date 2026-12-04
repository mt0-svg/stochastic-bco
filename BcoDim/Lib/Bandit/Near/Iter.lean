/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Near.Step
public import BcoDim.Lib.Bandit.N3.Calculus

@[expose] public section

/-!
# The expectation of one iteration of the near stage

For `f ∈ LossB D`, `e = ext f`: the two means of an iteration read `e (y ± σ W)` plus the noise, so the estimate is
`((e(y + σW) - e(y - σW) + ξ) / (2σ)) W` with `ξ = Σ_{t < 2m} wt t z t` (`grad_hist`), `ξ` of mean `0` and second
moment at most `2/m` under every noise sequence of the class N3 (`sum_wt_sq`, `integral_nz_sq_le`); averaging the
squared distance of the step over the noise (`integral_noise_step`) and
over `W` (`integral_gauss_step_le`, with Stein's first-order condition `smooth_sub_ge` and `E ‖W‖⁴ = D² + 2D`) gives

`E ‖y - η g - x°‖² ≤ ‖y - x°‖² - 2η (h y - h x°) + η² B²`,

and the bill of the iteration is at most `2m (h y - min f)` (`nearStep_ecost_le`).
-/

open MeasureTheory ProbabilityTheory Metric
open scoped RealInnerProductSpace NNReal

namespace BcoDim.Lib.Bandit

variable {D : ℕ}

namespace NearPar

variable (P : NearPar)

/-- The weight of round `t` in the noise of the estimate. -/
noncomputable def wt (t : ℕ) : ℝ := if t < P.m then 1 / P.m else -(1 / P.m)

/-- The noise of the estimate. -/
noncomputable def nz (z : ℕ → ℝ) : ℝ := ∑ t ∈ Finset.range (2 * P.m), P.wt t * z t

lemma sum_wt_sq (hm : 1 ≤ P.m) : ∑ t ∈ Finset.range (2 * P.m), P.wt t ^ 2 = 2 / P.m := by
  have hm' : (P.m : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ P.m := by exact_mod_cast hm
                                 linarith
  rw [← Finset.sum_range_add_sum_Ico _ (show P.m ≤ 2 * P.m by omega)]
  have h1 : ∀ t ∈ Finset.range P.m, P.wt t ^ 2 = (1 / P.m) ^ 2 := fun t ht => by
    rw [Finset.mem_range] at ht; rw [wt, ite_eq_left ht]
  have h2 : ∀ t ∈ Finset.Ico P.m (2 * P.m), P.wt t ^ 2 = (1 / P.m) ^ 2 := fun t ht => by
    rw [Finset.mem_Ico] at ht; rw [wt, ite_eq_right (by omega), neg_sq]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const, Finset.card_range,
    Nat.card_Ico, nsmul_eq_mul, nsmul_eq_mul, show 2 * P.m - P.m = P.m by omega]
  field_simp
  ring

lemma nz_eq (hm : 1 ≤ P.m) (z : ℕ → ℝ) :
    P.nz z = (∑ t ∈ Finset.range P.m, z t) / P.m - (∑ t ∈ Finset.Ico P.m (2 * P.m), z t) / P.m := by
  unfold nz
  rw [← Finset.sum_range_add_sum_Ico _ (show P.m ≤ 2 * P.m by omega), Finset.sum_div, Finset.sum_div,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht; rw [wt, ite_eq_left ht]; ring
  · refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_Ico] at ht; rw [wt, ite_eq_right (by omega)]; ring

/-- The estimate of an iteration against the physical oracle, through the extension. -/
lemma grad_hist (hm : 1 ≤ P.m) (f : Euc D → ℝ) (q : NState D × Euc D) (z : ℕ → ℝ) :
    P.grad q (fixedHist (physOracle f) (fun t => P.pt t) (2 * P.m) q z) =
      ((ext f (q.1.1 + P.σ • q.2) - ext f (q.1.1 - P.σ • q.2) + P.nz z) / (2 * P.σ)) • q.2 := by
  have hm' : (P.m : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ P.m := by exact_mod_cast hm
                                 linarith
  have hs1 : ∑ t ∈ Finset.range P.m, fixedHist (physOracle f) (fun t => P.pt t) (2 * P.m) q z t =
      P.m * physOracle f (q.1.1 + P.σ • q.2) + ∑ t ∈ Finset.range P.m, z t := by
    rw [Finset.sum_congr rfl (g := fun t => physOracle f (q.1.1 + P.σ • q.2) + z t) ?_, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    intro t ht
    rw [Finset.mem_range] at ht
    rw [fixedHist, ite_eq_left (by omega), pt, ite_eq_left ht]
  have hs2 : ∑ t ∈ Finset.Ico P.m (2 * P.m), fixedHist (physOracle f) (fun t => P.pt t) (2 * P.m) q z t =
      P.m * physOracle f (q.1.1 - P.σ • q.2) + ∑ t ∈ Finset.Ico P.m (2 * P.m), z t := by
    have hc : (Finset.Ico P.m (2 * P.m)).card = P.m := by rw [Nat.card_Ico]; omega
    rw [Finset.sum_congr rfl (g := fun t => physOracle f (q.1.1 - P.σ • q.2) + z t) ?_, Finset.sum_add_distrib,
      Finset.sum_const, hc, nsmul_eq_mul]
    intro t ht
    rw [Finset.mem_Ico] at ht
    rw [fixedHist, ite_eq_left ht.2, pt, ite_eq_right (by omega)]
  unfold grad
  rw [hs1, hs2, P.nz_eq hm z, ext_eq_add_corr, ext_eq_add_corr]
  congr 1
  field_simp
  ring

variable {N : NoiseSeq}

lemma integrable_nz (hN : N ∈ noiseN3) : Integrable P.nz (noiseOf N) := integrable_noiseOf_wsum _ _ hN

lemma integral_nz (hN : N ∈ noiseN3) : ∫ z, P.nz z ∂noiseOf N = 0 := integral_noiseOf_wsum _ _ hN

lemma integrable_nz_sq (hN : N ∈ noiseN3) : Integrable (fun z => P.nz z ^ 2) (noiseOf N) :=
  integrable_noiseOf_wsum_sq _ _ hN

lemma integral_nz_sq_le (hN : N ∈ noiseN3) (hm : 1 ≤ P.m) : ∫ z, P.nz z ^ 2 ∂noiseOf N ≤ 2 / P.m := by
  unfold nz; exact (integral_noiseOf_wsum_sq_le _ _ hN).trans (le_of_eq (P.sum_wt_sq hm))

/-- The squared distance of a step, averaged over the noise of its estimate, under a noise sequence of the class
N3. -/
lemma integral_noise_step (hN : N ∈ noiseN3) (hm : 1 ≤ P.m) (v w : Euc D) (τ α : ℝ) :
    ∫ z, ‖v - (τ * (α + P.nz z)) • w‖ ^ 2 ∂noiseOf N ≤
      ‖v - (τ * α) • w‖ ^ 2 + τ ^ 2 * (2 / P.m) * ‖w‖ ^ 2 := by
  have hpt : ∀ z, ‖v - (τ * (α + P.nz z)) • w‖ ^ 2 = ‖v - (τ * α) • w‖ ^ 2 +
      (-2 * τ * ⟪v - (τ * α) • w, w⟫) * P.nz z + (τ ^ 2 * ‖w‖ ^ 2) * P.nz z ^ 2 := fun z => by
    have hsplit : v - (τ * (α + P.nz z)) • w = (v - (τ * α) • w) - (τ * P.nz z) • w := by
      rw [mul_add, add_smul]; abel
    rw [hsplit, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  simp_rw [hpt]
  have hi1 : Integrable (fun z => ‖v - (τ * α) • w‖ ^ 2 + (-2 * τ * ⟪v - (τ * α) • w, w⟫) * P.nz z)
      (noiseOf N) :=
    (integrable_const _).add ((P.integrable_nz hN).const_mul _)
  rw [integral_add hi1 ((P.integrable_nz_sq hN).const_mul _),
    integral_add (integrable_const _) ((P.integrable_nz hN).const_mul _), integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul, P.integral_nz hN, mul_zero, add_zero]
  have hτ : 0 ≤ τ ^ 2 * ‖w‖ ^ 2 := by positivity
  have h := mul_le_mul_of_nonneg_left (P.integral_nz_sq_le hN hm) hτ
  have e : τ ^ 2 * (2 / P.m) * ‖w‖ ^ 2 = τ ^ 2 * ‖w‖ ^ 2 * (2 / P.m) := by ring
  rw [e]
  linarith

lemma integrable_noise_step (hN : N ∈ noiseN3) (v w : Euc D) (τ α c : ℝ) :
    Integrable (fun z => ‖v - (τ * (α + P.nz z)) • w‖ ^ 2 + c) (noiseOf N) := by
  have hpt : ∀ z, ‖v - (τ * (α + P.nz z)) • w‖ ^ 2 + c = (‖v - (τ * α) • w‖ ^ 2 + c) +
      (-2 * τ * ⟪v - (τ * α) • w, w⟫) * P.nz z + (τ ^ 2 * ‖w‖ ^ 2) * P.nz z ^ 2 := fun z => by
    have hsplit : v - (τ * (α + P.nz z)) • w = (v - (τ * α) • w) - (τ * P.nz z) • w := by
      rw [mul_add, add_smul]; abel
    rw [hsplit, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  simp_rw [hpt]
  exact ((integrable_const _).add ((P.integrable_nz hN).const_mul _)).add ((P.integrable_nz_sq hN).const_mul _)
end NearPar

/-! ### The bill of an iteration -/

lemma sub_smul_eq_add_neg (y w : Euc D) (σ : ℝ) : y - σ • w = y + (-σ) • w := by
  rw [neg_smul, sub_eq_add_neg]

section Bill

variable (P : NearPar) {f : Euc D → ℝ} (hf : f ∈ LossB D)
include hf

/-- The bill of one iteration from `(y, ȳ, k)` is at most `2m (h y - min f)`, under any noise sequence (the reads
are fixed in advance). -/
theorem nearStep_ecost_le (hm : 1 ≤ P.m) (N : NoiseSeq) (s : NState D) :
    (nearStep P).ecostN N (physOracle f) (physBill f) s ≤
      ENNReal.ofReal (2 * P.m * (smooth (ext f) P.σ s.1 - minB f)) := by
  have he := LossB.ext_lipschitz hf
  set q : Euc D → ℝ := fun w => P.m * (ext f (s.1 + P.σ • w) - minB f) + P.m * (ext f (s.1 - P.σ • w) - minB f)
    with hq
  have hq0 : ∀ w, 0 ≤ q w := fun w => add_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (LossB.minB_le_ext hf _)))
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (LossB.minB_le_ext hf _)))
  have hneg : Integrable (fun w => ext f (s.1 - P.σ • w)) (gaussW D) := by
    simp_rw [sub_smul_eq_add_neg]; exact integrable_shift he s.1 (-P.σ)
  have hqi : Integrable q (gaussW D) :=
    (((integrable_shift he s.1 P.σ).sub (integrable_const _)).const_mul _).add
      ((hneg.sub (integrable_const _)).const_mul _)
  have hpt : ∀ w, ∑ t ∈ Finset.range (2 * P.m), physBill f (P.pt t (s, w)) ≤ ENNReal.ofReal (q w) := by
    intro w
    have hsum : ∑ t ∈ Finset.range (2 * P.m), (ext f (P.pt t (s, w)) - minB f) = q w := by
      rw [← Finset.sum_range_add_sum_Ico _ (show P.m ≤ 2 * P.m by omega)]
      have h1 : ∀ t ∈ Finset.range P.m, ext f (P.pt t (s, w)) - minB f = ext f (s.1 + P.σ • w) - minB f :=
        fun t ht => by rw [Finset.mem_range] at ht; rw [NearPar.pt, ite_eq_left ht]
      have h2 : ∀ t ∈ Finset.Ico P.m (2 * P.m), ext f (P.pt t (s, w)) - minB f =
          ext f (s.1 - P.σ • w) - minB f :=
        fun t ht => by rw [Finset.mem_Ico] at ht; rw [NearPar.pt, ite_eq_right (by omega)]
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const, Finset.card_range,
        Nat.card_Ico, show 2 * P.m - P.m = P.m by omega, nsmul_eq_mul, nsmul_eq_mul]
    rw [← hsum, ENNReal.ofReal_sum_of_nonneg fun t _ => sub_nonneg.2 (LossB.minB_le_ext hf _)]
    exact Finset.sum_le_sum fun t _ => ENNReal.ofReal_le_ofReal (excess_le_ext _)
  unfold nearStep
  rw [Machine.fixedRead_ecostN _ _ _ _ (LossB.measurable_physBill hf)]
  calc ∫⁻ w, ∑ t ∈ Finset.range (2 * P.m), physBill f (P.pt t (s, w)) ∂(gaussW D)
      ≤ ∫⁻ w, ENNReal.ofReal (q w) ∂(gaussW D) := lintegral_mono hpt
    _ = ENNReal.ofReal (∫ w, q w ∂(gaussW D)) :=
        (ofReal_integral_eq_lintegral_ofReal hqi (Filter.Eventually.of_forall hq0)).symm
    _ = ENNReal.ofReal (2 * P.m * (smooth (ext f) P.σ s.1 - minB f)) := by
        congr 1
        have hsym : ∫ w, ext f (s.1 - P.σ • w) ∂(gaussW D) = smooth (ext f) P.σ s.1 := by
          have := integral_neg_gaussW (D := D) fun w => ext f (s.1 + P.σ • w)
          simp only [smul_neg, ← sub_eq_add_neg] at this
          exact this
        have i1 : Integrable (fun w => (P.m : ℝ) * (ext f (s.1 + P.σ • w) - minB f)) (gaussW D) :=
          ((integrable_shift he s.1 P.σ).sub (integrable_const _)).const_mul _
        have i2 : Integrable (fun w => (P.m : ℝ) * (ext f (s.1 - P.σ • w) - minB f)) (gaussW D) :=
          (hneg.sub (integrable_const _)).const_mul _
        have j1 : Integrable (fun w => ext f (s.1 + P.σ • w)) (gaussW D) := integrable_shift he s.1 P.σ
        simp only [hq]
        rw [integral_add i1 i2, integral_const_mul, integral_const_mul,
          integral_sub j1 (integrable_const _), integral_sub hneg (integrable_const _),
          hsym, integral_const, probReal_univ, one_smul]
        unfold smooth
        ring

end Bill

end BcoDim.Lib.Bandit
