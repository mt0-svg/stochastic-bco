/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Near.Iter
public import BcoDim.Lib.Bandit.Field.Near.Step
public import BcoDim.Lib.Bandit.Field.Moments
public import BcoDim.Lib.Bandit.Field.Calculus

@[expose] public section

/-!
# The expectation of one iteration of the near stage against a random oracle

Field port of Near/Iter.lean. The oracle `O` is centred at `φ` with proxy `1/4` (`O.Centred φ (1 / 4)`, the class of a
random loss, Field/Class.lean) in place of the noise class N3. The reads of an iteration are at points that the state
and the seed fix, so under `O.seqLaw` their noise `u ↦ O.ev (θ u) (x u) - φ (x u)` has the moments at fixed queries of
Field/Moments.lean: the weighted sum `nz` of the noise has mean `0` and second moment at most `(1/4) · 2/m ≤ 2/m`, so the
constants of the N3 proof are kept.

* `NearPar.grad_histF`: the estimate read through the parameters, from the estimate `NearPar.grad_hist`;
* `NearPar.integrable_nzF`, `NearPar.integral_nzF`, `NearPar.integrable_nz_sqF`, `NearPar.integral_nz_sq_leF`,
  `NearPar.integral_noise_stepF`, `NearPar.integrable_noise_stepF`: the moments of the noise of a step;
* `nearStep_ecost_leF`: the bill of one iteration; the bill of a fixed schedule of reads does not depend on the oracle.

The noise-free declarations of Near/Iter.lean (`NearPar.wt`, `NearPar.nz`, `NearPar.sum_wt_sq`, `NearPar.nz_eq`,
`sub_smul_eq_add_neg`) are used by name.
-/

open MeasureTheory ProbabilityTheory Metric
open scoped RealInnerProductSpace NNReal

namespace BcoDim.Lib.Bandit

variable {D : ℕ}

namespace NearPar

variable (P : NearPar)

/-- The estimate of an iteration against the random oracle `O`, with the noise read through the parameters `θ`: the
history of the `2m` reads is `physOracle f (pt u) + z u`, `z u` the noise of round `u`, so the estimate is that of
`NearPar.grad_hist` with this noise. -/
lemma grad_histF (hm : 1 ≤ P.m) (f : Euc D → ℝ) (O : ROracle (Euc D)) (q : NState D × Euc D) (θ : ℕ → O.Θ) :
    P.grad q (fixedHistF O (fun t => P.pt t) (2 * P.m) q θ) =
      ((ext f (q.1.1 + P.σ • q.2) - ext f (q.1.1 - P.σ • q.2) +
        P.nz (fun u => O.ev (θ u) (P.pt u q) - physOracle f (P.pt u q))) / (2 * P.σ)) • q.2 := by
  have hH : fixedHist (physOracle f) (fun t => P.pt t) (2 * P.m) q
      (fun u => O.ev (θ u) (P.pt u q) - physOracle f (P.pt u q)) =
        fixedHistF O (fun t => P.pt t) (2 * P.m) q θ := by
    funext u
    unfold fixedHist fixedHistF
    split_ifs <;> ring
  rw [← hH]
  exact P.grad_hist hm f q _

variable {O : ROracle (Euc D)} {φ : Euc D → ℝ}

lemma integrable_nzF (h : O.Centred φ (1 / 4)) (x : ℕ → Euc D) :
    Integrable (fun θ : ℕ → O.Θ => P.nz (fun u => O.ev (θ u) (x u) - φ (x u))) O.seqLaw :=
  ROracle.integrable_seqLaw_wsum h x (Finset.range (2 * P.m)) P.wt

lemma integral_nzF (h : O.Centred φ (1 / 4)) (x : ℕ → Euc D) :
    ∫ θ : ℕ → O.Θ, P.nz (fun u => O.ev (θ u) (x u) - φ (x u)) ∂O.seqLaw = 0 :=
  ROracle.integral_seqLaw_wsum h x (Finset.range (2 * P.m)) P.wt

lemma integrable_nz_sqF (h : O.Centred φ (1 / 4)) (x : ℕ → Euc D) :
    Integrable (fun θ : ℕ → O.Θ => P.nz (fun u => O.ev (θ u) (x u) - φ (x u)) ^ 2) O.seqLaw :=
  ROracle.integrable_seqLaw_wsum_sq h x (Finset.range (2 * P.m)) P.wt

lemma integral_nz_sq_leF (h : O.Centred φ (1 / 4)) (x : ℕ → Euc D) (hm : 1 ≤ P.m) :
    ∫ θ : ℕ → O.Θ, P.nz (fun u => O.ev (θ u) (x u) - φ (x u)) ^ 2 ∂O.seqLaw ≤ 2 / P.m := by
  have h1 := ROracle.integral_seqLaw_wsum_sq_le h x (Finset.range (2 * P.m)) P.wt
  have hc : ((1 / 4 : NNReal) : ℝ) = 1 / 4 := by norm_num
  rw [hc, P.sum_wt_sq hm] at h1
  have h2 : (0 : ℝ) ≤ 2 / P.m := by positivity
  show ∫ θ : ℕ → O.Θ, (∑ t ∈ Finset.range (2 * P.m), P.wt t * (O.ev (θ t) (x t) - φ (x t))) ^ 2 ∂O.seqLaw ≤ 2 / P.m
  linarith

/-- The squared distance of a step, averaged over the parameters of its reads, the reads at the points `x` fixed in
advance. -/
lemma integral_noise_stepF (h : O.Centred φ (1 / 4)) (x : ℕ → Euc D) (hm : 1 ≤ P.m) (v w : Euc D) (τ α : ℝ) :
    ∫ θ : ℕ → O.Θ, ‖v - (τ * (α + P.nz (fun u => O.ev (θ u) (x u) - φ (x u)))) • w‖ ^ 2 ∂O.seqLaw ≤
      ‖v - (τ * α) • w‖ ^ 2 + τ ^ 2 * (2 / P.m) * ‖w‖ ^ 2 := by
  have hpt : ∀ z : ℕ → ℝ, ‖v - (τ * (α + P.nz z)) • w‖ ^ 2 = ‖v - (τ * α) • w‖ ^ 2 +
      (-2 * τ * ⟪v - (τ * α) • w, w⟫) * P.nz z + (τ ^ 2 * ‖w‖ ^ 2) * P.nz z ^ 2 := fun z => by
    have hsplit : v - (τ * (α + P.nz z)) • w = (v - (τ * α) • w) - (τ * P.nz z) • w := by
      rw [mul_add, add_smul]; abel
    rw [hsplit, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  simp_rw [hpt]
  have hi1 : Integrable (fun θ : ℕ → O.Θ => ‖v - (τ * α) • w‖ ^ 2 +
      (-2 * τ * ⟪v - (τ * α) • w, w⟫) * P.nz (fun u => O.ev (θ u) (x u) - φ (x u))) O.seqLaw :=
    (integrable_const _).add ((P.integrable_nzF h x).const_mul _)
  rw [integral_add hi1 ((P.integrable_nz_sqF h x).const_mul _),
    integral_add (integrable_const _) ((P.integrable_nzF h x).const_mul _), integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul, P.integral_nzF h x, mul_zero, add_zero]
  have hτ : 0 ≤ τ ^ 2 * ‖w‖ ^ 2 := by positivity
  have hle := mul_le_mul_of_nonneg_left (P.integral_nz_sq_leF h x hm) hτ
  have e : τ ^ 2 * (2 / P.m) * ‖w‖ ^ 2 = τ ^ 2 * ‖w‖ ^ 2 * (2 / P.m) := by ring
  rw [e]
  linarith

lemma integrable_noise_stepF (h : O.Centred φ (1 / 4)) (x : ℕ → Euc D) (v w : Euc D) (τ α c : ℝ) :
    Integrable (fun θ : ℕ → O.Θ => ‖v - (τ * (α + P.nz (fun u => O.ev (θ u) (x u) - φ (x u)))) • w‖ ^ 2 + c)
      O.seqLaw := by
  have hpt : ∀ z : ℕ → ℝ, ‖v - (τ * (α + P.nz z)) • w‖ ^ 2 + c = (‖v - (τ * α) • w‖ ^ 2 + c) +
      (-2 * τ * ⟪v - (τ * α) • w, w⟫) * P.nz z + (τ ^ 2 * ‖w‖ ^ 2) * P.nz z ^ 2 := fun z => by
    have hsplit : v - (τ * (α + P.nz z)) • w = (v - (τ * α) • w) - (τ * P.nz z) • w := by
      rw [mul_add, add_smul]; abel
    rw [hsplit, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  simp_rw [hpt]
  exact ((integrable_const _).add ((P.integrable_nzF h x).const_mul _)).add ((P.integrable_nz_sqF h x).const_mul _)

end NearPar

/-! ### The bill of an iteration -/

section Bill

variable (P : NearPar) {f : Euc D → ℝ} (hf : f ∈ LossB D)
include hf

/-- The bill of one iteration from `(y, ȳ, k)` is at most `2m (h y - min f)` against any random oracle `O`: the reads
are at the points the state and the seed fix, so their bill does not depend on the parameters. -/
theorem nearStep_ecost_leF (hm : 1 ≤ P.m) (O : ROracle (Euc D)) (s : NState D) :
    (nearStep P).ecostF O (physBill f) s ≤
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
  rw [Machine.fixedRead_ecostF _ _ _ _ (LossB.measurable_physBill hf)]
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
