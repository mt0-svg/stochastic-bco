/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.URun

@[expose] public section

/-!
# Lemma C.4 of the paper on the run: the determinant and the last frame

Steps (i), the determinant, and (ii) of Lemma C.4 of the paper, pathwise.

* `Blk.log_det_ratio_le`: for `T ≤ n`, `log(det N_T / det V₀) ≤ d log(1 + Σ_max⁻¹/d²)`, by the arithmetic and geometric
  means (`ContinuousLinearMap.IsPositive.det_le_trace_div_finrank_pow` of LMLExplore) and `tr Γ_t ≤ γ_U Σ_max⁻¹`
  (the gate holds `tr P_t ≤ Σ_max⁻¹`).
* `Blk.inner_gsum_le`: on (S2), `⟨b, N_T b⟩ ≤ 2 ϱ γ_U n ‖S_T b‖²` for `T ≤ n` (`V₀ = γ_U n d I` and `d‖b‖² = ‖S_0 b‖²`).
* `Blk.abs_inner_vsum_le`: off the mixture event and on (S2), for `T ≤ n` and every `b`,
  `|⟨S_T, b⟩| ≤ (2 log n + d log(1 + Σ_max⁻¹/d²))^{1/2} (2 ϱ γ_U n)^{1/2} ‖S_T b‖` (Cauchy and Schwarz for `N_T`,
  `ContinuousLinearMap.IsPositive.abs_inner_le_sqrt_mul_sqrt_ringInverse` of LMLExplore). The bound holds for every `b`
  at once, a `b` chosen after the run included.
-/

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace
open BcoDim.Anchor

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Width

variable {d : ℕ}

theorem precTrace_nonneg (S : L d) : 0 ≤ precTrace S := by
  unfold precTrace
  positivity

theorem trace_adjoint_comp_self (S : L d) :
    LinearMap.trace ℝ (Euc d) (((ContinuousLinearMap.adjoint S).comp S : L d) : Euc d →ₗ[ℝ] Euc d) =
      precTrace S := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [precTrace, EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

theorem trace_gamOp (p : LGPar d) (xs : Euc d) (s : LGState d) :
    LinearMap.trace ℝ (Euc d) (gamOp p xs s : Euc d →ₗ[ℝ] Euc d) = eInd p xs s * gamU p * precTrace s.S := by
  rw [gamOp, ContinuousLinearMap.toLinearMap_smul, map_smul, trace_adjoint_comp_self, smul_eq_mul]

theorem eInd_le_one (p : LGPar d) (xs : Euc d) (s : LGState d) : eInd p xs s ≤ 1 := by
  unfold eInd; split_ifs <;> norm_num

theorem trace_gamOp_nonneg (p : LGPar d) (xs : Euc d) (s : LGState d) :
    0 ≤ LinearMap.trace ℝ (Euc d) (gamOp p xs s : Euc d →ₗ[ℝ] Euc d) := by
  rw [trace_gamOp]
  exact mul_nonneg (mul_nonneg (eInd_nonneg p xs s) (gamU_nonneg p)) (precTrace_nonneg _)

theorem trace_gamOp_le (p : LGPar d) (xs : Euc d) (s : LGState d) (hSig : 0 ≤ p.SigInvMax) :
    LinearMap.trace ℝ (Euc d) (gamOp p xs s : Euc d →ₗ[ℝ] Euc d) ≤ gamU p * p.SigInvMax := by
  rw [trace_gamOp]
  have hg := gamU_nonneg p
  unfold eInd
  split_ifs with h
  · rw [one_mul]
    exact mul_le_mul_of_nonneg_left h.1 hg
  · rw [zero_mul, zero_mul]
    positivity

theorem trace_gsum (V₀ : L d) {Ω : Type*} (Γ : ℕ → Ω → L d) (T : ℕ) (ω : Ω) :
    LinearMap.trace ℝ (Euc d) (gsum V₀ Γ T ω : Euc d →ₗ[ℝ] Euc d) =
      LinearMap.trace ℝ (Euc d) (V₀ : Euc d →ₗ[ℝ] Euc d) +
        ∑ t ∈ range T, LinearMap.trace ℝ (Euc d) (Γ t ω : Euc d →ₗ[ℝ] Euc d) := by
  rw [gsum, ContinuousLinearMap.toLinearMap_add, map_add, ContinuousLinearMap.toLinearMap_sum, map_sum]

theorem inner_gsum (V₀ : L d) {Ω : Type*} (Γ : ℕ → Ω → L d) (T : ℕ) (ω : Ω) (b : Euc d) :
    ⟪b, gsum V₀ Γ T ω b⟫ = ⟪b, V₀ b⟫ + ∑ t ∈ range T, ⟪b, Γ t ω b⟫ := by
  rw [gsum, add_apply, inner_add_right, _root_.sum_apply, inner_sum]

theorem inner_vZero (p : LGPar d) (b : Euc d) : ⟪b, vZero p b⟫ = gamU p * p.n * d * ‖b‖ ^ 2 := by
  simp only [vZero, smul_apply, one_apply_eq_self, inner_smul_right, real_inner_self_eq_norm_sq]

theorem trace_vZero (p : LGPar d) :
    LinearMap.trace ℝ (Euc d) (vZero p : Euc d →ₗ[ℝ] Euc d) = gamU p * p.n * d * d := by
  rw [vZero, ContinuousLinearMap.trace_smul_one, finrank_euclideanSpace_fin]

theorem det_vZero (p : LGPar d) :
    LinearMap.det (vZero p : Euc d →ₗ[ℝ] Euc d) = (gamU p * p.n * d) ^ d := by
  rw [vZero, ContinuousLinearMap.det_smul_one, finrank_euclideanSpace_fin]

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

theorem isPositive_N (φ : Euc d → ℝ) (σ : ℝ) (xs : Euc d) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω)
    (T : ℕ) (ω : Ω) : (gsum (vZero (anchorPar k d n)) (gamRun (anchorPar k d n) φ σ xs G) T ω).IsPositive :=
  isPositive_gsum (fun t ω => isPositive_gamOp (anchorPar k d n) xs (stR (anchorPar k d n) φ σ G t ω))
    hb.isPositive_vZero T ω

theorem isUnit_N (φ : Euc d → ℝ) (σ : ℝ) (xs : Euc d) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω)
    (T : ℕ) (ω : Ω) : IsUnit (gsum (vZero (anchorPar k d n)) (gamRun (anchorPar k d n) φ σ xs G) T ω) :=
  isUnit_gsum (fun t ω => isPositive_gamOp (anchorPar k d n) xs (stR (anchorPar k d n) φ σ G t ω))
    hb.isPositive_vZero hb.isUnit_vZero T ω

/-- **The determinant**: `log(det N_T / det V₀) ≤ d log(1 + Σ_max⁻¹/d²)` for `T ≤ n`. -/
theorem log_det_ratio_le (φ : Euc d → ℝ) (σ : ℝ) (xs : Euc d) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω)
    {T : ℕ} (hT : T ≤ n) (ω : Ω) :
    log (LinearMap.det (gsum (vZero (anchorPar k d n)) (gamRun (anchorPar k d n) φ σ xs G) T ω :
        Euc d →ₗ[ℝ] Euc d) / LinearMap.det (vZero (anchorPar k d n) : Euc d →ₗ[ℝ] Euc d)) ≤
      d * log (1 + (anchorPar k d n).SigInvMax / (d : ℝ) ^ 2) := by
  have hvpos := hb.vZero_coef_pos
  have hSig : 0 < (anchorPar k d n).SigInvMax := hb.SigInvMax_pos
  have hd : (0 : ℝ) < d := hb.d_pos
  have hγ : 0 < gamU (anchorPar k d n) := hb.gamU_pos
  have hpn : ((anchorPar k d n).n : ℝ) = n := by rw [anchorPar_n]
  have hNpos := hb.isPositive_N φ σ xs G T ω
  have hNu := hb.isUnit_N φ σ xs G T ω
  have hdetN := det_pos_of_isPositive_isUnit hNpos hNu
  set v := gamU (anchorPar k d n) * (anchorPar k d n).n * d with hv
  set tr := LinearMap.trace ℝ (Euc d) (gsum (vZero (anchorPar k d n)) (gamRun (anchorPar k d n) φ σ xs G) T ω :
    Euc d →ₗ[ℝ] Euc d) with htr_def
  set q := 1 + (anchorPar k d n).SigInvMax / (d : ℝ) ^ 2 with hq
  have hq1 : 1 ≤ q := by rw [hq]; have : 0 ≤ (anchorPar k d n).SigInvMax / (d : ℝ) ^ 2 := by positivity
                         linarith
  have hsum := trace_gsum (vZero (anchorPar k d n)) (gamRun (anchorPar k d n) φ σ xs G) T ω
  rw [trace_vZero, ← hv, ← htr_def] at hsum
  have hup : ∑ t ∈ range T, LinearMap.trace ℝ (Euc d) (gamRun (anchorPar k d n) φ σ xs G t ω : Euc d →ₗ[ℝ] Euc d) ≤
      n * (gamU (anchorPar k d n) * (anchorPar k d n).SigInvMax) := by
    have h1 : ∑ t ∈ range T, LinearMap.trace ℝ (Euc d) (gamRun (anchorPar k d n) φ σ xs G t ω :
        Euc d →ₗ[ℝ] Euc d) ≤ ∑ _t ∈ range T, gamU (anchorPar k d n) * (anchorPar k d n).SigInvMax :=
      sum_le_sum fun t _ => trace_gamOp_le _ xs _ hSig.le
    rw [sum_const, card_range, nsmul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (by positivity))
  have hlow : 0 ≤ ∑ t ∈ range T, LinearMap.trace ℝ (Euc d) (gamRun (anchorPar k d n) φ σ xs G t ω :
      Euc d →ₗ[ℝ] Euc d) :=
    sum_nonneg fun t _ => trace_gamOp_nonneg _ xs _
  have htr0 : 0 ≤ tr / d := by
    have : 0 < v * d := mul_pos hvpos hd
    exact div_nonneg (by linarith) hd.le
  have hbase : tr / d ≤ v * q := by
    rw [div_le_iff₀ hd]
    have : v * q * d = v * d + n * (gamU (anchorPar k d n) * (anchorPar k d n).SigInvMax) := by
      rw [hv, hq, hpn]; field_simp
    linarith
  have hdet := hNpos.det_le_trace_div_finrank_pow
  rw [finrank_euclideanSpace_fin, ← htr_def] at hdet
  have hdet2 : LinearMap.det (gsum (vZero (anchorPar k d n)) (gamRun (anchorPar k d n) φ σ xs G) T ω :
      Euc d →ₗ[ℝ] Euc d) ≤ v ^ d * q ^ d :=
    hdet.trans ((pow_le_pow_left₀ htr0 hbase d).trans_eq (mul_pow v q d))
  have hV : LinearMap.det (vZero (anchorPar k d n) : Euc d →ₗ[ℝ] Euc d) = v ^ d := det_vZero _
  rw [hV]
  have hvd : 0 < v ^ d := pow_pos hvpos d
  have hratio : LinearMap.det (gsum (vZero (anchorPar k d n)) (gamRun (anchorPar k d n) φ σ xs G) T ω :
      Euc d →ₗ[ℝ] Euc d) / v ^ d ≤ q ^ d := by
    rw [div_le_iff₀ hvd]; linarith
  calc log (LinearMap.det (gsum (vZero (anchorPar k d n)) (gamRun (anchorPar k d n) φ σ xs G) T ω :
          Euc d →ₗ[ℝ] Euc d) / v ^ d)
      ≤ log (q ^ d) := log_le_log (div_pos hdetN hvd) hratio
    _ = d * log q := by rw [Real.log_pow]

/-- **The last frame** (step (ii) of Lemma C.4 of the paper): on (S2), `⟨b, N_T b⟩ ≤ 2 ϱ γ_U n ‖S_T b‖²` for `T ≤ n`. -/
theorem inner_gsum_le (φ : Euc d → ℝ) (σ : ℝ) (xs : Euc d) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω)
    (ω : Ω) (hS : Sandwich (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω)) {T : ℕ} (hT : T ≤ n) (b : Euc d) :
    ⟪b, gsum (vZero (anchorPar k d n)) (gamRun (anchorPar k d n) φ σ xs G) T ω b⟫ ≤
      2 * rhoS (anchorPar k d n) * gamU (anchorPar k d n) * n *
        ‖(stR (anchorPar k d n) φ σ G T ω).S b‖ ^ 2 := by
  have hγ : 0 < gamU (anchorPar k d n) := hb.gamU_pos
  have hn : (0 : ℝ) ≤ n := hb.n_pos.le
  set R := ‖(stR (anchorPar k d n) φ σ G T ω).S b‖ ^ 2 with hR
  set ρ := rhoS (anchorPar k d n) with hρ
  have hTn : T ≤ (anchorPar k d n).n := by rw [anchorPar_n]; exact hT
  have hS2 : ∀ t ≤ T, ‖(stR (anchorPar k d n) φ σ G t ω).S b‖ ^ 2 ≤ ρ * R := fun t ht =>
    hS.1 t T ht hTn b
  rw [inner_gsum, inner_vZero, anchorPar_n]
  -- the regulariser
  have h0 : gamU (anchorPar k d n) * n * d * ‖b‖ ^ 2 ≤ gamU (anchorPar k d n) * n * (ρ * R) := by
    have h := hS2 0 (Nat.zero_le _)
    have he : ‖(stR (anchorPar k d n) φ σ G 0 ω).S b‖ ^ 2 = d * ‖b‖ ^ 2 := by
      change ‖((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) 0).S b‖ ^ 2 = d * ‖b‖ ^ 2
      rw [run_zero, hb.init_S_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq_sqrt hb.d_pos.le]
    rw [he] at h
    have := mul_le_mul_of_nonneg_left h (mul_nonneg hγ.le hn)
    linarith
  -- the rounds
  have h1 : ∑ t ∈ range T, ⟪b, gamRun (anchorPar k d n) φ σ xs G t ω b⟫ ≤
      ∑ _t ∈ range T, gamU (anchorPar k d n) * (ρ * R) := by
    refine sum_le_sum fun t ht => ?_
    rw [gamRun, inner_gamOp]
    have he1 := eInd_le_one (anchorPar k d n) xs (stR (anchorPar k d n) φ σ G t ω)
    have he0 := eInd_nonneg (anchorPar k d n) xs (stR (anchorPar k d n) φ σ G t ω)
    have hs := hS2 t (mem_range.1 ht).le
    have hsq : 0 ≤ ‖(stR (anchorPar k d n) φ σ G t ω).S b‖ ^ 2 := sq_nonneg _
    calc eInd (anchorPar k d n) xs (stR (anchorPar k d n) φ σ G t ω) * gamU (anchorPar k d n) *
          ‖(stR (anchorPar k d n) φ σ G t ω).S b‖ ^ 2
        ≤ 1 * gamU (anchorPar k d n) * ‖(stR (anchorPar k d n) φ σ G t ω).S b‖ ^ 2 := by gcongr
      _ ≤ gamU (anchorPar k d n) * (ρ * R) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hs hγ.le
  rw [sum_const, card_range, nsmul_eq_mul] at h1
  have hρR : 0 ≤ ρ * R := (sq_nonneg _).trans (hS2 0 (Nat.zero_le _))
  have h2 : (T : ℝ) * (gamU (anchorPar k d n) * (ρ * R)) ≤ n * (gamU (anchorPar k d n) * (ρ * R)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (mul_nonneg hγ.le hρR)
  nlinarith

/-- **Lemma C.4 of the paper, the martingale part, pathwise**: off the mixture event and on (S2), for `T ≤ n`,
every `b`, `|⟨S_T, b⟩| ≤ (2 log n + d log(1 + Σ_max⁻¹/d²))^{1/2} (2 ϱ γ_U n)^{1/2} ‖S_T b‖`. -/
theorem abs_inner_vsum_le (φ : Euc d → ℝ) (σ : ℝ) (xs : Euc d) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω)
    (ω : Ω)
    (hmix : ∀ T, ⟪vsum (xiU (anchorPar k d n) φ σ xs G) (LGSettingWN.U G) T ω,
        Ring.inverse (gsum (vZero (anchorPar k d n)) (gamRun (anchorPar k d n) φ σ xs G) T ω)
          (vsum (xiU (anchorPar k d n) φ σ xs G) (LGSettingWN.U G) T ω)⟫ <
      2 * log n + log (LinearMap.det (gsum (vZero (anchorPar k d n)) (gamRun (anchorPar k d n) φ σ xs G) T ω :
            Euc d →ₗ[ℝ] Euc d) / LinearMap.det (vZero (anchorPar k d n) : Euc d →ₗ[ℝ] Euc d)))
    (hS : Sandwich (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω)) {T : ℕ} (hT : T ≤ n) (b : Euc d) :
    |⟪vsum (xiU (anchorPar k d n) φ σ xs G) (LGSettingWN.U G) T ω, b⟫| ≤
      √(2 * log n + d * log (1 + (anchorPar k d n).SigInvMax / (d : ℝ) ^ 2)) *
        √(2 * rhoS (anchorPar k d n) * gamU (anchorPar k d n) * n) *
          ‖(stR (anchorPar k d n) φ σ G T ω).S b‖ := by
  have hNpos := hb.isPositive_N φ σ xs G T ω
  have hNu := hb.isUnit_N φ σ xs G T ω
  have hcs := hNpos.abs_inner_le_sqrt_mul_sqrt_ringInverse hNu b
    (vsum (xiU (anchorPar k d n) φ σ xs G) (LGSettingWN.U G) T ω)
  rw [real_inner_comm] at hcs
  have hq : ⟪vsum (xiU (anchorPar k d n) φ σ xs G) (LGSettingWN.U G) T ω,
        Ring.inverse (gsum (vZero (anchorPar k d n)) (gamRun (anchorPar k d n) φ σ xs G) T ω)
          (vsum (xiU (anchorPar k d n) φ σ xs G) (LGSettingWN.U G) T ω)⟫ ≤
      2 * log n + d * log (1 + (anchorPar k d n).SigInvMax / (d : ℝ) ^ 2) :=
    (hmix T).le.trans (by linarith [hb.log_det_ratio_le φ σ xs G hT ω])
  have hN := hb.inner_gsum_le φ σ xs G ω hS hT b
  have hsN : √⟪b, gsum (vZero (anchorPar k d n)) (gamRun (anchorPar k d n) φ σ xs G) T ω b⟫ ≤
      √(2 * rhoS (anchorPar k d n) * gamU (anchorPar k d n) * n) *
        ‖(stR (anchorPar k d n) φ σ G T ω).S b‖ := by
    rw [← sqrt_sq (norm_nonneg ((stR (anchorPar k d n) φ σ G T ω).S b)), ← sqrt_mul' _ (sq_nonneg _)]
    exact sqrt_le_sqrt hN
  calc _ ≤ _ := hcs
    _ ≤ (√(2 * rhoS (anchorPar k d n) * gamU (anchorPar k d n) * n) *
          ‖(stR (anchorPar k d n) φ σ G T ω).S b‖) *
        √(2 * log n + d * log (1 + (anchorPar k d n).SigInvMax / (d : ℝ) ^ 2)) :=
      mul_le_mul hsN (sqrt_le_sqrt hq) (sqrt_nonneg _) (by positivity)
    _ = _ := by ring

end Blk

end BcoDim.Width
