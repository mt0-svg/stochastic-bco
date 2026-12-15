/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.UPath
public import BcoDim.Field.Width.URun

@[expose] public section

/-!
# Lemma C.4 of the paper on the run under a field noise: the determinant and the last frame

The declarations of `BcoDim/Width/UPath.lean` that read the setting of the run, ported to `G : LGSettingF d Ω` under a
field noise (`BcoDim/Field/Anchor/Setting.lean`): the positivity and invertibility of the variance operator `N_T` along
the run (`isPositive_NF`, `isUnit_NF`), the determinant bound (`log_det_ratio_leF`), the last frame (`inner_gsum_leF`)
and the martingale part (`abs_inner_vsum_leF`), all pathwise. The sandwich `Sandwich` is a property of a sample path and
is used as it stands. Every deterministic declaration of the N3 file is used under its original name.
-/

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace
open BcoDim.Anchor

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Probability

namespace BcoDim.Width

variable {d : ℕ}

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

theorem isPositive_NF (φ : Euc d → ℝ) (σ : ℝ) (xs : Euc d) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω)
    (T : ℕ) (ω : Ω) : (gsum (vZero (anchorPar k d n)) (gamRunF (anchorPar k d n) φ σ xs G) T ω).IsPositive :=
  isPositive_gsum (fun t ω => isPositive_gamOp (anchorPar k d n) xs (stRF (anchorPar k d n) φ σ G t ω))
    hb.isPositive_vZero T ω

theorem isUnit_NF (φ : Euc d → ℝ) (σ : ℝ) (xs : Euc d) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω)
    (T : ℕ) (ω : Ω) : IsUnit (gsum (vZero (anchorPar k d n)) (gamRunF (anchorPar k d n) φ σ xs G) T ω) :=
  isUnit_gsum (fun t ω => isPositive_gamOp (anchorPar k d n) xs (stRF (anchorPar k d n) φ σ G t ω))
    hb.isPositive_vZero hb.isUnit_vZero T ω

/-- **The determinant**: `log(det N_T / det V₀) ≤ d log(1 + Σ_max⁻¹/d²)` for `T ≤ n`. -/
theorem log_det_ratio_leF (φ : Euc d → ℝ) (σ : ℝ) (xs : Euc d) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω)
    {T : ℕ} (hT : T ≤ n) (ω : Ω) :
    log (LinearMap.det (gsum (vZero (anchorPar k d n)) (gamRunF (anchorPar k d n) φ σ xs G) T ω :
        Euc d →ₗ[ℝ] Euc d) / LinearMap.det (vZero (anchorPar k d n) : Euc d →ₗ[ℝ] Euc d)) ≤
      d * log (1 + (anchorPar k d n).SigInvMax / (d : ℝ) ^ 2) := by
  have hvpos := hb.vZero_coef_pos
  have hSig : 0 < (anchorPar k d n).SigInvMax := hb.SigInvMax_pos
  have hd : (0 : ℝ) < d := hb.d_pos
  have hγ : 0 < gamU (anchorPar k d n) := hb.gamU_pos
  have hpn : ((anchorPar k d n).n : ℝ) = n := by rw [anchorPar_n]
  have hNpos := hb.isPositive_NF φ σ xs G T ω
  have hNu := hb.isUnit_NF φ σ xs G T ω
  have hdetN := det_pos_of_isPositive_isUnit hNpos hNu
  set v := gamU (anchorPar k d n) * (anchorPar k d n).n * d with hv
  set tr := LinearMap.trace ℝ (Euc d) (gsum (vZero (anchorPar k d n)) (gamRunF (anchorPar k d n) φ σ xs G) T ω :
    Euc d →ₗ[ℝ] Euc d) with htr_def
  set q := 1 + (anchorPar k d n).SigInvMax / (d : ℝ) ^ 2 with hq
  have hq1 : 1 ≤ q := by rw [hq]; have : 0 ≤ (anchorPar k d n).SigInvMax / (d : ℝ) ^ 2 := by positivity
                         linarith
  have hsum := trace_gsum (vZero (anchorPar k d n)) (gamRunF (anchorPar k d n) φ σ xs G) T ω
  rw [trace_vZero, ← hv, ← htr_def] at hsum
  have hup : ∑ t ∈ range T, LinearMap.trace ℝ (Euc d) (gamRunF (anchorPar k d n) φ σ xs G t ω : Euc d →ₗ[ℝ] Euc d) ≤
      n * (gamU (anchorPar k d n) * (anchorPar k d n).SigInvMax) := by
    have h1 : ∑ t ∈ range T, LinearMap.trace ℝ (Euc d) (gamRunF (anchorPar k d n) φ σ xs G t ω :
        Euc d →ₗ[ℝ] Euc d) ≤ ∑ _t ∈ range T, gamU (anchorPar k d n) * (anchorPar k d n).SigInvMax :=
      sum_le_sum fun t _ => trace_gamOp_le _ xs _ hSig.le
    rw [sum_const, card_range, nsmul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (by positivity))
  have hlow : 0 ≤ ∑ t ∈ range T, LinearMap.trace ℝ (Euc d) (gamRunF (anchorPar k d n) φ σ xs G t ω :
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
  have hdet2 : LinearMap.det (gsum (vZero (anchorPar k d n)) (gamRunF (anchorPar k d n) φ σ xs G) T ω :
      Euc d →ₗ[ℝ] Euc d) ≤ v ^ d * q ^ d :=
    hdet.trans ((pow_le_pow_left₀ htr0 hbase d).trans_eq (mul_pow v q d))
  have hV : LinearMap.det (vZero (anchorPar k d n) : Euc d →ₗ[ℝ] Euc d) = v ^ d := det_vZero _
  rw [hV]
  have hvd : 0 < v ^ d := pow_pos hvpos d
  have hratio : LinearMap.det (gsum (vZero (anchorPar k d n)) (gamRunF (anchorPar k d n) φ σ xs G) T ω :
      Euc d →ₗ[ℝ] Euc d) / v ^ d ≤ q ^ d := by
    rw [div_le_iff₀ hvd]; linarith
  calc log (LinearMap.det (gsum (vZero (anchorPar k d n)) (gamRunF (anchorPar k d n) φ σ xs G) T ω :
          Euc d →ₗ[ℝ] Euc d) / v ^ d)
      ≤ log (q ^ d) := log_le_log (div_pos hdetN hvd) hratio
    _ = d * log q := by rw [Real.log_pow]

/-- **The last frame** (step (ii) of Lemma C.4 of the paper): on (S2), `⟨b, N_T b⟩ ≤ 2 ϱ γ_U n ‖S_T b‖²` for `T ≤ n`. -/
theorem inner_gsum_leF (φ : Euc d → ℝ) (σ : ℝ) (xs : Euc d) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω)
    (ω : Ω) (hS : Sandwich (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω)) {T : ℕ} (hT : T ≤ n) (b : Euc d) :
    ⟪b, gsum (vZero (anchorPar k d n)) (gamRunF (anchorPar k d n) φ σ xs G) T ω b⟫ ≤
      2 * rhoS (anchorPar k d n) * gamU (anchorPar k d n) * n *
        ‖(stRF (anchorPar k d n) φ σ G T ω).S b‖ ^ 2 := by
  have hγ : 0 < gamU (anchorPar k d n) := hb.gamU_pos
  have hn : (0 : ℝ) ≤ n := hb.n_pos.le
  set R := ‖(stRF (anchorPar k d n) φ σ G T ω).S b‖ ^ 2 with hR
  set ρ := rhoS (anchorPar k d n) with hρ
  have hTn : T ≤ (anchorPar k d n).n := by rw [anchorPar_n]; exact hT
  have hS2 : ∀ t ≤ T, ‖(stRF (anchorPar k d n) φ σ G t ω).S b‖ ^ 2 ≤ ρ * R := fun t ht =>
    hS.1 t T ht hTn b
  rw [inner_gsum, inner_vZero, anchorPar_n]
  -- the regulariser
  have h0 : gamU (anchorPar k d n) * n * d * ‖b‖ ^ 2 ≤ gamU (anchorPar k d n) * n * (ρ * R) := by
    have h := hS2 0 (Nat.zero_le _)
    have he : ‖(stRF (anchorPar k d n) φ σ G 0 ω).S b‖ ^ 2 = d * ‖b‖ ^ 2 := by
      change ‖((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) 0).S b‖ ^ 2 = d * ‖b‖ ^ 2
      rw [run_zero, hb.init_S_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq_sqrt hb.d_pos.le]
    rw [he] at h
    have := mul_le_mul_of_nonneg_left h (mul_nonneg hγ.le hn)
    linarith
  -- the rounds
  have h1 : ∑ t ∈ range T, ⟪b, gamRunF (anchorPar k d n) φ σ xs G t ω b⟫ ≤
      ∑ _t ∈ range T, gamU (anchorPar k d n) * (ρ * R) := by
    refine sum_le_sum fun t ht => ?_
    rw [gamRunF, inner_gamOp]
    have he1 := eInd_le_one (anchorPar k d n) xs (stRF (anchorPar k d n) φ σ G t ω)
    have he0 := eInd_nonneg (anchorPar k d n) xs (stRF (anchorPar k d n) φ σ G t ω)
    have hs := hS2 t (mem_range.1 ht).le
    have hsq : 0 ≤ ‖(stRF (anchorPar k d n) φ σ G t ω).S b‖ ^ 2 := sq_nonneg _
    calc eInd (anchorPar k d n) xs (stRF (anchorPar k d n) φ σ G t ω) * gamU (anchorPar k d n) *
          ‖(stRF (anchorPar k d n) φ σ G t ω).S b‖ ^ 2
        ≤ 1 * gamU (anchorPar k d n) * ‖(stRF (anchorPar k d n) φ σ G t ω).S b‖ ^ 2 := by gcongr
      _ ≤ gamU (anchorPar k d n) * (ρ * R) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hs hγ.le
  rw [sum_const, card_range, nsmul_eq_mul] at h1
  have hρR : 0 ≤ ρ * R := (sq_nonneg _).trans (hS2 0 (Nat.zero_le _))
  have h2 : (T : ℝ) * (gamU (anchorPar k d n) * (ρ * R)) ≤ n * (gamU (anchorPar k d n) * (ρ * R)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (mul_nonneg hγ.le hρR)
  nlinarith

/-- **Lemma C.4 of the paper, the martingale part, pathwise**: off the mixture event and on (S2), for `T ≤ n`,
every `b`, `|⟨S_T, b⟩| ≤ (2 log n + d log(1 + Σ_max⁻¹/d²))^{1/2} (2 ϱ γ_U n)^{1/2} ‖S_T b‖`. -/
theorem abs_inner_vsum_leF (φ : Euc d → ℝ) (σ : ℝ) (xs : Euc d) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω)
    (ω : Ω)
    (hmix : ∀ T, ⟪vsum (xiUF (anchorPar k d n) φ σ xs G) (G.U) T ω,
        Ring.inverse (gsum (vZero (anchorPar k d n)) (gamRunF (anchorPar k d n) φ σ xs G) T ω)
          (vsum (xiUF (anchorPar k d n) φ σ xs G) (G.U) T ω)⟫ <
      2 * log n + log (LinearMap.det (gsum (vZero (anchorPar k d n)) (gamRunF (anchorPar k d n) φ σ xs G) T ω :
            Euc d →ₗ[ℝ] Euc d) / LinearMap.det (vZero (anchorPar k d n) : Euc d →ₗ[ℝ] Euc d)))
    (hS : Sandwich (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω)) {T : ℕ} (hT : T ≤ n) (b : Euc d) :
    |⟪vsum (xiUF (anchorPar k d n) φ σ xs G) (G.U) T ω, b⟫| ≤
      √(2 * log n + d * log (1 + (anchorPar k d n).SigInvMax / (d : ℝ) ^ 2)) *
        √(2 * rhoS (anchorPar k d n) * gamU (anchorPar k d n) * n) *
          ‖(stRF (anchorPar k d n) φ σ G T ω).S b‖ := by
  have hNpos := hb.isPositive_NF φ σ xs G T ω
  have hNu := hb.isUnit_NF φ σ xs G T ω
  have hcs := hNpos.abs_inner_le_sqrt_mul_sqrt_ringInverse hNu b
    (vsum (xiUF (anchorPar k d n) φ σ xs G) (G.U) T ω)
  rw [real_inner_comm] at hcs
  have hq : ⟪vsum (xiUF (anchorPar k d n) φ σ xs G) (G.U) T ω,
        Ring.inverse (gsum (vZero (anchorPar k d n)) (gamRunF (anchorPar k d n) φ σ xs G) T ω)
          (vsum (xiUF (anchorPar k d n) φ σ xs G) (G.U) T ω)⟫ ≤
      2 * log n + d * log (1 + (anchorPar k d n).SigInvMax / (d : ℝ) ^ 2) :=
    (hmix T).le.trans (by linarith [hb.log_det_ratio_leF φ σ xs G hT ω])
  have hN := hb.inner_gsum_leF φ σ xs G ω hS hT b
  have hsN : √⟪b, gsum (vZero (anchorPar k d n)) (gamRunF (anchorPar k d n) φ σ xs G) T ω b⟫ ≤
      √(2 * rhoS (anchorPar k d n) * gamU (anchorPar k d n) * n) *
        ‖(stRF (anchorPar k d n) φ σ G T ω).S b‖ := by
    rw [← sqrt_sq (norm_nonneg ((stRF (anchorPar k d n) φ σ G T ω).S b)), ← sqrt_mul' _ (sq_nonneg _)]
    exact sqrt_le_sqrt hN
  calc _ ≤ _ := hcs
    _ ≤ (√(2 * rhoS (anchorPar k d n) * gamU (anchorPar k d n) * n) *
          ‖(stRF (anchorPar k d n) φ σ G T ω).S b‖) *
        √(2 * log n + d * log (1 + (anchorPar k d n).SigInvMax / (d : ℝ) ^ 2)) :=
      mul_le_mul hsN (sqrt_le_sqrt hq) (sqrt_nonneg _) (by positivity)
    _ = _ := by ring

end Blk

end BcoDim.Width
