/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.URun
public import BcoDim.Field.Width.UStep
public import BcoDim.Field.Anchor.Spec.P1
public import BcoDim.Field.Width.SelfNorm

@[expose] public section

/-!
# Lemma C.4 of the paper on the run under a field noise: the mixture event

The declarations of `BcoDim/Width/URun.lean` that read the law of a round, for a setting `G : LGSettingF d Ω` under a
field noise (`BcoDim/Field/Anchor/Setting.lean`). The frozen mean `xJmeanF` takes the noise law `κ` of the round, and
the gated increment `xiUF` at the sample point `pr.1` reads the law `G.lawAt t pr.1`. The measurability of `xiUF` is
the measurability of the state `ω ↦ stRF ω` (`RunMeasF`) together with the measurability of the frozen mean in `ω`
under the law of round `t` (`LGSettingF.measurable_integral_lawAt`). The mixture event is `G.measure_exists_selfNorm_ge_leF`
(`BcoDim/Field/Width/SelfNorm.lean`). Every deterministic declaration of the N3 file is used under its original name.
-/

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace
open BcoDim.Anchor

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Probability

namespace BcoDim.Width

variable {d : ℕ}

/-- The mean `E[J X]` of the truncated increment at a state. -/
noncomputable def xJmeanF (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (κ : NoiseLaw (Euc d)) (t : ℕ) (s : LGState d)
    (xs : Euc d) : Euc d :=
  ∫ q, xJ p φ σ t s xs q.1 q.2 ∂(nuF d κ)

/-- The gated centred increment of round `t`, frozen: `e(s_t) (J X - E[J X])` at the state `s_t` of the path of
`ω` and the randomness `q` of the round. -/
noncomputable def xiUF (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (xs : Euc d) {Ω : Type} [MeasurableSpace Ω]
    (G : LGSettingF d Ω) (t : ℕ) (pr : Ω × (Euc d × ℝ)) : Euc d :=
  eInd p xs (stRF p φ σ G t pr.1) •
    (xJ p φ σ t (stRF p φ σ G t pr.1) xs pr.2.1 pr.2.2 - xJmeanF p φ σ (G.lawAt t pr.1) t (stRF p φ σ G t pr.1) xs)

/-- The variance operator of round `t` on the path of `ω`. -/
noncomputable def gamRunF (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (xs : Euc d) {Ω : Type} [MeasurableSpace Ω]
    (G : LGSettingF d Ω) (t : ℕ) (ω : Ω) : L d :=
  gamOp p xs (stRF p φ σ G t ω)

theorem measurable_xJmean_tupF (p : LGPar d) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (κ : NoiseLaw (Euc d))
    (t : ℕ) (xs : Euc d) :
    Measurable (fun a : Tup d => xJmeanF p φ σ κ t (ofTup a) xs) := by
  have hm := measurable_xJ_tup p hφ σ t xs
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := nuF d κ)).measurable

theorem measurable_xiUF (hRM : RunMeasF) (k : LGConst) (n : ℕ) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ)
    (xs : Euc d) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω) (t : ℕ) :
    Measurable[(G.F t).prod inferInstance] (xiUF (anchorPar k d n) φ σ xs G t) := by
  have hst := hRM k d n φ hφ σ Ω G t
  have hJ : Measurable[(G.F t).prod inferInstance] (fun x : Ω × (Euc d × ℝ) =>
      xJ (anchorPar k d n) φ σ t (stRF (anchorPar k d n) φ σ G t x.1) xs x.2.1 x.2.2) :=
    measurable_frozen_state_vec hst (measurable_xJ_tup _ hφ σ t xs)
  have hE : Measurable[G.F t] (fun ω => eInd (anchorPar k d n) xs (stRF (anchorPar k d n) φ σ G t ω)) := by
    have e : (fun ω => eInd (anchorPar k d n) xs (stRF (anchorPar k d n) φ σ G t ω)) =
        (fun a : Tup d => eInd (anchorPar k d n) xs (ofTup a)) ∘
          (fun ω => LGState.tup ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) t)) := by
      funext ω
      simp only [Function.comp_apply, ofTup_tup]
      rfl
    rw [e]
    exact (measurable_eInd_tup _ xs).comp hst
  have hM : Measurable[G.F t] (fun ω => xJmeanF (anchorPar k d n) φ σ (G.lawAt t ω) t
      (stRF (anchorPar k d n) φ σ G t ω) xs) :=
    G.measurable_integral_lawAt hJ
  have hΦ : Measurable[(G.F t).prod inferInstance] (fun x : Ω × (Euc d × ℝ) =>
      eInd (anchorPar k d n) xs (stRF (anchorPar k d n) φ σ G t x.1) •
        (xJ (anchorPar k d n) φ σ t (stRF (anchorPar k d n) φ σ G t x.1) xs x.2.1 x.2.2 -
          xJmeanF (anchorPar k d n) φ σ (G.lawAt t x.1) t (stRF (anchorPar k d n) φ σ G t x.1) xs)) :=
    (hE.comp (@measurable_fst Ω (Euc d × ℝ) (G.F t) _)).smul
      (hJ.sub (hM.comp (@measurable_fst Ω (Euc d × ℝ) (G.F t) _)))
  exact hΦ

theorem measurable_gamRunF (hRM : RunMeasF) (k : LGConst) (n : ℕ) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ)
    (xs : Euc d) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω) (t : ℕ) :
    Measurable[G.F t] (gamRunF (anchorPar k d n) φ σ xs G t) := by
  have hst := hRM k d n φ hφ σ Ω G t
  have h : gamRunF (anchorPar k d n) φ σ xs G t =
      (fun a : Tup d => gamOp (anchorPar k d n) xs (ofTup a)) ∘
        (fun ω => LGState.tup ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) t)) := by
    funext ω
    simp only [Function.comp_apply, ofTup_tup]
    rfl
  rw [h]
  exact (measurable_gamOp_tup _ xs).comp hst

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

/-- The bound of the gated increment: `‖ξ‖ ≤ 2(a₁ W_max + b₁)(Σ_max⁻¹)^{1/2}`. -/
theorem norm_xiUF_le (φ : Euc d → ℝ) (σ : ℝ) (xs : Euc d) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω)
    (t : ℕ) (pr : Ω × (Euc d × ℝ)) :
    ‖xiUF (anchorPar k d n) φ σ xs G t pr‖ ≤
      2 * ((aOne (anchorPar k d n) * (anchorPar k d n).Wmax + bOne (anchorPar k d n)) *
        √(anchorPar k d n).SigInvMax) := by
  obtain ⟨s, hs⟩ : ∃ s, s = stRF (anchorPar k d n) φ σ G t pr.1 := ⟨_, rfl⟩
  have hc0 : 0 ≤ (aOne (anchorPar k d n) * (anchorPar k d n).Wmax + bOne (anchorPar k d n)) *
      √(anchorPar k d n).SigInvMax := by
    have := hb.Dmax_pos; have := hb.Wmax_pos; have := hb.kap_pos; have := hb.lam_pos; have := hb.eta_pos
    have := hb.D1_pos; have := sJ_nonneg (anchorPar k d n).n
    unfold aOne bOne; positivity
  unfold xiUF
  rw [← hs]
  unfold eInd
  split_ifs with hg
  · rw [one_smul]
    have hS : ‖s.S‖ ≤ √(anchorPar k d n).SigInvMax :=
      (opNorm_le_sqrt_precTrace s.S).trans (sqrt_le_sqrt hg.1)
    have hbd : ∀ q : Euc d × ℝ, ‖xJ (anchorPar k d n) φ σ t s xs q.1 q.2‖ ≤
        (aOne (anchorPar k d n) * (anchorPar k d n).Wmax + bOne (anchorPar k d n)) *
          √(anchorPar k d n).SigInvMax := fun q => by
      refine (norm_xJ_le _ φ σ t s xs hb.Dmax_pos.le hb.Wmax_pos.le hb.kap_pos.le hb.lam_pos.le hb.eta_pos.le hg.2
        hb.one_le_sJ q.1 q.2).trans ?_
      have := hb.Dmax_pos; have := hb.Wmax_pos; have := hb.kap_pos; have := hb.lam_pos; have := hb.eta_pos
      have := hb.D1_pos; have := sJ_nonneg (anchorPar k d n).n
      exact mul_le_mul_of_nonneg_left hS (by unfold aOne bOne; positivity)
    have hmean : ‖xJmeanF (anchorPar k d n) φ σ (G.lawAt t pr.1) t s xs‖ ≤
        (aOne (anchorPar k d n) * (anchorPar k d n).Wmax + bOne (anchorPar k d n)) *
          √(anchorPar k d n).SigInvMax := by
      unfold xJmeanF
      refine (norm_integral_le_of_norm_le_const (ae_of_all _ hbd)).trans ?_
      simp
    refine (norm_sub_le _ _).trans ?_
    linarith [hbd pr.2]
  · rw [zero_smul, norm_zero]
    positivity

/-- The step of Lemma C.4 of the paper for the gated increment: `∫ exp⟨θ, ξ_t⟩ dν ≤ exp(⟨θ, Γ_t θ⟩/2)`. -/
theorem integral_exp_inner_xiUF_le {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (xs : Euc d) {Ω : Type}
    [MeasurableSpace Ω] (G : LGSettingF d Ω) (t : ℕ) (ω : Ω) (θ : Euc d) :
    ∫ q, exp ⟪θ, xiUF (anchorPar k d n) φ σ xs G t (ω, q)⟫ ∂(nuF d (G.lawAt t ω)) ≤
      exp (⟪θ, gamRunF (anchorPar k d n) φ σ xs G t ω θ⟫ / 2) := by
  obtain ⟨s, hs⟩ : ∃ s, s = stRF (anchorPar k d n) φ σ G t ω := ⟨_, rfl⟩
  unfold xiUF gamRunF
  simp only
  rw [← hs, inner_gamOp]
  unfold eInd
  split_ifs with hg
  · simp only [one_smul, one_mul]
    exact integral_exp_inner_xJ_sub_leF _ σ t s xs hφ (G.lawAt t ω) hb.Dmax_pos.le hb.Wmax_pos.le hb.kap_pos.le hb.lam_pos.le
      hb.eta_pos.le hg.2 hb.one_le_sJ θ
  · simp

/-- **The mixture event** (step (i) of Lemma C.4 of the paper): `P(∃ T, 2 log n + log(det N_T / det V₀) ≤
⟨S_T, N_T⁻¹ S_T⟩) ≤ 1/n` for the gated increments of the run. -/
theorem measure_mix_leF (hRM : RunMeasF) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (xs : Euc d) {Ω : Type}
    [MeasurableSpace Ω] (G : LGSettingF d Ω) :
    G.P {ω | ∃ T, 2 * log n +
        log (LinearMap.det (gsum (vZero (anchorPar k d n)) (gamRunF (anchorPar k d n) φ σ xs G) T ω :
            Euc d →ₗ[ℝ] Euc d) / LinearMap.det (vZero (anchorPar k d n) : Euc d →ₗ[ℝ] Euc d)) ≤
      ⟪vsum (xiUF (anchorPar k d n) φ σ xs G) (G.U) T ω,
        Ring.inverse (gsum (vZero (anchorPar k d n)) (gamRunF (anchorPar k d n) φ σ xs G) T ω)
          (vsum (xiUF (anchorPar k d n) φ σ xs G) (G.U) T ω)⟫} ≤ ENNReal.ofReal (1 / n) := by
  have := G.isProb
  have h := G.measure_exists_selfNorm_ge_leF (measurable_xiUF hRM k n hφ σ xs G)
    (hb.norm_xiUF_le φ σ xs G) (measurable_gamRunF hRM k n hφ σ xs G)
    (fun t ω => isPositive_gamOp (anchorPar k d n) xs (stRF (anchorPar k d n) φ σ G t ω))
    (hb.integral_exp_inner_xiUF_le hφ σ xs G) hb.isPositive_vZero hb.isUnit_vZero (δ := 1 / n)
    (by have := hb.n_pos; positivity)
  simp only [one_div_one_div] at h
  exact h

end Blk

end BcoDim.Width
