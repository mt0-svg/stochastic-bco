/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.UStep
public import BcoDim.Width.Sandwich
public import BcoDim.Width.SelfNorm

@[expose] public section

/-!
# Lemma C.4 of the paper on the run: the mixture event

Step (i) of Lemma C.4 of the paper on the anchor's run. The stopping time of the proof in the paper is
replaced by a predictable gate: round `t` counts when its state has `tr P_t ≤ Σ_max⁻¹` and `‖α_t‖ ≤ D₁`
(`gateS`, `eInd`), a condition on the state before the round; on a stable run with (E-pot) every round counts. The
gated centred increments `ξ_t = e_t (J_t X_t - E_t[J_t X_t])` (`xiU`) are bounded by
`2(a₁ W_max + b₁) (Σ_max⁻¹)^{1/2}` and satisfy the step of Lemma C.4 of the paper with `Γ_t = e_t γ_U P_t` (`gamRun`),
so `Width/SelfNorm.lean` applies with `V₀ = γ_U n d I` (`vZero`, the paper's `V = γη²D_max² n P_0`) and `δ = 1/n`:

  `P(∃ T, 2 log n + log(det N_T / det V₀) ≤ ⟨S_T, N_T⁻¹ S_T⟩) ≤ 1/n`  (`Blk.measure_mix_le`).
-/

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace
open BcoDim.Anchor

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Width

variable {d : ℕ}

/-- The gate of a round: `tr P ≤ Σ_max⁻¹` and `‖α‖ ≤ D₁` for the state before it. -/
noncomputable def eInd (p : LGPar d) (xs : Euc d) (s : LGState d) : ℝ :=
  if precTrace s.S ≤ p.SigInvMax ∧ ‖alV s xs‖ ≤ p.D1 then 1 else 0

/-- The mean `E[J X]` of the truncated increment at a state. -/
noncomputable def xJmean (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (ν₀ : ProbabilityMeasure ℝ) (t : ℕ) (s : LGState d)
    (xs : Euc d) : Euc d :=
  ∫ q, xJ p φ σ t s xs q.1 q.2 ∂(nuN d ν₀)

/-- The gated centred increment of round `t`, frozen: `e(s_t) (J X - E[J X])` at the state `s_t` of the path of
`ω` and the randomness `q` of the round. -/
noncomputable def xiU (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (xs : Euc d) {Ω : Type} [MeasurableSpace Ω]
    (G : LGSettingN d Ω) (t : ℕ) (pr : Ω × (Euc d × ℝ)) : Euc d :=
  eInd p xs (stR p φ σ G t pr.1) •
    (xJ p φ σ t (stR p φ σ G t pr.1) xs pr.2.1 pr.2.2 - xJmean p φ σ (G.N t) t (stR p φ σ G t pr.1) xs)

/-- The variance operator of a state, `e γ_U Sᵀ S`. -/
noncomputable def gamOp (p : LGPar d) (xs : Euc d) (s : LGState d) : L d :=
  (eInd p xs s * gamU p) • (ContinuousLinearMap.adjoint s.S).comp s.S

/-- The variance operator of round `t` on the path of `ω`. -/
noncomputable def gamRun (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (xs : Euc d) {Ω : Type} [MeasurableSpace Ω]
    (G : LGSettingN d Ω) (t : ℕ) (ω : Ω) : L d :=
  gamOp p xs (stR p φ σ G t ω)

/-- The regulariser `V₀ = γ_U n d I`. -/
noncomputable def vZero (p : LGPar d) : L d := (gamU p * p.n * d) • (1 : L d)

/-! ## Measurability in the tuple of the state -/

theorem continuous_alV_tup (xs : Euc d) : Continuous (fun a : Tup d => alV (ofTup a) xs) := by
  simp only [alV, ofTup]
  fun_prop

theorem continuous_adjoint_S_tup : Continuous (fun a : Tup d => ContinuousLinearMap.adjoint (ofTup a).S) := by
  simp only [ofTup]
  exact (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Euc d) (F := Euc d)).continuous.comp
    (continuous_fst.comp (continuous_snd.comp continuous_snd))

theorem measurable_eInd_tup (p : LGPar d) (xs : Euc d) : Measurable (fun a : Tup d => eInd p xs (ofTup a)) := by
  unfold eInd
  refine Measurable.ite ?_ measurable_const measurable_const
  have h1 : Continuous (fun a : Tup d => precTrace (ofTup a).S) := by
    simp only [precTrace, ofTup]; fun_prop
  rw [Set.ofPred_and]
  exact (measurableSet_le h1.measurable measurable_const).inter
    (measurableSet_le (continuous_alV_tup xs).norm.measurable measurable_const)

theorem measurable_xJ_tup (p : LGPar d) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (t : ℕ) (xs : Euc d) :
    Measurable (fun a : Tup d × (Euc d × ℝ) => xJ p φ σ t (ofTup a.1) xs a.2.1 a.2.2) := by
  have hD := measurable_rdD_tup p hφ σ t
  have hal : Continuous (fun a : Tup d × (Euc d × ℝ) => alV (ofTup a.1) xs) :=
    (continuous_alV_tup xs).comp continuous_fst
  have hadj : Continuous (fun a : Tup d × (Euc d × ℝ) => ContinuousLinearMap.adjoint (ofTup a.1).S) :=
    continuous_adjoint_S_tup.comp continuous_fst
  have hw : Continuous (fun a : Tup d × (Euc d × ℝ) => a.2.1) := by fun_prop
  have hJ : Measurable (fun a : Tup d × (Euc d × ℝ) => jInd p.n (ofTup a.1) xs a.2.1) := by
    unfold jInd
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le (hal.inner hw).abs.measurable (continuous_const.mul hal.norm).measurable
  have h1 : Continuous (fun a : Tup d × (Euc d × ℝ) => ContinuousLinearMap.adjoint (ofTup a.1).S a.2.1) :=
    hadj.clm_apply hw
  have h2 : Continuous (fun a : Tup d × (Euc d × ℝ) =>
      ContinuousLinearMap.adjoint (ofTup a.1).S (alV (ofTup a.1) xs)) := hadj.clm_apply hal
  have h3 : Continuous (fun a : Tup d × (Euc d × ℝ) => ⟪a.2.1, alV (ofTup a.1) xs⟫) := hw.inner hal
  unfold xJ xCl xFac
  exact hJ.smul (((hD.mul ((measurable_const.add (measurable_const.mul h3.measurable)).sub
    (((measurable_const.mul hD).mul (hw.norm.pow 2 |>.sub continuous_const).measurable)))).smul h1.measurable).sub
    ((measurable_const.mul hD).smul h2.measurable))

theorem measurable_xJmean_tup (p : LGPar d) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (ν₀ : ProbabilityMeasure ℝ)
    (t : ℕ) (xs : Euc d) :
    Measurable (fun a : Tup d => xJmean p φ σ ν₀ t (ofTup a) xs) := by
  have hm := measurable_xJ_tup p hφ σ t xs
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := nuN d ν₀)).measurable

theorem measurable_gamOp_tup (p : LGPar d) (xs : Euc d) : Measurable (fun a : Tup d => gamOp p xs (ofTup a)) := by
  have hS : Continuous (fun a : Tup d => (ofTup a).S) := by simp only [ofTup]; fun_prop
  have hc : Continuous (fun a : Tup d => (ContinuousLinearMap.adjoint (ofTup a).S).comp (ofTup a).S) :=
    continuous_adjoint_S_tup.clm_comp hS
  unfold gamOp
  exact ((measurable_eInd_tup p xs).mul measurable_const).smul hc.measurable

/-! ## The hypotheses of the self-normalised bound -/

theorem measurable_xiU (hRM : RunMeasN) (k : LGConst) (n : ℕ) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ)
    (xs : Euc d) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω) (t : ℕ) :
    Measurable[(G.F t).prod inferInstance] (xiU (anchorPar k d n) φ σ xs G t) := by
  have hst := hRM k d n φ hφ σ Ω G t
  have hΦ : Measurable (fun a : Tup d × (Euc d × ℝ) => eInd (anchorPar k d n) xs (ofTup a.1) •
      (xJ (anchorPar k d n) φ σ t (ofTup a.1) xs a.2.1 a.2.2 -
        xJmean (anchorPar k d n) φ σ (G.N t) t (ofTup a.1) xs)) :=
    ((measurable_eInd_tup _ xs).comp measurable_fst).smul ((measurable_xJ_tup _ hφ σ t xs).sub
      ((measurable_xJmean_tup _ hφ σ (G.N t) t xs).comp measurable_fst))
  exact measurable_frozen_state_vec hst hΦ

theorem measurable_gamRun (hRM : RunMeasN) (k : LGConst) (n : ℕ) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ)
    (xs : Euc d) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω) (t : ℕ) :
    Measurable[G.F t] (gamRun (anchorPar k d n) φ σ xs G t) := by
  have hst := hRM k d n φ hφ σ Ω G t
  have h : gamRun (anchorPar k d n) φ σ xs G t =
      (fun a : Tup d => gamOp (anchorPar k d n) xs (ofTup a)) ∘
        (fun ω => LGState.tup ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) t)) := by
    funext ω
    simp only [Function.comp_apply, ofTup_tup]
    rfl
  rw [h]
  exact (measurable_gamOp_tup _ xs).comp hst

theorem eInd_nonneg (p : LGPar d) (xs : Euc d) (s : LGState d) : 0 ≤ eInd p xs s := by
  unfold eInd; split_ifs <;> norm_num

theorem gamU_nonneg (p : LGPar d) : 0 ≤ gamU p := by unfold gamU; positivity

theorem isPositive_gamOp (p : LGPar d) (xs : Euc d) (s : LGState d) : (gamOp p xs s).IsPositive :=
  (ContinuousLinearMap.isPositive_adjoint_comp_self s.S).smul_of_nonneg
    (mul_nonneg (eInd_nonneg p xs s) (gamU_nonneg p))

theorem inner_gamOp (p : LGPar d) (xs : Euc d) (s : LGState d) (θ : Euc d) :
    ⟪θ, gamOp p xs s θ⟫ = eInd p xs s * gamU p * ‖s.S θ‖ ^ 2 := by
  simp only [gamOp, smul_apply, ContinuousLinearMap.comp_apply, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

/-- `‖S‖ ≤ (tr Sᵀ S)^{1/2}`. -/
theorem opNorm_le_sqrt_precTrace (S : L d) : ‖S‖ ≤ √(precTrace S) :=
  ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg _) fun x =>
    Real.le_sqrt_mul_of_sq_le_mul (norm_nonneg _) (norm_sq_le_precTrace S x)

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

theorem one_le_sJ : 1 ≤ sJ (anchorPar k d n).n := by
  simp only [anchorPar_n, sJ]
  have hn : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by linarith [hb.two_le_n_real])
  have h2 : log 2 ≤ log (2 * (n : ℝ) ^ 3) := log_le_log (by norm_num) (by linarith)
  have hl := Real.log_two_gt_d9
  rw [Real.le_sqrt' (by norm_num)]
  linarith

/-- The bound of the gated increment: `‖ξ‖ ≤ 2(a₁ W_max + b₁)(Σ_max⁻¹)^{1/2}`. -/
theorem norm_xiU_le (φ : Euc d → ℝ) (σ : ℝ) (xs : Euc d) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω)
    (t : ℕ) (pr : Ω × (Euc d × ℝ)) :
    ‖xiU (anchorPar k d n) φ σ xs G t pr‖ ≤
      2 * ((aOne (anchorPar k d n) * (anchorPar k d n).Wmax + bOne (anchorPar k d n)) *
        √(anchorPar k d n).SigInvMax) := by
  obtain ⟨s, hs⟩ : ∃ s, s = stR (anchorPar k d n) φ σ G t pr.1 := ⟨_, rfl⟩
  have hc0 : 0 ≤ (aOne (anchorPar k d n) * (anchorPar k d n).Wmax + bOne (anchorPar k d n)) *
      √(anchorPar k d n).SigInvMax := by
    have := hb.Dmax_pos; have := hb.Wmax_pos; have := hb.kap_pos; have := hb.lam_pos; have := hb.eta_pos
    have := hb.D1_pos; have := sJ_nonneg (anchorPar k d n).n
    unfold aOne bOne; positivity
  unfold xiU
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
    have hmean : ‖xJmean (anchorPar k d n) φ σ (G.N t) t s xs‖ ≤
        (aOne (anchorPar k d n) * (anchorPar k d n).Wmax + bOne (anchorPar k d n)) *
          √(anchorPar k d n).SigInvMax := by
      unfold xJmean
      refine (norm_integral_le_of_norm_le_const (ae_of_all _ hbd)).trans ?_
      simp
    refine (norm_sub_le _ _).trans ?_
    linarith [hbd pr.2]
  · rw [zero_smul, norm_zero]
    positivity

/-- The step of Lemma C.4 of the paper for the gated increment: `∫ exp⟨θ, ξ_t⟩ dν ≤ exp(⟨θ, Γ_t θ⟩/2)`. -/
theorem integral_exp_inner_xiU_le {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (xs : Euc d) {Ω : Type}
    [MeasurableSpace Ω] (G : LGSettingN d Ω) (t : ℕ) (ω : Ω) (θ : Euc d) :
    ∫ q, exp ⟪θ, xiU (anchorPar k d n) φ σ xs G t (ω, q)⟫ ∂(nuN d (G.N t)) ≤
      exp (⟪θ, gamRun (anchorPar k d n) φ σ xs G t ω θ⟫ / 2) := by
  obtain ⟨s, hs⟩ : ∃ s, s = stR (anchorPar k d n) φ σ G t ω := ⟨_, rfl⟩
  unfold xiU gamRun
  simp only
  rw [← hs, inner_gamOp]
  unfold eInd
  split_ifs with hg
  · simp only [one_smul, one_mul]
    exact integral_exp_inner_xJ_sub_le _ σ t s xs hφ (G.N t) hb.Dmax_pos.le hb.Wmax_pos.le hb.kap_pos.le hb.lam_pos.le
      hb.eta_pos.le hg.2 hb.one_le_sJ θ
  · simp

theorem aOne_pos : 0 < aOne (anchorPar k d n) := by
  have := hb.Dmax_pos; have := hb.kap_pos; have := hb.lam_pos; have := hb.eta_pos; have := hb.D1_pos
  have := hb.Wmax_pos; have := sJ_nonneg (anchorPar k d n).n
  unfold aOne; positivity

theorem bOne_nonneg : 0 ≤ bOne (anchorPar k d n) := by
  have := hb.Dmax_pos; have := hb.kap_pos; have := hb.lam_pos; have := hb.D1_pos
  have := sJ_nonneg (anchorPar k d n).n
  unfold bOne; positivity

theorem gamU_pos : 0 < gamU (anchorPar k d n) := by
  have := hb.aOne_pos; have := hb.bOne_nonneg
  unfold gamU; positivity

theorem vZero_coef_pos : 0 < gamU (anchorPar k d n) * (anchorPar k d n).n * d := by
  have := hb.gamU_pos
  simp only [anchorPar_n]
  have := hb.n_pos; have := hb.d_pos
  positivity

theorem isPositive_vZero : (vZero (anchorPar k d n)).IsPositive :=
  ContinuousLinearMap.isPositive_smul_one hb.vZero_coef_pos.le

theorem isUnit_vZero : IsUnit (vZero (anchorPar k d n)) :=
  ContinuousLinearMap.isUnit_smul_one hb.vZero_coef_pos.ne'

/-- **The mixture event** (step (i) of Lemma C.4 of the paper): `P(∃ T, 2 log n + log(det N_T / det V₀) ≤
⟨S_T, N_T⁻¹ S_T⟩) ≤ 1/n` for the gated increments of the run. -/
theorem measure_mix_le (hRM : RunMeasN) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (xs : Euc d) {Ω : Type}
    [MeasurableSpace Ω] (G : LGSettingN d Ω) :
    G.P {ω | ∃ T, 2 * log n +
        log (LinearMap.det (gsum (vZero (anchorPar k d n)) (gamRun (anchorPar k d n) φ σ xs G) T ω :
            Euc d →ₗ[ℝ] Euc d) / LinearMap.det (vZero (anchorPar k d n) : Euc d →ₗ[ℝ] Euc d)) ≤
      ⟪vsum (xiU (anchorPar k d n) φ σ xs G) (LGSettingWN.U G) T ω,
        Ring.inverse (gsum (vZero (anchorPar k d n)) (gamRun (anchorPar k d n) φ σ xs G) T ω)
          (vsum (xiU (anchorPar k d n) φ σ xs G) (LGSettingWN.U G) T ω)⟫} ≤ ENNReal.ofReal (1 / n) := by
  have := G.isProb
  have h := measure_exists_selfNorm_ge_le (LGSettingWN.measurable_U G) (LGSettingWN.indep_U G)
    (LGSettingWN.map_U G) (measurable_xiU hRM k n hφ σ xs G) (hb.norm_xiU_le φ σ xs G)
    (measurable_gamRun hRM k n hφ σ xs G)
    (fun t ω => isPositive_gamOp (anchorPar k d n) xs (stR (anchorPar k d n) φ σ G t ω))
    (hb.integral_exp_inner_xiU_le hφ σ xs G) hb.isPositive_vZero hb.isUnit_vZero (δ := 1 / n)
    (by have := hb.n_pos; positivity)
  simp only [one_div_one_div] at h
  exact h

end Blk

end BcoDim.Width
