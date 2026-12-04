/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.N3.Chains
public import BcoDim.Stage.BatchUla.Lemma
public import BcoDim.Stage.BatchUla.Item4
public import BcoDim.Stage.N3.Step

@[expose] public section

/-!
# Items 3 and 4 of the calibrated stage, at fixed coins and noise

Given the coins and the noise `ζ k` of every step, the input of step `k` has the law `inLaw P ζ k`: `ζ k` and
`B₀ + 1` independent standard Gaussian directions. Under these laws:

* Item 3 (`item3N_le`): the stage and the chain with the exact gradient and the same noise differ at each step by the
  error of the batch estimate only, so one step brings `‖x - x̃‖²` to at most `(1 - a')² ‖x - x̃‖² + (h'²/B₀) V`
  (`V = (17/2) n L²` of Lemma 5.3 of the paper), and by `lintegral_cOut_le` and Markov's inequality the
  second-half means differ by more than `γG/(4000D)` with probability at most `(R/D)²/(64K)`. The constant is that of
  the stage: `2 (h/2)² V/(B₀ (1 - (1 - a/2)²)) ≤ V₀ ≤ ηγV` (`item3N_const_le`).
* Item 4 (`lintegral_out_tilde_ula_le`): the chain with the exact gradient and the ULA chain at `(h', a', ν)` driven
  by the direction `Z` of the noise differ at each step by `(2h'ν)^{1/2} (X^{1/2} - 1) Z`, so one step brings the gap
  to at most `(1 - a')² ‖x - x̂‖² + 2h'ν n (X_k^{1/2} - 1)²` (`cStepHyp_tilde_ula`). On `Σ_k (X_k^{1/2} - 1)² ≤ 7.8 b/B₀`
  the mean square gap of the second-half means is at most `2R²/(C₀B₀)` (`item4N_const_le`, with `T_B ≥ 10`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage.N3

open BcoDim BcoDim.Count BcoDim.Lib.Bandit.Machine BcoDim.Stage

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

section Laws

variable (P : OctParams)

/-- The law of the input of step `k` at the coins and noise `ζ k`. -/
def inLaw (ζ : ℕ → ZetaN P.B0) (k : ℕ) : Measure (InN E P.B0) :=
  (Measure.pi fun _ : Fin (P.B0 + 1) => stdGaussian E).map (fun V => (ζ k, V))

instance (ζ : ℕ → ZetaN P.B0) (k : ℕ) : IsProbabilityMeasure (inLaw (E := E) P ζ k) :=
  by unfold inLaw; infer_instance

omit [BorelSpace E] in
theorem lintegral_inLaw {f : InN E P.B0 → ℝ≥0∞} (hf : Measurable f) (ζ : ℕ → ZetaN P.B0) (k : ℕ) :
    ∫⁻ ξ, f ξ ∂inLaw P ζ k = ∫⁻ V, f (ζ k, V) ∂(Measure.pi fun _ : Fin (P.B0 + 1) => stdGaussian E) :=
  lintegral_map hf measurable_prodMk_left

/-- The output of a chain of the form of a stage over `nstepsN P` steps from `y`. -/
def outN (X : StState E → InN E P.B0 → E) (y : E) (ω : Fin (nstepsN P) → InN E P.B0) : E :=
  stageOutN P (pathMap (cStep (burnN P) X) (nstepsN P) (stageInit y) ω)

theorem measurable_outN {X : StState E → InN E P.B0 → E} (hX : Measurable fun p : StState E × InN E P.B0 => X p.1 p.2)
    (y : E) : Measurable (outN P X y) :=
  (measurable_stageOutN P).comp ((measurable_pathMap _ (measurable_cStep (burnN P) X hX) (nstepsN P)).comp
    (measurable_const.prodMk measurable_id))

theorem stageN_burn_pos (hR : RegimeCore P) : 0 < burnN P := by
  have hB : (0 : ℝ) < P.B0 := Nat.cast_pos.2 (stage_B0_pos hR)
  have hT : 0 < P.T := div_pos (stage_γ_pos hR) (stage_η_pos hR)
  exact Nat.mul_pos (by have := stage_M_ge hR; omega) (Nat.ceil_pos.2 (by positivity))

end Laws

section Item3

variable (P : OctParams) (φ : E → ℝ)

omit [BorelSpace E] in
/-- The noise cancels in the difference of the stage and of the chain with the exact gradient. -/
theorem stXN_sub_tildeXN (hB : 0 < P.B0) (q q' : StState E) (hc : q.1 = q'.1) (ξ : InN E P.B0) :
    stXN P φ q ξ - tildeXN P φ q' ξ = (driftExN P φ q - driftExN P φ q') -
      (P.h / 2 / P.B0) • ∑ i : Fin P.B0, (pairEst P φ (q.1 + q.2.1) (ξ.2 i.castSucc) -
        steinGrad φ P.s (q.1 + q.2.1)) := by
  rw [stXN_eq]
  unfold tildeXN driftExN
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_sub, ← hc]
  have e : (P.h / 2 / P.B0) • (P.B0 • steinGrad φ P.s (q.1 + q.2.1)) = (P.h / 2) • steinGrad φ P.s (q.1 + q.2.1) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, div_mul_cancel₀ _ (Nat.cast_pos.2 hB).ne']
  rw [e]
  abel

theorem continuous_steinGrad_of_stepHyp {L : ℝ} (hS : StepHyp P φ L) : Continuous (steinGrad φ P.s) :=
  (LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm]
    exact (steinGrad_lip hS.L_pos.le hS.lip hS.s_pos x y).trans (le_of_eq (by
      rw [Real.coe_toNNReal _ (by have := hS.L_pos; have := hS.s_pos; positivity)])) :
    LipschitzWith (√(2 / Real.pi) * L / P.s).toNNReal (steinGrad φ P.s)).continuous

/-- The drift of the chains with the exact gradient contracts by `1 - a'` at the same centre. -/
theorem norm_driftExN_sub_le {L : ℝ} (hS : StepHyp P φ L) (q q' : StState E) (hc : q.1 = q'.1) :
    ‖driftExN P φ q - driftExN P φ q'‖ ≤ (1 - (2 * P.TB)⁻¹) * ‖q.2.1 - q'.2.1‖ := by
  have hF := firstOrder_smoothed hS.L_pos.le hS.lip hS.convex hS.s_pos
  have hLsm : 0 < √(2 / Real.pi) * L / P.s := by
    have : 0 < √(2 / Real.pi) := Real.sqrt_pos.2 (by positivity)
    have := hS.L_pos
    have := hS.s_pos
    positivity
  have ha : (2 * P.TB)⁻¹ = P.TB⁻¹ / 2 := by rw [mul_inv]; ring
  have ha0 := hS.a_pos
  have ha1 := hS.a_le
  have hL := hS.hL
  have hh := hS.h_pos
  unfold driftExN
  rw [← hc]
  refine norm_driftMap_sub_le hF hLsm (by rw [ha]; linarith) (by linarith) ?_ q.1 q.2.1 q'.2.1
  rw [ha]
  have e : P.h / 2 * (√(2 / Real.pi) * L / P.s) = P.h * (√(2 / Real.pi) * L / P.s) / 2 := by ring
  rw [e]
  linarith

/-- Item 3, one step: `E ‖x' - x̃'‖² ≤ (1 - a')² ‖x - x̃‖² + (h'²/B₀) V`. -/
theorem cStepHyp_st_tilde {L : ℝ} (hS : StepHyp P φ L) (ζ : ℕ → ZetaN P.B0) :
    CStepHyp (stXN P φ) (tildeXN P φ) (inLaw P ζ) ((1 - (2 * P.TB)⁻¹) ^ 2)
      (fun _ => (P.h / 2) ^ 2 / P.B0 * (17 / 2 * Module.finrank ℝ E * L ^ 2)) := by
  intro k q q' hc
  have hφm : Measurable φ := (continuous_of_lip hS.lip).measurable
  have hg := continuous_steinGrad_of_stepHyp P φ hS
  set y := q.1 + q.2.1
  set g := steinGrad φ P.s y
  set A := driftExN P φ q - driftExN P φ q'
  set c := P.h / 2 / P.B0
  set Y : E → E := fun W => pairEst P φ y W - g
  have hY : Integrable Y (stdGaussian E) := (integrable_pairEst P hS.L_pos.le hS.lip y).sub (integrable_const g)
  have hY2 : Integrable (fun W => ‖Y W‖ ^ 2) (stdGaussian E) :=
    (integral_norm_sub_pairEst_le P hS.L_pos hS.lip hS.s_pos hS.dim y).1
  have hY0 : ∫ W, Y W ∂stdGaussian E = 0 := by
    simp only [Y]
    rw [integral_sub (integrable_pairEst P hS.L_pos.le hS.lip y) (integrable_const g),
      integral_pairEst P hS.L_pos.le hS.lip y, integral_const, probReal_univ, one_smul, sub_self]
  have hYm : Measurable Y := by
    have : Continuous Y := by
      simp only [Y, pairEst]
      have := continuous_of_lip hS.lip
      fun_prop
    exact this.measurable
  have hfW : Measurable fun W : Fin P.B0 → E => ENNReal.ofReal (‖A - c • ∑ i, Y (W i)‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.sub (measurable_const.smul
      (Finset.measurable_sum _ fun j _ => hYm.comp (measurable_pi_apply j)))).norm.pow_const 2)
  have hfm : Measurable fun ξ : InN E P.B0 => ENNReal.ofReal (‖stXN P φ q ξ - tildeXN P φ q' ξ‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp ((((measurable_stXN P φ hφm).comp (measurable_const.prodMk measurable_id)).sub
      ((measurable_tildeXN P φ hg).comp (measurable_const.prodMk measurable_id))).norm.pow_const 2)
  rw [lintegral_inLaw P hfm]
  have hpt : ∀ V : Fin (P.B0 + 1) → E, ENNReal.ofReal (‖stXN P φ q (ζ k, V) - tildeXN P φ q' (ζ k, V)‖ ^ 2) =
      ENNReal.ofReal (‖A - c • ∑ i : Fin P.B0, Y (V i.castSucc)‖ ^ 2) := fun V =>
    congrArg (fun x => ENNReal.ofReal (‖x‖ ^ 2)) (stXN_sub_tildeXN P φ hS.B0_pos q q' hc (ζ k, V))
  simp_rw [hpt]
  have hW : ∫⁻ V, ENNReal.ofReal (‖A - c • ∑ i : Fin P.B0, Y (V i.castSucc)‖ ^ 2)
      ∂(Measure.pi fun _ : Fin (P.B0 + 1) => stdGaussian E) =
      ∫⁻ W, ENNReal.ofReal (‖A - c • ∑ i, Y (W i)‖ ^ 2) ∂(Measure.pi fun _ : Fin P.B0 => stdGaussian E) := by
    have := lintegral_pi_castSucc_last (E := E) (B := P.B0)
      (F := fun W _ => ENNReal.ofReal (‖A - c • ∑ i, Y (W i)‖ ^ 2)) (hfW.comp measurable_fst)
    simpa only [lintegral_const, measure_univ, mul_one] using this
  rw [hW]
  obtain ⟨hint, heq⟩ := integral_norm_sub_smul_sum_pi (stdGaussian E) hY hY2 hY0 A c P.B0
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _), heq]
  refine ENNReal.ofReal_le_ofReal ?_
  have hA := norm_driftExN_sub_le P φ hS q q' hc
  have ha0 : 0 ≤ 1 - (2 * P.TB)⁻¹ := by
    have : (2 * P.TB)⁻¹ = P.TB⁻¹ / 2 := by rw [mul_inv]; ring
    rw [this]; linarith [hS.a_le]
  have hA2 : ‖A‖ ^ 2 ≤ (1 - (2 * P.TB)⁻¹) ^ 2 * ‖q.2.1 - q'.2.1‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hA 2
  have hV := (integral_norm_sub_pairEst_le P hS.L_pos hS.lip hS.s_pos hS.dim y).2
  have hB : (0 : ℝ) < P.B0 := Nat.cast_pos.2 hS.B0_pos
  have e : c ^ 2 * (P.B0 * ∫ W, ‖Y W‖ ^ 2 ∂stdGaussian E) =
      (P.h / 2) ^ 2 / P.B0 * ∫ W, ‖Y W‖ ^ 2 ∂stdGaussian E := by
    simp only [c]
    field_simp
  rw [e]
  have h2 : (P.h / 2) ^ 2 / P.B0 * ∫ W, ‖Y W‖ ^ 2 ∂stdGaussian E ≤
      (P.h / 2) ^ 2 / P.B0 * (17 / 2 * Module.finrank ℝ E * L ^ 2) :=
    mul_le_mul_of_nonneg_left hV (by positivity)
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The constant of item 3: `Σ_{j<N} (h'²/B₀) V/((1 - (1 - a')²) b) ≤ V₀ = h² V/(B₀ (1 - (1 - a)²))`. -/
theorem item3N_const_le {L : ℝ} (hS : StepHyp P φ L) (hb : 0 < burnN P) {V : ℝ} (hV : 0 ≤ V) :
    (∑ _j ∈ Finset.range (nstepsN P), (P.h / 2) ^ 2 / P.B0 * V) / ((1 - (1 - (2 * P.TB)⁻¹) ^ 2) * burnN P) ≤
      tildeV0 P V := by
  have hB : (0 : ℝ) < P.B0 := Nat.cast_pos.2 hS.B0_pos
  have hbR : (0 : ℝ) < burnN P := Nat.cast_pos.2 hb
  have ha0 := hS.a_pos
  have ha1 := hS.a_le
  have hh := hS.h_pos
  set a := P.TB⁻¹ with ha
  have h2a : (2 * P.TB)⁻¹ = a / 2 := by rw [mul_inv, ha]; ring
  have hd1 : 0 < 2 * a - a ^ 2 / 2 := by nlinarith
  have hd2 : 0 < 2 * a - a ^ 2 := by nlinarith
  have e1 : (∑ _j ∈ Finset.range (nstepsN P), (P.h / 2) ^ 2 / P.B0 * V) / ((1 - (1 - (2 * P.TB)⁻¹) ^ 2) * burnN P) =
      P.h ^ 2 * V / (P.B0 * (2 * a - a ^ 2 / 2)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, nstepsN, Nat.cast_mul, Nat.cast_two, h2a]
    have e : 1 - (1 - a / 2) ^ 2 = (2 * a - a ^ 2 / 2) / 2 := by ring
    rw [e]
    field_simp
  have e2 : tildeV0 P V = P.h ^ 2 * V / (P.B0 * (2 * a - a ^ 2)) := by
    unfold tildeV0
    rw [← ha]
    congr 2
    ring
  rw [e1, e2]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (by nlinarith) hB.le)

/-- Item 3 at fixed coins and noise: `P(‖x̄ - x̄̃‖ > γG/(4000D)) ≤ (R/D)²/(64K)`. -/
theorem item3N_le {ψs : ℝ} {Kout : Set E} (hR : Regime P) (hF : StageFrame P φ ψs Kout) (ζ : ℕ → ZetaN P.B0)
    (y : E) :
    (Measure.pi fun k : Fin (nstepsN P) => inLaw (E := E) P ζ k)
      {ω | P.γ * P.G / (4000 * P.D) < ‖outN P (stXN P φ) y ω - outN P (tildeXN P φ) y ω‖} ≤
      ENNReal.ofReal ((P.R / P.D) ^ 2 / (64 * P.K)) := by
  have hS := stepHyp_of_regime P hR hF
  have hφm : Measurable φ := (continuous_of_lip hF.lip).measurable
  have hg := continuous_steinGrad_of_stepHyp P φ hS
  have hγ := stage_γ_pos hR.core
  have hD := stage_D_pos P hR
  have hG := hR.pos_G
  have hb := stageN_burn_pos P hR
  set μ := Measure.pi fun k : Fin (nstepsN P) => inLaw (E := E) P ζ k
  set θ := P.γ * P.G / (4000 * P.D) with hθ
  have hθ0 : 0 < θ := by positivity
  set L := 5 / 2 * P.CL / √(P.n : ℝ)
  set V := 17 / 2 * Module.finrank ℝ E * L ^ 2
  have hV : 0 ≤ V := by positivity
  have hm1 := measurable_outN P (measurable_stXN P φ hφm) y
  have hm2 := measurable_outN P (measurable_tildeXN P φ hg) y
  have hf : AEMeasurable (fun ω => ENNReal.ofReal (‖outN P (stXN P φ) y ω - outN P (tildeXN P φ) y ω‖ ^ 2)) μ :=
    (ENNReal.measurable_ofReal.comp ((hm1.sub hm2).norm.pow_const 2)).aemeasurable
  have hsub : {ω | θ < ‖outN P (stXN P φ) y ω - outN P (tildeXN P φ) y ω‖} ⊆
      {ω | ENNReal.ofReal (θ ^ 2) ≤ ENNReal.ofReal (‖outN P (stXN P φ) y ω - outN P (tildeXN P φ) y ω‖ ^ 2)} :=
    fun ω hω => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hθ0.le (le_of_lt hω) 2)
  have hθ2 : ENNReal.ofReal (θ ^ 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have ha0 := hS.a_pos
  have ha1 := hS.a_le
  have h2a : (2 * P.TB)⁻¹ = P.TB⁻¹ / 2 := by rw [mul_inv]; ring
  have hρ0 : 0 ≤ (1 - (2 * P.TB)⁻¹) ^ 2 := sq_nonneg _
  have hρ1 : (1 - (2 * P.TB)⁻¹) ^ 2 < 1 := by rw [h2a]; nlinarith
  have hc : ∀ _k : ℕ, 0 ≤ (P.h / 2) ^ 2 / P.B0 * V := fun _ => by
    have : (0 : ℝ) < P.B0 := Nat.cast_pos.2 hS.B0_pos
    positivity
  have hL2 := lintegral_cOut_le (burnN P) (inLaw P ζ) (measurable_stXN P φ hφm) (measurable_tildeXN P φ hg) hρ0 hρ1
    hc (cStepHyp_st_tilde P φ hS ζ) hb y (le_refl (nstepsN P))
  have hV75 : tildeV0 P V ≤ 75 * P.CL ^ 2 * P.η * P.γ := by
    refine (tildeV0_le P φ hS hγ hV).trans ?_
    have hn := stage_n_pos P hR
    have hη := stage_η_pos hR.core
    have e : V = 425 / 8 * P.CL ^ 2 := by
      simp only [V, L]
      rw [hF.dim, div_pow, Real.sq_sqrt hn.le]
      field_simp
      ring
    rw [e]
    have hc : 0 ≤ P.η * P.γ * P.CL ^ 2 := by positivity
    have e1 : P.η * P.γ * (425 / 8 * P.CL ^ 2) = 425 / 8 * (P.η * P.γ * P.CL ^ 2) := by ring
    have e2 : 75 * P.CL ^ 2 * P.η * P.γ = 75 * (P.η * P.γ * P.CL ^ 2) := by ring
    linarith
  have hK := item3N_const_le P φ hS hb hV
  calc μ {ω | θ < ‖outN P (stXN P φ) y ω - outN P (tildeXN P φ) y ω‖}
      ≤ μ {ω | ENNReal.ofReal (θ ^ 2) ≤ ENNReal.ofReal (‖outN P (stXN P φ) y ω - outN P (tildeXN P φ) y ω‖ ^ 2)} :=
        measure_mono hsub
    _ ≤ (∫⁻ ω, ENNReal.ofReal (‖outN P (stXN P φ) y ω - outN P (tildeXN P φ) y ω‖ ^ 2) ∂μ) /
          ENNReal.ofReal (θ ^ 2) := meas_ge_le_lintegral_div hf hθ2 ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (tildeV0 P V) / ENNReal.ofReal (θ ^ 2) :=
        ENNReal.div_le_div_right (hL2.trans (ENNReal.ofReal_le_ofReal hK)) _
    _ = ENNReal.ofReal (tildeV0 P V / θ ^ 2) := (ENNReal.ofReal_div_of_pos (by positivity)).symm
    _ ≤ ENNReal.ofReal ((P.R / P.D) ^ 2 / (64 * P.K)) := ENNReal.ofReal_le_ofReal (item3_const_le P hR hV75)

end Item3

section Item4

variable (P : OctParams) (φ : E → ℝ)

omit [BorelSpace E] in
/-- The chain with the exact gradient and the ULA chain on the direction of the noise differ at a step by
`(2h'ν)^{1/2} (X^{1/2} - 1) Z`. -/
theorem tildeXN_sub_ulaZN (hB : 0 < P.B0) (hκ : P.κ ≠ 0) (hC0 : P.C0 ≠ 0) (hn : (P.n : ℝ) ≠ 0) (hh : 0 ≤ P.h)
    (hν : 0 ≤ P.ν) (q q' : StState E) (ξ : InN E P.B0) :
    tildeXN P φ q ξ - ulaZN P φ q' ξ = (driftExN P φ q - driftExN P φ q') +
      (√(2 * (P.h / 2) * P.ν) * (√(statX P.B0 ξ.1.1 ξ.1.2) - 1)) • zdirN P ξ.1 ξ.2 := by
  unfold tildeXN ulaZN ulaXN driftExN
  rw [nzN_eq_smul, nzS_eq P hB hκ hC0 hn, Real.sqrt_mul (by positivity)]
  rw [mul_sub, mul_one]
  simp only [sub_smul]
  abel

/-- Item 4, one step: `E ‖x̃' - x̂'‖² ≤ (1 - a')² ‖x̃ - x̂‖² + 2h'ν n (X_k^{1/2} - 1)²`. -/
theorem cStepHyp_tilde_ula {L : ℝ} (hS : StepHyp P φ L) (hκ : P.κ ≠ 0) (hC0 : P.C0 ≠ 0) (hn : (P.n : ℝ) ≠ 0)
    (hν : 0 ≤ P.ν) (ζ : ℕ → ZetaN P.B0) :
    CStepHyp (tildeXN P φ) (ulaZN P φ) (inLaw P ζ) ((1 - (2 * P.TB)⁻¹) ^ 2)
      (fun k => 2 * (P.h / 2) * P.ν * Module.finrank ℝ E * (√(statX P.B0 (ζ k).1 (ζ k).2) - 1) ^ 2) := by
  intro k q q' hc
  have hg := continuous_steinGrad_of_stepHyp P φ hS
  have hh := hS.h_pos
  set A := driftExN P φ q - driftExN P φ q'
  set t := √(2 * (P.h / 2) * P.ν) * (√(statX P.B0 (ζ k).1 (ζ k).2) - 1)
  have hfm : Measurable fun ξ : InN E P.B0 => ENNReal.ofReal (‖tildeXN P φ q ξ - ulaZN P φ q' ξ‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp ((((measurable_tildeXN P φ hg).comp (measurable_const.prodMk measurable_id)).sub
      ((measurable_ulaZN P φ hg).comp (measurable_const.prodMk measurable_id))).norm.pow_const 2)
  rw [lintegral_inLaw P hfm]
  have hpt : ∀ V : Fin (P.B0 + 1) → E, ENNReal.ofReal (‖tildeXN P φ q (ζ k, V) - ulaZN P φ q' (ζ k, V)‖ ^ 2) =
      ENNReal.ofReal (‖A + t • zdirN P (ζ k) V‖ ^ 2) := fun V =>
    congrArg (fun x => ENNReal.ofReal (‖x‖ ^ 2)) (tildeXN_sub_ulaZN P φ hS.B0_pos hκ hC0 hn hh.le hν q q' (ζ k, V))
  simp_rw [hpt]
  have hZm : Measurable fun Z : E => ENNReal.ofReal (‖A + t • Z‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.add (measurable_id.const_smul t)).norm.pow_const 2)
  have hmap : ∫⁻ V, ENNReal.ofReal (‖A + t • zdirN P (ζ k) V‖ ^ 2)
      ∂(Measure.pi fun _ : Fin (P.B0 + 1) => stdGaussian E) =
      ∫⁻ Z, ENNReal.ofReal (‖A + t • Z‖ ^ 2) ∂stdGaussian E := by
    calc ∫⁻ V, ENNReal.ofReal (‖A + t • zdirN P (ζ k) V‖ ^ 2) ∂(Measure.pi fun _ : Fin (P.B0 + 1) => stdGaussian E)
        = ∫⁻ Z, ENNReal.ofReal (‖A + t • Z‖ ^ 2)
            ∂((Measure.pi fun _ : Fin (P.B0 + 1) => stdGaussian E).map (zdirN P (ζ k))) :=
          (lintegral_map hZm (measurable_zdirN_right P (ζ k))).symm
      _ = ∫⁻ Z, ENNReal.ofReal (‖A + t • Z‖ ^ 2) ∂stdGaussian E := by rw [map_zdirN_std]
  rw [hmap]
  obtain ⟨hint, heq⟩ := integral_norm_add_smul_std A t
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _), heq]
  refine ENNReal.ofReal_le_ofReal ?_
  have hA := norm_driftExN_sub_le P φ hS q q' hc
  have ha0 : 0 ≤ 1 - (2 * P.TB)⁻¹ := by
    have : (2 * P.TB)⁻¹ = P.TB⁻¹ / 2 := by rw [mul_inv]; ring
    rw [this]; linarith [hS.a_le]
  have hA2 : ‖A‖ ^ 2 ≤ (1 - (2 * P.TB)⁻¹) ^ 2 * ‖q.2.1 - q'.2.1‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hA 2
  have ht : t ^ 2 * Module.finrank ℝ E =
      2 * (P.h / 2) * P.ν * Module.finrank ℝ E * (√(statX P.B0 (ζ k).1 (ζ k).2) - 1) ^ 2 := by
    simp only [t]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  linarith

/-- The constant of item 4: `2h'ν n Y/((1 - (1 - a')²) b) ≤ 2R²/(C₀B₀)` for `Y ≤ 7.8 b/B₀`. -/
theorem item4N_const_le (hR : RegimeCore P) {Y : ℝ} (hY : Y ≤ 39 / 5 * burnN P / P.B0) :
    2 * (P.h / 2) * P.ν * P.n * Y / ((1 - (1 - (2 * P.TB)⁻¹) ^ 2) * burnN P) ≤ 2 * P.R ^ 2 / (P.C0 * P.B0) := by
  have hTB := hR.TB_ge
  have ha : 0 < P.TB⁻¹ := inv_pos.2 (by linarith)
  have ha1 : P.TB⁻¹ ≤ 1 / 10 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hTB
  have hγ := stage_γ_pos hR
  have hC0 := stage_C0_pos hR
  have hG := hR.pos_G
  have hn : (0 : ℝ) < P.n := Nat.cast_pos.2 (by have := hR.pos_n; omega)
  have hB0 : (0 : ℝ) < P.B0 := Nat.cast_pos.2 (stage_B0_pos hR)
  have hburn : (0 : ℝ) < burnN P := Nat.cast_pos.2 (stageN_burn_pos P hR)
  set a := P.TB⁻¹ with hadef
  have h2a : (2 * P.TB)⁻¹ = a / 2 := by rw [mul_inv, hadef]; ring
  rw [h2a]
  have hb : 0 < 1 - (1 - a / 2) ^ 2 := by nlinarith
  set u := P.R ^ 2 / (P.C0 * P.B0) with hu
  have hu0 : 0 < u := by have := hR.pos_R; positivity
  have hh : P.h = a * P.γ := by
    rw [hadef, stage_TB_inv, div_mul_cancel₀ _ hγ.ne']
  have hγν : P.γ * P.ν * P.n = u * P.B0 / 4 := by
    rw [hu]
    unfold OctParams.γ OctParams.ν
    have := hG.ne'; have := hC0.ne'; have := hn.ne'; have := hB0.ne'
    field_simp
  have e : 2 * (P.h / 2) * P.ν * P.n * Y = a * u * (P.B0 * Y) / 4 := by
    rw [hh]
    linear_combination (a * Y) * hγν
  have hBY : P.B0 * Y ≤ 39 / 5 * burnN P := by
    have := (le_div_iff₀ hB0).1 hY
    linarith
  have hab : 39 / 20 * a ≤ 2 * (1 - (1 - a / 2) ^ 2) := by
    nlinarith [mul_nonneg ha.le (by linarith : (0 : ℝ) ≤ 1 / 10 - a)]
  rw [div_le_iff₀ (mul_pos hb hburn), e]
  have h1 : a * u * (P.B0 * Y) / 4 ≤ a * u * (39 / 5 * burnN P) / 4 := by gcongr
  have h2 := mul_le_mul_of_nonneg_right hab (mul_pos hu0 hburn).le
  have e2 : 2 * P.R ^ 2 / (P.C0 * P.B0) = 2 * u := by rw [hu]; ring
  rw [e2]
  nlinarith

/-- Item 4 at fixed coins and noise: `E ‖x̄̃ - x̄̂‖² ≤ Σ_j 2h'ν n (X_j^{1/2} - 1)²/((1 - (1 - a')²) b)`. -/
theorem lintegral_out_tilde_ula_le {ψs : ℝ} {Kout : Set E} (hR : RegimeCore P) (hF : StageFrame P φ ψs Kout)
    (ζ : ℕ → ZetaN P.B0) (y : E) :
    ∫⁻ ω, ENNReal.ofReal (‖outN P (tildeXN P φ) y ω - outN P (ulaZN P φ) y ω‖ ^ 2)
        ∂(Measure.pi fun k : Fin (nstepsN P) => inLaw (E := E) P ζ k) ≤
      ENNReal.ofReal (2 * (P.h / 2) * P.ν * P.n * (∑ j ∈ Finset.range (nstepsN P),
        (√(statX P.B0 (ζ j).1 (ζ j).2) - 1) ^ 2) / ((1 - (1 - (2 * P.TB)⁻¹) ^ 2) * burnN P)) := by
  have hS := stepHyp_of_regime P hR hF
  have hg := continuous_steinGrad_of_stepHyp P φ hS
  have hb := stageN_burn_pos P hR
  have hκ : P.κ ≠ 0 := (lt_of_lt_of_le one_pos (stage_κ_ge hR)).ne'
  have hC0 := (stage_C0_pos hR).ne'
  have hn : (P.n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := hR.pos_n; omega)
  have hν := (stage_ν_pos P hR).le
  have hh := stage_h_pos hR
  have ha0 := hS.a_pos
  have ha1 := hS.a_le
  have h2a : (2 * P.TB)⁻¹ = P.TB⁻¹ / 2 := by rw [mul_inv]; ring
  have hρ0 : 0 ≤ (1 - (2 * P.TB)⁻¹) ^ 2 := sq_nonneg _
  have hρ1 : (1 - (2 * P.TB)⁻¹) ^ 2 < 1 := by rw [h2a]; nlinarith
  have hc : ∀ k : ℕ, 0 ≤ 2 * (P.h / 2) * P.ν * Module.finrank ℝ E * (√(statX P.B0 (ζ k).1 (ζ k).2) - 1) ^ 2 :=
    fun k => by positivity
  have hL2 := lintegral_cOut_le (burnN P) (inLaw P ζ) (measurable_tildeXN P φ hg) (measurable_ulaZN P φ hg) hρ0 hρ1
    hc (cStepHyp_tilde_ula P φ hS hκ hC0 hn hν ζ) hb y (le_refl (nstepsN P))
  refine hL2.trans (le_of_eq ?_)
  congr 1
  rw [hF.dim, Finset.mul_sum]

end Item4

end

end BcoDim.Stage.N3
