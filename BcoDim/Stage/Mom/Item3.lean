/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.Mom.Batch
public import BcoDim.Stage.Mom.Gauss
public import BcoDim.Stage.Mom.Couple
public import BcoDim.Stage.Spec.Item3Mom
public import BcoDim.Stage.Lift.Good
public import BcoDim.Stage.Mom.Pair

@[expose] public section

/-!
# Item 3 of the stage at the moment `p = 2q`

At fixed coins and noise, the stage and the chain with the exact gradient differ at a step by `Φ - h' ξ`
(`stXN_sub_tildeXN`): `Φ` the difference of the exact drifts, `‖Φ‖ ≤ (1 - a) ‖d‖` with `a = 1/(2 T_B)`
(`norm_driftExN_sub_le`), `h' = h/(2B₀)`, `ξ = Σ_{i<B₀} Y(W_i)` with `Y` the centred error of one pair. By the batch's
moment (`batchMom` at the pair's, `pairMom`) and the one-step inequality with Young's weight `θ = a/4^q`
(`batchMom_step`), one step brings `E ‖d‖^{2q}` to at most `(1 + a)(1 - a)^{2q} ‖d‖^{2q} + c ≤ (1 - a) ‖d‖^{2q} + c`
(`item3Mom_step`). The coupling at the exponent `2q` (`CoupleRSpec`) bounds the second-half means' gap by
`E ‖Δ‖^{2q} ≤ 2c/a = momK q m₃^{2q}` (`item3Mom_const`), and Markov's inequality at the moment `2q` gives
`Pr(‖Δ‖ > b₃ γG/D) ≤ (Λ_q m₃/(b₃ γG/D))^p = item3Fail` under `momK q ≤ Λ_q^{2q}` (`StageParams.Regime'.Λq_mom`).
This is the stage's moment bound and Markov's inequality at the moment `p`, with explicit constants of `q` in place of
the least constants of the Lp bound of the finite-difference coupling and of the batch moment bound.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage.Mom

open BcoDim BcoDim.Count BcoDim.Stage BcoDim.Stage.N3

noncomputable section

/-- `(1 + a)(1 - a)^{2q} ≤ 1 - a` for `0 ≤ a ≤ 1`, `q ≥ 1`. -/
theorem item3Mom_contract {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {q : ℕ} (hq : 1 ≤ q) :
    (1 + a) * (1 - a) ^ (2 * q) ≤ 1 - a := by
  have h0 : 0 ≤ 1 - a := by linarith
  have h1 : (1 - a) ^ (2 * q) ≤ (1 - a) ^ 2 := pow_le_pow_of_le_one h0 (by linarith) (by omega)
  have h2 : (1 + a) * (1 - a) ^ 2 ≤ 1 - a := by nlinarith [mul_nonneg ha0 (mul_nonneg ha0 h0)]
  calc (1 + a) * (1 - a) ^ (2 * q) ≤ (1 + a) * (1 - a) ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ ≤ 1 - a := h2

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The additive constant of one step at the moment `2q`: `c = 4^q h'^{2q} M_ξ/θ^{q-1}` with `h' = h/(2B₀)`,
`θ = a/4^q`, `a = 1/(2T_B)` and `M_ξ = cBatch q B₀^q cPair q (L² n)^q`. -/
def item3Mom_c (P : OctParams) (L : ℝ) (n q : ℕ) : ℝ :=
  4 ^ q * ((P.h / 2 / P.B0) ^ (2 * q) * (cBatch q * (P.B0 : ℝ) ^ q * (cPair q * (L ^ 2 * n) ^ q)) /
    ((2 * P.TB)⁻¹ / 4 ^ q) ^ (q - 1))

/-- One step of the stage against the chain with the exact gradient, at the moment `2q`. -/
theorem item3Mom_step (P : OctParams) (φ : E → ℝ) {q : ℕ} (hq : 1 ≤ q) {L : ℝ} (hS : StepHyp P φ L)
    (ζ : ℕ → ZetaN P.B0) :
    CStepHypR (2 * q) (stXN P φ) (tildeXN P φ) (inLaw P ζ) (1 - (2 * P.TB)⁻¹)
      (fun _ => item3Mom_c P L (Module.finrank ℝ E) q) := by
  intro k q0 q0' hc
  have hφm : Measurable φ := (continuous_of_lip hS.lip).measurable
  have hg := continuous_steinGrad_of_stepHyp P φ hS
  set y := q0.1 + q0.2.1
  set g := steinGrad φ P.s y
  set A := driftExN P φ q0 - driftExN P φ q0'
  set c := P.h / 2 / P.B0
  set Y : E → E := fun W => pairEst P φ y W - g
  set n : ℕ := Module.finrank ℝ E
  set M : ℝ := cPair q * (L ^ 2 * n) ^ q
  have hB : (0 : ℝ) < P.B0 := Nat.cast_pos.2 hS.B0_pos
  have hc0 : 0 ≤ c := by have := hS.h_pos; positivity
  -- the pair
  obtain ⟨hY2i, hY2b⟩ := pairMom gaussLipMom gaussNormMom E P φ L q y hS.L_pos hS.lip hS.s_pos hS.dim
  have hYi : Integrable Y (stdGaussian E) := (integrable_pairEst P hS.L_pos.le hS.lip y).sub (integrable_const g)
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
  -- the batch
  obtain ⟨hξ2i, hξ2b⟩ := batchMom E (stdGaussian E) E Y q P.B0 M hq hYm hYi hY0 hY2i hY2b
  set ν := Measure.pi fun _ : Fin P.B0 => stdGaussian E
  set Z : (Fin P.B0 → E) → E := fun W => -(c • ∑ i, Y (W i)) with hZ
  have hYev : ∀ i : Fin P.B0, Integrable (fun W : Fin P.B0 → E => Y (W i)) ν := fun i =>
    ((measurePreserving_eval (fun _ : Fin P.B0 => stdGaussian E) i).integrable_comp hYi.aestronglyMeasurable).2 hYi
  have hξi : Integrable (fun W : Fin P.B0 → E => ∑ i, Y (W i)) ν := integrable_finsetSum _ fun i _ => hYev i
  have hZi : Integrable Z ν := (hξi.smul c).neg
  have hZ0 : ∫ W, Z W ∂ν = 0 := by
    simp only [hZ]
    rw [integral_neg, integral_smul, integral_finsetSum _ fun i _ => hYev i]
    have hEY : ∀ i : Fin P.B0, ∫ W, Y (W i) ∂ν = 0 := fun i =>
      (integral_comp_eval_pi (stdGaussian E) hYi.aestronglyMeasurable i).trans hY0
    simp only [hEY, Finset.sum_const_zero, smul_zero, neg_zero]
  have hZn : ∀ W, ‖Z W‖ ^ (2 * q) = c ^ (2 * q) * ‖∑ i, Y (W i)‖ ^ (2 * q) := fun W => by
    simp only [hZ, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0, mul_pow]
  have hZ2i : Integrable (fun W => ‖Z W‖ ^ (2 * q)) ν := by
    simp only [hZn]; exact hξ2i.const_mul _
  have hZ2b : ∫ W, ‖Z W‖ ^ (2 * q) ∂ν ≤ c ^ (2 * q) * (cBatch q * (P.B0 : ℝ) ^ q * M) := by
    simp only [hZn]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hξ2b (by positivity)
  -- Young's weight
  set a : ℝ := (2 * P.TB)⁻¹ with ha
  have ha0 : 0 < a := by
    have h2a : (2 * P.TB)⁻¹ = P.TB⁻¹ / 2 := by rw [mul_inv]; ring
    rw [ha, h2a]; have := hS.a_pos; positivity
  have ha1 : a ≤ 1 := by
    have h2a : (2 * P.TB)⁻¹ = P.TB⁻¹ / 2 := by rw [mul_inv]; ring
    rw [ha, h2a]; have := hS.a_le; linarith
  set θ : ℝ := a / 4 ^ q with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by positivity)]
    exact ha1.trans (one_le_pow₀ (by norm_num))
  have hstep := batchMom_step (ν := ν) hq hZi hZ0 hZ2i hZ2b A hθ0 hθ1
  -- the measure of a step
  have hfm : Measurable fun ξ : InN E P.B0 => ENNReal.ofReal (‖stXN P φ q0 ξ - tildeXN P φ q0' ξ‖ ^ (2 * q)) :=
    ENNReal.measurable_ofReal.comp ((((measurable_stXN P φ hφm).comp (measurable_const.prodMk measurable_id)).sub
      ((measurable_tildeXN P φ hg).comp (measurable_const.prodMk measurable_id))).norm.pow_const _)
  rw [lintegral_inLaw P hfm]
  have hpt : ∀ V : Fin (P.B0 + 1) → E,
      ENNReal.ofReal (‖stXN P φ q0 (ζ k, V) - tildeXN P φ q0' (ζ k, V)‖ ^ (2 * q)) =
        ENNReal.ofReal (‖A + Z (fun i => V i.castSucc)‖ ^ (2 * q)) := fun V => by
    rw [stXN_sub_tildeXN P φ hS.B0_pos q0 q0' hc (ζ k, V)]
    simp only [hZ, ← sub_eq_add_neg]
    rfl
  simp_rw [hpt]
  have hWm : Measurable fun W : Fin P.B0 → E => ENNReal.ofReal (‖A + Z W‖ ^ (2 * q)) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.add ((Finset.measurable_sum _ fun j _ =>
      hYm.comp (measurable_pi_apply j)).const_smul c).neg).norm.pow_const _)
  have hW : ∫⁻ V, ENNReal.ofReal (‖A + Z (fun i => V i.castSucc)‖ ^ (2 * q))
      ∂(Measure.pi fun _ : Fin (P.B0 + 1) => stdGaussian E) =
      ∫⁻ W, ENNReal.ofReal (‖A + Z W‖ ^ (2 * q)) ∂ν := by
    have := lintegral_pi_castSucc_last (E := E) (B := P.B0)
      (F := fun W _ => ENNReal.ofReal (‖A + Z W‖ ^ (2 * q))) (hWm.comp measurable_fst)
    simpa only [lintegral_const, measure_univ, mul_one] using this
  rw [hW]
  refine hstep.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the contraction
  have hA := norm_driftExN_sub_le P φ hS q0 q0' hc
  have h4θ : 4 ^ q * θ = a := by rw [hθ]; field_simp
  rw [h4θ]
  have hA2 : ‖A‖ ^ (2 * q) ≤ (1 - a) ^ (2 * q) * ‖q0.2.1 - q0'.2.1‖ ^ (2 * q) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hA _
  have hcon := item3Mom_contract ha0.le ha1 hq
  have h1 : (1 + a) * ‖A‖ ^ (2 * q) ≤ (1 - a) * ‖q0.2.1 - q0'.2.1‖ ^ (2 * q) := by
    calc (1 + a) * ‖A‖ ^ (2 * q) ≤ (1 + a) * ((1 - a) ^ (2 * q) * ‖q0.2.1 - q0'.2.1‖ ^ (2 * q)) :=
          mul_le_mul_of_nonneg_left hA2 (by linarith)
      _ = (1 + a) * (1 - a) ^ (2 * q) * ‖q0.2.1 - q0'.2.1‖ ^ (2 * q) := by ring
      _ ≤ (1 - a) * ‖q0.2.1 - q0'.2.1‖ ^ (2 * q) := mul_le_mul_of_nonneg_right hcon (by positivity)
  have e : 4 ^ q * (c ^ (2 * q) * (cBatch q * (P.B0 : ℝ) ^ q * M) / θ ^ (q - 1)) = item3Mom_c P L n q := rfl
  rw [e]
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
/-- The square of the gap's scale: `h'² B₀ (L² n)/a = 75 C_L² η γ/24` at `L = (5/2) C_L/√n`. -/
theorem item3Mom_scale (P : OctParams) (hR : RegimeCore P) :
    (P.h / 2 / P.B0) ^ 2 * P.B0 * ((5 / 2 * P.CL / √(P.n : ℝ)) ^ 2 * P.n) / (2 * P.TB)⁻¹ =
      75 * P.CL ^ 2 * P.η * P.γ / 24 := by
  have hn := stage_n_pos P hR
  have hB : (0 : ℝ) < P.B0 := Nat.cast_pos.2 (stage_B0_pos hR)
  have hη := stage_η_pos hR
  have hγ := stage_γ_pos hR
  have hL : (5 / 2 * P.CL / √(P.n : ℝ)) ^ 2 * P.n = 25 / 4 * P.CL ^ 2 := by
    rw [div_pow, Real.sq_sqrt hn.le]; field_simp; ring
  rw [hL]
  unfold OctParams.h OctParams.TB OctParams.T
  field_simp
  ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- The constant of item 3: `2c/a = momK q (75 C_L² η γ)^q`. -/
theorem item3Mom_const (P : OctParams) (hR : RegimeCore P) {q : ℕ} (hq : 1 ≤ q) :
    2 * item3Mom_c P (5 / 2 * P.CL / √(P.n : ℝ)) P.n q / (2 * P.TB)⁻¹ =
      momK q * (75 * P.CL ^ 2 * P.η * P.γ) ^ q := by
  have hX := item3Mom_scale P hR
  have hTB : 0 < P.TB := by
    unfold OctParams.TB OctParams.T
    have := stage_η_pos hR; have := stage_γ_pos hR
    have : (0 : ℝ) < P.B0 := Nat.cast_pos.2 (stage_B0_pos hR)
    positivity
  unfold item3Mom_c momK
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hr : r + 1 - 1 = r := by omega
  rw [hr]
  generalize ha : (2 * P.TB)⁻¹ = a at hX ⊢
  have ha0 : 0 < a := by rw [← ha]; positivity
  generalize hh : P.h / 2 / (P.B0 : ℝ) = h' at hX ⊢
  generalize hQ : (5 / 2 * P.CL / √(P.n : ℝ)) ^ 2 * (P.n : ℝ) = Q at hX ⊢
  generalize hY : 75 * P.CL ^ 2 * P.η * P.γ = Z at hX ⊢
  have hX' : h' ^ 2 * P.B0 * Q = a * (Z / 24) := by
    rw [div_eq_iff ha0.ne'] at hX; rw [hX]; ring
  have hfold : h' ^ (2 * (r + 1)) * (cBatch (r + 1) * (P.B0 : ℝ) ^ (r + 1) * (cPair (r + 1) * Q ^ (r + 1))) =
      cBatch (r + 1) * cPair (r + 1) * (a * (Z / 24)) ^ (r + 1) := by
    rw [← hX', pow_mul, mul_pow, mul_pow]; ring
  rw [hfold]
  generalize cBatch (r + 1) = B1
  generalize cPair (r + 1) = C1
  have h4 : (0 : ℝ) < 4 ^ (r + 1) := by positivity
  generalize hF : (4 : ℝ) ^ (r + 1) = F at h4 ⊢
  rw [mul_pow a, div_pow Z, div_pow a F, pow_succ a r, pow_succ F r]
  have h24 : (0 : ℝ) < 24 ^ (r + 1) := by positivity
  have har : 0 < a ^ r := pow_pos ha0 r
  have hFr : 0 < F ^ r := pow_pos h4 r
  field_simp

/-- Item 3 of the stage at the moment `p = 2q`, at (R'), from the coupling at the exponent `2q`. -/
theorem item3Mom_of_couple (hC : CoupleRSpec) (S : StageParams) (hR : S.Regime') : Item3MomSpec S := by
  intro E _ _ _ _ _ φ ψs Kout hF' ζ y
  have hRc : RegimeCore S.toOctParams := hR.toRegimeCore
  have hF := hF'.toFrame hR
  have hS := stepHyp_of_regime S.toOctParams hRc hF
  have hφm : Measurable φ := (continuous_of_lip hF.lip).measurable
  have hg := continuous_steinGrad_of_stepHyp S.toOctParams φ hS
  set q := S.p / 2 with hq_def
  have hp : S.p = 2 * q := hR.p_even
  have hq : 1 ≤ q := by have := hR.p_pos; omega
  have hb := stageN_burn_pos S.toOctParams hRc
  have hbR : (0 : ℝ) < burnN S.toOctParams := Nat.cast_pos.2 hb
  set a : ℝ := (2 * S.toOctParams.TB)⁻¹ with ha
  have h2a : (2 * S.toOctParams.TB)⁻¹ = S.toOctParams.TB⁻¹ / 2 := by rw [mul_inv]; ring
  have ha0 : 0 < a := by rw [ha, h2a]; have := hS.a_pos; positivity
  have ha1 : a ≤ 1 := by rw [ha, h2a]; have := hS.a_le; linarith
  set c := item3Mom_c S.toOctParams (5 / 2 * S.toOctParams.CL / √(S.toOctParams.n : ℝ)) (Module.finrank ℝ E) q with hc_def
  have hc0 : 0 ≤ c := by
    have := one_le_cBatch hq
    have := cPair_nonneg q
    have hTB : 0 < (2 * S.toOctParams.TB)⁻¹ := ha0
    simp only [hc_def, item3Mom_c]
    have := hS.h_pos
    positivity
  have hstep := item3Mom_step S.toOctParams φ hq hS ζ
  have hL2 := hC E (InN E S.toOctParams.B0) (2 * q) (burnN S.toOctParams) (stXN S.toOctParams φ) (tildeXN S.toOctParams φ) (inLaw S.toOctParams ζ) (1 - a) (fun _ => c)
    (by omega) (measurable_stXN S.toOctParams φ hφm) (measurable_tildeXN S.toOctParams φ hg) (by linarith) (by linarith) (fun _ => hc0)
    hstep hb y (nstepsN S.toOctParams) (le_refl _)
  -- the mean of the gap's power
  have hsum : (∑ _j ∈ Finset.range (nstepsN S.toOctParams), c) / ((1 - (1 - a)) * burnN S.toOctParams) = 2 * c / a := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, nstepsN, Nat.cast_mul, Nat.cast_two, sub_sub_cancel]
    have ha' : a ≠ 0 := ha0.ne'
    have hb' : (burnN S.toOctParams : ℝ) ≠ 0 := hbR.ne'
    field_simp
  have hdim : Module.finrank ℝ E = S.toOctParams.n := hF.dim
  have hK : 2 * c / a = momK q * (75 * S.toOctParams.CL ^ 2 * S.toOctParams.η * S.toOctParams.γ) ^ q := by
    rw [hc_def, hdim]
    exact item3Mom_const S.toOctParams hRc hq
  set μ := Measure.pi fun k : Fin (nstepsN S.toOctParams) => inLaw (E := E) S.toOctParams ζ k
  set θ := S.γ * S.G * S.b3 / S.D with hθ
  have hγ := S.γ_pos hR
  have hD := S.D_pos hR
  have hG := hR.pos_G
  have hb3 : 0 < S.b3 := by
    unfold StageParams.b3 StageParams.b4 StageParams.unitInv
    have := hR.c3_pos; have := hR.pos_R; have := stage_B0_pos hRc
    have hC0 : 0 < S.C0 := by have := hR.C0_ge; linarith
    have : (0 : ℝ) < S.B0 := Nat.cast_pos.2 (stage_B0_pos hRc)
    positivity
  have hθ0 : 0 < θ := by positivity
  have hm1 := measurable_outN S.toOctParams (measurable_stXN S.toOctParams φ hφm) y
  have hm2 := measurable_outN S.toOctParams (measurable_tildeXN S.toOctParams φ hg) y
  have hf : AEMeasurable (fun ω => ENNReal.ofReal (‖outN S.toOctParams (stXN S.toOctParams φ) y ω - outN S.toOctParams (tildeXN S.toOctParams φ) y ω‖ ^ (2 * q)))
      μ := (ENNReal.measurable_ofReal.comp ((hm1.sub hm2).norm.pow_const _)).aemeasurable
  have hsub : {ω | θ < ‖outN S.toOctParams (stXN S.toOctParams φ) y ω - outN S.toOctParams (tildeXN S.toOctParams φ) y ω‖} ⊆
      {ω | ENNReal.ofReal (θ ^ (2 * q)) ≤
        ENNReal.ofReal (‖outN S.toOctParams (stXN S.toOctParams φ) y ω - outN S.toOctParams (tildeXN S.toOctParams φ) y ω‖ ^ (2 * q))} :=
    fun ω hω => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hθ0.le (le_of_lt hω) _)
  have hθ2 : ENNReal.ofReal (θ ^ (2 * q)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hL2' : ∫⁻ ω, ENNReal.ofReal (‖outN S.toOctParams (stXN S.toOctParams φ) y ω - outN S.toOctParams (tildeXN S.toOctParams φ) y ω‖ ^ (2 * q)) ∂μ ≤
      ENNReal.ofReal (momK q * (75 * S.toOctParams.CL ^ 2 * S.toOctParams.η * S.toOctParams.γ) ^ q) := by
    rw [← hK, ← hsum]; exact hL2
  -- the failure
  have hm3 : S.m3 ^ (2 * q) = (75 * S.toOctParams.CL ^ 2 * S.toOctParams.η * S.toOctParams.γ) ^ q := by
    unfold StageParams.m3
    rw [pow_mul, Real.sq_sqrt (by have := hR.CL_pos; have := stage_η_pos hRc; positivity)]
  have hmom : momK q ≤ S.Λq ^ (2 * q) := by rw [← hp]; exact hR.Λq_mom
  have hX0 : 0 ≤ (75 * S.toOctParams.CL ^ 2 * S.toOctParams.η * S.toOctParams.γ) ^ q := by
    have := hR.CL_pos; have := stage_η_pos hRc; have := stage_γ_pos hRc; positivity
  have hfin : momK q * (75 * S.toOctParams.CL ^ 2 * S.toOctParams.η * S.toOctParams.γ) ^ q / θ ^ (2 * q) ≤
      S.item3Fail := by
    have e : S.b3 * (S.γ * S.G / S.D) = θ := by rw [hθ]; ring
    have hR' : S.item3Fail = S.Λq ^ (2 * q) *
        (75 * S.toOctParams.CL ^ 2 * S.toOctParams.η * S.toOctParams.γ) ^ q / θ ^ (2 * q) := by
      unfold StageParams.item3Fail
      rw [e, hp, div_pow, mul_pow, hm3]
    rw [hR']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmom hX0) (by positivity)
  calc μ {ω | θ < ‖outN S.toOctParams (stXN S.toOctParams φ) y ω - outN S.toOctParams (tildeXN S.toOctParams φ) y ω‖}
      ≤ μ {ω | ENNReal.ofReal (θ ^ (2 * q)) ≤
          ENNReal.ofReal (‖outN S.toOctParams (stXN S.toOctParams φ) y ω - outN S.toOctParams (tildeXN S.toOctParams φ) y ω‖ ^ (2 * q))} := measure_mono hsub
    _ ≤ (∫⁻ ω, ENNReal.ofReal (‖outN S.toOctParams (stXN S.toOctParams φ) y ω - outN S.toOctParams (tildeXN S.toOctParams φ) y ω‖ ^ (2 * q)) ∂μ) /
          ENNReal.ofReal (θ ^ (2 * q)) := meas_ge_le_lintegral_div hf hθ2 ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (momK q * (75 * S.toOctParams.CL ^ 2 * S.toOctParams.η * S.toOctParams.γ) ^ q) / ENNReal.ofReal (θ ^ (2 * q)) :=
        ENNReal.div_le_div_right hL2' _
    _ = ENNReal.ofReal (momK q * (75 * S.toOctParams.CL ^ 2 * S.toOctParams.η * S.toOctParams.γ) ^ q / θ ^ (2 * q)) :=
        (ENNReal.ofReal_div_of_pos (by positivity)).symm
    _ ≤ ENNReal.ofReal S.item3Fail := ENNReal.ofReal_le_ofReal hfin

/-- Item 3 of the stage at the moment `p`, at (R'). -/
theorem item3Mom (S : StageParams) (hR : S.Regime') : Item3MomSpec S := item3Mom_of_couple coupleR S hR

/-- The stage lemma at (R'). -/
theorem lemmaStage' : LemmaStage' := lemmaStage'_of_item3 item3Mom

end

end BcoDim.Stage.Mom
