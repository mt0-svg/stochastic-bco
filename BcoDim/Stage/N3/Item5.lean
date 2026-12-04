/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.N3.Burnin
public import BcoDim.Stage.Item5.Assembly
public import BcoDim.Stage.Item5.Bias

@[expose] public section

/-!
# Items 4 and 5 of the calibrated stage: the means

Item 5 at step `h' = h/2`: the proof of item 5 (Item5/Assembly.lean) with the invariant law of the kernel at step
`h'`, its bias `2h'√S(h') ≤ √W₂sq` (`dyS_le_W2_half` at `h'`: `h'² S(h') ≤ W₂sq(h')/2 = W₂sq/8`), the burn-in
`ulaN_burnin` and `(1 - h'/γ)^b ≤ e^{-M}` (`pow_burnN_le`, as `b h'/γ = M ⌈2T_B⌉/(2T_B)`); at the share `γG/(4000D)`
by the term (c5) (`item5N_le`).

Item 4 (`item4N_mean_le`): at fixed coins and noise `ζ`, the ULA chain driven by the direction of the noise runs
on the law of the Gaussian ULA chain (`integral_outN_ulaZN`), and the second moment of the gap of the chains
(`lintegral_out_tilde_ula_le`) is at most `2R²/(C₀B₀)` on the noise event (`item4N_const_le`), at the share
`γG/(4000D)` by the term (c4).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage.N3

open BcoDim BcoDim.Count BcoDim.Lib.Bandit.Machine BcoDim.Stage

noncomputable section

section Five

variable (P : OctParams)

/-- The burn-in factor at step `h/2`: `(1 - h'/γ)^b ≤ e^{-M}`, since `b h'/γ = M ⌈2T_B⌉/(2T_B) ≥ M`. -/
theorem pow_burnN_le (hR : RegimeCore P) : (1 - P.h / 2 * (1 / P.γ)) ^ burnN P ≤ Real.exp (-(P.M : ℝ)) := by
  have hTB := hR.TB_ge
  have hTBp : 0 < 2 * P.TB := by linarith
  have ha : P.h / 2 * (1 / P.γ) = (2 * P.TB)⁻¹ := by rw [stageN_a_eq, mul_one_div]
  rw [ha]
  have ha0 : 0 ≤ 1 - (2 * P.TB)⁻¹ := by
    have : (2 * P.TB)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  calc (1 - (2 * P.TB)⁻¹) ^ burnN P ≤ Real.exp (-(2 * P.TB)⁻¹) ^ burnN P :=
        pow_le_pow_left₀ ha0 (by linarith [Real.add_one_le_exp (-(2 * P.TB)⁻¹)]) _
    _ = Real.exp (-((2 * P.TB)⁻¹ * burnN P)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
    _ ≤ Real.exp (-(P.M : ℝ)) := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        have hnb : 2 * P.TB ≤ (nbN P : ℝ) := by
          have h := Nat.le_ceil (2 * P.T / P.B0)
          have e : 2 * P.TB = 2 * P.T / P.B0 := by unfold OctParams.TB; ring
          rw [e]
          exact h
        rw [burnN, Nat.cast_mul]
        calc (P.M : ℝ) = (2 * P.TB)⁻¹ * (P.M * (2 * P.TB)) := by
              rw [mul_comm (P.M : ℝ), ← mul_assoc, inv_mul_cancel₀ hTBp.ne', one_mul]
          _ ≤ (2 * P.TB)⁻¹ * (P.M * nbN P) := by gcongr

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- Lemma D.4 of the paper: the mean of the ULA chain at step `h/2` is within
`√W₂sq + e^{-M}(√(R²/(2C₀) + 16R²) + √W₂sq)` of the Gibbs mean. -/
theorem itemFiveN {φ : E → ℝ} {ψs : ℝ} (hR : RegimeCore P) (hdim : Module.finrank ℝ E = P.n)
    (hconv : ConvexOn ℝ Set.univ φ) (hlip : ∀ x y, |φ x - φ y| ≤ 5 / 2 * P.CL / Real.sqrt P.n * ‖x - y‖)
    (hlow : ∀ y, ψs ≤ φ y) (y : E) (hy : freeEnergy (smoothed φ P.s) P.ν P.γ y - ψs ≤ 4 * P.G) :
    ‖ulaMeanN P φ y - gibbsMean (smoothed φ P.s) P.ν P.γ y‖ ≤
      √P.W2sq + Real.exp (-(P.M : ℝ)) * (√(P.R ^ 2 / (2 * P.C0) + 16 * P.R ^ 2) + √P.W2sq) := by
  have hS := stepHyp_of_lip P hR hdim hconv hlip
  have hmπ3 := norm_gibbsMean_le_of_lip P hR hconv hlip hlow y hy
  have hCL := hR.CL_pos
  have hs := hR.pos_s
  have hγ := stage_γ_pos hR
  have hν := stage_ν_pos P hR
  have h0 := stage_h_pos hR
  have h0' : 0 < P.h / 2 := by linarith
  have hℓ : 0 < 5 / 2 * P.CL / √(P.n : ℝ) := div_pos (by positivity) (Real.sqrt_pos.2 (stage_n_pos P hR))
  have hL0 := hℓ.le
  have hLU := item5_LU_pos P hR
  have hL : P.h / 2 * (√(2 / Real.pi) * (5 / 2 * P.CL / √(P.n : ℝ)) / P.s + 1 / P.γ) ≤ 1 := by
    have h1 := item5_hL P hR
    rw [item5_LU P] at h1 ⊢
    nlinarith
  have hm1 : P.h / 2 * (1 / P.γ) < 1 := by
    have h1 := item5_hm1 P hR
    have : 0 < P.h * (1 / P.γ) := by positivity
    linarith
  -- the potential at `y`, its Gibbs law, an invariant law of its kernel at step `h/2`
  have Pf := pot_smoothed hℓ hlip hconv hs hγ y
  have H : GibbsHyp (smoothed φ P.s) (5 / 2 * P.CL / √(P.n : ℝ)) ψs P.ν P.γ :=
    ⟨hL0, lip_smoothed hL0 hlip P.s, le_smoothed hL0 hlip hlow P.s, hν, hγ⟩
  have hσ := H.sigma_pos
  have hZ := H.partitionFn_pos y
  have := H.isProbabilityMeasure_gibbsLaw y
  have hπ : ∀ Φ : E → ℝ, ∫ x, Φ x ∂gibbsLaw (smoothed φ P.s) P.ν P.γ y =
      ∫ u, Real.exp (-(smoothed φ P.s (y + √(P.ν * P.γ) • u) / P.ν) -
        Real.log (partitionFn (smoothed φ P.s) P.ν P.γ y)) * Φ (√(P.ν * P.γ) • u) ∂stdGaussian E := fun Φ => by
    rw [H.integral_gibbsLaw y Φ, integral_gaussianScaled hσ.ne']
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [smul_eq_mul, Real.exp_sub, Real.exp_log hZ, neg_div]
  have hmπ : Integrable (fun a : E => ‖a‖) (gibbsLaw (smoothed φ P.s) P.ν P.γ y) := by
    refine (H.integrable_gibbsLaw_iff y).2 ?_
    have hi := (H.integrable_weight_smul y continuous_norm 1 1 fun x => by
      rw [norm_norm, one_mul, pow_one]; linarith [norm_nonneg x]).div_const
        (partitionFn (smoothed φ P.s) P.ν P.γ y)
    refine hi.congr (Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul]; ring
  obtain ⟨μ, hμp, hμi, hμ2⟩ := Pf.exists_inv P.ν h0' hL hm1
  -- the bias of `μ`
  have hb := Pf.mean_bias h0' hν hσ (item5_σm P hR) hL hm1 (by positivity) (flo := ψs)
    (fun x => le_smoothed hL0 hlip hlow P.s (y + x)) (Real.log (partitionFn (smoothed φ P.s) P.ν P.γ y))
    hπ hmπ hμi hμ2
  rw [hdim, item5_LU P, item5_Λ P hR, H.integral_id_gibbsLaw y] at hb
  have hdy0 := dyS_le_W2_half hγ hLU.le hν.le (item5_Λ_nonneg P hR) (item5_Λθ P hR) (item5_K P hR)
    (h := P.h / 2) (by nlinarith [hR.hLU_le]) hm1.le
  have hW : (4 / 3 * (P.h / 2) ^ 2 * P.ν * P.LU * P.Λ * P.γ + (P.h / 2) ^ 2 * P.γ ^ 2 *
      (P.LU ^ 2 * P.ν * P.Λ + 9 * P.CL ^ 2 * P.κ ^ 4 * P.ν ^ 2)) / 2 ≤ P.W2sq / 4 := by
    have hΛ := item5_Λ_nonneg P hR
    have hW0 : 0 ≤ P.W2sq := by unfold OctParams.W2sq; positivity
    have e : 4 / 3 * (P.h / 2) ^ 2 * P.ν * P.LU * P.Λ * P.γ + (P.h / 2) ^ 2 * P.γ ^ 2 *
        (P.LU ^ 2 * P.ν * P.Λ + 9 * P.CL ^ 2 * P.κ ^ 4 * P.ν ^ 2) = P.W2sq / 4 := by
      unfold OctParams.W2sq; ring
    rw [e]
    linarith
  have hb4 := hb.trans (two_mul_sqrt_le_sqrt h0'.le (hdy0.trans hW))
  -- the burn-in and the first moment of `μ`
  have hbu := ulaN_burnin P φ hS Pf hL hm1 hμi (integrable_norm_of_sq hμ2)
  have hmom := Pf.integral_norm_le h0' hν.le hL hμi hμ2
  rw [hdim, item5_var P hR] at hmom
  obtain ⟨mh, hmh⟩ : ∃ mh, mh = ∫ x, x ∂μ := ⟨_, rfl⟩
  rw [← hmh] at hb4 hbu hmom
  have hE0 : 0 ≤ ∫ x, ‖x‖ ∂μ := integral_nonneg fun x => norm_nonneg x
  have hmh3 : ‖mh‖ ≤ 3 * P.R + √P.W2sq := by
    linarith [norm_sub_norm_le mh (gibbsMean (smoothed φ P.s) P.ν P.γ y)]
  have hE : ∫ x, ‖x‖ ∂μ ≤ √(P.R ^ 2 / (2 * P.C0) + 16 * P.R ^ 2) + √P.W2sq := by
    linarith [item5_sqrt P hR]
  have hb2 := hbu.trans (mul_le_mul (pow_burnN_le P hR) hE hE0 (Real.exp_pos _).le)
  calc ‖ulaMeanN P φ y - gibbsMean (smoothed φ P.s) P.ν P.γ y‖ ≤
        ‖ulaMeanN P φ y - mh‖ + ‖mh - gibbsMean (smoothed φ P.s) P.ν P.γ y‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by linarith

variable (φ : E → ℝ)

/-- Item 5 at the share `γG/(4000D)` (the term (c5)). -/
theorem item5N_le {ψs : ℝ} {Kout : Set E} (hR : Regime P) (hF : StageFrame P φ ψs Kout) (y : E)
    (hy : freeEnergy (smoothed φ P.s) P.ν P.γ y - ψs ≤ 4 * P.G) :
    ‖gibbsMean (smoothed φ P.s) P.ν P.γ y - ulaMeanN P φ y‖ ≤ P.γ * P.G / (4000 * P.D) := by
  have h0 := itemFiveN P hR hF.dim hF.convex hF.lip hF.lower y hy
  have h : ‖ulaMeanN P φ y - gibbsMean (smoothed φ P.s) P.ν P.γ y‖ ≤ 4 * √P.W2sq +
      Real.exp (-(P.M : ℝ)) * (√(P.R ^ 2 / (2 * P.C0) + 16 * P.R ^ 2) + 4 * √P.W2sq) := by
    have hW := Real.sqrt_nonneg P.W2sq
    have hx := Real.exp_pos (-(P.M : ℝ))
    nlinarith [mul_le_mul_of_nonneg_left (show √P.W2sq ≤ 4 * √P.W2sq by linarith) hx.le]
  rw [norm_sub_rev]
  have hγ := stage_γ_pos hR.core
  have hD := stage_D_pos P hR
  have hG := hR.pos_G
  set X := 4 * √P.W2sq + Real.exp (-(P.M : ℝ)) * (√(P.R ^ 2 / (2 * P.C0) + 16 * P.R ^ 2) + 4 * √P.W2sq)
  have hc := hR.term_c5
  have e : P.D / P.γ * (4 * √P.W2sq) / P.G + P.D / P.γ * Real.exp (-(P.M : ℝ)) *
      (√(P.R ^ 2 / (2 * P.C0) + 16 * P.R ^ 2) + 4 * √P.W2sq) / P.G = P.D * X / (P.γ * P.G) := by
    simp only [X]
    field_simp
  rw [e, div_le_iff₀ (by positivity)] at hc
  rw [le_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 4000 * P.D)
  linarith

end Five

section Four

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

variable (P : OctParams) (φ : E → ℝ)

/-- The directions of the noise of the steps. -/
def zdirPath {m : ℕ} (ω : Fin m → InN E P.B0) : Fin m → E := fun k => zdirN P (ω k).1 (ω k).2

theorem measurable_zdirPath {m : ℕ} : Measurable (zdirPath (E := E) (m := m) P) :=
  measurable_pi_iff.2 fun k => (measurable_zdirN P).comp (measurable_pi_apply k)

/-- At fixed coins and noise, the directions of the noise of the steps are independent standard Gaussians. -/
theorem map_zdirPath (ζ : ℕ → ZetaN P.B0) {m : ℕ} :
    (Measure.pi fun k : Fin m => inLaw (E := E) P ζ k).map (zdirPath P) = Measure.pi fun _ : Fin m => stdGaussian E := by
  rw [show zdirPath (E := E) (m := m) P = fun ω k => (fun (_ : Fin m) (ξ : InN E P.B0) => zdirN P ξ.1 ξ.2) k (ω k)
    from rfl, Measure.pi_map_pi (fun k => (measurable_zdirN P).aemeasurable)]
  congr 1
  funext k
  unfold inLaw
  rw [Measure.map_map (measurable_zdirN P) measurable_prodMk_left]
  exact map_zdirN_std P (ζ k)

omit [BorelSpace E] in
/-- The ULA chain driven by the direction of the noise is the Gaussian ULA chain on the directions. -/
theorem outN_ulaZN_eq (y : E) {ω : Fin (nstepsN P) → InN E P.B0} :
    outN P (ulaZN P φ) y ω = ulaOutN P φ y (zdirPath P ω) := by
  unfold outN ulaOutN
  congr 1
  exact pathMap_semiconj_map (cStep (burnN P) (ulaZN P φ)) (cStep (burnN P) (ulaXN P φ)) id
    (fun ξ : InN E P.B0 => zdirN P ξ.1 ξ.2) (fun q ξ => rfl) (nstepsN P) (stageInit y) ω

theorem integrable_outN_ulaZN {L : ℝ} (hS : StepHyp P φ L) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hg : ∀ x, ‖steinGrad φ P.s x‖ ≤ ℓ) (ζ : ℕ → ZetaN P.B0) (y : E) :
    Integrable (outN P (ulaZN P φ) y) (Measure.pi fun k : Fin (nstepsN P) => inLaw (E := E) P ζ k) := by
  have h := integrable_ulaOutN P φ hS hℓ hg y
  rw [← map_zdirPath P ζ] at h
  exact (h.comp_measurable (measurable_zdirPath P)).congr (ae_of_all _ fun ω => (outN_ulaZN_eq P φ y).symm)

theorem integral_outN_ulaZN {L : ℝ} (hS : StepHyp P φ L) (ζ : ℕ → ZetaN P.B0) (y : E) :
    ∫ ω, outN P (ulaZN P φ) y ω ∂(Measure.pi fun k : Fin (nstepsN P) => inLaw (E := E) P ζ k) = ulaMeanN P φ y := by
  simp_rw [outN_ulaZN_eq P φ y]
  unfold ulaMeanN
  rw [← map_zdirPath P ζ, integral_map (measurable_zdirPath P).aemeasurable]
  rw [map_zdirPath P ζ]
  exact (measurable_ulaOutN P φ hS y).aestronglyMeasurable

/-- Item 4 at the share `γG/(4000D)` (the term (c4)), at coins and noise in the noise event. -/
theorem item4N_mean_le {ψs : ℝ} {Kout : Set E} (hR : Regime P) (hF : StageFrame P φ ψs Kout)
    (ζ : ℕ → ZetaN P.B0) (y : E)
    (hz : ∑ j ∈ Finset.range (nstepsN P), (√(statX P.B0 (ζ j).1 (ζ j).2) - 1) ^ 2 ≤
      39 / 5 * (burnN P : ℝ) / P.B0) :
    ‖∫ ω, outN P (tildeXN P φ) y ω ∂(Measure.pi fun k : Fin (nstepsN P) => inLaw (E := E) P ζ k) -
      ulaMeanN P φ y‖ ≤ P.γ * P.G / (4000 * P.D) := by
  have hS := stepHyp_of_regime P hR hF
  have hg := continuous_steinGrad_of_stepHyp P φ hS
  have hγ := stage_γ_pos hR.core
  have hD := stage_D_pos P hR
  have hG := hR.pos_G
  have hRR := hR.pos_R
  have hC0 := stage_C0_pos hR.core
  have hB : (0 : ℝ) < P.B0 := Nat.cast_pos.2 (stage_B0_pos hR)
  have hℓ : 0 < 5 / 2 * P.CL / √(P.n : ℝ) := div_pos (by have := hR.CL_pos; positivity)
    (Real.sqrt_pos.2 (stage_n_pos P hR))
  have Pf := pot_smoothed hℓ hF.lip hF.convex hR.pos_s hγ y
  have hgb : ∀ x, ‖steinGrad φ P.s x‖ ≤ 5 / 2 * P.CL / √(P.n : ℝ) := fun x => by
    have := Pf.bdd (x - y)
    rwa [add_sub_cancel] at this
  have hint := integrable_outN_ulaZN P φ hS hℓ.le hgb ζ y
  have hV : 0 ≤ 2 * P.R ^ 2 / (P.C0 * P.B0) := by positivity
  have hsq : ∫⁻ ω, ENNReal.ofReal (‖outN P (ulaZN P φ) y ω - outN P (tildeXN P φ) y ω‖ ^ 2)
      ∂(Measure.pi fun k : Fin (nstepsN P) => inLaw (E := E) P ζ k) ≤
      ENNReal.ofReal (2 * P.R ^ 2 / (P.C0 * P.B0)) := by
    simp_rw [norm_sub_rev (outN P (ulaZN P φ) y _)]
    exact (lintegral_out_tilde_ula_le P φ hR hF ζ y).trans (ENNReal.ofReal_le_ofReal (item4N_const_le P hR hz))
  obtain ⟨-, h⟩ := norm_integral_sub_le_of_lintegral hint
    (measurable_outN P (measurable_tildeXN P φ hg) y).aestronglyMeasurable hV hsq
  rw [integral_outN_ulaZN P φ hS ζ y, norm_sub_rev] at h
  refine h.trans ?_
  have hc := hR.term_c4
  rw [div_le_iff₀ hG, div_mul_eq_mul_div, div_le_iff₀ hγ] at hc
  rw [le_div_iff₀ (by positivity)]
  linarith

end Four

end

end BcoDim.Stage.N3
