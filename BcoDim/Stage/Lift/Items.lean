/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.N3.Good
public import BcoDim.Stage.Spec.Lift

@[expose] public section

/-!
# The items of the calibrated stage at the shares of (R')

The bounds of items 4 to 6 of the calibrated stage without the fixed shares of the regime (R):

* `StageFrame'.toFrame`: a frame of (R') is a stage frame (the padding is void at `C_pad = 0`);
* item 4 at `(2R²/(C₀B₀))^{1/2}` on the noise event (`item4N_mean_le_sqrt`), that is `b₄ γG/D`;
* item 6 at the confidence `δ'`: the threshold `thr6'` (`ρ L₀ t` in place of `ρ L₀ (2 log n²)^{1/2}`), its tail
  `tailEvN_le'` at `δ'`, and the thresholds on `K_out ∪ -K_out` (at most `G b_Lip`, through the width `w`), on the
  unit ball of a span of dimension at most `d_S`, and on the unit ball;
* the shares in the units of the items (`gG_b4`, `gG_b5_bbu`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Pointwise RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.StageParams

variable (S : StageParams)

theorem γ_pos (hR : S.Regime') : 0 < S.γ := BcoDim.Stage.stage_γ_pos hR.toRegimeCore

theorem D_pos (hR : S.Regime') : 0 < S.D := lt_of_lt_of_le hR.pos_R hR.R_le_D

/-- `γ G b₄/D = (2R²/(C₀B₀))^{1/2}`. -/
theorem gG_b4 (hR : S.Regime') : S.γ * S.G * S.b4 / S.D = √(2 * S.R ^ 2 / (S.C0 * S.B0)) := by
  have := S.γ_pos hR
  have := S.D_pos hR
  have := hR.pos_G
  unfold StageParams.b4 StageParams.unitInv
  field_simp

/-- `γ G (b₅ + b_bu)/D` is the bound of item 5 with the burn-in. -/
theorem gG_b5_bbu (hR : S.Regime') : S.γ * S.G * (S.b5 + S.bbu) / S.D =
    √S.W2sq + Real.exp (-(S.M : ℝ)) * (√(S.R ^ 2 / (2 * S.C0) + 16 * S.R ^ 2) + √S.W2sq) := by
  have := S.γ_pos hR
  have := S.D_pos hR
  have := hR.pos_G
  unfold StageParams.b5 StageParams.bbu StageParams.unitInv
  field_simp

/-- `0 < δ'` gives `1 ≤ 1/δ'` and a real tail factor. -/
theorem tail_sq (hR : S.Regime') : S.tail ^ 2 = 2 * Real.log (1 / S.δ') := by
  have h1 : 1 ≤ 1 / S.δ' := by rw [le_div_iff₀ hR.δ'_pos]; linarith [hR.δ'_lt]
  unfold StageParams.tail
  exact Real.sq_sqrt (by linarith [Real.log_nonneg h1])

theorem tail_nonneg : 0 ≤ S.tail := Real.sqrt_nonneg _

end BcoDim.StageParams

namespace BcoDim.Stage

open BcoDim.Count

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

omit [BorelSpace E] in
/-- A frame of (R') is a stage frame: the padding condition is void at `C_pad = 0`. -/
theorem StageFrame'.toFrame {S : StageParams} {φ : E → ℝ} {ψs : ℝ} {Kout : Set E} (hR : S.Regime')
    (hF : StageFrame' S φ ψs Kout) : StageFrame S.toOctParams φ ψs Kout where
  dim := hF.dim
  convex := hF.convex
  lip := hF.lip
  lower := hF.lower
  kout_zero := hF.kout_zero
  kout_ball := hF.kout_ball
  kout_bdd := hF.kout_bdd
  padding := by
    rw [hR.Cpad_zero, zero_mul, zero_div]
    exact hR.pos_R.le


namespace N3

open BcoDim.Stage.N3

variable (S : StageParams)

/-- The threshold of item 6 for a set `T` in `ρ B₂`, at the confidence `δ'`. -/
noncomputable def thr6' (T : Set E) (ρ : ℝ) : ℝ :=
  Real.pi / 2 * (S.L0 * ∫ x, supportFn T x ∂stdGaussian E) + ρ * S.L0 * S.tail

/-- `exp(-t²/(2(ρL₀)²)) = δ'` at `t = ρ L₀ (2 log(1/δ'))^{1/2}`. -/
theorem tail_exp_eq' (hR : S.Regime') {ρ : ℝ} (hρ : 0 < ρ) :
    Real.exp (-(ρ * S.L0 * S.tail) ^ 2 / (2 * (ρ * S.L0) ^ 2)) = S.δ' := by
  have hL0 := stage_L0_pos S.toOctParams hR.toRegimeCore
  rw [mul_pow, S.tail_sq hR]
  have e : -((ρ * S.L0) ^ 2 * (2 * Real.log (1 / S.δ'))) / (2 * (ρ * S.L0) ^ 2) = -Real.log (1 / S.δ') := by
    have : (ρ * S.L0) ^ 2 ≠ 0 := by positivity
    field_simp
  have hδ := hR.δ'_pos
  rw [e, Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]

/-- The tail event of item 6 for `T` at the coins and noise `ζ`, at the confidence `δ'`. -/
def tailEvN' (φ : E → ℝ) (y : E) (ζ : Fin (nstepsN S.toOctParams) → ZetaN S.B0) (T : Set E) (ρ : ℝ) :
    Set (DirSp (nstepsN S.toOctParams) (S.B0 + 1) E) :=
  {v | thr6' S T ρ ≤ supportFn T (fluctMapN S.toOctParams φ y ζ v - fluctMeanN S.toOctParams φ y ζ)}

/-- Item 6 at the confidence `δ'`: at coins and noise in the noise event, each tail event has probability at most
`δ'`. -/
theorem tailEvN_le' {φ : E → ℝ} {ψs : ℝ} {Kout : Set E} (hR : S.Regime')
    (hF : StageFrame S.toOctParams φ ψs Kout) (y : E) (ζ : Fin (nstepsN S.toOctParams) → ZetaN S.B0)
    (hz : NoiseGoodN S.toOctParams ζ) {T : Set E} (hT : T.Nonempty) {ρ : ℝ} (hρ : 0 < ρ)
    (hM : ∀ p ∈ T, ‖p‖ ≤ ρ) :
    stdGaussian (DirSp (nstepsN S.toOctParams) (S.B0 + 1) E) (tailEvN' S φ y ζ T ρ) ≤ ENNReal.ofReal S.δ' := by
  have hRc := hR.toRegimeCore
  have hS := stepHyp_of_regime S.toOctParams hRc hF
  have hγ := stage_γ_pos hRc
  have hL0 := stage_L0_pos S.toOctParams hRc
  have htail := fluctN_tail S.toOctParams φ hS hγ y ζ (lipZN_le_L0 S.toOctParams hRc ζ hz.1) hT hM
    (t := ρ * S.L0 * S.tail) (by have := S.tail_nonneg; positivity)
  rw [tail_exp_eq' S hR hρ] at htail
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal htail

/-- The threshold on the far body: `thr6'(K_out ∪ -K_out, 3D) ≤ G b_Lip`, through `w(K_out ∪ -K_out) ≤ 2w`. -/
theorem thrK_le' {φ : E → ℝ} {ψs : ℝ} {Kout : Set E} (hR : S.Regime') (hF : StageFrame' S φ ψs Kout) :
    thr6' S (Kout ∪ -Kout) (3 * S.D) ≤ S.G * S.bLip := by
  have hL0 := stage_L0_pos S.toOctParams hR.toRegimeCore
  have hG := hR.pos_G
  have hMK : ∀ p ∈ Kout, ‖p‖ ≤ 3 * S.D := fun p hp => by simpa using hF.kout_ball hp
  have hw := (integral_supportFn_symm_le hF.kout_zero hMK).trans
    (mul_le_mul_of_nonneg_left hF.width (by norm_num : (0 : ℝ) ≤ 2))
  have e : S.G * S.bLip = S.L0 * (Real.pi * S.w + 3 * S.D * S.tail) := by
    unfold StageParams.bLip
    field_simp
  rw [e]
  unfold thr6'
  have := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ Real.pi / 2 * S.L0)
  nlinarith [Real.pi_pos]

/-- The threshold on the unit ball of a span of dimension at most `d_S`, times `D`. -/
theorem thrS_le' (hR : S.Regime') (V : Submodule ℝ E) (hV : Module.finrank ℝ V ≤ S.dS) :
    S.D * thr6' S ((V : Set E) ∩ Metric.closedBall 0 1) 1 ≤
      S.D * S.L0 * (Real.pi / 2 * √(S.dS : ℝ) + S.tail) := by
  have hL0 := stage_L0_pos S.toOctParams hR.toRegimeCore
  have hD := S.D_pos hR
  have hw := (integral_supportFn_subspace_ball_le V).trans (Real.sqrt_le_sqrt (show ((Module.finrank ℝ V : ℕ) : ℝ) ≤ (S.dS : ℝ) by exact_mod_cast hV))
  unfold thr6'
  have := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ S.D * (Real.pi / 2 * S.L0))
  nlinarith

/-- The threshold on the unit ball. -/
theorem thrT_le' (hR : S.Regime') (hdim : Module.finrank ℝ E = S.n) :
    thr6' S (((⊤ : Submodule ℝ E) : Set E) ∩ Metric.closedBall 0 1) 1 ≤
      S.L0 * (Real.pi / 2 * √(S.n : ℝ) + S.tail) := by
  have hL0 := stage_L0_pos S.toOctParams hR.toRegimeCore
  have hw := integral_supportFn_subspace_ball_le (⊤ : Submodule ℝ E)
  rw [finrank_top, hdim] at hw
  unfold thr6'
  have := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ Real.pi / 2 * S.L0)
  nlinarith

variable (φ : E → ℝ) in
/-- Item 4 at `(2R²/(C₀B₀))^{1/2}`, at coins and noise in the noise event (`item4N_mean_le` without its share). -/
theorem item4N_mean_le_sqrt {P : OctParams} {ψs : ℝ} {Kout : Set E} (hR : RegimeCore P)
    (hF : StageFrame P φ ψs Kout) (ζ : ℕ → ZetaN P.B0) (y : E)
    (hz : ∑ j ∈ Finset.range (nstepsN P), (√(statX P.B0 (ζ j).1 (ζ j).2) - 1) ^ 2 ≤
      39 / 5 * (burnN P : ℝ) / P.B0) :
    ‖∫ ω, outN P (tildeXN P φ) y ω ∂(Measure.pi fun k : Fin (nstepsN P) => inLaw (E := E) P ζ k) -
      ulaMeanN P φ y‖ ≤ √(2 * P.R ^ 2 / (P.C0 * P.B0)) := by
  have hS := stepHyp_of_regime P hR hF
  have hg := continuous_steinGrad_of_stepHyp P φ hS
  have hγ := stage_γ_pos hR
  have hC0 := stage_C0_pos hR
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
  exact h

end N3

end BcoDim.Stage
