/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.Lift.Items
public import BcoDim.Stage.Centre.Spec

@[expose] public section

/-!
# Item 5 of the calibrated stage with the centre at the level `Λ`

At `Φ(y) - ψs ≤ ΛG` (`Φ = freeEnergy (smoothed φ s) ν γ`) the Gibbs mean has `‖m‖ ≤ (2Λ)^{1/2} R`
(`norm_gibbsMean_le_at`, from `‖m‖² ≤ 2γ(Φ(y) - ψs)` and `γG = R²`), and item 5 holds with the burn-in at the
initial distance `(R²/(2C₀))^{1/2} + (2Λ)^{1/2} R + W₂` (`itemFiveN_at`, the proof of `itemFiveN` with this bound on
the Gibbs mean, which enters only the first moment of the invariant law). `gG_b5_bbuAt`: the bound in units of
`γG/D` is `b₅ + b_bu(Λ)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.StageParams

variable (S : StageParams)

/-- `γ G (b₅ + b_bu(Λ))/D` is the bound of item 5 with the burn-in at the level `Λ`. -/
theorem gG_b5_bbuAt (hR : S.Regime') (Λ : ℝ) : S.γ * S.G * (S.b5 + S.bbuAt Λ) / S.D =
    √S.W2sq + Real.exp (-(S.M : ℝ)) * (√(S.R ^ 2 / (2 * S.C0)) + √(2 * Λ) * S.R + √S.W2sq) := by
  have := S.γ_pos hR
  have := S.D_pos hR
  have := hR.pos_G
  unfold StageParams.b5 StageParams.bbuAt StageParams.unitInv
  field_simp

end BcoDim.StageParams

namespace BcoDim.Stage

open BcoDim BcoDim.Count BcoDim.Lib.Bandit.Machine BcoDim.Stage.N3

noncomputable section

variable (P : OctParams)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- `‖m‖ ≤ (2Λ)^{1/2} R` at `Φ - ψs ≤ ΛG`, from `‖m‖² ≤ 2γ(Φ - ψs)` and `γG = R²`. -/
theorem norm_gibbsMean_le_at {φ : E → ℝ} {ψs : ℝ} (hR : RegimeCore P) (hconv : ConvexOn ℝ Set.univ φ)
    (hlip : ∀ x y, |φ x - φ y| ≤ 5 / 2 * P.CL / √P.n * ‖x - y‖) (hlow : ∀ y, ψs ≤ φ y) {Λ : ℝ} (y : E)
    (hy : freeEnergy (smoothed φ P.s) P.ν P.γ y - ψs ≤ Λ * P.G) :
    ‖gibbsMean (smoothed φ P.s) P.ν P.γ y‖ ≤ √(2 * Λ) * P.R := by
  have hL : 0 ≤ 5 / 2 * P.CL / √P.n := by have := hR.CL_pos; positivity
  have H : GibbsHyp (smoothed φ P.s) (5 / 2 * P.CL / √P.n) ψs P.ν P.γ :=
    ⟨hL, lip_smoothed hL hlip P.s, le_smoothed hL hlip hlow P.s, stage_ν_pos P hR, stage_γ_pos hR⟩
  have h := H.sq_norm_gibbsMean_le (convexOn_smoothed hL hlip hconv P.s) y
  have hγG := stage_γ_mul_G P hR
  have hγ := stage_γ_pos hR
  have h2 : ‖gibbsMean (smoothed φ P.s) P.ν P.γ y‖ ^ 2 ≤ 2 * Λ * P.R ^ 2 := by
    have := mul_le_mul_of_nonneg_left hy (by positivity : (0 : ℝ) ≤ 2 * P.γ)
    have e : 2 * P.γ * (Λ * P.G) = 2 * Λ * (P.γ * P.G) := by ring
    rw [e, hγG] at this
    linarith
  calc ‖gibbsMean (smoothed φ P.s) P.ν P.γ y‖ = √(‖gibbsMean (smoothed φ P.s) P.ν P.γ y‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(2 * Λ * P.R ^ 2) := Real.sqrt_le_sqrt h2
    _ = √(2 * Λ) * P.R := by rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hR.pos_R.le]

/-- Item 5 at the level `Λ` of the centre: the mean of the ULA chain at step `h/2` is within
`√W₂sq + e^{-M}((R²/(2C₀))^{1/2} + (2Λ)^{1/2} R + √W₂sq)` of the Gibbs mean. -/
theorem itemFiveN_at {φ : E → ℝ} {ψs : ℝ} (hR : RegimeCore P) (hdim : Module.finrank ℝ E = P.n)
    (hconv : ConvexOn ℝ Set.univ φ) (hlip : ∀ x y, |φ x - φ y| ≤ 5 / 2 * P.CL / Real.sqrt P.n * ‖x - y‖)
    (hlow : ∀ y, ψs ≤ φ y) {Λ : ℝ} (y : E) (hy : freeEnergy (smoothed φ P.s) P.ν P.γ y - ψs ≤ Λ * P.G) :
    ‖ulaMeanN P φ y - gibbsMean (smoothed φ P.s) P.ν P.γ y‖ ≤
      √P.W2sq + Real.exp (-(P.M : ℝ)) * (√(P.R ^ 2 / (2 * P.C0)) + √(2 * Λ) * P.R + √P.W2sq) := by
  have hS := stepHyp_of_lip P hR hdim hconv hlip
  have hmπ := norm_gibbsMean_le_at P hR hconv hlip hlow y hy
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
  have hmπi : Integrable (fun a : E => ‖a‖) (gibbsLaw (smoothed φ P.s) P.ν P.γ y) := by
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
    hπ hmπi hμi hμ2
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
  -- the only place where the level of the centre enters
  have hmh3 : ‖mh‖ ≤ √(2 * Λ) * P.R + √P.W2sq := by
    linarith [norm_sub_norm_le mh (gibbsMean (smoothed φ P.s) P.ν P.γ y)]
  have hE : ∫ x, ‖x‖ ∂μ ≤ √(P.R ^ 2 / (2 * P.C0)) + √(2 * Λ) * P.R + √P.W2sq := by
    linarith
  have hb2 := hbu.trans (mul_le_mul (pow_burnN_le P hR) hE hE0 (Real.exp_pos _).le)
  calc ‖ulaMeanN P φ y - gibbsMean (smoothed φ P.s) P.ν P.γ y‖ ≤
        ‖ulaMeanN P φ y - mh‖ + ‖mh - gibbsMean (smoothed φ P.s) P.ν P.γ y‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by linarith

end

end BcoDim.Stage
