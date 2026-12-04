/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.Gauss.Span
public import BcoDim.Stage.SmoothPhi.Gibbs
public import BcoDim.Stage.Spec.BatchUla
public import BcoDim.Stage.BatchUla.Bill
public import BcoDim.Stage.Gauss.Pisier

@[expose] public section

/-!
# The good event of a stage from items 3 to 6 (deterministic part)

With `Ψ = γ⁻¹ x̄̃` and `m_Ψ = E_W Ψ` at the noise of the stage, the error of a stage splits as
`e = γ⁻¹(m - x̄) = γ⁻¹(m - E x̄̂) + γ⁻¹(E x̄̂ - γ m_Ψ) + γ⁻¹(x̄̃ - x̄) + (m_Ψ - Ψ)`: the first three terms (items 5,
4 and 3) are each at most `G/(4000 D)` in norm, and the last (item 6) is read through three support functions, of
`K_out ∪ -K_out`, of the unit ball of `S` and of the unit ball. `stageGood_of_bounds` turns these bounds into
`StageGood P 0.0085 0.001`: `9/4000 + 1/160 = 0.0085` on `K_out ⊆ 3D B₂`, `3/4000 + 1/4000 = 0.001` on the span, and
`3R + 3R/4000 + 4R ≤ 12R` for the norm, with `‖m‖ ≤ 3R` (`norm_gibbsMean_le`, from `‖m‖² ≤ 2γ(Φ - ψs) ≤ 8R²`).

The thresholds of item 6 at the confidence `n⁻²`: `thrK_le` (the padding with `C_pad ≥ 160 √5 π` and the term (e)
give `G/320 + 3G/4000 ≤ G/160`), `thrS_le` (the term (e)), `thrT_le` (the term (f) and `log n ≤ n` give
`(π/2 + 2) R ≤ 4 R`, with `π ≤ 4`).
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Pointwise

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage

open BcoDim BcoDim.Count BcoDim.Lib.Bandit.Machine

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

variable (P : OctParams)

theorem stage_D_pos (hR : RegimeCore P) : 0 < P.D := lt_of_lt_of_le hR.pos_R hR.R_le_D

theorem stage_n_pos (hR : RegimeCore P) : (0 : ℝ) < P.n := Nat.cast_pos.2 (by have := hR.pos_n; omega)

theorem stage_L0_pos (hR : RegimeCore P) : 0 < P.L0 := by
  unfold OctParams.L0
  have hM : (0 : ℝ) < P.M := Nat.cast_pos.2 (by have := stage_M_ge hR; omega)
  have := stage_C0_pos hR
  have := hR.pos_G
  have := hR.pos_R
  have := stage_n_pos P hR
  positivity

theorem stage_ν_pos (hR : RegimeCore P) : 0 < P.ν := by
  unfold OctParams.ν
  have := stage_C0_pos hR
  have := hR.pos_G
  have := stage_n_pos P hR
  positivity

theorem stage_γ_mul_G (hR : RegimeCore P) : P.γ * P.G = P.R ^ 2 := by
  unfold OctParams.γ
  have := hR.pos_G.ne'
  field_simp

omit [MeasurableSpace E] [BorelSpace E] in
/-- From the bounds of items 3 to 6 to the good event of a stage. -/
theorem stageGood_of_bounds (hR : RegimeCore P) {Kout : Set E} (hK : Kout ⊆ Metric.closedBall 0 (3 * P.D))
    (S : Submodule ℝ E) {my u xt xbar mΨ : E} (hmy : ‖my‖ ≤ 3 * P.R)
    (h5 : ‖my - u‖ ≤ P.γ * P.G / (4000 * P.D)) (h4 : ‖P.γ • mΨ - u‖ ≤ P.γ * P.G / (4000 * P.D))
    (h3 : ‖xbar - xt‖ ≤ P.γ * P.G / (4000 * P.D))
    (h6K : supportFn (Kout ∪ -Kout) (P.γ⁻¹ • xt - mΨ) ≤ P.G / 160)
    (h6S : P.D * supportFn ((S : Set E) ∩ Metric.closedBall 0 1) (P.γ⁻¹ • xt - mΨ) ≤ P.G / 4000)
    (h6T : P.γ * supportFn (((⊤ : Submodule ℝ E) : Set E) ∩ Metric.closedBall 0 1) (P.γ⁻¹ • xt - mΨ) ≤
      4 * P.R) :
    StageGood P 0.0085 0.001 Kout my S xbar := by
  have hγ := stage_γ_pos hR
  have hD := stage_D_pos P hR
  have hG := hR.pos_G
  have hRp := hR.pos_R
  have hRD := hR.R_le_D
  set ξ := P.γ⁻¹ • xt - mΨ with hξ
  set r := P.γ⁻¹ • (my - u) + P.γ⁻¹ • (u - P.γ • mΨ) + P.γ⁻¹ • (xt - xbar) with hr
  have key : P.γ⁻¹ • (my - xbar) = r - ξ := by
    rw [hr, hξ]
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
    abel
  set δ := P.G / (4000 * P.D) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδD0 : δ * P.D = P.G / 4000 := by rw [hδ, div_mul_eq_mul_div, mul_div_mul_right _ _ hD.ne']
  have hterm : ∀ v : E, ‖v‖ ≤ P.γ * P.G / (4000 * P.D) → ‖P.γ⁻¹ • v‖ ≤ δ := fun v hv => by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hγ, hδ, inv_mul_le_iff₀ hγ]
    calc ‖v‖ ≤ P.γ * P.G / (4000 * P.D) := hv
      _ = P.γ * (P.G / (4000 * P.D)) := by ring
  have hr3 : ‖r‖ ≤ 3 * δ := by
    have h1 := hterm _ h5
    have h2 := hterm (u - P.γ • mΨ) (by rwa [norm_sub_rev])
    have h3' := hterm (xt - xbar) (by rwa [norm_sub_rev])
    calc ‖r‖ ≤ ‖P.γ⁻¹ • (my - u) + P.γ⁻¹ • (u - P.γ • mΨ)‖ + ‖P.γ⁻¹ • (xt - xbar)‖ := norm_add_le _ _
      _ ≤ ‖P.γ⁻¹ • (my - u)‖ + ‖P.γ⁻¹ • (u - P.γ • mΨ)‖ + ‖P.γ⁻¹ • (xt - xbar)‖ := by
        gcongr; exact norm_add_le _ _
      _ ≤ 3 * δ := by linarith
  have hMK : ∀ p ∈ Kout, ‖p‖ ≤ 3 * P.D := fun p hp => by simpa using hK hp
  unfold StageGood
  rw [key]
  refine ⟨fun p hp => ?_, ?_, ?_⟩
  · -- `|⟪r - ξ, p⟫| ≤ 3δ · 3D + G/160 = 0.0085 G`
    have hs := abs_inner_le_supportFn_symm hMK hp ξ
    have hrp : |⟪r, p⟫| ≤ 3 * δ * (3 * P.D) :=
      (abs_real_inner_le_norm r p).trans (mul_le_mul hr3 (hMK p hp) (norm_nonneg _) (by positivity))
    have e : |⟪r - ξ, p⟫| ≤ |⟪r, p⟫| + |⟪p, ξ⟫| := by
      rw [inner_sub_left, real_inner_comm p ξ]
      exact abs_sub _ _
    have e85 : (0.0085 : ℝ) * P.G = 17 / 2000 * P.G := by norm_num
    rw [e85]
    linarith
  · -- `D ‖Π_S (r - ξ)‖ ≤ D (3δ) + D ‖Π_S ξ‖ ≤ 3G/4000 + G/4000`
    rw [supportFn_subspace_ball] at h6S
    have h1 : ‖S.starProjection (r - ξ)‖ ≤ ‖r‖ + ‖S.starProjection ξ‖ := by
      rw [map_sub]
      exact (norm_sub_le _ _).trans (by gcongr; exact S.norm_starProjection_apply_le r)
    have h2 := mul_le_mul_of_nonneg_left (h1.trans (by gcongr : ‖r‖ + ‖S.starProjection ξ‖ ≤
      3 * δ + ‖S.starProjection ξ‖)) hD.le
    have e1 : (0.001 : ℝ) * P.G = 1 / 1000 * P.G := by norm_num
    rw [e1]
    linarith
  · -- `x̄ = m - γ (r - ξ)`, `‖x̄‖ ≤ 3R + 3R/4000 + 4R`
    rw [supportFn_subspace_ball] at h6T
    have hT : ‖ξ‖ = ‖(⊤ : Submodule ℝ E).starProjection ξ‖ := by
      rw [(⊤ : Submodule ℝ E).starProjection_eq_self_iff.2 Submodule.mem_top]
    rw [← hT] at h6T
    have hx : xbar = my - P.γ • (r - ξ) := by
      rw [← key, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]
      abel
    have hγδ : P.γ * δ ≤ P.R / 4000 := by
      have e1 : P.γ * δ * P.D = P.R ^ 2 / 4000 := by rw [mul_assoc, hδD0, ← stage_γ_mul_G P hR]; ring
      have e2 : P.γ * δ * P.D ≤ P.R / 4000 * P.D := by
        rw [e1]
        have := mul_le_mul_of_nonneg_left hRD hRp.le
        linarith
      exact le_of_mul_le_mul_right e2 hD
    have hn : ‖P.γ • (r - ξ)‖ ≤ P.γ * (3 * δ) + P.γ * ‖ξ‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ, ← mul_add]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by gcongr)) hγ.le
    rw [hx]
    calc ‖my - P.γ • (r - ξ)‖ ≤ ‖my‖ + ‖P.γ • (r - ξ)‖ := norm_sub_le _ _
      _ ≤ 12 * P.R := by linarith

/-- `‖m(y)‖ ≤ 3R` on a centre with `Φ(y) - ψs ≤ 4G`: `‖m‖² ≤ 2γ(Φ - ψs) ≤ 8γG = 8R²`. -/
theorem norm_gibbsMean_le {φ : E → ℝ} {ψs : ℝ} {Kout : Set E} (hR : RegimeCore P) (hF : StageFrame P φ ψs Kout) (y : E)
    (hy : freeEnergy (smoothed φ P.s) P.ν P.γ y - ψs ≤ 4 * P.G) :
    ‖gibbsMean (smoothed φ P.s) P.ν P.γ y‖ ≤ 3 * P.R := by
  have hL : 0 ≤ 5 / 2 * P.CL / √P.n := by have := hR.CL_pos; positivity
  have H : GibbsHyp (smoothed φ P.s) (5 / 2 * P.CL / √P.n) ψs P.ν P.γ :=
    ⟨hL, lip_smoothed hL hF.lip P.s, le_smoothed hL hF.lip hF.lower P.s, stage_ν_pos P hR, stage_γ_pos hR⟩
  have h := H.sq_norm_gibbsMean_le (convexOn_smoothed hL hF.lip hF.convex P.s) y
  have hγG := stage_γ_mul_G P hR
  have hγ := stage_γ_pos hR
  have h8 : ‖gibbsMean (smoothed φ P.s) P.ν P.γ y‖ ^ 2 ≤ (3 * P.R) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hy hγ.le, sq_nonneg P.R]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by have := hR.pos_R; positivity) two_ne_zero).1 h8

/-- The threshold of item 6 on `K_out ∪ -K_out` (`ρ = 3D`, `t = 3D L₀ √(2 log n²)`) is at most `G/160`. -/
theorem thrK_le {φ : E → ℝ} {ψs : ℝ} {Kout : Set E} (hR : Regime P) (hF : StageFrame P φ ψs Kout) :
    Real.pi / 2 * (P.L0 * ∫ x, supportFn (Kout ∪ -Kout) x ∂stdGaussian E) +
      3 * P.D * P.L0 * √(2 * Real.log ((P.n : ℝ) ^ 2)) ≤ P.G / 160 := by
  have hL0 := stage_L0_pos P hR
  have hD := stage_D_pos P hR
  have hG := hR.pos_G
  have hRp := hR.pos_R
  have hC0 := stage_C0_pos hR.core
  have hn := stage_n_pos P hR
  have hM : (1 : ℝ) ≤ P.M := by exact_mod_cast (show 1 ≤ P.M by have := stage_M_ge hR.core; omega)
  have hMK : ∀ p ∈ Kout, ‖p‖ ≤ 3 * P.D := fun p hp => by simpa using hF.kout_ball hp
  have hw := integral_supportFn_symm_le hF.kout_zero hMK
  have hpad := hF.padding
  set w := gaussianWidth Kout (stdGaussian E)
  -- the padding: `C_pad w ≤ R √(C₀ n)`
  have hpi := Real.pi_pos
  have h5 : 0 < √5 := by positivity
  have hCpad : 160 * √5 * Real.pi ≤ P.Cpad := hR.Cpad_ge
  have hCp : 0 < P.Cpad := lt_of_lt_of_le (by positivity) hCpad
  have hsq : 0 < √(P.C0 * P.n) := Real.sqrt_pos.2 (by positivity)
  rw [div_le_iff₀ hsq] at hpad
  have hlog : 0 ≤ P.D * √(2 * Real.log 128) := by positivity
  have hwle : P.Cpad * w ≤ P.R * √(P.C0 * P.n) := by
    rw [mul_add] at hpad
    linarith [mul_nonneg hCp.le hlog]
  -- `π L₀ w ≤ G/320`
  have hsM : 1 ≤ √(P.M : ℝ) := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hM
  have hL0e : P.L0 * √(P.C0 * P.n) * P.R = √5 * P.G / (2 * √(P.M : ℝ)) := by
    unfold OctParams.L0
    rw [show (P.M : ℝ) * P.C0 * P.n = P.M * (P.C0 * P.n) by ring, Real.sqrt_mul (by positivity)]
    have := hsq.ne'
    have := hRp.ne'
    have : √(P.M : ℝ) ≠ 0 := by positivity
    field_simp
  have hq : √5 * P.G / (2 * √(P.M : ℝ)) ≤ √5 * P.G / 2 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have h1 : Real.pi * (P.L0 * w) ≤ P.G / 320 := by
    have hA : P.Cpad * (Real.pi * (P.L0 * w)) ≤ Real.pi * (√5 * P.G / 2) := by
      calc P.Cpad * (Real.pi * (P.L0 * w)) = Real.pi * P.L0 * (P.Cpad * w) := by ring
        _ ≤ Real.pi * P.L0 * (P.R * √(P.C0 * P.n)) := by gcongr
        _ = Real.pi * (√5 * P.G / (2 * √(P.M : ℝ))) := by rw [← hL0e]; ring
        _ ≤ Real.pi * (√5 * P.G / 2) := mul_le_mul_of_nonneg_left hq hpi.le
    have hB : Real.pi * (√5 * P.G / 2) ≤ P.Cpad * (P.G / 320) := by
      calc Real.pi * (√5 * P.G / 2) = 160 * √5 * Real.pi * (P.G / 320) := by ring
        _ ≤ P.Cpad * (P.G / 320) := by gcongr
    exact le_of_mul_le_mul_left (hA.trans hB) hCp
  -- the term (e): `D L₀ √(2 log n²) ≤ G/4000`
  have he := hR.term_e
  rw [div_le_iff₀ hG] at he
  have hK1 : 0 ≤ Real.pi / 2 * √((P.K : ℝ) + 1) := by positivity
  have h2 : P.D * P.L0 * √(2 * Real.log ((P.n : ℝ) ^ 2)) ≤ P.G / 4000 := by
    rw [mul_add] at he
    linarith [mul_nonneg (mul_nonneg hD.le hL0.le) hK1]
  have h3 : Real.pi / 2 * (P.L0 * ∫ x, supportFn (Kout ∪ -Kout) x ∂stdGaussian E) ≤ Real.pi * (P.L0 * w) := by
    have := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ Real.pi / 2 * P.L0)
    linarith
  linarith

/-- The threshold of item 6 on the unit ball of `S` (`ρ = 1`, `t = L₀ √(2 log n²)`), times `D`, is at most
`G/4000` for `dim S ≤ K + 1`. -/
theorem thrS_le (hR : Regime P) (S : Submodule ℝ E) (hS : Module.finrank ℝ S ≤ P.K + 1) :
    P.D * (Real.pi / 2 * (P.L0 * ∫ x, supportFn ((S : Set E) ∩ Metric.closedBall 0 1) x ∂stdGaussian E) +
      1 * P.L0 * √(2 * Real.log ((P.n : ℝ) ^ 2))) ≤ P.G / 4000 := by
  have hL0 := stage_L0_pos P hR
  have hD := stage_D_pos P hR
  have hG := hR.pos_G
  have hw := integral_supportFn_subspace_ball_le S
  have hK : √(Module.finrank ℝ S : ℝ) ≤ √((P.K : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hS)
  have he := hR.term_e
  rw [div_le_iff₀ hG] at he
  calc P.D * (Real.pi / 2 * (P.L0 * ∫ x, supportFn ((S : Set E) ∩ Metric.closedBall 0 1) x ∂stdGaussian E) +
        1 * P.L0 * √(2 * Real.log ((P.n : ℝ) ^ 2)))
      ≤ P.D * (Real.pi / 2 * (P.L0 * √((P.K : ℝ) + 1)) + 1 * P.L0 * √(2 * Real.log ((P.n : ℝ) ^ 2))) := by
        gcongr
        exact hw.trans hK
    _ = P.D * P.L0 * (Real.pi / 2 * √((P.K : ℝ) + 1) + √(2 * Real.log ((P.n : ℝ) ^ 2))) := by ring
    _ ≤ P.G / 4000 := by linarith

/-- The threshold of item 6 on the unit ball (`ρ = 1`, `t = L₀ √(2 log n²)`), times `γ`, is at most `4 R`. -/
theorem thrT_le (hR : Regime P) (hdim : Module.finrank ℝ E = P.n) :
    P.γ * (Real.pi / 2 * (P.L0 * ∫ x, supportFn (((⊤ : Submodule ℝ E) : Set E) ∩ Metric.closedBall 0 1) x
      ∂stdGaussian E) + 1 * P.L0 * √(2 * Real.log ((P.n : ℝ) ^ 2))) ≤ 4 * P.R := by
  have hL0 := stage_L0_pos P hR
  have hγ := stage_γ_pos hR.core
  have hRp := hR.pos_R
  have hn := stage_n_pos P hR
  have hw := integral_supportFn_subspace_ball_le (⊤ : Submodule ℝ E)
  rw [finrank_top] at hw
  have hlog : √(2 * Real.log ((P.n : ℝ) ^ 2)) ≤ 2 * √(P.n : ℝ) := by
    have hl : Real.log ((P.n : ℝ) ^ 2) ≤ 2 * P.n := by
      rw [Real.log_pow]
      have := Real.log_le_sub_one_of_pos hn
      push_cast
      linarith
    calc √(2 * Real.log ((P.n : ℝ) ^ 2)) ≤ √(4 * P.n) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * √(P.n : ℝ) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hf := hR.term_f
  rw [div_le_iff₀ hRp, one_mul] at hf
  have hdim' : √(Module.finrank ℝ E : ℝ) ≤ √(P.n : ℝ) := by rw [hdim]
  have hpi : Real.pi / 2 ≤ 2 := by
    have h := Real.pi_le_four
    linarith
  have hI := hw.trans hdim'
  generalize (∫ x, supportFn (((⊤ : Submodule ℝ E) : Set E) ∩ Metric.closedBall 0 1) x
      ∂stdGaussian E) = I at hI ⊢
  have hsn : 0 ≤ √(P.n : ℝ) := Real.sqrt_nonneg _
  have hLs : 0 ≤ P.L0 * √(P.n : ℝ) := mul_nonneg hL0.le hsn
  have a1 : Real.pi / 2 * (P.L0 * I) ≤ 2 * (P.L0 * √(P.n : ℝ)) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI hL0.le) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hpi hLs)
  have a2 : P.L0 * √(2 * Real.log ((P.n : ℝ) ^ 2)) ≤ P.L0 * (2 * √(P.n : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog hL0.le
  have a3 : Real.pi / 2 * (P.L0 * I) + 1 * P.L0 * √(2 * Real.log ((P.n : ℝ) ^ 2)) ≤
      4 * (P.L0 * √(P.n : ℝ)) := by
    rw [one_mul]
    linarith
  have a4 := mul_le_mul_of_nonneg_left a3 hγ.le
  have a5 : P.γ * (4 * (P.L0 * √(P.n : ℝ))) = 4 * (P.γ * P.L0 * √(P.n : ℝ)) := by ring
  linarith

end BcoDim.Stage
