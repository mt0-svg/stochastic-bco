/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.Step
public import BcoDim.Count.Energy
public import BcoDim.Count.CountStep

@[expose] public section

/-!
# The stage bounds from the energy before it

The two closed statements `grad_bound_of_energy` (`GradBoundSpec`) and `energy_stage_le` (`EnergyStageSpec`) of
`BcoDim.Count.Spec.Step`, for one stage of the accelerated method with `γa = R₀²/(2G)`.

The gradient bound takes an energy at most `Emax G` before a stage to its query point: the gradient, the step
`x₋ - x₋₋` and the value gap at the query are bounded by `R₀ √Emax`, `R₀ √Emax` and `2 Emax G`, through the energy
identity of `BcoDim.Count.Energy` (`value_mirror_le`, `FirstOrder.sq_norm_le`).

The energy bound takes one step of a stage with the leaderless peel. The identities `energy_step` (`Energy`),
`inner_step_sub_self_eq` and `inner_step_sub_of_mem_eq` (`CountStep`) split the energy change into the span error
`Π_S e` and the kept part `T`; the bounds of the gradient bound and the span error `D ‖Π_S e‖ ≤ b_S G` control it.
-/

open scoped RealInnerProductSpace

namespace BcoDim.Count

/-- The error budget of a stage, once `γa = R₀²/(2G)` is substituted. -/
private lemma stepEnergy_budget (γa G R0 D bS s : ℝ) (hG : 0 < G) (hR0 : 0 < R0) (hD : 0 < D)
    (hγ : γa = R0 ^ 2 / (2 * G)) :
    γa * (bS * G / D * (2 * s * G / R0 + bS * G / D)) + bS * G / D * (R0 * s) =
      R0 / D * (2 * bS * s + bS ^ 2 / 2 * (R0 / D)) * G := by
  have hG0 : G ≠ 0 := hG.ne'
  have hR00 : R0 ≠ 0 := hR0.ne'
  have hD0 : D ≠ 0 := hD.ne'
  subst hγ
  field_simp
  ring

/-- A nonnegative number whose square is at most the square of a nonnegative number is at most that number. -/
private lemma stepEnergy_le_of_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (pow_le_pow_iff_left₀ ha hb two_ne_zero).mp h

/-- The norm of the span projection of `gh` is at most the norm of `gy` plus the norm of the span projection of
`gh - gy`. -/
private lemma stepEnergy_norm_starProjection_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Submodule ℝ E) (gh gy : E) :
    ‖S.starProjection gh‖ ≤ ‖gy‖ + ‖S.starProjection (gh - gy)‖ := by
  have hs : S.starProjection gh = S.starProjection gy + S.starProjection (gh - gy) := by
    rw [← map_add]
    congr 1
    abel
  have h1 := S.norm_starProjection_apply_le gy
  rw [hs]
  linarith [norm_add_le (S.starProjection gy) (S.starProjection (gh - gy))]

/-- For `|β| ≤ 1`, the term `-β⟪a, d⟫` is at most `‖a‖ ‖d‖`. -/
private lemma stepEnergy_neg_mul_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a d : E) (β : ℝ) (hβ : |β| ≤ 1) : -(β * ⟪a, d⟫) ≤ ‖a‖ * ‖d‖ := by
  have h1 : |β * ⟪a, d⟫| ≤ |⟪a, d⟫| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hβ
  linarith [neg_le_abs (β * ⟪a, d⟫), abs_real_inner_le_norm a d]

/-- The energy before a stage gives the bounds at its query point: `R₀ ‖∇Φ(y)‖ ≤ 2 Emax^{1/2} G`,
`‖x₋ - x₋₋‖ ≤ R₀ Emax^{1/2}` and `Φ(y) - f⋆ ≤ 2 Emax G`. -/
theorem grad_bound_of_energy : GradBoundSpec := by
  intro E _ _ Φ grad xmm xm y fs γa G R0 Emax β hΦ hfs hG hR0 hγ hE hy hβ hen
  have hG0 : G ≠ 0 := hG.ne'
  have hγpos : 0 < γa := by rw [hγ]; positivity
  have hγ0 : γa ≠ 0 := hγpos.ne'
  have hs0 : 0 ≤ √Emax := Real.sqrt_nonneg _
  have hs2 : √Emax ^ 2 = Emax := Real.sq_sqrt hE
  have hkey : γa * (2 * G) = R0 ^ 2 := by
    rw [hγ]
    field_simp
  have hen' : Φ xm - fs + ‖xm - xmm‖ ^ 2 / (2 * γa) ≤ Emax * G := hen
  have hφ : 0 ≤ Φ xm - fs := by linarith [hfs xm]
  have hΔ0 : 0 ≤ ‖xm - xmm‖ := norm_nonneg _
  have hnn : 0 ≤ ‖xm - xmm‖ ^ 2 / (2 * γa) := by positivity
  have hq2 : ‖xm - xmm‖ ^ 2 / (2 * γa) ≤ Emax * G := by linarith
  -- the step `‖x₋ - x₋₋‖ ≤ R₀ √Emax`
  have hΔ : ‖xm - xmm‖ ≤ R0 * √Emax := by
    apply stepEnergy_le_of_sq_le hΔ0 (by positivity)
    have h1 : ‖xm - xmm‖ ^ 2 ≤ Emax * G * (2 * γa) := (div_le_iff₀ (by positivity)).mp hq2
    have h2 : (R0 * √Emax) ^ 2 = Emax * G * (2 * γa) := by
      rw [mul_pow, hs2]
      linear_combination (-Emax) * hkey
    rw [h2]
    exact h1
  -- the value gap at the query: `Φ y - f⋆ ≤ 2 Emax G`
  have hyn : ‖y - xm‖ ≤ ‖xm - xmm‖ := by
    rw [hy, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left hΔ0 hβ
  have hsq : ‖y - xm‖ ^ 2 / (2 * γa) ≤ ‖xm - xmm‖ ^ 2 / (2 * γa) := by gcongr
  have hval := value_mirror_le hΦ hγpos hfs xm y
  have hΦy : Φ y - fs ≤ 2 * Emax * G := by linarith
  -- the gradient bound: `γa ‖∇Φ(y)‖² ≤ Φ y - f⋆`
  have hgrad := hΦ.sq_norm_le (by positivity) hfs y
  have e1 : ‖grad y‖ ^ 2 / (2 * (1 / (2 * γa))) = γa * ‖grad y‖ ^ 2 := by field_simp
  rw [e1] at hgrad
  have hsq2 : (R0 * ‖grad y‖) ^ 2 ≤ (2 * √Emax * G) ^ 2 := by
    have e2 : (R0 * ‖grad y‖) ^ 2 = γa * (2 * G) * ‖grad y‖ ^ 2 := by
      rw [mul_pow, hkey]
    have e3 : (2 * √Emax * G) ^ 2 = 4 * Emax * G ^ 2 := by
      rw [mul_pow, mul_pow, hs2]
      ring
    rw [e2, e3]
    calc γa * (2 * G) * ‖grad y‖ ^ 2 = (γa * ‖grad y‖ ^ 2) * (2 * G) := by ring
      _ ≤ (2 * Emax * G) * (2 * G) := mul_le_mul_of_nonneg_right (hgrad.trans hΦy) (by positivity)
      _ = 4 * Emax * G ^ 2 := by ring
  exact ⟨stepEnergy_le_of_sq_le (by positivity) (by positivity) hsq2, hΔ, hΦy⟩

/-- One step of a stage with the leaderless peel: the energy after the step, plus `(γa/4)‖g‖²`, is at most the energy
before it, minus `γa⟪θ* - T, T⟫`, plus the error budget `(R₀/D)(2 bS Emax^{1/2} + (bS²/2) R₀/D) G`. -/
theorem energy_stage_le : EnergyStageSpec := by
  intro E _ _ _ S Φ grad xmm xm y gh T fs γa G R0 D Emax bS β hΦ hG hR0 hD hγ _hE hbS hy hβ hΔS hT hdist hgy hΔb
  have hG0 : G ≠ 0 := hG.ne'
  have hγpos : 0 < γa := by rw [hγ]; positivity
  have hei := energy_step hΦ hγpos (xmm := xmm) (xm := xm) (y := y) (g := S.starProjection gh - T) hy
  have hself := inner_step_sub_self_eq S (gh := gh) (gy := grad y) hT
  have hof := inner_step_sub_of_mem_eq S (gh := gh) (gy := grad y) hT hΔS
  rw [hself, hof, mul_sub] at hei
  -- the bounds on the span error `Π_S e` and on the gradient
  have hA : ‖S.starProjection (gh - grad y)‖ ≤ bS * G / D := (le_div_iff₀ hD).mpr (by linarith)
  have hu : ‖grad y‖ ≤ 2 * √Emax * G / R0 := (le_div_iff₀ hR0).mpr (by linarith [mul_comm ‖grad y‖ R0])
  have hΔ0 : 0 ≤ ‖xm - xmm‖ := norm_nonneg _
  -- `⟪Π_S e, Π_S ĝ⟫ ≤ ‖Π_S e‖ (‖∇Φ(y)‖ + ‖Π_S e‖)`
  have hPn := stepEnergy_norm_starProjection_le S gh (grad y)
  have hin := real_inner_le_norm (S.starProjection (gh - grad y)) (S.starProjection gh)
  have hP : ⟪S.starProjection (gh - grad y), S.starProjection gh⟫ ≤
      ‖S.starProjection (gh - grad y)‖ * (‖grad y‖ + ‖S.starProjection (gh - grad y)‖) :=
    hin.trans (mul_le_mul_of_nonneg_left hPn (norm_nonneg _))
  have hP2 : ‖S.starProjection (gh - grad y)‖ * (‖grad y‖ + ‖S.starProjection (gh - grad y)‖) ≤
      bS * G / D * (2 * √Emax * G / R0 + bS * G / D) :=
    mul_le_mul hA (add_le_add hu hA) (by positivity) (by positivity)
  have hPγ := mul_le_mul_of_nonneg_left (hP.trans hP2) hγpos.le
  -- `-β⟪Π_S e, x₋ - x₋₋⟫ ≤ (b_S G / D)(R₀ √Emax)`
  have hB := stepEnergy_neg_mul_inner_le (S.starProjection (gh - grad y)) (xm - xmm) β hβ
  have hB2 : ‖S.starProjection (gh - grad y)‖ * ‖xm - xmm‖ ≤ bS * G / D * (R0 * √Emax) :=
    mul_le_mul hA hΔb hΔ0 (by positivity)
  -- `-(1 - β²)/(2γa) ‖Δ‖² ≤ 0`
  have hβ2 : β ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one β).mpr hβ
  have hquad : 0 ≤ (1 - β ^ 2) / (2 * γa) * ‖xm - xmm‖ ^ 2 :=
    mul_nonneg (div_nonneg (by linarith) (by positivity)) (by positivity)
  have hbud := stepEnergy_budget γa G R0 D bS (√Emax) hG hR0 hD hγ
  unfold energyAt
  linarith

end BcoDim.Count
