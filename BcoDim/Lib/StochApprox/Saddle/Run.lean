/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.Saddle.SpecRun
public import BcoDim.Lib.StochApprox.Saddle.Proj

/-!
# One stopped run: the path stays in `C × [0, 2]`

`sadPath : SadPathSpec`. By induction on the step: the start `(0, λ, 0)` lies in `C × [0, 2]` (`0 ∈ K`); a state that
is not alive is frozen; from an alive state, the projection puts `(p, z)` in the cone and Lemma CAP (`cap_step`) keeps
`q` in `[0, 2]`, since an alive state has `z ≤ λ + 3Δ₀` (its `z` coordinate is within `3Δ₀` of `λ` in the metric).
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- An alive state has `z ≤ λ + 3Δ₀`. -/
theorem sadAlive_z_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (U : Submodule ℝ E)
    [U.HasOrthogonalProjection] {ρ σ lam Δ0 : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hΔ : 0 < Δ0) {x : E × ℝ × ℝ}
    (hx : sadNormSq U ρ σ (x - sadStart lam) ≤ (3 * Δ0) ^ 2) : x.2.1 ≤ lam + 3 * Δ0 := by
  have h : (x.2.1 - lam) ^ 2 ≤ (3 * Δ0) ^ 2 := by
    have : sadNormSq U ρ σ (x - sadStart lam) = ‖Uᗮ.starProjection x.1‖ ^ 2 + ρ * ‖U.starProjection x.1‖ ^ 2 +
        (x.2.1 - lam) ^ 2 + σ * x.2.2 ^ 2 := by
      simp [sadNormSq, sadStart]
    nlinarith [sq_nonneg ‖Uᗮ.starProjection x.1‖, sq_nonneg ‖U.starProjection x.1‖, sq_nonneg x.2.2,
      mul_nonneg hρ (sq_nonneg ‖U.starProjection x.1‖), mul_nonneg hσ (sq_nonneg x.2.2)]
  have h3 : 0 ≤ 3 * Δ0 := by positivity
  nlinarith [sq_nonneg (x.2.1 - lam - 3 * Δ0), sq_nonneg (x.2.1 - lam + 3 * Δ0)]

/-- Every state of a run lies in `C × [0, 2]`. -/
theorem sadPath : SadPathSpec := by
  intro E Ξ _ _ _ _ _ _ U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP h0 hH ξ n
  induction n with
  | zero =>
    refine ⟨⟨le_rfl, ?_⟩, ⟨le_rfl, zero_le_two⟩⟩
    simpa [iChain, sadStart] using h0
  | succ n ih =>
    set x := iChain (sadNext U proj est P dP B b ρ ω lam σ η Δ0 a) (sadStart lam) ξ n with hx
    show ((sadNext U proj est P dP B b ρ ω lam σ η Δ0 a x (ξ n)).1,
      (sadNext U proj est P dP B b ρ ω lam σ η Δ0 a x (ξ n)).2.1) ∈ perspCone K lam ∧
      (sadNext U proj est P dP B b ρ ω lam σ η Δ0 a x (ξ n)).2.2 ∈ Set.Icc (0 : ℝ) 2
    unfold sadNext
    split_ifs with hal
    · refine ⟨hH.proj_mem _, ?_⟩
      have hz := sadAlive_z_le U hH.ρ_pos.le hH.σ_pos.le hH.Δ0_pos hal
      have hz0 : 0 < x.2.1 := lt_of_lt_of_le hH.lam_pos ih.1.1
      have hc := cap_step dP x.2.2 (est x (ξ n)).1 B η x.2.1 σ LP ih.2 (mul_nonneg hH.η_pos.le hz0.le)
        hH.σ_pos hH.LP_nonneg
        (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hH.η_pos.le) hH.LP_nonneg)
          hH.cap_step)
        (hH.read_cap x (ξ n)) (hH.cap_P x.2.2 ih.2)
      have e : (sadStep U proj ρ σ η x (sadG U P dP B b ρ ω a x (est x (ξ n)))).2.2 =
          max 0 (x.2.2 + η * x.2.1 / σ * ((est x (ξ n)).1 - B - dP x.2.2)) := by
        simp only [sadStep, sadPre, sadG]
        congr 1
        ring
      rw [e]
      exact hc
    · exact ih

end BcoDim.Lib
