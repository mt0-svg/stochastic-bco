/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.Gauss.Transfer
public import BcoDim.Stage.Spec.SmoothPhi

@[expose] public section

/-!
# The smoothed loss `f̂ = E φ(· + s W)`: convex, Lipschitz, bounded below

For a convex `L`-Lipschitz `φ ≥ ψ⋆` on a Euclidean space, its Gaussian smoothing `smoothed φ s` (Count/Defs.lean) is
convex (`smoothed_convexOn`), `L`-Lipschitz (`smoothed_lip`) and at least `ψ⋆` (`smoothed_lower`); so Lemma 5.2 of the
paper (`LemmaSmoothPhi`) applies to it in the regime (R) (`smoothPhiAt_of`). The inner
octaves of the small-accuracy case of the leader lemma read Lemma 5.2 of the paper at `f̂` this way.
-/

open MeasureTheory ProbabilityTheory

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Count

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {φ : E → ℝ} {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)

include hL hlip

lemma smoothed_lower {ψs : ℝ} (hlow : ∀ y, ψs ≤ φ y) (s : ℝ) (y : E) : ψs ≤ smoothed φ s y := by
  unfold smoothed
  have hi := Stage.integrable_comp_affine hL hlip y s
  calc ψs = ∫ _, ψs ∂stdGaussian E := by rw [integral_const]; simp
    _ ≤ _ := integral_mono (integrable_const _) hi fun w => hlow _

lemma smoothed_lip (s : ℝ) (x y : E) : |smoothed φ s x - smoothed φ s y| ≤ L * ‖x - y‖ := by
  unfold smoothed
  have hix := Stage.integrable_comp_affine hL hlip x s
  have hiy := Stage.integrable_comp_affine hL hlip y s
  rw [← integral_sub hix hiy]
  calc |∫ w, (φ (x + s • w) - φ (y + s • w)) ∂stdGaussian E|
      ≤ ∫ w, |φ (x + s • w) - φ (y + s • w)| ∂stdGaussian E := abs_integral_le_integral_abs
    _ ≤ ∫ _, L * ‖x - y‖ ∂stdGaussian E := by
        refine integral_mono (hix.sub hiy).abs (integrable_const _) fun w => ?_
        have h := hlip (x + s • w) (y + s • w)
        rwa [add_sub_add_right_eq_sub] at h
    _ = L * ‖x - y‖ := by rw [integral_const]; simp

lemma smoothed_convexOn (hc : ConvexOn ℝ Set.univ φ) (s : ℝ) : ConvexOn ℝ Set.univ (smoothed φ s) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hix := Stage.integrable_comp_affine hL hlip x s
  have hiy := Stage.integrable_comp_affine hL hlip y s
  have hi := Stage.integrable_comp_affine hL hlip (a • x + b • y) s
  have hpt : ∀ w, φ ((a • x + b • y) + s • w) ≤ a * φ (x + s • w) + b * φ (y + s • w) := by
    intro w
    have e : (a • x + b • y) + s • w = a • (x + s • w) + b • (y + s • w) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    rw [e]
    exact hc.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  simp only [smul_eq_mul]
  unfold smoothed
  calc ∫ w, φ ((a • x + b • y) + s • w) ∂stdGaussian E
      ≤ ∫ w, (a * φ (x + s • w) + b * φ (y + s • w)) ∂stdGaussian E :=
        integral_mono hi ((hix.const_mul a).add (hiy.const_mul b)) hpt
    _ = a * ∫ w, φ (x + s • w) ∂stdGaussian E + b * ∫ w, φ (y + s • w) ∂stdGaussian E := by
        rw [integral_add (hix.const_mul a) (hiy.const_mul b), integral_const_mul, integral_const_mul]

/-- **Lemma 5.2 of the paper at the smoothed loss**, in the regime (R), for a convex
`(5/2) C_L n^{-1/2}`-Lipschitz `φ ≥ ψ⋆`. -/
theorem smoothPhiAt_of (hSm : LemmaSmoothPhi) {P : OctParams} (hR : Regime P) (hdim : Module.finrank ℝ E = P.n)
    (hLe : L = 5 / 2 * P.CL / Real.sqrt P.n) (hc : ConvexOn ℝ Set.univ φ) {ψs : ℝ} (hlow : ∀ y, ψs ≤ φ y) :
    SmoothPhiAt P (smoothed φ P.s) ψs := by
  subst hLe
  exact hSm E P (smoothed φ P.s) ψs hdim hR.pos_n hR.pos_G hR.pos_R hR.CL_pos hR.C0_ge.2 hR.C0_ge.1
    (smoothed_convexOn hL hlip hc P.s) (smoothed_lip hL hlip P.s) (smoothed_lower hL hlip hlow P.s)

end BcoDim.Count
