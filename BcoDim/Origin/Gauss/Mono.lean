/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Origin.Spec.Gauss
public import BcoDim.Stage.Item5.Rot
public import BcoDim.Stage.N3.Cost
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# The Gaussian smoothing of a convex function grows with the scale

`smoothed_le_smoothed_of_le : SmoothMonoSpec` (Spec/Gauss.lean). For `0 ≤ s ≤ t` and `a = s / t`, `c = √(1 - a²)`,
the rotation of a pair of independent standard Gaussians (`integral_rotPair`) writes the smoothing at `t` as the
average over `W₁` of the smoothing at `t c` of `x + s W₁`. Jensen in the second Gaussian (`self_le_smoothedN`) puts
`φ (x + s W₁)` below that average, which is the smoothing at `s`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace BcoDim.Origin

open BcoDim.Count BcoDim.Stage

set_option linter.unusedSectionVars false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The smoothing is the integral of `φ (x + t p₁)` over the pair `N(0, I) ⊗ N(0, I)`, since the first marginal
of the pair is `N(0, I)`. -/
private lemma smoothed_eq_integral_prod (φ : E → ℝ) (t : ℝ) (x : E) :
    smoothed φ t x = ∫ p, φ (x + t • p.1) ∂((stdGaussian E).prod (stdGaussian E)) := by
  have h := integral_fun_fst (μ := stdGaussian E) (ν := stdGaussian E) (fun w : E => φ (x + t • w))
  simp only [probReal_univ, one_smul] at h
  exact h.symm

/-- The integrand `φ (x + t p₁)` is integrable on the pair, as the first coordinate is `N(0, I)`. -/
private lemma integrable_pair_comp {φ : E → ℝ} {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    (x : E) (t : ℝ) :
    Integrable (fun p : E × E => φ (x + t • p.1)) ((stdGaussian E).prod (stdGaussian E)) :=
  (integrable_comp_affine hL hlip x t).comp_fst (stdGaussian E)

/-- The rotated first coordinate: `x + t (a p₁ + c p₂) = (x + s p₁) + (t c) p₂` when `t a = s`. -/
private lemma rot_arg {a c s t : ℝ} (ht : t * a = s) (x : E) (p : E × E) :
    x + t • (rotPair a c p).1 = (x + s • p.1) + (t * c) • p.2 := by
  simp only [rotPair, smul_add, smul_smul, ht, add_assoc]

/-- The integrand `φ ((x + s p₁) + (t c) p₂)` is integrable on the pair: it is the rotated integrand of
`integrable_pair_comp`. -/
private lemma integrable_pair {φ : E → ℝ} {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    {a c s t : ℝ} (h : a ^ 2 + c ^ 2 = 1) (ht : t * a = s) (x : E) :
    Integrable (fun p : E × E => φ ((x + s • p.1) + (t * c) • p.2))
      ((stdGaussian E).prod (stdGaussian E)) := by
  have hg := (measurePreserving_rotPair (E := E) h).integrable_comp_of_integrable
    (integrable_pair_comp hL hlip x t)
  refine hg.congr (ae_of_all _ fun p => ?_)
  exact congrArg φ (rot_arg (c := c) ht x p)

/-- The key inequality: for a rotation `(a, c)` with `a² + c² = 1` and `t a = s`, the smoothing at `s` lies below the
smoothing at `t`. -/
private lemma smoothed_le_of_rot {φ : E → ℝ} {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    (hc : ConvexOn ℝ Set.univ φ) {a c s t : ℝ} (h : a ^ 2 + c ^ 2 = 1) (ht : t * a = s) (x : E) :
    smoothed φ s x ≤ smoothed φ t x := by
  have hF := integrable_pair hL hlip h ht x
  have hfub : ∫ p, φ ((x + s • p.1) + (t * c) • p.2) ∂((stdGaussian E).prod (stdGaussian E))
      = ∫ w, smoothed φ (t * c) (x + s • w) ∂(stdGaussian E) :=
    integral_prod _ hF
  have hrot : ∫ p, φ ((x + s • p.1) + (t * c) • p.2) ∂((stdGaussian E).prod (stdGaussian E))
      = smoothed φ t x := by
    calc ∫ p, φ ((x + s • p.1) + (t * c) • p.2) ∂((stdGaussian E).prod (stdGaussian E))
        = ∫ p, φ (x + t • (rotPair a c p).1) ∂((stdGaussian E).prod (stdGaussian E)) :=
          integral_congr_ae (ae_of_all _ fun p => congrArg φ (rot_arg (c := c) ht x p).symm)
      _ = ∫ p, φ (x + t • p.1) ∂((stdGaussian E).prod (stdGaussian E)) :=
          integral_rotPair h (fun q : E × E => φ (x + t • q.1))
      _ = smoothed φ t x := (smoothed_eq_integral_prod φ t x).symm
  have hint : Integrable (fun w : E => smoothed φ (t * c) (x + s • w)) (stdGaussian E) :=
    hF.integral_prod_left
  calc smoothed φ s x = ∫ w, φ (x + s • w) ∂(stdGaussian E) := rfl
    _ ≤ ∫ w, smoothed φ (t * c) (x + s • w) ∂(stdGaussian E) :=
        integral_mono (integrable_comp_affine hL hlip x s) hint
          (fun w => BcoDim.Stage.N3.self_le_smoothedN hc hL hlip (t * c) (x + s • w))
    _ = ∫ p, φ ((x + s • p.1) + (t * c) • p.2) ∂((stdGaussian E).prod (stdGaussian E)) := hfub.symm
    _ = smoothed φ t x := hrot

/-- The smoothing of a convex `L`-Lipschitz function grows with the scale: `E φ(x + sW) ≤ E φ(x + tW)` for
`0 ≤ s ≤ t`. -/
theorem smoothed_le_smoothed_of_le : SmoothMonoSpec := by
  intro E _ _ _ _ _ φ L s t hL hlip hconv hs hst x
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · have ht : 0 < t := lt_of_le_of_lt hs hlt
    have ha0 : 0 ≤ s / t := div_nonneg hs ht.le
    have ha1 : s / t ≤ 1 := (div_le_one₀ ht).2 hst
    have hc2 : Real.sqrt (1 - (s / t) ^ 2) ^ 2 = 1 - (s / t) ^ 2 := Real.sq_sqrt (by nlinarith)
    refine smoothed_le_of_rot hL hlip hconv (a := s / t) (c := Real.sqrt (1 - (s / t) ^ 2)) ?_ ?_ x
    · rw [hc2]; ring
    · field_simp

end BcoDim.Origin
