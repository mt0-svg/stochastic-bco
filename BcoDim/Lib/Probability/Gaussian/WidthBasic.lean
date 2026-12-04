/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Probability.Gaussian.GaussianWidth
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linter.Style

/-!
# Basic facts on the support function and the Gaussian width

For a bounded set `K` of a real inner product space: points of `K` lie below the support
function, which is monotone in the set, Lipschitz with the radius of the set as constant, and
affine under a homothety; the support function of the convex hull of `K` with a point `p` is at
most `max (h_K, ⟪p, ·⟫)`. On a finite-dimensional space with its standard Gaussian measure the
support function of a bounded set is integrable, the width of a bounded set is nonnegative and
monotone in the set, and a homothety of ratio `c > 0` multiplies the width by `c`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace BcoDim.Lib

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A bounded set has bounded inner products with a fixed vector. -/
private lemma bddAbove_inner {K : Set E} (hK : Bornology.IsBounded K) (ξ : E) :
    BddAbove (Set.range fun x : K => ⟪(x : E), ξ⟫) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hK
  refine ⟨C * ‖ξ‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC _ x.2) (norm_nonneg ξ))

/-- A point of a bounded set lies below the support function. -/
theorem inner_le_supportFn {K : Set E} (hK : Bornology.IsBounded K) {x : E} (hx : x ∈ K)
    (ξ : E) : ⟪x, ξ⟫ ≤ supportFn K ξ := by
  unfold supportFn
  exact le_ciSup (bddAbove_inner hK ξ) (⟨x, hx⟩ : K)

/-- The support function of a nonempty set is at most any upper bound of `⟪·, ξ⟫` on it. -/
theorem supportFn_le {K : Set E} (hne : K.Nonempty) {ξ : E} {c : ℝ}
    (h : ∀ x ∈ K, ⟪x, ξ⟫ ≤ c) : supportFn K ξ ≤ c := by
  have := hne.to_subtype
  unfold supportFn
  exact ciSup_le fun x => h x x.2

/-- The support function of the empty set is `0` (junk value of the supremum). -/
theorem supportFn_empty (ξ : E) : supportFn (∅ : Set E) ξ = 0 := by
  unfold supportFn
  exact Real.iSup_of_isEmpty _

private lemma supportFn_zero_right (K : Set E) : supportFn K 0 = 0 := by
  unfold supportFn
  simp only [inner_zero_right]
  exact Real.iSup_const_zero

/-- The support function is monotone in a nonempty set inside a bounded set. -/
theorem supportFn_mono {A B : Set E} (hB : Bornology.IsBounded B) (hA : A.Nonempty)
    (h : A ⊆ B) (ξ : E) : supportFn A ξ ≤ supportFn B ξ := by
  exact supportFn_le hA fun x hx => inner_le_supportFn hB (h hx) ξ

private lemma supportFn_le_add (K : Set E) {C : NNReal} (hK : ∀ x ∈ K, ‖x‖ ≤ C) (ξ η : E) :
    supportFn K ξ ≤ supportFn K η + C * ‖ξ - η‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp only [supportFn_empty, zero_add]
    exact mul_nonneg (NNReal.coe_nonneg C) (norm_nonneg _)
  · refine supportFn_le hne fun x hx => ?_
    have hbd : Bornology.IsBounded K := isBounded_iff_forall_norm_le.2 ⟨C, hK⟩
    have h1 := inner_le_supportFn hbd hx η
    have h2 : ⟪x, ξ - η⟫ = ⟪x, ξ⟫ - ⟪x, η⟫ := inner_sub_right x ξ η
    have h3 : ⟪x, ξ - η⟫ ≤ ‖x‖ * ‖ξ - η‖ := real_inner_le_norm _ _
    have h4 : ‖x‖ * ‖ξ - η‖ ≤ (C : ℝ) * ‖ξ - η‖ :=
      mul_le_mul_of_nonneg_right (hK x hx) (norm_nonneg _)
    linarith

/-- The support function of a set inside the ball of radius `C` is `C`-Lipschitz. -/
theorem lipschitzWith_supportFn {K : Set E} {C : NNReal} (hK : ∀ x ∈ K, ‖x‖ ≤ C) :
    LipschitzWith C (supportFn K) := by
  refine LipschitzWith.of_dist_le_mul fun ξ η => ?_
  have h1 := supportFn_le_add K hK ξ η
  have h2 := supportFn_le_add K hK η ξ
  rw [norm_sub_rev η ξ] at h2
  rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  constructor <;> linarith

/-- The support function of a set inside the ball of radius `C ≥ 0` is at most `C ‖ξ‖` in
absolute value. -/
theorem abs_supportFn_le {K : Set E} {C : ℝ} (hC : 0 ≤ C) (hK : ∀ x ∈ K, ‖x‖ ≤ C) (ξ : E) :
    |supportFn K ξ| ≤ C * ‖ξ‖ := by
  have hK' : ∀ x ∈ K, ‖x‖ ≤ ((Real.toNNReal C : NNReal) : ℝ) := fun x hx => by
    rw [Real.coe_toNNReal C hC]
    exact hK x hx
  have h := (lipschitzWith_supportFn hK').dist_le_mul ξ 0
  rw [supportFn_zero_right, Real.dist_eq, dist_zero_right, sub_zero,
    Real.coe_toNNReal C hC] at h
  exact h

/-- The support function of the image of a bounded nonempty set by the homothety of centre `m`
and ratio `c > 0`. -/
theorem supportFn_homothety {K : Set E} (hK : Bornology.IsBounded K) (hne : K.Nonempty) {c : ℝ}
    (hc : 0 < c) (m ξ : E) :
    supportFn ((fun x => m + c • (x - m)) '' K) ξ = c * supportFn K ξ + (1 - c) * ⟪m, ξ⟫ := by
  have hKbd : Bornology.IsBounded ((fun x => m + c • (x - m)) '' K) := by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hK
    refine isBounded_iff_forall_norm_le.2 ⟨‖m‖ + c * (R + ‖m‖), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h1 := norm_add_le m (c • (x - m))
    rw [norm_smul, Real.norm_of_nonneg hc.le] at h1
    have h2 : c * ‖x - m‖ ≤ c * (R + ‖m‖) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le x m).trans (by linarith [hR x hx])) hc.le
    show ‖m + c • (x - m)‖ ≤ ‖m‖ + c * (R + ‖m‖)
    linarith
  have hlin : ∀ x : E, ⟪m + c • (x - m), ξ⟫ = c * ⟪x, ξ⟫ + (1 - c) * ⟪m, ξ⟫ := by
    intro x
    rw [inner_add_left, real_inner_smul_left, inner_sub_left]
    ring
  refine le_antisymm ?_ ?_
  · refine supportFn_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    show ⟪m + c • (x - m), ξ⟫ ≤ c * supportFn K ξ + (1 - c) * ⟪m, ξ⟫
    rw [hlin x]
    have := mul_le_mul_of_nonneg_left (inner_le_supportFn hK hx ξ) hc.le
    linarith
  · have hle : ∀ x ∈ K, c * ⟪x, ξ⟫ + (1 - c) * ⟪m, ξ⟫ ≤
        supportFn ((fun x => m + c • (x - m)) '' K) ξ := by
      intro x hx
      rw [← hlin x]
      exact inner_le_supportFn hKbd ⟨x, hx, rfl⟩ ξ
    have hK2 : supportFn K ξ ≤
        (supportFn ((fun x => m + c • (x - m)) '' K) ξ - (1 - c) * ⟪m, ξ⟫) / c := by
      refine supportFn_le hne fun x hx => ?_
      rw [le_div_iff₀ hc]
      have := hle x hx
      linarith
    rw [le_div_iff₀ hc] at hK2
    linarith

/-- The support function of the convex hull of a bounded set with a point `p` is at most
`max (h_K ξ, ⟪p, ξ⟫)`. -/
theorem supportFn_convexHull_insert_le {K : Set E} (hK : Bornology.IsBounded K) (p ξ : E) :
    supportFn (convexHull ℝ (insert p K)) ξ ≤ max (supportFn K ξ) ⟪p, ξ⟫ := by
  have hlin : IsLinearMap ℝ (fun z : E => ⟪z, ξ⟫) :=
    ⟨fun a b => inner_add_left a b ξ, fun c a => by
      show ⟪c • a, ξ⟫ = c • ⟪a, ξ⟫
      rw [real_inner_smul_left, smul_eq_mul]⟩
  have hconv : Convex ℝ {z : E | ⟪z, ξ⟫ ≤ max (supportFn K ξ) ⟪p, ξ⟫} :=
    convex_halfSpace_le hlin _
  have hsub : insert p K ⊆ {z : E | ⟪z, ξ⟫ ≤ max (supportFn K ξ) ⟪p, ξ⟫} := by
    intro z hz
    rcases Set.mem_insert_iff.1 hz with hzp | hzK
    · show ⟪z, ξ⟫ ≤ max (supportFn K ξ) ⟪p, ξ⟫
      rw [hzp]
      exact le_max_right _ _
    · show ⟪z, ξ⟫ ≤ max (supportFn K ξ) ⟪p, ξ⟫
      exact le_max_of_le_left (inner_le_supportFn hK hzK ξ)
  have hhull : convexHull ℝ (insert p K) ⊆ {z : E | ⟪z, ξ⟫ ≤ max (supportFn K ξ) ⟪p, ξ⟫} :=
    convexHull_min hsub hconv
  exact supportFn_le ((Set.insert_nonempty p K).mono (subset_convexHull ℝ _)) fun z hz => hhull hz

end InnerProductSpace

section Gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A linear form has mean `0` under the standard Gaussian measure. -/
theorem integral_inner_stdGaussian (v : E) : ∫ ξ, ⟪v, ξ⟫ ∂(stdGaussian E) = 0 := by
  have h : ∫ ξ, ⟪v, id ξ⟫ ∂(stdGaussian E) = ⟪v, ∫ ξ, id ξ ∂(stdGaussian E)⟫ :=
    integral_inner (IsGaussian.integrable_id : Integrable id (stdGaussian E)) v
  have h2 : ∫ ξ, id ξ ∂(stdGaussian E) = 0 := integral_id_stdGaussian
  rw [h2, inner_zero_right] at h
  exact h

/-- The support function of a bounded set is integrable under the standard Gaussian measure. -/
theorem integrable_supportFn {K : Set E} (hK : Bornology.IsBounded K) :
    Integrable (supportFn K) (stdGaussian E) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hK
  have hKr : ∀ x ∈ K, ‖x‖ ≤ ((Real.toNNReal C : NNReal) : ℝ) := fun x hx =>
    (hC x hx).trans (Real.le_coe_toNNReal C)
  have hmeas : AEStronglyMeasurable (supportFn K) (stdGaussian E) :=
    (lipschitzWith_supportFn hKr).continuous.aestronglyMeasurable
  have hdom : Integrable (fun ξ : E => ((Real.toNNReal C : NNReal) : ℝ) * ‖ξ‖)
      (stdGaussian E) :=
    ((IsGaussian.integrable_id : Integrable id (stdGaussian E)).norm).const_mul _
  refine hdom.mono' hmeas (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_eq_abs]
  exact abs_supportFn_le (NNReal.coe_nonneg _) hKr ξ

/-- The Gaussian width of a bounded set is nonnegative. -/
theorem gaussianWidth_nonneg {K : Set E} (hK : Bornology.IsBounded K) :
    0 ≤ gaussianWidth K (stdGaussian E) := by
  unfold gaussianWidth
  rcases K.eq_empty_or_nonempty with rfl | ⟨o, ho⟩
  · simp only [supportFn_empty, integral_zero, le_refl]
  · have hint : Integrable (fun ξ : E => ⟪o, ξ⟫) (stdGaussian E) :=
      (IsGaussian.integrable_id : Integrable id (stdGaussian E)).const_inner o
    have hmono := integral_mono hint (integrable_supportFn hK)
      (fun ξ => inner_le_supportFn hK ho ξ)
    linarith [integral_inner_stdGaussian o]

/-- The Gaussian width is monotone in the set, the larger set bounded. -/
theorem gaussianWidth_mono {A B : Set E} (hB : Bornology.IsBounded B) (h : A ⊆ B) :
    gaussianWidth A (stdGaussian E) ≤ gaussianWidth B (stdGaussian E) := by
  unfold gaussianWidth
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp only [supportFn_empty, integral_zero]
    exact gaussianWidth_nonneg hB
  · exact integral_mono (integrable_supportFn (hB.subset h)) (integrable_supportFn hB)
      (fun ξ => supportFn_mono hB hA h ξ)

/-- A homothety of ratio `c > 0` multiplies the Gaussian width of a bounded set by `c`. -/
theorem gaussianWidth_homothety {K : Set E} (hK : Bornology.IsBounded K) {c : ℝ} (hc : 0 < c)
    (m : E) :
    gaussianWidth ((fun x => m + c • (x - m)) '' K) (stdGaussian E) =
      c * gaussianWidth K (stdGaussian E) := by
  unfold gaussianWidth
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp [supportFn_empty]
  · have hint : Integrable (fun ξ : E => ⟪m, ξ⟫) (stdGaussian E) :=
      (IsGaussian.integrable_id : Integrable id (stdGaussian E)).const_inner m
    simp only [supportFn_homothety hK hne hc m]
    rw [integral_add ((integrable_supportFn hK).const_mul c) (hint.const_mul (1 - c)),
      integral_const_mul, integral_const_mul, integral_inner_stdGaussian m]
    ring

end Gaussian

end BcoDim.Lib
