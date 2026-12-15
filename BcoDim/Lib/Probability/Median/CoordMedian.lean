/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Probability.Median.SpecCoord
import BcoDim.Lib.Probability.Median.MedianTrick
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Measure.Real

/-!
# Medians coordinate by coordinate: proofs

Each coordinate median is within `ε` of its value off an event of probability `exp (-J/8)`
(`BcoDim.Lib.measureReal_med_dev_gt_le_exp`). The vector of the `r` medians is within `ε r^{1/2}`
of `a` off the union of these events (`measureReal_sqrt_sum_med_dev_gt_le`), and along an
orthonormal family the norm of a combination is the Euclidean norm of its coefficients, which
gives the statement for `∑ᵢ medᵢ vᵢ` (`measureReal_norm_sum_med_smul_dev_gt_le`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- If every coordinate of `x` is within `ε` of zero, the Euclidean norm of `x` is at most
`ε r^{1/2}`. -/
private lemma sqrt_sum_sq_le_of_forall_abs_le (r : ℕ) (x : Fin r → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ i, |x i| ≤ ε) :
    Real.sqrt (∑ i, x i ^ 2) ≤ ε * Real.sqrt r := by
  have h1 : ∑ i, x i ^ 2 ≤ ∑ _i : Fin r, ε ^ 2 :=
    Finset.sum_le_sum fun i _ => sq_le_sq' (abs_le.mp (h i)).1 (abs_le.mp (h i)).2
  have h2 : ∑ _i : Fin r, ε ^ 2 = (r : ℝ) * ε ^ 2 := by simp
  calc Real.sqrt (∑ i, x i ^ 2) ≤ Real.sqrt ((r : ℝ) * ε ^ 2) :=
        Real.sqrt_le_sqrt (h2 ▸ h1)
    _ = Real.sqrt (r : ℝ) * ε := by
        rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq hε]
    _ = ε * Real.sqrt r := mul_comm _ _

/-- Medians coordinate by coordinate: the vector of the medians is within `ε r^{1/2}` of `a`
off an event of probability `r exp (-J/8)`. -/
theorem measureReal_sqrt_sum_med_dev_gt_le : CoordMedianSpec := by
  intro Ω _ μ _ r J Z a ε hε hZ hind hdev
  have hdim : ∀ i : Fin r, μ.real {ω | ε < |med (fun j => Z i j ω) - a i|} ≤
      Real.exp (-(J : ℝ) / 8) :=
    fun i => measureReal_med_dev_gt_le_exp Ω μ J (Z i) (a i) ε (hZ i) (hind i) (hdev i)
  have hsub : {ω | ε * Real.sqrt r < Real.sqrt (∑ i, (med (fun j => Z i j ω) - a i) ^ 2)} ⊆
      ⋃ i : Fin r, {ω | ε < |med (fun j => Z i j ω) - a i|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    by_contra hcon
    push Not at hcon
    have hle := sqrt_sum_sq_le_of_forall_abs_le r (fun i => med (fun j => Z i j ω) - a i) ε hε
      hcon
    exact absurd hω (not_lt.mpr hle)
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  refine (Finset.sum_le_sum fun i _ => hdim i).trans (le_of_eq ?_)
  simp

/-- The combination `∑ᵢ mᵢ vᵢ - ∑ᵢ aᵢ vᵢ` is the combination `∑ᵢ (mᵢ - aᵢ) vᵢ`. -/
private lemma sum_smul_sub_sum_smul {r : ℕ} {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (m a : Fin r → ℝ) (v : Fin r → E) :
    ∑ i, m i • v i - ∑ i, a i • v i = ∑ i, (m i - a i) • v i := by
  simp [sub_smul, Finset.sum_sub_distrib]

/-- For an orthonormal family, the norm of `∑ᵢ cᵢ vᵢ` is the Euclidean norm of `c`. -/
private lemma norm_sum_smul_eq_sqrt {r : ℕ} {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : Fin r → E} (hv : Orthonormal ℝ v) (c : Fin r → ℝ) :
    ‖∑ i, c i • v i‖ = Real.sqrt (∑ i, c i ^ 2) := by
  have hsq : ‖∑ i, c i • v i‖ ^ 2 = ∑ i, c i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hv.inner_sum c c Finset.univ]
    simp [sq]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Medians along an orthonormal family: `∑ᵢ medᵢ vᵢ` is within `ε r^{1/2}` of the projection
`∑ᵢ ⟪vᵢ, g⟫ vᵢ` off an event of probability `r exp (-J/8)`. -/
theorem measureReal_norm_sum_med_smul_dev_gt_le : CoordMedianOrthonormalSpec := by
  intro Ω _ μ _ E _ _ r J v Z g ε hε hv hZ hind hdev
  have key := measureReal_sqrt_sum_med_dev_gt_le Ω μ r J Z (fun i => ⟪v i, g⟫) ε hε hZ hind hdev
  have hset : {ω | ε * Real.sqrt r <
        ‖∑ i, med (fun j => Z i j ω) • v i - ∑ i, ⟪v i, g⟫ • v i‖} =
      {ω | ε * Real.sqrt r < Real.sqrt (∑ i, (med (fun j => Z i j ω) - ⟪v i, g⟫) ^ 2)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [sum_smul_sub_sum_smul, norm_sum_smul_eq_sqrt hv]
  rw [hset]
  exact key

end BcoDim.Lib
