/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Probability.Median.SpecProduct
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Directional second moments: proofs

The mean of `N` independent centred vectors with directional second moments at most `c` is
centred and square integrable, with directional second moments at most `c / N`
(`integral_sq_inner_mean_le`), by the variance of a sum of pairwise independent variables. The
mean square norm of a vector is the sum of its squared coordinates in an orthonormal basis, each
bounded by the directional second moment, so it is at most `dim E` times the bound
(`integral_norm_sq_le_finrank_mul`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- The projection of a centred square integrable vector on a fixed direction is centred. -/
private lemma integral_inner_eq_zero {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (u : E) {f : Ω → E} (hf : MemLp f 2 μ) (hmean : μ[f] = 0) :
    μ[fun ω => ⟪u, f ω⟫] = 0 := by
  rw [integral_inner (hf.integrable one_le_two) u, hmean, inner_zero_right]

/-- The second moment of a sum of pairwise independent, centred, square integrable real
variables is the sum of their second moments. -/
private lemma integral_sq_sum_eq {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (Y : Fin N → Ω → ℝ) (hY : ∀ i, MemLp (Y i) 2 μ)
    (hind : ∀ i j, i ≠ j → IndepFun (Y i) (Y j) μ) (hmean : ∀ i, μ[Y i] = 0) :
    ∫ ω, (∑ i, Y i ω) ^ 2 ∂μ = ∑ i, ∫ ω, Y i ω ^ 2 ∂μ := by
  have hsum_mean : μ[fun ω => ∑ i, Y i ω] = 0 := by
    rw [integral_finsetSum _ (fun i _ => (hY i).integrable one_le_two)]
    simp [hmean]
  have hsum_mem : MemLp (fun ω => ∑ i, Y i ω) 2 μ := memLp_finsetSum _ (fun i _ => hY i)
  have hvar : variance (∑ i, Y i) μ = ∑ i, variance (Y i) μ := by
    refine IndepFun.variance_sum (fun i _ => hY i) ?_
    intro i _ j _ hij
    exact hind i j hij
  have hfun : (∑ i, Y i) = fun ω => ∑ i, Y i ω := by
    funext ω
    simp [Finset.sum_apply]
  have hS : variance (fun ω => ∑ i, Y i ω) μ = ∫ ω, (∑ i, Y i ω) ^ 2 ∂μ :=
    variance_of_integral_eq_zero hsum_mem.aestronglyMeasurable.aemeasurable hsum_mean
  rw [← hS, ← hfun, hvar]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact variance_of_integral_eq_zero (hY i).aestronglyMeasurable.aemeasurable (hmean i)

/-- The mean of `N` independent centred vectors, each with directional second moments at most
`c`, is centred, square integrable, with directional second moments at most `c / N`. -/
theorem integral_sq_inner_mean_le : MeanDirectionalSpec := by
  intro Ω _ μ _ E _ _ _ _ _ N η c hN hmeas hind hmem hmean hdir
  have hmeanS : μ[fun ω => (N : ℝ)⁻¹ • ∑ i, η i ω] = 0 := by
    rw [integral_smul, integral_finsetSum _ (fun i _ => (hmem i).integrable one_le_two)]
    simp [hmean]
  have hmemS : MemLp (fun ω => (N : ℝ)⁻¹ • ∑ i, η i ω) 2 μ :=
    (memLp_finsetSum _ (fun i _ => hmem i)).const_smul _
  refine ⟨hmeanS, hmemS, fun u => ?_⟩
  have hpt : ∀ ω, ⟪u, (N : ℝ)⁻¹ • ∑ i, η i ω⟫ ^ 2 = ((N : ℝ)⁻¹) ^ 2 * (∑ i, ⟪u, η i ω⟫) ^ 2 := by
    intro ω
    rw [inner_smul_right, inner_sum, mul_pow]
  have hY : ∀ i, MemLp (fun ω => ⟪u, η i ω⟫) 2 μ := fun i => (hmem i).const_inner u
  have hYmean : ∀ i, μ[fun ω => ⟪u, η i ω⟫] = 0 := fun i =>
    integral_inner_eq_zero u (hmem i) (hmean i)
  have hu : Measurable (fun x : E => ⟪u, x⟫) := by fun_prop
  have hYind : ∀ i j, i ≠ j → IndepFun (fun ω => ⟪u, η i ω⟫) (fun ω => ⟪u, η j ω⟫) μ := by
    intro i j hij
    exact (hind.indepFun hij).comp hu hu
  have hsq : ∫ ω, (∑ i, ⟪u, η i ω⟫) ^ 2 ∂μ = ∑ i, ∫ ω, ⟪u, η i ω⟫ ^ 2 ∂μ :=
    integral_sq_sum_eq (fun i ω => ⟪u, η i ω⟫) hY hYind hYmean
  have hsum : ∑ i, ∫ ω, ⟪u, η i ω⟫ ^ 2 ∂μ ≤ (N : ℝ) * (c * ‖u‖ ^ 2) := by
    calc ∑ i, ∫ ω, ⟪u, η i ω⟫ ^ 2 ∂μ ≤ ∑ _i : Fin N, c * ‖u‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => hdir i u
      _ = (N : ℝ) * (c * ‖u‖ ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [hpt]
  rw [integral_const_mul, hsq]
  calc ((N : ℝ)⁻¹) ^ 2 * ∑ i, ∫ ω, ⟪u, η i ω⟫ ^ 2 ∂μ
      ≤ ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) * (c * ‖u‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = c / N * ‖u‖ ^ 2 := by
        field_simp

/-- The square of the norm of a vector is the sum of its squared coordinates in an orthonormal
basis, so directional second moments at most `s` give a mean square norm at most
`(card ι) s`. -/
private lemma integral_norm_sq_le_card_mul {Ω E ι : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (ξ : Ω → E) (hξ : MemLp ξ 2 μ) (s : ℝ)
    (hs : ∀ u : E, ∫ ω, ⟪u, ξ ω⟫ ^ 2 ∂μ ≤ s * ‖u‖ ^ 2) :
    ∫ ω, ‖ξ ω‖ ^ 2 ∂μ ≤ (Fintype.card ι : ℝ) * s := by
  have hint : ∀ k : ι, Integrable (fun ω => ⟪b k, ξ ω⟫ ^ 2) μ := fun k =>
    (hξ.const_inner (b k)).integrable_sq
  have hk : ∀ k : ι, ∫ ω, ⟪b k, ξ ω⟫ ^ 2 ∂μ ≤ s := fun k => by
    have h1 : ‖b k‖ = 1 := b.orthonormal.norm_eq_one k
    have h2 := hs (b k)
    rwa [h1, one_pow, mul_one] at h2
  calc ∫ ω, ‖ξ ω‖ ^ 2 ∂μ = ∫ ω, ∑ k, ⟪b k, ξ ω⟫ ^ 2 ∂μ := by
        simp only [OrthonormalBasis.sum_sq_inner_right]
    _ = ∑ k, ∫ ω, ⟪b k, ξ ω⟫ ^ 2 ∂μ := integral_finsetSum _ (fun k _ => hint k)
    _ ≤ ∑ _k : ι, s := Finset.sum_le_sum fun k _ => hk k
    _ = (Fintype.card ι : ℝ) * s := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Directional second moments at most `s` bound the mean square norm by `(dim E) s`. -/
theorem integral_norm_sq_le_finrank_mul : TraceMomentSpec := by
  intro Ω _ μ _ E _ _ _ _ _ ξ s hξ hdir
  have h := integral_norm_sq_le_card_mul (stdOrthonormalBasis ℝ E) ξ hξ s hdir
  rwa [Fintype.card_fin] at h

end BcoDim.Lib
