/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Probability.Median.SpecMeanPi
public import BcoDim.Lib.Probability.Pi.Blocks
public import BcoDim.Lib.Probability.Median.Product
public import BcoDim.Lib.Probability.Median.DirectionalMoments
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# The product test on a finite product of laws

The product test applied to the group means of an `E`-valued function `f` read on the coordinates `(j, a, k)` of
`Measure.pi μ`: the mean `N⁻¹ ∑ₖ f (ω (j, a, k))` of the factor `a` of the group `j` is `g` plus a centred vector
`ξ a j`. The copies in one mean are independent, the groups read disjoint blocks of coordinates, and the two factors
of one group read disjoint coordinates, so `ProductTestSpec` applies to the `ξ 0 j`, `ξ 1 j`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- A function of the coordinate `p` of `Measure.pi μ` is in `L²` of the product when it is in `L²` of `μ p`. -/
private lemma prodPi_memLp_eval {Ξ β : Type} [MeasurableSpace Ξ] [NormedAddCommGroup β] {ι : Type} [Fintype ι]
    (μ : ι → Measure Ξ) [∀ p, IsProbabilityMeasure (μ p)] (p : ι) {F : Ξ → β} (hF : MemLp F 2 (μ p)) :
    MemLp (fun ω : ι → Ξ => F (ω p)) 2 (Measure.pi μ) := by
  have hmp := measurePreserving_eval μ p
  have hg : AEStronglyMeasurable F (Measure.map (Function.eval p) (Measure.pi μ)) := by
    rw [hmp.map_eq]
    exact hF.aestronglyMeasurable
  exact (memLp_map_measure_iff hg hmp.measurable.aemeasurable).mp (by rw [hmp.map_eq]; exact hF)

/-- The mean `N⁻¹ ∑ₖ f (ω (j, a, k))` is `g` plus the centred mean `N⁻¹ ∑ₖ (f (ω (j, a, k)) - g)`. -/
private lemma prodPi_mean_eq_add {Ξ E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {J N : ℕ}
    (hN : 0 < N) (f : Ξ → E) (g : E)
    (ω : Fin J × Fin 2 × Fin N → Ξ) (j : Fin J) (a : Fin 2) :
    (N : ℝ)⁻¹ • ∑ k, f (ω (j, a, k)) = g + (N : ℝ)⁻¹ • ∑ k, (f (ω (j, a, k)) - g) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_sub,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hN', one_smul]
  abel

/-- Two families of the same copies that agree coordinatewise have the same centred mean. -/
private lemma prodPi_block_sum_congr {Ξ E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {J N : ℕ}
    (f : Ξ → E) (g : E)
    (j : Fin J) (a : Fin 2) (ω ω' : Fin J × Fin 2 × Fin N → Ξ)
    (h : ∀ k : Fin N, ω (j, a, k) = ω' (j, a, k)) :
    (N : ℝ)⁻¹ • ∑ k, (f (ω (j, a, k)) - g) = (N : ℝ)⁻¹ • ∑ k, (f (ω' (j, a, k)) - g) := by
  simp only [h]

/-- The centred mean of one group and one factor is measurable. -/
private lemma prodPi_block_meas {Ξ E : Type} [MeasurableSpace Ξ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {J N : ℕ}
    (f : Ξ → E) (g : E) (hf : Measurable f) (j : Fin J) (a : Fin 2) :
    Measurable (fun ω : Fin J × Fin 2 × Fin N → Ξ => (N : ℝ)⁻¹ • ∑ k, (f (ω (j, a, k)) - g)) := by
  have hs : Measurable (fun ω : Fin J × Fin 2 × Fin N → Ξ => ∑ k, (f (ω (j, a, k)) - g)) :=
    Finset.measurable_sum _ fun k _ => (hf.comp (measurable_pi_apply _)).sub_const g
  exact measurable_const.smul hs

/-- The centred mean `N⁻¹ ∑ₖ (f (ω (j, a, k)) - g)` of one group and one factor is centred, in `L²`, with
directional second moments at most `c / N`: `MeanDirectionalSpec` on the independent copies of `f - g`. -/
private lemma prodPi_block_mean {Ξ E : Type} [MeasurableSpace Ξ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {J N : ℕ}
    (μ : Fin J × Fin 2 × Fin N → Measure Ξ) [∀ p, IsProbabilityMeasure (μ p)] (f : Ξ → E) (g : E) (c : ℝ)
    (hN : 0 < N) (hf : Measurable f) (hL2 : ∀ p, MemLp f 2 (μ p)) (hmean : ∀ p, ∫ x, f x ∂(μ p) = g)
    (hdir : ∀ p (u : E), ∫ x, ⟪u, f x - g⟫ ^ 2 ∂(μ p) ≤ c * ‖u‖ ^ 2) (j : Fin J) (a : Fin 2) :
    (Measure.pi μ)[fun ω : Fin J × Fin 2 × Fin N → Ξ => (N : ℝ)⁻¹ • ∑ k, (f (ω (j, a, k)) - g)] = 0 ∧
      MemLp (fun ω : Fin J × Fin 2 × Fin N → Ξ => (N : ℝ)⁻¹ • ∑ k, (f (ω (j, a, k)) - g)) 2 (Measure.pi μ) ∧
      ∀ u : E, ∫ ω : Fin J × Fin 2 × Fin N → Ξ, ⟪u, (N : ℝ)⁻¹ • ∑ k, (f (ω (j, a, k)) - g)⟫ ^ 2 ∂(Measure.pi μ)
        ≤ c / N * ‖u‖ ^ 2 := by
  have hm : ∀ k : Fin N, Measurable (fun ω : Fin J × Fin 2 × Fin N → Ξ => f (ω (j, a, k)) - g) :=
    fun k => (hf.comp (measurable_pi_apply _)).sub_const g
  have hdep : ∀ (k : Fin N) (ω ω' : Fin J × Fin 2 × Fin N → Ξ),
      (∀ q : Fin J × Fin 2 × Fin N, q.2.2 = k → ω q = ω' q) → f (ω (j, a, k)) - g = f (ω' (j, a, k)) - g := by
    intro k ω ω' h
    rw [h (j, a, k) rfl]
  have hind : iIndepFun (fun k (ω : Fin J × Fin 2 × Fin N → Ξ) => f (ω (j, a, k)) - g) (Measure.pi μ) :=
    iIndepFun_of_blocks (Fin J × Fin 2 × Fin N) Ξ μ (Fin N) (fun p => p.2.2) E
      (fun k ω => f (ω (j, a, k)) - g) hm hdep
  have hmem : ∀ k : Fin N, MemLp (fun ω : Fin J × Fin 2 × Fin N → Ξ => f (ω (j, a, k)) - g) 2 (Measure.pi μ) :=
    fun k => (prodPi_memLp_eval μ (j, a, k) (hL2 (j, a, k))).sub (memLp_const g)
  have hcent1 : ∀ p : Fin J × Fin 2 × Fin N, ∫ x, (f x - g) ∂(μ p) = 0 := by
    intro p
    rw [integral_sub ((hL2 p).integrable one_le_two) (integrable_const g), hmean p, integral_const]
    simp
  have hcent : ∀ k : Fin N, (Measure.pi μ)[fun ω : Fin J × Fin 2 × Fin N → Ξ => f (ω (j, a, k)) - g] = 0 := by
    intro k
    exact (integral_comp_eval (μ := μ) (i := (j, a, k)) (f := fun x => f x - g)
      ((hL2 (j, a, k)).sub (memLp_const g)).aestronglyMeasurable).trans (hcent1 (j, a, k))
  have hsec : ∀ (k : Fin N) (u : E),
      ∫ ω : Fin J × Fin 2 × Fin N → Ξ, ⟪u, f (ω (j, a, k)) - g⟫ ^ 2 ∂(Measure.pi μ) ≤ c * ‖u‖ ^ 2 := by
    intro k u
    have hI : Integrable (fun x => ⟪u, f x - g⟫ ^ 2) (μ (j, a, k)) :=
      (((hL2 (j, a, k)).sub (memLp_const g)).const_inner u).integrable_sq
    exact (integral_comp_eval (μ := μ) (i := (j, a, k)) (f := fun x => ⟪u, f x - g⟫ ^ 2)
      hI.aestronglyMeasurable).trans_le (hdir (j, a, k) u)
  obtain ⟨h1, h2, h3⟩ := integral_sq_inner_mean_le (Fin J × Fin 2 × Fin N → Ξ) (Measure.pi μ) E N
    (fun k ω => f (ω (j, a, k)) - g) c hN hm hind hmem hcent hsec
  exact ⟨h1, h2, h3⟩

/-- The product test on a finite product of laws: the median of the `J` inner products of the two group means of
`f` (of mean `g`, with directional second moments at most `c`) is within `2 (2 (c/N) ‖g‖² + (c/N)(n c/N))^{1/2}`
of `‖g‖²` off an event of probability `exp (-J/8)`. -/
theorem measureReal_med_inner_mean_pi_dev_gt_le_exp : ProductTestPiSpec := by
  intro Ξ _ E _ _ _ _ _ J N n μ _ f g c hN hc hfin hn1 hf hL2 hmean hdir
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs : 0 < c / (N : ℝ) := div_pos hc hNr
  have ht : 0 < (n : ℝ) * c / N := div_pos (mul_pos hnr hc) hNr
  have hcent : ∀ (a : Fin 2) (j : Fin J),
      (Measure.pi μ)[fun ω : Fin J × Fin 2 × Fin N → Ξ => (N : ℝ)⁻¹ • ∑ k, (f (ω (j, a, k)) - g)] = 0 :=
    fun a j => (prodPi_block_mean μ f g c hN hf hL2 hmean hdir j a).1
  have hL : ∀ (a : Fin 2) (j : Fin J),
      MemLp (fun ω : Fin J × Fin 2 × Fin N → Ξ => (N : ℝ)⁻¹ • ∑ k, (f (ω (j, a, k)) - g)) 2 (Measure.pi μ) :=
    fun a j => (prodPi_block_mean μ f g c hN hf hL2 hmean hdir j a).2.1
  have hdirA : ∀ (a : Fin 2) (j : Fin J) (u : E),
      ∫ ω : Fin J × Fin 2 × Fin N → Ξ, ⟪u, (N : ℝ)⁻¹ • ∑ k, (f (ω (j, a, k)) - g)⟫ ^ 2 ∂(Measure.pi μ)
        ≤ c / N * ‖u‖ ^ 2 :=
    fun a j u => (prodPi_block_mean μ f g c hN hf hL2 hmean hdir j a).2.2 u
  have htr : ∀ (a : Fin 2) (j : Fin J),
      ∫ ω : Fin J × Fin 2 × Fin N → Ξ, ‖(N : ℝ)⁻¹ • ∑ k, (f (ω (j, a, k)) - g)‖ ^ 2 ∂(Measure.pi μ)
        ≤ (n : ℝ) * c / N := by
    intro a j
    have h := integral_norm_sq_le_finrank_mul (Fin J × Fin 2 × Fin N → Ξ) (Measure.pi μ) E _ (c / N) (hL a j)
      (hdirA a j)
    rw [hfin] at h
    exact h.trans_eq (by ring)
  -- the two factors of one group read disjoint coordinates
  have hsplit : ∀ j : Fin J,
      IndepFun (fun ω : Fin J × Fin 2 × Fin N → Ξ => (N : ℝ)⁻¹ • ∑ k, (f (ω (j, 0, k)) - g))
        (fun ω : Fin J × Fin 2 × Fin N → Ξ => (N : ℝ)⁻¹ • ∑ k, (f (ω (j, 1, k)) - g)) (Measure.pi μ) := by
    intro j
    have hi : iIndepFun (fun (q : Fin J × Fin 2) (ω : Fin J × Fin 2 × Fin N → Ξ) =>
        (N : ℝ)⁻¹ • ∑ k, (f (ω (q.1, q.2, k)) - g)) (Measure.pi μ) :=
      iIndepFun_of_blocks (Fin J × Fin 2 × Fin N) Ξ μ (Fin J × Fin 2) (fun p => (p.1, p.2.1)) E
        (fun q ω => (N : ℝ)⁻¹ • ∑ k, (f (ω (q.1, q.2, k)) - g))
        (fun q => prodPi_block_meas f g hf q.1 q.2)
        (fun q ω ω' h => prodPi_block_sum_congr f g q.1 q.2 ω ω' (fun k => h (q.1, q.2, k) rfl))
    exact hi.indepFun (show ((j, 0) : Fin J × Fin 2) ≠ (j, 1) by simp)
  -- the groups read disjoint blocks of coordinates
  have hpdep : ∀ (j : Fin J) (ω ω' : Fin J × Fin 2 × Fin N → Ξ),
      (∀ q : Fin J × Fin 2 × Fin N, q.1 = j → ω q = ω' q) →
        ((N : ℝ)⁻¹ • ∑ k, (f (ω (j, 0, k)) - g), (N : ℝ)⁻¹ • ∑ k, (f (ω (j, 1, k)) - g)) =
          ((N : ℝ)⁻¹ • ∑ k, (f (ω' (j, 0, k)) - g), (N : ℝ)⁻¹ • ∑ k, (f (ω' (j, 1, k)) - g)) := by
    intro j ω ω' h
    rw [prodPi_block_sum_congr f g j 0 ω ω' (fun k => h (j, 0, k) rfl),
      prodPi_block_sum_congr f g j 1 ω ω' (fun k => h (j, 1, k) rfl)]
  have hpair : iIndepFun (fun (j : Fin J) (ω : Fin J × Fin 2 × Fin N → Ξ) =>
      ((N : ℝ)⁻¹ • ∑ k, (f (ω (j, 0, k)) - g), (N : ℝ)⁻¹ • ∑ k, (f (ω (j, 1, k)) - g))) (Measure.pi μ) :=
    iIndepFun_of_blocks (Fin J × Fin 2 × Fin N) Ξ μ (Fin J) Prod.fst (E × E)
      (fun (j : Fin J) (ω : Fin J × Fin 2 × Fin N → Ξ) =>
        ((N : ℝ)⁻¹ • ∑ k, (f (ω (j, 0, k)) - g), (N : ℝ)⁻¹ • ∑ k, (f (ω (j, 1, k)) - g)))
      (fun j => (prodPi_block_meas f g hf j 0).prodMk (prodPi_block_meas f g hf j 1)) hpdep
  have H := measureReal_med_inner_dev_gt_le_exp (Fin J × Fin 2 × Fin N → Ξ) (Measure.pi μ) E J
    (fun (j : Fin J) (ω : Fin J × Fin 2 × Fin N → Ξ) => (N : ℝ)⁻¹ • ∑ k, (f (ω (j, 0, k)) - g))
    (fun (j : Fin J) (ω : Fin J × Fin 2 × Fin N → Ξ) => (N : ℝ)⁻¹ • ∑ k, (f (ω (j, 1, k)) - g))
    g (c / N) ((n : ℝ) * c / N) hs ht
    (fun j => prodPi_block_meas f g hf j 0) (fun j => prodPi_block_meas f g hf j 1) hpair hsplit
    (fun j => hL 0 j) (fun j => hL 1 j) (fun j => hcent 0 j) (fun j => hcent 1 j)
    (fun j u => hdirA 0 j u) (fun j u => hdirA 1 j u) (fun j => htr 0 j)
  have hset : ∀ (ω : Fin J × Fin 2 × Fin N → Ξ) (j : Fin J),
      ⟪(N : ℝ)⁻¹ • ∑ k, f (ω (j, 0, k)), (N : ℝ)⁻¹ • ∑ k, f (ω (j, 1, k))⟫ =
        ⟪g + (N : ℝ)⁻¹ • ∑ k, (f (ω (j, 0, k)) - g), g + (N : ℝ)⁻¹ • ∑ k, (f (ω (j, 1, k)) - g)⟫ := by
    intro ω j
    rw [prodPi_mean_eq_add hN f g ω j 0, prodPi_mean_eq_add hN f g ω j 1]
  simp only [hset]
  exact H

end BcoDim.Lib
