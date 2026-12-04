/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.N3.Class
public import Mathlib.Probability.Independence.Integration

@[expose] public section

/-!
# The noise sequence of the class N3: moments and tails of weighted sums

For `N ∈ noiseN3` the coordinates of the noise sequence are independent (`iIndepFun_noiseOf`), centred, of second
moment at most `1` and `1`-subgaussian. For finitely many rounds `s` and weights `a`:

* `integral_noiseOf_wsum`: `Σ_{t ∈ s} a t z t` has mean `0`;
* `integral_noiseOf_wsum_sq_le`: its second moment is at most `Σ_{t ∈ s} (a t)²` (an equality for Gaussian noise,
  NoiseMoments.lean); `integral_noiseOf_pair_sq_le`: a difference of two rounds has second moment at most `2`;
* `noiseOf_wsum_ge`, `noiseOf_wsum_abs`: Hoeffding's bound `exp (- r² / (2 Σ (a t)²))`, the same as for Gaussian noise
  (Screen.lean), since it uses only the moment generating function bound.
-/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace BcoDim.Lib.Bandit

variable {N : NoiseSeq}

/-- A weighted coordinate of the noise sequence is subgaussian. -/
lemma hasSubgaussianMGF_noiseOf_coord (hN : N ∈ noiseN3) (t : ℕ) (a : ℝ) :
    HasSubgaussianMGF (fun z : ℕ → ℝ => a * z t) (⟨a ^ 2, sq_nonneg a⟩ * 1) (noiseOf N) := by
  have h : HasSubgaussianMGF (fun x : ℝ => a * id x) (⟨a ^ 2, sq_nonneg a⟩ * 1)
      ((noiseOf N).map fun z : ℕ → ℝ => z t) := by
    rw [noiseOf_map_eval]
    exact (hN t).const_mul a
  exact HasSubgaussianMGF.of_map (measurable_pi_apply t).aemeasurable h

lemma memLp_noiseOf_coord (hN : N ∈ noiseN3) (t : ℕ) {p : ENNReal} (hp : p ≠ ⊤) :
    MemLp (fun z : ℕ → ℝ => z t) p (noiseOf N) := by
  have h : MemLp id p ((noiseOf N).map fun z : ℕ → ℝ => z t) := by
    rw [noiseOf_map_eval]
    have := (hN t).memLp p.toNNReal
    rwa [ENNReal.coe_toNNReal hp] at this
  exact (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply t).aemeasurable).1 h

lemma integrable_noiseOf_coord (hN : N ∈ noiseN3) (t : ℕ) : Integrable (fun z : ℕ → ℝ => z t) (noiseOf N) :=
  (memLp_noiseOf_coord hN t ENNReal.one_ne_top).integrable le_rfl

lemma integral_noiseOf_coord (hN : N ∈ noiseN3) (t : ℕ) : ∫ z, z t ∂noiseOf N = 0 := by
  have h := integral_map (μ := noiseOf N) (measurable_pi_apply t).aemeasurable
    (aestronglyMeasurable_id (μ := (noiseOf N).map fun z : ℕ → ℝ => z t))
  simp only [id] at h
  rw [← h, noiseOf_map_eval]
  exact integral_id_of_mem (hN t)

lemma integral_noiseOf_coord_sq_le (hN : N ∈ noiseN3) (t : ℕ) : ∫ z, z t * z t ∂noiseOf N ≤ 1 := by
  have h := integral_map (μ := noiseOf N) (measurable_pi_apply t).aemeasurable
    ((continuous_pow 2).aestronglyMeasurable (μ := (noiseOf N).map fun z : ℕ → ℝ => z t))
  rw [noiseOf_map_eval] at h
  calc ∫ z, z t * z t ∂noiseOf N = ∫ z, z t ^ 2 ∂noiseOf N :=
        integral_congr_ae (Filter.Eventually.of_forall fun z => by simp only; ring)
    _ = ∫ x, x ^ 2 ∂(N t : Measure ℝ) := h.symm
    _ ≤ 1 := integral_sq_le_one_of_mem (hN t)

lemma integrable_noiseOf_coord_mul (hN : N ∈ noiseN3) (t u : ℕ) :
    Integrable (fun z : ℕ → ℝ => z t * z u) (noiseOf N) :=
  (memLp_noiseOf_coord hN t (p := 2) ENNReal.ofNat_ne_top).integrable_mul
    (memLp_noiseOf_coord hN u (p := 2) ENNReal.ofNat_ne_top)

lemma integral_noiseOf_coord_mul (hN : N ∈ noiseN3) {t u : ℕ} (htu : t ≠ u) :
    ∫ z, z t * z u ∂noiseOf N = 0 := by
  have hind : iIndepFun (fun t (z : ℕ → ℝ) => z t) (noiseOf N) :=
    iIndepFun_noiseOf N (Y := fun _ x => x) fun _ => measurable_id
  rw [(hind.indepFun htu).integral_fun_mul_eq_mul_integral
    (measurable_pi_apply t).aestronglyMeasurable (measurable_pi_apply u).aestronglyMeasurable]
  show (∫ z, z t ∂noiseOf N) * ∫ z, z u ∂noiseOf N = 0
  rw [integral_noiseOf_coord hN, zero_mul]

section WSum

variable (s : Finset ℕ) (a : ℕ → ℝ)

lemma integrable_noiseOf_wsum (hN : N ∈ noiseN3) :
    Integrable (fun z : ℕ → ℝ => ∑ t ∈ s, a t * z t) (noiseOf N) :=
  integrable_finsetSum _ fun t _ => (integrable_noiseOf_coord hN t).const_mul (a t)

lemma integral_noiseOf_wsum (hN : N ∈ noiseN3) : ∫ z, ∑ t ∈ s, a t * z t ∂noiseOf N = 0 := by
  rw [integral_finsetSum _ fun t _ => (integrable_noiseOf_coord hN t).const_mul (a t)]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [integral_const_mul, integral_noiseOf_coord hN, mul_zero]

lemma wsum_sq_expand (z : ℕ → ℝ) :
    (∑ t ∈ s, a t * z t) ^ 2 = ∑ t ∈ s, ∑ u ∈ s, a t * a u * (z t * z u) := by
  rw [sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => by ring

lemma integrable_noiseOf_wsum_sq (hN : N ∈ noiseN3) :
    Integrable (fun z : ℕ → ℝ => (∑ t ∈ s, a t * z t) ^ 2) (noiseOf N) := by
  simp_rw [wsum_sq_expand s a]
  exact integrable_finsetSum _ fun t _ => integrable_finsetSum _ fun u _ =>
    (integrable_noiseOf_coord_mul hN t u).const_mul _

/-- The second moment of a weighted sum of the noise is at most the sum of the squared weights. -/
lemma integral_noiseOf_wsum_sq_le (hN : N ∈ noiseN3) :
    ∫ z, (∑ t ∈ s, a t * z t) ^ 2 ∂noiseOf N ≤ ∑ t ∈ s, a t ^ 2 := by
  simp_rw [wsum_sq_expand s a]
  rw [integral_finsetSum _ fun t _ => integrable_finsetSum _ fun u _ =>
    (integrable_noiseOf_coord_mul hN t u).const_mul _]
  calc ∑ t ∈ s, ∫ z, ∑ u ∈ s, a t * a u * (z t * z u) ∂noiseOf N
      = ∑ t ∈ s, a t ^ 2 * ∫ z, z t * z t ∂noiseOf N := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [integral_finsetSum _ fun u _ => (integrable_noiseOf_coord_mul hN t u).const_mul _]
        simp_rw [integral_const_mul]
        rw [Finset.sum_eq_single t (fun u _ hut => by rw [integral_noiseOf_coord_mul hN (Ne.symm hut), mul_zero])
          (fun h => absurd ht h), sq]
    _ ≤ ∑ t ∈ s, a t ^ 2 * 1 :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (integral_noiseOf_coord_sq_le hN t) (sq_nonneg _)
    _ = ∑ t ∈ s, a t ^ 2 := by simp only [mul_one]

end WSum

/-- The difference of the noises of two rounds has second moment at most `2`. -/
lemma integral_noiseOf_pair_sq_le (hN : N ∈ noiseN3) {t u : ℕ} (htu : t ≠ u) :
    ∫ z, (z t - z u) ^ 2 ∂noiseOf N ≤ 2 := by
  have h := integral_noiseOf_wsum_sq_le {t, u} (fun v => if v = t then 1 else -1) hN
  have h1 : ∀ z : ℕ → ℝ, (∑ v ∈ ({t, u} : Finset ℕ), (if v = t then (1 : ℝ) else -1) * z v) = z t - z u := by
    intro z
    rw [Finset.sum_pair htu]
    simp [Ne.symm htu, sub_eq_add_neg]
  have h2 : (∑ v ∈ ({t, u} : Finset ℕ), (if v = t then (1 : ℝ) else -1) ^ 2) = 2 := by
    norm_num [Finset.sum_pair htu, Ne.symm htu]
  simp_rw [h1, h2] at h
  exact h

/-! ### Tails -/

/-- Hoeffding's bound for a weighted sum of the noise over finitely many rounds. -/
lemma noiseOf_wsum_ge (hN : N ∈ noiseN3) (s : Finset ℕ) (a : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    noiseOf N {z | r ≤ ∑ t ∈ s, a t * z t} ≤ ENNReal.ofReal (exp (-r ^ 2 / (2 * ∑ t ∈ s, a t ^ 2))) := by
  have hind : iIndepFun (fun t (z : ℕ → ℝ) => a t * z t) (noiseOf N) :=
    iIndepFun_noiseOf N (Y := fun t x => a t * x) fun t => measurable_const.mul measurable_id
  have hsub : ∀ t ∈ s, HasSubgaussianMGF (fun z : ℕ → ℝ => a t * z t) (⟨a t ^ 2, sq_nonneg _⟩ * 1) (noiseOf N) :=
    fun t _ => hasSubgaussianMGF_noiseOf_coord hN t (a t)
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsub hr
  have hc : ((∑ t ∈ s, (⟨a t ^ 2, sq_nonneg _⟩ * 1 : ℝ≥0) : ℝ≥0) : ℝ) = ∑ t ∈ s, a t ^ 2 := by
    rw [NNReal.coe_sum]
    exact Finset.sum_congr rfl fun t _ => by change a t ^ 2 * 1 = a t ^ 2; rw [mul_one]
  rw [← ENNReal.ofReal_toReal (measure_ne_top (noiseOf N) _)]
  refine ENNReal.ofReal_le_ofReal (h.trans (le_of_eq ?_))
  rw [hc]

/-- The two-sided form. -/
lemma noiseOf_wsum_abs (hN : N ∈ noiseN3) (s : Finset ℕ) (a : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    noiseOf N {z | r ≤ |∑ t ∈ s, a t * z t|} ≤
      2 * ENNReal.ofReal (exp (-r ^ 2 / (2 * ∑ t ∈ s, a t ^ 2))) := by
  have hneg := noiseOf_wsum_ge hN s (fun t => -a t) hr
  simp only [neg_sq] at hneg
  calc noiseOf N {z | r ≤ |∑ t ∈ s, a t * z t|}
      ≤ noiseOf N ({z | r ≤ ∑ t ∈ s, a t * z t} ∪ {z | r ≤ ∑ t ∈ s, -a t * z t}) := by
        refine measure_mono fun z hz => ?_
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hz ⊢
        rcases le_abs.1 hz with h | h
        · exact Or.inl h
        · right
          simp only [neg_mul, Finset.sum_neg_distrib]
          exact h
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := by rw [two_mul]; exact add_le_add (noiseOf_wsum_ge hN s a hr) hneg

end BcoDim.Lib.Bandit
