/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Field.Class
public import BcoDim.Lib.Bandit.N3.Class
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.ProductMeasure

@[expose] public section

/-!
# Moments and tails of the noise of a centred random oracle at fixed queries

The field port of N3/Moments.lean. For `h : O.Centred φ c` and points `x : ℕ → X` fixed in advance, the noise of
round `t` under the law of the parameter sequence `O.seqLaw` is `θ ↦ O.ev (θ t) (x t) - φ (x t)`. Its moments and
tails are those of the noise sequence of N3, with the proxy `c` in place of `1`:

* `integral_seqLaw_noise`: mean zero;
* `integral_seqLaw_noise_sq_le`: second moment at most `c`;
* `integral_seqLaw_noise_mul`: for distinct rounds the product of the noises has mean zero;
* `integral_seqLaw_wsum`, `integral_seqLaw_wsum_sq_le`: a weighted sum over finitely many rounds has mean zero and
  second moment at most `c Σ (a t)²`;
* `seqLaw_wsum_ge`, `seqLaw_wsum_abs`: Hoeffding's bound `exp (-r² / (2 c Σ (a t)²))` and its two-sided form.

The rounds are independent under `O.seqLaw` (`iIndepFun_seqLaw_noise`), and the parameter of each round has law
`O.P` (`map_seqLaw_eval`).
-/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace BcoDim.Lib.Bandit

namespace ROracle

variable {X : Type} [MeasurableSpace X]

/-! ### Measurability and the law of one round -/

/-- The observation at a fixed point is a measurable function of the parameter. -/
lemma measurable_ev_fixed (O : ROracle X) (x : X) : Measurable fun θ : O.Θ => O.ev θ x :=
  O.measurable_ev.comp (measurable_id.prodMk measurable_const)

/-- The centred observation at a fixed point is a measurable function of the parameter. -/
lemma measurable_noise_fixed (O : ROracle X) (φ : X → ℝ) (x : X) :
    Measurable fun θ : O.Θ => O.ev θ x - φ x :=
  (measurable_ev_fixed O x).sub measurable_const

/-- The noise of round `t` at the query `x t`, as a function of the parameter sequence. -/
lemma measurable_seqLaw_noise (O : ROracle X) (φ : X → ℝ) (x : ℕ → X) (t : ℕ) :
    Measurable fun θ : ℕ → O.Θ => O.ev (θ t) (x t) - φ (x t) :=
  (measurable_noise_fixed O φ (x t)).comp (measurable_pi_apply t)

/-- Under `O.seqLaw`, the parameter of round `t` has law `O.P`. -/
lemma map_seqLaw_eval (O : ROracle X) (t : ℕ) : O.seqLaw.map (fun θ : ℕ → O.Θ => θ t) = O.P :=
  Measure.infinitePi_map_eval (fun _ : ℕ => O.P) t

/-- The rounds are independent under `O.seqLaw`. -/
lemma iIndepFun_seqLaw_noise (O : ROracle X) (φ : X → ℝ) (x : ℕ → X) :
    iIndepFun (fun t (θ : ℕ → O.Θ) => O.ev (θ t) (x t) - φ (x t)) O.seqLaw :=
  iIndepFun_infinitePi (P := fun _ : ℕ => O.P) (X := fun t (p : O.Θ) => O.ev p (x t) - φ (x t))
    fun t => measurable_noise_fixed O φ (x t)

/-- The rounds are independent under `O.seqLaw`, each scaled by its own weight `a t`. -/
lemma iIndepFun_seqLaw_wnoise (O : ROracle X) (φ : X → ℝ) (x : ℕ → X) (a : ℕ → ℝ) :
    iIndepFun (fun t (θ : ℕ → O.Θ) => a t * (O.ev (θ t) (x t) - φ (x t))) O.seqLaw :=
  iIndepFun_infinitePi (P := fun _ : ℕ => O.P) (X := fun t (p : O.Θ) => a t * (O.ev p (x t) - φ (x t)))
    fun t => (measurable_noise_fixed O φ (x t)).const_mul (a t)

/-! ### One round -/

/-- The noise of round `t` is `c`-subgaussian under `O.seqLaw`. -/
lemma hasSubgaussianMGF_seqLaw_noise {O : ROracle X} {φ : X → ℝ} {c : NNReal} (h : O.Centred φ c)
    (x : ℕ → X) (t : ℕ) :
    HasSubgaussianMGF (fun θ : ℕ → O.Θ => O.ev (θ t) (x t) - φ (x t)) c O.seqLaw := by
  have h1 : HasSubgaussianMGF (fun p : O.Θ => O.ev p (x t) - φ (x t)) c
      (O.seqLaw.map fun θ : ℕ → O.Θ => θ t) := by
    rw [map_seqLaw_eval O t]
    exact h.subG (x t)
  exact HasSubgaussianMGF.of_map (μ := O.seqLaw) (Y := fun θ : ℕ → O.Θ => θ t)
    (measurable_pi_apply t).aemeasurable h1

lemma memLp_seqLaw_noise {O : ROracle X} {φ : X → ℝ} {c : NNReal} (h : O.Centred φ c) (x : ℕ → X) (t : ℕ)
    {p : ENNReal} (hp : p ≠ ⊤) :
    MemLp (fun θ : ℕ → O.Θ => O.ev (θ t) (x t) - φ (x t)) p O.seqLaw := by
  have := (hasSubgaussianMGF_seqLaw_noise h x t).memLp p.toNNReal
  rwa [ENNReal.coe_toNNReal hp] at this

lemma integrable_seqLaw_noise {O : ROracle X} {φ : X → ℝ} {c : NNReal} (h : O.Centred φ c) (x : ℕ → X) (t : ℕ) :
    Integrable (fun θ : ℕ → O.Θ => O.ev (θ t) (x t) - φ (x t)) O.seqLaw :=
  (memLp_seqLaw_noise h x t ENNReal.one_ne_top).integrable le_rfl

/-- The centred observation at a fixed point has mean zero under the law `O.P`. -/
lemma integral_noise_P {O : ROracle X} {φ : X → ℝ} {c : NNReal} (h : O.Centred φ c) (x : X) :
    ∫ p, (O.ev p x - φ x) ∂O.P = 0 := by
  rw [integral_sub (h.integrable x) (integrable_const _), h.mean x]
  simp

/-- The noise of round `t` has mean zero under `O.seqLaw`. -/
lemma integral_seqLaw_noise {O : ROracle X} {φ : X → ℝ} {c : NNReal} (h : O.Centred φ c) (x : ℕ → X) (t : ℕ) :
    ∫ θ : ℕ → O.Θ, (O.ev (θ t) (x t) - φ (x t)) ∂O.seqLaw = 0 := by
  have h1 : ∫ θ : ℕ → O.Θ, (O.ev (θ t) (x t) - φ (x t)) ∂O.seqLaw
      = ∫ p, (O.ev p (x t) - φ (x t)) ∂(O.seqLaw.map fun θ : ℕ → O.Θ => θ t) :=
    (integral_map (μ := O.seqLaw) (measurable_pi_apply t).aemeasurable
      (measurable_noise_fixed O φ (x t)).aestronglyMeasurable).symm
  rw [h1, map_seqLaw_eval O t]
  exact integral_noise_P h (x t)

/-- The second moment of the noise of round `t` is at most `c`. -/
lemma integral_seqLaw_noise_sq_le {O : ROracle X} {φ : X → ℝ} {c : NNReal} (h : O.Centred φ c) (x : ℕ → X)
    (t : ℕ) :
    ∫ θ : ℕ → O.Θ, (O.ev (θ t) (x t) - φ (x t)) ^ 2 ∂O.seqLaw ≤ (c : ℝ) :=
  BcoDim.Lib.Bandit.subG_integral_sq_le (hasSubgaussianMGF_seqLaw_noise h x t)

/-! ### Two rounds -/

/-- The product of the noises of two rounds is integrable. -/
lemma integrable_seqLaw_noise_mul {O : ROracle X} {φ : X → ℝ} {c : NNReal} (h : O.Centred φ c) (x : ℕ → X)
    (t u : ℕ) :
    Integrable (fun θ : ℕ → O.Θ => (O.ev (θ t) (x t) - φ (x t)) * (O.ev (θ u) (x u) - φ (x u))) O.seqLaw :=
  (memLp_seqLaw_noise h x t (p := 2) ENNReal.ofNat_ne_top).integrable_mul
    (memLp_seqLaw_noise h x u (p := 2) ENNReal.ofNat_ne_top)

/-- The noises of two distinct rounds are uncorrelated: the mean of their product is zero. -/
lemma integral_seqLaw_noise_mul {O : ROracle X} {φ : X → ℝ} {c : NNReal} (h : O.Centred φ c) (x : ℕ → X)
    {t u : ℕ} (htu : t ≠ u) :
    ∫ θ : ℕ → O.Θ, (O.ev (θ t) (x t) - φ (x t)) * (O.ev (θ u) (x u) - φ (x u)) ∂O.seqLaw = 0 := by
  have key : IndepFun (fun θ : ℕ → O.Θ => O.ev (θ t) (x t) - φ (x t))
      (fun θ : ℕ → O.Θ => O.ev (θ u) (x u) - φ (x u)) O.seqLaw :=
    (iIndepFun_seqLaw_noise O φ x).indepFun htu
  rw [key.integral_fun_mul_eq_mul_integral (measurable_seqLaw_noise O φ x t).aestronglyMeasurable
    (measurable_seqLaw_noise O φ x u).aestronglyMeasurable, integral_seqLaw_noise h x t, zero_mul]

/-! ### Weighted sums over finitely many rounds -/

/-- The weighted sum of the noises over finitely many rounds is integrable. -/
lemma integrable_seqLaw_wsum {O : ROracle X} {φ : X → ℝ} {c : NNReal} (h : O.Centred φ c) (x : ℕ → X)
    (s : Finset ℕ) (a : ℕ → ℝ) :
    Integrable (fun θ : ℕ → O.Θ => ∑ t ∈ s, a t * (O.ev (θ t) (x t) - φ (x t))) O.seqLaw :=
  integrable_finsetSum _ fun t _ => (integrable_seqLaw_noise h x t).const_mul (a t)

/-- The weighted sum of the noises over finitely many rounds has mean zero. -/
lemma integral_seqLaw_wsum {O : ROracle X} {φ : X → ℝ} {c : NNReal} (h : O.Centred φ c) (x : ℕ → X)
    (s : Finset ℕ) (a : ℕ → ℝ) :
    ∫ θ : ℕ → O.Θ, ∑ t ∈ s, a t * (O.ev (θ t) (x t) - φ (x t)) ∂O.seqLaw = 0 := by
  rw [integral_finsetSum _ fun t _ => (integrable_seqLaw_noise h x t).const_mul (a t)]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [integral_const_mul, integral_seqLaw_noise h x t, mul_zero]

/-- Expansion of the square of a weighted sum of the noises. -/
lemma seqLaw_wsum_sq_expand (O : ROracle X) (φ : X → ℝ) (x : ℕ → X) (s : Finset ℕ) (a : ℕ → ℝ)
    (θ : ℕ → O.Θ) :
    (∑ t ∈ s, a t * (O.ev (θ t) (x t) - φ (x t))) ^ 2 =
      ∑ t ∈ s, ∑ u ∈ s, a t * a u * ((O.ev (θ t) (x t) - φ (x t)) * (O.ev (θ u) (x u) - φ (x u))) := by
  rw [sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => by ring

lemma integrable_seqLaw_wsum_sq {O : ROracle X} {φ : X → ℝ} {c : NNReal} (h : O.Centred φ c) (x : ℕ → X)
    (s : Finset ℕ) (a : ℕ → ℝ) :
    Integrable (fun θ : ℕ → O.Θ => (∑ t ∈ s, a t * (O.ev (θ t) (x t) - φ (x t))) ^ 2) O.seqLaw := by
  have e : (fun θ : ℕ → O.Θ => (∑ t ∈ s, a t * (O.ev (θ t) (x t) - φ (x t))) ^ 2) =
      fun θ : ℕ → O.Θ => ∑ t ∈ s, ∑ u ∈ s,
        a t * a u * ((O.ev (θ t) (x t) - φ (x t)) * (O.ev (θ u) (x u) - φ (x u))) :=
    funext fun θ => seqLaw_wsum_sq_expand O φ x s a θ
  rw [e]
  exact integrable_finsetSum _ fun t _ => integrable_finsetSum _ fun u _ =>
    (integrable_seqLaw_noise_mul h x t u).const_mul _

/-- The second moment of a weighted sum of the noises is at most `c` times the sum of the squared weights. -/
lemma integral_seqLaw_wsum_sq_le {O : ROracle X} {φ : X → ℝ} {c : NNReal} (h : O.Centred φ c) (x : ℕ → X)
    (s : Finset ℕ) (a : ℕ → ℝ) :
    ∫ θ : ℕ → O.Θ, (∑ t ∈ s, a t * (O.ev (θ t) (x t) - φ (x t))) ^ 2 ∂O.seqLaw
      ≤ (c : ℝ) * ∑ t ∈ s, a t ^ 2 := by
  have e : (fun θ : ℕ → O.Θ => (∑ t ∈ s, a t * (O.ev (θ t) (x t) - φ (x t))) ^ 2) =
      fun θ : ℕ → O.Θ => ∑ t ∈ s, ∑ u ∈ s,
        a t * a u * ((O.ev (θ t) (x t) - φ (x t)) * (O.ev (θ u) (x u) - φ (x u))) :=
    funext fun θ => seqLaw_wsum_sq_expand O φ x s a θ
  have hsq : ∀ t : ℕ, ∫ θ : ℕ → O.Θ, (O.ev (θ t) (x t) - φ (x t)) * (O.ev (θ t) (x t) - φ (x t)) ∂O.seqLaw
      ≤ (c : ℝ) := by
    intro t
    have := integral_seqLaw_noise_sq_le h x t
    simpa only [sq] using this
  have step : ∀ t ∈ s,
      ∫ θ : ℕ → O.Θ, ∑ u ∈ s, a t * a u * ((O.ev (θ t) (x t) - φ (x t)) * (O.ev (θ u) (x u) - φ (x u)))
          ∂O.seqLaw
        = a t ^ 2 * ∫ θ : ℕ → O.Θ, (O.ev (θ t) (x t) - φ (x t)) * (O.ev (θ t) (x t) - φ (x t)) ∂O.seqLaw := by
    intro t ht
    rw [integral_finsetSum _ fun u _ => (integrable_seqLaw_noise_mul h x t u).const_mul _]
    simp_rw [integral_const_mul]
    rw [Finset.sum_eq_single t
      (fun u _ hut => by simp only [integral_seqLaw_noise_mul h x (Ne.symm hut), mul_zero])
      (fun h' => absurd ht h')]
    ring
  rw [e, integral_finsetSum _ fun t _ => integrable_finsetSum _ fun u _ =>
    (integrable_seqLaw_noise_mul h x t u).const_mul _, Finset.sum_congr rfl step]
  refine (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hsq t) (sq_nonneg _)).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

/-! ### Tails -/

/-- Hoeffding's bound for a weighted sum of the noise of the centred oracle at fixed queries. -/
lemma seqLaw_wsum_ge {O : ROracle X} {φ : X → ℝ} {c : NNReal} (h : O.Centred φ c) (x : ℕ → X)
    (s : Finset ℕ) (a : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    O.seqLaw {θ : ℕ → O.Θ | r ≤ ∑ t ∈ s, a t * (O.ev (θ t) (x t) - φ (x t))} ≤
      ENNReal.ofReal (Real.exp (-r ^ 2 / (2 * (c : ℝ) * ∑ t ∈ s, a t ^ 2))) := by
  have hind := iIndepFun_seqLaw_wnoise O φ x a
  have hsub : ∀ t ∈ s, HasSubgaussianMGF (fun θ : ℕ → O.Θ => a t * (O.ev (θ t) (x t) - φ (x t)))
      (⟨a t ^ 2, sq_nonneg _⟩ * c) O.seqLaw :=
    fun t _ => (hasSubgaussianMGF_seqLaw_noise h x t).const_mul (a t)
  have hm := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsub hr
  rw [← ENNReal.ofReal_toReal (measure_ne_top O.seqLaw _)]
  refine ENNReal.ofReal_le_ofReal (hm.trans (le_of_eq ?_))
  rw [mul_assoc]
  congr 3
  rw [NNReal.coe_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => (NNReal.coe_mul _ _).trans (mul_comm _ _)

/-- The two-sided form of the bound. -/
lemma seqLaw_wsum_abs {O : ROracle X} {φ : X → ℝ} {c : NNReal} (h : O.Centred φ c) (x : ℕ → X)
    (s : Finset ℕ) (a : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    O.seqLaw {θ : ℕ → O.Θ | r ≤ |∑ t ∈ s, a t * (O.ev (θ t) (x t) - φ (x t))|} ≤
      2 * ENNReal.ofReal (Real.exp (-r ^ 2 / (2 * (c : ℝ) * ∑ t ∈ s, a t ^ 2))) := by
  have hneg := seqLaw_wsum_ge h x s (fun t => -a t) hr
  simp only [neg_sq] at hneg
  calc _ ≤ O.seqLaw ({θ : ℕ → O.Θ | r ≤ ∑ t ∈ s, a t * (O.ev (θ t) (x t) - φ (x t))} ∪
          {θ : ℕ → O.Θ | r ≤ ∑ t ∈ s, -a t * (O.ev (θ t) (x t) - φ (x t))}) := by
        refine measure_mono fun θ hθ => ?_
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hθ ⊢
        rcases le_abs.1 hθ with H | H
        · exact Or.inl H
        · right
          simp only [neg_mul, Finset.sum_neg_distrib]
          exact H
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := by
        rw [two_mul]
        exact add_le_add (seqLaw_wsum_ge h x s a hr) hneg

end ROracle

end BcoDim.Lib.Bandit
