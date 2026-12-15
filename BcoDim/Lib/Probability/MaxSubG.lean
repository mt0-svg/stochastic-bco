/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.N3.Class
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section

/-!
# The expected maximum of finitely many subgaussian variables

For a nonempty finite family `S i`, `i ∈ s`, of `c`-subgaussian variables under a probability measure `μ`, the
maximum `M = max_{i ∈ s} S i` is integrable and `𝔼 M ≤ √(2 c log |s|)`.

Proof. The maximum is integrable as a finite lattice supremum of integrable functions. If `|s| = 1` it is the single
variable `S i`, centred by `BcoDim.Lib.Bandit.subG_integral_eq_zero`. Otherwise, for `l > 0`, Jensen's inequality for
`exp` gives `exp (l 𝔼 M) ≤ 𝔼 exp (l M)`, and `exp (l M) ≤ ∑_{i ∈ s} exp (l S i)` pointwise, so
`exp (l 𝔼 M) ≤ |s| exp (c l² / 2)`, that is `l 𝔼 M ≤ log |s| + c l² / 2`. The choice `l = √(2 log |s| / c)`
gives the bound when `c > 0`; when `c = 0` a large `l` does.
-/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace BcoDim.Lib.Probability

/-- A finite maximum of integrable real functions is integrable. -/
lemma integrable_finset_sup'_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : Finset ι}
    (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω => s.sup' hs (fun i => f i ω)) μ := by
  have h : Integrable (s.sup' hs f) μ :=
    Finset.sup'_induction hs (f := f) (p := fun g : Ω → ℝ => Integrable g μ)
      (fun _ ha _ hb => ha.sup hb) hf
  have e : s.sup' hs f = fun ω => s.sup' hs (fun i => f i ω) := by
    funext ω
    exact Finset.sup'_apply hs f ω
  rw [e] at h
  exact h

/-- The optimisation in `l`: a bound `l x ≤ L + c l² / 2` for every `l > 0` gives `x ≤ √(2 c L)`, when `L > 0`. -/
lemma le_sqrt_two_mul_of_forall_mul_le {x c L : ℝ} (hc : 0 ≤ c) (hL : 0 < L)
    (h : ∀ l : ℝ, 0 < l → l * x ≤ L + c * l ^ 2 / 2) : x ≤ √(2 * c * L) := by
  rcases hc.eq_or_lt with rfl | hc'
  · by_contra hne
    have hx : 0 < x := by simpa using hne
    have hl := h ((L + 1) / x) (div_pos (by linarith) hx)
    have e : (L + 1) / x * x = L + 1 := by field_simp
    rw [e] at hl
    linarith
  · obtain ⟨l, hl_def⟩ : ∃ l : ℝ, l = √(2 * L / c) := ⟨_, rfl⟩
    have hl_pos : 0 < l := by
      rw [hl_def]
      exact Real.sqrt_pos.2 (div_pos (by linarith) hc')
    have hl_sq : l ^ 2 = 2 * L / c := by
      rw [hl_def]
      exact Real.sq_sqrt (div_nonneg (by linarith) hc'.le)
    have hkey := h l hl_pos
    rw [hl_sq] at hkey
    have e2 : c * (2 * L / c) / 2 = L := by field_simp
    have h2cL : 0 ≤ 2 * c * L := mul_nonneg (mul_nonneg (by norm_num) hc) hL.le
    have hprod : √(2 * c * L) * l = 2 * L := by
      rw [hl_def, ← Real.sqrt_mul h2cL]
      have e : 2 * c * L * (2 * L / c) = (2 * L) ^ 2 := by
        field_simp
      rw [e, Real.sqrt_sq (by linarith)]
    have hmul : x * l ≤ √(2 * c * L) * l := by
      rw [hprod, mul_comm x l]
      linarith
    exact le_of_mul_le_mul_right hmul hl_pos

/-- Exponential moment of the maximum: `exp (l 𝔼 M) ≤ |s| exp (c l² / 2)` for `M = max_{i ∈ s} S i`. -/
lemma exp_mul_integral_sup'_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Finset ι} (hs : s.Nonempty) {S : ι → Ω → ℝ} {c : NNReal}
    (hS : ∀ i ∈ s, HasSubgaussianMGF (S i) c μ) (l : ℝ) :
    Real.exp (l * ∫ ω, s.sup' hs (fun i => S i ω) ∂μ) ≤
      (s.card : ℝ) * Real.exp ((c : ℝ) * l ^ 2 / 2) := by
  have hMint : Integrable (fun ω => s.sup' hs (fun i => S i ω)) μ :=
    integrable_finset_sup'_fun hs (fun i hi => (hS i hi).integrable)
  have hdom : ∀ ω, Real.exp (l * s.sup' hs (fun i => S i ω)) ≤ ∑ i ∈ s, Real.exp (l * S i ω) := by
    intro ω
    obtain ⟨i, hi, hsup⟩ := Finset.exists_mem_eq_sup' hs (fun i => S i ω)
    rw [hsup]
    exact Finset.single_le_sum (f := fun j => Real.exp (l * S j ω)) (fun j _ => (Real.exp_pos _).le) hi
  have hsum_int : Integrable (fun ω => ∑ i ∈ s, Real.exp (l * S i ω)) μ :=
    integrable_finsetSum (f := fun i ω => Real.exp (l * S i ω)) s
      (fun i hi => (hS i hi).integrable_exp_mul l)
  have hexp_int : Integrable (fun ω => Real.exp (l * s.sup' hs (fun i => S i ω))) μ := by
    refine Integrable.mono' hsum_int ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact Real.continuous_exp.comp_aestronglyMeasurable (hMint.aestronglyMeasurable.const_mul l)
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hdom ω
  have hjensen : Real.exp (l * ∫ ω, s.sup' hs (fun i => S i ω) ∂μ) ≤
      ∫ ω, Real.exp (l * s.sup' hs (fun i => S i ω)) ∂μ := by
    have h := convexOn_exp.map_integral_le (μ := μ) (f := fun ω => l * s.sup' hs (fun i => S i ω))
      Real.continuous_exp.continuousOn isClosed_univ (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
      (hMint.const_mul l) hexp_int
    rw [integral_const_mul] at h
    exact h
  have hint_le : ∫ ω, Real.exp (l * s.sup' hs (fun i => S i ω)) ∂μ ≤
      ∫ ω, ∑ i ∈ s, Real.exp (l * S i ω) ∂μ :=
    integral_mono hexp_int hsum_int (fun ω => hdom ω)
  rw [MeasureTheory.integral_finsetSum (f := fun i ω => Real.exp (l * S i ω)) s
    (fun i hi => (hS i hi).integrable_exp_mul l)] at hint_le
  have hterm : ∀ i ∈ s, ∫ ω, Real.exp (l * S i ω) ∂μ ≤ Real.exp ((c : ℝ) * l ^ 2 / 2) :=
    fun i hi => (hS i hi).mgf_le l
  have hsum : ∑ i ∈ s, ∫ ω, Real.exp (l * S i ω) ∂μ ≤
      (s.card : ℝ) * Real.exp ((c : ℝ) * l ^ 2 / 2) := by
    calc ∑ i ∈ s, ∫ ω, Real.exp (l * S i ω) ∂μ ≤ ∑ _i ∈ s, Real.exp ((c : ℝ) * l ^ 2 / 2) :=
          Finset.sum_le_sum hterm
      _ = (s.card : ℝ) * Real.exp ((c : ℝ) * l ^ 2 / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  exact hjensen.trans (hint_le.trans hsum)

/-- The expected maximum of finitely many subgaussian variables: integrable, with mean at most
`√(2 c log |s|)`. -/
theorem integral_sup'_le_of_subG {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (s : Finset ι) (hs : s.Nonempty) {S : ι → Ω → ℝ} {c : NNReal}
    (hS : ∀ i ∈ s, HasSubgaussianMGF (S i) c μ) :
    Integrable (fun ω => s.sup' hs (fun i => S i ω)) μ ∧
      ∫ ω, s.sup' hs (fun i => S i ω) ∂μ ≤ √(2 * c * Real.log s.card) := by
  refine ⟨integrable_finset_sup'_fun hs (fun i hi => (hS i hi).integrable), ?_⟩
  rcases Nat.lt_or_ge 1 s.card with hcard | hcard
  · have hL : 0 < Real.log s.card := Real.log_pos (by exact_mod_cast hcard)
    have hcpos : (0 : ℝ) < s.card := by exact_mod_cast (by omega : 0 < s.card)
    refine le_sqrt_two_mul_of_forall_mul_le (c := (c : ℝ)) (L := Real.log s.card)
      (NNReal.coe_nonneg c) hL ?_
    intro l _
    have h := exp_mul_integral_sup'_le hs hS l
    have e : (s.card : ℝ) * Real.exp ((c : ℝ) * l ^ 2 / 2) =
        Real.exp (Real.log s.card + (c : ℝ) * l ^ 2 / 2) := by
      rw [Real.exp_add, Real.exp_log hcpos]
    rw [e] at h
    exact Real.exp_le_exp.1 h
  · have h1 : s.card = 1 := by
      have := Finset.card_pos.2 hs
      omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
    have hfun : (fun ω => ({a} : Finset ι).sup' hs (fun i => S i ω)) = S a :=
      funext fun ω => by simp
    rw [hfun, BcoDim.Lib.Bandit.subG_integral_eq_zero (hS a (Finset.mem_singleton_self a))]
    simp

end BcoDim.Lib.Probability
