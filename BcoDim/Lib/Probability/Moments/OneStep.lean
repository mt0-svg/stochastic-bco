/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Probability.Moments.SpecMoment
import BcoDim.Lib.Probability.Moments.BatchMoment
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The one-step moment inequality

The pathwise one-step inequality
`‖Φ - h ξ‖^{2q} ≤ ‖Φ‖^{2q} - 2 q h ‖Φ‖^{2q-2} ⟪Φ, ξ⟫ + ∑_k c*_{q,k} ‖Φ‖^{2q-k} (h ‖ξ‖)^k`
is the binomial expansion of `(A + B)^q` with `A = ‖Φ‖^2` and `B = -2h⟪Φ, ξ⟫ + h^2 ‖ξ‖^2`;
`B^j` is at most `|B|^j`, and the coefficients `c*_{q,k}` collect the powers `k = 2j - i`.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- The split of a sum over `range (q + 1)` at the indices `0` and `1`, for `q ≥ 1`. -/
private lemma sum_range_succ_split (q : ℕ) (hq : 1 ≤ q) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.range (q + 1), f m = f 0 + (f 1 + ∑ m ∈ Finset.Icc 2 q, f m) := by
  have h : Finset.range (q + 1) = insert 0 (insert 1 (Finset.Icc 2 q)) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    constructor <;> intro hm <;> omega
  rw [h, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]

/-- The square of the norm of a difference, with the inner product expanded. -/
private lemma norm_sub_smul_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Φ ξ : E) (h : ℝ) :
    ‖Φ - h • ξ‖ ^ 2 = ‖Φ‖ ^ 2 + (-(2 * h * ⟪Φ, ξ⟫) + (h * ‖ξ‖) ^ 2) := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The binomial expansion of `(a^2 + B)^q` at the orders `0`, `1` and `2 ≤ j ≤ q`. -/
private lemma add_sq_pow_split (a B : ℝ) (q : ℕ) (hq : 1 ≤ q) :
    (a ^ 2 + B) ^ q = a ^ (2 * q) + q * a ^ (2 * q - 2) * B +
      ∑ j ∈ Finset.Icc 2 q, (q.choose j : ℝ) * (a ^ 2) ^ (q - j) * B ^ j := by
  rw [add_comm, add_pow, sum_range_succ_split q hq]
  have h2 : (a ^ 2) ^ (q - 1) = a ^ (2 * q - 2) := by
    rw [← pow_mul]
    congr 1
    omega
  have h0 : (a ^ 2) ^ q = a ^ (2 * q) := by rw [← pow_mul]
  have hs : ∑ m ∈ Finset.Icc 2 q, B ^ m * (a ^ 2) ^ (q - m) * (q.choose m : ℝ) =
      ∑ j ∈ Finset.Icc 2 q, (q.choose j : ℝ) * (a ^ 2) ^ (q - j) * B ^ j :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [hs]
  simp only [Nat.sub_zero, pow_zero, Nat.choose_zero_right, Nat.cast_one, pow_one,
    Nat.choose_one_right]
  rw [h0, h2]
  ring

/-- The coefficient `c*_{q,k}` sums as the swap of the double sum over `(j, i)` with the power
`k = 2j - i`. -/
private lemma sum_ite_mul_swap (q : ℕ) (G : ℕ → ℕ → ℝ) (w : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 2 (2 * q), (∑ j ∈ Finset.Icc 2 q, ∑ i ∈ Finset.range (j + 1),
        if 2 * j - i = k then G j i else 0) * w k
      = ∑ j ∈ Finset.Icc 2 q, ∑ i ∈ Finset.range (j + 1), G j i * w (2 * j - i) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hj' := Finset.mem_Icc.mp hj
  have hi' := Finset.mem_range.mp hi
  have hmem : 2 * j - i ∈ Finset.Icc 2 (2 * q) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [hmem, ite_true]

/-- The sum over `k` of the coefficients `c*_{q,k}` against the powers `a^{2q-k} b^k`. -/
private lemma cStar_sum_eq (q : ℕ) (hq : 1 ≤ q) (a b : ℝ) :
    ∑ k ∈ Finset.Icc 2 (2 * q), cStar q k * a ^ (2 * q - k) * b ^ k =
      q * a ^ (2 * q - 2) * b ^ 2 + ∑ j ∈ Finset.Icc 2 q, ∑ i ∈ Finset.range (j + 1),
        (q.choose j : ℝ) * (j.choose i : ℝ) * 2 ^ i *
          (a ^ (2 * q - (2 * j - i)) * b ^ (2 * j - i)) := by
  have hk : ∑ k ∈ Finset.Icc 2 (2 * q), cStar q k * a ^ (2 * q - k) * b ^ k =
      ∑ k ∈ Finset.Icc 2 (2 * q), ((if k = 2 then (q : ℝ) else 0) +
        ∑ j ∈ Finset.Icc 2 q, ∑ i ∈ Finset.range (j + 1),
          if 2 * j - i = k then (q.choose j : ℝ) * (j.choose i : ℝ) * 2 ^ i else 0) *
        (a ^ (2 * q - k) * b ^ k) :=
    Finset.sum_congr rfl fun k _ => by unfold cStar; ring
  rw [hk]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [sum_ite_mul_swap q (fun j i => (q.choose j : ℝ) * (j.choose i : ℝ) * 2 ^ i)
    (fun k => a ^ (2 * q - k) * b ^ k)]
  have h2mem : (2 : ℕ) ∈ Finset.Icc 2 (2 * q) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have h1 : ∑ k ∈ Finset.Icc 2 (2 * q), (if k = 2 then (q : ℝ) else 0) *
      (a ^ (2 * q - k) * b ^ k) = q * a ^ (2 * q - 2) * b ^ 2 := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', h2mem, ite_true]
    ring
  rw [h1]

/-- The binomial term of `(2ab + b^2)^j` at the powers of `a` and `b`. -/
private lemma binom_term (a b : ℝ) (q j i : ℕ) (hj : j ≤ q) (hi : i ≤ j) :
    (q.choose j : ℝ) * (a ^ 2) ^ (q - j) * ((2 * a * b) ^ i * (b ^ 2) ^ (j - i) * (j.choose i : ℝ))
      = (q.choose j : ℝ) * (j.choose i : ℝ) * 2 ^ i *
        (a ^ (2 * q - (2 * j - i)) * b ^ (2 * j - i)) := by
  have e1 : 2 * q - (2 * j - i) = 2 * (q - j) + i := by omega
  have e2 : 2 * j - i = i + 2 * (j - i) := by omega
  rw [e1, e2]
  ring

/-- The binomial expansion of `(2ab + b^2)^j`, summed over `j` in `[2, q]`. -/
private lemma binom_sum (a b : ℝ) (q : ℕ) :
    ∑ j ∈ Finset.Icc 2 q, (q.choose j : ℝ) * (a ^ 2) ^ (q - j) * (2 * a * b + b ^ 2) ^ j =
      ∑ j ∈ Finset.Icc 2 q, ∑ i ∈ Finset.range (j + 1),
        (q.choose j : ℝ) * (j.choose i : ℝ) * 2 ^ i *
          (a ^ (2 * q - (2 * j - i)) * b ^ (2 * j - i)) := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_Icc.mp hj
  rw [add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact binom_term a b q j i hj'.2 (by have := Finset.mem_range.mp hi; omega)

/-- The one-step inequality for real numbers: `a = ‖Φ‖`, `n = ‖ξ‖`, `c = ⟪Φ, ξ⟫`, `|c| ≤ a n`. -/
private lemma pathwise_core (a n c h : ℝ) (q : ℕ) (hq : 1 ≤ q) (hh : 0 ≤ h)
    (hc : |c| ≤ a * n) :
    (a ^ 2 + (-(2 * h * c) + (h * n) ^ 2)) ^ q ≤
      a ^ (2 * q) - 2 * q * h * a ^ (2 * q - 2) * c +
        ∑ k ∈ Finset.Icc 2 (2 * q), cStar q k * a ^ (2 * q - k) * (h * n) ^ k := by
  have hc1 : c ≤ a * n := (abs_le.mp hc).2
  have hc2 : -(a * n) ≤ c := (abs_le.mp hc).1
  have hm1 := mul_le_mul_of_nonneg_left hc1 hh
  have hm2 := mul_le_mul_of_nonneg_left hc2 hh
  have hBabs : |-(2 * h * c) + (h * n) ^ 2| ≤ 2 * a * (h * n) + (h * n) ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (h * n)]
  have hBpow : ∀ j : ℕ, (-(2 * h * c) + (h * n) ^ 2) ^ j ≤ (2 * a * (h * n) + (h * n) ^ 2) ^ j :=
    fun j => (le_abs_self _).trans ((abs_pow _ j).le.trans
      (pow_le_pow_left₀ (abs_nonneg _) hBabs j))
  have hL := add_sq_pow_split a (-(2 * h * c) + (h * n) ^ 2) q hq
  have hT : ∑ j ∈ Finset.Icc 2 q, (q.choose j : ℝ) * (a ^ 2) ^ (q - j) *
      (-(2 * h * c) + (h * n) ^ 2) ^ j ≤
      ∑ j ∈ Finset.Icc 2 q, (q.choose j : ℝ) * (a ^ 2) ^ (q - j) *
        (2 * a * (h * n) + (h * n) ^ 2) ^ j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hBpow j) (by positivity)
  have hE := binom_sum a (h * n) q
  have hR := cStar_sum_eq q hq a (h * n)
  have hBexp : (q : ℝ) * a ^ (2 * q - 2) * (-(2 * h * c) + (h * n) ^ 2) =
      -(2 * q * h * a ^ (2 * q - 2) * c) + q * a ^ (2 * q - 2) * (h * n) ^ 2 := by
    ring
  linarith

/-- The one-step inequality, pathwise. -/
theorem norm_sub_smul_pow_le : OneStepPathwiseSpec := by
  intro E _ _ q Φ ξ h hq hh
  have hL : ‖Φ - h • ξ‖ ^ (2 * q) = (‖Φ‖ ^ 2 + (-(2 * h * ⟪Φ, ξ⟫) + (h * ‖ξ‖) ^ 2)) ^ q := by
    rw [pow_mul, norm_sub_smul_sq]
  rw [hL]
  exact pathwise_core ‖Φ‖ ‖ξ‖ ⟪Φ, ξ⟫ h q hq hh (abs_real_inner_le_norm Φ ξ)

/-- `(x^j)^{2q/j} = x^{2q}` for `x ≥ 0` and `1 ≤ j`. -/
private lemma pow_rpow_div_eq (x : ℝ) (hx : 0 ≤ x) (q j : ℕ) (hj : 1 ≤ j) :
    (x ^ j) ^ ((2 * (q : ℝ)) / (j : ℝ)) = x ^ (2 * q) := by
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  rw [← Real.rpow_natCast x j, ← Real.rpow_mul hx, ← Real.rpow_natCast x (2 * q)]
  congr 1
  push_cast
  field_simp

/-- Jensen's inequality for `x ↦ x^{2q/j}` on the `j`-th moment of a nonnegative `X`. -/
private lemma moment_jensen {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω) (q j : ℕ) (hj : 1 ≤ j)
    (hjq : j ≤ 2 * q) (hJ : Integrable (fun ω => X ω ^ j) μ)
    (hI : Integrable (fun ω => X ω ^ (2 * q)) μ) :
    (∫ ω, X ω ^ j ∂μ) ^ ((2 * (q : ℝ)) / (j : ℝ)) ≤ ∫ ω, X ω ^ (2 * q) ∂μ := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hr : (1 : ℝ) ≤ (2 * (q : ℝ)) / (j : ℝ) := by
    rw [le_div_iff₀ hj0, one_mul]
    exact_mod_cast hjq
  have hr0 : (0 : ℝ) ≤ (2 * (q : ℝ)) / (j : ℝ) := by linarith
  have hJ0 : ∀ ω, 0 ≤ X ω ^ j := fun ω => pow_nonneg (hX ω) j
  have hcont : ContinuousOn (fun x : ℝ => x ^ ((2 * (q : ℝ)) / (j : ℝ))) (Set.Ici 0) :=
    (Real.continuous_rpow_const hr0).continuousOn
  have hJI := ConvexOn.map_integral_le (convexOn_rpow hr) hcont isClosed_Ici
    (ae_of_all _ fun ω => Set.mem_Ici.mpr (hJ0 ω)) hJ
    (hI.congr (ae_of_all _ fun ω => (pow_rpow_div_eq (X ω) (hX ω) q j hj).symm))
  have hint : ∫ ω, (X ω ^ j) ^ ((2 * (q : ℝ)) / (j : ℝ)) ∂μ = ∫ ω, X ω ^ (2 * q) ∂μ :=
    integral_congr_ae (ae_of_all _ fun ω => pow_rpow_div_eq (X ω) (hX ω) q j hj)
  exact hJI.trans (le_of_eq hint)

/-- Lyapunov's inequality: a moment of order `2q` at most `π^{2q}` bounds the moments of the
orders `j ≤ 2q` by `π^j`. -/
theorem integral_norm_pow_le_of_le : LyapunovSpec := by
  intro Ω _ μ _ E _ q Φ π hq hπ hΦ hmom j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  have hΦj : MemLp Φ (j : ENNReal) μ := hΦ.mono_exponent (by exact_mod_cast hj)
  have hJ : Integrable (fun ω => ‖Φ ω‖ ^ j) μ := hΦj.integrable_norm_pow'
  have hI : Integrable (fun ω => ‖Φ ω‖ ^ (2 * q)) μ := hΦ.integrable_norm_pow'
  have hJ' := moment_jensen μ (fun ω => ‖Φ ω‖) (fun ω => norm_nonneg _) q j hj0 hj hJ hI
  have hrpos : (0 : ℝ) < (2 * (q : ℝ)) / (j : ℝ) := by
    have : (0 : ℝ) < j := by exact_mod_cast hj0
    have : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    positivity
  have hI0 : 0 ≤ ∫ ω, ‖Φ ω‖ ^ j ∂μ := integral_nonneg fun ω => pow_nonneg (norm_nonneg _) j
  rw [← Real.rpow_le_rpow_iff hI0 (pow_nonneg hπ j) hrpos, pow_rpow_div_eq π hπ q j hj0]
  exact hJ'.trans hmom

/-- The conditional Lyapunov inequality: a conditional moment of order `2q` at most `σ^{2q}`
bounds the conditional moments of the orders `k ≤ 2q` by `σ^k`. -/
theorem condExp_norm_pow_le : CondLyapunovSpec := by
  intro Ω mΩ μ _ m E _ q ξ σ hq hσ hm hξ hcond k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp only [pow_zero]
    rw [condExp_const hm]
  have hkq : k ≤ 2 * q := hk
  have hp1 : (1 : ℝ) ≤ (2 * (q : ℝ)) / (k : ℝ) := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
    rw [le_div_iff₀ hk', one_mul]
    exact_mod_cast hkq
  have hp0 : (0 : ℝ) < (2 * (q : ℝ)) / (k : ℝ) := by linarith
  have hξk : MemLp ξ (k : ENNReal) μ := hξ.mono_exponent (by exact_mod_cast hkq)
  have hXi : Integrable (fun ω => ‖ξ ω‖ ^ k) μ := hξk.integrable_norm_pow'
  have hφi : Integrable ((fun x : ℝ => x ^ ((2 * (q : ℝ)) / (k : ℝ))) ∘ (fun ω => ‖ξ ω‖ ^ k)) μ :=
    (hξ.integrable_norm_pow').congr (ae_of_all _ fun ω =>
      (pow_rpow_div_eq (‖ξ ω‖) (norm_nonneg _) q k hk0).symm)
  have hcont : ContinuousOn (fun x : ℝ => x ^ ((2 * (q : ℝ)) / (k : ℝ))) (Set.Ici 0) :=
    (Real.continuous_rpow_const hp0.le).continuousOn
  have hJ := ConvexOn.map_condExp_le hm (convexOn_rpow hp1) hcont.lowerSemicontinuousOn
    (ae_of_all _ fun ω => Set.mem_Ici.mpr (pow_nonneg (norm_nonneg _) k)) isClosed_Ici hXi hφi
  have hφf : μ[(fun x : ℝ => x ^ ((2 * (q : ℝ)) / (k : ℝ))) ∘ (fun ω => ‖ξ ω‖ ^ k) | m] =ᵐ[μ]
      μ[fun ω => ‖ξ ω‖ ^ (2 * q) | m] :=
    condExp_congr_ae (ae_of_all _ fun ω => pow_rpow_div_eq (‖ξ ω‖) (norm_nonneg _) q k hk0)
  have hY0 : 0 ≤ᵐ[μ] μ[fun ω => ‖ξ ω‖ ^ k | m] :=
    condExp_nonneg (ae_of_all _ fun ω => pow_nonneg (norm_nonneg (ξ ω)) k)
  filter_upwards [hJ, hφf, hcond, hY0] with ω h1 h2 h3 h4
  have h5 : (μ[fun ω => ‖ξ ω‖ ^ k | m] ω) ^ ((2 * (q : ℝ)) / (k : ℝ)) ≤
      (σ ^ k) ^ ((2 * (q : ℝ)) / (k : ℝ)) := by
    rw [pow_rpow_div_eq σ hσ q k hk0]
    exact (h1.trans_eq h2).trans h3
  exact (Real.rpow_le_rpow_iff h4 (pow_nonneg hσ k) hp0).mp h5

/-- The mixed power bound `a^k b^{n-k} ≤ a^n + b^n` for `a, b ≥ 0` and `k ≤ n`. -/
private lemma mixed_pow_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n k : ℕ) (hk : k ≤ n) :
    a ^ k * b ^ (n - k) ≤ a ^ n + b ^ n := by
  rcases le_total a b with hab | hab
  · have h1 : a ^ k * b ^ (n - k) ≤ b ^ k * b ^ (n - k) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab k) (pow_nonneg hb _)
    have h2 : b ^ k * b ^ (n - k) = b ^ n := by rw [← pow_add, Nat.add_sub_of_le hk]
    have h3 : 0 ≤ a ^ n := pow_nonneg ha n
    linarith
  · have h1 : a ^ k * b ^ (n - k) ≤ a ^ k * a ^ (n - k) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hab (n - k)) (pow_nonneg ha _)
    have h2 : a ^ k * a ^ (n - k) = a ^ n := by rw [← pow_add, Nat.add_sub_of_le hk]
    have h3 : 0 ≤ b ^ n := pow_nonneg hb n
    linarith

/-- A real function dominated by an integrable one is integrable, given its measurability. -/
private lemma integrable_of_abs_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hg : Integrable g μ) (hf : AEStronglyMeasurable f μ) (h : ∀ ω, |f ω| ≤ g ω) :
    Integrable f μ :=
  hg.mono' hf (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact h ω)

/-- The moment of `ξ` against an `m`-measurable factor: `E[‖Φ‖^j (h‖ξ‖)^k] ≤ (hσ)^k E‖Φ‖^j`
when `E[‖ξ‖^k | m] ≤ σ^k`. -/
private lemma moment_cond_bound {Ω : Type} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ mΩ) {E : Type}
    [NormedAddCommGroup E] (Φ ξ : Ω → E) (hΦm : StronglyMeasurable[m] Φ) (j k : ℕ) (h σ : ℝ)
    (hh : 0 ≤ h) (hΦj : Integrable (fun ω => ‖Φ ω‖ ^ j) μ)
    (hprod : Integrable (fun ω => ‖Φ ω‖ ^ j * ‖ξ ω‖ ^ k) μ)
    (hξk : Integrable (fun ω => ‖ξ ω‖ ^ k) μ)
    (hcond : μ[fun ω => ‖ξ ω‖ ^ k | m] ≤ᵐ[μ] fun _ => σ ^ k) :
    ∫ ω, ‖Φ ω‖ ^ j * (h * ‖ξ ω‖) ^ k ∂μ ≤ (h * σ) ^ k * ∫ ω, ‖Φ ω‖ ^ j ∂μ := by
  have hf : StronglyMeasurable[m] (fun ω => ‖Φ ω‖ ^ j) := (hΦm.norm).pow j
  have hpull : μ[fun ω => ‖Φ ω‖ ^ j * ‖ξ ω‖ ^ k | m] =ᵐ[μ]
      fun ω => ‖Φ ω‖ ^ j * μ[fun ω => ‖ξ ω‖ ^ k | m] ω :=
    condExp_mul_of_stronglyMeasurable_left hf hprod hξk
  have hI1 : ∫ ω, ‖Φ ω‖ ^ j * ‖ξ ω‖ ^ k ∂μ =
      ∫ ω, ‖Φ ω‖ ^ j * μ[fun ω => ‖ξ ω‖ ^ k | m] ω ∂μ :=
    (integral_condExp hm).symm.trans (integral_congr_ae hpull)
  have hY : Integrable (fun ω => ‖Φ ω‖ ^ j * μ[fun ω => ‖ξ ω‖ ^ k | m] ω) μ :=
    integrable_condExp.congr hpull
  have hle : ∫ ω, ‖Φ ω‖ ^ j * μ[fun ω => ‖ξ ω‖ ^ k | m] ω ∂μ ≤
      ∫ ω, ‖Φ ω‖ ^ j * σ ^ k ∂μ :=
    integral_mono_ae hY (hΦj.mul_const _) (by
      filter_upwards [hcond] with ω hω
      exact mul_le_mul_of_nonneg_left hω (pow_nonneg (norm_nonneg _) j))
  rw [integral_mul_const] at hle
  have hI2 : ∫ ω, ‖Φ ω‖ ^ j * (h * ‖ξ ω‖) ^ k ∂μ = h ^ k * ∫ ω, ‖Φ ω‖ ^ j * ‖ξ ω‖ ^ k ∂μ := by
    rw [← integral_const_mul]
    congr 1
    funext ω
    ring
  rw [hI2]
  have hk0 : 0 ≤ h ^ k := pow_nonneg hh k
  calc h ^ k * ∫ ω, ‖Φ ω‖ ^ j * ‖ξ ω‖ ^ k ∂μ
      = h ^ k * ∫ ω, ‖Φ ω‖ ^ j * μ[fun ω => ‖ξ ω‖ ^ k | m] ω ∂μ := by rw [hI1]
    _ ≤ h ^ k * ((∫ ω, ‖Φ ω‖ ^ j ∂μ) * σ ^ k) := mul_le_mul_of_nonneg_left hle hk0
    _ = (h * σ) ^ k * ∫ ω, ‖Φ ω‖ ^ j ∂μ := by ring

/-- The cross term `E[‖Φ‖^j ⟪Φ, ξ⟫] = 0` when `Φ` is `m`-measurable and `E[ξ | m] = 0`. -/
private lemma cross_integral_zero {Ω : Type} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ mΩ) {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (Φ ξ : Ω → E)
    (hΦm : StronglyMeasurable[m] Φ) (j : ℕ) (hξ : Integrable ξ μ)
    (hcen : μ[ξ | m] =ᵐ[μ] 0)
    (hX : Integrable (fun ω => ‖Φ ω‖ ^ j * ⟪Φ ω, ξ ω⟫) μ) :
    ∫ ω, ‖Φ ω‖ ^ j * ⟪Φ ω, ξ ω⟫ ∂μ = 0 := by
  have hΨm : StronglyMeasurable[m] (fun ω => ‖Φ ω‖ ^ j • Φ ω) :=
    ((hΦm.norm).pow j).smul hΦm
  have hfun : (fun ω => ‖Φ ω‖ ^ j * ⟪Φ ω, ξ ω⟫) =
      fun ω => innerSL ℝ (‖Φ ω‖ ^ j • Φ ω) (ξ ω) := by
    funext ω
    rw [innerSL_apply_apply, real_inner_smul_left]
  have hX' : Integrable (fun ω => innerSL ℝ (‖Φ ω‖ ^ j • Φ ω) (ξ ω)) μ := by
    rw [← hfun]
    exact hX
  have hpull : μ[fun ω => innerSL ℝ (‖Φ ω‖ ^ j • Φ ω) (ξ ω) | m] =ᵐ[μ]
      fun ω => innerSL ℝ (‖Φ ω‖ ^ j • Φ ω) (μ[ξ | m] ω) :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hΨm hX' hξ
  have hzero : μ[fun ω => innerSL ℝ (‖Φ ω‖ ^ j • Φ ω) (ξ ω) | m] =ᵐ[μ] 0 := by
    filter_upwards [hpull, hcen] with ω h1 h2
    rw [h1]
    simp [h2]
  rw [hfun]
  calc ∫ ω, innerSL ℝ (‖Φ ω‖ ^ j • Φ ω) (ξ ω) ∂μ
      = ∫ ω, μ[fun ω => innerSL ℝ (‖Φ ω‖ ^ j • Φ ω) (ξ ω) | m] ω ∂μ := (integral_condExp hm).symm
    _ = 0 := by rw [integral_congr_ae hzero]; simp

/-- The one-step moment inequality in expectation. -/
theorem integral_norm_sub_smul_pow_le : OneStepMomentSpec := by
  intro Ω mΩ μ _ m E _ _ _ q Φ ξ h σ hq hh hσ hm hΦm hΦ hξ hcen hcond
  -- `m` is a local instance too: rebind the ambient σ-algebra as the newest one.
  let : MeasurableSpace Ω := mΩ
  have hξint : Integrable ξ μ := hξ.integrable (by exact_mod_cast (show 1 ≤ 2 * q by omega))
  have hΦj : ∀ j ≤ 2 * q, Integrable (fun ω => ‖Φ ω‖ ^ j) μ := fun j hj =>
    (hΦ.mono_exponent (by exact_mod_cast hj)).integrable_norm_pow'
  have hξj : ∀ j ≤ 2 * q, Integrable (fun ω => ‖ξ ω‖ ^ j) μ := fun j hj =>
    (hξ.mono_exponent (by exact_mod_cast hj)).integrable_norm_pow'
  have hA : Integrable (fun ω => ‖Φ ω‖ ^ (2 * q)) μ := hΦj (2 * q) le_rfl
  have hB : Integrable (fun ω => ‖ξ ω‖ ^ (2 * q)) μ := hξj (2 * q) le_rfl
  have hLint : Integrable (fun ω => ‖Φ ω - h • ξ ω‖ ^ (2 * q)) μ :=
    (hΦ.sub (hξ.const_smul h)).integrable_norm_pow'
  have hprod : ∀ j k : ℕ, j + k = 2 * q → Integrable (fun ω => ‖Φ ω‖ ^ j * ‖ξ ω‖ ^ k) μ := by
    intro j k hjk
    refine integrable_of_abs_le (hA.add hB)
      (((hΦ.aestronglyMeasurable.norm).pow j).mul ((hξ.aestronglyMeasurable.norm).pow k))
      (fun ω => ?_)
    show |‖Φ ω‖ ^ j * ‖ξ ω‖ ^ k| ≤ ‖Φ ω‖ ^ (2 * q) + ‖ξ ω‖ ^ (2 * q)
    have h1 := mixed_pow_le (‖ξ ω‖) (‖Φ ω‖) (norm_nonneg _) (norm_nonneg _) (2 * q) k (by omega)
    rw [show 2 * q - k = j by omega] at h1
    rw [abs_of_nonneg (by positivity)]
    linarith [mul_comm (‖Φ ω‖ ^ j) (‖ξ ω‖ ^ k)]
  have hcrossI : Integrable (fun ω => ‖Φ ω‖ ^ (2 * q - 2) * ⟪Φ ω, ξ ω⟫) μ := by
    refine integrable_of_abs_le (hA.add hB)
      (((hΦ.aestronglyMeasurable.norm).pow _).mul
        (hΦ.aestronglyMeasurable.inner hξ.aestronglyMeasurable))
      (fun ω => ?_)
    show |‖Φ ω‖ ^ (2 * q - 2) * ⟪Φ ω, ξ ω⟫| ≤ ‖Φ ω‖ ^ (2 * q) + ‖ξ ω‖ ^ (2 * q)
    have h1 := mixed_pow_le (‖Φ ω‖) (‖ξ ω‖) (norm_nonneg _) (norm_nonneg _) (2 * q) (2 * q - 1)
      (by omega)
    rw [show 2 * q - (2 * q - 1) = 1 by omega, pow_one] at h1
    have h2 : |‖Φ ω‖ ^ (2 * q - 2) * ⟪Φ ω, ξ ω⟫| ≤ ‖Φ ω‖ ^ (2 * q - 2) * (‖Φ ω‖ * ‖ξ ω‖) := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (pow_nonneg (norm_nonneg _) _)
    have h3 : ‖Φ ω‖ ^ (2 * q - 2) * (‖Φ ω‖ * ‖ξ ω‖) = ‖Φ ω‖ ^ (2 * q - 1) * ‖ξ ω‖ := by
      rw [show 2 * q - 1 = (2 * q - 2) + 1 by omega, pow_succ]
      ring
    linarith
  have hcross0 : ∫ ω, ‖Φ ω‖ ^ (2 * q - 2) * ⟪Φ ω, ξ ω⟫ ∂μ = 0 :=
    cross_integral_zero μ m hm Φ ξ hΦm (2 * q - 2) hξint hcen hcrossI
  have hS : ∀ k ∈ Finset.Icc 2 (2 * q),
      Integrable (fun ω => ‖Φ ω‖ ^ (2 * q - k) * (h * ‖ξ ω‖) ^ k) μ := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    refine ((hprod (2 * q - k) k (by omega)).const_mul (h ^ k)).congr (ae_of_all _ fun ω => ?_)
    simp only [mul_pow]
    ring
  have hSsum : Integrable (fun ω => ∑ k ∈ Finset.Icc 2 (2 * q),
      cStar q k * (‖Φ ω‖ ^ (2 * q - k) * (h * ‖ξ ω‖) ^ k)) μ :=
    integrable_finsetSum _ fun k hk => (hS k hk).const_mul _
  have hAX : Integrable (fun ω => ‖Φ ω‖ ^ (2 * q) - (2 * q * h) *
      (‖Φ ω‖ ^ (2 * q - 2) * ⟪Φ ω, ξ ω⟫)) μ :=
    hA.sub (hcrossI.const_mul _)
  have hF : Integrable (fun ω => (‖Φ ω‖ ^ (2 * q) - (2 * q * h) *
      (‖Φ ω‖ ^ (2 * q - 2) * ⟪Φ ω, ξ ω⟫)) +
      ∑ k ∈ Finset.Icc 2 (2 * q), cStar q k * (‖Φ ω‖ ^ (2 * q - k) * (h * ‖ξ ω‖) ^ k)) μ :=
    hAX.add hSsum
  have hpt : ∀ ω, ‖Φ ω - h • ξ ω‖ ^ (2 * q) ≤ (‖Φ ω‖ ^ (2 * q) - (2 * q * h) *
      (‖Φ ω‖ ^ (2 * q - 2) * ⟪Φ ω, ξ ω⟫)) +
      ∑ k ∈ Finset.Icc 2 (2 * q), cStar q k * (‖Φ ω‖ ^ (2 * q - k) * (h * ‖ξ ω‖) ^ k) :=
    fun ω => by
      have := norm_sub_smul_pow_le E q (Φ ω) (ξ ω) h hq hh
      simpa only [mul_assoc] using this
  have hmono := integral_mono hLint hF hpt
  rw [integral_add hAX hSsum, integral_sub hA (hcrossI.const_mul _),
    integral_const_mul, integral_finsetSum _ fun k hk => (hS k hk).const_mul _] at hmono
  simp only [integral_const_mul] at hmono
  rw [hcross0, mul_zero, sub_zero] at hmono
  have hbound : ∑ k ∈ Finset.Icc 2 (2 * q), cStar q k *
      ∫ ω, ‖Φ ω‖ ^ (2 * q - k) * (h * ‖ξ ω‖) ^ k ∂μ ≤
      ∑ k ∈ Finset.Icc 2 (2 * q), cStar q k * (∫ ω, ‖Φ ω‖ ^ (2 * q - k) ∂μ) * (h * σ) ^ k := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' := Finset.mem_Icc.mp hk
    have hmb := moment_cond_bound μ m hm Φ ξ hΦm (2 * q - k) k h σ hh
      (hΦj (2 * q - k) (by omega)) (hprod (2 * q - k) k (by omega)) (hξj k hk'.2)
      (hcond k hk)
    calc cStar q k * ∫ ω, ‖Φ ω‖ ^ (2 * q - k) * (h * ‖ξ ω‖) ^ k ∂μ
        ≤ cStar q k * ((h * σ) ^ k * ∫ ω, ‖Φ ω‖ ^ (2 * q - k) ∂μ) :=
          mul_le_mul_of_nonneg_left hmb (cStar_nonneg q k)
      _ = cStar q k * (∫ ω, ‖Φ ω‖ ^ (2 * q - k) ∂μ) * (h * σ) ^ k := by ring
  linarith

end BcoDim.Lib
