/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.SpecSgd
public import BcoDim.Lib.StochApprox.DualAveraging
public import BcoDim.Lib.StochApprox.StronglyConvexSGD
public import Mathlib.Tactic.Linter.Style

/-!
# Strongly convex stochastic gradient descent in expectation: proofs

Proves the statements of `BcoDim.Lib.StochApprox.SpecSgd`: Minkowski's inequality in `L²` for a
finite sum, the moments of the dual-averaging iterate, one step of stochastic gradient descent
in expectation, and the rate and regret of strongly convex stochastic gradient descent.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- Cauchy-Schwarz for two nonnegative square-integrable real functions:
`∫ F G ≤ √(∫ F²) √(∫ G²)`. -/
private lemma integral_mul_le_sqrt_mul_sqrt {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (F G : Ω → ℝ) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) (hF0 : ∀ ω, 0 ≤ F ω)
    (hG0 : ∀ ω, 0 ≤ G ω) :
    ∫ ω, F ω * G ω ∂μ ≤ Real.sqrt (∫ ω, F ω ^ 2 ∂μ) * Real.sqrt (∫ ω, G ω ^ 2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (ae_of_all μ hF0) (ae_of_all μ hG0)
    (by rw [ENNReal.ofReal_ofNat]; exact hF) (by rw [ENNReal.ofReal_ofNat]; exact hG)
  simp only [Real.rpow_two] at h
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  exact h

/-- The two-term Minkowski inequality in `L²`: `√(∫ ‖f + g‖²) ≤ √(∫ ‖f‖²) + √(∫ ‖g‖²)`. -/
private lemma sqrt_integral_add_sq_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {E : Type}
    [NormedAddCommGroup E] (f g : Ω → E) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Real.sqrt (∫ ω, ‖f ω + g ω‖ ^ 2 ∂μ) ≤
      Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) + Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂μ) := by
  have hF : MemLp (fun ω => ‖f ω‖) 2 μ := hf.norm
  have hG : MemLp (fun ω => ‖g ω‖) 2 μ := hg.norm
  have hFi : Integrable (fun ω => ‖f ω‖ ^ 2) μ := hF.integrable_sq
  have hGi : Integrable (fun ω => ‖g ω‖ ^ 2) μ := hG.integrable_sq
  have hFG : Integrable (fun ω => ‖f ω‖ * ‖g ω‖) μ := MemLp.integrable_mul hF hG
  have hfg : MemLp (fun ω => f ω + g ω) 2 μ := hf.add hg
  have hfgi : Integrable (fun ω => ‖f ω + g ω‖ ^ 2) μ := hfg.norm.integrable_sq
  have hA0 : 0 ≤ ∫ ω, ‖f ω‖ ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have hB0 : 0 ≤ ∫ ω, ‖g ω‖ ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have hCS := integral_mul_le_sqrt_mul_sqrt (fun ω => ‖f ω‖) (fun ω => ‖g ω‖) hF hG
    (fun ω => norm_nonneg _) (fun ω => norm_nonneg _)
  have hpt : ∀ ω, ‖f ω + g ω‖ ^ 2 ≤ ‖f ω‖ ^ 2 + 2 * (‖f ω‖ * ‖g ω‖) + ‖g ω‖ ^ 2 := by
    intro ω
    have h1 : ‖f ω + g ω‖ ≤ ‖f ω‖ + ‖g ω‖ := norm_add_le _ _
    have h2 : ‖f ω + g ω‖ ^ 2 ≤ (‖f ω‖ + ‖g ω‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [h2]
  have hint : ∫ ω, ‖f ω + g ω‖ ^ 2 ∂μ ≤
      ∫ ω, (‖f ω‖ ^ 2 + 2 * (‖f ω‖ * ‖g ω‖) + ‖g ω‖ ^ 2) ∂μ :=
    integral_mono hfgi ((hFi.add (hFG.const_mul 2)).add hGi) hpt
  have hsum : ∫ ω, (‖f ω‖ ^ 2 + 2 * (‖f ω‖ * ‖g ω‖) + ‖g ω‖ ^ 2) ∂μ =
      (∫ ω, ‖f ω‖ ^ 2 ∂μ) + 2 * (∫ ω, ‖f ω‖ * ‖g ω‖ ∂μ) + ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
    have i1 : Integrable (fun ω => ‖f ω‖ ^ 2 + 2 * (‖f ω‖ * ‖g ω‖)) μ :=
      hFi.add (hFG.const_mul 2)
    have e1 : ∫ ω, (‖f ω‖ ^ 2 + 2 * (‖f ω‖ * ‖g ω‖) + ‖g ω‖ ^ 2) ∂μ =
        ∫ ω, (‖f ω‖ ^ 2 + 2 * (‖f ω‖ * ‖g ω‖)) ∂μ + ∫ ω, ‖g ω‖ ^ 2 ∂μ :=
      integral_add i1 hGi
    have e2 : ∫ ω, (‖f ω‖ ^ 2 + 2 * (‖f ω‖ * ‖g ω‖)) ∂μ =
        ∫ ω, ‖f ω‖ ^ 2 ∂μ + ∫ ω, 2 * (‖f ω‖ * ‖g ω‖) ∂μ :=
      integral_add hFi (hFG.const_mul 2)
    rw [e1, e2, integral_const_mul]
  have hsq : ∫ ω, ‖f ω + g ω‖ ^ 2 ∂μ ≤
      (Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) + Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂μ)) ^ 2 := by
    have e : (Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) + Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂μ)) ^ 2 =
        (∫ ω, ‖f ω‖ ^ 2 ∂μ) + 2 * (Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) * Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂μ))
          + ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
      rw [add_sq, Real.sq_sqrt hA0, Real.sq_sqrt hB0]
      ring
    rw [e]
    linarith
  calc Real.sqrt (∫ ω, ‖f ω + g ω‖ ^ 2 ∂μ)
      ≤ Real.sqrt ((Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) + Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂μ)) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) + Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂μ) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Minkowski's inequality in `L²` for a finite sum, by induction on the finset. -/
private lemma sqrt_integral_sum_sq_le {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {E : Type}
    [NormedAddCommGroup E] {ι : Type} (s : Finset ι) (Y : ι → Ω → E) :
    (∀ i ∈ s, MemLp (Y i) 2 μ) →
      Real.sqrt (∫ ω, ‖∑ i ∈ s, Y i ω‖ ^ 2 ∂μ) ≤ ∑ i ∈ s, Real.sqrt (∫ ω, ‖Y i ω‖ ^ 2 ∂μ) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert a s ha ih =>
    intro hY
    have hs : ∀ i ∈ s, MemLp (Y i) 2 μ := fun i hi => hY i (Finset.mem_insert_of_mem hi)
    have hsum : MemLp (fun ω => ∑ i ∈ s, Y i ω) 2 μ := memLp_finsetSum s hs
    simp only [Finset.sum_insert ha]
    exact (sqrt_integral_add_sq_le (Y a) (fun ω => ∑ i ∈ s, Y i ω)
      (hY a (Finset.mem_insert_self a s)) hsum).trans (add_le_add le_rfl (ih hs))

/-- Minkowski's inequality in `L²`: the `L²` norm of a finite sum is at most the sum of the
`L²` norms. -/
theorem sqrt_integral_norm_sum_sq_le : L2MinkowskiSpec := by
  intro Ω _ μ E _ ι s Y
  exact sqrt_integral_sum_sq_le μ s Y

/-- The `L²` norm of a constant function is the norm of the constant, for a probability measure. -/
private lemma sqrt_integral_const_sq {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Type} [NormedAddCommGroup E] (c : E) :
    Real.sqrt (∫ _ : Ω, ‖c‖ ^ 2 ∂μ) = ‖c‖ := by
  rw [integral_const, probReal_univ, one_smul]
  exact Real.sqrt_sq (norm_nonneg c)

/-- Scaling by a real: `√(∫ ‖c • f‖²) = |c| √(∫ ‖f‖²)`. -/
private lemma sqrt_integral_smul_sq {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) (f : Ω → E) :
    Real.sqrt (∫ ω, ‖c • f ω‖ ^ 2 ∂μ) = |c| * Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) := by
  have h : ∀ ω, ‖c • f ω‖ ^ 2 = c ^ 2 * ‖f ω‖ ^ 2 := fun ω => by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp only [h]
  rw [integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- From `√(∫ ‖f‖²) ≤ B` with `0 ≤ B`, `∫ ‖f‖² ≤ B²`. -/
private lemma integral_sq_le_of_sqrt_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {E : Type}
    [NormedAddCommGroup E] (f : Ω → E) (B : ℝ) (h : Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) ≤ B) :
    ∫ ω, ‖f ω‖ ^ 2 ∂μ ≤ B ^ 2 := by
  have h0 : 0 ≤ ∫ ω, ‖f ω‖ ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  calc ∫ ω, ‖f ω‖ ^ 2 ∂μ = Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) ^ 2 := (Real.sq_sqrt h0).symm
    _ ≤ B ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

/-- From `∫ ‖f‖² ≤ B²` with `0 ≤ B`, `√(∫ ‖f‖²) ≤ B`. -/
private lemma sqrt_integral_le_of_sq_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {E : Type}
    [NormedAddCommGroup E] (f : Ω → E) (B : ℝ) (h : ∫ ω, ‖f ω‖ ^ 2 ∂μ ≤ B ^ 2) (hB : 0 ≤ B) :
    Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) ≤ B :=
  (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hB)

/-- The closed form of one dual-averaging iterate: from `k x = n a - S` with `k = n + ts` and
`n ≥ 1`, `x - a = -k⁻¹ (ts a + S)`. -/
private lemma sub_eq_neg_inv_smul_of_dualAveraging {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a x S : E)
    (n ts : ℕ) (hn : 1 ≤ n) (hd : ((n + ts : ℕ) : ℝ) • x = (n : ℝ) • a - S) :
    x - a = -((((n + ts : ℕ) : ℝ))⁻¹ • ((ts : ℝ) • a + S)) := by
  have hK : ((n + ts : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : (n : ℝ) + (ts : ℝ) = ((n + ts : ℕ) : ℝ) := (Nat.cast_add n ts).symm
  have hA : (((n + ts : ℕ) : ℝ))⁻¹ • ((n : ℝ) • a + (ts : ℝ) • a) = a := by
    rw [← add_smul, hsum, inv_smul_smul₀ hK]
  have hx : x = (((n + ts : ℕ) : ℝ))⁻¹ • ((n : ℝ) • a - S) := by
    rw [← hd, inv_smul_smul₀ hK]
  have e : (((n + ts : ℕ) : ℝ))⁻¹ • ((n : ℝ) • a - S)
      + (((n + ts : ℕ) : ℝ))⁻¹ • ((ts : ℝ) • a + S)
      = (((n + ts : ℕ) : ℝ))⁻¹ • ((n : ℝ) • a + (ts : ℝ) • a) := by
    rw [← smul_add]
    congr 1
    abel
  have h2 : (((n + ts : ℕ) : ℝ))⁻¹ • ((n : ℝ) • a - S)
      = a - (((n + ts : ℕ) : ℝ))⁻¹ • ((ts : ℝ) • a + S) := by
    rw [eq_sub_iff_add_eq, e, hA]
  rw [hx, h2]
  abel

/-- The moments of the dual-averaging iterate: `X t` is square integrable,
`E ‖X t - a‖² ≤ max (‖a‖, ν)²` and `E ‖X t - a + γ t‖² ≤ (2 max (‖a‖, ν))²`. -/
theorem memLp_and_integral_sq_le_of_dualAverage : SgdMomentSpec := by
  intro Ω _ μ _ E _ _ a ν ts X γ hν h1 hrec hγ hγν
  have hM0 : 0 ≤ max ‖a‖ ν := le_trans hν (le_max_right _ _)
  have haM : ‖a‖ ≤ max ‖a‖ ν := le_max_left _ _
  have hνM : ν ≤ max ‖a‖ ν := le_max_right _ _
  have hA : ∀ t, 1 ≤ t → MemLp (fun ω => X t ω - a) 2 μ ∧
      Real.sqrt (∫ ω, ‖X t ω - a‖ ^ 2 ∂μ) ≤ max ‖a‖ ν := by
    intro t ht
    rcases (show t = 1 ∨ 2 ≤ t by omega) with rfl | ht2
    · have hfun : (fun ω => X 1 ω - a) = fun _ : Ω => -a :=
        funext fun ω => by rw [h1 ω, zero_sub]
      refine ⟨by rw [hfun]; exact memLp_const _, ?_⟩
      have hc : ∫ ω, ‖X 1 ω - a‖ ^ 2 ∂μ = ∫ _ : Ω, ‖a‖ ^ 2 ∂μ := by
        simp only [h1, zero_sub, norm_neg]
      rw [hc, sqrt_integral_const_sq a]
      exact haM
    · obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
      have hn : 1 ≤ n := by omega
      have hK0 : (0 : ℝ) < ((n + ts : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < n + ts by omega)
      have hpt : ∀ ω, X (n + 1) ω - a =
          -((((n + ts : ℕ) : ℝ))⁻¹ • ((ts : ℝ) • a + ∑ s ∈ Finset.Icc 1 n, γ s ω)) := by
        intro ω
        have hd : ((n + ts : ℕ) : ℝ) • X (n + 1) ω = (n : ℝ) • a - ∑ s ∈ Finset.Icc 1 n, γ s ω :=
          smul_iterate_eq_dualAverage E a (fun t => γ t ω) (fun t => X t ω) ts (h1 ω)
            (fun t ht => hrec t ht ω) n hn
        exact sub_eq_neg_inv_smul_of_dualAveraging a (X (n + 1) ω) _ n ts hn hd
      have hcK : (((n + ts : ℕ) : ℝ))⁻¹ * ((n + ts : ℕ) : ℝ) = 1 := inv_mul_cancel₀ hK0.ne'
      have hc0 : 0 < (((n + ts : ℕ) : ℝ))⁻¹ := inv_pos.mpr hK0
      have hKe : ((n + ts : ℕ) : ℝ) = (ts : ℝ) + n := by push_cast; ring
      have hts0 : (0 : ℝ) ≤ ts := Nat.cast_nonneg ts
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      set c : ℝ := (((n + ts : ℕ) : ℝ))⁻¹ with hc
      have hcK' : c * ((ts : ℝ) + n) = 1 := by rw [← hKe]; exact hcK
      have hsplit : ∀ ω, X (n + 1) ω - a =
          (-c) • ((ts : ℝ) • a) + (-c) • ∑ s ∈ Finset.Icc 1 n, γ s ω := by
        intro ω
        rw [hpt ω]
        module
      have hS : MemLp (fun ω => ∑ s ∈ Finset.Icc 1 n, γ s ω) 2 μ :=
        memLp_finsetSum _ fun i _ => hγ i
      have hf2 : MemLp (fun ω => (-c) • ∑ s ∈ Finset.Icc 1 n, γ s ω) 2 μ := hS.const_smul (-c)
      have hf1 : MemLp (fun _ : Ω => (-c) • ((ts : ℝ) • a)) 2 μ := memLp_const _
      have hXa : MemLp (fun ω => X (n + 1) ω - a) 2 μ := by
        have hfun : (fun ω => X (n + 1) ω - a) =
            fun ω => (-c) • ((ts : ℝ) • a) + (-c) • ∑ s ∈ Finset.Icc 1 n, γ s ω :=
          funext hsplit
        rw [hfun]
        exact hf1.add hf2
      refine ⟨hXa, ?_⟩
      have h2 : Real.sqrt (∫ ω, ‖(-c) • ((ts : ℝ) • a) + (-c) • ∑ s ∈ Finset.Icc 1 n, γ s ω‖ ^ 2 ∂μ) ≤
          Real.sqrt (∫ _ : Ω, ‖(-c) • ((ts : ℝ) • a)‖ ^ 2 ∂μ) +
            Real.sqrt (∫ ω, ‖(-c) • ∑ s ∈ Finset.Icc 1 n, γ s ω‖ ^ 2 ∂μ) :=
        sqrt_integral_add_sq_le _ _ hf1 hf2
      have hf1n : Real.sqrt (∫ _ : Ω, ‖(-c) • ((ts : ℝ) • a)‖ ^ 2 ∂μ) = c * ((ts : ℝ) * ‖a‖) := by
        rw [sqrt_integral_const_sq, norm_smul, norm_smul, norm_neg, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos hc0, abs_of_nonneg hts0]
      have hf2n : Real.sqrt (∫ ω, ‖(-c) • ∑ s ∈ Finset.Icc 1 n, γ s ω‖ ^ 2 ∂μ) =
          c * Real.sqrt (∫ ω, ‖∑ s ∈ Finset.Icc 1 n, γ s ω‖ ^ 2 ∂μ) := by
        rw [sqrt_integral_smul_sq, abs_neg, abs_of_pos hc0]
      have hSn : Real.sqrt (∫ ω, ‖∑ s ∈ Finset.Icc 1 n, γ s ω‖ ^ 2 ∂μ) ≤ n * ν := by
        calc Real.sqrt (∫ ω, ‖∑ s ∈ Finset.Icc 1 n, γ s ω‖ ^ 2 ∂μ)
            ≤ ∑ i ∈ Finset.Icc 1 n, Real.sqrt (∫ ω, ‖γ i ω‖ ^ 2 ∂μ) :=
              sqrt_integral_sum_sq_le μ _ γ (fun i _ => hγ i)
          _ ≤ ∑ _i ∈ Finset.Icc 1 n, ν :=
              Finset.sum_le_sum fun i _ => sqrt_integral_le_of_sq_le (γ i) ν (hγν i) hν
          _ = n * ν := by simp
      have hin : (ts : ℝ) * ‖a‖ + (n : ℝ) * ν ≤ ((ts : ℝ) + n) * max ‖a‖ ν := by
        nlinarith [mul_le_mul_of_nonneg_left haM hts0, mul_le_mul_of_nonneg_left hνM hn0]
      have hb : c * ((ts : ℝ) * ‖a‖) + c * ((n : ℝ) * ν) ≤ max ‖a‖ ν := by
        calc c * ((ts : ℝ) * ‖a‖) + c * ((n : ℝ) * ν)
            = c * ((ts : ℝ) * ‖a‖ + (n : ℝ) * ν) := by ring
          _ ≤ c * (((ts : ℝ) + n) * max ‖a‖ ν) := mul_le_mul_of_nonneg_left hin hc0.le
          _ = (c * ((ts : ℝ) + n)) * max ‖a‖ ν := by ring
          _ = max ‖a‖ ν := by rw [hcK', one_mul]
      have hfin := mul_le_mul_of_nonneg_left hSn hc0.le
      rw [hf1n, hf2n] at h2
      simp only [hsplit]
      linarith
  intro t ht
  obtain ⟨hXa, hN⟩ := hA t ht
  have hXm : MemLp (X t) 2 μ := by
    have h : MemLp (fun ω => X t ω - a + a) 2 μ := hXa.add (memLp_const a)
    simpa using h
  refine ⟨hXm, integral_sq_le_of_sqrt_le (fun ω => X t ω - a) _ hN, ?_⟩
  have h2 : Real.sqrt (∫ ω, ‖X t ω - a + γ t ω‖ ^ 2 ∂μ) ≤
      Real.sqrt (∫ ω, ‖X t ω - a‖ ^ 2 ∂μ) + Real.sqrt (∫ ω, ‖γ t ω‖ ^ 2 ∂μ) :=
    sqrt_integral_add_sq_le _ _ hXa (hγ t)
  have hfinal : Real.sqrt (∫ ω, ‖X t ω - a + γ t ω‖ ^ 2 ∂μ) ≤ 2 * max ‖a‖ ν := by
    have := sqrt_integral_le_of_sq_le (γ t) ν (hγν t) hν
    linarith
  exact integral_sq_le_of_sqrt_le (fun ω => X t ω - a + γ t ω) (2 * max ‖a‖ ν) hfinal

/-- The inner product of two square-integrable functions is integrable. -/
private lemma integrable_inner_of_memLp {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f g : Ω → E) (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : Integrable (fun ω => ⟪f ω, g ω⟫) μ := by
  have hb : Integrable (fun ω => (‖f ω‖ ^ 2 + ‖g ω‖ ^ 2) / 2) μ :=
    ((hf.norm.integrable_sq).add (hg.norm.integrable_sq)).div_const 2
  refine Integrable.mono' hb (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (ae_of_all μ fun ω => ?_)
  have h1 : ‖⟪f ω, g ω⟫‖ ≤ ‖f ω‖ * ‖g ω‖ := norm_inner_le_norm _ _
  nlinarith [h1, sq_nonneg (‖f ω‖ - ‖g ω‖)]

/-- Expansion of one step: `‖u - τ⁻¹ • w‖² = ‖u‖² - (2/τ) ⟪w, u⟫ + ‖w‖²/τ²`. -/
private lemma norm_sub_inv_smul_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u w : E) (τ : ℝ) : ‖u - τ⁻¹ • w‖ ^ 2 = ‖u‖ ^ 2 - 2 / τ * ⟪w, u⟫ + 1 / τ ^ 2 * ‖w‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_comm u w]
  ring

/-- The subgradient inequality with the polarization identity: for the step direction
`z - a + G z`, `⟪z - a + G z, z - x⟫ ≥ Ψ z - Ψ x + ‖z - x‖²/2` with `Ψ z = ‖z - a‖²/2 + ψ z`. -/
private lemma bracket_le_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E → ℝ) (G : E → E) (a x z : E) (hsub : ∀ y w, ψ y + ⟪G y, w - y⟫ ≤ ψ w) :
    (1 / 2) * ‖z - a‖ ^ 2 + ψ z - ((1 / 2) * ‖x - a‖ ^ 2 + ψ x) + (1 / 2) * ‖z - x‖ ^ 2 ≤
      ⟪z - a + G z, z - x⟫ := by
  have hs := hsub z x
  have hneg : ⟪G z, x - z⟫ = -⟪G z, z - x⟫ := by rw [← inner_neg_right, neg_sub]
  have h := norm_sub_sq_real (z - a) (z - x)
  have e : z - a - (z - x) = x - a := by abel
  rw [e] at h
  rw [inner_add_left]
  linarith

/-- The pointwise half-square bound at the minimiser `Y` of `Ψ`:
`‖z - Y‖²/2 ≤ Ψ z - Ψ Y` with `Ψ z = ‖z - a‖²/2 + ψ z`. -/
private lemma half_sq_le_sub_of_minimiser {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ψ : E → ℝ) (a Y z : E)
    (hmin : ∀ w, ψ Y + ⟪a - Y, w - Y⟫ ≤ ψ w) :
    (1 / 2) * ‖z - Y‖ ^ 2 ≤ ((1 / 2) * ‖z - a‖ ^ 2 + ψ z) - ((1 / 2) * ‖Y - a‖ ^ 2 + ψ Y) := by
  have hs := hmin z
  have h := norm_sub_sq_real (z - Y) (a - Y)
  have e : z - Y - (a - Y) = z - a := by abel
  rw [e] at h
  have h2 : ‖Y - a‖ = ‖a - Y‖ := by rw [← neg_sub, norm_neg]
  have h2sq : ‖Y - a‖ ^ 2 = ‖a - Y‖ ^ 2 := by rw [h2]
  have hc : ⟪a - Y, z - Y⟫ = ⟪z - Y, a - Y⟫ := real_inner_comm (z - Y) (a - Y)
  linarith

/-- One step of stochastic gradient descent on `Ψ = ‖· - a‖²/2 + ψ` in expectation. -/
theorem integral_sq_sub_le_of_sgd_step : SgdStepSpec := by
  intro Ω _ μ _ E _ _ ψ G a x τ X X' γ hτ hsub hstep hX hγ hGX hψm horth
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hτ2 : 0 ≤ 2 / τ := div_nonneg (by norm_num) hτ.le
  have hXx : MemLp (fun ω => X ω - x) 2 μ := hX.sub (memLp_const x)
  have hXa : MemLp (fun ω => X ω - a) 2 μ := hX.sub (memLp_const a)
  have hĝ : MemLp (fun ω => X ω - a + γ ω) 2 μ := hXa.add hγ
  have hgG : MemLp (fun ω => γ ω - G (X ω)) 2 μ := hγ.sub hGX
  have hGx : MemLp (fun _ : Ω => G x) 2 μ := memLp_const _
  have hK1m : MemLp (fun ω => X ω - a + G (X ω)) 2 μ := hXa.add hGX
  -- integrability of ψ ∘ X, sandwiched between two integrable subgradient bounds
  have hL : Integrable (fun ω => ψ x + ⟪G x, X ω - x⟫) μ :=
    (integrable_const _).add (integrable_inner_of_memLp _ _ hGx hXx)
  have hU : Integrable (fun ω => ψ x + ⟪G (X ω), X ω - x⟫) μ :=
    (integrable_const _).add (integrable_inner_of_memLp _ _ hGX hXx)
  have hψint : Integrable (fun ω => ψ (X ω)) μ := by
    refine Integrable.mono' (hL.abs.add hU.abs) hψm (ae_of_all μ fun ω => ?_)
    show ‖ψ (X ω)‖ ≤ |ψ x + ⟪G x, X ω - x⟫| + |ψ x + ⟪G (X ω), X ω - x⟫|
    have h1 : ψ x + ⟪G x, X ω - x⟫ ≤ ψ (X ω) := hsub x (X ω)
    have h2 : ψ (X ω) ≤ ψ x + ⟪G (X ω), X ω - x⟫ := by
      have hs := hsub (X ω) x
      have hneg : ⟪G (X ω), x - X ω⟫ = -⟪G (X ω), X ω - x⟫ := by
        rw [← inner_neg_right, neg_sub]
      linarith
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le (ψ x + ⟪G x, X ω - x⟫), abs_nonneg (ψ x + ⟪G (X ω), X ω - x⟫)]
    · linarith [le_abs_self (ψ x + ⟪G (X ω), X ω - x⟫), abs_nonneg (ψ x + ⟪G x, X ω - x⟫)]
  refine ⟨hψint, ?_⟩
  have hXa2 : Integrable (fun ω => ‖X ω - a‖ ^ 2) μ := hXa.norm.integrable_sq
  have i1 : Integrable (fun ω => ‖X ω - x‖ ^ 2) μ := hXx.norm.integrable_sq
  have iK : Integrable (fun ω => ‖X ω - a + γ ω‖ ^ 2) μ := hĝ.norm.integrable_sq
  have iH : Integrable (fun ω => ⟪X ω - a + γ ω, X ω - x⟫) μ :=
    integrable_inner_of_memLp _ _ hĝ hXx
  have iK1 : Integrable (fun ω => ⟪X ω - a + G (X ω), X ω - x⟫) μ :=
    integrable_inner_of_memLp _ _ hK1m hXx
  have iK2 : Integrable (fun ω => ⟪γ ω - G (X ω), X ω - x⟫) μ :=
    integrable_inner_of_memLp _ _ hgG hXx
  have iPa : Integrable (fun ω => (1 / 2) * ‖X ω - a‖ ^ 2 + ψ (X ω)) μ :=
    (hXa2.const_mul (1 / 2)).add hψint
  have iP : Integrable (fun ω => (1 / 2) * ‖X ω - a‖ ^ 2 + ψ (X ω)
      - ((1 / 2) * ‖x - a‖ ^ 2 + ψ x) + (1 / 2) * ‖X ω - x‖ ^ 2) μ :=
    (iPa.sub (integrable_const _)).add (i1.const_mul (1 / 2))
  -- the pointwise expansion of the squared step
  have hpt1 : ∀ ω, ‖X' ω - x‖ ^ 2 = ‖X ω - x‖ ^ 2 - 2 / τ * ⟪X ω - a + γ ω, X ω - x⟫
      + 1 / τ ^ 2 * ‖X ω - a + γ ω‖ ^ 2 := by
    intro ω
    have e : X' ω - x = (X ω - x) - τ⁻¹ • (X ω - a + γ ω) := by
      rw [hstep ω]
      abel
    rw [e]
    exact norm_sub_inv_smul_sq _ _ τ
  have hmain : ∫ ω, ‖X' ω - x‖ ^ 2 ∂μ = (∫ ω, ‖X ω - x‖ ^ 2 ∂μ)
      - 2 / τ * ∫ ω, ⟪X ω - a + γ ω, X ω - x⟫ ∂μ + 1 / τ ^ 2 * ∫ ω, ‖X ω - a + γ ω‖ ^ 2 ∂μ := by
    rw [show (fun ω => ‖X' ω - x‖ ^ 2) = fun ω => ‖X ω - x‖ ^ 2
        - 2 / τ * ⟪X ω - a + γ ω, X ω - x⟫ + 1 / τ ^ 2 * ‖X ω - a + γ ω‖ ^ 2 from funext hpt1]
    have iA1 : Integrable (fun ω => ‖X ω - x‖ ^ 2 - 2 / τ * ⟪X ω - a + γ ω, X ω - x⟫) μ :=
      i1.sub (iH.const_mul (2 / τ))
    rw [integral_add iA1 (iK.const_mul (1 / τ ^ 2)), integral_sub i1 (iH.const_mul (2 / τ)),
      integral_const_mul, integral_const_mul]
  -- the noise term has mean zero, the rest is bounded below by the subgradient inequality
  have hiH : ∫ ω, ⟪X ω - a + γ ω, X ω - x⟫ ∂μ = ∫ ω, ⟪X ω - a + G (X ω), X ω - x⟫ ∂μ := by
    have hsplit : (fun ω => ⟪X ω - a + γ ω, X ω - x⟫) = fun ω =>
        ⟪X ω - a + G (X ω), X ω - x⟫ + ⟪γ ω - G (X ω), X ω - x⟫ := by
      funext ω
      rw [← inner_add_left]
      congr 1
      abel
    rw [hsplit, integral_add iK1 iK2, horth, add_zero]
  have hPint : ∫ ω, ((1 / 2) * ‖X ω - a‖ ^ 2 + ψ (X ω)
      - ((1 / 2) * ‖x - a‖ ^ 2 + ψ x) + (1 / 2) * ‖X ω - x‖ ^ 2) ∂μ =
      (∫ ω, ((1 / 2) * ‖X ω - a‖ ^ 2 + ψ (X ω)) ∂μ) - ((1 / 2) * ‖x - a‖ ^ 2 + ψ x)
        + (1 / 2) * ∫ ω, ‖X ω - x‖ ^ 2 ∂μ := by
    have iPb : Integrable (fun ω => (1 / 2) * ‖X ω - a‖ ^ 2 + ψ (X ω)
        - ((1 / 2) * ‖x - a‖ ^ 2 + ψ x)) μ :=
      iPa.sub (integrable_const _)
    rw [integral_add iPb (i1.const_mul (1 / 2)), integral_sub iPa (integrable_const _),
      integral_const, integral_const_mul]
    simp
  have hiPle : ∫ ω, ((1 / 2) * ‖X ω - a‖ ^ 2 + ψ (X ω)
      - ((1 / 2) * ‖x - a‖ ^ 2 + ψ x) + (1 / 2) * ‖X ω - x‖ ^ 2) ∂μ ≤
      ∫ ω, ⟪X ω - a + G (X ω), X ω - x⟫ ∂μ :=
    integral_mono iP iK1 (fun ω => bracket_le_inner ψ G a x (X ω) hsub)
  have hb : 2 / τ * ∫ ω, ((1 / 2) * ‖X ω - a‖ ^ 2 + ψ (X ω)
      - ((1 / 2) * ‖x - a‖ ^ 2 + ψ x) + (1 / 2) * ‖X ω - x‖ ^ 2) ∂μ ≤
      2 / τ * ∫ ω, ⟪X ω - a + G (X ω), X ω - x⟫ ∂μ :=
    mul_le_mul_of_nonneg_left hiPle hτ2
  rw [hPint] at hb
  rw [hmain, hiH]
  linarith

/-- The one-step rate inequality on reals: `R' ≤ R - (2/τ)(B + R/2) + K/τ²`, `R/2 ≤ B`, `K ≤ G`
give `R' ≤ (1 - 2/τ) R + G/τ²`. -/
private lemma rate_step_alg (τ R R' B K G : ℝ) (hτ : 0 < τ) (hB : 1 / 2 * R ≤ B)
    (hstep : R' ≤ R - 2 / τ * (B + 1 / 2 * R) + 1 / τ ^ 2 * K) (hK : K ≤ G) :
    R' ≤ (1 - 2 / τ) * R + G / τ ^ 2 := by
  have hτ2 : 0 ≤ 2 / τ := div_nonneg (by norm_num) hτ.le
  have h1 : 2 / τ * R ≤ 2 / τ * (B + 1 / 2 * R) := mul_le_mul_of_nonneg_left (by linarith) hτ2
  have h2 : 1 / τ ^ 2 * K ≤ 1 / τ ^ 2 * G := mul_le_mul_of_nonneg_left hK (by positivity)
  have e1 : (1 - 2 / τ) * R = R - 2 / τ * R := by ring
  have e2 : G / τ ^ 2 = 1 / τ ^ 2 * G := by ring
  rw [e1, e2]
  linarith

/-- The one-step regret inequality on reals, multiplied through by `τ/2`. -/
private lemma regret_step_alg (τ R R' D K G : ℝ) (hτ : 0 < τ)
    (hstep : R' ≤ R - 2 / τ * (D + 1 / 2 * R) + 1 / τ ^ 2 * K) (hK : K ≤ G) :
    D ≤ (τ - 1) / 2 * R - τ / 2 * R' + G / (2 * τ) := by
  have hτ0 : τ ≠ 0 := hτ.ne'
  have h1 : τ / 2 * R' ≤ τ / 2 * (R - 2 / τ * (D + 1 / 2 * R) + 1 / τ ^ 2 * K) :=
    mul_le_mul_of_nonneg_left hstep (div_nonneg hτ.le (by norm_num))
  have e : τ / 2 * (R - 2 / τ * (D + 1 / 2 * R) + 1 / τ ^ 2 * K)
      = τ / 2 * R - (D + 1 / 2 * R) + 1 / (2 * τ) * K := by
    field_simp
  have h2 : 1 / (2 * τ) * K ≤ 1 / (2 * τ) * G :=
    mul_le_mul_of_nonneg_left hK (div_nonneg (by norm_num) (by linarith))
  have e2 : G / (2 * τ) = 1 / (2 * τ) * G := by ring
  rw [e] at h1
  rw [e2]
  linarith

/-- Strongly convex stochastic gradient descent in expectation: the rate at the minimiser `Y`
of `Ψ` and the regret against every `x`. -/
theorem sgd_rate_and_regret : SgdSpec := by
  intro Ω _ μ _ E _ _ ψ G a Y ν ts X γ hν hsub hmin h1 hrec hγ hγν hGm hψm horth
  have hmom := memLp_and_integral_sq_le_of_dualAverage Ω μ E a ν ts X γ hν h1 hrec hγ hγν
  have hτpos : ∀ t : ℕ, 1 ≤ t → (0 : ℝ) < ((t + ts : ℕ) : ℝ) := fun t ht =>
    by exact_mod_cast (show 0 < t + ts by omega)
  -- one step of SGD at any point `z`
  have hstepGen : ∀ t, 1 ≤ t → ∀ z : E, Integrable (fun ω => ψ (X t ω)) μ ∧
      ∫ ω, ‖X (t + 1) ω - z‖ ^ 2 ∂μ ≤ ∫ ω, ‖X t ω - z‖ ^ 2 ∂μ
        - 2 / ((t + ts : ℕ) : ℝ) * (∫ ω, ((1 / 2) * ‖X t ω - a‖ ^ 2 + ψ (X t ω)) ∂μ
            - ((1 / 2) * ‖z - a‖ ^ 2 + ψ z) + (1 / 2) * ∫ ω, ‖X t ω - z‖ ^ 2 ∂μ)
        + 1 / ((t + ts : ℕ) : ℝ) ^ 2 * ∫ ω, ‖X t ω - a + γ t ω‖ ^ 2 ∂μ := fun t ht z =>
    integral_sq_sub_le_of_sgd_step Ω μ E ψ G a z _ (X t) (X (t + 1)) (γ t) (hτpos t ht) hsub
      (hrec t ht) (hmom t ht).1 (hγ t) (hGm t ht) (hψm t ht) (horth t ht z)
  -- the minimiser of `Ψ` makes `Ψ - Ψ Y` dominate half the squared distance
  have hB : ∀ t, 1 ≤ t → 1 / 2 * ∫ ω, ‖X t ω - Y‖ ^ 2 ∂μ ≤
      ∫ ω, ((1 / 2) * ‖X t ω - a‖ ^ 2 + ψ (X t ω)) ∂μ - ((1 / 2) * ‖Y - a‖ ^ 2 + ψ Y) := by
    intro t ht
    have hXY : MemLp (fun ω => X t ω - Y) 2 μ := (hmom t ht).1.sub (memLp_const Y)
    have iXY : Integrable (fun ω => ‖X t ω - Y‖ ^ 2) μ := hXY.norm.integrable_sq
    have hXa : MemLp (fun ω => X t ω - a) 2 μ := (hmom t ht).1.sub (memLp_const a)
    have iXa : Integrable (fun ω => ‖X t ω - a‖ ^ 2) μ := hXa.norm.integrable_sq
    have hψi : Integrable (fun ω => ψ (X t ω)) μ := (hstepGen t ht Y).1
    have iPa : Integrable (fun ω => (1 / 2) * ‖X t ω - a‖ ^ 2 + ψ (X t ω)) μ :=
      (iXa.const_mul (1 / 2)).add hψi
    have iPb : Integrable (fun ω => (1 / 2) * ‖X t ω - a‖ ^ 2 + ψ (X t ω)
        - ((1 / 2) * ‖Y - a‖ ^ 2 + ψ Y)) μ :=
      iPa.sub (integrable_const _)
    have key : ∫ ω, (1 / 2) * ‖X t ω - Y‖ ^ 2 ∂μ ≤
        ∫ ω, ((1 / 2) * ‖X t ω - a‖ ^ 2 + ψ (X t ω) - ((1 / 2) * ‖Y - a‖ ^ 2 + ψ Y)) ∂μ :=
      integral_mono (iXY.const_mul (1 / 2)) iPb
        (fun ω => half_sq_le_sub_of_minimiser ψ a Y (X t ω) hmin)
    rw [integral_const_mul, integral_sub iPa (integrable_const _), integral_const, probReal_univ,
      one_smul] at key
    exact key
  have hG0 : (0 : ℝ) ≤ (2 * max ‖a‖ ν) ^ 2 := sq_nonneg _
  have hGQ : (2 * max ‖a‖ ν) ^ 2 ≤ max ((2 * max ‖a‖ ν) ^ 2) ((ts : ℝ) * ‖Y‖ ^ 2) :=
    le_max_left _ _
  have hr0 : ∀ t, 0 ≤ ∫ ω, ‖X t ω - Y‖ ^ 2 ∂μ := fun t => integral_nonneg fun ω => sq_nonneg _
  have hY1 : ∫ ω, ‖X 1 ω - Y‖ ^ 2 ∂μ = ‖Y‖ ^ 2 := by simp [h1]
  have hr1 : (ts : ℝ) * ∫ ω, ‖X 1 ω - Y‖ ^ 2 ∂μ ≤
      max ((2 * max ‖a‖ ν) ^ 2) ((ts : ℝ) * ‖Y‖ ^ 2) := by
    rw [hY1]
    exact le_max_right _ _
  have hrec' : ∀ t, 1 ≤ t → ∫ ω, ‖X (t + 1) ω - Y‖ ^ 2 ∂μ ≤
      (1 - 2 / ((t + ts : ℕ) : ℝ)) * ∫ ω, ‖X t ω - Y‖ ^ 2 ∂μ
        + (2 * max ‖a‖ ν) ^ 2 / ((t + ts : ℕ) : ℝ) ^ 2 := fun t ht =>
    rate_step_alg _ _ _ _ _ _ (hτpos t ht) (hB t ht) (hstepGen t ht Y).2 (hmom t ht).2.2
  have hrate : ∀ t, 1 ≤ t → ∫ ω, ‖X (t + 1) ω - Y‖ ^ 2 ∂μ ≤
      max ((2 * max ‖a‖ ν) ^ 2) ((ts : ℝ) * ‖Y‖ ^ 2) / ((t + ts : ℕ) : ℝ) :=
    le_div_of_sgd_recursion (fun t => ∫ ω, ‖X t ω - Y‖ ^ 2 ∂μ) ((2 * max ‖a‖ ν) ^ 2)
      (max ((2 * max ‖a‖ ν) ^ 2) ((ts : ℝ) * ‖Y‖ ^ 2)) ts hG0 hGQ hr0 hr1 hrec'
  refine ⟨hrate, fun t ht => (hstepGen t ht Y).1, fun N x => ?_⟩
  have hρ0 : ∀ t, 0 ≤ ∫ ω, ‖X t ω - x‖ ^ 2 ∂μ := fun t => integral_nonneg fun ω => sq_nonneg _
  have hρ1 : ∫ ω, ‖X 1 ω - x‖ ^ 2 ∂μ = ‖x‖ ^ 2 := by simp [h1]
  have hd : ∀ t, 1 ≤ t →
      (∫ ω, ((1 / 2) * ‖X t ω - a‖ ^ 2 + ψ (X t ω)) ∂μ - ((1 / 2) * ‖x - a‖ ^ 2 + ψ x))
        ≤ ((((t + ts : ℕ) : ℝ)) - 1) / 2 * ∫ ω, ‖X t ω - x‖ ^ 2 ∂μ
          - ((t + ts : ℕ) : ℝ) / 2 * ∫ ω, ‖X (t + 1) ω - x‖ ^ 2 ∂μ
          + (2 * max ‖a‖ ν) ^ 2 / (2 * ((t + ts : ℕ) : ℝ)) := fun t ht =>
    regret_step_alg _ _ _ _ _ _ (hτpos t ht) (hstepGen t ht x).2 (hmom t ht).2.2
  have hsum : ∑ t ∈ Finset.Icc 1 N,
      (∫ ω, ((1 / 2) * ‖X t ω - a‖ ^ 2 + ψ (X t ω)) ∂μ - ((1 / 2) * ‖x - a‖ ^ 2 + ψ x))
        ≤ (ts : ℝ) / 2 * (∫ ω, ‖X 1 ω - x‖ ^ 2 ∂μ) + (2 * max ‖a‖ ν) ^ 2 / 2 * (1 + Real.log N) :=
    sum_le_of_sgd_regret
      (fun t => ∫ ω, ((1 / 2) * ‖X t ω - a‖ ^ 2 + ψ (X t ω)) ∂μ - ((1 / 2) * ‖x - a‖ ^ 2 + ψ x))
      (fun t => ∫ ω, ‖X t ω - x‖ ^ 2 ∂μ) ((2 * max ‖a‖ ν) ^ 2) ts N hG0 hρ0 hd
  rw [hρ1] at hsum
  exact hsum

end BcoDim.Lib
