/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Conc.Bernstein
public import BcoDim.Width.MGF
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Bernstein's inequality over a finite family, and the Gaussian numbers of Lemma C.2 of the paper

Lemma C.2 of the paper applies the Bernstein inequality of the paper (`Conc.bernstein_psi1N`,
frozen increments with a conditional `ψ₁` bound under the law `ν_t` of the round) to finitely many families at once,
with `log(1/δ) = L`:

* `bernstein_unionN`: `P(∃ i ∈ I, 66 α_i (N L)^{1/2} ≤ Σ_{t<N} (g_i - E g_i)) ≤ |I| e^{-L}` for `0 ≤ L ≤ N` (at
  `L ≤ N` the maximum in Bernstein's threshold is the square-root term);
* `bernstein_union_absN`: the same for `|Σ_{t<N} (g_i - E g_i)|`, with `2 |I| e^{-L}`.

The numbers of a standard Gaussian `G` that Lemma C.2 of the paper reads:

* `integral_exp_sq_add_one_div_five_le`: `E exp((c² G² + 1)/5) ≤ 2` for `|c| ≤ 1` (the `ψ₁` bound of the relative
  step of the precision, Step 1 (b));
* `integral_abs_sq_sub_one_gaussianReal_le`: `E|G² - 1| = 4 φ(1) ≤ 0.97` (Step 1 (d); `φ` the standard density),
  by `|g² - 1| = (g² - 1) + 2 (1 - g²)_+` and the derivative `(g e^{-g²/2})' = (1 - g²) e^{-g²/2}`.

The Bernstein inequality of LMLExplore (`LMLExplore.Probability.Moments.Bernstein`) is for independent bounded
summands, and its Freedman inequality for bounded martingale differences pays `b L / 3` with `b` the sup bound
`ȳ = κλ D_max (W_max² + 1)`, larger than the `ε_B` of `LGPar.SizeOK`; the conditional `ψ₁` form is the one the
constants of (K3), (K4) are written for.
-/

open MeasureTheory ProbabilityTheory Real Finset
open BcoDim.Anchor

namespace BcoDim.Width

/-! ## The family form -/

section Family

variable {Ω β : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace β] {F : Filtration ℕ m0}
  {U : ℕ → Ω → β} {ν : ℕ → Measure β} [hν : ∀ t, IsProbabilityMeasure (ν t)]

/-- At `L ≤ N` the threshold of Bernstein's inequality is the square-root term. -/
theorem bernstein_threshold_le {α L : ℝ} (hα : 0 < α) (hL : 0 ≤ L) {N : ℕ} (hLN : L ≤ N) :
    66 * max (α * √(N * L)) (α * L) ≤ 66 * α * √(N * L) := by
  have h : L ≤ √(N * L) := by
    calc L = √(L ^ 2) := (sqrt_sq hL).symm
      _ ≤ √(N * L) := sqrt_le_sqrt (by nlinarith)
  rw [max_eq_left (mul_le_mul_of_nonneg_left h hα.le), mul_assoc]

theorem log_one_div_exp_neg (L : ℝ) : log (1 / exp (-L)) = L := by
  rw [one_div, ← exp_neg, neg_neg, log_exp]

/-- **Bernstein over a finite family**, upper tail, under the law `ν t` of `U t` at round `t`. -/
theorem bernstein_unionN {ι : Type*} (I : Finset ι)
    (hU : ∀ t, Measurable[F (t + 1)] (U t))
    (hind : ∀ t, Indep (F t) (MeasurableSpace.comap (U t) inferInstance) μ)
    (hlaw : ∀ t, μ.map (U t) = ν t)
    {g : ι → ℕ → Ω × β → ℝ} (hg : ∀ i t, Measurable[(F t).prod inferInstance] (g i t))
    {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    (hpsi : ∀ i t ω, ∫⁻ u, ENNReal.ofReal (exp (|g i t (ω, u)| / α i)) ∂(ν t) ≤ 2)
    (N : ℕ) {L : ℝ} (hL : 0 ≤ L) (hLN : L ≤ N) :
    μ {ω | ∃ i ∈ I, 66 * α i * √(N * L) ≤
        ∑ t ∈ range N, (g i t (ω, U t ω) - ∫ u, g i t (ω, u) ∂(ν t))} ≤
      ENNReal.ofReal (I.card * exp (-L)) := by
  have hδ0 : 0 < exp (-L) := exp_pos _
  have hδ1 : exp (-L) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have hset : {ω | ∃ i ∈ I, 66 * α i * √(N * L) ≤
        ∑ t ∈ range N, (g i t (ω, U t ω) - ∫ u, g i t (ω, u) ∂(ν t))} ⊆
      ⋃ i ∈ I, {ω | 66 * max (α i * √(N * log (1 / exp (-L)))) (α i * log (1 / exp (-L))) ≤
        ∑ t ∈ range N, (g i t (ω, U t ω) - ∫ u, g i t (ω, u) ∂(ν t))} := by
    intro ω hω
    obtain ⟨i, hi, h⟩ := hω
    simp only [Set.mem_iUnion]
    refine ⟨i, hi, ?_⟩
    simp only [Set.mem_ofPred_eq, log_one_div_exp_neg]
    exact (bernstein_threshold_le (hα i) hL hLN).trans h
  calc _ ≤ _ := measure_mono hset
    _ ≤ ∑ i ∈ I, μ {ω | 66 * max (α i * √(N * log (1 / exp (-L)))) (α i * log (1 / exp (-L))) ≤
        ∑ t ∈ range N, (g i t (ω, U t ω) - ∫ u, g i t (ω, u) ∂(ν t))} := measure_biUnion_finset_le I _
    _ ≤ ∑ _i ∈ I, ENNReal.ofReal (exp (-L)) :=
        sum_le_sum fun i _ => Conc.bernstein_psi1N hU hind hlaw (hg i) (hα i) (hpsi i) N hδ0 hδ1
    _ = ENNReal.ofReal (I.card * exp (-L)) := by
        rw [sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- **Bernstein over a finite family**, both tails, under the law `ν t` of `U t` at round `t`. -/
theorem bernstein_union_absN {ι : Type*} (I : Finset ι)
    (hU : ∀ t, Measurable[F (t + 1)] (U t))
    (hind : ∀ t, Indep (F t) (MeasurableSpace.comap (U t) inferInstance) μ)
    (hlaw : ∀ t, μ.map (U t) = ν t)
    {g : ι → ℕ → Ω × β → ℝ} (hg : ∀ i t, Measurable[(F t).prod inferInstance] (g i t))
    {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    (hpsi : ∀ i t ω, ∫⁻ u, ENNReal.ofReal (exp (|g i t (ω, u)| / α i)) ∂(ν t) ≤ 2)
    (N : ℕ) {L : ℝ} (hL : 0 ≤ L) (hLN : L ≤ N) :
    μ {ω | ∃ i ∈ I, 66 * α i * √(N * L) ≤
        |∑ t ∈ range N, (g i t (ω, U t ω) - ∫ u, g i t (ω, u) ∂(ν t))|} ≤
      ENNReal.ofReal (2 * I.card * exp (-L)) := by
  set g' : ι → ℕ → Ω × β → ℝ := fun i t p => -g i t p
  have hg' : ∀ i t, Measurable[(F t).prod inferInstance] (g' i t) := fun i t => (hg i t).neg
  have hpsi' : ∀ i t ω, ∫⁻ u, ENNReal.ofReal (exp (|g' i t (ω, u)| / α i)) ∂(ν t) ≤ 2 := by
    intro i t ω
    simpa only [g', abs_neg] using hpsi i t ω
  have hneg : ∀ i ω, ∑ t ∈ range N, (g' i t (ω, U t ω) - ∫ u, g' i t (ω, u) ∂(ν t)) =
      -∑ t ∈ range N, (g i t (ω, U t ω) - ∫ u, g i t (ω, u) ∂(ν t)) := by
    intro i ω
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun t _ => ?_
    simp only [g', integral_neg]
    ring
  have hset : {ω | ∃ i ∈ I, 66 * α i * √(N * L) ≤
        |∑ t ∈ range N, (g i t (ω, U t ω) - ∫ u, g i t (ω, u) ∂(ν t))|} ⊆
      {ω | ∃ i ∈ I, 66 * α i * √(N * L) ≤ ∑ t ∈ range N, (g i t (ω, U t ω) - ∫ u, g i t (ω, u) ∂(ν t))} ∪
      {ω | ∃ i ∈ I, 66 * α i * √(N * L) ≤ ∑ t ∈ range N, (g' i t (ω, U t ω) - ∫ u, g' i t (ω, u) ∂(ν t))} := by
    intro ω hω
    obtain ⟨i, hi, h⟩ := hω
    rcases le_abs'.1 h with h1 | h1
    · right
      refine ⟨i, hi, ?_⟩
      rw [hneg]
      linarith
    · left
      exact ⟨i, hi, h1⟩
  calc _ ≤ _ := measure_mono hset
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (I.card * exp (-L)) + ENNReal.ofReal (I.card * exp (-L)) :=
        add_le_add (bernstein_unionN I hU hind hlaw hg hα hpsi N hL hLN)
          (bernstein_unionN I hU hind hlaw hg' hα hpsi' N hL hLN)
    _ = ENNReal.ofReal (2 * I.card * exp (-L)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

end Family

/-! ## The Gaussian numbers -/

section Gauss

local notation "γ₁" => gaussianReal 0 1

theorem integrable_exp_sq_add_one_div_five (c : ℝ) (hc : |c| ≤ 1) :
    Integrable (fun g => exp ((c ^ 2 * g ^ 2 + 1) / 5)) γ₁ := by
  have hc2 : c ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg c]
  have h := (integrable_exp_mul_sq_gaussianReal (b := c ^ 2 / 5) (by linarith)).const_mul (exp (1 / 5))
  refine h.congr (Filter.Eventually.of_forall fun g => ?_)
  simp only
  rw [← exp_add]
  congr 1
  ring

/-- `E exp((c² G² + 1)/5) ≤ 2` for `|c| ≤ 1`. -/
theorem integral_exp_sq_add_one_div_five_le (c : ℝ) (hc : |c| ≤ 1) :
    ∫ g, exp ((c ^ 2 * g ^ 2 + 1) / 5) ∂γ₁ ≤ 2 := by
  have hc2 : c ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg c]
  have hc0 : 0 ≤ c ^ 2 := sq_nonneg c
  have heq : ∫ g, exp ((c ^ 2 * g ^ 2 + 1) / 5) ∂γ₁ = exp (1 / 5) * (1 - 2 * (c ^ 2 / 5)) ^ (-(1 / 2 : ℝ)) := by
    rw [← integral_exp_mul_sq_gaussianReal (b := c ^ 2 / 5) (by linarith), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp only
    rw [← exp_add]
    congr 1
    ring
  rw [heq]
  have h1 : exp (1 / 5 : ℝ) ≤ 4 / 3 :=
    (exp_le_exp.2 (by norm_num : (1 / 5 : ℝ) ≤ 1 / 4)).trans Conc.exp_quarter_le
  have h2 : (1 - 2 * (c ^ 2 / 5)) ^ (-(1 / 2 : ℝ)) ≤ (3 / 5 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by norm_num)
  have h3 : (3 / 5 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 13 / 10 := by
    rw [rpow_neg (by norm_num), ← sqrt_eq_rpow, inv_le_comm₀ (by positivity) (by norm_num)]
    rw [le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have h4 : 0 ≤ (1 - 2 * (c ^ 2 / 5)) ^ (-(1 / 2 : ℝ)) := rpow_nonneg (by linarith) _
  calc exp (1 / 5) * (1 - 2 * (c ^ 2 / 5)) ^ (-(1 / 2 : ℝ)) ≤ 4 / 3 * (13 / 10) :=
        mul_le_mul h1 (h2.trans h3) h4 (by norm_num)
    _ ≤ 2 := by norm_num

/-- `(g e^{-g²/2})' = (1 - g²) e^{-g²/2}`. -/
theorem hasDerivAt_mul_exp_neg_sq_div_two (g : ℝ) :
    HasDerivAt (fun g : ℝ => g * exp (-g ^ 2 / 2)) ((1 - g ^ 2) * exp (-g ^ 2 / 2)) g := by
  have h1 : HasDerivAt (fun g : ℝ => -g ^ 2 / 2) (-g) g := by
    have := ((hasDerivAt_pow 2 g).neg).div_const 2
    convert this using 1
    ring
  have h3 := (hasDerivAt_id' g).mul h1.exp
  convert h3 using 1
  ring

/-- `E (1 - G²)_+ = 2 φ(1) = 2 e^{-1/2}/(2π)^{1/2}`. -/
theorem integral_pos_one_sub_sq_gaussianReal :
    ∫ g, max (1 - g ^ 2) 0 ∂γ₁ = 2 * exp (-(1 / 2 : ℝ)) / √(2 * π) := by
  have h_one_ne_zero : (1 : NNReal) ≠ 0 := by norm_num
  rw [integral_gaussianReal_eq_integral_smul h_one_ne_zero]
  have hind : (fun g : ℝ => gaussianPDFReal 0 (1 : NNReal) g • max (1 - g ^ 2) 0) =
      Set.indicator (Set.Icc (-1) 1) (fun g => (√(2 * π))⁻¹ * ((1 - g ^ 2) * exp (-g ^ 2 / 2))) := by
    ext g
    simp only [gaussianPDFReal_def, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero, Set.indicator_apply,
      Set.mem_Icc]
    split_ifs with h
    · have hg : g ^ 2 ≤ 1 := by nlinarith [h.1, h.2]
      rw [max_eq_left (by linarith)]
      ring_nf
    · have hg : 1 < g ^ 2 := by
        by_contra hc
        replace hc := not_lt.1 hc
        exact h ⟨by nlinarith [sq_nonneg (g + 1)], by nlinarith [sq_nonneg (g - 1)]⟩
      rw [max_eq_right (by linarith), mul_zero]
  rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun g _ => hasDerivAt_mul_exp_neg_sq_div_two g)
      ((by fun_prop : Continuous fun g : ℝ => (1 - g ^ 2) * exp (-g ^ 2 / 2)).intervalIntegrable _ _)]
  norm_num
  ring

/-- **`E|G² - 1| = 4 φ(1) ≤ 0.97`.** -/
theorem integral_abs_sq_sub_one_gaussianReal_le : ∫ g, |g ^ 2 - 1| ∂γ₁ ≤ 0.97 := by
  have hsq : Integrable (fun g : ℝ => g ^ 2) γ₁ := by
    have h := memLp_id_gaussianReal (μ := 0) (v := 1) 2
    exact h.integrable_sq
  have hpos : Integrable (fun g : ℝ => max (1 - g ^ 2) 0) γ₁ :=
    ((integrable_const 1).sub hsq).sup (integrable_const 0)
  have hsplit : (fun g : ℝ => |g ^ 2 - 1|) = fun g => (g ^ 2 - 1) + 2 * max (1 - g ^ 2) 0 := by
    ext g
    rcases le_total (g ^ 2) 1 with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
      ring
  have h1 : Integrable (fun g : ℝ => g ^ 2 - 1) γ₁ := hsq.sub (integrable_const 1)
  have h2 : Integrable (fun g : ℝ => 2 * max (1 - g ^ 2) 0) γ₁ := hpos.const_mul 2
  have hmean : ∫ g, (g ^ 2 - 1) ∂γ₁ = 0 := by
    rw [integral_sub hsq (integrable_const 1), integral_sq_gaussianReal_std]
    simp
  rw [hsplit, integral_add h1 h2, hmean, integral_const_mul, integral_pos_one_sub_sq_gaussianReal, zero_add]
  -- `4 e^{-1/2} / (2π)^{1/2} ≤ 0.97` from `e^{1/2} ≥ 1.6486` and `(2π)^{1/2} ≥ 2.5066`.
  have he : (1.6486 : ℝ) ≤ exp (1 / 2) := by
    have h := Real.sum_le_exp_of_nonneg (x := (1 / 2 : ℝ)) (by norm_num) 6
    simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  have hs : (2.5066 : ℝ) ≤ √(2 * π) := by
    rw [le_sqrt (by norm_num) (by positivity)]
    have := pi_gt_d6
    nlinarith
  have hexp : exp (-(1 / 2 : ℝ)) = (exp (1 / 2))⁻¹ := by rw [exp_neg]
  rw [hexp]
  have hE : 0 < exp (1 / 2 : ℝ) := exp_pos _
  have hS : 0 < √(2 * π) := by positivity
  rw [show 2 * (2 * (exp (1 / 2))⁻¹ / √(2 * π)) = 4 / (exp (1 / 2) * √(2 * π)) by field_simp; ring,
    div_le_iff₀ (mul_pos hE hS)]
  nlinarith [mul_le_mul he hs (by norm_num) hE.le]

end Gauss

end BcoDim.Width
