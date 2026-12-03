/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Sub-exponential variables: from the `ψ₁` condition to a bound on the centred moment generating function

A real variable `g` under a probability measure `ν` with `E exp(|g|/α) ≤ 2` (Orlicz norm `‖g‖_{ψ₁} ≤ α`) has
`E exp(s (g - E g)) ≤ exp(6 s² α²)` for `|s| ≤ 1/(4α)`. This is the step of the proof of Bernstein's inequality
(R. Vershynin, *High-Dimensional Probability*, 2018, Proposition 2.7.1 and Theorem 2.8.1) that the paper's Lemma
bernstein (arXiv 2302.05371, cvx.tex l. 1533 to 1545) repeats, with the explicit constant `6`.

The proof uses `exp x ≤ 1 + x + x²/2 · exp |x|`, `|E g| ≤ α`, and `u² exp(u/4) ≤ exp u` for `u ≥ 0`:
`E exp(s(g - E g)) ≤ 1 + 2 e^{1/4} s² α² E exp(|g|/α) ≤ 1 + (16/3) s² α²`.
-/

open MeasureTheory Real
open scoped ENNReal

namespace BcoDim.Oct30.Anchor.Conc

/-! ## Elementary inequalities -/

/-- `exp u ≤ 1 + u + u²/2 · exp u` for `u ≥ 0`: `exp(-u)(1 + u) + u²/2` is nondecreasing on `[0, ∞)` (derivative
`u (1 - exp(-u))`) and equals `1` at `0`. -/
theorem exp_le_quad_of_nonneg {u : ℝ} (hu : 0 ≤ u) : exp u ≤ 1 + u + u ^ 2 / 2 * exp u := by
  set k : ℝ → ℝ := fun x ↦ exp (-x) * (1 + x) + x ^ 2 / 2
  have hk : ∀ x, HasDerivAt k (x * (1 - exp (-x))) x := by
    intro x
    have h1 : HasDerivAt (fun x ↦ exp (-x)) (-exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 x := by simpa using (hasDerivAt_id x).const_add 1
    have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) x x := by
      have := (hasDerivAt_pow 2 x).div_const 2
      simpa [mul_comm] using this
    convert (h1.mul h2).add h3 using 1
    ring
  have hmono : MonotoneOn k (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x _ ↦ (hk x).continuousAt.continuousWithinAt
    · exact fun x _ ↦ (hk x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      rw [(hk x).deriv]
      have : exp (-x) ≤ 1 := exp_le_one_iff.2 (by linarith)
      nlinarith
  have h0 : k 0 = 1 := by simp [k]
  have hku : 1 ≤ k u := h0 ▸ hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hu) hu
  have hpos : 0 < exp u := exp_pos u
  have : exp (-u) * exp u = 1 := by rw [← exp_add]; simp
  simp only [k] at hku
  nlinarith

/-- `exp(-y) ≤ 1 - y + y²/2` for `y ≥ 0`. -/
theorem exp_neg_le_quad {y : ℝ} (hy : 0 ≤ y) : exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  set m : ℝ → ℝ := fun x ↦ 1 - x + x ^ 2 / 2 - exp (-x)
  have hm : ∀ x, HasDerivAt m (-1 + x + exp (-x)) x := by
    intro x
    have h1 : HasDerivAt (fun x ↦ exp (-x)) (-exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) x x := by
      have := (hasDerivAt_pow 2 x).div_const 2
      simpa [mul_comm] using this
    have h4 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    convert (h4.add h3).sub h1 using 1
    ring
  have hmono : MonotoneOn m (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x _ ↦ (hm x).continuousAt.continuousWithinAt
    · exact fun x _ ↦ (hm x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hm x).deriv]
      have := add_one_le_exp (-x)
      linarith
  have h0 : m 0 = 0 := by simp [m]
  have := h0 ▸ hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) hy
  simp only [m] at this
  linarith

/-- `exp x ≤ 1 + x + x²/2 · exp |x|` for every real `x`. -/
theorem exp_le_quad (x : ℝ) : exp x ≤ 1 + x + x ^ 2 / 2 * exp |x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact exp_le_quad_of_nonneg hx
  · have h := exp_neg_le_quad (y := -x) (by linarith)
    rw [neg_neg] at h
    have h1 : 1 ≤ exp |x| := one_le_exp (abs_nonneg x)
    have h2 : 0 ≤ x ^ 2 / 2 := by positivity
    nlinarith

/-- `u² exp(u/4) ≤ exp u` for `u ≥ 0`: `u ≤ exp(3u/8)`, since `exp v ≥ e v ≥ (8/3) v`. -/
theorem sq_mul_exp_quarter_le {u : ℝ} (hu : 0 ≤ u) : u ^ 2 * exp (u / 4) ≤ exp u := by
  have hv : u ≤ exp (3 * u / 8) := by
    have h1 : 3 * u / 8 ≤ exp (3 * u / 8 - 1) := by
      have := add_one_le_exp (3 * u / 8 - 1)
      linarith
    have h2 : exp (3 * u / 8) = exp 1 * exp (3 * u / 8 - 1) := by rw [← exp_add]; ring_nf
    have he : (2.7 : ℝ) < exp 1 := lt_trans (by norm_num) exp_one_gt_d9
    have hpos : 0 ≤ exp (3 * u / 8 - 1) := (exp_pos _).le
    nlinarith
  have hsq : u ^ 2 ≤ exp (3 * u / 4) := by
    have : exp (3 * u / 4) = exp (3 * u / 8) ^ 2 := by rw [sq, ← exp_add]; ring_nf
    rw [this]
    exact pow_le_pow_left₀ hu hv 2
  calc u ^ 2 * exp (u / 4) ≤ exp (3 * u / 4) * exp (u / 4) :=
        mul_le_mul_of_nonneg_right hsq (exp_pos _).le
    _ = exp u := by rw [← exp_add]; ring_nf

/-- `exp(1/4) ≤ 4/3`. -/
theorem exp_quarter_le : exp (1 / 4 : ℝ) ≤ 4 / 3 := by
  have h := add_one_le_exp (-(1 / 4 : ℝ))
  have hpos := exp_pos (1 / 4 : ℝ)
  have hmul : exp (-(1 / 4 : ℝ)) * exp (1 / 4) = 1 := by rw [← exp_add]; simp
  nlinarith

/-! ## The `ψ₁` condition -/

variable {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν] {g : β → ℝ}
  {α : ℝ}

omit [IsProbabilityMeasure ν] in
/-- Under `E exp(|g|/α) ≤ 2`, `exp(|g|/α)` is integrable with integral at most `2`. -/
theorem integrable_exp_abs_div (hg : Measurable g) (_hα : 0 < α)
    (hpsi : ∫⁻ u, ENNReal.ofReal (exp (|g u| / α)) ∂ν ≤ 2) :
    Integrable (fun u ↦ exp (|g u| / α)) ν ∧ ∫ u, exp (|g u| / α) ∂ν ≤ 2 := by
  have hm : AEStronglyMeasurable (fun u ↦ exp (|g u| / α)) ν :=
    (((continuous_abs.measurable.comp hg).div_const α).exp).aestronglyMeasurable
  have hfin : ∫⁻ u, ENNReal.ofReal (exp (|g u| / α)) ∂ν < ∞ :=
    lt_of_le_of_lt hpsi (by norm_num)
  have hint : Integrable (fun u ↦ exp (|g u| / α)) ν :=
    ⟨hm, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u ↦ (exp_pos _).le)).2 hfin⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u ↦ (exp_pos _).le) hm]
  have := ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hpsi
  simpa using this

/-- Under `E exp(|g|/α) ≤ 2`, `g` is integrable and `|E g| ≤ α`. -/
theorem integrable_and_abs_integral_le (hg : Measurable g) (hα : 0 < α)
    (hpsi : ∫⁻ u, ENNReal.ofReal (exp (|g u| / α)) ∂ν ≤ 2) :
    Integrable g ν ∧ |∫ u, g u ∂ν| ≤ α := by
  obtain ⟨hint, hle⟩ := integrable_exp_abs_div hg hα hpsi
  have hpt : ∀ u, |g u| ≤ α * (exp (|g u| / α) - 1) := by
    intro u
    have := add_one_le_exp (|g u| / α)
    calc |g u| = α * (|g u| / α) := by field_simp
      _ ≤ α * (exp (|g u| / α) - 1) := by gcongr; linarith
  have hgi : Integrable g ν := by
    refine Integrable.mono' ((hint.sub (integrable_const 1)).const_mul α) hg.aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hpt u
  refine ⟨hgi, ?_⟩
  calc |∫ u, g u ∂ν| ≤ ∫ u, |g u| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ u, α * (exp (|g u| / α) - 1) ∂ν :=
        integral_mono hgi.abs ((hint.sub (integrable_const 1)).const_mul α) hpt
    _ = α * (∫ u, exp (|g u| / α) ∂ν - 1) := by
        rw [integral_const_mul, integral_sub hint (integrable_const 1)]
        simp
    _ ≤ α * (2 - 1) := by gcongr
    _ = α := by ring

/-- **The centred moment generating function under the `ψ₁` condition.** If `E exp(|g|/α) ≤ 2`, then for
`|s| ≤ 1/(4α)`, `exp(s (g - E g))` is integrable and `E exp(s (g - E g)) ≤ exp(6 s² α²)`. -/
theorem mgf_centred_le_of_psi1 (hg : Measurable g) (hα : 0 < α)
    (hpsi : ∫⁻ u, ENNReal.ofReal (exp (|g u| / α)) ∂ν ≤ 2) {s : ℝ} (hs : |s| ≤ 1 / (4 * α)) :
    Integrable (fun u ↦ exp (s * (g u - ∫ v, g v ∂ν))) ν ∧
      ∫ u, exp (s * (g u - ∫ v, g v ∂ν)) ∂ν ≤ exp (6 * s ^ 2 * α ^ 2) := by
  obtain ⟨hint, hle⟩ := integrable_exp_abs_div hg hα hpsi
  obtain ⟨hgi, hmean⟩ := integrable_and_abs_integral_le hg hα hpsi
  set m := ∫ v, g v ∂ν
  have hsα : |s| * α ≤ 1 / 4 := by
    calc |s| * α ≤ 1 / (4 * α) * α := mul_le_mul_of_nonneg_right hs hα.le
      _ = 1 / 4 := by field_simp
  -- The pointwise bound on `|s (g - m)|`.
  have habs : ∀ u, |s * (g u - m)| ≤ |g u| / (4 * α) + 1 / 4 := by
    intro u
    rw [abs_mul]
    have h1 : |g u - m| ≤ |g u| + α := (abs_sub _ _).trans (by linarith [hmean])
    have h2 : |s| ≤ 1 / (4 * α) := hs
    calc |s| * |g u - m| ≤ |s| * (|g u| + α) := mul_le_mul_of_nonneg_left h1 (abs_nonneg s)
      _ = |s| * |g u| + |s| * α := by ring
      _ ≤ 1 / (4 * α) * |g u| + 1 / 4 := by
          gcongr
      _ = |g u| / (4 * α) + 1 / 4 := by ring
  have hE14 := exp_quarter_le
  -- The dominating function `C exp(|g|/α)`.
  have hdom : ∀ u, exp |s * (g u - m)| ≤ 4 / 3 * exp (|g u| / α) := by
    intro u
    calc exp |s * (g u - m)| ≤ exp (|g u| / (4 * α) + 1 / 4) := exp_le_exp.2 (habs u)
      _ = exp (1 / 4) * exp (|g u| / (4 * α)) := by rw [← exp_add]; ring_nf
      _ ≤ 4 / 3 * exp (|g u| / α) := by
          gcongr
          linarith
  have hmeas : Measurable fun u ↦ exp (s * (g u - m)) :=
    ((hg.sub_const m).const_mul s).exp
  have hint_e : Integrable (fun u ↦ exp (s * (g u - m))) ν := by
    refine Integrable.mono' (hint.const_mul (4 / 3)) hmeas.aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact (exp_le_exp.2 (le_abs_self _)).trans (hdom u)
  refine ⟨hint_e, ?_⟩
  -- The quadratic remainder is at most `2 e^{1/4} s² α² exp(|g|/α)`.
  have hrem : ∀ u, (s * (g u - m)) ^ 2 / 2 * exp |s * (g u - m)| ≤
      8 / 3 * s ^ 2 * α ^ 2 * exp (|g u| / α) := by
    intro u
    have hsq : (g u - m) ^ 2 ≤ 2 * g u ^ 2 + 2 * α ^ 2 := by
      have : m ^ 2 ≤ α ^ 2 := by
        rw [← sq_abs m]
        exact pow_le_pow_left₀ (abs_nonneg _) hmean 2
      nlinarith [sq_nonneg (g u + m)]
    have hD : (g u / α) ^ 2 * exp ((|g u| / α) / 4) ≤ exp (|g u| / α) := by
      have := sq_mul_exp_quarter_le (div_nonneg (abs_nonneg (g u)) hα.le)
      rwa [div_pow, sq_abs, ← div_pow] at this
    have hexp : exp |s * (g u - m)| ≤ exp (1 / 4) * exp ((|g u| / α) / 4) := by
      rw [← exp_add]
      refine exp_le_exp.2 ((habs u).trans (le_of_eq ?_))
      field_simp
      ring
    have hgu : g u ^ 2 * exp ((|g u| / α) / 4) ≤ α ^ 2 * exp (|g u| / α) := by
      have h := mul_le_mul_of_nonneg_left hD (sq_nonneg α)
      rw [div_pow, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hα.ne')] at h
      exact h
    have hone : exp ((|g u| / α) / 4) ≤ exp (|g u| / α) := by
      apply exp_le_exp.2
      have : 0 ≤ |g u| / α := div_nonneg (abs_nonneg _) hα.le
      linarith
    have hq0 : 0 ≤ exp ((|g u| / α) / 4) := (exp_pos _).le
    calc (s * (g u - m)) ^ 2 / 2 * exp |s * (g u - m)|
        ≤ s ^ 2 * (2 * g u ^ 2 + 2 * α ^ 2) / 2 * (exp (1 / 4) * exp ((|g u| / α) / 4)) := by
          rw [mul_pow]
          gcongr
      _ = exp (1 / 4) * s ^ 2 * (g u ^ 2 * exp ((|g u| / α) / 4) +
            α ^ 2 * exp ((|g u| / α) / 4)) := by ring
      _ ≤ 4 / 3 * s ^ 2 * (α ^ 2 * exp (|g u| / α) + α ^ 2 * exp (|g u| / α)) := by
          gcongr
      _ = 8 / 3 * s ^ 2 * α ^ 2 * exp (|g u| / α) := by ring
  -- Integrate `exp x ≤ 1 + x + remainder`.
  have hpt : ∀ u, exp (s * (g u - m)) ≤ 1 + s * (g u - m) + 8 / 3 * s ^ 2 * α ^ 2 * exp (|g u| / α) := by
    intro u
    have := exp_le_quad (s * (g u - m))
    linarith [hrem u]
  have hlin : Integrable (fun u ↦ s * (g u - m)) ν := (hgi.sub (integrable_const m)).const_mul s
  have hrhs : Integrable (fun u ↦ 1 + s * (g u - m) + 8 / 3 * s ^ 2 * α ^ 2 * exp (|g u| / α)) ν :=
    ((integrable_const 1).add hlin).add (hint.const_mul _)
  calc ∫ u, exp (s * (g u - m)) ∂ν
      ≤ ∫ u, (1 + s * (g u - m) + 8 / 3 * s ^ 2 * α ^ 2 * exp (|g u| / α)) ∂ν :=
        integral_mono hint_e hrhs hpt
    _ = 1 + s * (∫ u, g u ∂ν - m) + 8 / 3 * s ^ 2 * α ^ 2 * ∫ u, exp (|g u| / α) ∂ν := by
        have e1 : ∫ u, (1 + s * (g u - m) + 8 / 3 * s ^ 2 * α ^ 2 * exp (|g u| / α)) ∂ν =
            ∫ u, (1 + s * (g u - m)) ∂ν + ∫ u, 8 / 3 * s ^ 2 * α ^ 2 * exp (|g u| / α) ∂ν :=
          integral_add ((integrable_const 1).add hlin) (hint.const_mul _)
        have e2 : ∫ u, (1 + s * (g u - m)) ∂ν = ∫ _u, (1 : ℝ) ∂ν + ∫ u, s * (g u - m) ∂ν :=
          integral_add (integrable_const 1) hlin
        have e3 : ∫ u, s * (g u - m) ∂ν = s * (∫ u, g u ∂ν - m) := by
          rw [integral_const_mul, integral_sub hgi (integrable_const m)]
          simp
        rw [e1, e2, e3, integral_const_mul]
        simp
    _ = 1 + 8 / 3 * s ^ 2 * α ^ 2 * ∫ u, exp (|g u| / α) ∂ν := by simp [m]
    _ ≤ 1 + 8 / 3 * s ^ 2 * α ^ 2 * 2 := by gcongr
    _ ≤ exp (6 * s ^ 2 * α ^ 2) := by
        have := add_one_le_exp (6 * s ^ 2 * α ^ 2)
        nlinarith [sq_nonneg s, sq_nonneg α, mul_nonneg (sq_nonneg s) (sq_nonneg α)]

end BcoDim.Oct30.Anchor.Conc
