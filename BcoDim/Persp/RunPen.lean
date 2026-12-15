/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Spec.RunHyp
public import BcoDim.Persp.RunParams

/-!
# The penalty's facts and the bias of a step (Lemma "Moments of the estimate")

`psPen_facts : PSPenFactsSpec`. With `ℓ = max(2, ⌈log₂ H₁⌉ + 1)` and `H₁ ≥ 12`, `2^{ℓ-2} ≤ H₁ ≤ 2^{ℓ-1}`; so on
`[0, 2]` the penalty `P(q) = q²/2 + q^ℓ` is at most `2 + 2^ℓ ≤ 2 + 4H₁`, its derivative `P'(q) = q + ℓ q^{ℓ-1}` at most
`2 + ℓ 2^{ℓ-1} ≤ 2 + 2ℓH₁`, `P'(2) ≥ 2^{ℓ-1} ≥ H₁` and `P'(2) - P'(q) ≤ (2 - q)(1 + ℓ(ℓ-1)2^{ℓ-2}) ≤ (1 + ℓ²H₁)(2 - q)`
by `a^{n+1} - q^{n+1} ≤ (n+1) a^n (a - q)`. The tangent inequality of `q^ℓ` on `[0, ∞)` gives the strong convexity.

`psRows_bias : PSRowsBiasSpec`: each term of the bias is at most its share of `‖y‖`, from `‖y_p‖ ≤ ‖Π_V y_p‖ + ‖Π_U y_p‖`,
`‖Π_V y_p‖, |y_z| ≤ ‖y‖`, `ρ^{1/2} ‖Π_U y_p‖ ≤ ‖y‖` and `σ^{1/2} |y_q| ≤ ‖y‖`.
-/

@[expose] public section

open scoped RealInnerProductSpace

open BcoDim.Lib

namespace BcoDim.Persp

/-- `a^{n+1} - q^{n+1} ≤ (n + 1) a^n (a - q)` for `0 ≤ q ≤ a`. -/
theorem psPen_aux_pow_sub_le (a q : ℝ) (hq : 0 ≤ q) (hqa : q ≤ a) (n : ℕ) :
    a ^ (n + 1) - q ^ (n + 1) ≤ ((n : ℝ) + 1) * a ^ n * (a - q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha : 0 ≤ a := hq.trans hqa
    have hqn : q ^ (n + 1) ≤ a ^ (n + 1) := pow_le_pow_left₀ hq hqa _
    have e : a ^ (n + 1 + 1) - q ^ (n + 1 + 1) = a * (a ^ (n + 1) - q ^ (n + 1)) + q ^ (n + 1) * (a - q) := by
      ring
    have h1 : a * (a ^ (n + 1) - q ^ (n + 1)) ≤ a * (((n : ℝ) + 1) * a ^ n * (a - q)) :=
      mul_le_mul_of_nonneg_left ih ha
    have h2 : q ^ (n + 1) * (a - q) ≤ a ^ (n + 1) * (a - q) := mul_le_mul_of_nonneg_right hqn (by linarith)
    rw [e]
    push_cast
    calc a * (a ^ (n + 1) - q ^ (n + 1)) + q ^ (n + 1) * (a - q)
        ≤ a * (((n : ℝ) + 1) * a ^ n * (a - q)) + a ^ (n + 1) * (a - q) := by linarith
      _ = ((n : ℝ) + 1 + 1) * a ^ (n + 1) * (a - q) := by ring

/-- `(n + 1) q^n (a - q) ≤ a^{n+1} - q^{n+1}` for `0 ≤ q ≤ a`. -/
theorem psPen_aux_le_pow_sub (a q : ℝ) (hq : 0 ≤ q) (hqa : q ≤ a) (n : ℕ) :
    ((n : ℝ) + 1) * q ^ n * (a - q) ≤ a ^ (n + 1) - q ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha : 0 ≤ a := hq.trans hqa
    have e : a ^ (n + 1 + 1) - q ^ (n + 1 + 1) = a * (a ^ (n + 1) - q ^ (n + 1)) + q ^ (n + 1) * (a - q) := by
      ring
    have h1 : a * (((n : ℝ) + 1) * q ^ n * (a - q)) ≤ a * (a ^ (n + 1) - q ^ (n + 1)) :=
      mul_le_mul_of_nonneg_left ih ha
    have h3 : q * (((n : ℝ) + 1) * q ^ n * (a - q)) ≤ a * (((n : ℝ) + 1) * q ^ n * (a - q)) :=
      mul_le_mul_of_nonneg_right hqa (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hq n)) (by linarith))
    rw [e]
    push_cast
    calc ((n : ℝ) + 1 + 1) * q ^ (n + 1) * (a - q)
        = q * (((n : ℝ) + 1) * q ^ n * (a - q)) + q ^ (n + 1) * (a - q) := by ring
      _ ≤ a * (a ^ (n + 1) - q ^ (n + 1)) + q ^ (n + 1) * (a - q) := by linarith

/-- The tangent inequality of `q^{n+1}` on `[0, ∞)`. -/
theorem psPen_aux_tangent (q q' : ℝ) (hq : 0 ≤ q) (hq' : 0 ≤ q') (n : ℕ) :
    q ^ (n + 1) + ((n : ℝ) + 1) * q ^ n * (q' - q) ≤ q' ^ (n + 1) := by
  rcases le_total q q' with h | h
  · have := psPen_aux_le_pow_sub q' q hq h n
    linarith
  · have := psPen_aux_pow_sub_le q q' hq' h n
    linarith

/-- `H₁ ≥ 12`. -/
theorem psPen_aux_H1_ge (P : PSParams) (hP : P.Valid) : 12 ≤ P.H1 := by
  unfold PSParams.H1 PSParams.B2
  have hh := hP.h_pos
  have hh1 := hP.h_le
  have hγ : 0 ≤ P.γmax * P.h := mul_nonneg hP.γmax_nonneg hh.le
  have hs : 0 ≤ √P.t := Real.sqrt_nonneg _
  have hCE := hP.CE_ge
  have hnum : 12 ≤ 5 / 2 * P.CE + 7 + 3 / 2 * √P.t + 1 + P.γmax * P.h := by linarith
  have h1 : 12 ≤ (5 / 2 * P.CE + 7 + 3 / 2 * √P.t + 1 + P.γmax * P.h) / P.h := by
    rw [le_div_iff₀ hh]
    nlinarith
  linarith [hP.βB_nonneg]

/-- `2^{ℓ-1} ≤ 2 H₁`. -/
theorem psPen_aux_pow_le (P : PSParams) (hP : P.Valid) : (2 : ℝ) ^ (P.ell - 1) ≤ 2 * P.H1 := by
  have hH := psPen_aux_H1_ge P hP
  have hlog : 0 ≤ Real.logb 2 P.H1 := Real.logb_nonneg (by norm_num) (by linarith)
  unfold PSParams.ell
  rcases le_total (⌈Real.logb 2 P.H1⌉₊ + 1) 2 with h | h
  · rw [max_eq_left h]
    norm_num
    linarith
  · rw [max_eq_right h, Nat.add_sub_cancel]
    exact psLevels_aux_pow_le P.H1 (by linarith) _ (Nat.ceil_lt_add_one hlog)

/-- `H₁ ≤ 2^{ℓ-1}`. -/
theorem psPen_aux_le_pow (P : PSParams) (hP : P.Valid) : P.H1 ≤ (2 : ℝ) ^ (P.ell - 1) := by
  have hH := psPen_aux_H1_ge P hP
  refine psLevels_aux_le_pow P.H1 (by linarith) _ ((Nat.le_ceil _).trans ?_)
  have h : ⌈Real.logb 2 P.H1⌉₊ ≤ P.ell - 1 := by
    unfold PSParams.ell
    have := le_max_right 2 (⌈Real.logb 2 P.H1⌉₊ + 1)
    omega
  exact_mod_cast h

/-- `2^ℓ ≤ 4 H₁`. -/
theorem psPen_aux_pow_ell (P : PSParams) (hP : P.Valid) : (2 : ℝ) ^ P.ell ≤ 4 * P.H1 := by
  have hell := psRunParams_aux_ell_ge P
  have e : (2 : ℝ) ^ P.ell = 2 * 2 ^ (P.ell - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [e]
  linarith [psPen_aux_pow_le P hP]

/-- The penalty's facts at the solve's parameters. -/
theorem psPen_facts : PSPenFactsSpec := by
  intro P hP
  have hell := psRunParams_aux_ell_ge P
  have hH := psPen_aux_H1_ge P hP
  have hpl := psPen_aux_pow_le P hP
  have hlp := psPen_aux_le_pow P hP
  have hpe := psPen_aux_pow_ell P hP
  have hellc : (2 : ℝ) ≤ (P.ell : ℝ) := by exact_mod_cast hell
  have eell : P.ell = P.ell - 1 + 1 := by omega
  -- `q^{ℓ-1} ≤ 2^{ℓ-1}` on `[0, 2]`
  have hpow : ∀ q ∈ Set.Icc (0 : ℝ) 2, q ^ (P.ell - 1) ≤ (2 : ℝ) ^ (P.ell - 1) := fun q hq =>
    pow_le_pow_left₀ hq.1 hq.2 _
  refine ⟨fun q => ?_, fun q hq q' hq' => ?_, fun q hq => ⟨psRunParams_aux_pen_nonneg P q hq.1, ?_⟩,
    fun q hq => ⟨?_, ?_⟩, ?_, fun q hq => ?_⟩
  · have h := ((hasDerivAt_pow 2 q).div_const 2).add (hasDerivAt_pow P.ell q)
    have e : ((fun x : ℝ => x ^ 2 / 2) + fun x => x ^ P.ell) = P.pen := by
      funext x
      rfl
    rw [e] at h
    convert h using 1
    unfold psDP
    push_cast
    ring
  · have ht := psPen_aux_tangent q q' hq.1 hq'.1 (P.ell - 1)
    rw [← eell, show ((P.ell - 1 : ℕ) : ℝ) + 1 = (P.ell : ℝ) by
      rw [Nat.cast_sub (by omega)]; push_cast; ring] at ht
    unfold PSParams.pen psDP
    nlinarith [sq_nonneg (q' - q)]
  · have h1 : q ^ P.ell ≤ (2 : ℝ) ^ P.ell := pow_le_pow_left₀ hq.1 hq.2 _
    have h2 : q ^ 2 ≤ 4 := by nlinarith [hq.1, hq.2]
    unfold PSParams.pen
    linarith
  · unfold psDP
    have := pow_nonneg hq.1 (P.ell - 1)
    have := hq.1
    positivity
  · have h1 := hpow q hq
    have h2 : (P.ell : ℝ) * q ^ (P.ell - 1) ≤ (P.ell : ℝ) * (2 * P.H1) :=
      mul_le_mul_of_nonneg_left (h1.trans hpl) (by positivity)
    unfold psDP
    nlinarith [hq.2]
  · unfold psDP
    have h1 : (2 : ℝ) ^ (P.ell - 1) ≤ (P.ell : ℝ) * 2 ^ (P.ell - 1) :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    linarith
  · -- `2^{ℓ-1} - q^{ℓ-1} ≤ (ℓ - 1) 2^{ℓ-2} (2 - q)`
    have eell2 : P.ell - 1 = P.ell - 2 + 1 := by omega
    have hs := psPen_aux_pow_sub_le 2 q hq.1 hq.2 (P.ell - 2)
    rw [← eell2] at hs
    have h22 : (2 : ℝ) ^ (P.ell - 2) ≤ P.H1 := by
      have e : (2 : ℝ) ^ (P.ell - 1) = 2 * 2 ^ (P.ell - 2) := by rw [eell2, pow_succ']
      linarith
    have hc : ((P.ell - 2 : ℕ) : ℝ) + 1 ≤ (P.ell : ℝ) := by
      rw [Nat.cast_sub hell]
      push_cast
      linarith
    have h2q : 0 ≤ 2 - q := by linarith [hq.2]
    have hk : ((P.ell - 2 : ℕ) : ℝ) + 1 ≥ 0 := by positivity
    have h3 : (((P.ell - 2 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (P.ell - 2) * (2 - q) ≤ (P.ell : ℝ) * P.H1 * (2 - q) := by
      apply mul_le_mul_of_nonneg_right _ h2q
      exact mul_le_mul hc h22 (by positivity) (by positivity)
    have h4 : (P.ell : ℝ) * ((2 : ℝ) ^ (P.ell - 1) - q ^ (P.ell - 1)) ≤
        (P.ell : ℝ) * ((P.ell : ℝ) * P.H1 * (2 - q)) :=
      mul_le_mul_of_nonneg_left (hs.trans h3) (by positivity)
    unfold psDP
    nlinarith

/-- The bias of a step paired with a direction, in the metric of the direction. -/
theorem psRows_bias : PSRowsBiasSpec := by
  intro E _ _ _ U ρ σ z q Z c1 βM G A1 A2 A3 y hρ hσ hz hzZ hq hq2 hc1 hG h1 h2 h3
  set N := sadNormSq U ρ σ y with hN
  set s := √N with hs
  have hNe : N = ‖Uᗮ.starProjection y.1‖ ^ 2 + ρ * ‖U.starProjection y.1‖ ^ 2 + y.2.1 ^ 2 + σ * y.2.2 ^ 2 := rfl
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have t1 : 0 ≤ ‖Uᗮ.starProjection y.1‖ ^ 2 := by positivity
  have t2 : 0 ≤ ρ * ‖U.starProjection y.1‖ ^ 2 := by positivity
  have t3 : 0 ≤ y.2.1 ^ 2 := sq_nonneg _
  have t4 : 0 ≤ σ * y.2.2 ^ 2 := by positivity
  have hV : ‖Uᗮ.starProjection y.1‖ ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  have hU : √ρ * ‖U.starProjection y.1‖ ≤ s := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hρ.le]
    linarith
  have hZ : |y.2.1| ≤ s := by
    refine Real.abs_le_sqrt ?_
    linarith
  have hQ : √σ * |y.2.2| ≤ s := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hσ.le, sq_abs]
    linarith
  have hρs := Real.sqrt_pos.2 hρ
  have hσs := Real.sqrt_pos.2 hσ
  have hU' : ‖U.starProjection y.1‖ ≤ s / √ρ := by
    rw [le_div_iff₀ hρs]
    linarith
  have hQ' : |y.2.2| ≤ s / √σ := by
    rw [le_div_iff₀ hσs]
    linarith
  have hy : ‖y.1‖ ≤ s * (1 + 1 / √ρ) := by
    have e := U.starProjection_add_starProjection_orthogonal y.1
    calc ‖y.1‖ = ‖U.starProjection y.1 + Uᗮ.starProjection y.1‖ := by rw [e]
      _ ≤ ‖U.starProjection y.1‖ + ‖Uᗮ.starProjection y.1‖ := norm_add_le _ _
      _ ≤ s / √ρ + s := by linarith
      _ = s * (1 + 1 / √ρ) := by ring
  have hβ : 0 ≤ βM := (abs_nonneg _).trans h2
  have b1 : |q * A1| ≤ 2 * (c1 * (s * (1 + 1 / √ρ))) := by
    rw [abs_mul, abs_of_nonneg hq]
    exact mul_le_mul hq2 (h1.trans (mul_le_mul_of_nonneg_left hy hc1)) (abs_nonneg _) (by norm_num)
  have b2 : |q * y.2.1 * A2| ≤ 2 * s * βM := by
    rw [abs_mul, abs_mul, abs_of_nonneg hq]
    exact mul_le_mul (mul_le_mul hq2 hZ (abs_nonneg _) (by norm_num)) h2 (abs_nonneg _) (by positivity)
  have b3 : |q * y.2.1 * A3| ≤ 2 * s * (c1 * G) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hq]
    exact mul_le_mul (mul_le_mul hq2 hZ (abs_nonneg _) (by norm_num)) h3 (abs_nonneg _) (by positivity)
  have b4 : |z * y.2.2 * A2| ≤ Z * (s / √σ) * βM := by
    rw [abs_mul, abs_mul, abs_of_nonneg hz]
    exact mul_le_mul (mul_le_mul hzZ hQ' (abs_nonneg _) (hz.trans hzZ)) h2 (abs_nonneg _)
      (mul_nonneg (hz.trans hzZ) (div_nonneg hs0 hσs.le))
  have tri : |q * A1 + q * y.2.1 * A2 - q * y.2.1 * A3 - z * y.2.2 * A2| ≤
      |q * A1| + |q * y.2.1 * A2| + |q * y.2.1 * A3| + |z * y.2.2 * A2| := by
    have := abs_sub (q * A1 + q * y.2.1 * A2 - q * y.2.1 * A3) (z * y.2.2 * A2)
    have := abs_sub (q * A1 + q * y.2.1 * A2) (q * y.2.1 * A3)
    have := abs_add_le (q * A1) (q * y.2.1 * A2)
    linarith
  calc |q * A1 + q * y.2.1 * A2 - q * y.2.1 * A3 - z * y.2.2 * A2|
      ≤ 2 * (c1 * (s * (1 + 1 / √ρ))) + 2 * s * βM + 2 * s * (c1 * G) + Z * (s / √σ) * βM := by linarith
    _ = (2 * c1 * (1 + 1 / √ρ) + 2 * βM + 2 * c1 * G + Z * βM / √σ) * s := by ring

end BcoDim.Persp
