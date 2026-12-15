/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.Mom.Pair

@[expose] public section

/-!
# The moment of order `2q` of the error of one pair, for any centred Lipschitz difference

`pairMomF`: the estimate of one antithetic pair is `((1 / s) / 2 * F W) • W`, where `F` is any centred `2sL`-Lipschitz
function of the Gaussian point `W` (in the stage, the antithetic difference of the loss), and `g` is any vector of norm
at most `L` (in the stage, the Stein gradient). Then `E ‖pairEst - g‖^{2q} ≤ cPair q (L² n)^q`, with `n` the dimension.
The proof is that of `Mom.pairMom`: the arithmetic and geometric means at the weight `λ = n^q / (2sL)^{2q}`, with `F` and
`g` in place of the antithetic difference and the Stein gradient, and `κ = 1 / s` written out.
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Stage.Mom

open BcoDim BcoDim.Stage

/-- The `2q`-th power of the norm of the estimate `((1 / s) / 2 * F W) • W` of one pair is
`((1 / s) / 2)^{2q} (F W)^{2q} ‖W‖^{2q}`. -/
theorem pairMomF_norm_pow {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (s : ℝ) (F : E → ℝ)
    (W : E) (q : ℕ) (hs : 0 < s) :
    ‖((1 / s) / 2 * F W) • W‖ ^ (2 * q) = ((1 / s) / 2) ^ (2 * q) * (F W ^ (2 * q) * ‖W‖ ^ (2 * q)) := by
  have hc : 0 < (1 / s) / 2 := by positivity
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hc, mul_pow, mul_pow, pow_mul (|_|), sq_abs, ← pow_mul]
  ring

/-- The moment of order `2q` of the error `‖((1 / s) / 2 * F W) • W - g‖` of one pair, for a centred `2sL`-Lipschitz
`F` and a vector `g` of norm at most `L`, is at most `cPair q (L² n)^q`. -/
theorem pairMomF (hLip : GaussLipMomSpec) (hNorm : GaussNormMomSpec) {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (s L : ℝ) (hs : 0 < s)
    (hL : 0 < L) (q : ℕ) (F : E → ℝ) (hF : ∀ x y, |F x - F y| ≤ 2 * s * L * ‖x - y‖)
    (hF0 : ∫ w, F w ∂stdGaussian E = 0) (g : E) (hg : ‖g‖ ≤ L) (hn : 1 ≤ Module.finrank ℝ E) :
    Integrable (fun W => ‖((1 / s) / 2 * F W) • W - g‖ ^ (2 * q)) (stdGaussian E) ∧
      ∫ W, ‖((1 / s) / 2 * F W) • W - g‖ ^ (2 * q) ∂stdGaussian E ≤ cPair q * (L ^ 2 * Module.finrank ℝ E) ^ q := by
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn_def
  have hn1 : (1 : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast hn
  have hK : 0 < 2 * s * L := by positivity
  obtain ⟨hFi, hFb⟩ := hLip E F (2 * s * L) (2 * q) hK hF hF0
  obtain ⟨hWi, hWb⟩ := hNorm E (2 * q) hn
  have hκs : (1 / s) * s = 1 := by rw [one_div, inv_mul_cancel₀ hs.ne']
  -- the weight of the arithmetic and geometric means
  set lam : ℝ := n ^ q / (2 * s * L) ^ (2 * q) with hlam
  have hlam0 : 0 < lam := by positivity
  set B : E → ℝ := fun W => lam * F W ^ (2 * (2 * q)) + ‖W‖ ^ (2 * (2 * q)) / lam with hB
  have hAMGM : ∀ W, F W ^ (2 * q) * ‖W‖ ^ (2 * q) ≤ B W / 2 := fun W => by
    have e1 : F W ^ (2 * (2 * q)) = (F W ^ (2 * q)) ^ 2 := by rw [← pow_mul]; ring_nf
    have e2 : ‖W‖ ^ (2 * (2 * q)) = (‖W‖ ^ (2 * q)) ^ 2 := by rw [← pow_mul]; ring_nf
    simp only [hB, e1, e2]
    have e : (lam * (F W ^ (2 * q)) ^ 2 + (‖W‖ ^ (2 * q)) ^ 2 / lam) / 2 - F W ^ (2 * q) * ‖W‖ ^ (2 * q) =
        (lam * F W ^ (2 * q) - ‖W‖ ^ (2 * q)) ^ 2 / (2 * lam) := by field_simp; ring
    have : 0 ≤ (lam * F W ^ (2 * q) - ‖W‖ ^ (2 * q)) ^ 2 / (2 * lam) := by positivity
    linarith
  have hBi : Integrable B (stdGaussian E) := (hFi.const_mul lam).add (hWi.div_const lam)
  have hBint : ∫ W, B W ∂stdGaussian E ≤ (2 * s * L) ^ (2 * q) * n ^ q * (cLip (2 * q) + cNorm (2 * q)) := by
    simp only [hB]
    rw [integral_add (hFi.const_mul lam) (hWi.div_const lam), integral_const_mul, integral_div]
    have h1 : lam * ∫ W, F W ^ (2 * (2 * q)) ∂stdGaussian E ≤ lam * (cLip (2 * q) * (2 * s * L) ^ (2 * (2 * q))) :=
      mul_le_mul_of_nonneg_left hFb hlam0.le
    have h2 : (∫ W, ‖W‖ ^ (2 * (2 * q)) ∂stdGaussian E) / lam ≤ cNorm (2 * q) * n ^ (2 * q) / lam :=
      div_le_div_of_nonneg_right hWb hlam0.le
    have e1 : lam * (cLip (2 * q) * (2 * s * L) ^ (2 * (2 * q))) = (2 * s * L) ^ (2 * q) * n ^ q * cLip (2 * q) := by
      simp only [hlam]
      have : (2 * s * L) ^ (2 * (2 * q)) = ((2 * s * L) ^ (2 * q)) ^ 2 := by rw [← pow_mul]; ring_nf
      rw [this]
      field_simp
    have e2 : cNorm (2 * q) * n ^ (2 * q) / lam = (2 * s * L) ^ (2 * q) * n ^ q * cNorm (2 * q) := by
      simp only [hlam]
      have : n ^ (2 * q) = (n ^ q) ^ 2 := by rw [← pow_mul]; ring_nf
      rw [this]
      field_simp
    rw [e1] at h1
    rw [e2] at h2
    linarith
  -- the pointwise bound
  set D : E → ℝ := fun W => 4 ^ q * (((1 / s) / 2) ^ (2 * q) * (B W / 2) + L ^ (2 * q)) with hD
  have hpt : ∀ W, ‖((1 / s) / 2 * F W) • W - g‖ ^ (2 * q) ≤ D W := fun W => by
    have h1 : ‖((1 / s) / 2 * F W) • W - g‖ ≤ ‖((1 / s) / 2 * F W) • W‖ + L :=
      (norm_sub_le _ _).trans (by linarith)
    have h2 : ‖((1 / s) / 2 * F W) • W - g‖ ^ (2 * q) ≤ (‖((1 / s) / 2 * F W) • W‖ + L) ^ (2 * q) :=
      pow_le_pow_left₀ (norm_nonneg _) h1 _
    have h3 := pairMom_add_pow_le (norm_nonneg (((1 / s) / 2 * F W) • W)) hL.le (2 * q)
    have h4 : ‖((1 / s) / 2 * F W) • W‖ ^ (2 * q) ≤ ((1 / s) / 2) ^ (2 * q) * (B W / 2) := by
      rw [pairMomF_norm_pow s F W q hs]
      exact mul_le_mul_of_nonneg_left (hAMGM W) (by positivity)
    have e : (2 : ℝ) ^ (2 * q) = 4 ^ q := by rw [pow_mul]; norm_num
    rw [e] at h3
    simp only [hD]
    calc ‖((1 / s) / 2 * F W) • W - g‖ ^ (2 * q) ≤ (‖((1 / s) / 2 * F W) • W‖ + L) ^ (2 * q) := h2
      _ ≤ 4 ^ q * (‖((1 / s) / 2 * F W) • W‖ ^ (2 * q) + L ^ (2 * q)) := h3
      _ ≤ 4 ^ q * (((1 / s) / 2) ^ (2 * q) * (B W / 2) + L ^ (2 * q)) := by gcongr
  have hDi : Integrable D (stdGaussian E) :=
    (((hBi.div_const 2).const_mul (((1 / s) / 2) ^ (2 * q))).add (integrable_const _)).const_mul _
  have hYc : Continuous fun W => ((1 / s) / 2 * F W) • W - g := by
    have := BcoDim.Stage.continuous_of_lip hF
    fun_prop
  have hYi : Integrable (fun W => ‖((1 / s) / 2 * F W) • W - g‖ ^ (2 * q)) (stdGaussian E) :=
    hDi.mono' ((hYc.norm.pow _).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun W => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt W)
  refine ⟨hYi, ?_⟩
  have hDint : ∫ W, D W ∂stdGaussian E ≤ cPair q * (L ^ 2 * n) ^ q := by
    simp only [hD]
    rw [integral_const_mul, integral_add ((hBi.div_const 2).const_mul _) (integrable_const _), integral_const_mul,
      integral_div, integral_const, probReal_univ, one_smul]
    have hκL : ((1 / s) / 2) ^ (2 * q) * (2 * s * L) ^ (2 * q) = (L ^ 2) ^ q := by
      rw [← mul_pow, pow_mul]
      congr 1
      have : (1 / s) / 2 * (2 * s * L) = (1 / s) * s * L := by ring
      rw [this, hκs, one_mul]
    have hLn : (L ^ 2) ^ q ≤ (L ^ 2 * n) ^ q := pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_right (by positivity) hn1) q
    have hL2 : L ^ (2 * q) ≤ (L ^ 2 * n) ^ q := by rw [pow_mul]; exact hLn
    have hc := cLip_nonneg (2 * q)
    have hc' := cNorm_nonneg (2 * q)
    have h1 : ((1 / s) / 2) ^ (2 * q) * ((∫ W, B W ∂stdGaussian E) / 2) ≤
        (L ^ 2 * n) ^ q * ((cLip (2 * q) + cNorm (2 * q)) / 2) := by
      have : ((1 / s) / 2) ^ (2 * q) * ((∫ W, B W ∂stdGaussian E) / 2) ≤
          ((1 / s) / 2) ^ (2 * q) * ((2 * s * L) ^ (2 * q) * n ^ q * (cLip (2 * q) + cNorm (2 * q)) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      refine this.trans (le_of_eq ?_)
      rw [mul_pow (L ^ 2) n q, ← hκL]
      ring
    unfold cPair
    have hpos : 0 ≤ (L ^ 2 * n) ^ q := by positivity
    have h4 : (0 : ℝ) < 4 ^ q := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h4.le, mul_le_mul_of_nonneg_left hL2 h4.le,
      mul_nonneg h4.le (mul_nonneg hpos (by linarith : 0 ≤ (cLip (2 * q) + cNorm (2 * q)) / 2))]
  exact (integral_mono hYi hDi hpt).trans hDint

end BcoDim.Stage.Mom
