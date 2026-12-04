/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.Mom.Spec

@[expose] public section

/-!
# The moment of order `2q` of the error of one antithetic pair

`pairMom`: from the moments of a centred Lipschitz function and of the norm of a standard Gaussian
(`GaussLipMomSpec`, `GaussNormMomSpec`), the error `Y = pairEst - ∇f` of one antithetic pair of an `L`-Lipschitz loss
has `E ‖Y‖^{2q} ≤ cPair q (L² n)^q`. The estimate is `(Δ(W)/(2s)) W` with `Δ(w) = φ(y + s w) - φ(y - s w)` centred and
`2sL`-Lipschitz, so `E Δ^{2q} ‖W‖^{2q} ≤ (λ E Δ^{4q} + E ‖W‖^{4q}/λ)/2` at `λ = n^q/(2sL)^{2q}`; the mean `∇f` has norm
at most `L` (the moments of one pair in the stage's moment bound, with Cauchy and Schwarz replaced by the
arithmetic and geometric means).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage.Mom

open BcoDim BcoDim.Count BcoDim.Stage

/-- `(a + b)^m ≤ 2^m (a^m + b^m)` for `a, b ≥ 0`. -/
theorem pairMom_add_pow_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    (a + b) ^ m ≤ 2 ^ m * (a ^ m + b ^ m) := by
  have hmax : a + b ≤ 2 * max a b := by
    have := le_max_left a b
    have := le_max_right a b
    linarith
  have h1 : (a + b) ^ m ≤ (2 * max a b) ^ m := pow_le_pow_left₀ (by positivity) hmax m
  have h2 : (max a b) ^ m ≤ a ^ m + b ^ m := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; have := pow_nonneg ha m; linarith
    · rw [max_eq_left h]; have := pow_nonneg hb m; linarith
  calc (a + b) ^ m ≤ (2 * max a b) ^ m := h1
    _ = 2 ^ m * (max a b) ^ m := mul_pow _ _ _
    _ ≤ 2 ^ m * (a ^ m + b ^ m) := mul_le_mul_of_nonneg_left h2 (by positivity)

theorem cLip_nonneg (r : ℕ) : 0 ≤ cLip r := by
  unfold cLip; positivity

theorem cNorm_nonneg (r : ℕ) : 0 ≤ cNorm r := by
  unfold cNorm; have := cLip_nonneg r; positivity

theorem cPair_nonneg (q : ℕ) : 0 ≤ cPair q := by
  unfold cPair; have := cLip_nonneg (2 * q); have := cNorm_nonneg (2 * q); positivity

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The norm of the estimate of one pair: `‖pairEst‖^{2q} = (κ/2)^{2q} Δ^{2q} ‖W‖^{2q}`. -/
theorem pairMom_norm_pow (P : OctParams) (φ : E → ℝ) (y W : E) (q : ℕ) (hs : 0 < P.s) :
    ‖pairEst P φ y W‖ ^ (2 * q) =
      (P.κ / 2) ^ (2 * q) * ((φ (y + P.s • W) - φ (y - P.s • W)) ^ (2 * q) * ‖W‖ ^ (2 * q)) := by
  have hκ : 0 < P.κ := by unfold OctParams.κ; positivity
  unfold pairEst
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < P.κ / 2), mul_pow, mul_pow,
    pow_mul (|_|), sq_abs, ← pow_mul]
  ring

theorem pairMom : GaussLipMomSpec → GaussNormMomSpec → PairMomSpec := by
  intro hLip hNorm E _ _ _ _ _ P φ L q y hL hφ hs hn
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn_def
  have hn1 : (1 : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast hn
  set s := P.s
  set m := steinGrad φ s y
  set Δ : E → ℝ := fun w => φ (y + s • w) - φ (y - s • w) with hΔ
  have hK : 0 < 2 * s * L := by positivity
  have hΔlip : ∀ a b, |Δ a - Δ b| ≤ 2 * s * L * ‖a - b‖ := lip_antithetic hφ hs y
  have hΔ0 : ∫ w, Δ w ∂stdGaussian E = 0 := integral_antithetic_eq_zero φ s y
  obtain ⟨hΔi, hΔb⟩ := hLip E Δ (2 * s * L) (2 * q) hK hΔlip hΔ0
  obtain ⟨hWi, hWb⟩ := hNorm E (2 * q) hn
  have hm : ‖m‖ ≤ L := norm_steinGrad_le hL.le hφ hs y
  have hκ : 0 < P.κ := by unfold OctParams.κ; positivity
  have hκs : P.κ * s = 1 := by
    show 1 / P.s * P.s = 1
    rw [one_div, inv_mul_cancel₀ hs.ne']
  -- the weight of the arithmetic and geometric means
  set lam : ℝ := n ^ q / (2 * s * L) ^ (2 * q) with hlam
  have hlam0 : 0 < lam := by positivity
  set B : E → ℝ := fun W => lam * Δ W ^ (2 * (2 * q)) + ‖W‖ ^ (2 * (2 * q)) / lam with hB
  have hAMGM : ∀ W, Δ W ^ (2 * q) * ‖W‖ ^ (2 * q) ≤ B W / 2 := fun W => by
    have h := sq_nonneg (lam * Δ W ^ (2 * q) - ‖W‖ ^ (2 * q))
    have e1 : Δ W ^ (2 * (2 * q)) = (Δ W ^ (2 * q)) ^ 2 := by rw [← pow_mul]; ring_nf
    have e2 : ‖W‖ ^ (2 * (2 * q)) = (‖W‖ ^ (2 * q)) ^ 2 := by rw [← pow_mul]; ring_nf
    simp only [hB, e1, e2]
    have e : (lam * (Δ W ^ (2 * q)) ^ 2 + (‖W‖ ^ (2 * q)) ^ 2 / lam) / 2 - Δ W ^ (2 * q) * ‖W‖ ^ (2 * q) =
        (lam * Δ W ^ (2 * q) - ‖W‖ ^ (2 * q)) ^ 2 / (2 * lam) := by field_simp; ring
    have : 0 ≤ (lam * Δ W ^ (2 * q) - ‖W‖ ^ (2 * q)) ^ 2 / (2 * lam) := by positivity
    linarith
  have hBi : Integrable B (stdGaussian E) := (hΔi.const_mul lam).add (hWi.div_const lam)
  have hBint : ∫ W, B W ∂stdGaussian E ≤ (2 * s * L) ^ (2 * q) * n ^ q * (cLip (2 * q) + cNorm (2 * q)) := by
    simp only [hB]
    rw [integral_add (hΔi.const_mul lam) (hWi.div_const lam), integral_const_mul, integral_div]
    have h1 : lam * ∫ W, Δ W ^ (2 * (2 * q)) ∂stdGaussian E ≤ lam * (cLip (2 * q) * (2 * s * L) ^ (2 * (2 * q))) :=
      mul_le_mul_of_nonneg_left hΔb hlam0.le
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
  set D : E → ℝ := fun W => 4 ^ q * ((P.κ / 2) ^ (2 * q) * (B W / 2) + L ^ (2 * q)) with hD
  have hpt : ∀ W, ‖pairEst P φ y W - m‖ ^ (2 * q) ≤ D W := fun W => by
    have h1 : ‖pairEst P φ y W - m‖ ≤ ‖pairEst P φ y W‖ + L := (norm_sub_le _ _).trans (by linarith)
    have h2 : ‖pairEst P φ y W - m‖ ^ (2 * q) ≤ (‖pairEst P φ y W‖ + L) ^ (2 * q) :=
      pow_le_pow_left₀ (norm_nonneg _) h1 _
    have h3 := pairMom_add_pow_le (norm_nonneg (pairEst P φ y W)) hL.le (2 * q)
    have h4 : ‖pairEst P φ y W‖ ^ (2 * q) ≤ (P.κ / 2) ^ (2 * q) * (B W / 2) := by
      rw [pairMom_norm_pow P φ y W q hs]
      exact mul_le_mul_of_nonneg_left (hAMGM W) (by positivity)
    have e : (2 : ℝ) ^ (2 * q) = 4 ^ q := by rw [pow_mul]; norm_num
    rw [e] at h3
    simp only [hD]
    calc ‖pairEst P φ y W - m‖ ^ (2 * q) ≤ (‖pairEst P φ y W‖ + L) ^ (2 * q) := h2
      _ ≤ 4 ^ q * (‖pairEst P φ y W‖ ^ (2 * q) + L ^ (2 * q)) := h3
      _ ≤ 4 ^ q * ((P.κ / 2) ^ (2 * q) * (B W / 2) + L ^ (2 * q)) := by gcongr
  have hDi : Integrable D (stdGaussian E) :=
    (((hBi.div_const 2).const_mul ((P.κ / 2) ^ (2 * q))).add (integrable_const _)).const_mul _
  have hYc : Continuous fun W => pairEst P φ y W - m := by
    have := continuous_of_lip hφ
    simp only [pairEst]
    fun_prop
  have hYi : Integrable (fun W => ‖pairEst P φ y W - m‖ ^ (2 * q)) (stdGaussian E) :=
    hDi.mono' ((hYc.norm.pow _).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun W => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt W)
  refine ⟨hYi, ?_⟩
  have hDint : ∫ W, D W ∂stdGaussian E ≤ cPair q * (L ^ 2 * n) ^ q := by
    simp only [hD]
    rw [integral_const_mul, integral_add ((hBi.div_const 2).const_mul _) (integrable_const _), integral_const_mul,
      integral_div, integral_const, probReal_univ, one_smul]
    have hκL : (P.κ / 2) ^ (2 * q) * (2 * s * L) ^ (2 * q) = (L ^ 2) ^ q := by
      rw [← mul_pow, pow_mul]
      congr 1
      have : P.κ / 2 * (2 * s * L) = P.κ * s * L := by ring
      rw [this, hκs, one_mul]
    have hLn : (L ^ 2) ^ q ≤ (L ^ 2 * n) ^ q := pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_right (by positivity) hn1) q
    have hL2 : L ^ (2 * q) ≤ (L ^ 2 * n) ^ q := by rw [pow_mul]; exact hLn
    have hc := cLip_nonneg (2 * q)
    have hc' := cNorm_nonneg (2 * q)
    have h1 : (P.κ / 2) ^ (2 * q) * ((∫ W, B W ∂stdGaussian E) / 2) ≤
        (L ^ 2 * n) ^ q * ((cLip (2 * q) + cNorm (2 * q)) / 2) := by
      have : (P.κ / 2) ^ (2 * q) * ((∫ W, B W ∂stdGaussian E) / 2) ≤
          (P.κ / 2) ^ (2 * q) * ((2 * s * L) ^ (2 * q) * n ^ q * (cLip (2 * q) + cNorm (2 * q)) / 2) :=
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
