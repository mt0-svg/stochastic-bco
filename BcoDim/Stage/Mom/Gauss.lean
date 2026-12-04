/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.Mom.Spec

@[expose] public section

/-!
# Moments of Lipschitz functions and of the norm of a standard Gaussian

`gaussLipMom`: a centred `K`-Lipschitz function `F` of a standard Gaussian has `E F^{2r} ≤ cLip r K^{2r}`. The pointwise
bound `x^{2r} ≤ (2r)! t^{-2r} (e^{tx} + e^{-tx})` at `t = 1/K` reduces the moment to the sub-Gaussian bound
`E e^{±F/K} ≤ e^{1/2}` on the moment generating function (BcoDim.Vendor.AdversarialBco, transported through `coordIso`).
`gaussNormMom`: `‖x‖ - E ‖W‖` is a centred 1-Lipschitz function, and `E ‖W‖ ≤ n^{1/2}`, so that
`‖x‖ ≤ n^{1/2} + |‖x‖ - E ‖W‖|`; the first result and `(a + b)^{2r} ≤ 4^r (a^{2r} + b^{2r})` give the bound.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BcoDim.Stage.Mom

open BcoDim BcoDim.Stage

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `x^{2r} ≤ (2r)! t^{-2r} (e^{tx} + e^{-tx})` for `t > 0`. -/
theorem gaussMom_pow_le_exp (r : ℕ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    x ^ (2 * r) ≤ ((2 * r).factorial : ℝ) / t ^ (2 * r) * (Real.exp (t * x) + Real.exp (-(t * x))) := by
  have h1 := Real.pow_div_factorial_le_exp _ (abs_nonneg (t * x)) (2 * r)
  have h2 : Real.exp |t * x| ≤ Real.exp (t * x) + Real.exp (-(t * x)) := by
    rcases abs_cases (t * x) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; linarith [Real.exp_pos (-(t * x))]
    · rw [h]; linarith [Real.exp_pos (t * x)]
  have h3 : |t * x| ^ (2 * r) = t ^ (2 * r) * x ^ (2 * r) := by
    rw [Even.pow_abs (even_two_mul r), mul_pow]
  rw [h3] at h1
  have hA : 0 < t ^ (2 * r) := pow_pos ht _
  have hF : (0 : ℝ) < ((2 * r).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ hF] at h1
  have h4 : Real.exp |t * x| * ((2 * r).factorial : ℝ) ≤
      (Real.exp (t * x) + Real.exp (-(t * x))) * ((2 * r).factorial : ℝ) :=
    mul_le_mul_of_nonneg_right h2 hF.le
  rw [div_mul_eq_mul_div, le_div_iff₀ hA]
  linarith

/-- The moment generating function of a centred `K`-Lipschitz function of a standard Gaussian:
`E e^{tF} ≤ e^{K² t²/2}`, the integrand being integrable. -/
theorem gaussMom_exp_moment {F : E → ℝ} {K : ℝ} (hK : 0 < K) (hF : ∀ x y, |F x - F y| ≤ K * ‖x - y‖)
    (h0 : ∫ x, F x ∂stdGaussian E = 0) (t : ℝ) :
    Integrable (fun x => Real.exp (t * F x)) (stdGaussian E) ∧
      ∫ x, Real.exp (t * F x) ∂stdGaussian E ≤ Real.exp (K ^ 2 * t ^ 2 / 2) := by
  set T := coordIso E
  set Ft : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := fun z => F (T.symm z) with hFt
  have hlipt : ∀ a b, |Ft a - Ft b| ≤ K * ‖a - b‖ := fun a b => by
    have := hF (T.symm a) (T.symm b)
    rwa [← map_sub, LinearIsometryEquiv.norm_map] at this
  have hLip : LipschitzWith ⟨K, hK.le⟩ Ft := lipschitzWith_of_lip hK.le hlipt
  have hcomp : ∀ x, Ft (T x) = F x := fun x => by simp [hFt]
  have hint0 : ∫ z, Ft z ∂stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) = 0 := by
    rw [← integral_isom T Ft]; simp only [hcomp]; exact h0
  have hsub := BcoDim.Vendor.AdversarialBco.Poly.GConc.hasSubgaussianMGF_sub_integral_of_lipschitz_sharp hLip
  rw [hint0] at hsub
  simp only [sub_zero] at hsub
  have hi := hsub.integrable_exp_mul t
  have hm := hsub.mgf_le t
  have e1 : ∫ x, Real.exp (t * F x) ∂stdGaussian E =
      ∫ z, Real.exp (t * Ft z) ∂stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := by
    rw [← integral_isom T (fun z => Real.exp (t * Ft z))]; simp only [hcomp]
  refine ⟨?_, ?_⟩
  · have := (integrable_isom_iff T (g := fun z => Real.exp (t * Ft z))).mpr hi
    simpa only [hcomp] using this
  · rw [e1]
    unfold mgf at hm
    exact hm.trans_eq (by congr 3)

/-- A centred `K`-Lipschitz function `F` of a standard Gaussian: `F^{2r}` is integrable and
`E F^{2r} ≤ cLip r K^{2r}`. -/
theorem gaussMom_lip_moment {F : E → ℝ} {K : ℝ} (hK : 0 < K) (hF : ∀ x y, |F x - F y| ≤ K * ‖x - y‖)
    (h0 : ∫ x, F x ∂stdGaussian E = 0) (r : ℕ) :
    Integrable (fun x => F x ^ (2 * r)) (stdGaussian E) ∧
      ∫ x, F x ^ (2 * r) ∂stdGaussian E ≤ cLip r * K ^ (2 * r) := by
  have hK0 : K ≠ 0 := hK.ne'
  have hFc : Continuous F := continuous_of_lip hF
  have hFint : Integrable (fun x => F x ^ (2 * r)) (stdGaussian E) := by
    refine integrable_of_norm_le_poly (hFc.pow (2 * r)).aestronglyMeasurable
      ((|F 0| + K) ^ (2 * r)) (2 * r) fun x => ?_
    rw [Real.norm_eq_abs, abs_pow]
    have hx := abs_le_of_lip hK.le hF x
    calc |F x| ^ (2 * r) ≤ ((|F 0| + K) * (1 + ‖x‖)) ^ (2 * r) := pow_le_pow_left₀ (abs_nonneg _) hx _
      _ = (|F 0| + K) ^ (2 * r) * (1 + ‖x‖) ^ (2 * r) := mul_pow _ _ _
  refine ⟨hFint, ?_⟩
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = K⁻¹ := ⟨_, rfl⟩
  have ht : 0 < t := by rw [ht_def]; exact inv_pos.mpr hK
  have hKt : K ^ 2 * t ^ 2 = 1 := by
    rw [ht_def, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hK0)]
  have hC : ((2 * r).factorial : ℝ) / t ^ (2 * r) = ((2 * r).factorial : ℝ) * K ^ (2 * r) := by
    rw [ht_def, inv_pow, div_inv_eq_mul]
  have hC0 : 0 ≤ ((2 * r).factorial : ℝ) * K ^ (2 * r) :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hK.le _)
  have hpos := gaussMom_exp_moment hK hF h0 t
  have hneg := gaussMom_exp_moment hK hF h0 (-t)
  simp only [neg_mul, neg_sq] at hneg
  have hpt : ∀ x : E, F x ^ (2 * r) ≤
      ((2 * r).factorial : ℝ) * K ^ (2 * r) * (Real.exp (t * F x) + Real.exp (-(t * F x))) := by
    intro x
    have h := gaussMom_pow_le_exp r (F x) ht
    rw [hC] at h
    exact h
  have hR : Integrable (fun x => ((2 * r).factorial : ℝ) * K ^ (2 * r) *
      (Real.exp (t * F x) + Real.exp (-(t * F x)))) (stdGaussian E) :=
    (hpos.1.add hneg.1).const_mul _
  have hmono := integral_mono hFint hR (fun x => hpt x)
  rw [integral_const_mul, integral_add hpos.1 hneg.1] at hmono
  have hsum : ∫ x, Real.exp (t * F x) ∂stdGaussian E + ∫ x, Real.exp (-(t * F x)) ∂stdGaussian E ≤
      2 * Real.exp (1 / 2) := by
    have h1 := hpos.2
    have h2 := hneg.2
    rw [hKt] at h1 h2
    linarith
  have hfin : ((2 * r).factorial : ℝ) * K ^ (2 * r) * (2 * Real.exp (1 / 2)) = cLip r * K ^ (2 * r) := by
    unfold cLip; ring
  exact hmono.trans ((mul_le_mul_of_nonneg_left hsum hC0).trans hfin.le)

/-- `(a + b)^{2r} ≤ 4^r (a^{2r} + b^{2r})` for `a, b ≥ 0`. -/
theorem gaussMom_add_pow_le (r : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (2 * r) ≤ 4 ^ r * (a ^ (2 * r) + b ^ (2 * r)) := by
  have h4 : (4 : ℝ) ^ r = 2 ^ (2 * r) := by rw [pow_mul]; norm_num
  have hA : 0 ≤ a ^ (2 * r) := pow_nonneg ha _
  have hB : 0 ≤ b ^ (2 * r) := pow_nonneg hb _
  rcases le_total a b with h | h
  · calc (a + b) ^ (2 * r) ≤ (2 * b) ^ (2 * r) := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ = 4 ^ r * b ^ (2 * r) := by rw [mul_pow, h4]
      _ ≤ 4 ^ r * (a ^ (2 * r) + b ^ (2 * r)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · calc (a + b) ^ (2 * r) ≤ (2 * a) ^ (2 * r) := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ = 4 ^ r * a ^ (2 * r) := by rw [mul_pow, h4]
      _ ≤ 4 ^ r * (a ^ (2 * r) + b ^ (2 * r)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The norm of a standard Gaussian of dimension `n ≥ 1`: `‖·‖^{2r}` is integrable and
`E ‖W‖^{2r} ≤ cNorm r n^r`. -/
theorem gaussMom_norm_moment (r : ℕ) (hn : 1 ≤ Module.finrank ℝ E) :
    Integrable (fun x : E => ‖x‖ ^ (2 * r)) (stdGaussian E) ∧
      ∫ x, ‖x‖ ^ (2 * r) ∂stdGaussian E ≤ cNorm r * (Module.finrank ℝ E : ℝ) ^ r := by
  obtain ⟨n, hn_def⟩ : ∃ n : ℝ, n = (Module.finrank ℝ E : ℝ) := ⟨_, rfl⟩
  rw [← hn_def]
  have hn1 : (1 : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast hn
  have hint1 : Integrable (fun x : E => ‖x‖) (stdGaussian E) := by
    simpa using integrable_norm_pow_std (E := E) 1
  have hWint : Integrable (fun x : E => ‖x‖ ^ (2 * r)) (stdGaussian E) :=
    integrable_norm_pow_std (E := E) (2 * r)
  obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = ∫ x, ‖x‖ ∂stdGaussian E := ⟨_, rfl⟩
  have hmsqrt : m ≤ Real.sqrt n := by
    rw [hm_def, hn_def]; exact integral_norm_le_sqrt (E := E)
  have h0 : ∫ x, (‖x‖ - m) ∂stdGaussian E = 0 := by
    rw [integral_sub hint1 (integrable_const m), integral_const, ← hm_def]
    simp
  have hF1 : ∀ x y : E, |(‖x‖ - m) - (‖y‖ - m)| ≤ 1 * ‖x - y‖ := fun x y => by
    rw [one_mul, sub_sub_sub_cancel_right]
    exact abs_norm_sub_norm_le x y
  have hFint : Integrable (fun x : E => (‖x‖ - m) ^ (2 * r)) (stdGaussian E) :=
    (gaussMom_lip_moment (F := fun x : E => ‖x‖ - m) (K := 1) one_pos hF1 h0 r).1
  have hFbd : ∫ x : E, (‖x‖ - m) ^ (2 * r) ∂stdGaussian E ≤ cLip r * 1 ^ (2 * r) :=
    (gaussMom_lip_moment (F := fun x : E => ‖x‖ - m) (K := 1) one_pos hF1 h0 r).2
  have hFbd' : ∫ x : E, (‖x‖ - m) ^ (2 * r) ∂stdGaussian E ≤ cLip r := by
    simpa only [one_pow, mul_one] using hFbd
  have hpt : ∀ x : E, ‖x‖ ^ (2 * r) ≤ (4 : ℝ) ^ r * (n ^ r + (‖x‖ - m) ^ (2 * r)) := by
    intro x
    have hx : ‖x‖ ≤ Real.sqrt n + |‖x‖ - m| := by linarith [le_abs_self (‖x‖ - m)]
    have h1 : ‖x‖ ^ (2 * r) ≤ (Real.sqrt n + |‖x‖ - m|) ^ (2 * r) :=
      pow_le_pow_left₀ (norm_nonneg x) hx _
    have h2 := gaussMom_add_pow_le r (Real.sqrt_nonneg n) (abs_nonneg (‖x‖ - m))
    have h3 : Real.sqrt n ^ (2 * r) = n ^ r := by
      rw [pow_mul, Real.sq_sqrt (by linarith)]
    have h4 : |‖x‖ - m| ^ (2 * r) = (‖x‖ - m) ^ (2 * r) := Even.pow_abs (even_two_mul r) _
    rw [h3, h4] at h2
    exact h1.trans h2
  have hbd_int : Integrable (fun x : E => (4 : ℝ) ^ r * (n ^ r + (‖x‖ - m) ^ (2 * r))) (stdGaussian E) :=
    ((integrable_const (n ^ r)).add hFint).const_mul _
  refine ⟨hWint, ?_⟩
  have hmono := integral_mono hWint hbd_int (fun x => hpt x)
  rw [integral_const_mul, integral_add (integrable_const (n ^ r)) hFint, integral_const] at hmono
  simp only [probReal_univ, one_smul] at hmono
  have hN : 1 ≤ n ^ r := one_le_pow₀ hn1
  have hcl : 0 ≤ cLip r := by unfold cLip; positivity
  have hcl' : cLip r ≤ cLip r * n ^ r := le_mul_of_one_le_right hcl hN
  have h4 : (0 : ℝ) ≤ 4 ^ r := by positivity
  calc ∫ x : E, ‖x‖ ^ (2 * r) ∂stdGaussian E
      ≤ 4 ^ r * (n ^ r + ∫ x : E, (‖x‖ - m) ^ (2 * r) ∂stdGaussian E) := hmono
    _ ≤ 4 ^ r * (n ^ r + cLip r) := mul_le_mul_of_nonneg_left (by linarith) h4
    _ ≤ 4 ^ r * (n ^ r + cLip r * n ^ r) := mul_le_mul_of_nonneg_left (by linarith) h4
    _ = cNorm r * n ^ r := by unfold cNorm; ring

/-- `gaussLipMom`: a centred `K`-Lipschitz function of a standard Gaussian has `E F^{2r} ≤ cLip r K^{2r}`. -/
theorem gaussLipMom : GaussLipMomSpec := by
  intro E _ _ _ _ _ F K r hK hF h0
  exact gaussMom_lip_moment hK hF h0 r

/-- `gaussNormMom`: the norm of a standard Gaussian of dimension `n ≥ 1` has `E ‖W‖^{2r} ≤ cNorm r n^r`. -/
theorem gaussNormMom : GaussNormMomSpec := by
  intro E _ _ _ _ _ r hn
  exact gaussMom_norm_moment r hn

end BcoDim.Stage.Mom
