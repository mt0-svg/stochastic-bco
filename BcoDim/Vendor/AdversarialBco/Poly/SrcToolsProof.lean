/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
Ported from adversarial-bco, https://github.com/mt0-svg/adversarial-bco, commit 12ea203c8d15d60c1bd81ac7d4e89d227705ea24, file AdversarialBco/Poly/SrcToolsProof.lean.
-/
module

public import BcoDim.Vendor.AdversarialBco.Poly.SrcTools
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.UniformSpace.Uniformizable
public import Std.Internal.Order.Automation

@[expose] public section

/-!
# Probabilistic tools: proofs

One theorem per `Prop` of `BcoDim/Vendor/AdversarialBco/Poly/SrcTools.lean`,
named after it in lower camel case, and the leaves they are assembled from: the Gaussian tails and moments
(`gauss_tail_T1`, `gauss_moment_even`), the moment generating function of a chi-square variable
(`chi2_mgf`), the tail of the noise (the noise tail lemma),
the truncation `E[Y Z] ≤ T E[Y] + E[Y²]^{1/2} E[Z² 1{Z > T}]^{1/2}` (the truncation lemma), and Lemma U.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ## Leaves -/

theorem BcoDim.Vendor.AdversarialBco.Poly.gauss_tail_T1 (b : ℝ) (hb : 0 ≤ b) :
    gaussianReal 0 1 (Set.Ici b) ≤ ENNReal.ofReal (Real.exp (-b ^ 2 / 2) / 2) := by
  have hv : (1 : NNReal) ≠ 0 := by norm_num
  -- Express the measure as a lintegral
  rw [gaussianReal_apply 0 hv (Set.Ici b)]
  -- Goal: ∫⁻ x in Set.Ici b, gaussianPDF 0 1 x ≤ ENNReal.ofReal (Real.exp (-b ^ 2 / 2) / 2)
  -- Step 1: Translate the domain from Ici b to Ici 0
  have h_trans : (∫⁻ x in Set.Ici b, gaussianPDF 0 1 x) = (∫⁻ x in Set.Ici 0, gaussianPDF 0 1 (b + x)) := by
    have h_meas : MeasurableSet (Set.Ici b) := measurableSet_Ici
    rw [← lintegral_indicator h_meas (gaussianPDF 0 1)]
    rw [← lintegral_indicator (measurableSet_Ici (a := (0 : ℝ))) (fun x => gaussianPDF 0 1 (b + x))]
    rw [← lintegral_add_right_eq_self (fun x => (Set.Ici b).indicator (gaussianPDF 0 1) x) b]
    refine lintegral_congr (fun x => ?_)
    simp [Set.indicator, Set.mem_Ici, add_comm]
  rw [h_trans]
  -- Goal: ∫⁻ x in Set.Ici 0, gaussianPDF 0 1 (b + x) ≤ ENNReal.ofReal (Real.exp (-b ^ 2 / 2) / 2)
  -- Step 2: Pointwise inequality on the PDF
  have h_pdf_ineq (x : ℝ) (hx : x ∈ Set.Ici 0) : gaussianPDF 0 1 (b + x) ≤ gaussianPDF 0 1 x * ENNReal.ofReal (Real.exp (-b ^ 2 / 2)) := by
    have h_def := gaussianPDF_def 0 1
    simp_rw [h_def]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h_def' := gaussianPDFReal_def 0 1
    simp_rw [h_def']
    simp only [NNReal.coe_one, sub_zero, mul_one]
    have h_expand : -(b + x) ^ 2 / 2 = (-b ^ 2 / 2) + (-b * x) + (-x ^ 2 / 2) := by ring
    rw [h_expand, Real.exp_add, Real.exp_add]
    simpa [mul_assoc] using show ((√(2 * Real.pi))⁻¹ * (Real.exp (-b ^ 2 / 2) * (Real.exp (-b * x) * Real.exp (-x ^ 2 / 2)))) ≤
        ((√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) * Real.exp (-b ^ 2 / 2) from by
      have hL : (√(2 * Real.pi))⁻¹ * (Real.exp (-b ^ 2 / 2) * (Real.exp (-b * x) * Real.exp (-x ^ 2 / 2))) =
          ((√(2 * Real.pi))⁻¹ * Real.exp (-b ^ 2 / 2) * Real.exp (-x ^ 2 / 2)) * Real.exp (-b * x) := by ring
      have hR : ((√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) * Real.exp (-b ^ 2 / 2) =
          (√(2 * Real.pi))⁻¹ * Real.exp (-b ^ 2 / 2) * Real.exp (-x ^ 2 / 2) := by ring
      rw [hL, hR]
      have hA : 0 ≤ (√(2 * Real.pi))⁻¹ * Real.exp (-b ^ 2 / 2) * Real.exp (-x ^ 2 / 2) := by positivity
      have hC : Real.exp (-b * x) ≤ 1 := by
        rw [← Real.exp_zero]
        refine Real.exp_le_exp.mpr ?_
        have : -b * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hx
        exact this
      calc
        ((√(2 * Real.pi))⁻¹ * Real.exp (-b ^ 2 / 2) * Real.exp (-x ^ 2 / 2)) * Real.exp (-b * x)
            ≤ ((√(2 * Real.pi))⁻¹ * Real.exp (-b ^ 2 / 2) * Real.exp (-x ^ 2 / 2)) * 1 := by gcongr
        _ = (√(2 * Real.pi))⁻¹ * Real.exp (-b ^ 2 / 2) * Real.exp (-x ^ 2 / 2) := by ring
  -- Apply setLIntegral_mono' to use the pointwise inequality
  have h_meas_Ici0 : MeasurableSet (Set.Ici (0 : ℝ)) := measurableSet_Ici
  have h_mono : (∫⁻ x in Set.Ici 0, gaussianPDF 0 1 (b + x)) ≤ (∫⁻ x in Set.Ici 0, gaussianPDF 0 1 x * ENNReal.ofReal (Real.exp (-b ^ 2 / 2))) := by
    refine setLIntegral_mono' h_meas_Ici0 (fun x hx => ?_)
    exact h_pdf_ineq x hx
  -- Step 3: Pull out the constant factor
  have h_const : (∫⁻ x in Set.Ici 0, gaussianPDF 0 1 x * ENNReal.ofReal (Real.exp (-b ^ 2 / 2))) =
      ENNReal.ofReal (Real.exp (-b ^ 2 / 2)) * (∫⁻ x in Set.Ici 0, gaussianPDF 0 1 x) := by
    rw [lintegral_mul_const _ (measurable_gaussianPDF 0 1), mul_comm]
  rw [h_const] at h_mono
  -- Step 4: Compute P(g ≥ 0) = 1/2
  have h_half : (∫⁻ x in Set.Ici 0, gaussianPDF 0 1 x) = ENNReal.ofReal (1/2) := by
    rw [← gaussianReal_apply 0 hv (Set.Ici 0)]
    -- Need to show: gaussianReal 0 1 (Set.Ici 0) = ENNReal.ofReal (1/2)
    set g := gaussianReal 0 1 (Set.Ici 0) with hg
    have h_symm : g = gaussianReal 0 1 (Set.Iic 0) := by
      have h_map : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
        simpa using gaussianReal_map_neg (μ := 0) (v := 1)
      calc
        g = gaussianReal 0 1 (Set.Ici 0) := rfl
        _ = ((gaussianReal 0 1).map (fun x => -x)) (Set.Ici 0) := by rw [h_map]
        _ = gaussianReal 0 1 ((fun x => -x) ⁻¹' Set.Ici 0) := by rw [Measure.map_apply (by fun_prop) (measurableSet_Ici)]
        _ = gaussianReal 0 1 (Set.Iic 0) := by simp
    have h_sum : g + gaussianReal 0 1 (Set.Iic 0) = 1 := by
      have h_cover : Set.Ici (0 : ℝ) ∪ Set.Iic (0 : ℝ) = Set.univ := by
        ext x; simp
      have h_inter : Set.Ici (0 : ℝ) ∩ Set.Iic (0 : ℝ) = {(0 : ℝ)} := by
        ext x; simp; exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => by subst h; exact ⟨le_refl 0, le_refl 0⟩⟩
      have h_singleton_null : gaussianReal 0 1 ({(0 : ℝ)} : Set ℝ) = 0 := by
        have h_null : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num : (1 : NNReal) ≠ 0)
        exact measure_singleton 0
      have h_meas_Ici : MeasurableSet (Set.Ici (0 : ℝ)) := measurableSet_Ici
      rw [← measure_union_add_inter' h_meas_Ici (Set.Iic 0)]
      rw [h_cover, h_inter, h_singleton_null]
      simp
    rw [← h_symm] at h_sum
    -- h_sum: g + g = 1
    have h_finite : g ≠ ∞ := measure_ne_top _ _
    have h_toReal : g.toReal = (1/2 : ℝ) := by
      have h_sum_toReal : (g + g).toReal = (1 : ENNReal).toReal := by rw [h_sum]
      rw [ENNReal.toReal_add h_finite h_finite, ENNReal.toReal_one] at h_sum_toReal
      linarith
    rw [← ENNReal.ofReal_toReal h_finite, h_toReal]
  rw [h_half] at h_mono
  -- Now h_mono: ∫⁻ x in Set.Ici 0, gaussianPDF 0 1 (b + x) ≤ ENNReal.ofReal (Real.exp (-b ^ 2 / 2)) * ENNReal.ofReal (1/2)
  -- We need: ≤ ENNReal.ofReal (Real.exp (-b ^ 2 / 2) / 2)
  -- Note: ENNReal.ofReal a * ENNReal.ofReal b = ENNReal.ofReal (a * b)
  -- And Real.exp (-b^2/2) * (1/2) = Real.exp (-b^2/2) / 2
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp (-b ^ 2 / 2))] at h_mono
  -- h_mono: ... ≤ ENNReal.ofReal (Real.exp (-b ^ 2 / 2) * (1/2))
  -- Real.exp (-b^2/2) * (1/2) = Real.exp (-b^2/2) / 2
  have h_eq : Real.exp (-b ^ 2 / 2) * (1/2 : ℝ) = Real.exp (-b ^ 2 / 2) / 2 := by ring
  rw [h_eq] at h_mono
  exact h_mono

theorem BcoDim.Vendor.AdversarialBco.Poly.gauss_tail_T1_abs (b : ℝ) (hb : 0 ≤ b) :
    gaussianReal 0 1 {x | b ≤ |x|} ≤ ENNReal.ofReal (Real.exp (-b ^ 2 / 2)) := by
  have h_symm : gaussianReal 0 1 (Set.Iic (-b)) = gaussianReal 0 1 (Set.Ici b) := by
    calc
      gaussianReal 0 1 (Set.Iic (-b)) = gaussianReal 0 1 ((fun x => -x) ⁻¹' (Set.Ici b)) := by
        congr
        ext x
        simp
      _ = (Measure.map (fun x => -x) (gaussianReal 0 1)) (Set.Ici b) := by
        rw [MeasureTheory.Measure.map_apply measurable_neg measurableSet_Ici]
      _ = gaussianReal 0 1 (Set.Ici b) := by
        rw [ProbabilityTheory.gaussianReal_map_neg]
        simp
  have h_union : {x | b ≤ |x|} = Set.Ici b ∪ Set.Iic (-b) := by
    ext x
    simp [le_abs, Set.mem_Ici, Set.mem_Iic, Set.mem_union, le_neg]
  rw [h_union]
  have h_bound : gaussianReal 0 1 (Set.Ici b) ≤ ENNReal.ofReal (Real.exp (-b ^ 2 / 2) / 2) :=
    BcoDim.Vendor.AdversarialBco.Poly.gauss_tail_T1 b hb
  have h_exp_nonneg : 0 ≤ Real.exp (-b ^ 2 / 2) / 2 := by
    have : 0 ≤ Real.exp (-b ^ 2 / 2) := Real.exp_nonneg _
    nlinarith
  have h_add : (Real.exp (-b ^ 2 / 2) / 2) + (Real.exp (-b ^ 2 / 2) / 2) = Real.exp (-b ^ 2 / 2) := by ring
  calc
    gaussianReal 0 1 (Set.Ici b ∪ Set.Iic (-b)) ≤ gaussianReal 0 1 (Set.Ici b) + gaussianReal 0 1 (Set.Iic (-b)) :=
      MeasureTheory.measure_union_le _ _
    _ = gaussianReal 0 1 (Set.Ici b) + gaussianReal 0 1 (Set.Ici b) := by rw [h_symm]
    _ ≤ ENNReal.ofReal (Real.exp (-b ^ 2 / 2) / 2) + ENNReal.ofReal (Real.exp (-b ^ 2 / 2) / 2) :=
      add_le_add h_bound h_bound
    _ = ENNReal.ofReal ((Real.exp (-b ^ 2 / 2) / 2) + (Real.exp (-b ^ 2 / 2) / 2)) := by
      rw [ENNReal.ofReal_add h_exp_nonneg h_exp_nonneg]
    _ = ENNReal.ofReal (Real.exp (-b ^ 2 / 2)) := by rw [h_add]

theorem BcoDim.Vendor.AdversarialBco.Poly.gauss_moment_even (k : ℕ) :
    ∫ x, x ^ (2 * k) ∂(gaussianReal 0 1) = ((2 * k - 1).doubleFactorial : ℝ) := by
  -- Key identity: (1/2)^(-(k + 1/2)) * (√Real.pi / 2^k) = √(2π)
  have h_key (k : ℕ) : ((1/2 : ℝ) ^ (-((k : ℝ) + 1/2)) * ((√Real.pi) / ((2 : ℝ) ^ (k : ℕ)))) = √(2 * Real.pi) := by
    have h1 : (1/2 : ℝ) ^ (-((k : ℝ) + 1/2)) = (2 : ℝ) ^ ((k : ℝ) + 1/2) := by
      calc
        (1/2 : ℝ) ^ (-((k : ℝ) + 1/2)) = ((2 : ℝ)⁻¹) ^ (-((k : ℝ) + 1/2)) := by norm_num
        _ = ((2 : ℝ) ^ (-1 : ℝ)) ^ (-((k : ℝ) + 1/2)) := by norm_num
        _ = (2 : ℝ) ^ ((-1 : ℝ) * (-((k : ℝ) + 1/2))) := by
          rw [Real.rpow_mul (show 0 ≤ (2 : ℝ) from by norm_num) (-1 : ℝ) (-((k : ℝ) + 1/2))]
        _ = (2 : ℝ) ^ ((k : ℝ) + 1/2) := by ring_nf
    rw [h1]
    have h2 : (2 : ℝ) ^ ((k : ℝ) + 1/2) = (2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (1/2 : ℝ) := by
      rw [Real.rpow_add (show 0 < (2 : ℝ) from by norm_num) (k : ℝ) (1/2 : ℝ)]
    rw [h2]
    have h3 : (2 : ℝ) ^ (1/2 : ℝ) = √2 := by
      rw [Real.sqrt_eq_rpow]
    rw [h3]
    rw [← Real.rpow_natCast (2 : ℝ) k]
    have h_pos : (2 : ℝ) ^ (k : ℝ) > 0 := by
      apply Real.rpow_pos_of_pos; norm_num
    field_simp [h_pos.ne']
    rw [Real.sqrt_mul (show 0 ≤ (2 : ℝ) from by norm_num) Real.pi]

  have h_one_ne_zero : (1 : NNReal) ≠ 0 := by norm_num
  rw [integral_gaussianReal_eq_integral_smul h_one_ne_zero]
  rw [gaussianPDFReal_def 0 1]
  simp_rw [smul_eq_mul]
  simp
  -- Goal: ∫ x, (√Real.pi)⁻¹ * (√2)⁻¹ * Real.exp (-x ^ 2 / 2) * x ^ (2 * k) = (2k-1)!!
  -- Factor out the constant (√Real.pi)⁻¹ * (√2)⁻¹ = (√(2π))⁻¹
  -- We need to rewrite inside the integral
  have h_factor : (fun (x : ℝ) => (√Real.pi)⁻¹ * (√2)⁻¹ * Real.exp (-x ^ 2 / 2) * x ^ (2 * k)) =
      (fun (x : ℝ) => ((√Real.pi)⁻¹ * (√2)⁻¹) * (Real.exp (-x ^ 2 / 2) * x ^ (2 * k))) := by
    ext x; ring
  rw [h_factor]
  rw [integral_const_mul ((√Real.pi)⁻¹ * (√2)⁻¹)]
  -- Goal: (√Real.pi)⁻¹ * (√2)⁻¹ * ∫ x, Real.exp (-x ^ 2 / 2) * x ^ (2 * k) = (2k-1)!!

  -- Convert x^(2*k) to Real.rpow for compatibility
  -- We need to rewrite inside the integral
  have h_pow_eq : (fun (x : ℝ) => Real.exp (-x ^ 2 / 2) * x ^ (2 * k)) =
      (fun (x : ℝ) => Real.exp (-x ^ 2 / 2) * x ^ ((2 * k : ℕ) : ℝ)) := by
    ext x; rw [Real.rpow_natCast]
  rw [h_pow_eq]

  -- Now: (√(2π))⁻¹ * ∫ x, exp(-x^2/2) * x^((2k : ℝ)) = (2k-1)!!
  -- Let f(x) = exp(-x^2/2) * x^((2k : ℝ)). f is even: f(-x) = f(x)
  -- So ∫_ℝ f = 2 * ∫_{Ioi 0} f

  set f := (fun (x : ℝ) => Real.exp (-x ^ 2 / 2) * x ^ ((2 * k : ℕ) : ℝ)) with hf

  -- Lemma: f(|x|) = f(x) (since |x|^(2k) = x^(2k) and |x|^2 = x^2)
  have h_abs_eq : ∀ x, f |x| = f x := by
    intro x
    dsimp [f]
    have h_pow : |x| ^ ((2 * k : ℕ) : ℝ) = x ^ ((2 * k : ℕ) : ℝ) := by
      calc
        |x| ^ ((2 * k : ℕ) : ℝ) = (|x| ^ (2 : ℝ)) ^ (k : ℝ) := by
          rw [← Real.rpow_mul (abs_nonneg x) (2 : ℝ) (k : ℝ)]
          simp [Nat.cast_mul, mul_comm]
        _ = (x ^ (2 : ℝ)) ^ (k : ℝ) := by simp
        _ = x ^ ((2 * k : ℕ) : ℝ) := by
          calc
            (x ^ (2 : ℝ)) ^ (k : ℝ) = ((x ^ (2 : ℝ)) ^ (k : ℕ)) := by norm_cast
            _ = ((x ^ 2) ^ (k : ℕ)) := by simp
            _ = (x ^ (2 * k : ℕ)) := by rw [pow_mul]
            _ = x ^ ((2 * k : ℕ) : ℝ) := by rw [Real.rpow_natCast]
    have h_sq : |x| ^ 2 = x ^ 2 := by simp
    -- Now rewrite using these equalities
    rw [h_pow]
    -- Need to rewrite |x|^2 to x^2 in the exp
    -- exp(-|x|^2/2) = exp(-x^2/2)
    simp [h_sq]

  -- Now use integral_comp_abs: ∫ x, f(|x|) = 2 * ∫ x in Ioi 0, f x
  -- Since f(|x|) = f(x), we have ∫ x, f(x) = 2 * ∫ x in Ioi 0, f(x)
  have h_int_full : ∫ x, f x = 2 * ∫ x in Set.Ioi (0 : ℝ), f x := by
    calc
      ∫ x, f x = ∫ x, f |x| := by
        refine integral_congr_ae ?_
        filter_upwards [] with x
        rw [h_abs_eq x]
      _ = 2 * ∫ x in Set.Ioi (0 : ℝ), f x := by rw [integral_comp_abs]

  -- Now compute ∫ x in Ioi 0, f x using integral_rpow_mul_exp_neg_mul_rpow
  have h_int_Ioi : ∫ x in Set.Ioi (0 : ℝ), f x =
      ((1/2 : ℝ) ^ (-((2 * (k : ℝ)) + 1) / 2) * (1/2 : ℝ) * Real.Gamma (((2 * (k : ℝ)) + 1) / 2)) := by
    dsimp [f]
    have h_exp : (fun (x : ℝ) => Real.exp (-x ^ 2 / 2) * x ^ ((2 * k : ℕ) : ℝ)) =
        (fun (x : ℝ) => x ^ ((2 * k : ℕ) : ℝ) * Real.exp (-(1/2 : ℝ) * x ^ (2 : ℝ))) := by
      ext x
      have h_exp_arg : -x ^ 2 / 2 = -(1/2 : ℝ) * x ^ (2 : ℝ) := by
        field_simp; simp
      rw [h_exp_arg, mul_comm]
    rw [h_exp]
    have hp : 0 < (2 : ℝ) := by norm_num
    have hq : -1 < ((2 * k : ℕ) : ℝ) := by
      have : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
      have h : (0 : ℝ) ≤ (2 * k : ℕ) := Nat.cast_nonneg _
      nlinarith
    have hb : 0 < (1/2 : ℝ) := by norm_num
    rw [integral_rpow_mul_exp_neg_mul_rpow hp hq hb]
    simp [Nat.cast_mul]

  -- Combine everything
  rw [h_int_full, h_int_Ioi]
  -- Goal: (√Real.pi)⁻¹ * (√2)⁻¹ * (2 * ((1/2)^(-(2k+1)/2) * (1/2) * Gamma((2k+1)/2))) = (2k-1)!!
  -- Simplify: 2 * (1/2) = 1
  ring_nf
  -- Goal: (√Real.pi)⁻¹ * (√2)⁻¹ * ((1/2)^(-(k + 1/2)) * Gamma(k + 1/2)) = (2k-1)!!
  -- But ring_nf rewrites -(k+1/2) as -1/2 - k and k+1/2 as 1/2 + k
  -- Also (2*k-1) as k*2-1
  -- Let's rewrite back to the expected form
  have h_exp1 : (-1/2 : ℝ) - (k : ℝ) = -((k : ℝ) + 1/2) := by ring
  have h_exp2 : (1/2 : ℝ) + (k : ℝ) = (k : ℝ) + 1/2 := by ring
  rw [h_exp1, h_exp2]
  -- Also fix the double factorial cast
  have h_df : ((k * 2 - 1).doubleFactorial : ℝ) = ((2 * k - 1).doubleFactorial : ℝ) := by
    simp [mul_comm]
  rw [h_df]

  -- Goal: (√Real.pi)⁻¹ * (√2)⁻¹ * ((1/2)^(-(k + 1/2)) * Gamma(k + 1/2)) = (2k-1)!!

  -- Use Real.Gamma_nat_add_half
  have hG := Real.Gamma_nat_add_half k
  -- hG: Gamma(k + 1/2) = (2k-1)!! * √Real.pi / 2^k
  rw [hG]
  -- Goal: (√Real.pi)⁻¹ * (√2)⁻¹ * ((1/2)^(-(k + 1/2)) * ((2k-1)!! * √Real.pi / 2^k)) = (2k-1)!!

  have h_temp := h_key k
  -- h_temp: (1/2)^(-(k + 1/2)) * (√Real.pi / 2^k) = √(2π)

  calc
    (√Real.pi)⁻¹ * (√2)⁻¹ * ((1/2 : ℝ) ^ (-((k : ℝ) + 1/2))) * (((2 * k - 1).doubleFactorial : ℝ) * √Real.pi / ((2 : ℝ) ^ (k : ℕ)))
        = ((√Real.pi)⁻¹ * (√2)⁻¹) * (((1/2 : ℝ) ^ (-((k : ℝ) + 1/2))) * (((2 * k - 1).doubleFactorial : ℝ) * √Real.pi / ((2 : ℝ) ^ (k : ℕ)))) := by ring
    _ = ((2 * k - 1).doubleFactorial : ℝ) * (((1/2 : ℝ) ^ (-((k : ℝ) + 1/2))) * (√Real.pi / ((2 : ℝ) ^ (k : ℕ)))) * ((√Real.pi)⁻¹ * (√2)⁻¹) := by ring
    _ = ((2 * k - 1).doubleFactorial : ℝ) * (√(2 * Real.pi)) * ((√Real.pi)⁻¹ * (√2)⁻¹) := by rw [h_temp]
    _ = ((2 * k - 1).doubleFactorial : ℝ) * ((√Real.pi)⁻¹ * (√2)⁻¹ * √(2 * Real.pi)) := by ring
    _ = ((2 * k - 1).doubleFactorial : ℝ) * 1 := by
      rw [show (√Real.pi)⁻¹ * (√2)⁻¹ * √(2 * Real.pi) = 1 by
        field_simp [show √Real.pi ≠ 0 from by positivity, show √2 ≠ 0 from by positivity, show √(2 * Real.pi) ≠ 0 from by positivity]
        rw [show √(2 * Real.pi) = √2 * √Real.pi by
          rw [Real.sqrt_mul (show 0 ≤ (2 : ℝ) from by norm_num) Real.pi, mul_comm]]
        ring]
    _ = ((2 * k - 1).doubleFactorial : ℝ) := by simp

theorem BcoDim.Vendor.AdversarialBco.Poly.gauss_mgf_sq (a : ℝ) (ha : a < 1 / 2) :
    ∫ x, Real.exp (a * x ^ 2) ∂(gaussianReal 0 1) = 1 / Real.sqrt (1 - 2 * a) := by
  have hb_pos : 0 < 1/2 - a := by linarith
  have h_one_ne_zero : (1 : NNReal) ≠ 0 := by norm_num
  have hpos : 0 < 1 - 2 * a := by linarith
  calc
    ∫ x, Real.exp (a * x ^ 2) ∂(gaussianReal 0 1)
        = ∫ x, gaussianPDFReal 0 1 x • Real.exp (a * x ^ 2) := by
      rw [integral_gaussianReal_eq_integral_smul h_one_ne_zero]
    _ = ∫ x, ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)) • Real.exp (a * x ^ 2) := by
      refine integral_congr_ae ?_
      filter_upwards with x
      rw [gaussianPDFReal_def 0 1]
      simp [sub_zero]
    _ = ∫ x, (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(x ^ 2) / 2) * Real.exp (a * x ^ 2)) := by
      refine integral_congr_ae ?_
      filter_upwards with x
      simp [smul_eq_mul, mul_assoc]
    _ = ∫ x, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp ((a - 1/2) * x ^ 2) := by
      refine integral_congr_ae ?_
      filter_upwards with x
      rw [← Real.exp_add]
      ring_nf
    _ = ∫ x, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1/2 - a) * x ^ 2) := by
      refine integral_congr_ae ?_
      filter_upwards with x
      ring_nf
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x, Real.exp (-(1/2 - a) * x ^ 2) := by
      rw [MeasureTheory.integral_const_mul]
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / (1/2 - a)) := by
      rw [integral_gaussian (1/2 - a)]
    _ = 1 / Real.sqrt (1 - 2 * a) := by
      have hsqrt_ne_zero : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
      calc
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / (1/2 - a))
            = Real.sqrt (Real.pi / (1/2 - a)) / Real.sqrt (2 * Real.pi) := by
          field_simp [hsqrt_ne_zero]
        _ = Real.sqrt ((Real.pi / (1/2 - a)) / (2 * Real.pi)) := by
          rw [Real.sqrt_div (by positivity : 0 ≤ Real.pi / (1/2 - a)) _]
        _ = Real.sqrt (1 / (2 * (1/2 - a))) := by
          field_simp
        _ = Real.sqrt (1 / (1 - 2 * a)) := by
          ring_nf
        _ = Real.sqrt 1 / Real.sqrt (1 - 2 * a) := by
          rw [Real.sqrt_div (show 0 ≤ (1 : ℝ) from by norm_num) _]
        _ = 1 / Real.sqrt (1 - 2 * a) := by norm_num


theorem BcoDim.Vendor.AdversarialBco.Poly.chi2_mgf (d : ℕ) (a : ℝ) (ha : a < 1 / 2) :
    ∫ W, Real.exp (a * ‖W‖ ^ 2) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = (1 / Real.sqrt (1 - 2 * a)) ^ d := by
  calc
    ∫ W, Real.exp (a * ‖W‖ ^ 2) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
        = ∫ W, Real.exp (a * ‖W‖ ^ 2) ∂((Measure.pi fun _ : Fin d => gaussianReal 0 1).map (WithLp.toLp 2)) := by
      rw [← map_pi_eq_stdGaussian]
    _ = ∫ x : Fin d → ℝ, Real.exp (a * ‖(WithLp.toLp 2) x‖ ^ 2) ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) := by
      simpa [MeasurableEquiv.coe_toLp] using integral_map_equiv (μ := Measure.pi (fun _ : Fin d => gaussianReal 0 1))
        (MeasurableEquiv.toLp 2 (Fin d → ℝ))
        (fun (W : EuclideanSpace ℝ (Fin d)) => Real.exp (a * ‖W‖ ^ 2))
    _ = ∫ x : Fin d → ℝ, Real.exp (a * (∑ i, (x i) ^ 2)) ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) := by
      refine integral_congr_ae ?_
      refine ae_of_all _ ?_
      intro x
      simp only
      rw [EuclideanSpace.real_norm_sq_eq]
    _ = ∫ x : Fin d → ℝ, (∏ i : Fin d, Real.exp (a * (x i) ^ 2)) ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) := by
      refine integral_congr_ae ?_
      refine ae_of_all _ ?_
      intro x
      simp only
      rw [Finset.mul_sum, Real.exp_sum]
    _ = ∏ i : Fin d, ∫ x, Real.exp (a * x ^ 2) ∂(gaussianReal 0 1) := by
      rw [integral_fintype_prod_eq_prod (fun (i : Fin d) (t : ℝ) => Real.exp (a * t ^ 2))]
    _ = ∏ i : Fin d, (1 / Real.sqrt (1 - 2 * a)) := by
      simp_rw [BcoDim.Vendor.AdversarialBco.Poly.gauss_mgf_sq a ha]
    _ = (1 / Real.sqrt (1 - 2 * a)) ^ d := by
      simp

namespace BcoDim.Vendor.AdversarialBco.Poly

universe u

/-! ## Assemblies -/

theorem gaussTailT1 : GaussTailT1 := fun b hb => ⟨gauss_tail_T1 b hb, gauss_tail_T1_abs b hb⟩

end BcoDim.Vendor.AdversarialBco.Poly
