/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
Ported from adversarial-bco, https://github.com/mt0-svg/adversarial-bco, commit 12ea203c8d15d60c1bd81ac7d4e89d227705ea24, file AdversarialBco/Poly/PgLemmasProof.lean.
-/
module

public import BcoDim.Vendor.AdversarialBco.Poly.PgLemmas
public import BcoDim.Vendor.AdversarialBco.Body.Gauss

@[expose] public section

/-!
# The lemmas of the theorem of Procedure PG: proofs

Proofs of the interface statements of `BcoDim/Vendor/AdversarialBco/Poly/PgLemmas.lean` (the symmetric Gaussian
position lemma, the domain facts (D1), the log-determinant concavity, Proposition A, the moments of Lemma E, the
pathwise bound of Lemma SGD), from the results of `BcoDim/Vendor/AdversarialBco/Poly/PosGaussProof.lean`.

The leaves, then the assemblies, one theorem per `Prop` named after it in lower camel case,
close the file.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal Pointwise Topology
open Filter

/-! ## Leaves -/

theorem BcoDim.Vendor.AdversarialBco.Poly.gaussMoments_main (d : ℕ) :
    ∫ g, ‖g‖ ^ 4 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = (d : ℝ) * (d + 2) ∧ ∫ g, ‖g‖ ^ 6 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = (d : ℝ) * (d + 2) * (d + 4) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have h_mom2 : ∫ g, ‖g‖ ^ 2 ∂μ = (d : ℝ) :=
    (BcoDim.Vendor.AdversarialBco.Body.gauss_moments d).1
  have h_int2 : Integrable (fun g : EuclideanSpace ℝ (Fin d) => ‖g‖ ^ 2) μ := by
    have h_mem : MemLp id (2 : ENNReal) μ := IsGaussian.memLp_id μ (2 : ENNReal) (by norm_num)
    have h_mem' : MemLp id (2 : ℕ) μ := by
      simpa using h_mem
    exact h_mem'.integrable_norm_pow (by norm_num)
  have h_int4 : Integrable (fun g : EuclideanSpace ℝ (Fin d) => ‖g‖ ^ 4) μ := by
    have h_mem : MemLp id (4 : ENNReal) μ := IsGaussian.memLp_id μ (4 : ENNReal) (by norm_num)
    have h_mem' : MemLp id (4 : ℕ) μ := by
      simpa using h_mem
    exact h_mem'.integrable_norm_pow (by norm_num)
  have h_int6 : Integrable (fun g : EuclideanSpace ℝ (Fin d) => ‖g‖ ^ 6) μ := by
    have h_mem : MemLp id (6 : ENNReal) μ := IsGaussian.memLp_id μ (6 : ENNReal) (by norm_num)
    have h_mem' : MemLp id (6 : ℕ) μ := by
      simpa using h_mem
    exact h_mem'.integrable_norm_pow (by norm_num)
  have h_bound_sq (g : EuclideanSpace ℝ (Fin d)) : |‖g‖ ^ 2| ≤ (2 : ℝ) * Real.exp (‖g‖) := by
    have h_nonneg : 0 ≤ ‖g‖ := norm_nonneg _
    have h_sq_nonneg : 0 ≤ ‖g‖ ^ 2 := pow_nonneg h_nonneg 2
    rw [abs_of_nonneg h_sq_nonneg]
    have h := Real.pow_div_factorial_le_exp ‖g‖ h_nonneg 2
    have h_fact : (Nat.factorial 2 : ℝ) = 2 := by norm_num
    rw [h_fact] at h
    linarith
  have h_bound_deriv_sq (g : EuclideanSpace ℝ (Fin d)) : ‖(2 : ℝ) • innerSL ℝ g‖ ≤ (2 : ℝ) * Real.exp (‖g‖) := by
    calc
      ‖(2 : ℝ) • innerSL ℝ g‖ = (2 : ℝ) * ‖innerSL ℝ g‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      _ = (2 : ℝ) * ‖g‖ := by rw [innerSL_apply_norm]
      _ ≤ (2 : ℝ) * Real.exp (‖g‖) := by
        have h := Real.add_one_le_exp (‖g‖)
        linarith
  have h_deriv_sq (g : EuclideanSpace ℝ (Fin d)) : HasFDerivAt (fun g => ‖g‖ ^ 2) ((2 : ℝ) • innerSL ℝ g) g := by
    convert (hasStrictFDerivAt_norm_sq g).hasFDerivAt using 1
    ext x; simp
  have h_stein_sq := BcoDim.Vendor.AdversarialBco.Body.stein_radial (fun g => ‖g‖ ^ 2) (fun g => (2 : ℝ) • innerSL ℝ g)
    h_deriv_sq (2 : ℝ) (1 : ℝ) (by simpa [one_mul] using h_bound_sq) (by simpa [one_mul] using h_bound_deriv_sq)
  have h_sq_deriv_val (g : EuclideanSpace ℝ (Fin d)) : ((2 : ℝ) • innerSL ℝ g) g = (2 : ℝ) * ‖g‖ ^ 2 := by
    simp [innerSL_apply_apply]
  have h_mom4 : ∫ g, ‖g‖ ^ 4 ∂μ = (d : ℝ) * ((d : ℝ) + 2) := by
    have h_left : ∫ g, ((2 : ℝ) • innerSL ℝ g) g ∂μ = (2 : ℝ) * ∫ g, ‖g‖ ^ 2 ∂μ := by
      simp_rw [h_sq_deriv_val]
      simpa using integral_smul (2 : ℝ) (fun g => ‖g‖ ^ 2)
    have h_right : ∫ g, (‖g‖ ^ 2) * (‖g‖ ^ 2 - (d : ℝ)) ∂μ =
        ∫ g, ‖g‖ ^ 4 ∂μ - (d : ℝ) * ∫ g, ‖g‖ ^ 2 ∂μ := by
      calc
        ∫ g, (‖g‖ ^ 2) * (‖g‖ ^ 2 - (d : ℝ)) ∂μ =
            ∫ g, (‖g‖ ^ 4 - (d : ℝ) * ‖g‖ ^ 2) ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards with g
          ring
        _ = (∫ g, ‖g‖ ^ 4 ∂μ) - ∫ g, (d : ℝ) * ‖g‖ ^ 2 ∂μ := by
          rw [integral_sub h_int4 (h_int2.const_mul (d : ℝ))]
        _ = (∫ g, ‖g‖ ^ 4 ∂μ) - (d : ℝ) * ∫ g, ‖g‖ ^ 2 ∂μ := by
          apply congrArg (fun t => (∫ g, ‖g‖ ^ 4 ∂μ) - t)
          simpa using integral_smul (d : ℝ) (fun g => ‖g‖ ^ 2)
    rw [h_left, h_right] at h_stein_sq
    rw [h_mom2] at h_stein_sq
    have h_eq : (2 : ℝ) * (d : ℝ) = ∫ g, ‖g‖ ^ 4 ∂μ - (d : ℝ) * (d : ℝ) := by
      linarith
    linarith
  have h_bound_4 (g : EuclideanSpace ℝ (Fin d)) : |‖g‖ ^ 4| ≤ (24 : ℝ) * Real.exp (‖g‖) := by
    have h_nonneg : 0 ≤ ‖g‖ := norm_nonneg _
    have h_sq_nonneg : 0 ≤ ‖g‖ ^ 4 := pow_nonneg h_nonneg 4
    rw [abs_of_nonneg h_sq_nonneg]
    have h := Real.pow_div_factorial_le_exp ‖g‖ h_nonneg 4
    have h_fact : (Nat.factorial 4 : ℝ) = 24 := by norm_num
    rw [h_fact] at h
    linarith
  have h_bound_deriv_4 (g : EuclideanSpace ℝ (Fin d)) : ‖(4 * ‖g‖ ^ 2) • innerSL ℝ g‖ ≤ (24 : ℝ) * Real.exp (‖g‖) := by
    calc
      ‖(4 * ‖g‖ ^ 2) • innerSL ℝ g‖ = (4 * ‖g‖ ^ 2) * ‖innerSL ℝ g‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 4 * ‖g‖ ^ 2)]
      _ = (4 * ‖g‖ ^ 2) * ‖g‖ := by rw [innerSL_apply_norm]
      _ = 4 * ‖g‖ ^ 3 := by ring
      _ ≤ 4 * ((Nat.factorial 3 : ℝ) * Real.exp (‖g‖)) := by
        have h_nonneg : 0 ≤ ‖g‖ := norm_nonneg _
        have h := Real.pow_div_factorial_le_exp ‖g‖ h_nonneg 3
        have h_fact : (Nat.factorial 3 : ℝ) = 6 := by norm_num
        rw [h_fact] at h ⊢
        -- h : ‖g‖ ^ 3 / 6 ≤ Real.exp (‖g‖)
        -- goal: 4 * ‖g‖ ^ 3 ≤ 4 * (6 * Real.exp (‖g‖))
        have h' : ‖g‖ ^ 3 ≤ 6 * Real.exp (‖g‖) := by linarith
        nlinarith
      _ = 24 * Real.exp (‖g‖) := by ring
  have h_deriv_4 (g : EuclideanSpace ℝ (Fin d)) : HasFDerivAt (fun g => ‖g‖ ^ 4) ((4 * ‖g‖ ^ 2) • innerSL ℝ g) g := by
    have h_sq : HasFDerivAt (fun g => ‖g‖ ^ 2) (2 • innerSL ℝ g) g := by
      simpa using (hasStrictFDerivAt_norm_sq g).hasFDerivAt
    have h_pow := h_sq.pow 2
    convert h_pow using 1
    · ext x; ring
    · ext h; simp [innerSL_apply_apply]; ring
  have h_stein_4 := BcoDim.Vendor.AdversarialBco.Body.stein_radial (fun g => ‖g‖ ^ 4) (fun g => (4 * ‖g‖ ^ 2) • innerSL ℝ g)
    h_deriv_4 (24 : ℝ) (1 : ℝ) (by simpa [one_mul] using h_bound_4) (by simpa [one_mul] using h_bound_deriv_4)
  have h_4_deriv_val (g : EuclideanSpace ℝ (Fin d)) : ((4 * ‖g‖ ^ 2) • innerSL ℝ g) g = (4 : ℝ) * ‖g‖ ^ 4 := by
    simp [innerSL_apply_apply]
    ring
  have h_mom6 : ∫ g, ‖g‖ ^ 6 ∂μ = (d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4) := by
    have h_left : ∫ g, ((4 * ‖g‖ ^ 2) • innerSL ℝ g) g ∂μ = (4 : ℝ) * ∫ g, ‖g‖ ^ 4 ∂μ := by
      simp_rw [h_4_deriv_val]
      simpa using integral_smul (4 : ℝ) (fun g => ‖g‖ ^ 4)
    have h_right : ∫ g, (‖g‖ ^ 4) * (‖g‖ ^ 2 - (d : ℝ)) ∂μ =
        ∫ g, ‖g‖ ^ 6 ∂μ - (d : ℝ) * ∫ g, ‖g‖ ^ 4 ∂μ := by
      calc
        ∫ g, (‖g‖ ^ 4) * (‖g‖ ^ 2 - (d : ℝ)) ∂μ =
            ∫ g, (‖g‖ ^ 6 - (d : ℝ) * ‖g‖ ^ 4) ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards with g
          ring
        _ = (∫ g, ‖g‖ ^ 6 ∂μ) - ∫ g, (d : ℝ) * ‖g‖ ^ 4 ∂μ := by
          rw [integral_sub h_int6 (h_int4.const_mul (d : ℝ))]
        _ = (∫ g, ‖g‖ ^ 6 ∂μ) - (d : ℝ) * ∫ g, ‖g‖ ^ 4 ∂μ := by
          apply congrArg (fun t => (∫ g, ‖g‖ ^ 6 ∂μ) - t)
          simpa using integral_smul (d : ℝ) (fun g => ‖g‖ ^ 4)
    rw [h_left, h_right] at h_stein_4
    rw [h_mom4] at h_stein_4
    have h_eq : (4 : ℝ) * ((d : ℝ) * ((d : ℝ) + 2)) = ∫ g, ‖g‖ ^ 6 ∂μ - (d : ℝ) * ((d : ℝ) * ((d : ℝ) + 2)) := by
      linarith
    linarith
  exact And.intro h_mom4 h_mom6


/-! ## Assemblies -/

namespace BcoDim.Vendor.AdversarialBco.Poly

theorem gaussMoments : GaussMoments := gaussMoments_main

end BcoDim.Vendor.AdversarialBco.Poly
