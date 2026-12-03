/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
Ported from adversarial-bco, https://github.com/mt0-svg/adversarial-bco, commit 12ea203c8d15d60c1bd81ac7d4e89d227705ea24, file AdversarialBco/Lemmas.lean.
-/
module

public import Aesop.Main
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.Topology.UniformSpace.Uniformizable
public import Std.Internal.Order.Automation
public import Mathlib.Tactic.Linarith.NNRealPreprocessor

@[expose] public section

/-!
# Analytic lemmas on Gaussian laws, convexity and compactness

Lemmas that the proofs use: the Lipschitz constant of a function composed with an
affine map; the derivative of the standard Gaussian density and Gaussian integration by parts on `ℝ` and on `ℝ^d`;
Jensen's inequality at the centre of a symmetric law; `∫ x in Ioi 0, x exp (-x²/(2v)) = v` and the mean of `|x|` under
`gaussianReal 0 v`; the derivative of `log det (S + t D)` at `t = 0`; the convexity of a convolution with a nonnegative
kernel; the bounds `‖b‖ ≤ E ‖b + w‖` and `E ‖w‖ ≤ E ‖b + w‖` under a symmetric law; a bound on `s` from
`a s - l max (log s) 0 ≤ C`; a minimiser on a set with a compact sublevel set; the rotation invariance of the law of a
pair of independent standard Gaussian vectors; and the bound `√d` on the mean norm of a standard Gaussian vector.
-/

open MeasureTheory ProbabilityTheory Real Matrix

open Set in
/-- The derivative of the standard Gaussian density. -/
theorem BcoDim.Vendor.AdversarialBco.hasDerivAt_gaussianPDFReal_0_1 (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-(gaussianPDFReal 0 1 x) * x) x := by
  have h_gaussian_eq : gaussianPDFReal 0 1 = fun (t : ℝ) => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := by
    ext t; simp [gaussianPDFReal]
  rw [h_gaussian_eq]
  -- Now compute derivative of (√(2π))⁻¹ * exp(-t^2/2)
  set c := (Real.sqrt (2 * Real.pi))⁻¹ with hc
  have h_deriv_exp : HasDerivAt (fun (t : ℝ) => Real.exp (-(t ^ 2) / 2))
      (Real.exp (-(x ^ 2) / 2) * (-x)) x := by
    have h_inner : HasDerivAt (fun (t : ℝ) => -(t ^ 2) / 2) (-x) x := by
      have h_sq : HasDerivAt (fun (t : ℝ) => t ^ 2) (2 * x) x := by
        simpa [pow_two] using hasDerivAt_pow 2 x
      have h_neg_sq : HasDerivAt (fun (t : ℝ) => -(t ^ 2)) (-(2 * x)) x := by
        have := h_sq.neg
        -- this : HasDerivAt (-(fun t => t^2)) (-(2*x)) x
        -- we need : HasDerivAt (fun t => -(t^2)) (-(2*x)) x
        -- Note: -(fun t => t^2) = fun t => -(t^2) by definition
        -- But the types are different: HasDerivAt expects a function ℝ → ℝ
        -- Let's use `apply` with `this` after rewriting
        simpa [Pi.neg_def] using this
      have h_div : HasDerivAt (fun (t : ℝ) => -(t ^ 2) / 2) (-(2 * x) / 2) x :=
        h_neg_sq.div_const 2
      have h_simp : -(2 * x) / 2 = -x := by ring
      simpa [h_simp] using h_div
    simpa using h_inner.exp
  have h_const : HasDerivAt (fun (_ : ℝ) => c) 0 x :=
    hasDerivAt_const _ _
  have h_mul := HasDerivAt.mul h_const h_deriv_exp
  -- h_mul : HasDerivAt ((fun _ => c) * (fun t => exp(...))) (0 * exp(...) + c * (exp(...) * (-x))) x
  -- Simplify both the function and the derivative
  have h_simp_fun : ((fun (_ : ℝ) => c) * fun (t : ℝ) => Real.exp (-(t ^ 2) / 2)) =
      fun (t : ℝ) => c * Real.exp (-(t ^ 2) / 2) := rfl
  have h_simp_deriv : (0 : ℝ) * Real.exp (-(x ^ 2) / 2) + c * (Real.exp (-(x ^ 2) / 2) * (-x)) =
      -(c * (Real.exp (-(x ^ 2) / 2) * x)) := by
    ring
  -- h_mul : HasDerivAt (fun t => c * Real.exp (-t^2/2)) (0 * exp + c * (exp * (-x))) x
  -- Goal: HasDerivAt (fun t => c * Real.exp (-t^2/2)) (-((fun t => c * Real.exp (-t^2/2)) x) * x) x
  -- i.e., HasDerivAt (fun t => c * Real.exp (-t^2/2)) (-(c * Real.exp (-x^2/2) * x)) x
  -- h_mul' : HasDerivAt (fun t => c * Real.exp (-t^2/2)) (-(c * (Real.exp (-x^2/2) * x))) x
  -- We need to rewrite the goal's derivative to match h_mul'
  have h_mul' := h_mul
  rw [h_simp_fun] at h_mul'
  rw [h_simp_deriv] at h_mul'
  -- Now h_mul' : HasDerivAt (fun t => c * Real.exp (-t^2/2)) (-(c * (Real.exp (-x^2/2) * x))) x
  -- Goal : HasDerivAt (fun t => c * Real.exp (-t^2/2)) (-(c * Real.exp (-x^2/2) * x)) x
  -- These differ by associativity: c * (exp * x) vs (c * exp) * x
  -- We can simpa [mul_assoc] using h_mul'
  simpa [mul_assoc] using h_mul'

open Set in
theorem BcoDim.Vendor.AdversarialBco.gaussian_ibp_1d (H H' : ℝ → ℝ) (hH : ∀ x, HasDerivAt H (H' x) x)
    (hint1 : Integrable (fun x => x * H x) (gaussianReal 0 1)) (hint2 : Integrable H' (gaussianReal 0 1))
    (hint3 : Integrable H (gaussianReal 0 1)) :
    ∫ x, x * H x ∂(gaussianReal 0 1) = ∫ x, H' x ∂(gaussianReal 0 1) := by
  have hv : (1 : NNReal) ≠ 0 := one_ne_zero
  set φ := gaussianPDFReal 0 1 with hφ
  have hφ_deriv (x : ℝ) : HasDerivAt φ (-(φ x) * x) x := BcoDim.Vendor.AdversarialBco.hasDerivAt_gaussianPDFReal_0_1 x
  -- Rewrite integrals using integral_gaussianReal_eq_integral_smul
  have h_int_left : ∫ x, x * H x ∂(gaussianReal 0 1) = ∫ x, φ x • (x * H x) := by
    simpa [hφ] using integral_gaussianReal_eq_integral_smul hv (f := fun x => x * H x)
  have h_int_right : ∫ x, H' x ∂(gaussianReal 0 1) = ∫ x, φ x • H' x := by
    simpa [hφ] using integral_gaussianReal_eq_integral_smul hv (f := fun x => H' x)
  rw [h_int_left, h_int_right]
  -- Convert integrability hypotheses from gaussianReal to volume with density
  rw [gaussianReal_of_var_ne_zero _ hv] at hint1 hint2 hint3
  have h_int1' : Integrable (fun x => φ x • (x * H x)) := by
    have := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun x => gaussianPDF_lt_top)).mp hint1
    simpa [hφ, gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _)] using this
  have h_int2' : Integrable (fun x => φ x • H' x) := by
    have := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun x => gaussianPDF_lt_top)).mp hint2
    simpa [hφ, gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _)] using this
  have h_int3' : Integrable (fun x => φ x • H x) := by
    have := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun x => gaussianPDF_lt_top)).mp hint3
    simpa [hφ, gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _)] using this
  -- Apply integration by parts: integral_mul_deriv_eq_deriv_mul_of_integrable
  -- u := H, v := φ, u' := H', v' := fun x => -(φ x) * x
  have h_parts := integral_mul_deriv_eq_deriv_mul_of_integrable
    (hu := fun x hx => hH x)
    (hv := fun x hx => hφ_deriv x)
    (huv' := ?_)
    (hu'v := ?_)
    (huv := ?_)
  -- h_parts : ∫ x, H x * (-(φ x) * x) = -∫ x, H' x * φ x
  -- We need: ∫ x, φ x • (x * H x) = ∫ x, φ x • H' x
  -- Note: φ x • (x * H x) = x * H x * φ x = -(H x * (-(φ x) * x))
  -- and φ x • H' x = H' x * φ x
  -- So from h_parts: -∫ x, φ x • (x * H x) = -∫ x, φ x • H' x
  -- Cancel minus sign
  have h_eq1 : (fun x => φ x • (x * H x)) = (fun x => -(H x * (-(φ x) * x))) := by
    ext x; simp [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
  have h_eq2 : (fun x => φ x • H' x) = (fun x => H' x * φ x) := by
    ext x; simp [smul_eq_mul, mul_comm]
  rw [h_eq1, h_eq2]
  -- Goal: ∫ x, -(H x * (-(φ x) * x)) = ∫ x, H' x * φ x
  rw [integral_neg]
  -- Goal: -∫ x, H x * (-(φ x) * x) = ∫ x, H' x * φ x
  rw [h_parts]
  -- Goal: -(-∫ x, H' x * φ x) = ∫ x, H' x * φ x
  simp
  -- Now provide the integrability conditions
  · -- huv' : Integrable (H * (fun x => -(φ x) * x))
    -- Goal: Integrable (H * (fun x => -(φ x) * x))
    -- which is definitionally Integrable (fun x => H x * (-(φ x) * x))
    -- We have h_int1' : Integrable (fun x => φ x • (x * H x))
    -- Note: H x * (-(φ x) * x) = -(φ x • (x * H x)) by ring
    simpa [Pi.mul_def, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using h_int1'.neg
  · -- hu'v : Integrable (H' * φ)
    -- Goal: Integrable (H' * φ) which is definitionally Integrable (fun x => H' x * φ x)
    -- h_int2' : Integrable (fun x => φ x • H' x) = Integrable (fun x => φ x * H' x)
    -- By commutativity, these are equal
    simpa [Pi.mul_def, smul_eq_mul, mul_comm] using h_int2'
  · -- huv : Integrable (H * φ)
    -- Goal: Integrable (H * φ) which is definitionally Integrable (fun x => H x * φ x)
    -- h_int3' : Integrable (fun x => φ x • H x) = Integrable (fun x => φ x * H x)
    -- By commutativity, these are equal
    simpa [Pi.mul_def, smul_eq_mul, mul_comm] using h_int3'

open MeasureTheory ProbabilityTheory in
theorem BcoDim.Vendor.AdversarialBco.gaussian_ibp_pi {d : ℕ} (i : Fin d) (H D : (Fin d → ℝ) → ℝ)
    (hH : ∀ w u, HasDerivAt (fun v => H (Function.update w i v)) (D (Function.update w i u)) u)
    (hint1 : Integrable (fun w => w i * H w) (Measure.pi fun _ : Fin d => gaussianReal 0 1))
    (hint2 : Integrable D (Measure.pi fun _ : Fin d => gaussianReal 0 1))
    (hint3 : Integrable H (Measure.pi fun _ : Fin d => gaussianReal 0 1)) :
    ∫ w, w i * H w ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) =
      ∫ w, D w ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) := by
  -- If d = 0, then i : Fin 0 is impossible
  have h_ne_zero : d ≠ 0 := by
    intro h
    have : Fin 0 := by rw [h] at i; exact i
    exact Fin.elim0 this
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h_ne_zero
  subst hk
  -- Now d = k.succ, i : Fin (k.succ)
  let μ := fun _ : Fin (k.succ) => gaussianReal 0 1
  let γ := gaussianReal 0 1
  let ν := Measure.pi fun j : Fin k => μ (i.succAbove j)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k.succ) => ℝ) i).symm
  -- e : ℝ × ((j : Fin k) → ℝ) ≃ᵐ ((j : Fin (k.succ)) → ℝ)
  have h_meas_preserve : MeasurePreserving e ((γ).prod ν) (Measure.pi μ) := by
    have h := measurePreserving_piFinSuccAbove μ i
    exact h.symm
  have h_map_eq : Measure.map e ((γ).prod ν) = Measure.pi μ := h_meas_preserve.map_eq
  -- Use integral_map_equiv to change variables
  have hL : ∫ w, w i * H w ∂(Measure.pi μ) = ∫ (p : ℝ × ((j : Fin k) → ℝ)), (e p) i * H (e p) ∂((γ).prod ν) := by
    rw [← h_map_eq, integral_map_equiv e]
  have hR : ∫ w, D w ∂(Measure.pi μ) = ∫ (p : ℝ × ((j : Fin k) → ℝ)), D (e p) ∂((γ).prod ν) := by
    rw [← h_map_eq, integral_map_equiv e]
  rw [hL, hR]
  -- Key property: (e p) i = p.1
  have h_e_i (p : ℝ × ((j : Fin k) → ℝ)) : (e p) i = p.1 := by
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp [Fin.insertNthEquiv_apply]
  -- Rewrite using h_e_i
  have hL' : ∫ (p : ℝ × ((j : Fin k) → ℝ)), (e p) i * H (e p) ∂((γ).prod ν) =
            ∫ (p : ℝ × ((j : Fin k) → ℝ)), p.1 * H (e p) ∂((γ).prod ν) := by
    refine integral_congr_ae ?_
    filter_upwards with p
    rw [h_e_i p]
  rw [hL']
  -- Goal: ∫ p, p.1 * H (e p) ∂(γ.prod ν) = ∫ p, D (e p) ∂(γ.prod ν)
  -- Transport integrability hypotheses through the measure-preserving map
  have hint1' : Integrable (fun (p : ℝ × ((j : Fin k) → ℝ)) => p.1 * H (e p)) ((γ).prod ν) := by
    have h1_map : Integrable (fun w => w i * H w) (Measure.map e ((γ).prod ν)) := by rwa [h_map_eq]
    have h1_comp := (integrable_map_equiv e (fun w => w i * H w) (μ := (γ).prod ν)).mp h1_map
    have : ((fun w => w i * H w) ∘ e) = (fun (p : ℝ × ((j : Fin k) → ℝ)) => p.1 * H (e p)) := by
      ext p; simp [h_e_i p]
    rwa [this] at h1_comp
  have hint2' : Integrable (fun (p : ℝ × ((j : Fin k) → ℝ)) => D (e p)) ((γ).prod ν) := by
    have h2_map : Integrable D (Measure.map e ((γ).prod ν)) := by rwa [h_map_eq]
    have h2_comp := (integrable_map_equiv e D (μ := (γ).prod ν)).mp h2_map
    have : (D ∘ e) = (fun (p : ℝ × ((j : Fin k) → ℝ)) => D (e p)) := rfl
    rwa [this] at h2_comp
  have hint3' : Integrable (fun (p : ℝ × ((j : Fin k) → ℝ)) => H (e p)) ((γ).prod ν) := by
    have h3_map : Integrable H (Measure.map e ((γ).prod ν)) := by rwa [h_map_eq]
    have h3_comp := (integrable_map_equiv e H (μ := (γ).prod ν)).mp h3_map
    have : (H ∘ e) = (fun (p : ℝ × ((j : Fin k) → ℝ)) => H (e p)) := rfl
    rwa [this] at h3_comp
  -- Now use integral_prod and integral_integral_swap
  rw [integral_prod _ hint1', integral_prod _ hint2']
  simp
  -- Goal: ∫ (x : ℝ), ∫ (w' : (j : Fin k) → ℝ), x * H (e (x, w')) ∂ν ∂γ =
  --       ∫ (x : ℝ), ∫ (w' : (j : Fin k) → ℝ), D (e (x, w')) ∂ν ∂γ
  -- Now use integral_integral_swap to swap the order of integration
  have h_swap1 : ∫ (x : ℝ), ∫ (w' : (j : Fin k) → ℝ), x * H (e (x, w')) ∂ν ∂γ =
                ∫ (w' : (j : Fin k) → ℝ), ∫ (x : ℝ), x * H (e (x, w')) ∂γ ∂ν := by
    have h_uncurry : Function.uncurry (fun (x : ℝ) (w' : (j : Fin k) → ℝ) => x * H (e (x, w'))) =
                    (fun (p : ℝ × ((j : Fin k) → ℝ)) => p.1 * H (e p)) := by
      ext p; cases p; simp
    have h_int_uncurry : Integrable (Function.uncurry (fun (x : ℝ) (w' : (j : Fin k) → ℝ) => x * H (e (x, w')))) ((γ).prod ν) := by
      rwa [h_uncurry]
    rw [integral_integral_swap h_int_uncurry]
  have h_swap2 : ∫ (x : ℝ), ∫ (w' : (j : Fin k) → ℝ), D (e (x, w')) ∂ν ∂γ =
                ∫ (w' : (j : Fin k) → ℝ), ∫ (x : ℝ), D (e (x, w')) ∂γ ∂ν := by
    have h_uncurry : Function.uncurry (fun (x : ℝ) (w' : (j : Fin k) → ℝ) => D (e (x, w'))) =
                    (fun (p : ℝ × ((j : Fin k) → ℝ)) => D (e p)) := by
      ext p; cases p; simp
    have h_int_uncurry : Integrable (Function.uncurry (fun (x : ℝ) (w' : (j : Fin k) → ℝ) => D (e (x, w')))) ((γ).prod ν) := by
      rwa [h_uncurry]
    rw [integral_integral_swap h_int_uncurry]
  rw [h_swap1, h_swap2]
  -- Goal: ∫ (w' : (j : Fin k) → ℝ), ∫ (x : ℝ), x * H (e (x, w')) ∂γ ∂ν =
  --       ∫ (w' : (j : Fin k) → ℝ), ∫ (x : ℝ), D (e (x, w')) ∂γ ∂ν
  -- Now apply integral_congr_ae: it suffices to show the inner integrals are equal for a.e. w'
  refine integral_congr_ae ?_
  -- Get the a.e. properties from Fubini
  have h_ae1 : ∀ᵐ (w' : (j : Fin k) → ℝ) ∂ν, Integrable (fun (x : ℝ) => x * H (e (x, w'))) γ := by
    have h := hint1'.prod_left_ae
    simpa using h
  have h_ae2 : ∀ᵐ (w' : (j : Fin k) → ℝ) ∂ν, Integrable (fun (x : ℝ) => D (e (x, w'))) γ := by
    have h := hint2'.prod_left_ae
    simpa using h
  have h_ae3 : ∀ᵐ (w' : (j : Fin k) → ℝ) ∂ν, Integrable (fun (x : ℝ) => H (e (x, w'))) γ := by
    have h := hint3'.prod_left_ae
    simpa using h
  -- Intersect the a.e. sets
  filter_upwards [h_ae1, h_ae2, h_ae3] with w' h1 h2 h3
  -- For a fixed w', define:
  let H_w' := fun (x : ℝ) => H (e (x, w'))
  let D_w' := fun (x : ℝ) => D (e (x, w'))
  -- Need to show: ∫ x, x * H_w'(x) ∂γ = ∫ x, D_w'(x) ∂γ
  -- Apply gaussian_ibp_1d
  have h_deriv (x : ℝ) : HasDerivAt H_w' (D_w' x) x := by
    have h := hH (e (x, w')) x
    -- h : HasDerivAt (fun v => H (Function.update (e (x, w')) i v)) (D (Function.update (e (x, w')) i x)) x
    -- We need to rewrite using the properties of Fin.insertNth
    -- First, note that e = Fin.insertNthEquiv (fun _ => ℝ) i
    -- And Fin.insertNthEquiv_apply gives: e (x, w') = Fin.insertNth i x w'
    -- So we can work with Fin.insertNth directly
    have h_update1 (v : ℝ) : Function.update (e (x, w')) i v = e (v, w') := by
      -- Rewrite e as Fin.insertNth
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
      -- Now we need: Function.update (Fin.insertNth i x w') i v = Fin.insertNth i v w'
      -- This is true by the properties of Fin.insertNth
      -- Let's prove it inline
      ext j
      by_cases hji : j = i
      · subst hji; simp [Fin.insertNth_apply_same]
      · have h := Fin.exists_succAbove_eq hji
        obtain ⟨k, hk⟩ := h
        subst hk
        simp [Fin.insertNth_apply_succAbove]
    have h_update2 : Function.update (e (x, w')) i x = e (x, w') := by
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
      simp
    -- Now rewrite h using h_update1 and h_update2
    simpa [h_update1, h_update2, H_w', D_w'] using h
  -- Apply gaussian_ibp_1d
  exact BcoDim.Vendor.AdversarialBco.gaussian_ibp_1d H_w' D_w' h_deriv h1 h2 h3


open Set Filter in
/-- `∫ x in Ioi 0, x * exp (-x^2/(2 v)) = v` for `v > 0`. -/
theorem BcoDim.Vendor.AdversarialBco.integral_Ioi_mul_exp_neg_sq_div_two_var (v : ℝ) (hv : 0 < v) :
    ∫ x in Ioi (0 : ℝ), rexp (-x ^ 2 / (2 * v)) * x = v := by
  set F : ℝ → ℝ := fun x => -v * rexp (-x ^ 2 / (2 * v)) with hF
  set f : ℝ → ℝ := fun x => rexp (-x ^ 2 / (2 * v)) * x with hf
  have h_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (f x) x := by
    intro x hx
    dsimp [F, f]
    have h_deriv_inner : HasDerivAt (fun x : ℝ => -x ^ 2 / (2 * v)) (-x / v) x := by
      have h_neg_sq : HasDerivAt (fun x : ℝ => -x ^ 2) (-(2 * x)) x := by
        have h_sq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        simpa [show (fun x : ℝ => -x ^ 2) = -(fun x : ℝ => x ^ 2) by ext; simp] using HasDerivAt.neg h_sq
      have h_const_inv : HasDerivAt (fun _ : ℝ => (2 * v)⁻¹) 0 x := by
        exact hasDerivAt_const _ _
      have h_mul : HasDerivAt (fun x : ℝ => (-x ^ 2) * (2 * v)⁻¹)
          ((-(2 * x)) * (2 * v)⁻¹ + (-x ^ 2) * 0) x :=
        HasDerivAt.mul h_neg_sq h_const_inv
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, add_zero, hv.ne.symm] using h_mul
    have h_exp_deriv : HasDerivAt (fun x : ℝ => rexp (-x ^ 2 / (2 * v)))
        (rexp (-x ^ 2 / (2 * v)) * (-x / v)) x := by
      refine (Real.hasDerivAt_exp _).comp x h_deriv_inner
    have h_final : HasDerivAt (fun x : ℝ => -v * rexp (-x ^ 2 / (2 * v)))
        (-v * (rexp (-x ^ 2 / (2 * v)) * (-x / v))) x :=
      HasDerivAt.const_mul (-v) h_exp_deriv
    have h_simp : -v * (rexp (-x ^ 2 / (2 * v)) * (-x / v)) = rexp (-x ^ 2 / (2 * v)) * x := by
      field_simp [hv.ne.symm]
    simpa [h_simp] using h_final
  have h_cont : ContinuousWithinAt F (Ici (0 : ℝ)) 0 := by
    dsimp [F]
    refine Continuous.continuousWithinAt ?_
    continuity
  have h_tendsto : Tendsto F atTop (nhds (0 : ℝ)) := by
    dsimp [F]
    have h_sq_tendsto : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have h_neg_sq_tendsto : Tendsto (fun x : ℝ => -x ^ 2) atTop atBot :=
      tendsto_neg_atTop_atBot.comp h_sq_tendsto
    have hpos : 0 < 2 * v := by nlinarith
    have h_inner : Tendsto (fun x : ℝ => -x ^ 2 / (2 * v)) atTop atBot :=
      h_neg_sq_tendsto.atBot_div_const hpos
    have h_exp : Tendsto (fun x : ℝ => rexp (-x ^ 2 / (2 * v))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp h_inner
    have h_mul : Tendsto (fun x : ℝ => -v * rexp (-x ^ 2 / (2 * v))) atTop (nhds (-v * 0)) :=
      tendsto_const_nhds.mul h_exp
    simpa [mul_zero] using h_mul
  have h_integrable : IntegrableOn f (Ioi (0 : ℝ)) volume := by
    dsimp [f]
    have hb : 0 < (2 * v)⁻¹ := by
      refine inv_pos.mpr ?_
      nlinarith [hv]
    have hs : -1 < (1 : ℝ) := by norm_num
    have h_int : IntegrableOn (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-(2 * v)⁻¹ * x ^ 2)) (Ioi 0) volume :=
      integrableOn_rpow_mul_exp_neg_mul_sq hb hs
    simpa [rpow_one, div_eq_inv_mul, mul_comm] using h_int
  rw [integral_Ioi_of_hasDerivAt_of_tendsto h_cont h_deriv h_integrable h_tendsto]
  dsimp [F]
  simp


open Set Filter in
theorem BcoDim.Vendor.AdversarialBco.integral_abs_gaussianReal (v : NNReal) :
    ∫ x, |x| ∂(gaussianReal 0 v) = Real.sqrt (2 * v / Real.pi) := by
  by_cases hv : (v : ℝ) = 0
  · have hv' : v = 0 := by exact_mod_cast hv
    subst hv'
    simp [gaussianReal_zero_var]
  · have hv_ne_zero : v ≠ 0 := by
      intro h; apply hv; exact_mod_cast h
    have hv_pos : 0 < (v : ℝ) := by
      by_contra! h
      have h_eq : (v : ℝ) = 0 := by linarith
      exact hv h_eq
    rw [integral_gaussianReal_eq_integral_smul hv_ne_zero]
    simp_rw [smul_eq_mul]
    rw [gaussianPDFReal_def 0 v]
    simp only [sub_zero]
    -- ∫ x, ((√(2πv))⁻¹ * rexp(-x²/(2v))) * |x|
    -- Factor out the constant (√(2πv))⁻¹
    have h_factor : (fun x : ℝ => ((Real.sqrt (2 * π * (v : ℝ)))⁻¹ * rexp (-x ^ 2 / (2 * (v : ℝ)))) * |x|) =
        (fun x : ℝ => (Real.sqrt (2 * π * (v : ℝ)))⁻¹ * (rexp (-x ^ 2 / (2 * (v : ℝ))) * |x|)) := by
      ext x; ring
    rw [h_factor, integral_const_mul]
    -- Now: (√(2πv))⁻¹ * ∫ x, rexp (-x ^ 2 / (2 * (v : ℝ))) * |x|
    -- Use integral_comp_abs with f(x) = x * rexp(-x²/(2v))
    -- Then f(|x|) = |x| * rexp(-|x|²/(2v)) = |x| * rexp(-x²/(2v))
    -- And ∫_Ioi 0 f(x) dx = ∫_Ioi 0 x * rexp(-x²/(2v)) dx = v
    set f : ℝ → ℝ := fun x => rexp (-x ^ 2 / (2 * (v : ℝ))) * x with hf
    have h_abs_eq : (fun x : ℝ => rexp (-x ^ 2 / (2 * (v : ℝ))) * |x|) = fun x => f |x| := by
      ext x
      dsimp [f]
      simp [sq_abs]
    rw [h_abs_eq, integral_comp_abs]
    -- Now: (√(2πv))⁻¹ * (2 * ∫ x in Ioi 0, f x)
    rw [hf]
    -- (√(2πv))⁻¹ * (2 * ∫ x in Ioi 0, rexp (-x ^ 2 / (2 * (v : ℝ))) * x)
    rw [BcoDim.Vendor.AdversarialBco.integral_Ioi_mul_exp_neg_sq_div_two_var (v : ℝ) hv_pos]
    -- Now: (√(2πv))⁻¹ * (2 * v) = √(2v/π)
    -- Square both sides
    have h_eq_sq : ((Real.sqrt (2 * π * (v : ℝ)))⁻¹ * (2 * (v : ℝ))) ^ 2 = (Real.sqrt (2 * (v : ℝ) / π)) ^ 2 := by
      calc
        ((Real.sqrt (2 * π * (v : ℝ)))⁻¹ * (2 * (v : ℝ))) ^ 2
            = (2 * (v : ℝ)) ^ 2 / ((Real.sqrt (2 * π * (v : ℝ))) ^ 2) := by ring
        _ = (4 * (v : ℝ) ^ 2) / (2 * π * (v : ℝ)) := by
          rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * π * (v : ℝ))]
          ring
        _ = 2 * (v : ℝ) / π := by
          field_simp [hv_pos.ne.symm]
          ring
        _ = (Real.sqrt (2 * (v : ℝ) / π)) ^ 2 := by
          rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * (v : ℝ) / π)]
    have h_nonneg_left : 0 ≤ (Real.sqrt (2 * π * (v : ℝ)))⁻¹ * (2 * (v : ℝ)) := by
      positivity
    have h_nonneg_right : 0 ≤ Real.sqrt (2 * (v : ℝ) / π) := by positivity
    -- From equality of squares and nonnegativity, we get equality
    have h_eq : (Real.sqrt (2 * π * (v : ℝ)))⁻¹ * (2 * (v : ℝ)) = Real.sqrt (2 * (v : ℝ) / π) := by
      nlinarith
    rw [h_eq]


open MeasureTheory in
theorem BcoDim.Vendor.AdversarialBco.convexOn_convolution {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (hF : ConvexOn ℝ Set.univ F)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : ∀ y, 0 ≤ φ y)
    (hint : ∀ x, Integrable (fun y => F (x - y) * φ y)) :
    ConvexOn ℝ Set.univ (fun x => ∫ y, F (x - y) * φ y) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  simp at hx hy
  have hkey : ∀ z, (a • x + b • y) - z = a • (x - z) + b • (y - z) := by
    intro z
    calc
      (a • x + b • y) - z = (a • x + b • y) - (a + b) • z := by simp [hab]
      _ = (a • x + b • y) - (a • z + b • z) := by simp [add_smul]
      _ = (a • x - a • z) + (b • y - b • z) := by abel
      _ = a • (x - z) + b • (y - z) := by simp [smul_sub]
  have hpointwise : ∀ z, F ((a • x + b • y) - z) * φ z ≤ (a • F (x - z) + b • F (y - z)) * φ z := by
    intro z
    rw [hkey z]
    have hF_convex := hF.2 (Set.mem_univ (x - z)) (Set.mem_univ (y - z)) ha hb hab
    have h_nonneg := hφ z
    have h_mul := mul_le_mul_of_nonneg_right hF_convex h_nonneg
    exact h_mul
  have hleft_int : Integrable (fun z => F ((a • x + b • y) - z) * φ z) volume := hint (a • x + b • y)
  have hright_int : Integrable (fun z => (a • F (x - z) + b • F (y - z)) * φ z) volume := by
    have h1 : Integrable (fun z => F (x - z) * φ z) volume := hint x
    have h2 : Integrable (fun z => F (y - z) * φ z) volume := hint y
    have h1' : Integrable (fun z => a • (F (x - z) * φ z)) volume := (h1.smul a)
    have h2' : Integrable (fun z => b • (F (y - z) * φ z)) volume := (h2.smul b)
    have hsum : Integrable (fun z => a • (F (x - z) * φ z) + b • (F (y - z) * φ z)) volume :=
      h1'.add h2'
    simpa [smul_eq_mul, mul_add, add_mul, mul_comm, mul_left_comm, mul_assoc] using hsum
  have hright_int' : Integrable (fun z => a • (F (x - z) * φ z)) volume := (hint x).smul a
  have hright_int'' : Integrable (fun z => b • (F (y - z) * φ z)) volume := (hint y).smul b
  calc
    (∫ z, F ((a • x + b • y) - z) * φ z) ≤ (∫ z, (a • F (x - z) + b • F (y - z)) * φ z) :=
      integral_mono hleft_int hright_int hpointwise
    _ = (∫ z, a • (F (x - z) * φ z) + b • (F (y - z) * φ z)) := by
      refine integral_congr_ae ?_
      filter_upwards with z
      ring
    _ = (∫ z, a • (F (x - z) * φ z)) + (∫ z, b • (F (y - z) * φ z)) :=
      integral_add hright_int' hright_int''
    _ = a • (∫ z, F (x - z) * φ z) + b • (∫ z, F (y - z) * φ z) := by
      rw [integral_smul, integral_smul]


/-- The rotation of a pair of independent standard Gaussian vectors by an angle `θ` preserves their law. -/
theorem BcoDim.Vendor.AdversarialBco.stdGaussian_prod_rotation (d : ℕ) (θ : ℝ) :
    ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          (Real.cos θ • p.1 - Real.sin θ • p.2, Real.sin θ • p.1 + Real.cos θ • p.2)) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  set E := EuclideanSpace ℝ (Fin d)
  have hrot : (fun p : E × E => (Real.cos θ • p.1 - Real.sin θ • p.2, Real.sin θ • p.1 + Real.cos θ • p.2)) =
      (ContinuousLinearMap.rotation (-θ) : E × E → E × E) := by
    refine funext fun p => ?_
    simp [ContinuousLinearMap.rotation_apply, Real.cos_neg, Real.sin_neg, sub_eq_add_neg]
  rw [hrot]
  have h_mean_zero : ∀ L : StrongDual ℝ E, (stdGaussian E)[L] = 0 := by
    intro L; simp [ProbabilityTheory.integral_strongDual_stdGaussian]
  exact ProbabilityTheory.IsGaussian.map_rotation_eq_self_of_forall_strongDual_eq_zero h_mean_zero (-θ)

