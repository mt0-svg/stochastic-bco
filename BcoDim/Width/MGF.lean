/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.Distributions.Gaussian.Real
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
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation
public import Std.Tactic.BVDecide.Normalize.Prop

@[expose] public section

/-!
# Lemma C.3 of the paper

A real variable dominated by `A |G| + B`, `G` a standard Gaussian, is sub-Gaussian about its mean with variance proxy
`40 (A + B)²`: `E exp(s(Z - E Z)) ≤ exp(20 s² (A + B)²)` for every real `s` (`mgf_centred_le_of_dom`). The variable
`Z` need not be a function of `G`: the step of Lemma C.4 of the paper applies it to the projection of an increment on a
direction, which depends on the whole exploration vector and on the noise; it is dominated by the Gaussian `⟨β, W⟩`.

The proof is that of Lemma C.3 of the paper, with one change in the case `u = |s|(A + B) ≤ 1/4`: Jensen's inequality
`exp(-s E Z) ≤ E exp(-s Z)` and the arithmetic and geometric means give
`E exp(s(Z - E Z)) ≤ E exp(sZ) E exp(-sZ) ≤ (E cosh(sZ))² ≤ (E exp(s²Z²/2))²`, with no independent copy of `Z`.
The case `u > 1/4` is as in the paper: `E exp(s(Z - E Z)) ≤ exp(|s| E|Z|) E exp(|s| |Z|) ≤ 2 exp(2u + u²/2)`.

The integral `E exp(b G²) = (1 - 2b)^{-1/2}` comes from `integral_exp_mul_sq_gaussianReal`.
-/

open MeasureTheory ProbabilityTheory Real

namespace BcoDim.Width

/-! ## The standard Gaussian on the line -/

section Line

local notation "γ₁" => gaussianReal 0 1

/-- `E exp(b G²) = (1 - 2b)^{-1/2}` for `b < 1/2` (proof of `BcoDim.SubG.gauss_exp_sq`). -/
theorem integral_exp_mul_sq_gaussianReal {b : ℝ} (hb : b < 1 / 2) :
    ∫ g, exp (b * g ^ 2) ∂γ₁ = (1 - 2 * b) ^ (-(1 / 2 : ℝ)) := by
  have h_one_ne_zero : (1 : NNReal) ≠ 0 := by norm_num
  have hpos : 0 < 1 / 2 - b := by linarith
  calc ∫ g, exp (b * g ^ 2) ∂γ₁
      = ∫ g, gaussianPDFReal (0 : ℝ) (1 : NNReal) g • exp (b * g ^ 2) := by
        rw [integral_gaussianReal_eq_integral_smul h_one_ne_zero]
    _ = ∫ g, (√(2 * π))⁻¹ * exp ((b - 1 / 2) * g ^ 2) := by
        refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
        simp only [gaussianPDFReal_def, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
        rw [mul_assoc, ← exp_add]
        congr 2
        ring
    _ = (√(2 * π))⁻¹ * ∫ g, exp (-(1 / 2 - b) * g ^ 2) := by
        rw [integral_const_mul]
        congr 2
        ext g
        ring_nf
    _ = (√(2 * π))⁻¹ * √(π / (1 / 2 - b)) := by rw [integral_gaussian (1 / 2 - b)]
    _ = (1 - 2 * b) ^ (-(1 / 2 : ℝ)) := by
        have hpos' : 0 ≤ 1 - 2 * b := by linarith
        have hπpos : 0 < π := pi_pos
        rw [sqrt_div hπpos.le, sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) π, rpow_neg hpos',
          ← sqrt_eq_rpow, show 1 - 2 * b = 2 * (1 / 2 - b) by ring, sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have h2 : 0 < √2 := by positivity
        have h3 : 0 < √π := sqrt_pos.2 hπpos
        have h4 : 0 < √(1 / 2 - b) := sqrt_pos.2 hpos
        field_simp

/-- `exp(b G²)` is integrable for `b < 1/2`. -/
theorem integrable_exp_mul_sq_gaussianReal {b : ℝ} (hb : b < 1 / 2) :
    Integrable (fun g ↦ exp (b * g ^ 2)) γ₁ := by
  apply Integrable.of_integral_ne_zero
  rw [integral_exp_mul_sq_gaussianReal hb]
  exact (rpow_pos_of_pos (by linarith) _).ne'

/-- `E exp(t G) = exp(t²/2)`. -/
theorem integral_exp_mul_gaussianReal_std (t : ℝ) : ∫ g, exp (t * g) ∂γ₁ = exp (t ^ 2 / 2) := by
  have h := mgf_id_gaussianReal (μ := 0) (v := 1)
  have h' := congrFun h t
  simp only [mgf, id] at h'
  rw [h']
  congr 1
  simp

/-- `exp(c |G|) ≤ exp(cG) + exp(-cG)` is integrable, with `E exp(c|G|) ≤ 2 exp(c²/2)` for `c ≥ 0`. -/
theorem integrable_exp_mul_abs_gaussianReal (c : ℝ) : Integrable (fun g ↦ exp (c * |g|)) γ₁ := by
  refine ((integrable_exp_mul_gaussianReal c).add (integrable_exp_mul_gaussianReal (-c))).mono'
    (by fun_prop) (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), Pi.add_apply]
  rcases le_total 0 g with hg | hg
  · rw [abs_of_nonneg hg]
    linarith [exp_pos (-c * g)]
  · rw [abs_of_nonpos hg, show c * -g = -c * g by ring]
    linarith [exp_pos (c * g)]

theorem integral_exp_mul_abs_gaussianReal_le (c : ℝ) :
    ∫ g, exp (c * |g|) ∂γ₁ ≤ 2 * exp (c ^ 2 / 2) := by
  calc ∫ g, exp (c * |g|) ∂γ₁ ≤ ∫ g, (exp (c * g) + exp (-c * g)) ∂γ₁ := by
        refine integral_mono (integrable_exp_mul_abs_gaussianReal c)
          ((integrable_exp_mul_gaussianReal c).add (integrable_exp_mul_gaussianReal (-c))) fun g ↦ ?_
        rcases le_total 0 g with hg | hg
        · rw [abs_of_nonneg hg]
          linarith [exp_pos (-c * g)]
        · rw [abs_of_nonpos hg, show c * -g = -c * g by ring]
          linarith [exp_pos (c * g)]
    _ = 2 * exp (c ^ 2 / 2) := by
        rw [integral_add (integrable_exp_mul_gaussianReal c) (integrable_exp_mul_gaussianReal (-c)),
          integral_exp_mul_gaussianReal_std, integral_exp_mul_gaussianReal_std, neg_sq]
        ring

/-- `E G² = 1`. -/
theorem integral_sq_gaussianReal_std : ∫ g, g ^ 2 ∂γ₁ = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simpa [integral_id_gaussianReal] using h

/-- `|G|` is integrable with `E|G| ≤ 1`. -/
theorem integrable_abs_gaussianReal : Integrable (fun g : ℝ ↦ |g|) γ₁ := by
  have h := memLp_id_gaussianReal (μ := 0) (v := 1) 1
  rw [ENNReal.coe_one, memLp_one_iff_integrable] at h
  simpa using h.abs

theorem integral_abs_gaussianReal_le : ∫ g, |g| ∂γ₁ ≤ 1 := by
  have h2 : MemLp (id : ℝ → ℝ) 2 γ₁ := by
    simpa using memLp_id_gaussianReal (μ := 0) (v := 1) 2
  have hsq : Integrable (fun g : ℝ ↦ g ^ 2) γ₁ := by simpa using h2.integrable_sq
  calc ∫ g, |g| ∂γ₁ ≤ ∫ g, ((1 + g ^ 2) / 2) ∂γ₁ := by
        refine integral_mono integrable_abs_gaussianReal ((integrable_const 1).add hsq |>.div_const 2)
          fun g ↦ ?_
        nlinarith [sq_abs g, sq_nonneg (|g| - 1)]
    _ = 1 := by
        rw [integral_div, integral_add (integrable_const 1) hsq, integral_sq_gaussianReal_std]
        simp

end Line

/-! ## Lemma C.3 of the paper for a variable dominated by a Gaussian -/

section General

variable {Ω' : Type*} {m : MeasurableSpace Ω'} {μ : Measure Ω'} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Transfer of an integral of `f ∘ G` to the law of `G`. -/
theorem integral_comp_std {G : Ω' → ℝ} (hG : Measurable G) (hlaw : μ.map G = gaussianReal 0 1) {f : ℝ → ℝ}
    (hf : Measurable f) : ∫ ω, f (G ω) ∂μ = ∫ g, f g ∂(gaussianReal 0 1) := by
  rw [← hlaw, integral_map hG.aemeasurable hf.aestronglyMeasurable]

omit [IsProbabilityMeasure μ] in
theorem integrable_comp_std {G : Ω' → ℝ} (hG : Measurable G) (hlaw : μ.map G = gaussianReal 0 1) {f : ℝ → ℝ}
    (hf : Measurable f) (hi : Integrable f (gaussianReal 0 1)) : Integrable (fun ω ↦ f (G ω)) μ := by
  rw [← hlaw] at hi
  exact (integrable_map_measure hf.aestronglyMeasurable hG.aemeasurable).1 hi

/-- `exp(x) ≥ exp(c)(1 + x - c)`. -/
theorem exp_ge_tangent (x c : ℝ) : exp c * (1 + x - c) ≤ exp x := by
  have h := add_one_le_exp (x - c)
  calc exp c * (1 + x - c) = exp c * ((x - c) + 1) := by ring
    _ ≤ exp c * exp (x - c) := by gcongr
    _ = exp x := by rw [← exp_add]; ring_nf

/-- **Jensen for the exponential**: `exp(E Y) ≤ E exp(Y)`. -/
theorem exp_integral_le {Y : Ω' → ℝ} (hY : Integrable Y μ) (hexp : Integrable (fun ω ↦ exp (Y ω)) μ) :
    exp (∫ ω, Y ω ∂μ) ≤ ∫ ω, exp (Y ω) ∂μ := by
  set c := ∫ ω, Y ω ∂μ
  have h : ∫ ω, exp c * (1 + Y ω - c) ∂μ ≤ ∫ ω, exp (Y ω) ∂μ :=
    integral_mono ((((integrable_const 1).add hY).sub (integrable_const c)).const_mul _) hexp
      fun ω ↦ exp_ge_tangent (Y ω) c
  have h1 : ∫ ω, exp c * (1 + Y ω - c) ∂μ = exp c := by
    rw [integral_const_mul]
    have h2 : ∫ ω, (1 + Y ω - c) ∂μ = 1 := by
      have h3 : (fun ω ↦ 1 + Y ω - c) = fun ω ↦ Y ω + (1 - c) := by ext; ring
      rw [h3, integral_add hY (integrable_const _), integral_const]
      simp [c]
    rw [h2, mul_one]
  linarith

/-- **Lemma C.3 of the paper.** Let `Z` be a measurable real variable with `|Z| ≤ A |G| + B`, `G` a standard Gaussian,
`A, B ≥ 0`. Then `exp(s(Z - E Z))` is integrable and `E exp(s(Z - E Z)) ≤ exp(20 s² (A + B)²)` for every `s`. -/
theorem mgf_centred_le_of_dom {Z G : Ω' → ℝ} (hZ : Measurable Z) (hG : Measurable G)
    (hlaw : μ.map G = gaussianReal 0 1) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hdom : ∀ ω, |Z ω| ≤ A * |G ω| + B) (s : ℝ) :
    Integrable (fun ω ↦ exp (s * (Z ω - ∫ ω', Z ω' ∂μ))) μ ∧
      ∫ ω, exp (s * (Z ω - ∫ ω', Z ω' ∂μ)) ∂μ ≤ exp (20 * s ^ 2 * (A + B) ^ 2) := by
  -- Integrability of the Gaussian quantities, transferred to `μ`.
  have hGabs : Integrable (fun ω ↦ |G ω|) μ :=
    integrable_comp_std hG hlaw measurable_id.abs integrable_abs_gaussianReal
  have hEGabs : ∫ ω, |G ω| ∂μ ≤ 1 := by
    rw [integral_comp_std hG hlaw (f := fun g ↦ |g|) measurable_id.abs]
    exact integral_abs_gaussianReal_le
  have hexpabs (c : ℝ) : Integrable (fun ω ↦ exp (c * |G ω|)) μ :=
    integrable_comp_std hG hlaw (f := fun g ↦ exp (c * |g|)) (by fun_prop)
      (integrable_exp_mul_abs_gaussianReal c)
  have hEexpabs (c : ℝ) : ∫ ω, exp (c * |G ω|) ∂μ ≤ 2 * exp (c ^ 2 / 2) := by
    rw [integral_comp_std hG hlaw (f := fun g ↦ exp (c * |g|)) (by fun_prop)]
    exact integral_exp_mul_abs_gaussianReal_le c
  -- `Z` is integrable, with `E |Z| ≤ A + B`.
  have hZi : Integrable Z μ :=
    ((hGabs.const_mul A).add (integrable_const B)).mono' hZ.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hdom ω)
  have hEZ : |∫ ω, Z ω ∂μ| ≤ A + B := by
    calc |∫ ω, Z ω ∂μ| ≤ ∫ ω, |Z ω| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (A * |G ω| + B) ∂μ :=
          integral_mono hZi.abs ((hGabs.const_mul A).add (integrable_const B)) hdom
      _ = A * ∫ ω, |G ω| ∂μ + B := by
          rw [integral_add (hGabs.const_mul A) (integrable_const B), integral_const_mul]
          simp
      _ ≤ A * 1 + B := by gcongr
      _ = A + B := by ring
  -- `exp(t Z)` is integrable for every `t`, dominated by `exp(|t| B) exp(|t| A |G|)`.
  have hexpZ (t : ℝ) : Integrable (fun ω ↦ exp (t * Z ω)) μ := by
    refine ((hexpabs (|t| * A)).const_mul (exp (|t| * B))).mono' (by fun_prop)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]
    apply exp_le_exp.2
    calc t * Z ω ≤ |t| * |Z ω| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |t| * (A * |G ω| + B) := by gcongr; exact hdom ω
      _ = |t| * B + |t| * A * |G ω| := by ring
  have hint : Integrable (fun ω ↦ exp (s * (Z ω - ∫ ω', Z ω' ∂μ))) μ := by
    have := (hexpZ s).mul_const (exp (-(s * ∫ ω', Z ω' ∂μ)))
    refine this.congr (ae_of_all _ fun ω ↦ ?_)
    simp only
    rw [← exp_add]
    ring_nf
  refine ⟨hint, ?_⟩
  -- The centred moment generating function is `exp(-s E Z) E exp(s Z)`.
  have hfac : ∫ ω, exp (s * (Z ω - ∫ ω', Z ω' ∂μ)) ∂μ =
      (∫ ω, exp (s * Z ω) ∂μ) * exp (-(s * ∫ ω', Z ω' ∂μ)) := by
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only
    rw [← exp_add]
    ring_nf
  set u := |s| * (A + B) with hu
  have hu0 : 0 ≤ u := by positivity
  have hsAB : s ^ 2 * (A + B) ^ 2 = u ^ 2 := by rw [hu, mul_pow, sq_abs]
  rcases le_or_gt u (1 / 4) with hsmall | hlarge
  · -- Case `u ≤ 1/4`.
    -- Jensen: `exp(-s E Z) ≤ E exp(-s Z)`.
    have hjen : exp (-(s * ∫ ω', Z ω' ∂μ)) ≤ ∫ ω, exp (-s * Z ω) ∂μ := by
      have h := exp_integral_le (hZi.const_mul (-s)) (hexpZ (-s))
      rw [integral_const_mul] at h
      simpa only [neg_mul] using h
    set a := ∫ ω, exp (s * Z ω) ∂μ
    set b := ∫ ω, exp (-s * Z ω) ∂μ
    have ha : 0 ≤ a := integral_nonneg fun _ ↦ (exp_pos _).le
    have hb' : 0 ≤ b := integral_nonneg fun _ ↦ (exp_pos _).le
    -- `(a + b)/2 = E cosh(sZ) ≤ E exp(s²Z²/2) ≤ exp(s²B²) E exp(s²A²G²)`.
    have hsA : s ^ 2 * A ^ 2 < 1 / 2 := by
      have : s ^ 2 * A ^ 2 ≤ u ^ 2 := by
        rw [← hsAB]; gcongr; linarith
      nlinarith
    have hsqi : Integrable (fun ω ↦ exp (s ^ 2 * A ^ 2 * G ω ^ 2)) μ :=
      integrable_comp_std hG hlaw (f := fun g ↦ exp (s ^ 2 * A ^ 2 * g ^ 2)) (by fun_prop)
        (integrable_exp_mul_sq_gaussianReal hsA)
    have hcosh : (a + b) / 2 ≤ exp (s ^ 2 * B ^ 2) * (1 - 2 * (s ^ 2 * A ^ 2)) ^ (-(1 / 2 : ℝ)) := by
      have hab : (a + b) / 2 = ∫ ω, cosh (s * Z ω) ∂μ := by
        rw [← integral_add (hexpZ s) (hexpZ (-s)), ← integral_div]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        simp only [cosh_eq, neg_mul]
      rw [hab, ← integral_comp_std hG hlaw (f := fun g ↦ exp (s ^ 2 * A ^ 2 * g ^ 2)) (by fun_prop)
        |>.trans (integral_exp_mul_sq_gaussianReal hsA), ← integral_const_mul]
      refine integral_mono ?_ (hsqi.const_mul _) fun ω ↦ ?_
      · exact ((hexpZ s).add (hexpZ (-s))).div_const 2 |>.congr
          (ae_of_all _ fun ω ↦ by simp only [Pi.add_apply, cosh_eq, neg_mul])
      · simp only
        calc cosh (s * Z ω) ≤ exp ((s * Z ω) ^ 2 / 2) := cosh_le_exp_half_sq _
          _ ≤ exp (s ^ 2 * B ^ 2 + s ^ 2 * A ^ 2 * G ω ^ 2) := by
              apply exp_le_exp.2
              have h1 : |Z ω| ≤ A * |G ω| + B := hdom ω
              have h2 : Z ω ^ 2 ≤ (A * |G ω| + B) ^ 2 := by
                rw [← sq_abs]; gcongr
              have h3 : (A * |G ω| + B) ^ 2 ≤ 2 * (A ^ 2 * G ω ^ 2) + 2 * B ^ 2 := by
                nlinarith [sq_nonneg (A * |G ω| - B), sq_abs (G ω)]
              have h4 : 0 ≤ s ^ 2 := sq_nonneg s
              nlinarith
          _ = exp (s ^ 2 * B ^ 2) * exp (s ^ 2 * A ^ 2 * G ω ^ 2) := exp_add _ _
    -- `1/(1 - x) ≤ exp(2x)` for `0 ≤ x ≤ 1/2`.
    set x := 2 * (s ^ 2 * A ^ 2) with hx
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 / 8 := by
      have : s ^ 2 * A ^ 2 ≤ u ^ 2 := by rw [← hsAB]; gcongr; linarith
      nlinarith
    have hinv : ((1 - x) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ exp (2 * x) := by
      rw [← rpow_natCast, ← rpow_mul (by linarith)]
      norm_num
      rw [rpow_neg_one, inv_le_iff_one_le_mul₀ (by linarith)]
      have := add_one_le_exp (2 * x)
      nlinarith
    calc ∫ ω, exp (s * (Z ω - ∫ ω', Z ω' ∂μ)) ∂μ = a * exp (-(s * ∫ ω', Z ω' ∂μ)) := hfac
      _ ≤ a * b := by gcongr
      _ ≤ ((a + b) / 2) ^ 2 := by nlinarith [sq_nonneg (a - b)]
      _ ≤ (exp (s ^ 2 * B ^ 2) * (1 - x) ^ (-(1 / 2 : ℝ))) ^ 2 := by
          gcongr
      _ = exp (s ^ 2 * B ^ 2) ^ 2 * ((1 - x) ^ (-(1 / 2 : ℝ))) ^ 2 := by ring
      _ ≤ exp (s ^ 2 * B ^ 2) ^ 2 * exp (2 * x) := by gcongr
      _ = exp (2 * s ^ 2 * B ^ 2 + 4 * s ^ 2 * A ^ 2) := by
          rw [← exp_natCast_mul, ← exp_add, hx]; push_cast; ring_nf
      _ ≤ exp (20 * s ^ 2 * (A + B) ^ 2) := by
          apply exp_le_exp.2
          have : 0 ≤ s ^ 2 := sq_nonneg s
          nlinarith [mul_nonneg hA hB, mul_nonneg this (mul_nonneg hA hB), mul_nonneg this (sq_nonneg A),
            mul_nonneg this (sq_nonneg B)]
  · -- Case `u > 1/4`.
    have habs : ∫ ω, exp (|s| * |Z ω|) ∂μ ≤ exp (|s| * B) * (2 * exp ((|s| * A) ^ 2 / 2)) := by
      have hi : Integrable (fun ω ↦ exp (|s| * |Z ω|)) μ :=
        ((hexpabs (|s| * A)).const_mul (exp (|s| * B))).mono' (by fun_prop)
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]
            apply exp_le_exp.2
            have := hdom ω
            have : |s| * |Z ω| ≤ |s| * (A * |G ω| + B) := by gcongr
            linarith)
      calc ∫ ω, exp (|s| * |Z ω|) ∂μ ≤ ∫ ω, exp (|s| * B) * exp (|s| * A * |G ω|) ∂μ := by
            refine integral_mono hi ((hexpabs (|s| * A)).const_mul _) fun ω ↦ ?_
            simp only
            rw [← exp_add]
            apply exp_le_exp.2
            have := hdom ω
            have : |s| * |Z ω| ≤ |s| * (A * |G ω| + B) := by gcongr
            linarith
        _ = exp (|s| * B) * ∫ ω, exp (|s| * A * |G ω|) ∂μ := integral_const_mul _ _
        _ ≤ exp (|s| * B) * (2 * exp ((|s| * A) ^ 2 / 2)) := by
            gcongr
            exact hEexpabs _
    have hi2 : Integrable (fun ω ↦ exp (|s| * |Z ω|)) μ :=
      ((hexpabs (|s| * A)).const_mul (exp (|s| * B))).mono' (by fun_prop)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]
          apply exp_le_exp.2
          have := hdom ω
          have : |s| * |Z ω| ≤ |s| * (A * |G ω| + B) := by gcongr
          linarith)
    have hln2 : log 2 < 0.6931471808 := log_two_lt_d9
    calc ∫ ω, exp (s * (Z ω - ∫ ω', Z ω' ∂μ)) ∂μ
        ≤ ∫ ω, exp (|s| * |Z ω|) * exp (|s| * (A + B)) ∂μ := by
          refine integral_mono hint (hi2.mul_const _) fun ω ↦ ?_
          simp only
          rw [← exp_add]
          apply exp_le_exp.2
          have h1 : s * (Z ω - ∫ ω', Z ω' ∂μ) ≤ |s| * |Z ω| + |s| * |∫ ω', Z ω' ∂μ| := by
            calc s * (Z ω - ∫ ω', Z ω' ∂μ) ≤ |s * (Z ω - ∫ ω', Z ω' ∂μ)| := le_abs_self _
              _ = |s| * |Z ω - ∫ ω', Z ω' ∂μ| := abs_mul _ _
              _ ≤ |s| * (|Z ω| + |∫ ω', Z ω' ∂μ|) := by gcongr; exact abs_sub _ _
              _ = _ := by ring
          have h2 : |s| * |∫ ω', Z ω' ∂μ| ≤ |s| * (A + B) := by gcongr
          linarith
      _ = (∫ ω, exp (|s| * |Z ω|) ∂μ) * exp (|s| * (A + B)) := integral_mul_const _ _
      _ ≤ exp (|s| * B) * (2 * exp ((|s| * A) ^ 2 / 2)) * exp (|s| * (A + B)) := by gcongr
      _ = 2 * exp (|s| * B + (|s| * A) ^ 2 / 2 + |s| * (A + B)) := by
          rw [exp_add, exp_add]; ring
      _ ≤ exp (20 * s ^ 2 * (A + B) ^ 2) := by
          rw [show 20 * s ^ 2 * (A + B) ^ 2 = 20 * u ^ 2 by rw [← hsAB]; ring]
          have hsB : |s| * B ≤ u := by rw [hu]; gcongr; linarith
          have hsA2 : (|s| * A) ^ 2 ≤ u ^ 2 := by
            have : |s| * A ≤ u := by rw [hu]; gcongr; linarith
            gcongr
          calc 2 * exp (|s| * B + (|s| * A) ^ 2 / 2 + |s| * (A + B))
              ≤ 2 * exp (2 * u + u ^ 2 / 2) := by
                apply mul_le_mul_of_nonneg_left _ (by norm_num)
                apply exp_le_exp.2
                linarith
            _ = exp (log 2 + (2 * u + u ^ 2 / 2)) := by
                rw [exp_add (log 2), exp_log (by norm_num)]
            _ ≤ exp (20 * u ^ 2) := by
                apply exp_le_exp.2
                nlinarith

end General

end BcoDim.Width
