/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.BatchUla.Machine
public import BcoDim.Stage.AntiConc.Lemma
public import BcoDim.Stage.BatchUla.Moments

@[expose] public section

/-!
# One step of a stage, for the bill of Lemma 5.5 of the paper

The moments and the descent of one step, for the bill of the stage (Bill.lean), the cost field of the stage
hypothesis (the bill of Lemma 5.5 of the paper). With `a = 1/T_B = h/γ`, `c` the centre, `g = ∇f̂(c + x)` and `X` the
antithetic estimate of Lemma 5.3 of the paper:

* `x' - w = v - Σ_j ζ_j u_j` with `ζ_j = z(2j) - z(2j+1)` the observation noise of pair `j`;
* `E ‖x' - w‖² = ‖(1 - a)x - w - h g‖² + (h²/B₀)(E ‖X - g‖² + κ² n/2)` (`integral_noise_step`, `integral_pi_step`,
  from the moments of Moments.lean);
* with `f̂(c + x) - f̂(c + w) ≤ ⟪g, x - w⟫` and `‖g‖ ≤ ℓ`: `f̂(c + x) + E ‖x' - w‖²/(2h) ≤ ‖x - w‖²/(2h) + f̂(c + w) +
  ‖w‖²/(γ(4 - 3a)) + (3/2) h ℓ² + (h/(2B₀))(E ‖X - g‖² + κ² n/2)` (`step_descent_real`); the factor `1/(4 - 3a)`
  replaces the paper's `(1 + 2a)/4`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage

open BcoDim BcoDim.Count BcoDim.Lib.Bandit.Machine

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

section Moment

variable (P : OctParams) {φ : E → ℝ} {L : ℝ}

/-- The point after a step, before the noise of the observations: `(1 - a) x - w - (h/B₀) Σ_j X(W_j)`. -/
noncomputable def preNoise (φ : E → ℝ) (q : StState E) (w : E) (W : Fin P.B0 → E) : E :=
  (1 - P.TB⁻¹) • q.2.1 - w - (P.h / P.B0) • ∑ j, pairEst P φ (q.1 + q.2.1) (W j)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_sub_smul_sq (A S : E) (c : ℝ) : ‖A - c • S‖ ^ 2 = ‖A‖ ^ 2 - 2 * c * ⟪A, S⟫ + c ^ 2 * ‖S‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring

omit [BorelSpace E] in
theorem preNoise_eq (hB : 0 < P.B0) (q : StState E) (w : E) (W : Fin P.B0 → E) :
    preNoise P φ q w W = ((1 - P.TB⁻¹) • q.2.1 - w - P.h • steinGrad φ P.s (q.1 + q.2.1)) -
      (P.h / P.B0) • ∑ j, (pairEst P φ (q.1 + q.2.1) (W j) - steinGrad φ P.s (q.1 + q.2.1)) := by
  have hB' : (P.B0 : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  unfold preNoise
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_sub,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, div_mul_cancel₀ _ hB']
  abel

/-- The directions averaged out: `E_W (‖v‖² + 2 Σ_j ‖u_j‖²) = ‖(1 - a)x - w - h g‖² + (h²/B₀)(E ‖X - g‖² + κ² n/2)`. -/
theorem integral_pi_step (hL : 0 < L) (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (hs : 0 < P.s)
    (hn : 1 ≤ Module.finrank ℝ E) (hB : 0 < P.B0) (q : StState E) (w : E) :
    Integrable (fun W => ‖preNoise P φ q w W‖ ^ 2 + 2 * ∑ j : Fin P.B0, ‖(P.h * P.κ / (2 * P.B0)) • W j‖ ^ 2)
      (Measure.pi fun _ : Fin P.B0 => stdGaussian E) ∧
    ∫ W, (‖preNoise P φ q w W‖ ^ 2 + 2 * ∑ j : Fin P.B0, ‖(P.h * P.κ / (2 * P.B0)) • W j‖ ^ 2)
        ∂(Measure.pi fun _ : Fin P.B0 => stdGaussian E) =
      ‖(1 - P.TB⁻¹) • q.2.1 - w - P.h • steinGrad φ P.s (q.1 + q.2.1)‖ ^ 2 +
        P.h ^ 2 / P.B0 * (∫ W, ‖pairEst P φ (q.1 + q.2.1) W - steinGrad φ P.s (q.1 + q.2.1)‖ ^ 2 ∂stdGaussian E +
          P.κ ^ 2 * Module.finrank ℝ E / 2) := by
  set y := q.1 + q.2.1
  set g := steinGrad φ P.s y
  set A := (1 - P.TB⁻¹) • q.2.1 - w - P.h • g
  set c := P.h / P.B0
  set k := P.h * P.κ / (2 * P.B0)
  set ν := Measure.pi fun _ : Fin P.B0 => stdGaussian E
  set Y : E → E := fun W => pairEst P φ y W - g
  have hB' : (P.B0 : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have hY : Integrable Y (stdGaussian E) := (integrable_pairEst P hL.le hφ y).sub (integrable_const g)
  have hY2 : Integrable (fun W => ‖Y W‖ ^ 2) (stdGaussian E) := (integral_norm_sub_pairEst_le P hL hφ hs hn y).1
  have hY0 : ∫ W, Y W ∂stdGaussian E = 0 := by
    simp only [Y]
    rw [integral_sub (integrable_pairEst P hL.le hφ y) (integrable_const g), integral_pairEst P hL.le hφ y,
      integral_const, probReal_univ, one_smul, sub_self]
  -- the integrand, expanded
  set f1 : (Fin P.B0 → E) → ℝ := fun W => ∑ j, ⟪A, Y (W j)⟫
  set f2 : (Fin P.B0 → E) → ℝ := fun W => ‖∑ j, Y (W j)‖ ^ 2
  set f3 : (Fin P.B0 → E) → ℝ := fun W => ∑ j, ‖W j‖ ^ 2
  have hfun : (fun W => ‖preNoise P φ q w W‖ ^ 2 + 2 * ∑ j : Fin P.B0, ‖k • W j‖ ^ 2) =
      fun W => ‖A‖ ^ 2 - 2 * c * f1 W + c ^ 2 * f2 W + 2 * k ^ 2 * f3 W := funext fun W => by
    rw [preNoise_eq P hB, norm_sub_smul_sq, inner_sum]
    simp only [f1, f2, f3, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]
    ring
  have hAY : Integrable (fun x : E => ⟪A, Y x⟫) (stdGaussian E) := hY.const_inner A
  have hAY0 : ∫ x, ⟪A, Y x⟫ ∂stdGaussian E = 0 := by rw [integral_inner hY, hY0, inner_zero_right]
  have i1 : Integrable f1 ν := integrable_finsetSum _ fun j _ =>
    integrable_comp_eval_pi (stdGaussian E) hAY j
  have i2 : Integrable f2 ν := integrable_norm_sq_sum_pi (stdGaussian E) hY hY2 P.B0
  have i3 : Integrable f3 ν := integrable_finsetSum _ fun j _ =>
    integrable_comp_eval_pi (stdGaussian E) (integrable_norm_pow_std 2) j
  have I1 : ∫ W, f1 W ∂ν = 0 := by
    simp only [f1]
    rw [integral_finsetSum _ fun j _ => integrable_comp_eval_pi (stdGaussian E) hAY j]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_comp_eval_pi (F := ℝ) (stdGaussian E) hAY.aestronglyMeasurable j, hAY0]
  have I2 : ∫ W, f2 W ∂ν = P.B0 * ∫ W, ‖Y W‖ ^ 2 ∂stdGaussian E :=
    integral_norm_sq_sum_pi (stdGaussian E) hY hY2 hY0 P.B0
  have I3 : ∫ W, f3 W ∂ν = P.B0 * Module.finrank ℝ E := by
    simp only [f3]
    rw [integral_finsetSum _ fun j _ => integrable_comp_eval_pi (stdGaussian E) (integrable_norm_pow_std 2) j]
    simp_rw [integral_comp_eval_pi (stdGaussian E) (integrable_norm_pow_std (E := E) 2).aestronglyMeasurable,
      integral_norm_sq_std, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have i12 : Integrable (fun W => ‖A‖ ^ 2 - 2 * c * f1 W) ν := (integrable_const _).sub (i1.const_mul _)
  have i123 : Integrable (fun W => ‖A‖ ^ 2 - 2 * c * f1 W + c ^ 2 * f2 W) ν := i12.add (i2.const_mul _)
  refine ⟨?_, ?_⟩
  · rw [hfun]; exact i123.add (i3.const_mul _)
  · rw [hfun, integral_add i123 (i3.const_mul _), integral_add i12 (i2.const_mul _),
      integral_sub (integrable_const _) (i1.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, I1, I2, I3, integral_const, probReal_univ, one_smul]
    simp only [c, k]
    field_simp
    ring

end Moment

section Descent

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- One step of the descent, in real numbers: with `fx - fw ≤ ⟪g, x - w⟫`, `‖g‖ ≤ ℓ` and `a = h/γ < 1`,
`fx + (‖(1 - a)x - w - h g‖² + Q)/(2h) ≤ ‖x - w‖²/(2h) + fw + ‖w‖²/(γ(4 - 3a)) + (3/2) h ℓ² + Q/(2h)`
(Young's inequality `2ah⟪x, g⟫ ≤ (a²/2)‖x‖² + 2h²‖g‖²`, then the square in `x` completed). -/
theorem step_descent_real {x w g : E} {a h γ fx fw ℓ Q : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hh : 0 < h)
    (hγ0 : 0 < γ) (hah : a = h / γ) (hconv : fx - fw ≤ ⟪g, x - w⟫) (hg : ‖g‖ ≤ ℓ) :
    fx + (‖(1 - a) • x - w - h • g‖ ^ 2 + Q) / (2 * h) ≤
      ‖x - w‖ ^ 2 / (2 * h) + fw + ‖w‖ ^ 2 / (γ * (4 - 3 * a)) + 3 / 2 * h * ℓ ^ 2 + Q / (2 * h) := by
  have hγ : γ ≠ 0 := hγ0.ne'
  have hh' : h ≠ 0 := hh.ne'
  have h43 : 0 < 4 - 3 * a := by linarith
  have h43' : 4 - 3 * a ≠ 0 := h43.ne'
  have hha : h = a * γ := by rw [hah, div_mul_cancel₀ h hγ]
  have e0 : (1 - a) • x - w - h • g = (x - w) - (a • x + h • g) := by rw [sub_smul, one_smul]; abel
  have hu : ‖(1 - a) • x - w - h • g‖ ^ 2 = ‖x - w‖ ^ 2 - 2 * ⟪x - w, a • x + h • g⟫ + ‖a • x + h • g‖ ^ 2 := by
    rw [e0, norm_sub_sq_real]
  have hv : ‖a • x + h • g‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 + 2 * (a * h) * ⟪x, g⟫ + h ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul, mul_pow, mul_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring
  have hd : ‖(a / 2) • x - h • g‖ ^ 2 = (a / 2) ^ 2 * ‖x‖ ^ 2 - 2 * (a / 2 * h) * ⟪x, g⟫ + h ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul, mul_pow, mul_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring
  have hi : ⟪x - w, a • x + h • g⟫ = a * (‖x‖ ^ 2 - ⟪w, x⟫) + h * ⟪x - w, g⟫ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_sub_left,
      real_inner_self_eq_norm_sq]
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (4 - 3 * a) / 2 := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; linarith
  have hp : ‖β • x - w‖ ^ 2 = β ^ 2 * ‖x‖ ^ 2 - 2 * β * ⟪w, x⟫ + ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_comm w x]; ring
  have hq : 0 ≤ a / β * ‖β • x - w‖ ^ 2 := mul_nonneg (div_nonneg ha0 hβ0.le) (sq_nonneg _)
  have hq' : a / β * (β ^ 2 * ‖x‖ ^ 2 - 2 * β * ⟪w, x⟫ + ‖w‖ ^ 2) =
      a * β * ‖x‖ ^ 2 - 2 * a * ⟪w, x⟫ + a * ‖w‖ ^ 2 / β := by
    have hβ' : β ≠ 0 := hβ0.ne'
    field_simp
  have hβw : a * ‖w‖ ^ 2 / β = 2 * a * ‖w‖ ^ 2 / (4 - 3 * a) := by
    rw [hβ, div_div_eq_mul_div]; ring
  rw [hp, hq', hβw, hβ] at hq
  have hdn : 0 ≤ ‖(a / 2) • x - h • g‖ ^ 2 := sq_nonneg _
  rw [hd] at hdn
  have hg2 : ‖g‖ ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg 2
  have hc : fx - fw ≤ ⟪x - w, g⟫ := by rwa [real_inner_comm]
  have key : ‖(1 - a) • x - w - h • g‖ ^ 2 ≤
      ‖x - w‖ ^ 2 - 2 * h * (fx - fw) + 2 * a * ‖w‖ ^ 2 / (4 - 3 * a) + 3 * h ^ 2 * ℓ ^ 2 := by
    rw [hu, hi, hv]
    nlinarith [mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 * h),
      mul_le_mul_of_nonneg_left hg2 (by positivity : (0 : ℝ) ≤ 3 * h ^ 2)]
  have e1 : 2 * a * ‖w‖ ^ 2 / (4 - 3 * a) = 2 * h * (‖w‖ ^ 2 / (γ * (4 - 3 * a))) := by
    rw [hha]; field_simp
  rw [e1] at key
  have hdiv : (‖(1 - a) • x - w - h • g‖ ^ 2 + Q) / (2 * h) ≤
      (‖x - w‖ ^ 2 - 2 * h * (fx - fw) + 2 * h * (‖w‖ ^ 2 / (γ * (4 - 3 * a))) + 3 * h ^ 2 * ℓ ^ 2 + Q) /
        (2 * h) := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have e2 : (‖x - w‖ ^ 2 - 2 * h * (fx - fw) + 2 * h * (‖w‖ ^ 2 / (γ * (4 - 3 * a))) + 3 * h ^ 2 * ℓ ^ 2 + Q) /
      (2 * h) = ‖x - w‖ ^ 2 / (2 * h) - (fx - fw) + ‖w‖ ^ 2 / (γ * (4 - 3 * a)) + 3 / 2 * h * ℓ ^ 2 +
        Q / (2 * h) := by
    field_simp
  rw [e2] at hdiv
  linarith

end Descent

end BcoDim.Stage
