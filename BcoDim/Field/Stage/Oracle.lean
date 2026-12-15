/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Stage.Spec
public import BcoDim.Field.Stage.Canon
public import BcoDim.Stage.BatchUla.Moments
public import BcoDim.Lib.Bandit.N3.Class

@[expose] public section

/-!
# The oracles of a field stage: centred observations, the variance, and the moments of the blocks

For an oracle of `StageOracleF O φ ℓ` (Spec.lean), write `ξ θ x = O.ev θ x - φ x` for the centred observation and
`varF O φ x = E_θ ξ(θ, x)²` for the variance of the observation at `x`.

* `StageOracleF.abs_ev_sub_le`: `|ξ| ≤ 1` (two observations at one point differ by at most `1`, and `φ x` is their
  mean); `integral_ev_sub`: `E ξ = 0`; `varF_le`: `varF ≤ 1/4` (the proxy `1/4`); `measurable_varF`.
* `integral_mul_eval_pi`: under a product law, functions of two distinct coordinates are uncorrelated.
* The moments of one block `b ~ P^{⊗4}` (`integral_blkDiff`, `integral_blkDiff_sq`): for `r ≠ r'`,
  `E (ξ(b r, p) - ξ(b r', p')) = 0` and `E (ξ(b r, p) - ξ(b r', p'))² = varF p + varF p'`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage

open BcoDim

section Pi

variable {α : Type} [MeasurableSpace α]

/-- Under a product law, functions of two distinct coordinates are uncorrelated. -/
theorem integral_mul_eval_pi (μ : Measure α) [IsProbabilityMeasure μ] {k : ℕ} {f g : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) {i j : Fin k} (hij : i ≠ j) :
    ∫ ω, f (ω i) * g (ω j) ∂(Measure.pi fun _ : Fin k => μ) = (∫ a, f a ∂μ) * ∫ a, g a ∂μ := by
  have h := (iIndepFun_pi (μ := fun _ : Fin k => μ) (X := fun _ => fun a : α => a)
    fun _ => aemeasurable_id).indepFun hij
  have h' := h.comp hf hg
  have e := h'.integral_fun_mul_eq_mul_integral (hf.comp (measurable_pi_apply i)).aestronglyMeasurable
    (hg.comp (measurable_pi_apply j)).aestronglyMeasurable
  simp only [Function.comp_def] at e
  rw [e, integral_comp_eval_pi μ hf.aestronglyMeasurable i, integral_comp_eval_pi μ hg.aestronglyMeasurable j]

end Pi

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The variance of the observation at `x`, `E_θ (O.ev θ x - φ x)²`. -/
noncomputable def varF (O : ROracle E) (φ : E → ℝ) (x : E) : ℝ := ∫ θ, (O.ev θ x - φ x) ^ 2 ∂O.P

namespace StageOracleF

variable {O : ROracle E} {φ : E → ℝ} {ℓ : ℝ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_ev_left (x : E) : Measurable fun θ => O.ev θ x :=
  O.measurable_ev.comp (measurable_id.prodMk measurable_const)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The mean `φ` is measurable, as a parametric integral of a jointly measurable observation. -/
theorem measurable_mean (h : StageOracleF O φ ℓ) : Measurable φ := by
  have e : φ = fun x => ∫ θ, O.ev θ x ∂O.P := funext fun x => (h.centred.mean x).symm
  rw [e]
  have hs : StronglyMeasurable fun p : E × O.Θ => O.ev p.2 p.1 :=
    (O.measurable_ev.comp measurable_swap).stronglyMeasurable
  exact hs.integral_prod_right'.measurable

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The centred observation lies in `[-1, 1]`. -/
theorem abs_ev_sub_le (h : StageOracleF O φ ℓ) (θ : O.Θ) (x : E) : |O.ev θ x - φ x| ≤ 1 := by
  have hi := h.centred.integrable x
  have e : O.ev θ x - φ x = ∫ θ', (O.ev θ x - O.ev θ' x) ∂O.P := by
    rw [integral_sub (integrable_const _) hi, h.centred.mean x, integral_const, probReal_univ, one_smul]
  rw [e]
  calc |∫ θ', (O.ev θ x - O.ev θ' x) ∂O.P| ≤ ∫ θ', |O.ev θ x - O.ev θ' x| ∂O.P := abs_integral_le_integral_abs
    _ ≤ ∫ _θ', (1 : ℝ) ∂O.P :=
        integral_mono ((integrable_const _).sub hi).abs (integrable_const _) fun θ' => h.range x θ θ'
    _ = 1 := by simp

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem integrable_ev_sub (h : StageOracleF O φ ℓ) (x : E) : Integrable (fun θ => O.ev θ x - φ x) O.P :=
  (h.centred.integrable x).sub (integrable_const _)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem integral_ev_sub (h : StageOracleF O φ ℓ) (x : E) : ∫ θ, (O.ev θ x - φ x) ∂O.P = 0 := by
  rw [integral_sub (h.centred.integrable x) (integrable_const _), h.centred.mean x]
  simp

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem integrable_ev_sub_sq (h : StageOracleF O φ ℓ) (x : E) :
    Integrable (fun θ => (O.ev θ x - φ x) ^ 2) O.P :=
  (integrable_const (1 : ℝ)).mono' (((measurable_ev_left x).sub_const _).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have := h.abs_ev_sub_le θ x
      nlinarith [abs_nonneg (O.ev θ x - φ x)])

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem varF_nonneg (x : E) : 0 ≤ varF O φ x := integral_nonneg fun _ => sq_nonneg _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The variance of the observation is at most `1/4`. -/
theorem varF_le (h : StageOracleF O φ ℓ) (x : E) : varF O φ x ≤ 1 / 4 := by
  have := subG_integral_sq_le (h.centred.subG x)
  simpa [varF] using this

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_varF (h : StageOracleF O φ ℓ) : Measurable (varF O φ) := by
  have hs : StronglyMeasurable fun p : E × O.Θ => (O.ev p.2 p.1 - φ p.1) ^ 2 :=
    (((O.measurable_ev.comp measurable_swap).sub (h.measurable_mean.comp measurable_fst)).pow_const 2).stronglyMeasurable
  exact hs.integral_prod_right'.measurable

end StageOracleF

/-! ### The moments of one block -/

section Block

variable {O : ROracle E} {φ : E → ℝ} {ℓ : ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A centred observation in role `r` of a block has mean `0`. -/
theorem integral_blkXi (h : StageOracleF O φ ℓ) (r : Fin 4) (x : E) :
    ∫ b, (O.ev (b r) x - φ x) ∂(Measure.pi fun _ : Fin 4 => O.P) = 0 := by
  rw [integral_comp_eval_pi O.P ((StageOracleF.measurable_ev_left x).sub_const _).aestronglyMeasurable r,
    h.integral_ev_sub x]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem integrable_blkXi (h : StageOracleF O φ ℓ) (r : Fin 4) (x : E) :
    Integrable (fun b : Fin 4 → O.Θ => O.ev (b r) x - φ x) (Measure.pi fun _ : Fin 4 => O.P) :=
  integrable_comp_eval_pi O.P (h.integrable_ev_sub x) r

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem integrable_blkXi_mul (h : StageOracleF O φ ℓ) (r r' : Fin 4) (x x' : E) :
    Integrable (fun b : Fin 4 → O.Θ => (O.ev (b r) x - φ x) * (O.ev (b r') x' - φ x'))
      (Measure.pi fun _ : Fin 4 => O.P) := by
  refine (integrable_const (1 : ℝ)).mono' ((((StageOracleF.measurable_ev_left x).comp (measurable_pi_apply r)).sub_const
    _).mul (((StageOracleF.measurable_ev_left x').comp (measurable_pi_apply r')).sub_const _)).aestronglyMeasurable
    (ae_of_all _ fun b => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := h.abs_ev_sub_le (b r) x
  have h2 := h.abs_ev_sub_le (b r') x'
  nlinarith [abs_nonneg (O.ev (b r) x - φ x), abs_nonneg (O.ev (b r') x' - φ x')]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The difference of the centred observations in two roles of a block has mean `0`. -/
theorem integral_blkDiff (h : StageOracleF O φ ℓ) (r r' : Fin 4) (x x' : E) :
    ∫ b, ((O.ev (b r) x - φ x) - (O.ev (b r') x' - φ x')) ∂(Measure.pi fun _ : Fin 4 => O.P) = 0 := by
  rw [integral_sub (integrable_blkXi h r x) (integrable_blkXi h r' x'), integral_blkXi h, integral_blkXi h,
    sub_zero]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The difference of the centred observations in two distinct roles of a block has second moment
`varF x + varF x'`. -/
theorem integral_blkDiff_sq (h : StageOracleF O φ ℓ) {r r' : Fin 4} (hrr : r ≠ r') (x x' : E) :
    ∫ b, ((O.ev (b r) x - φ x) - (O.ev (b r') x' - φ x')) ^ 2 ∂(Measure.pi fun _ : Fin 4 => O.P) =
      varF O φ x + varF O φ x' := by
  have e : ∀ b : Fin 4 → O.Θ, ((O.ev (b r) x - φ x) - (O.ev (b r') x' - φ x')) ^ 2 =
      (O.ev (b r) x - φ x) * (O.ev (b r) x - φ x) + (O.ev (b r') x' - φ x') * (O.ev (b r') x' - φ x') -
        2 * ((O.ev (b r) x - φ x) * (O.ev (b r') x' - φ x')) := fun b => by ring
  simp_rw [e]
  have hxx := integrable_blkXi_mul h r r x x
  have hyy := integrable_blkXi_mul h r' r' x' x'
  have hxy := integrable_blkXi_mul h r r' x x'
  have hsum : Integrable (fun b : Fin 4 → O.Θ => (O.ev (b r) x - φ x) * (O.ev (b r) x - φ x) +
      (O.ev (b r') x' - φ x') * (O.ev (b r') x' - φ x')) (Measure.pi fun _ : Fin 4 => O.P) := hxx.add hyy
  rw [integral_sub hsum (hxy.const_mul 2), integral_add hxx hyy, integral_const_mul,
    integral_mul_eval_pi O.P ((StageOracleF.measurable_ev_left x).sub_const _)
      ((StageOracleF.measurable_ev_left x').sub_const _) hrr,
    h.integral_ev_sub x, h.integral_ev_sub x']
  have hsq : ∀ (r₀ : Fin 4) (x₀ : E), ∫ b, (O.ev (b r₀) x₀ - φ x₀) * (O.ev (b r₀) x₀ - φ x₀)
      ∂(Measure.pi fun _ : Fin 4 => O.P) = varF O φ x₀ := fun r₀ x₀ => by
    simp_rw [← sq]
    exact integral_comp_eval_pi O.P
      (((StageOracleF.measurable_ev_left x₀).sub_const _).pow_const 2).aestronglyMeasurable r₀
  rw [hsq, hsq]
  ring

end Block

end BcoDim.Stage
