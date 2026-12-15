/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.N3.Class
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# A point and a noise that is subgaussian given the point

A noise law `L : NoiseLaw X` is a law `L.Q` on a measurable space of parameters `L.Θ` and a jointly measurable map
`L.h : X × Θ → ℝ` such that at every point `x` the noise `θ ↦ L.h (x, θ)` is `1`-subgaussian under `L.Q` (so centred).
For a law `μ` of the point, `L.mix μ` is the law of `(x, L.h (x, θ))` with `x ~ μ` and `θ ~ L.Q` independent: the law
of the randomness `(W, Z)` of one round of a learner whose observation noise depends on the played point. A law
`μ ⊗ ν₀` with `ν₀` a `1`-subgaussian law on `ℝ` is the case `h (x, θ) = θ`.

* the first coordinate has law `μ` (`map_fst_mix`, `lintegral_mix_fst`, `integral_mix_fst`, `integrable_mix_fst`,
  `mix_fst_preimage`);
* integrals over `L.mix μ` are integrals over `μ ⊗ L.Q` (`lintegral_mix`, `integral_mix`, `integrable_mix_iff`);
* the noise is centred given the point: `E[g(x) z] = 0` for an integrable `g` (`integral_mix_fst_mul_snd`);
* if `f(x) - m` is `c`-subgaussian under `μ`, the read `f(x) + σ z - m` is `(c + σ²)`-subgaussian under `L.mix μ`
  (`subG_read`), by integrating the noise first at each fixed point.
-/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
open BcoDim.Lib.Bandit

namespace BcoDim.Lib.Probability

/-- A noise that is `1`-subgaussian given the point: `θ ↦ h (x, θ)` is `1`-subgaussian under `Q` at every `x`. -/
structure NoiseLaw (X : Type) [MeasurableSpace X] : Type 1 where
  /-- The parameters. -/
  Θ : Type
  [mΘ : MeasurableSpace Θ]
  /-- The law of the parameter. -/
  Q : Measure Θ
  [prob : IsProbabilityMeasure Q]
  /-- The noise at a point and a parameter. -/
  h : X × Θ → ℝ
  measurable_h : Measurable h
  subG : ∀ x, HasSubgaussianMGF (fun a => h (x, a)) 1 Q

attribute [instance] NoiseLaw.mΘ NoiseLaw.prob

namespace NoiseLaw

variable {X : Type} [MeasurableSpace X] (L : NoiseLaw X) (μ : Measure X)

/-- The law of `(x, h (x, θ))` for `x ~ μ` and `θ ~ Q` independent. -/
noncomputable def mix : Measure (X × ℝ) := (μ.prod L.Q).map fun v => (v.1, L.h v)

lemma measurable_pair : Measurable fun v : X × L.Θ => (v.1, L.h v) := measurable_fst.prodMk L.measurable_h

instance [IsProbabilityMeasure μ] : IsProbabilityMeasure (L.mix μ) := by
  unfold mix; infer_instance

lemma lintegral_mix [SFinite μ] {F : X × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂(L.mix μ) = ∫⁻ x, ∫⁻ a, F (x, L.h (x, a)) ∂L.Q ∂μ := by
  rw [mix, lintegral_map hF L.measurable_pair]
  exact lintegral_prod (fun v : X × L.Θ => F (v.1, L.h v)) (hF.comp L.measurable_pair).aemeasurable

lemma integral_mix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X × ℝ → E}
    (hF : AEStronglyMeasurable F (L.mix μ)) :
    ∫ q, F q ∂(L.mix μ) = ∫ v, F (v.1, L.h v) ∂(μ.prod L.Q) :=
  integral_map L.measurable_pair.aemeasurable hF

lemma integrable_mix_iff {E : Type*} [NormedAddCommGroup E] {F : X × ℝ → E}
    (hF : AEStronglyMeasurable F (L.mix μ)) :
    Integrable F (L.mix μ) ↔ Integrable (fun v => F (v.1, L.h v)) (μ.prod L.Q) :=
  integrable_map_measure hF L.measurable_pair.aemeasurable

lemma mix_apply [SFinite μ] {B : Set (X × ℝ)} (hB : MeasurableSet B) :
    L.mix μ B = (μ.prod L.Q) ((fun v => (v.1, L.h v)) ⁻¹' B) :=
  Measure.map_apply L.measurable_pair hB

/-! ### The first coordinate -/

lemma map_fst_mix : (L.mix μ).map Prod.fst = μ := by
  rw [mix, Measure.map_map measurable_fst L.measurable_pair]
  show (μ.prod L.Q).map Prod.fst = μ
  rw [Measure.map_fst_prod, measure_univ, one_smul]

lemma lintegral_mix_fst {F : X → ℝ≥0∞} (hF : Measurable F) : ∫⁻ q, F q.1 ∂(L.mix μ) = ∫⁻ x, F x ∂μ := by
  rw [← lintegral_map hF measurable_fst, L.map_fst_mix]

lemma integral_mix_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : X → E}
    (hg : AEStronglyMeasurable g μ) : ∫ q, g q.1 ∂(L.mix μ) = ∫ x, g x ∂μ := by
  have h := integral_map (μ := L.mix μ) measurable_fst.aemeasurable (f := g) (by rwa [L.map_fst_mix])
  rw [L.map_fst_mix] at h
  exact h.symm

lemma aestronglyMeasurable_mix_fst {E : Type*} [TopologicalSpace E] {g : X → E}
    (hg : AEStronglyMeasurable g μ) : AEStronglyMeasurable (fun q : X × ℝ => g q.1) (L.mix μ) := by
  have h : AEStronglyMeasurable g ((L.mix μ).map Prod.fst) := by rwa [L.map_fst_mix]
  exact h.comp_measurable measurable_fst

lemma integrable_mix_fst {E : Type*} [NormedAddCommGroup E] {g : X → E} (hg : Integrable g μ) :
    Integrable (fun q : X × ℝ => g q.1) (L.mix μ) := by
  have h : Integrable g ((L.mix μ).map Prod.fst) := by rwa [L.map_fst_mix]
  exact h.comp_measurable measurable_fst

lemma mix_fst_preimage {A : Set X} (hA : MeasurableSet A) : L.mix μ (Prod.fst ⁻¹' A) = μ A := by
  rw [← Measure.map_apply measurable_fst hA, L.map_fst_mix]

lemma mix_prod_univ {A : Set X} (hA : MeasurableSet A) :
    L.mix μ (A ×ˢ (Set.univ : Set ℝ)) = μ A := by
  rw [show A ×ˢ (Set.univ : Set ℝ) = Prod.fst ⁻¹' A by ext; simp]
  exact L.mix_fst_preimage μ hA

/-! ### The noise at a fixed point -/

lemma integrable_h (x : X) : Integrable (fun a => L.h (x, a)) L.Q := (L.subG x).integrable

lemma integral_h (x : X) : ∫ a, L.h (x, a) ∂L.Q = 0 := subG_integral_eq_zero (L.subG x)

lemma integral_abs_h_le (x : X) : ∫ a, |L.h (x, a)| ∂L.Q ≤ 1 := by
  have h2 : Integrable (fun a => L.h (x, a) ^ 2) L.Q := ((L.subG x).memLp 2).integrable_sq
  have hs := subG_integral_sq_le (L.subG x)
  have hpt : ∀ a, |L.h (x, a)| ≤ (1 + L.h (x, a) ^ 2) / 2 := fun a => by
    nlinarith [sq_nonneg (|L.h (x, a)| - 1), sq_abs (L.h (x, a))]
  calc ∫ a, |L.h (x, a)| ∂L.Q ≤ ∫ a, (1 + L.h (x, a) ^ 2) / 2 ∂L.Q :=
        integral_mono (L.integrable_h x).abs (((integrable_const 1).add h2).div_const 2) hpt
    _ = (1 + ∫ a, L.h (x, a) ^ 2 ∂L.Q) / 2 := by
        rw [integral_div, integral_add (integrable_const 1) h2, integral_const, probReal_univ, one_smul]
    _ ≤ 1 := by push_cast at hs; linarith

/-! ### The noise is centred given the point -/

lemma integrable_prod_fst_mul_h [SFinite μ] {g : X → ℝ} (hg : Integrable g μ) :
    Integrable (fun v : X × L.Θ => g v.1 * L.h v) (μ.prod L.Q) := by
  have hm : AEStronglyMeasurable (fun v : X × L.Θ => g v.1 * L.h v) (μ.prod L.Q) :=
    hg.aestronglyMeasurable.comp_fst.mul L.measurable_h.aestronglyMeasurable
  refine (integrable_prod_iff hm).2 ⟨Filter.Eventually.of_forall fun x => (L.integrable_h x).const_mul (g x), ?_⟩
  refine hg.norm.mono' hm.norm.integral_prod_right' (Filter.Eventually.of_forall fun x => ?_)
  have e : ∫ a, ‖g x * L.h (x, a)‖ ∂L.Q = ‖g x‖ * ∫ a, |L.h (x, a)| ∂L.Q := by
    simp_rw [norm_mul, Real.norm_eq_abs]
    rw [integral_const_mul]
  rw [e, norm_mul, norm_norm]
  have h0 : 0 ≤ ∫ a, |L.h (x, a)| ∂L.Q := integral_nonneg fun a => abs_nonneg _
  rw [Real.norm_of_nonneg h0]
  exact mul_le_of_le_one_right (norm_nonneg _) (L.integral_abs_h_le x)

lemma integrable_mix_fst_mul_snd [SFinite μ] {g : X → ℝ} (hg : Integrable g μ) :
    Integrable (fun q : X × ℝ => g q.1 * q.2) (L.mix μ) := by
  have hm : AEStronglyMeasurable (fun q : X × ℝ => g q.1 * q.2) (L.mix μ) :=
    (L.aestronglyMeasurable_mix_fst μ hg.aestronglyMeasurable).mul measurable_snd.aestronglyMeasurable
  exact (L.integrable_mix_iff μ hm).2 (L.integrable_prod_fst_mul_h μ hg)

/-- The noise is centred given the point: `E[g(x) z] = 0`. -/
lemma integral_mix_fst_mul_snd [SFinite μ] {g : X → ℝ} (hg : Integrable g μ) :
    ∫ q, g q.1 * q.2 ∂(L.mix μ) = 0 := by
  have hm : AEStronglyMeasurable (fun q : X × ℝ => g q.1 * q.2) (L.mix μ) :=
    (L.aestronglyMeasurable_mix_fst μ hg.aestronglyMeasurable).mul measurable_snd.aestronglyMeasurable
  rw [L.integral_mix μ hm, integral_prod _ (L.integrable_prod_fst_mul_h μ hg)]
  simp_rw [integral_const_mul, L.integral_h, mul_zero, integral_zero]

/-! ### The read is subgaussian -/

/-- If `f(x) - m` is `c`-subgaussian under `μ`, the read `f(x) + σ z - m` is `(c + σ²)`-subgaussian under
`L.mix μ`: at each fixed point the noise contributes at most `e^{σ² t²/2}` to the moment generating function. -/
theorem subG_read [SFinite μ] {f : X → ℝ} (hfm : Measurable f) {m : ℝ} {c : ℝ≥0}
    (hf : HasSubgaussianMGF (fun x => f x - m) c μ) (σ : ℝ) :
    HasSubgaussianMGF (fun q : X × ℝ => f q.1 + σ * q.2 - m) (c + (σ ^ 2).toNNReal) (L.mix μ) := by
  have hexp : ∀ t : ℝ, (fun v : X × L.Θ => exp (t * (f v.1 + σ * L.h v - m))) =
      fun v => exp (t * (f v.1 - m)) * exp ((t * σ) * L.h v) := by
    intro t
    funext v
    rw [← exp_add]
    ring_nf
  have hmeas : ∀ t : ℝ, Measurable fun q : X × ℝ => exp (t * (f q.1 + σ * q.2 - m)) := fun t => by
    have : Measurable fun q : X × ℝ => f q.1 + σ * q.2 - m :=
      ((hfm.comp measurable_fst).add (measurable_snd.const_mul σ)).sub_const m
    exact continuous_exp.measurable.comp (this.const_mul t)
  have hinner : ∀ (t : ℝ) (x : X), ∫ a, exp ((t * σ) * L.h (x, a)) ∂L.Q ≤ exp (σ ^ 2 * t ^ 2 / 2) := by
    intro t x
    have h := (L.subG x).mgf_le (t * σ)
    rw [mgf] at h
    refine h.trans_eq ?_
    congr 1
    push_cast
    ring
  have hprod : ∀ t : ℝ, Integrable (fun v : X × L.Θ => exp (t * (f v.1 - m)) * exp ((t * σ) * L.h v))
      (μ.prod L.Q) := by
    intro t
    have hm : AEStronglyMeasurable (fun v : X × L.Θ => exp (t * (f v.1 - m)) * exp ((t * σ) * L.h v))
        (μ.prod L.Q) := by
      have h1 : Measurable fun v : X × L.Θ => exp (t * (f v.1 - m)) :=
        continuous_exp.measurable.comp (((hfm.comp measurable_fst).sub_const m).const_mul t)
      have h2 : Measurable fun v : X × L.Θ => exp ((t * σ) * L.h v) :=
        continuous_exp.measurable.comp (L.measurable_h.const_mul (t * σ))
      exact (h1.mul h2).aestronglyMeasurable
    refine (integrable_prod_iff hm).2 ⟨Filter.Eventually.of_forall fun x =>
      show Integrable (fun a => exp (t * (f x - m)) * exp ((t * σ) * L.h (x, a))) L.Q from
        ((L.subG x).integrable_exp_mul (t * σ)).const_mul _, ?_⟩
    refine ((hf.integrable_exp_mul t).mul_const (exp (σ ^ 2 * t ^ 2 / 2))).mono'
      hm.norm.integral_prod_right' (Filter.Eventually.of_forall fun x => ?_)
    have e : ∫ a, ‖exp (t * (f x - m)) * exp ((t * σ) * L.h (x, a))‖ ∂L.Q =
        exp (t * (f x - m)) * ∫ a, exp ((t * σ) * L.h (x, a)) ∂L.Q := by
      simp_rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
      rw [integral_const_mul]
    rw [e, Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (integral_nonneg fun _ => (exp_pos _).le))]
    exact mul_le_mul_of_nonneg_left (hinner t x) (exp_pos _).le
  refine ⟨fun t => ?_, fun t => ?_⟩
  · refine (L.integrable_mix_iff μ (hmeas t).aestronglyMeasurable).2 ?_
    rw [hexp t]
    exact hprod t
  · rw [mgf, L.integral_mix μ (hmeas t).aestronglyMeasurable, hexp t, integral_prod _ (hprod t)]
    simp_rw [integral_const_mul]
    calc ∫ x, exp (t * (f x - m)) * ∫ a, exp ((t * σ) * L.h (x, a)) ∂L.Q ∂μ
        ≤ ∫ x, exp (t * (f x - m)) * exp (σ ^ 2 * t ^ 2 / 2) ∂μ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
            mul_nonneg (exp_pos _).le (integral_nonneg fun _ => (exp_pos _).le))
            ((hf.integrable_exp_mul t).mul_const _) (Filter.Eventually.of_forall fun x => ?_)
          exact mul_le_mul_of_nonneg_left (hinner t x) (exp_pos _).le
      _ = mgf (fun x => f x - m) μ t * exp (σ ^ 2 * t ^ 2 / 2) := by
          rw [integral_mul_const, mgf]
      _ ≤ exp (c * t ^ 2 / 2) * exp (σ ^ 2 * t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (hf.mgf_le t) (exp_pos _).le
      _ = exp (↑(c + (σ ^ 2).toNNReal) * t ^ 2 / 2) := by
          rw [← exp_add]
          congr 1
          push_cast
          rw [Real.coe_toNNReal _ (sq_nonneg σ)]
          ring

end NoiseLaw

end BcoDim.Lib.Probability
