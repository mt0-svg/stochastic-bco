/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The freezing lemma

If `U` is independent of a sub-σ-algebra `m` and `f (ω, u)` is measurable for `m ⊗ B`, then
`E[f(·, U) | m](ω) = ∫ f(ω, u) d(law U)(u)` almost everywhere: the variables measurable for `m` are frozen and `U` is
integrated against its law. Every conditional expectation `E_{t-1}` of the analysis of the anchor's learner is of this
form, with `m = F t` and `U = (W t, Z t)` (`LGSetting.indep`).

Proof: `m` is the comap of the identity `(Ω, m0) → (Ω, m)`, so Mathlib's
`condExp_prod_ae_eq_integral_condDistrib` applies with `X = id`; independence makes the joint law of `(id, U)` a
product, so the conditional distribution of `U` given `id` is the constant kernel at the law of `U`
(`condDistrib_ae_eq_of_measure_eq_compProd`). The codomain of `id` is the type synonym `Frz Ω m`, which carries `m`
as its instance, so that instance synthesis never confuses `m` with the ambient σ-algebra.
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Oct30.Anchor.Conc

/-- `Ω` with the σ-algebra `m` as its instance. -/
def Frz (Ω : Type*) (_m : MeasurableSpace Ω) : Type _ := Ω

instance Frz.instMeasurableSpace {Ω : Type*} (m : MeasurableSpace Ω) : MeasurableSpace (Frz Ω m) := m

/-- The identity of `Ω` into `Frz Ω m`. -/
def toFrz {Ω : Type*} (m : MeasurableSpace Ω) (ω : Ω) : Frz Ω m := ω

variable {Ω β : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]

/-- **The freezing lemma.** For `U` independent of `m ≤ m0` and `f` strongly measurable for `m ⊗ B` with
`ω ↦ f (ω, U ω)` integrable, `E[f(·, U) | m] = ω ↦ ∫ f(ω, u) d(law U)(u)` almost everywhere. -/
theorem condExp_freeze (hm : m ≤ m0) {U : Ω → β} (hU : Measurable U)
    (hind : Indep m (MeasurableSpace.comap U inferInstance) μ)
    {f : Ω × β → ℝ} (hf : StronglyMeasurable[m.prod inferInstance] f)
    (hint : Integrable (fun ω ↦ f (ω, U ω)) μ) :
    μ[fun ω ↦ f (ω, U ω) | m] =ᵐ[μ] fun ω ↦ ∫ u, f (ω, u) ∂(μ.map U) := by
  set X : Ω → Frz Ω m := toFrz m
  have hX : Measurable X := measurable_id'' hm
  have hcomap : MeasurableSpace.comap X (Frz.instMeasurableSpace m) = m := MeasurableSpace.comap_id
  let g : Frz Ω m × β → ℝ := f
  have hg : StronglyMeasurable g := hf
  have h1 := condExp_prod_ae_eq_integral_condDistrib (μ := μ) hX hU.aemeasurable hg hint
  rw [hcomap] at h1
  -- The joint law of `(X, U)` is a product.
  have hI : IndepFun X U μ := by
    rw [IndepFun_iff_Indep, hcomap]
    exact hind
  have hjoint : μ.map (fun ω ↦ (X ω, U ω)) = (μ.map X).prod (μ.map U) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hU.aemeasurable).1 hI
  have hκ := condDistrib_ae_eq_of_measure_eq_compProd (μ := μ) hX.aemeasurable hU.aemeasurable
    (κ := Kernel.const (Frz Ω m) (μ.map U)) (by rw [hjoint, Measure.compProd_const])
  have hκ' : ∀ᵐ ω ∂μ, condDistrib U X μ (X ω) = μ.map U := by
    have := ae_of_ae_map hX.aemeasurable hκ
    filter_upwards [this] with ω hω
    simpa using hω
  filter_upwards [h1, hκ'] with ω hω hω'
  change μ[fun a ↦ g (X a, U a) | m] ω = _
  rw [hω, hω']
  rfl

end BcoDim.Oct30.Anchor.Conc
