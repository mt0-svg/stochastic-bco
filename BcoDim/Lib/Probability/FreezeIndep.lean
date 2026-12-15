/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The freezing lemma for an arbitrary measurable space

If `U` is independent of a sub-σ-algebra `m` and `f (ω, u)` is measurable for `m ⊗ B`, then
`E[f(·, U) | m](ω) = ∫ f(ω, u) d(law U)(u)` almost everywhere. Unlike `BcoDim.Anchor.Conc.condExp_freeze`, this
holds without `StandardBorelSpace` and `Nonempty` on the codomain of `U`: the proof does not disintegrate `U`
(Mathlib's `condExp_prod_ae_eq_integral_condDistrib` needs a standard Borel space) but integrates against the
product law of `(X, U)`, where `X` is the identity of `Ω` into `Frz Ω m`.

Proof: independence makes the law of `(X, U)` the product of the marginals (`indepFun_iff_map_prod_eq_prod_map_map`).
The function `x ↦ ∫ g (x, u) d(law U)` is measurable for `m` and integrable for the law of `X`, by Fubini. The set
integrals over `A ∈ m` of `ω ↦ ∫ g (X ω, u) d(law U)` and of `ω ↦ f (ω, U ω)` agree: both equal the integral of
`(x, u) ↦ 1_A(x) g (x, u)` against the product law, computed by Fubini in the two orders. Conclude with
`ae_eq_condExp_of_forall_setIntegral_eq`.

The codomain of `X` is the type synonym `Frz Ω m`, which carries `m` as its instance, so that instance synthesis
never confuses `m` with the ambient σ-algebra.
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib.Probability

/-- `Ω` with the σ-algebra `m` as its instance. -/
def Frz (Ω : Type*) (_m : MeasurableSpace Ω) : Type _ := Ω

instance Frz.instMeasurableSpace {Ω : Type*} (m : MeasurableSpace Ω) : MeasurableSpace (Frz Ω m) := m

/-- The identity of `Ω` into `Frz Ω m`. -/
def toFrz {Ω : Type*} (m : MeasurableSpace Ω) (ω : Ω) : Frz Ω m := ω

/-- **The freezing lemma without a standard Borel space.** For `U` independent of `m ≤ m0` and `f` strongly
measurable for `m ⊗ B`, with `ω ↦ f (ω, U ω)` integrable, `E[f(·, U) | m] = ω ↦ ∫ f(ω, u) d(law U)(u)` almost
everywhere. -/
theorem condExp_freeze_indep {Ω β : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace β] (hm : m ≤ m0) {U : Ω → β} (hU : Measurable U)
    (hind : Indep m (MeasurableSpace.comap U inferInstance) μ)
    {f : Ω × β → ℝ} (hf : StronglyMeasurable[m.prod inferInstance] f)
    (hint : Integrable (fun ω ↦ f (ω, U ω)) μ) :
    μ[fun ω ↦ f (ω, U ω) | m] =ᵐ[μ] fun ω ↦ ∫ u, f (ω, u) ∂(μ.map U) := by
  have hX : Measurable (toFrz m) := measurable_id'' hm
  have hcomap : MeasurableSpace.comap (toFrz m) (Frz.instMeasurableSpace m) = m :=
    MeasurableSpace.comap_id
  let g : Frz Ω m × β → ℝ := f
  have hg : StronglyMeasurable g := hf
  have hI : IndepFun (toFrz m) U μ := by
    rw [IndepFun_iff_Indep, hcomap]
    exact hind
  have hjoint : μ.map (fun ω ↦ (toFrz m ω, U ω)) = (μ.map (toFrz m)).prod (μ.map U) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hU.aemeasurable).1 hI
  have hφ : Measurable (fun ω ↦ (toFrz m ω, U ω)) := hX.prodMk hU
  have hgP : Integrable g ((μ.map (toFrz m)).prod (μ.map U)) := by
    rw [← hjoint]
    exact (integrable_map_measure hg.aestronglyMeasurable hφ.aemeasurable).2 hint
  let G : Frz Ω m → ℝ := fun x ↦ ∫ u, g (x, u) ∂(μ.map U)
  have hGm : StronglyMeasurable G := hg.integral_prod_right'
  have hGint : Integrable G (μ.map (toFrz m)) := hgP.integral_prod_left
  have hXm : @Measurable Ω (Frz Ω m) m (Frz.instMeasurableSpace m) (toFrz m) := fun t ht => ht
  have hGX : @Measurable Ω ℝ m _ (fun ω ↦ G (toFrz m ω)) := hGm.measurable.comp hXm
  have hGXint : Integrable (fun ω ↦ G (toFrz m ω)) μ :=
    (integrable_map_measure hGm.aestronglyMeasurable hX.aemeasurable).1 hGint
  have hae : (fun ω ↦ G (toFrz m ω)) =ᵐ[μ] μ[fun ω ↦ f (ω, U ω) | m] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hint ?_ ?_ ?_
    · intro s _ _
      exact hGXint.integrableOn
    · intro s hs _
      have hs0 : MeasurableSet s := hm s hs
      -- The same event as a set of `Frz Ω m`, typed once so that membership never meets `Ω`.
      let S : Set (Frz Ω m) := s
      have hSF : MeasurableSet S := hs
      let k : Frz Ω m × β → ℝ := (Prod.fst ⁻¹' S).indicator g
      have hk : StronglyMeasurable k := hg.indicator (measurable_fst hSF)
      have hkX : ∀ ω, k (toFrz m ω, U ω) = s.indicator (fun ω ↦ f (ω, U ω)) ω := by
        intro ω
        by_cases h : ω ∈ s
        · exact (Set.indicator_of_mem (show (toFrz m ω, U ω) ∈ Prod.fst ⁻¹' S from h) g).trans
            (Set.indicator_of_mem h (fun ω ↦ f (ω, U ω))).symm
        · exact (Set.indicator_of_notMem (show (toFrz m ω, U ω) ∉ Prod.fst ⁻¹' S from h) g).trans
            (Set.indicator_of_notMem h (fun ω ↦ f (ω, U ω))).symm
      have hkx : ∀ x : Frz Ω m, ∫ u, k (x, u) ∂(μ.map U) = S.indicator G x := by
        intro x
        by_cases h : x ∈ S
        · rw [Set.indicator_of_mem h]
          show ∫ u, k (x, u) ∂(μ.map U) = ∫ u, g (x, u) ∂(μ.map U)
          congr 1
          funext u
          exact Set.indicator_of_mem (show (x, u) ∈ Prod.fst ⁻¹' S from h) g
        · rw [Set.indicator_of_notMem h]
          have hz : ∀ u, k (x, u) = 0 := fun u =>
            Set.indicator_of_notMem (show (x, u) ∉ Prod.fst ⁻¹' S from h) g
          simp [hz]
      have hkP : Integrable k ((μ.map (toFrz m)).prod (μ.map U)) := by
        rw [← hjoint]
        refine (integrable_map_measure hk.aestronglyMeasurable hφ.aemeasurable).2 ?_
        have hfun : (k ∘ fun ω ↦ (toFrz m ω, U ω)) = s.indicator (fun ω ↦ f (ω, U ω)) :=
          funext hkX
        rw [hfun]
        exact hint.indicator hs0
      calc ∫ ω in s, G (toFrz m ω) ∂μ
          = ∫ ω, s.indicator (fun ω ↦ G (toFrz m ω)) ω ∂μ := (integral_indicator hs0).symm
        _ = ∫ ω, S.indicator G (toFrz m ω) ∂μ := by
          have hpt : ∀ ω, s.indicator (fun ω ↦ G (toFrz m ω)) ω = S.indicator G (toFrz m ω) := by
            intro ω
            by_cases h : ω ∈ s
            · exact (Set.indicator_of_mem h (fun ω ↦ G (toFrz m ω))).trans
                (Set.indicator_of_mem (show toFrz m ω ∈ S from h) G).symm
            · exact (Set.indicator_of_notMem h (fun ω ↦ G (toFrz m ω))).trans
                (Set.indicator_of_notMem (show toFrz m ω ∉ S from h) G).symm
          simp only [hpt]
        _ = ∫ x, S.indicator G x ∂(μ.map (toFrz m)) :=
          (integral_map hX.aemeasurable (hGm.indicator hSF).aestronglyMeasurable).symm
        _ = ∫ x, ∫ u, k (x, u) ∂(μ.map U) ∂(μ.map (toFrz m)) := by
          congr 1
          funext x
          rw [hkx x]
        _ = ∫ p, k p ∂((μ.map (toFrz m)).prod (μ.map U)) := (integral_prod k hkP).symm
        _ = ∫ p, k p ∂(μ.map (fun ω ↦ (toFrz m ω, U ω))) := by rw [hjoint]
        _ = ∫ ω, k (toFrz m ω, U ω) ∂μ := integral_map hφ.aemeasurable hk.aestronglyMeasurable
        _ = ∫ ω, s.indicator (fun ω ↦ f (ω, U ω)) ω ∂μ := by simp only [hkX]
        _ = ∫ ω in s, f (ω, U ω) ∂μ := integral_indicator hs0
    · exact ⟨fun ω ↦ G (toFrz m ω), hGX.stronglyMeasurable, Filter.EventuallyEq.rfl⟩
  exact hae.symm

end BcoDim.Lib.Probability
