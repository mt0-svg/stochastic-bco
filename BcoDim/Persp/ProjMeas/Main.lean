/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Spec.Tele
public import BcoDim.Persp.ProjMeas.Berge
public import BcoDim.Persp.ProjMeas.Cut
public import BcoDim.Lib.StochApprox.Saddle.ProjLip

/-!
# The projection of the run is measurable in the input and the point (`PSProjMeasSpec`)

`psProj P i y` is the exact projection `sadProj` of `y` on the cone of the cut of the input `i = (m, L, f_ref, a, s)`
in the block metric of `U = span s` when `|m| < C_E`, and `y` otherwise. The input space splits into three measurable
pieces, and the projection is continuous on each:

* `|m| < C_E`, `s ≠ 0`: the block metric `|Π_V Δp|² + ρ |Π_U Δp|² + Δz²` is continuous in `(s, Δ)` there, since
  `Π_U v = ⟪s, v⟫/|s|² s` (`continuousOn_blockSq_ne`);
* `|m| < C_E`, `s = 0`: `U = ⊥` and the metric is `|Δp|² + Δz²` (`continuousOn_blockSq_zero`);
* `|m| ≥ C_E`: the identity.

On the first two pieces the projection is the unique minimiser (`sadProj_unique`) of a continuous coercive cost over a
cone whose graph is closed and which is inner semicontinuous by the Slater point `0` (`ProjMeas/Cut.lean`), so it is
continuous (`continuousOn_argmin`, `ProjMeas/Berge.lean`; `continuousOn_psProj`). A function continuous on each of
finitely many measurable pieces is measurable (`measurable_of_continuousOn_three`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace

open BcoDim.Lib

namespace BcoDim.Persp.ProjMeasAux

section Metric

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [FiniteDimensional ℝ E] in
/-- The block metric of `span s` in closed form. -/
theorem sadBlockSq_span (ρ : ℝ) (s : E) (v : E × ℝ) :
    sadBlockSq (Submodule.span ℝ {s}) ρ v =
      ‖v.1 - (⟪s, v.1⟫ / ‖s‖ ^ 2) • s‖ ^ 2 + ρ * ‖(⟪s, v.1⟫ / ‖s‖ ^ 2) • s‖ ^ 2 + v.2 ^ 2 := by
  unfold sadBlockSq
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The block metric of the held line is continuous on inputs with a nonzero held vector. -/
theorem continuousOn_blockSq_ne (ρ : ℝ) (S : Set (PSIn E F)) (hS : ∀ i ∈ S, i.2.2.2.2 ≠ 0) :
    ContinuousOn (fun p : PSIn E F × (E × ℝ) => sadBlockSq (Submodule.span ℝ {p.1.2.2.2.2}) ρ p.2)
      (S ×ˢ univ) := by
  simp only [sadBlockSq_span]
  have hs : Continuous fun p : PSIn E F × (E × ℝ) => p.1.2.2.2.2 := by fun_prop
  have hv : Continuous fun p : PSIn E F × (E × ℝ) => p.2.1 := by fun_prop
  have hz : Continuous fun p : PSIn E F × (E × ℝ) => p.2.2 := by fun_prop
  have hc : ContinuousOn (fun p : PSIn E F × (E × ℝ) => ⟪p.1.2.2.2.2, p.2.1⟫ / ‖p.1.2.2.2.2‖ ^ 2) (S ×ˢ univ) :=
    (hs.inner hv).continuousOn.div (hs.norm.pow 2).continuousOn
      fun p hp => pow_ne_zero 2 (norm_ne_zero_iff.2 (hS _ hp.1))
  exact (((hv.continuousOn.sub (hc.smul hs.continuousOn)).norm.pow 2).add
    (continuousOn_const.mul ((hc.smul hs.continuousOn).norm.pow 2))).add (hz.continuousOn.pow 2)

omit [FiniteDimensional ℝ E] in
/-- The block metric of the held line is `|Δp|² + Δz²` on inputs with a zero held vector. -/
theorem continuousOn_blockSq_zero (ρ : ℝ) (S : Set (PSIn E F)) (hS : ∀ i ∈ S, i.2.2.2.2 = 0) :
    ContinuousOn (fun p : PSIn E F × (E × ℝ) => sadBlockSq (Submodule.span ℝ {p.1.2.2.2.2}) ρ p.2)
      (S ×ˢ univ) := by
  have h : Continuous fun p : PSIn E F × (E × ℝ) => ‖p.2.1‖ ^ 2 + p.2.2 ^ 2 := by fun_prop
  refine h.continuousOn.congr fun p hp => ?_
  simp only
  rw [sadBlockSq_span, hS _ hp.1]
  simp

/-- A minimiser of the block distance over the cone is the exact projection. -/
theorem sadProj_unique (U : Submodule ℝ E) [U.HasOrthogonalProjection] {K : Set E} {ρ lam : ℝ}
    (hK : IsClosed K) (hconv : Convex ℝ K) (h0 : (0 : E) ∈ K) (hρ : 0 < ρ) (hlam : 0 < lam) (y a : E × ℝ)
    (ha : a ∈ perspCone K lam) (hmin : ∀ c ∈ perspCone K lam, sadBlockSq U ρ (a - y) ≤ sadBlockSq U ρ (c - y)) :
    a = sadProj U K ρ lam y := by
  have hC : Convex ℝ (perspCone K lam) := perspCone_convex E K lam hconv hlam
  have hx := sadProjLip_aux_proj_spec U hK h0 hρ hlam y
  have h1 := sadProjLip_aux_var U hρ.le hC y a _ ha hx.1 hmin
  have h2 := sadProjLip_aux_var U hρ.le hC y _ a hx.1 ha hx.2
  have h3 := sadProjLip_aux_nonexp U hρ.le a _ y y h1 h2
  have h4 := sadStep_aux_lower U hρ (a - sadProj U K ρ lam y)
  have h5 : sadBlockSq U ρ (y - y) = 0 := by simp [sadBlockSq]
  have hm : 0 < min 1 ρ := lt_min one_pos hρ
  have h6 : ‖a - sadProj U K ρ lam y‖ ^ 2 = 0 := by
    have h7 : min 1 ρ * ‖a - sadProj U K ρ lam y‖ ^ 2 ≤ 0 := by linarith
    have h8 : ‖a - sadProj U K ρ lam y‖ ^ 2 ≤ 0 := by
      by_contra hne
      push Not at hne
      have := mul_pos hm hne
      linarith
    exact le_antisymm h8 (sq_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h6))

end Metric

section Proj

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

/-- The projection of the run is continuous on a set of inputs with `|m| < C_E` on which the block metric is
continuous. -/
theorem continuousOn_psProj (P : PSParams) (hV : P.Valid) (S : Set (PSIn E F)) (hS : ∀ i ∈ S, ‖i.1‖ < P.CE)
    (hQ : ContinuousOn (fun p : PSIn E F × (E × ℝ) => sadBlockSq (Submodule.span ℝ {p.1.2.2.2.2}) P.ρ p.2)
      (S ×ˢ univ)) :
    ContinuousOn (fun p : PSIn E F × (E × ℝ) => psProj P p.1 p.2) (S ×ˢ univ) := by
  have hK : (0 : ℝ) < P.K := by exact_mod_cast lt_of_lt_of_le (by norm_num) hV.K_ge
  have hlam : 0 < P.lam := by
    unfold PSParams.lam
    positivity
  have hρ : 0 < P.ρ := by
    have := hV.cρ_pos
    unfold PSParams.ρ
    positivity
  have hspec : ∀ i ∈ S, ∀ y : E × ℝ,
      sadProj (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) P.ρ P.lam y ∈
          perspCone (psCut P i.1 i.2.1) P.lam ∧
        ∀ c ∈ perspCone (psCut P i.1 i.2.1) P.lam,
          sadBlockSq (Submodule.span ℝ {i.2.2.2.2}) P.ρ
              (sadProj (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) P.ρ P.lam y - y) ≤
            sadBlockSq (Submodule.span ℝ {i.2.2.2.2}) P.ρ (c - y) := fun i hi y =>
    sadProjLip_aux_proj_spec _ (psCut_isClosed P _ _) (zero_mem_psCut P hV _ (hS i hi).le) hρ hlam y
  have hargmin := continuousOn_argmin (X := PSIn E F) (V := E × ℝ)
    (fun i v => sadBlockSq (Submodule.span ℝ {i.2.2.2.2}) P.ρ v)
    (fun i => perspCone (psCut P i.1 i.2.1) P.lam)
    (fun i y => sadProj (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) P.ρ P.lam y) S hQ
    (lt_min one_pos hρ) (fun _ _ v => sadStep_aux_lower _ hρ v)
    (fun i hi y => (hspec i hi y).1) (fun i hi y => (hspec i hi y).2)
    (fun i hi y a ha hmin => sadProj_unique _ (psCut_isClosed P _ _) (psCut_convex P _ _)
      (zero_mem_psCut P hV _ (hS i hi).le) hρ hlam y a ha hmin)
    (isClosed_psCone_graph P hV) (fun i hi c hc => mem_closure_psCone_stay P S i (hS i hi) c hc)
  refine hargmin.congr fun p hp => ?_
  simp only
  unfold psProj
  rw [ite_eq_left (hS _ hp.1)]

end Proj

/-- A function continuous on each of two measurable pieces and on the rest is measurable. -/
theorem measurable_of_continuousOn_three {α γ : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [TopologicalSpace γ] [MeasurableSpace γ] [BorelSpace γ] {f : α → γ} {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hfs : ContinuousOn f s) (hft : ContinuousOn f t)
    (hfu : ContinuousOn f (s ∪ t)ᶜ) : Measurable f := by
  refine measurable_of_isOpen fun u hu => ?_
  obtain ⟨u₁, hu₁, e₁⟩ := _root_.continuousOn_iff'.1 hfs u hu
  obtain ⟨u₂, hu₂, e₂⟩ := _root_.continuousOn_iff'.1 hft u hu
  obtain ⟨u₃, hu₃, e₃⟩ := _root_.continuousOn_iff'.1 hfu u hu
  have e : f ⁻¹' u = (f ⁻¹' u ∩ s) ∪ (f ⁻¹' u ∩ t) ∪ (f ⁻¹' u ∩ (s ∪ t)ᶜ) := by
    ext x
    by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t <;> simp [hxs, hxt]
  rw [e, e₁, e₂, e₃]
  exact ((hu₁.measurableSet.inter hs).union (hu₂.measurableSet.inter ht)).union
    (hu₃.measurableSet.inter (hs.union ht).compl)

end BcoDim.Persp.ProjMeasAux

namespace BcoDim.Persp

open ProjMeasAux

/-- **The projection of the run is measurable** in the input of the solve and the point. -/
theorem psProjMeas_spec : PSProjMeasSpec := by
  intro E F _ _ _ _ _ _ _ _ _ _ P hV
  set S₁ : Set (PSIn E F) := {i | ‖i.1‖ < P.CE ∧ i.2.2.2.2 ≠ 0} with hS₁
  set S₀ : Set (PSIn E F) := {i | ‖i.1‖ < P.CE ∧ i.2.2.2.2 = 0} with hS₀
  have hm : MeasurableSet {i : PSIn E F | ‖i.1‖ < P.CE} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hz : MeasurableSet {i : PSIn E F | i.2.2.2.2 = 0} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have hS₁m : MeasurableSet S₁ := hm.inter hz.compl
  have hS₀m : MeasurableSet S₀ := hm.inter hz
  have h₁ := continuousOn_psProj P hV S₁ (fun i hi => hi.1) (continuousOn_blockSq_ne P.ρ S₁ fun i hi => hi.2)
  have h₀ := continuousOn_psProj P hV S₀ (fun i hi => hi.1) (continuousOn_blockSq_zero P.ρ S₀ fun i hi => hi.2)
  have h₂ : ContinuousOn (fun p : PSIn E F × (E × ℝ) => psProj P p.1 p.2) (S₁ ×ˢ univ ∪ S₀ ×ˢ univ)ᶜ := by
    refine continuous_snd.continuousOn.congr fun p hp => ?_
    have hn : ¬ ‖p.1.1‖ < P.CE := by
      intro hlt
      apply hp
      by_cases hs : p.1.2.2.2.2 = 0
      · exact Or.inr ⟨⟨hlt, hs⟩, trivial⟩
      · exact Or.inl ⟨⟨hlt, hs⟩, trivial⟩
    unfold psProj
    rw [ite_eq_right hn]
  exact measurable_of_continuousOn_three (hS₁m.prod MeasurableSet.univ) (hS₀m.prod MeasurableSet.univ) h₁ h₀ h₂

end BcoDim.Persp
