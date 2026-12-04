/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.RunParts

/-!
# The run's family: its `perp` is the projection on the orthogonal of its span, and it spans the five vectors

`FamOfSpec` (Spec/RunParts.lean) is proved here, in two parts.

(a) `perp e w = w - Π_S w` by definition, and `Π_S w = fproj e w` for an orthogonal family of unit or zero vectors
(`starProjection_fspan`), so `perp e w` is the projection on `Sᗮ` (`starProjection_orthogonal_val`).

(b) The family `famOf s` is five Gram and Schmidt steps on the zero family, each written into a slot that is still
zero. Each step keeps the family orthogonal (`OnFam.gsAdd`), puts its vector in the new span and keeps the old span
inside the new one (`fspan_gsAdd`). So the five vectors lie in the span, and the span is the span of a family of five
vectors, of dimension at most `5` (`finrank_range_le_card`).
-/

public section

open scoped RealInnerProductSpace
open Submodule

namespace BcoDim.Count

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The run's `perp` is the projection on the orthogonal complement of the span of an orthogonal family. -/
private lemma perp_eq_starProjection_orthogonal [FiniteDimensional ℝ E] {m : ℕ} {e : Fin m → E} (h : OnFam e)
    (w : E) : Run.perp e w = (fspan e)ᗮ.starProjection w := by
  unfold Run.perp
  rw [starProjection_orthogonal_val, starProjection_fspan h]

/-- A vector written into a free slot lies in the new span. -/
private lemma mem_fspan_gsAdd_self {m : ℕ} {e : Fin m → E} {j : Fin m} (hj : e j = 0) (v : E) :
    v ∈ fspan (gsAdd e j v) := by
  rw [fspan_gsAdd hj]
  exact mem_sup_right (mem_span_singleton_self v)

/-- Writing a vector into a free slot keeps the old span inside the new one. -/
private lemma fspan_le_gsAdd {m : ℕ} {e : Fin m → E} {j : Fin m} (hj : e j = 0) (v : E) :
    fspan e ≤ fspan (gsAdd e j v) := by
  rw [fspan_gsAdd hj]
  exact le_sup_left

/-- Writing the slot `j` leaves a slot `i ≠ j` at its value. -/
private lemma gsAdd_slot_zero {m : ℕ} {e : Fin m → E} {i j : Fin m} (hij : i ≠ j) (hi : e i = 0) (v : E) :
    gsAdd e j v i = 0 := by
  unfold gsAdd
  rw [Function.update_of_ne hij]
  exact hi

/-- The span of a family of five vectors has dimension at most `5`. -/
private lemma finrank_fspan_le_five (e : Fin 5 → E) : Module.finrank ℝ (fspan e) ≤ 5 :=
  (finrank_range_le_card (R := ℝ) e).trans (Fintype.card_fin 5).le

/-- The five Gram and Schmidt steps of `famOf` on the zero family: the family is orthogonal, the five vectors lie in
its span, and the span has dimension at most `5`. -/
private lemma fam5_spec (a b c d f : E) (e : Fin 5 → E)
    (he : e = gsAdd (gsAdd (gsAdd (gsAdd (gsAdd (fun _ : Fin 5 => (0 : E)) 0 a) 1 b) 2 c) 3 d) 4 f) :
    OnFam e ∧ a ∈ fspan e ∧ b ∈ fspan e ∧ c ∈ fspan e ∧ d ∈ fspan e ∧ f ∈ fspan e ∧
      Module.finrank ℝ (fspan e) ≤ 5 := by
  subst he
  set F0 : Fin 5 → E := fun _ => 0 with hF0
  set F1 : Fin 5 → E := gsAdd F0 0 a with hF1
  set F2 : Fin 5 → E := gsAdd F1 1 b with hF2
  set F3 : Fin 5 → E := gsAdd F2 2 c with hF3
  set F4 : Fin 5 → E := gsAdd F3 3 d with hF4
  set F5 : Fin 5 → E := gsAdd F4 4 f with hF5
  have o0 : OnFam F0 := ⟨fun _ _ _ => by simp [hF0], fun _ => Or.inl rfl⟩
  have o1 : OnFam F1 := o0.gsAdd 0 a
  have o2 : OnFam F2 := o1.gsAdd 1 b
  have o3 : OnFam F3 := o2.gsAdd 2 c
  have o4 : OnFam F4 := o3.gsAdd 3 d
  have o5 : OnFam F5 := o4.gsAdd 4 f
  have g0 : ∀ i : Fin 5, F0 i = 0 := fun _ => rfl
  have g1 : ∀ i : Fin 5, i ≠ 0 → F1 i = 0 := fun i hi => gsAdd_slot_zero hi (g0 i) a
  have g2 : ∀ i : Fin 5, i ≠ 0 → i ≠ 1 → F2 i = 0 := fun i h0 h1 => gsAdd_slot_zero h1 (g1 i h0) b
  have g3 : ∀ i : Fin 5, i ≠ 0 → i ≠ 1 → i ≠ 2 → F3 i = 0 :=
    fun i h0 h1 h2 => gsAdd_slot_zero h2 (g2 i h0 h1) c
  have g4 : ∀ i : Fin 5, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → F4 i = 0 :=
    fun i h0 h1 h2 h3 => gsAdd_slot_zero h3 (g3 i h0 h1 h2) d
  have z1 : F1 1 = 0 := g1 1 (by decide)
  have z2 : F2 2 = 0 := g2 2 (by decide) (by decide)
  have z3 : F3 3 = 0 := g3 3 (by decide) (by decide) (by decide)
  have z4 : F4 4 = 0 := g4 4 (by decide) (by decide) (by decide) (by decide)
  have hle12 : fspan F1 ≤ fspan F2 := fspan_le_gsAdd z1 b
  have hle23 : fspan F2 ≤ fspan F3 := fspan_le_gsAdd z2 c
  have hle34 : fspan F3 ≤ fspan F4 := fspan_le_gsAdd z3 d
  have hle45 : fspan F4 ≤ fspan F5 := fspan_le_gsAdd z4 f
  exact ⟨o5, hle45 (hle34 (hle23 (hle12 (mem_fspan_gsAdd_self rfl a)))),
    hle45 (hle34 (hle23 (mem_fspan_gsAdd_self z1 b))), hle45 (hle34 (mem_fspan_gsAdd_self z2 c)),
    hle45 (mem_fspan_gsAdd_self z3 d), mem_fspan_gsAdd_self z4 f, finrank_fspan_le_five F5⟩

/-- The statement `FamOfSpec`: the run's `perp` is the projection on the orthogonal of the span of its family, and the
family of a state is orthogonal, spans the five vectors and has dimension at most `5`. -/
theorem famOf_spec : FamOfSpec := by
  unfold FamOfSpec
  intro E _ _ _
  refine ⟨fun m e h w => perp_eq_starProjection_orthogonal h w, fun s => ?_⟩
  exact fam5_spec (Run.sx0 s) (Run.so s) (Run.sx s) (Run.sxm s) (Run.sz s) (Run.famOf s) rfl

end BcoDim.Count
