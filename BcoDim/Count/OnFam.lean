/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The spans of a run as orthogonal families of unit or zero vectors

The machine of Algorithm "The accelerated learner" of version 1.2 of the paper carries the span `S_k` as a family `e : Fin m → E` of pairwise
orthogonal vectors, each of norm one or zero (`OnFam`), so that the projection on the span is the explicit sum
`fproj e w = Σ ⟪e_i, w⟫ e_i`
(`starProjection_fspan`), jointly continuous in the family and the point (`continuous_fproj`). A new direction `v` is
added by one step of Gram and Schmidt in a free slot (`gsAdd`): the family stays orthogonal with unit or zero vectors
(`OnFam.gsAdd`) and its span becomes `S ⊔ ℝ v` (`fspan_gsAdd`). The span has dimension at most
`m`.
-/

namespace BcoDim.Count

open RealInnerProductSpace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} {e : Fin m → E}

/-- A family of pairwise orthogonal vectors, each of norm one or zero. -/
def OnFam (e : Fin m → E) : Prop :=
  (∀ i j, i ≠ j → ⟪e i, e j⟫ = 0) ∧ ∀ i, e i = 0 ∨ ‖e i‖ = 1

/-- The span of a family. -/
def fspan (e : Fin m → E) : Submodule ℝ E := span ℝ (Set.range e)

/-- `Σ ⟪e_i, w⟫ e_i`. -/
noncomputable def fproj (e : Fin m → E) (w : E) : E := ∑ i, ⟪e i, w⟫ • e i

/-- `w / |w|`, and `0` at `0`. -/
noncomputable def nrm (w : E) : E := ‖w‖⁻¹ • w

lemma fproj_mem (e : Fin m → E) (w : E) : fproj e w ∈ fspan e :=
  sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)

lemma inner_fproj_left (h : OnFam e) (w : E) (j : Fin m) : ⟪fproj e w, e j⟫ = ⟪w, e j⟫ := by
  simp only [fproj, sum_inner, real_inner_smul_left]
  rw [Finset.sum_eq_single j (fun i _ hij => by rw [h.1 i j hij, mul_zero]) (by simp)]
  rcases h.2 j with h0 | h1
  · simp [h0]
  · rw [real_inner_self_eq_norm_sq, h1, one_pow, mul_one, real_inner_comm]

lemma sub_fproj_mem_orthogonal (h : OnFam e) (w : E) : w - fproj e w ∈ (fspan e)ᗮ := by
  rw [mem_orthogonal']
  intro y hy
  have hle : fspan e ≤ (ℝ ∙ (w - fproj e w))ᗮ := by
    rw [fspan, span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, mem_orthogonal_singleton_iff_inner_right, inner_sub_left, inner_fproj_left h, sub_self]
  exact (mem_orthogonal_singleton_iff_inner_right).1 (hle hy)

/-- The projection on the span of an orthogonal family of unit or zero vectors. -/
lemma starProjection_fspan [FiniteDimensional ℝ E] (h : OnFam e) (w : E) :
    (fspan e).starProjection w = fproj e w :=
  eq_starProjection_of_mem_orthogonal (fproj_mem e w) (sub_fproj_mem_orthogonal h w)

lemma continuous_fproj : Continuous fun p : (Fin m → E) × E => fproj p.1 p.2 := by
  unfold fproj
  refine continuous_finsetSum _ fun i _ => ?_
  have h1 : Continuous fun p : (Fin m → E) × E => p.1 i := (continuous_apply i).comp continuous_fst
  exact (h1.inner continuous_snd).smul h1

lemma nrm_zero_or_norm_one (w : E) : nrm w = 0 ∨ ‖nrm w‖ = 1 := by
  by_cases hw : w = 0
  · left; simp [nrm, hw]
  · right
    rw [nrm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]

lemma measurable_nrm [MeasurableSpace E] [BorelSpace E] : Measurable (nrm : E → E) :=
  (continuous_norm.measurable.inv).smul measurable_id

/-- One step of Gram and Schmidt: the direction `v` made orthogonal to the family and normalised, in the slot `j`. -/
noncomputable def gsAdd (e : Fin m → E) (j : Fin m) (v : E) : Fin m → E :=
  Function.update e j (nrm (v - fproj e v))

lemma OnFam.gsAdd (h : OnFam e) (j : Fin m) (v : E) : OnFam (gsAdd e j v) := by
  have horth : ∀ i, i ≠ j → ⟪nrm (v - fproj e v), e i⟫ = 0 := by
    intro i _
    have hz : ⟪e i, v - fproj e v⟫ = 0 := by
      rw [inner_sub_right, ← real_inner_comm (e i) (fproj e v), inner_fproj_left h v i, real_inner_comm v (e i),
        sub_self]
    rw [nrm, real_inner_smul_left, real_inner_comm, hz, mul_zero]
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · simp only [BcoDim.Count.gsAdd, Function.update_apply]
    by_cases ha : a = j <;> by_cases hb : b = j
    · exact absurd (ha.trans hb.symm) hab
    · simp only [ha, hb, ↓reduceIte]; exact horth b hb
    · simp only [ha, hb, ↓reduceIte]; rw [real_inner_comm]; exact horth a ha
    · simp only [ha, hb, ↓reduceIte]; exact h.1 a b hab
  · simp only [BcoDim.Count.gsAdd, Function.update_apply]
    by_cases ha : a = j
    · simp only [ha, ↓reduceIte]; exact nrm_zero_or_norm_one _
    · simp only [ha, ↓reduceIte]; exact h.2 a

/-- Adding `v` in a free slot spans `S ⊔ ℝ v`. -/
lemma fspan_gsAdd {j : Fin m} (hj : e j = 0) (v : E) : fspan (gsAdd e j v) = fspan e ⊔ (ℝ ∙ v) := by
  have hnew : nrm (v - fproj e v) ∈ fspan e ⊔ (ℝ ∙ v) :=
    smul_mem _ _ (sub_mem (mem_sup_right (mem_span_singleton_self v)) (mem_sup_left (fproj_mem e v)))
  have hold : fspan e ≤ fspan (gsAdd e j v) := by
    rw [fspan, span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = j
    · rw [hi, hj]; exact zero_mem _
    · have : gsAdd e j v i = e i := Function.update_of_ne hi _ _
      rw [← this]; exact subset_span ⟨i, rfl⟩
  apply le_antisymm
  · rw [fspan, span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = j
    · rw [hi, BcoDim.Count.gsAdd, Function.update_self]; exact hnew
    · rw [BcoDim.Count.gsAdd, Function.update_of_ne hi]; exact mem_sup_left (subset_span ⟨i, rfl⟩)
  · refine sup_le hold ?_
    rw [span_singleton_le_iff_mem]
    -- `v = fproj e v + |w| · nrm w` with `w = v - fproj e v`
    set w := v - fproj e v with hw
    have hn : nrm w ∈ fspan (gsAdd e j v) := by
      have : gsAdd e j v j = nrm w := Function.update_self _ _ _
      rw [← this]; exact subset_span ⟨j, rfl⟩
    have hvw : v = fproj e v + ‖w‖ • nrm w := by
      by_cases hw0 : w = 0
      · rw [hw0, norm_zero, zero_smul, add_zero]; exact sub_eq_zero.1 hw0
      · rw [nrm, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw0), one_smul, hw, add_sub_cancel]
    have key : fproj e v + ‖w‖ • nrm w ∈ fspan (gsAdd e j v) := add_mem (hold (fproj_mem e v)) (smul_mem _ _ hn)
    rwa [← hvw] at key

end BcoDim.Count
