/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Field.Bind

@[expose] public section

/-!
# Composed machines from a good set of intermediate outputs, against a random oracle

The field form of BcoDim/Lib/Bandit/Compose.lean: a phase hands on an output in a good set `T` except with probability `p`,
and from an output of `T` the rest of the chain fails with probability at most `q` and costs at most `B_g`, from any
output at most `B_b`, all against one oracle `O`. The sets `T` need not be measurable: the test functions are taken
on the measurable hull of `Tᶜ` for the law of the first machine.

* `olawF_bind_le_of`: the composite lands in a measurable set `A` with probability at most `p + q`.
* `ecostF_bind_le_of`: its expected bill is at most that of the first machine plus `B_b p + B_g`.
* `ecostF_le_bound_mul`: a bill capped by `c` costs at most `c` times the bound on the plays.
-/

open MeasureTheory

namespace BcoDim.Lib.Bandit

namespace Machine

variable {X ι β γ : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace β] [MeasurableSpace γ]

/-- A bill capped by `c` costs at most `c` times the bound on the plays. -/
lemma ecostF_le_bound_mul (M : Machine X ι γ) {O : ROracle X} {b : X → ENNReal} {c : ENNReal}
    (hb : ∀ x, b x ≤ c) (i : ι) : M.ecostF O b i ≤ M.bound * c := by
  unfold ecostF
  have h : ∀ p : M.Ω × (ℕ → O.Θ), M.costF O b M.bound (M.init i p.1) p.2 ≤ M.bound * c := by
    intro p
    unfold costF
    calc _ ≤ ∑ _t ∈ Finset.range M.bound, c := by
          refine Finset.sum_le_sum fun t _ => ?_
          by_cases h : M.trajF O (M.init i p.1) p.2 t ∈ M.haltᶜ
          · rw [Set.indicator_of_mem h]
            exact hb _
          · rw [Set.indicator_of_notMem h]
            exact zero_le
      _ = M.bound * c := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ∫⁻ p, M.costF O b M.bound (M.init i p.1) p.2 ∂M.PF O ≤ ∫⁻ _, (M.bound * c : ENNReal) ∂M.PF O :=
        lintegral_mono h
    _ = M.bound * c := by rw [lintegral_const, measure_univ, mul_one]

variable (M₁ : Machine X ι β) (M₂ : Machine X (ι × β) γ) {O : ROracle X} {b : X → ENNReal}

/-- **The failure of a composite against a random oracle.** If the first machine leaves the set `T` with probability
at most `p` and, from every output of `T`, the second lands in `A` with probability at most `q`, the composite lands
in `A` with probability at most `p + q`. -/
theorem olawF_bind_le_of (i : ι) {A : Set γ} (hA : MeasurableSet A) {T : Set β} {p q : ENNReal}
    (h1 : M₁.olawF O i Tᶜ ≤ p) (h2 : ∀ y ∈ T, M₂.olawF O (i, y) A ≤ q) :
    (bind M₁ M₂).olawF O i A ≤ p + q := by
  set U := toMeasurable (M₁.olawF O i) Tᶜ with hU
  have hUm : MeasurableSet U := measurableSet_toMeasurable _ _
  have hTU : Tᶜ ⊆ U := subset_toMeasurable _ _
  have hg : Measurable fun y : β => U.indicator (fun _ => (1 : ENNReal)) y + q :=
    (measurable_const.indicator hUm).add measurable_const
  refine (olawF_bind_apply_le M₁ M₂ i hA hg (fun y => ?_)).trans ?_
  · by_cases hy : y ∈ U
    · rw [Set.indicator_of_mem hy]
      exact prob_le_one.trans le_self_add
    · rw [Set.indicator_of_notMem hy, zero_add]
      have hyT : y ∈ T := by
        by_contra h
        exact hy (hTU h)
      exact h2 y hyT
  · rw [lintegral_add_right _ measurable_const, lintegral_indicator hUm, setLIntegral_const, one_mul,
      lintegral_const, measure_univ, mul_one, hU, measure_toMeasurable]
    exact add_le_add h1 le_rfl

/-- **The bill of a composite against a random oracle.** If the first machine leaves the set `T` with probability at
most `p`, and the second costs at most `B_g` from every output of `T` and at most `B_b` from every output, the
composite costs at most the first machine's bill plus `B_b p + B_g`. -/
theorem ecostF_bind_le_of (hb : Measurable b) (i : ι) {T : Set β} {p Bg Bb : ENNReal}
    (h1 : M₁.olawF O i Tᶜ ≤ p) (h2 : ∀ y ∈ T, M₂.ecostF O b (i, y) ≤ Bg) (h3 : ∀ y, M₂.ecostF O b (i, y) ≤ Bb) :
    (bind M₁ M₂).ecostF O b i ≤ M₁.ecostF O b i + (Bb * p + Bg) := by
  set U := toMeasurable (M₁.olawF O i) Tᶜ with hU
  have hUm : MeasurableSet U := measurableSet_toMeasurable _ _
  have hTU : Tᶜ ⊆ U := subset_toMeasurable _ _
  have hg : Measurable fun y : β => U.indicator (fun _ => Bb) y + Bg :=
    (measurable_const.indicator hUm).add measurable_const
  refine (ecostF_bind_le M₁ M₂ hb i hg (fun y => ?_)).trans ?_
  · by_cases hy : y ∈ U
    · rw [Set.indicator_of_mem hy]
      exact (h3 y).trans le_self_add
    · rw [Set.indicator_of_notMem hy, zero_add]
      have hyT : y ∈ T := by
        by_contra h
        exact hy (hTU h)
      exact h2 y hyT
  · refine add_le_add le_rfl ?_
    rw [lintegral_add_right _ measurable_const, lintegral_indicator hUm, setLIntegral_const,
      lintegral_const, measure_univ, mul_one, hU, measure_toMeasurable]
    exact add_le_add (mul_le_mul_right h1 Bb) le_rfl

end Machine

end BcoDim.Lib.Bandit
