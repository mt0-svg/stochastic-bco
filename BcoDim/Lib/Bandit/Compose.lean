/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.N3.Bind

@[expose] public section

/-!
# Composed machines from a good set of intermediate outputs

The run of the middle range (Theorem 2.10 of the paper) is a chain of `Machine.bind`, each machine reading the input
of the chain and the output of the previous one. Its failure and its bill are read phase by phase: a phase hands on
an output in a good set `T` except with probability `p`, and from an output of `T` the rest of the chain fails with
probability at most `q` and costs at most `B_g`, from any output at most `B_b`. The sets `T` of the run (the good events
of link 1, of the level and of the second frame) are not shown measurable: the test functions of
`olawN_bind_apply_le` and `ecostN_bind_le` are taken on the measurable hull of `Tᶜ` for the law of the first machine at
the given input and noise.

* `olawN_bind_le_of`: the composite lands in a measurable set `A` with probability at most `p + q`.
* `ecostN_bind_le_of`: its expected bill is at most that of the first machine plus `B_b p + B_g`.
* `ecostN_le_bound_mul`: a bill capped by `c` costs at most `c` times the bound on the plays.
-/

open MeasureTheory

namespace BcoDim.Lib.Bandit

namespace Machine

variable {X ι β γ : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace β] [MeasurableSpace γ]

/-- A bill capped by `c` costs at most `c` times the bound on the plays. -/
lemma ecostN_le_bound_mul (M : Machine X ι γ) {N : NoiseSeq} {ℓ : X → ℝ} {b : X → ENNReal} {c : ENNReal}
    (hb : ∀ x, b x ≤ c) (i : ι) : M.ecostN N ℓ b i ≤ M.bound * c := by
  unfold ecostN
  have h : ∀ p : M.Ω × (ℕ → ℝ), M.cost ℓ b (M.init i p.1) p.2 ≤ M.bound * c := by
    intro p
    unfold cost
    calc _ ≤ ∑ _t ∈ Finset.range M.bound, c := by
          refine Finset.sum_le_sum fun t _ => ?_
          by_cases h : M.traj ℓ (M.init i p.1) p.2 t ∈ M.haltᶜ
          · rw [Set.indicator_of_mem h]
            exact hb _
          · rw [Set.indicator_of_notMem h]
            exact zero_le
      _ = M.bound * c := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ∫⁻ p, M.cost ℓ b (M.init i p.1) p.2 ∂M.PN N ≤ ∫⁻ _, (M.bound * c : ENNReal) ∂M.PN N := lintegral_mono h
    _ = M.bound * c := by rw [lintegral_const, measure_univ, mul_one]

variable (M₁ : Machine X ι β) (M₂ : Machine X (ι × β) γ) {N : NoiseSeq} {ℓ : X → ℝ} {b : X → ENNReal}
  {C : Set NoiseSeq}

/-- **The failure of a composite.** If the first machine leaves the set `T` with probability at most `p` and, from
every output of `T`, the second lands in `A` with probability at most `q` under every noise of the class, the
composite lands in `A` with probability at most `p + q`. -/
theorem olawN_bind_le_of (hC : ShiftClosed C) (hℓ : Measurable ℓ) (i : ι) {A : Set γ} (hA : MeasurableSet A)
    {T : Set β} {p q : ENNReal} (hN : N ∈ C) (h1 : M₁.olawN N ℓ i Tᶜ ≤ p)
    (h2 : ∀ N' ∈ C, ∀ y ∈ T, M₂.olawN N' ℓ (i, y) A ≤ q) :
    (bind M₁ M₂).olawN N ℓ i A ≤ p + q := by
  set U := toMeasurable (M₁.olawN N ℓ i) Tᶜ with hU
  have hUm : MeasurableSet U := measurableSet_toMeasurable _ _
  have hTU : Tᶜ ⊆ U := subset_toMeasurable _ _
  have hg : Measurable fun y : β => U.indicator (fun _ => (1 : ENNReal)) y + q :=
    (measurable_const.indicator hUm).add measurable_const
  refine (olawN_bind_apply_le M₁ M₂ hC hℓ i hA hg (fun N' hN' y => ?_) hN).trans ?_
  · by_cases hy : y ∈ U
    · rw [Set.indicator_of_mem hy]
      exact prob_le_one.trans le_self_add
    · rw [Set.indicator_of_notMem hy, zero_add]
      have hyT : y ∈ T := by
        by_contra h
        exact hy (hTU h)
      exact h2 N' hN' y hyT
  · rw [lintegral_add_right _ measurable_const, lintegral_indicator hUm, setLIntegral_const, one_mul,
      lintegral_const, measure_univ, mul_one, hU, measure_toMeasurable]
    exact add_le_add h1 le_rfl

/-- **The bill of a composite.** If the first machine leaves the set `T` with probability at most `p`, and the second
costs at most `B_g` from every output of `T` and at most `B_b` from every output, under every noise of the class,
the composite costs at most the first machine's bill plus `B_b p + B_g`. -/
theorem ecostN_bind_le_of (hC : ShiftClosed C) (hℓ : Measurable ℓ) (hb : Measurable b) (i : ι) {T : Set β}
    {p Bg Bb : ENNReal} (hN : N ∈ C) (h1 : M₁.olawN N ℓ i Tᶜ ≤ p)
    (h2 : ∀ N' ∈ C, ∀ y ∈ T, M₂.ecostN N' ℓ b (i, y) ≤ Bg) (h3 : ∀ N' ∈ C, ∀ y, M₂.ecostN N' ℓ b (i, y) ≤ Bb) :
    (bind M₁ M₂).ecostN N ℓ b i ≤ M₁.ecostN N ℓ b i + (Bb * p + Bg) := by
  set U := toMeasurable (M₁.olawN N ℓ i) Tᶜ with hU
  have hUm : MeasurableSet U := measurableSet_toMeasurable _ _
  have hTU : Tᶜ ⊆ U := subset_toMeasurable _ _
  have hg : Measurable fun y : β => U.indicator (fun _ => Bb) y + Bg :=
    (measurable_const.indicator hUm).add measurable_const
  refine (ecostN_bind_le M₁ M₂ hC hℓ hb i hg (fun N' hN' y => ?_) hN).trans ?_
  · by_cases hy : y ∈ U
    · rw [Set.indicator_of_mem hy]
      exact (h3 N' hN' y).trans le_self_add
    · rw [Set.indicator_of_notMem hy, zero_add]
      have hyT : y ∈ T := by
        by_contra h
        exact hy (hTU h)
      exact h2 N' hN' y hyT
  · refine add_le_add le_rfl ?_
    rw [lintegral_add_right _ measurable_const, lintegral_indicator hUm, setLIntegral_const,
      lintegral_const, measure_univ, mul_one, hU, measure_toMeasurable]
    exact add_le_add (mul_le_mul_right h1 Bb) le_rfl

end Machine

end BcoDim.Lib.Bandit
