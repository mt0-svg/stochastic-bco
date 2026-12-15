/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Pot
public import BcoDim.Field.Count.Cond
public import BcoDim.Lib.Bandit.Field.PotC

@[expose] public section

/-!
# Potentials through composed machines, against a random oracle

Field port of BcoDim/Count/Pot.lean (N3), lemma for lemma. `PotLeF M O b Ψ Ψ'`: from every input `i`, the expected
bill of `M` against the random oracle `O` plus the mean of `Ψ'` at its output is at most `Ψ i`. The potentials need
not be measurable, as in the original. The bounds of N3 for every noise sequence of a class become the single bound
for `O`: the second machine of a composite sees the same oracle at every round, so the shifts of the noise sequence
(`shiftOrbit`, `shiftN`) have no counterpart and are not ported.

The noise-free declarations (the lower integral bounds, `potOn`, `iterM`) are reused from the original module.
Sequential composition, maps of the input and the conditional machine are those of BcoDim/Lib/Bandit/Field/PotC.lean and
BcoDim/Field/Count/Cond.lean.
-/

open MeasureTheory ProbabilityTheory

open BcoDim.Lib.Bandit

namespace BcoDim.Count

open BcoDim BcoDim.Lib.Bandit.Machine

variable {X ι β γ : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace β] [MeasurableSpace γ]

variable {b : X → ENNReal}

/-- The potential bound against the random oracle `O`: from every input, the expected bill plus the mean potential of
the output is at most the potential of the input. The potentials need not be measurable. -/
def PotLeF (M : Machine X ι β) (O : ROracle X) (b : X → ENNReal) (Ψ : ι → ENNReal) (Ψ' : β → ENNReal) : Prop :=
  ∀ i, M.ecostF O b i + ∫⁻ y, Ψ' y ∂(M.olawF O i) ≤ Ψ i

/-- Sequential composition against `O`, with potentials that need not be measurable: the second machine sees the same
oracle at every round, so its bound for `O` is the one the composite needs. -/
theorem PotLeF.bind (hb : Measurable b) {M₁ : Machine X ι β} {M₂ : Machine X (ι × β) γ}
    {Ψ : ι → ENNReal} {Ψm : ι × β → ENNReal} {Ψ' : γ → ENNReal} {O : ROracle X}
    (h₁ : ∀ i, M₁.ecostF O b i + ∫⁻ y, Ψm (i, y) ∂(M₁.olawF O i) ≤ Ψ i)
    (h₂ : PotLeF M₂ O b Ψm Ψ') : PotLeF (Machine.bind M₁ M₂) O b Ψ Ψ' := by
  intro i
  exact (ecostF_add_lintegral_bind_le hb M₁ M₂ i (Ψm := fun y => Ψm (i, y)) (fun y => h₂ (i, y))).trans (h₁ i)

/-- Sequential composition against `O`, the second machine reading the output of the first only. -/
theorem PotLeF.andThen (hb : Measurable b) {M₁ : Machine X ι β} {M₂ : Machine X β γ}
    {Ψ : ι → ENNReal} {Ψm : β → ENNReal} {Ψ' : γ → ENNReal} {O : ROracle X}
    (h₁ : PotLeF M₁ O b Ψ Ψm) (h₂ : PotLeF M₂ O b Ψm Ψ') :
    PotLeF (Machine.andThen M₁ M₂) O b Ψ Ψ' := by
  intro i
  exact (ecostF_add_lintegral_andThen_le hb M₁ M₂ i (fun y => h₂ y)).trans (h₁ i)

/-- A map of the input, against `O`. -/
lemma PotLeF.comap {ι' : Type} [MeasurableSpace ι'] {M : Machine X ι β} {h : ι' → ι} (hh : Measurable h)
    {Ψ : ι → ENNReal} {Ψ' : β → ENNReal} {O : ROracle X} (hM : PotLeF M O b Ψ Ψ') :
    PotLeF (M.comap h hh) O b (Ψ ∘ h) Ψ' := by
  intro i
  simp only [ecostF_comap, olawF_comap, Function.comp_apply]
  exact hM (h i)

/-- A machine that halts at once, against `O`. -/
lemma potLeF_pure [Inhabited X] {g : ι → β} (hg : Measurable g) {Ψ : ι → ENNReal} {Ψ' : β → ENNReal} {O : ROracle X}
    (h : ∀ i, Ψ' (g i) ≤ Ψ i) : PotLeF (Machine.pure (X := X) g hg) O b Ψ Ψ' := by
  intro i
  rw [ecostF_pure, olawF_pure, zero_add]
  exact (lintegral_dirac_le _ _).trans (h i)

/-- A potential that `M` does not increase against `O` is not increased by its iterates. -/
theorem PotLeF.iterM [Inhabited X] (hb : Measurable b) {M : Machine X β β} {Ψ : β → ENNReal} {O : ROracle X}
    (h : PotLeF M O b Ψ Ψ) : ∀ n, PotLeF (BcoDim.Count.iterM M n) O b Ψ Ψ
  | 0 => potLeF_pure measurable_id fun _ => le_rfl
  | n + 1 => PotLeF.andThen hb h (PotLeF.iterM hb h n)

/-- Potentials indexed by the number of runs left, against `O`. -/
theorem PotLeF.iterM_idx [Inhabited X] (hb : Measurable b) {M : Machine X β β}
    {Ψ : ℕ → β → ENNReal} {O : ROracle X} (h : ∀ s, PotLeF M O b (Ψ (s + 1)) (Ψ s)) :
    ∀ n, PotLeF (BcoDim.Count.iterM M n) O b (Ψ n) (Ψ 0)
  | 0 => potLeF_pure measurable_id fun _ => le_rfl
  | n + 1 => PotLeF.andThen hb (h n) (PotLeF.iterM_idx hb h n)

/-- A conditional machine against `O`. -/
lemma PotLeF.condM (hb : Measurable b) {A : Set ι} (hA : MeasurableSet A)
    {M₁ M₂ : Machine X ι β} {Ψ : ι → ENNReal} {Ψ' : β → ENNReal} {O : ROracle X}
    (h₁ : ∀ i ∈ A, M₁.ecostF O b i + ∫⁻ y, Ψ' y ∂(M₁.olawF O i) ≤ Ψ i)
    (h₂ : ∀ i ∉ A, M₂.ecostF O b i + ∫⁻ y, Ψ' y ∂(M₂.olawF O i) ≤ Ψ i) :
    PotLeF (BcoDim.Count.condM M₁ M₂ hA) O b Ψ Ψ' := by
  intro i
  by_cases hi : i ∈ A
  · rw [ecostF_condM_of_mem M₁ M₂ hA hb O hi, olawF_condM_of_mem M₁ M₂ hA O hi]
    exact h₁ i hi
  · rw [ecostF_condM_of_not_mem M₁ M₂ hA hb O hi, olawF_condM_of_not_mem M₁ M₂ hA O hi]
    exact h₂ i hi

/-- A conditional machine against `O`, with the bound of each branch asked only on its own inputs. -/
lemma PotLeF.condM' (hb : Measurable b) {A : Set ι} (hA : MeasurableSet A)
    {M₁ M₂ : Machine X ι β} {Ψ : ι → ENNReal} {Ψ' : β → ENNReal} {O : ROracle X}
    (h₁ : PotLeF M₁ O b (potOn A Ψ) Ψ') (h₂ : PotLeF M₂ O b (potOn Aᶜ Ψ) Ψ') :
    PotLeF (BcoDim.Count.condM M₁ M₂ hA) O b Ψ Ψ' :=
  PotLeF.condM hb hA (fun i hi => by have := h₁ i; rwa [potOn, ite_eq_left hi] at this)
    (fun i hi => by have := h₂ i; rwa [potOn, ite_eq_left (Set.mem_compl hi)] at this)

/-- A machine of bill `0` keeps a potential in mean against `O` when it does so from every input. -/
lemma potLeF_zero_bill {M : Machine X ι β} {Ψ : ι → ENNReal} {Ψ' : β → ENNReal} {O : ROracle X}
    (h : ∀ i, ∫⁻ y, Ψ' y ∂(M.olawF O i) ≤ Ψ i) : PotLeF M O (fun _ => 0) Ψ Ψ' :=
  fun i => by
    rw [show M.ecostF O (fun _ => 0) i = 0 by simp [ecostF, costF_zero_bill], zero_add]
    exact h i

end BcoDim.Count
