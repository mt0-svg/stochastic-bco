/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.N3.Calculus
public import BcoDim.Lib.Bandit.N3.Play

/-!
# Potentials through composed machines, under a class of noise laws closed under the shift

The bill of a machine plus the mean of a potential at its output, through `bind`, `andThen`, a call of a machine
followed by a deterministic update (`queryStep`) and a sequence of machines run one after the other (`seqM`), under
every noise sequence of a class `C` closed under the shift. The potentials need not be measurable: the lower integral of
a function that is not measurable is the integral of a measurable minorant (`exists_measurable_le_lintegral_eq`), and
the second machine of a composite sees one of the countably many shifts of `N`, so the supremum of its bills over them
is measurable. This is the argument of `PotLeN.bind` in BcoDim/Count/Pot.lean (written there for the class N3), stated
for every class closed under the shift and for one noise sequence at a time.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace BcoDim.Lib.Bandit

/-- The shifts of a noise sequence. -/
def shiftOrbitN (N : NoiseSeq) : Set NoiseSeq := Set.range fun t : ℕ => shiftN^[t] N

lemma shiftClosed_shiftOrbitN (N : NoiseSeq) : ShiftClosed (shiftOrbitN N) := by
  rintro _ ⟨t, rfl⟩
  exact ⟨t + 1, Function.iterate_succ_apply' shiftN t N⟩

lemma mem_shiftOrbitN_self (N : NoiseSeq) : N ∈ shiftOrbitN N := ⟨0, rfl⟩

lemma shiftOrbitN_subset {C : Set NoiseSeq} (hC : ShiftClosed C) {N : NoiseSeq} (hN : N ∈ C) :
    shiftOrbitN N ⊆ C := by
  rintro _ ⟨t, rfl⟩
  induction t with
  | zero => exact hN
  | succ t ih => show shiftN^[t + 1] N ∈ C; rw [Function.iterate_succ_apply']; exact hC _ ih

namespace Machine

variable {X ι β γ : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace β] [MeasurableSpace γ]
  {ℓ : X → ℝ} {b : X → ℝ≥0∞} {C : Set NoiseSeq}

/-- The bill plus the mean potential of a composite, from the input `i` under `N ∈ C`, is at most the bill of the first
machine plus the mean of `Ψm`, when the second machine from `(i, y)` has bill plus mean potential at most `Ψm y` under
every `N' ∈ C`. The potentials need not be measurable. -/
theorem ecostN_add_lintegral_bind_le (hC : ShiftClosed C) (hℓ : Measurable ℓ) (hb : Measurable b)
    (M₁ : Machine X ι β) (M₂ : Machine X (ι × β) γ) {Ψm : β → ℝ≥0∞} {Ψ' : γ → ℝ≥0∞} (i : ι)
    (h₂ : ∀ N' ∈ C, ∀ y, M₂.ecostN N' ℓ b (i, y) + ∫⁻ y', Ψ' y' ∂(M₂.olawN N' ℓ (i, y)) ≤ Ψm y)
    {N : NoiseSeq} (hN : N ∈ C) :
    (bind M₁ M₂).ecostN N ℓ b i + ∫⁻ y, Ψ' y ∂((bind M₁ M₂).olawN N ℓ i) ≤
      M₁.ecostN N ℓ b i + ∫⁻ y, Ψm y ∂(M₁.olawN N ℓ i) := by
  obtain ⟨h, hm, hle, heq⟩ := exists_measurable_le_lintegral_eq ((bind M₁ M₂).olawN N ℓ i) Ψ'
  have hpay : ∀ (N' : NoiseSeq) (y : β), M₂.payN N' ℓ b h (i, y) =
      M₂.ecostN N' ℓ b (i, y) + ∫⁻ y', h y' ∂(M₂.olawN N' ℓ (i, y)) := fun N' y => payN_eq hℓ hb hm _
  set u : β → ℝ≥0∞ := fun y => ⨆ t : ℕ, M₂.payN (shiftN^[t] N) ℓ b h (i, y) with hu_def
  have hu : Measurable u := by
    refine Measurable.iSup fun t => ?_
    simp_rw [hpay]
    exact ((M₂.measurable_ecostN hℓ hb).comp measurable_prodMk_left).add
      ((M₂.measurable_lintegral_olawN hℓ hm).comp measurable_prodMk_left)
  have hbind := payN_bind_rel M₁ M₂ intRel_le (shiftClosed_shiftOrbitN N) hℓ hb hm i hu
    (fun N' hN' y => by
      obtain ⟨t, rfl⟩ := hN'
      exact le_iSup (fun t => M₂.payN (shiftN^[t] N) ℓ b h (i, y)) t) (mem_shiftOrbitN_self N)
  rw [heq, ← payN_eq hℓ hb hm]
  refine hbind.trans ?_
  rw [payN_eq hℓ hb hu]
  refine add_le_add le_rfl (lintegral_mono fun y => ?_)
  refine iSup_le fun t => ?_
  rw [hpay]
  have hNt : shiftN^[t] N ∈ C := shiftOrbitN_subset hC hN ⟨t, rfl⟩
  exact le_trans (add_le_add le_rfl (lintegral_mono hle)) (h₂ _ hNt y)

/-- `ecostN_add_lintegral_bind_le` for a second machine that reads the output of the first only. -/
theorem ecostN_add_lintegral_andThen_le (hC : ShiftClosed C) (hℓ : Measurable ℓ) (hb : Measurable b)
    (M₁ : Machine X ι β) (M₂ : Machine X β γ) {Ψm : β → ℝ≥0∞} {Ψ' : γ → ℝ≥0∞} (i : ι)
    (h₂ : ∀ N' ∈ C, ∀ y, M₂.ecostN N' ℓ b y + ∫⁻ y', Ψ' y' ∂(M₂.olawN N' ℓ y) ≤ Ψm y)
    {N : NoiseSeq} (hN : N ∈ C) :
    (andThen M₁ M₂).ecostN N ℓ b i + ∫⁻ y, Ψ' y ∂((andThen M₁ M₂).olawN N ℓ i) ≤
      M₁.ecostN N ℓ b i + ∫⁻ y, Ψm y ∂(M₁.olawN N ℓ i) :=
  ecostN_add_lintegral_bind_le hC hℓ hb M₁ (M₂.comap Prod.snd measurable_snd) i
    (fun N' hN' y => by simp only [ecostN_comap, olawN_comap]; exact h₂ N' hN' y) hN

section Query

variable [Inhabited X] {κ Y : Type} [MeasurableSpace κ] [MeasurableSpace Y]

/-- One call of the machine `Or` at the query `q y`, then the deterministic update `u (y, answer)`. -/
noncomputable def queryStep (Or : Machine X κ β) {q : Y → κ} (hq : Measurable q) {u : Y × β → Y}
    (hu : Measurable u) : Machine X Y Y :=
  bind (Or.comap q hq) (pure u hu)

lemma queryStep_bound (Or : Machine X κ β) {q : Y → κ} (hq : Measurable q) {u : Y × β → Y}
    (hu : Measurable u) : (queryStep Or hq hu).bound = Or.bound := by
  simp [queryStep, bind, comap, pure]

/-- The bill plus the mean potential after a query step: the bill of the call plus the mean of the potential at the
update, over the law of the answer. -/
theorem ecostN_add_lintegral_queryStep_le (hℓ : Measurable ℓ) (hb : Measurable b) (Or : Machine X κ β)
    {q : Y → κ} (hq : Measurable q) {u : Y × β → Y} (hu : Measurable u) {Ψ' : Y → ℝ≥0∞} (N : NoiseSeq) (y : Y) :
    (queryStep Or hq hu).ecostN N ℓ b y + ∫⁻ y', Ψ' y' ∂((queryStep Or hq hu).olawN N ℓ y) ≤
      Or.ecostN N ℓ b (q y) + ∫⁻ a, Ψ' (u (y, a)) ∂(Or.olawN N ℓ (q y)) := by
  have h := ecostN_add_lintegral_bind_le shiftClosed_univ hℓ hb (Or.comap q hq) (pure u hu) (Ψm := fun a => Ψ' (u (y, a)))
    (Ψ' := Ψ') y (fun N' _ a => by
      rw [ecostN_pure, olawN_pure, zero_add]
      obtain ⟨f, hf, hfle, hfeq⟩ := exists_measurable_le_lintegral_eq (Measure.dirac (u (y, a))) Ψ'
      rw [hfeq, lintegral_dirac' _ hf]
      exact hfle _) (Set.mem_univ N)
  simp only [ecostN_comap, olawN_comap] at h
  exact h

end Query

section Seq

variable [Inhabited X] {Y : Type} [MeasurableSpace Y]

/-- The machines `R 0, ..., R (m - 1)` run one after the other, each from the output of the one before. -/
noncomputable def seqM (R : ℕ → Machine X Y Y) : ℕ → Machine X Y Y
  | 0 => pure id measurable_id
  | m + 1 => andThen (seqM R m) (R m)

lemma seqM_bound (R : ℕ → Machine X Y Y) : ∀ m, (seqM R m).bound = ∑ j ∈ Finset.range m, (R j).bound
  | 0 => rfl
  | m + 1 => by
    rw [Finset.sum_range_succ, ← seqM_bound R m]
    rfl

/-- Potentials through a stretch `a, ..., a + n - 1` of the sequence: if the run `j` takes the potential `Ψ (j + 1)`
in mean, its bill included, below `Ψ j` from every state under every `N' ∈ C`, then the bill plus mean potential after
`a + n` runs is at most the bill plus mean potential after `a` runs. -/
theorem seqM_pot_le (hC : ShiftClosed C) (hℓ : Measurable ℓ) (hb : Measurable b) (R : ℕ → Machine X Y Y)
    {Ψ : ℕ → Y → ℝ≥0∞} (a : ℕ) {N : NoiseSeq} (hN : N ∈ C) (y0 : Y) :
    ∀ n, (∀ j, a ≤ j → j < a + n → ∀ N' ∈ C, ∀ y,
        (R j).ecostN N' ℓ b y + ∫⁻ y', Ψ (j + 1) y' ∂((R j).olawN N' ℓ y) ≤ Ψ j y) →
      (seqM R (a + n)).ecostN N ℓ b y0 + ∫⁻ y, Ψ (a + n) y ∂((seqM R (a + n)).olawN N ℓ y0) ≤
        (seqM R a).ecostN N ℓ b y0 + ∫⁻ y, Ψ a y ∂((seqM R a).olawN N ℓ y0)
  | 0, _ => le_rfl
  | n + 1, h => by
    have hstep := ecostN_add_lintegral_andThen_le hC hℓ hb (seqM R (a + n)) (R (a + n)) (Ψm := Ψ (a + n))
      (Ψ' := Ψ (a + n + 1)) y0 (h (a + n) (by omega) (by omega)) hN
    exact hstep.trans (seqM_pot_le hC hℓ hb R a hN y0 n fun j h1 h2 => h j h1 (by omega))

end Seq

end Machine

end BcoDim.Lib.Bandit
