/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Cond
public import BcoDim.Lib.Bandit.Chain
public import BcoDim.Lib.Bandit.N3.Play

@[expose] public section

/-!
# Potentials through composed machines

`PotLe M ℓ b Ψ Ψ'`: from every input `i`, the expected bill of `M` plus the mean of `Ψ'` at its output is at most
`Ψ i`. It passes through sequential composition (`PotLe.bind`, `PotLe.andThen`), iteration (`PotLe.iterM`),
conditionals (`PotLe.condM`), maps of the input (`PotLe.comap`) and machines that halt at once. The
potentials need not be measurable: a mean of a function that is not measurable is a lower Lebesgue integral, and every
step bounds it from above; so a potential may be the indicator of an
event that is not known to be measurable, and its mean is then at most the outer measure of the event
(`lintegral_indicator_one_le`). With the bill `0` and the indicator of a bad set, a potential is a union bound over
the calls of a run; with the bill of the plays, it bounds their expected price.
-/

open MeasureTheory ProbabilityTheory

open BcoDim.Lib.Bandit

namespace BcoDim.Count

open BcoDim BcoDim.Lib.Bandit.Machine

section Lintegral

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

lemma lintegral_dirac_le (a : α) (f : α → ENNReal) : ∫⁻ y, f y ∂(Measure.dirac a) ≤ f a := by
  obtain ⟨h, hm, hle, heq⟩ := exists_measurable_le_lintegral_eq (Measure.dirac a) f
  rw [heq, lintegral_dirac' a hm]
  exact hle a

/-- The mean of the indicator of any set is at most its outer measure. -/
lemma lintegral_indicator_one_le (μ : Measure α) (A : Set α) : ∫⁻ x, A.indicator 1 x ∂μ ≤ μ A := by
  calc ∫⁻ x, A.indicator 1 x ∂μ ≤ ∫⁻ x, (toMeasurable μ A).indicator 1 x ∂μ :=
        lintegral_mono (Set.indicator_le_indicator_of_subset (subset_toMeasurable μ A) (fun _ => zero_le))
    _ = μ A := by rw [lintegral_indicator_one (measurableSet_toMeasurable μ A), measure_toMeasurable]

end Lintegral

variable {X ι β γ : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace β] [MeasurableSpace γ]

variable {ℓ : X → ℝ} {b : X → ENNReal}

/-- `n` runs of `M` in sequence, each from the output of the one before. -/
noncomputable def iterM [Inhabited X] (M : Machine X β β) : ℕ → Machine X β β
  | 0 => Machine.pure id measurable_id
  | n + 1 => Machine.andThen M (iterM M n)

open Classical in
/-- The potential `Ψ` on `A`, and `⊤` off `A`: a bound asked only from the inputs in `A`. -/
noncomputable def potOn (A : Set ι) (Ψ : ι → ENNReal) (i : ι) : ENNReal := if i ∈ A then Ψ i else ⊤

omit [MeasurableSpace ι] in
lemma le_potOn {A : Set ι} {Ψ : ι → ENNReal} {x : ENNReal} {i : ι} (h : i ∈ A → x ≤ Ψ i) : x ≤ potOn A Ψ i := by
  unfold potOn
  split_ifs with hi
  · exact h hi
  · exact le_top

/-- The mean of a function at most `1`, and at most `B` off a set `A` of outer measure at most `p`, is at most
`min 1 (p + B)`. The function need not be measurable. -/
lemma lintegral_le_min {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ENNReal}
    {A : Set α} {p B : ENNReal} (hf1 : ∀ x, f x ≤ 1) (hfA : ∀ x, x ∉ A → f x ≤ B) (hA : μ A ≤ p) :
    ∫⁻ x, f x ∂μ ≤ min 1 (p + B) := by
  refine le_min ?_ ?_
  · calc ∫⁻ x, f x ∂μ ≤ ∫⁻ _, 1 ∂μ := lintegral_mono hf1
      _ = 1 := by rw [lintegral_const, measure_univ, one_mul]
  · calc ∫⁻ x, f x ∂μ ≤ ∫⁻ x, (A.indicator 1 x + B) ∂μ := lintegral_mono fun x => by
          by_cases hx : x ∈ A
          · rw [Set.indicator_of_mem hx, Pi.one_apply]; exact (hf1 x).trans le_self_add
          · exact (hfA x hx).trans le_add_self
      _ = ∫⁻ x, A.indicator 1 x ∂μ + B := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ p + B := add_le_add ((lintegral_indicator_one_le μ A).trans hA) le_rfl

/-! ### Under the class N3 -/

/-- The shifts of `N`: the noise sequences that a machine run after another sees. -/
def shiftOrbit (N : NoiseSeq) : Set NoiseSeq := Set.range fun t : ℕ => shiftN^[t] N

lemma shiftClosed_shiftOrbit (N : NoiseSeq) : ShiftClosed (shiftOrbit N) := by
  rintro _ ⟨t, rfl⟩
  exact ⟨t + 1, Function.iterate_succ_apply' shiftN t N⟩

lemma mem_shiftOrbit_self (N : NoiseSeq) : N ∈ shiftOrbit N := ⟨0, rfl⟩

lemma shiftOrbit_subset {C : Set NoiseSeq} (hC : ShiftClosed C) {N : NoiseSeq} (hN : N ∈ C) :
    shiftOrbit N ⊆ C := by
  rintro _ ⟨t, rfl⟩
  induction t with
  | zero => exact hN
  | succ t ih => show shiftN^[t + 1] N ∈ C; rw [Function.iterate_succ_apply']; exact hC _ ih

/-- The potential bound under every noise sequence of the class N3: from every input, under every
`N ∈ noiseN3`, the expected bill plus the mean potential of the output is at most the potential of the input.
The potentials need not be measurable. -/
def PotLeN (M : Machine X ι β) (ℓ : X → ℝ) (b : X → ENNReal) (Ψ : ι → ENNReal) (Ψ' : β → ENNReal) : Prop :=
  ∀ N ∈ noiseN3, ∀ i, M.ecostN N ℓ b i + ∫⁻ y, Ψ' y ∂(M.olawN N ℓ i) ≤ Ψ i

/-- Sequential composition under the class N3, with potentials that need not be measurable: the second machine
sees one of the countably many shifts of `N`, so the supremum of its bills over them is measurable. -/
theorem PotLeN.bind (hℓ : Measurable ℓ) (hb : Measurable b) {M₁ : Machine X ι β} {M₂ : Machine X (ι × β) γ}
    {Ψ : ι → ENNReal} {Ψm : ι × β → ENNReal} {Ψ' : γ → ENNReal}
    (h₁ : ∀ N ∈ noiseN3, ∀ i, M₁.ecostN N ℓ b i + ∫⁻ y, Ψm (i, y) ∂(M₁.olawN N ℓ i) ≤ Ψ i)
    (h₂ : PotLeN M₂ ℓ b Ψm Ψ') : PotLeN (Machine.bind M₁ M₂) ℓ b Ψ Ψ' := by
  intro N hN i
  obtain ⟨h, hm, hle, heq⟩ := exists_measurable_le_lintegral_eq ((Machine.bind M₁ M₂).olawN N ℓ i) Ψ'
  have hpay : ∀ (N' : NoiseSeq) (y : β), M₂.payN N' ℓ b h (i, y) =
      M₂.ecostN N' ℓ b (i, y) + ∫⁻ y', h y' ∂(M₂.olawN N' ℓ (i, y)) := fun N' y => payN_eq hℓ hb hm _
  set u : β → ENNReal := fun y => ⨆ t : ℕ, M₂.payN (shiftN^[t] N) ℓ b h (i, y) with hu_def
  have hu : Measurable u := by
    refine Measurable.iSup fun t => ?_
    simp_rw [hpay]
    exact ((M₂.measurable_ecostN hℓ hb).comp measurable_prodMk_left).add
      ((M₂.measurable_lintegral_olawN hℓ hm).comp measurable_prodMk_left)
  have hbind := payN_bind_rel M₁ M₂ intRel_le (shiftClosed_shiftOrbit N) hℓ hb hm i hu
    (fun N' hN' y => by
      obtain ⟨t, rfl⟩ := hN'
      exact le_iSup (fun t => M₂.payN (shiftN^[t] N) ℓ b h (i, y)) t) (mem_shiftOrbit_self N)
  rw [heq, ← payN_eq hℓ hb hm]
  refine hbind.trans ?_
  rw [payN_eq hℓ hb hu]
  refine le_trans (add_le_add le_rfl (lintegral_mono fun y => ?_)) (h₁ N hN i)
  refine iSup_le fun t => ?_
  rw [hpay]
  have hNt : shiftN^[t] N ∈ noiseN3 := shiftOrbit_subset shiftClosed_noiseN3 hN ⟨t, rfl⟩
  exact le_trans (add_le_add le_rfl (lintegral_mono hle)) (h₂ _ hNt (i, y))

/-- Sequential composition under the class N3, the second machine reading the output of the first only. -/
theorem PotLeN.andThen (hℓ : Measurable ℓ) (hb : Measurable b) {M₁ : Machine X ι β} {M₂ : Machine X β γ}
    {Ψ : ι → ENNReal} {Ψm : β → ENNReal} {Ψ' : γ → ENNReal} (h₁ : PotLeN M₁ ℓ b Ψ Ψm)
    (h₂ : PotLeN M₂ ℓ b Ψm Ψ') : PotLeN (Machine.andThen M₁ M₂) ℓ b Ψ Ψ' :=
  PotLeN.bind hℓ hb (Ψm := fun p => Ψm p.2) h₁ fun N hN p => by
    simp only [ecostN_comap, olawN_comap]
    exact h₂ N hN p.2

/-- A map of the input, under the class N3. -/
lemma PotLeN.comap {ι' : Type} [MeasurableSpace ι'] {M : Machine X ι β} {h : ι' → ι} (hh : Measurable h)
    {Ψ : ι → ENNReal} {Ψ' : β → ENNReal} (hM : PotLeN M ℓ b Ψ Ψ') : PotLeN (M.comap h hh) ℓ b (Ψ ∘ h) Ψ' := by
  intro N hN i
  simp only [ecostN_comap, olawN_comap, Function.comp_apply]
  exact hM N hN (h i)

/-- A machine that halts at once, under the class N3. -/
lemma potLeN_pure [Inhabited X] {g : ι → β} (hg : Measurable g) {Ψ : ι → ENNReal} {Ψ' : β → ENNReal}
    (h : ∀ i, Ψ' (g i) ≤ Ψ i) : PotLeN (Machine.pure (X := X) g hg) ℓ b Ψ Ψ' := by
  intro N _ i
  rw [ecostN_pure, olawN_pure, zero_add]
  exact (lintegral_dirac_le _ _).trans (h i)

/-- A potential that `M` does not increase under the class N3 is not increased by its iterates. -/
theorem PotLeN.iterM [Inhabited X] (hℓ : Measurable ℓ) (hb : Measurable b) {M : Machine X β β}
    {Ψ : β → ENNReal} (h : PotLeN M ℓ b Ψ Ψ) : ∀ n, PotLeN (Count.iterM M n) ℓ b Ψ Ψ
  | 0 => potLeN_pure measurable_id fun _ => le_rfl
  | n + 1 => PotLeN.andThen hℓ hb h (PotLeN.iterM hℓ hb h n)

/-- Potentials indexed by the number of runs left, under the class N3. -/
theorem PotLeN.iterM_idx [Inhabited X] (hℓ : Measurable ℓ) (hb : Measurable b) {M : Machine X β β}
    {Ψ : ℕ → β → ENNReal} (h : ∀ s, PotLeN M ℓ b (Ψ (s + 1)) (Ψ s)) :
    ∀ n, PotLeN (Count.iterM M n) ℓ b (Ψ n) (Ψ 0)
  | 0 => potLeN_pure measurable_id fun _ => le_rfl
  | n + 1 => PotLeN.andThen hℓ hb (h n) (PotLeN.iterM_idx hℓ hb h n)

/-- A conditional machine under the class N3. -/
lemma PotLeN.condM (hℓ : Measurable ℓ) (hb : Measurable b) {A : Set ι} (hA : MeasurableSet A)
    {M₁ M₂ : Machine X ι β} {Ψ : ι → ENNReal} {Ψ' : β → ENNReal}
    (h₁ : ∀ N ∈ noiseN3, ∀ i ∈ A, M₁.ecostN N ℓ b i + ∫⁻ y, Ψ' y ∂(M₁.olawN N ℓ i) ≤ Ψ i)
    (h₂ : ∀ N ∈ noiseN3, ∀ i ∉ A, M₂.ecostN N ℓ b i + ∫⁻ y, Ψ' y ∂(M₂.olawN N ℓ i) ≤ Ψ i) :
    PotLeN (Count.condM M₁ M₂ hA) ℓ b Ψ Ψ' := by
  intro N hN i
  by_cases hi : i ∈ A
  · rw [ecostN_condM_of_mem M₁ M₂ hA hℓ hb N hi, olawN_condM_of_mem M₁ M₂ hA hℓ N hi]
    exact h₁ N hN i hi
  · rw [ecostN_condM_of_not_mem M₁ M₂ hA hℓ hb N hi, olawN_condM_of_not_mem M₁ M₂ hA hℓ N hi]
    exact h₂ N hN i hi

/-- A conditional machine under the class N3, with the bound of each branch asked only on its own inputs. -/
lemma PotLeN.condM' (hℓ : Measurable ℓ) (hb : Measurable b) {A : Set ι} (hA : MeasurableSet A)
    {M₁ M₂ : Machine X ι β} {Ψ : ι → ENNReal} {Ψ' : β → ENNReal} (h₁ : PotLeN M₁ ℓ b (potOn A Ψ) Ψ')
    (h₂ : PotLeN M₂ ℓ b (potOn Aᶜ Ψ) Ψ') : PotLeN (Count.condM M₁ M₂ hA) ℓ b Ψ Ψ' :=
  PotLeN.condM hℓ hb hA (fun N hN i hi => by have := h₁ N hN i; rwa [potOn, ite_eq_left hi] at this)
    (fun N hN i hi => by have := h₂ N hN i; rwa [potOn, ite_eq_left (Set.mem_compl hi)] at this)

/-- A machine of bill `0` keeps a potential in mean under the class N3 when it does so from every input. -/
lemma potLeN_zero_bill {M : Machine X ι β} {Ψ : ι → ENNReal} {Ψ' : β → ENNReal}
    (h : ∀ N ∈ noiseN3, ∀ i, ∫⁻ y, Ψ' y ∂(M.olawN N ℓ i) ≤ Ψ i) : PotLeN M ℓ (fun _ => 0) Ψ Ψ' :=
  fun N hN i => by
    rw [show M.ecostN N ℓ (fun _ => 0) i = 0 by simp [ecostN, cost_eq_costN, costN_zero_bill], zero_add]
    exact h N hN i

end BcoDim.Count
