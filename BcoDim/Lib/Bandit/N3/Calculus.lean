/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.N3.Play
public import BcoDim.Lib.Bandit.FixedRead
public import BcoDim.Lib.Bandit.Calculus

@[expose] public section

/-!
# The calculus of composed machines under a noise sequence

Calculus.lean, Chain.lean and FixedRead.lean under the noise laws `N`, for a class `C` of noise sequences closed under
the shift (such as N3). The combinators `andThen`, `iter`, `chain`, `fixedRead` are those of the Gaussian calculus;
only their semantics change.

* `andThen M₁ M₂`: bounds through those of `M₂` uniform over `C` (`ecostN_andThen_le`, `lintegral_olawN_andThen_le`,
  `olawN_andThen_apply_le`, their `_ge` forms, `elvalN_andThen_le`, `payN_andThen_rel`).
* A deterministic first or last step: equalities under every `N` (`ecostN_pure_andThen`, `olawN_pure_andThen`,
  `ecostN_andThen_pure`, `olawN_andThen_pure`).
* `ecostN_iter_le`: `m` runs of `R` from a measurable set `V` that every run keeps almost surely under every
  `N' ∈ C`, each costing at most `K` from it, cost at most `m K`. `iter_potentialN`: the potential bookkeeping of
  FixedRead.lean, with the one-run bound uniform over `C`.
* `elvalN_chain_le`: the accounting of a chain of stages, with measurable success sets.
* `fixedRead_ecostN`, `lintegral_olawN_fixedRead`: a fixed schedule of reads, its history under `noiseOf N`.
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib.Bandit

lemma shiftClosed_univ : ShiftClosed (Set.univ : Set NoiseSeq) := fun _ _ => trivial

namespace Machine

variable {X : Type} [MeasurableSpace X]

section Comap

variable {ι ι' α : Type} [MeasurableSpace ι] [MeasurableSpace ι'] [MeasurableSpace α] (M : Machine X ι α)
  {h : ι' → ι} (hh : Measurable h) {N : NoiseSeq} {ℓ : X → ℝ} {b : X → ENNReal}

@[simp] lemma valN_comap (F : M.S → ENNReal) (k : ℕ) (s : M.S) :
    (M.comap h hh).valN N ℓ b F k s = M.valN N ℓ b F k s := by
  simp only [valN, costN, traj_comap]

@[simp] lemma payN_comap (G : α → ENNReal) (i : ι') : (M.comap h hh).payN N ℓ b G i = M.payN N ℓ b G (h i) := by
  simp only [payN, valN_comap]

end Comap

section AndThen

variable {ι β α : Type} [MeasurableSpace ι] [MeasurableSpace β] [MeasurableSpace α]
  (M₁ : Machine X ι β) (M₂ : Machine X β α) {N : NoiseSeq} {ℓ : X → ℝ} {b : X → ENNReal} {C : Set NoiseSeq}

theorem payN_andThen_rel {R : ENNReal → ENNReal → Prop} (hR : IntRel R) (hC : ShiftClosed C)
    (hℓ : Measurable ℓ) (hb : Measurable b) {G : α → ENNReal} (hG : Measurable G) (i : ι) {g : β → ENNReal}
    (hg : Measurable g) (h2 : ∀ N' ∈ C, ∀ y, R (M₂.payN N' ℓ b G y) (g y)) (hN : N ∈ C) :
    R ((andThen M₁ M₂).payN N ℓ b G i) (M₁.payN N ℓ b g i) :=
  payN_bind_rel M₁ (M₂.comap Prod.snd measurable_snd) hR hC hℓ hb hG i hg
    (fun N' hN' y => by rw [payN_comap]; exact h2 N' hN' y) hN

theorem ecostN_andThen_le (hC : ShiftClosed C) (hℓ : Measurable ℓ) (hb : Measurable b) (i : ι) {g : β → ENNReal}
    (hg : Measurable g) (h2 : ∀ N' ∈ C, ∀ y, M₂.ecostN N' ℓ b y ≤ g y) (hN : N ∈ C) :
    (andThen M₁ M₂).ecostN N ℓ b i ≤ M₁.ecostN N ℓ b i + ∫⁻ y, g y ∂(M₁.olawN N ℓ i) :=
  ecostN_bind_le M₁ (M₂.comap Prod.snd measurable_snd) hC hℓ hb i hg
    (fun N' hN' y => by rw [ecostN_comap]; exact h2 N' hN' y) hN

theorem ecostN_andThen_ge (hC : ShiftClosed C) (hℓ : Measurable ℓ) (hb : Measurable b) (i : ι) {g : β → ENNReal}
    (hg : Measurable g) (h2 : ∀ N' ∈ C, ∀ y, g y ≤ M₂.ecostN N' ℓ b y) (hN : N ∈ C) :
    M₁.ecostN N ℓ b i + ∫⁻ y, g y ∂(M₁.olawN N ℓ i) ≤ (andThen M₁ M₂).ecostN N ℓ b i :=
  ecostN_bind_ge M₁ (M₂.comap Prod.snd measurable_snd) hC hℓ hb i hg
    (fun N' hN' y => by rw [ecostN_comap]; exact h2 N' hN' y) hN

theorem lintegral_olawN_andThen_le (hC : ShiftClosed C) (hℓ : Measurable ℓ) (i : ι) {G : α → ENNReal}
    (hG : Measurable G) {g : β → ENNReal} (hg : Measurable g)
    (h2 : ∀ N' ∈ C, ∀ y, ∫⁻ y', G y' ∂(M₂.olawN N' ℓ y) ≤ g y) (hN : N ∈ C) :
    ∫⁻ y, G y ∂((andThen M₁ M₂).olawN N ℓ i) ≤ ∫⁻ y, g y ∂(M₁.olawN N ℓ i) :=
  lintegral_olawN_bind_le M₁ (M₂.comap Prod.snd measurable_snd) hC hℓ i hG hg
    (fun N' hN' y => by rw [olawN_comap]; exact h2 N' hN' y) hN

theorem olawN_andThen_apply_le (hC : ShiftClosed C) (hℓ : Measurable ℓ) (i : ι) {A : Set α}
    (hA : MeasurableSet A) {g : β → ENNReal} (hg : Measurable g) (h2 : ∀ N' ∈ C, ∀ y, M₂.olawN N' ℓ y A ≤ g y)
    (hN : N ∈ C) : (andThen M₁ M₂).olawN N ℓ i A ≤ ∫⁻ y, g y ∂(M₁.olawN N ℓ i) :=
  olawN_bind_apply_le M₁ (M₂.comap Prod.snd measurable_snd) hC hℓ i hA hg
    (fun N' hN' y => by rw [olawN_comap]; exact h2 N' hN' y) hN

theorem olawN_andThen_apply_ge (hC : ShiftClosed C) (hℓ : Measurable ℓ) (i : ι) {A : Set α}
    (hA : MeasurableSet A) {g : β → ENNReal} (hg : Measurable g) (h2 : ∀ N' ∈ C, ∀ y, g y ≤ M₂.olawN N' ℓ y A)
    (hN : N ∈ C) : ∫⁻ y, g y ∂(M₁.olawN N ℓ i) ≤ (andThen M₁ M₂).olawN N ℓ i A :=
  olawN_bind_apply_ge M₁ (M₂.comap Prod.snd measurable_snd) hC hℓ i hA hg
    (fun N' hN' y => by rw [olawN_comap]; exact h2 N' hN' y) hN

end AndThen

theorem elvalN_andThen_le {ι β : Type} [MeasurableSpace ι] [MeasurableSpace β] (M₁ : Machine X ι β)
    (M₂ : Machine X β X) {N : NoiseSeq} {ℓ : X → ℝ} {b : X → ENNReal} {C : Set NoiseSeq} (hC : ShiftClosed C)
    (hℓ : Measurable ℓ) (hb : Measurable b) (k : ℕ) (i : ι) {g : β → ENNReal} (hg : Measurable g)
    (h2 : ∀ N' ∈ C, ∀ y, M₂.elvalN N' ℓ b k y ≤ g y) (hN : N ∈ C) :
    (andThen M₁ M₂).elvalN N ℓ b k i ≤ M₁.ecostN N ℓ b i + ∫⁻ y, g y ∂(M₁.olawN N ℓ i) :=
  elvalN_bind_le M₁ (M₂.comap Prod.snd measurable_snd) hC hℓ hb k i hg
    (fun N' hN' y => by rw [elvalN_comap]; exact h2 N' hN' y) hN

/-! ### Deterministic first and last steps -/

section PureSteps

variable {ι β α : Type} [MeasurableSpace ι] [MeasurableSpace β] [MeasurableSpace α] [Inhabited X]
  {N : NoiseSeq} {ℓ : X → ℝ} {b : X → ENNReal}

/-- A deterministic first step: the second machine runs from the start, under the same noise laws. -/
lemma payN_pure_andThen (hℓ : Measurable ℓ) (hb : Measurable b) {g : ι → β} (hg : Measurable g)
    (M : Machine X β α) {G : α → ENNReal} (hG : Measurable G) (i : ι) :
    (andThen (pure (X := X) g hg) M).payN N ℓ b G i = M.payN N ℓ b G (g i) := by
  have hF : Measurable (G ∘ (andThen (pure (X := X) g hg) M).out) :=
    hG.comp (andThen (pure (X := X) g hg) M).measurable_out
  have hmeas : Measurable fun ω : (andThen (pure (X := X) g hg) M).Ω =>
      (andThen (pure (X := X) g hg) M).valN N ℓ b (G ∘ (andThen (pure (X := X) g hg) M).out)
        (andThen (pure (X := X) g hg) M).bound ((andThen (pure (X := X) g hg) M).init i ω) :=
    (measurable_valN hℓ hb hF _).comp ((andThen (pure (X := X) g hg) M).measurable_init_left i)
  have h1 : ∀ ω₁ : (pure (X := X) g hg).Ω, ∫⁻ ω₂, (andThen (pure (X := X) g hg) M).valN N ℓ b
      (G ∘ (andThen (pure (X := X) g hg) M).out) (andThen (pure (X := X) g hg) M).bound
        ((andThen (pure (X := X) g hg) M).init i (ω₁, ω₂)) ∂(M.comap Prod.snd measurable_snd).μ =
      ∫⁻ ω, M.valN N ℓ b (G ∘ M.out) M.bound (M.init (g i) ω) ∂M.μ := fun ω₁ =>
    lintegral_congr fun ω₂ => (bind_valN_of_mem (pure (X := X) g hg) (M.comap Prod.snd measurable_snd) (N := N)
      (ℓ := ℓ) (b := b) (x := (i, i, ω₂)) (Set.mem_univ _) (Nat.le_add_left _ _)).trans (valN_comap M _ _ _ _)
  unfold payN
  change ∫⁻ ω, _ ∂((pure (X := X) g hg).μ.prod (M.comap Prod.snd measurable_snd).μ) = _
  rw [lintegral_prod _ hmeas.aemeasurable, lintegral_congr h1, lintegral_const, measure_univ, mul_one]

lemma ecostN_pure_andThen (hℓ : Measurable ℓ) (hb : Measurable b) {g : ι → β} (hg : Measurable g)
    (M : Machine X β α) (i : ι) : (andThen (pure (X := X) g hg) M).ecostN N ℓ b i = M.ecostN N ℓ b (g i) := by
  rw [← payN_zero_reward hℓ hb, ← payN_zero_reward hℓ hb, payN_pure_andThen hℓ hb hg M measurable_const]

lemma olawN_pure_andThen (hℓ : Measurable ℓ) {g : ι → β} (hg : Measurable g) (M : Machine X β α) (i : ι)
    {A : Set α} (hA : MeasurableSet A) :
    (andThen (pure (X := X) g hg) M).olawN N ℓ i A = M.olawN N ℓ (g i) A := by
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
    ← payN_zero_bill hℓ (measurable_one.indicator hA), ← payN_zero_bill hℓ (measurable_one.indicator hA),
    payN_pure_andThen hℓ measurable_const hg M (measurable_one.indicator hA)]

/-- A deterministic last step costs nothing. -/
lemma ecostN_andThen_pure (hℓ : Measurable ℓ) (hb : Measurable b) (M : Machine X ι β) {g : β → α}
    (hg : Measurable g) (i : ι) : (andThen M (pure (X := X) g hg)).ecostN N ℓ b i = M.ecostN N ℓ b i := by
  have h0 : ∀ N' ∈ (Set.univ : Set NoiseSeq), ∀ y, (pure (X := X) g hg).ecostN N' ℓ b y = 0 :=
    fun _ _ y => ecostN_pure hg y
  refine le_antisymm ?_ ?_
  · have h := ecostN_andThen_le M (pure (X := X) g hg) shiftClosed_univ hℓ hb i (g := fun _ => 0)
      measurable_const (fun N' hN' y => (h0 N' hN' y).le) (Set.mem_univ N)
    simpa using h
  · have h := ecostN_andThen_ge M (pure (X := X) g hg) shiftClosed_univ hℓ hb i (g := fun _ => 0)
      measurable_const (fun N' hN' y => (h0 N' hN' y).ge) (Set.mem_univ N)
    simpa using h

/-- A deterministic last step maps the output. -/
lemma olawN_andThen_pure (hℓ : Measurable ℓ) (M : Machine X ι β) {g : β → α} (hg : Measurable g) (i : ι)
    {A : Set α} (hA : MeasurableSet A) :
    (andThen M (pure (X := X) g hg)).olawN N ℓ i A = M.olawN N ℓ i (g ⁻¹' A) := by
  have h1 : ∀ N' ∈ (Set.univ : Set NoiseSeq), ∀ y,
      (pure (X := X) g hg).olawN N' ℓ y A = (g ⁻¹' A).indicator 1 y := by
    intro N' _ y
    rw [olawN_pure, Measure.dirac_apply' _ hA]
    by_cases hy : g y ∈ A
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ g ⁻¹' A from hy)]; rfl
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show y ∉ g ⁻¹' A from hy)]
  have hm : Measurable ((g ⁻¹' A).indicator (1 : β → ENNReal)) := measurable_one.indicator (hg hA)
  refine le_antisymm ?_ ?_
  · have h := olawN_andThen_apply_le M (pure (X := X) g hg) shiftClosed_univ hℓ i hA hm
      (fun N' hN' y => (h1 N' hN' y).le) (Set.mem_univ N)
    rwa [lintegral_indicator_one (hg hA)] at h
  · have h := olawN_andThen_apply_ge M (pure (X := X) g hg) shiftClosed_univ hℓ i hA hm
      (fun N' hN' y => (h1 N' hN' y).ge) (Set.mem_univ N)
    rwa [lintegral_indicator_one (hg hA)] at h

end PureSteps

/-! ### Iteration -/

section Iter

variable {Y : Type} [MeasurableSpace Y] [Inhabited X] {N : NoiseSeq} {ℓ : X → ℝ} {b : X → ENNReal}
  {C : Set NoiseSeq} (R : Machine X Y Y)

lemma olawN_iter_zero (y : Y) : (iter R 0).olawN N ℓ y = Measure.dirac y := olawN_pure _ y

lemma ecostN_iter_zero (y : Y) : (iter R 0).ecostN N ℓ b y = 0 := ecostN_pure _ y

/-- The bill of `m` runs from a measurable set that every run keeps almost surely under every `N' ∈ C`, each run
costing at most `K` from it under every `N' ∈ C`. -/
theorem ecostN_iter_le (hC : ShiftClosed C) (hℓ : Measurable ℓ) (hb : Measurable b) {V : Set Y}
    (hVm : MeasurableSet V) {K : ENNReal} (hK : ∀ N' ∈ C, ∀ y ∈ V, R.ecostN N' ℓ b y ≤ K)
    (hV : ∀ N' ∈ C, ∀ y ∈ V, R.olawN N' ℓ y Vᶜ = 0) :
    ∀ m, ∀ N ∈ C, ∀ y ∈ V, (iter R m).ecostN N ℓ b y ≤ m * K := by
  classical
  intro m
  induction m with
  | zero => intro N _ y _; rw [ecostN_iter_zero]; positivity
  | succ m ih =>
    intro N hN y hy
    have hg : Measurable fun y' : Y => if y' ∈ V then (m : ENNReal) * K else ⊤ :=
      Measurable.ite hVm measurable_const measurable_const
    have h2 : ∀ N' ∈ C, ∀ y', (iter R m).ecostN N' ℓ b y' ≤ if y' ∈ V then (m : ENNReal) * K else ⊤ := by
      intro N' hN' y'
      by_cases hy' : y' ∈ V
      · rw [ite_eq_left_iff.2 (fun h => absurd hy' h)]
        exact ih N' hN' y' hy'
      · rw [ite_eq_right_iff.2 (fun h => absurd h hy')]
        exact le_top
    have hae : ∀ᵐ y' ∂(R.olawN N ℓ y), y' ∈ V := by
      rw [ae_iff]; exact hV N hN y hy
    calc (iter R (m + 1)).ecostN N ℓ b y
        ≤ R.ecostN N ℓ b y + ∫⁻ y', (if y' ∈ V then (m : ENNReal) * K else ⊤) ∂(R.olawN N ℓ y) :=
          ecostN_andThen_le R (iter R m) hC hℓ hb y hg h2 hN
      _ ≤ K + ∫⁻ _, (m : ENNReal) * K ∂(R.olawN N ℓ y) := by
          refine add_le_add (hK N hN y hy) (lintegral_mono_ae (hae.mono fun y' hy' => ?_))
          rw [ite_eq_left_iff.2 (fun h => absurd hy' h)]
      _ = ((m + 1 : ℕ) : ENNReal) * K := by
          rw [lintegral_const, measure_univ, mul_one]
          push_cast
          ring

/-- A potential raised by at most `c` per run under every `N' ∈ C`, the bill of the run weighted by `a` included,
is raised by at most `m c` over `m` runs. -/
theorem iter_potentialN (hC : ShiftClosed C) (hℓ : Measurable ℓ) (hb : Measurable b) {Φ : Y → ENNReal}
    (hΦ : Measurable Φ) {a : ENNReal} (ha : a ≠ ⊤) (c : ENNReal)
    (h1 : ∀ N' ∈ C, ∀ y, a * R.ecostN N' ℓ b y + ∫⁻ y', Φ y' ∂(R.olawN N' ℓ y) ≤ Φ y + c) :
    ∀ m, ∀ N ∈ C, ∀ y, a * (iter R m).ecostN N ℓ b y + ∫⁻ y', Φ y' ∂((iter R m).olawN N ℓ y) ≤ Φ y + m * c := by
  have hab : Measurable fun x => a * b x := hb.const_mul a
  have hpay : ∀ {M : Machine X Y Y} (N' : NoiseSeq) {G : Y → ENNReal} (hG : Measurable G) (y : Y),
      M.payN N' ℓ (fun x => a * b x) G y = a * M.ecostN N' ℓ b y + ∫⁻ y', G y' ∂(M.olawN N' ℓ y) := by
    intro M N' G hG y
    rw [payN_eq hℓ hab hG, ecostN_const_mul_bill ha]
  intro m
  induction m with
  | zero =>
    intro N _ y
    rw [ecostN_iter_zero, olawN_iter_zero, lintegral_dirac' _ hΦ]
    simp
  | succ m ih =>
    intro N hN y
    have hg : Measurable fun y' => Φ y' + (m : ENNReal) * c := hΦ.add measurable_const
    have h := payN_andThen_rel R (iter R m) intRel_le hC hℓ hab hΦ y hg
      (fun N' hN' y' => by rw [hpay N' hΦ]; exact ih N' hN' y') hN
    rw [hpay N hΦ, hpay N hg] at h
    calc a * (iter R (m + 1)).ecostN N ℓ b y + ∫⁻ y', Φ y' ∂((iter R (m + 1)).olawN N ℓ y)
        ≤ a * R.ecostN N ℓ b y + ∫⁻ y', (Φ y' + (m : ENNReal) * c) ∂(R.olawN N ℓ y) := h
      _ = a * R.ecostN N ℓ b y + ∫⁻ y', Φ y' ∂(R.olawN N ℓ y) + m * c := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, add_assoc]
      _ ≤ Φ y + c + m * c := add_le_add (h1 N hN y) le_rfl
      _ = Φ y + ((m + 1 : ℕ) : ENNReal) * c := by push_cast; ring

end Iter

/-! ### A chain of stages -/

/-- The bill of the first `T` plays of a chain of stages, under bounds uniform over `C` and measurable success sets. -/
theorem elvalN_chain_le [Inhabited X] {ℓ : X → ℝ} {b : X → ENNReal} {C : Set NoiseSeq} (hC : ShiftClosed C)
    (hℓ : Measurable ℓ) (hb : Measurable b) (hb2 : ∀ x, b x ≤ 2) (T : ℕ) (η E : ENNReal) :
    ∀ (m : ℕ) (S : ℕ → Machine X X X) (V : ℕ → Set X) (B : ℕ → ENNReal), (∀ j, MeasurableSet (V j)) →
      (∀ j < m, ∀ N' ∈ C, ∀ c ∈ V j, (S j).ecostN N' ℓ b c ≤ B j ∧ (S j).olawN N' ℓ c (V (j + 1))ᶜ ≤ η) →
      (∀ c ∈ V m, (T : ENNReal) * b c ≤ E) →
      ∀ N ∈ C, ∀ c ∈ V 0, (chain m S).elvalN N ℓ b T c ≤ ∑ j ∈ Finset.range m, B j + m * (2 * T * η) + E := by
  intro m
  induction m with
  | zero =>
    intro S V B _ _ hE N _ c hc
    simp only [chain, Finset.range_zero, Finset.sum_empty, zero_add, CharP.cast_eq_zero, zero_mul]
    rw [elvalN_pure]
    exact hE c hc
  | succ m ih =>
    intro S V B hVm hS hE N hN c hc
    obtain ⟨hcost, hfail⟩ := hS 0 (Nat.succ_pos m) N hN c hc
    set K := ∑ j ∈ Finset.range m, B (j + 1) + m * (2 * T * η) + E with hK
    have hg : Measurable fun y => K + (V 1)ᶜ.indicator (fun _ => (2 * T : ENNReal)) y :=
      measurable_const.add (measurable_const.indicator (hVm 1).compl)
    have hrest : ∀ N' ∈ C, ∀ y, (chain m fun j => S (j + 1)).elvalN N' ℓ b T y ≤
        K + (V 1)ᶜ.indicator (fun _ => (2 * T : ENNReal)) y := by
      intro N' hN' y
      by_cases hy : y ∈ V 1
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hy), add_zero]
        exact ih (fun j => S (j + 1)) (fun j => V (j + 1)) (fun j => B (j + 1)) (fun j => hVm (j + 1))
          (fun j hj N'' hN'' c hc => hS (j + 1) (by omega) N'' hN'' c hc) hE N' hN' y hy
      · rw [Set.indicator_of_mem (show y ∈ (V 1)ᶜ from hy)]
        calc (chain m fun j => S (j + 1)).elvalN N' ℓ b T y ≤ T * 2 := elvalN_le _ hb2 T y
          _ = 2 * T := mul_comm _ _
          _ ≤ K + 2 * T := le_add_self
    calc (chain (m + 1) S).elvalN N ℓ b T c
        ≤ (S 0).ecostN N ℓ b c + ∫⁻ y, (K + (V 1)ᶜ.indicator (fun _ => (2 * T : ENNReal)) y)
            ∂((S 0).olawN N ℓ c) :=
          elvalN_andThen_le (S 0) _ hC hℓ hb T c hg hrest hN
      _ = (S 0).ecostN N ℓ b c + (K + ∫⁻ y, (V 1)ᶜ.indicator (fun _ => (2 * T : ENNReal)) y
            ∂((S 0).olawN N ℓ c)) := by
          rw [lintegral_const_add_prob]
      _ ≤ B 0 + (K + 2 * T * η) := by
          gcongr
          calc ∫⁻ y, (V 1)ᶜ.indicator (fun _ => (2 * T : ENNReal)) y ∂((S 0).olawN N ℓ c)
              ≤ 2 * T * (S 0).olawN N ℓ c (V 1)ᶜ := lintegral_indicator_const_le _ _
            _ ≤ 2 * T * η := by gcongr
      _ = ∑ j ∈ Finset.range (m + 1), B j + ((m + 1 : ℕ) : ENNReal) * (2 * T * η) + E := by
          rw [Finset.sum_range_succ', hK]
          push_cast
          ring

/-! ### A fixed schedule of reads -/

section FixedRead

variable {ι α Ω : Type} [MeasurableSpace ι] [MeasurableSpace α] [MeasurableSpace Ω] (ν : Measure Ω)
  [IsProbabilityMeasure ν] (n : ℕ) {pt : ℕ → ι × Ω → X} (hpt : ∀ t, Measurable (pt t))
  {g : ι × Ω → (ℕ → ℝ) → α} (hg : Measurable fun p : (ι × Ω) × (ℕ → ℝ) => g p.1 p.2) {N : NoiseSeq}
  {ℓ : X → ℝ} {b : X → ENNReal}

/-- The expected bill of a fixed schedule does not depend on the noise. -/
lemma fixedRead_ecostN (hb : Measurable b) (i : ι) : (fixedRead ν n hpt hg).ecostN N ℓ b i =
    ∫⁻ ω, ∑ t ∈ Finset.range n, b (pt t (i, ω)) ∂ν := by
  have hm : Measurable fun ω : Ω => ∑ t ∈ Finset.range n, b (pt t (i, ω)) :=
    Finset.measurable_sum _ fun t _ => hb.comp ((hpt t).comp (measurable_const.prodMk measurable_id))
  unfold ecostN PN
  simp_rw [fixedRead_cost ν n hpt hg]
  rw [lintegral_prod (fun p : Ω × (ℕ → ℝ) => ∑ t ∈ Finset.range n, b (pt t (i, p.1)))
    (hm.comp measurable_fst).aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]

/-- The law of the output of a fixed schedule under `N`, integrated. -/
lemma lintegral_olawN_fixedRead (hℓ : Measurable ℓ) (i : ι) {F : α → ENNReal} (hF : Measurable F) :
    ∫⁻ y, F y ∂((fixedRead ν n hpt hg).olawN N ℓ i) =
      ∫⁻ ω, ∫⁻ z, F (g (i, ω) (fixedHist ℓ pt n (i, ω) z)) ∂noiseOf N ∂ν := by
  rw [lintegral_olawN (M := fixedRead ν n hpt hg) hℓ i hF]
  refine lintegral_congr fun ω => ?_
  rw [valN_zero_bill]
  refine lintegral_congr fun z => ?_
  show F (g _ _) = _
  rw [fixedRead_final ν n hpt hg i ω z]

end FixedRead

end Machine

end BcoDim.Lib.Bandit
