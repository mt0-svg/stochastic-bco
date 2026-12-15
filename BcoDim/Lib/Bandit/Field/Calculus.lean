/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Field.Play
public import BcoDim.Lib.Bandit.FixedRead
public import BcoDim.Lib.Bandit.Calculus

@[expose] public section

/-!
# The calculus of composed machines against a random oracle

Calculus.lean, Chain.lean and FixedRead.lean of N3/Calculus.lean against a random oracle `O` (Field/Run.lean), lemma for
lemma in the order of N3/Calculus.lean. The combinators `andThen`, `iter`, `chain`, `fixedRead` are those of the
noise-free files; only their semantics change.

The parameters of the rounds have the one law `O.P` at every round, so a composed machine faces the same oracle at every
round: no shift of the oracle appears. The bounds that N3/Calculus.lean states for every noise sequence of a class
closed under the shift are stated here for the oracle `O` itself.

* `andThen M₁ M₂`: bounds through those of `M₂` (`ecostF_andThen_le`, `lintegral_olawF_andThen_le`,
  `olawF_andThen_apply_le`, their `_ge` forms, `elvalF_andThen_le`, `payF_andThen_rel`).
* A deterministic first or last step: equalities under `O` (`ecostF_pure_andThen`, `olawF_pure_andThen`,
  `ecostF_andThen_pure`, `olawF_andThen_pure`).
* `ecostF_iter_le`: `m` runs of `R` from a measurable set `V` that every run keeps almost surely, each costing at most
  `K` from it, cost at most `m K`. `iter_potentialF`: the potential bookkeeping of FixedRead.lean.
* `elvalF_chain_le`: the accounting of a chain of stages, with measurable success sets.
* `fixedRead_ecostF`, `lintegral_olawF_fixedRead`: a fixed schedule of reads whose history is read through the
  parameters, `fixedHistF`.
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib.Bandit

/-- The observations of a fixed schedule `pt` of `n` reads against the oracle `O` with the parameters `θ`: the read of
round `u < n` observes `O.ev (θ u) (pt u p)`, and the history is `0` from round `n` on. -/
noncomputable def fixedHistF {X κ : Type} [MeasurableSpace X] (O : ROracle X) (pt : ℕ → κ → X) (n : ℕ) (p : κ)
    (θ : ℕ → O.Θ) : ℕ → ℝ :=
  fun u => if u < n then O.ev (θ u) (pt u p) else 0

namespace Machine

variable {X : Type} [MeasurableSpace X]

/-! ### Helpers of the field semantics

The constant factor of the bill and the value of a zero bill, the two facts of N3/Run.lean that the calculus uses
(`ecostN_const_mul_bill`, `valN_zero_bill`). -/

section Helpers

variable {ι α : Type} [MeasurableSpace ι] [MeasurableSpace α] {M : Machine X ι α} {O : ROracle X}
  {b : X → ENNReal} {s : M.S} {F : M.S → ENNReal}

/-- A constant factor of the bill comes out of the expected bill. -/
lemma ecostF_const_mul_bill {c : ENNReal} (hc : c ≠ ⊤) (i : ι) :
    M.ecostF O (fun x => c * b x) i = c * M.ecostF O b i := by
  unfold ecostF costF
  rw [← lintegral_const_mul' c _ hc]
  refine lintegral_congr fun p => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hm : M.trajF O (M.init i p.1) p.2 t ∈ M.haltᶜ
  · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
  · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, mul_zero]

/-- The value of a zero bill: the expected reward of the state after `k` rounds. -/
lemma valF_zero_bill (k : ℕ) : M.valF O (fun _ => 0) F k s = ∫⁻ θ, F (M.trajF O s θ k) ∂O.seqLaw := by
  simp [valF, costF_zero_bill]

end Helpers

/-! ### Potentials of a composite against the oracle -/

section Comap

variable {ι ι' α : Type} [MeasurableSpace ι] [MeasurableSpace ι'] [MeasurableSpace α] (M : Machine X ι α)
  {h : ι' → ι} (hh : Measurable h) {O : ROracle X} {b : X → ENNReal}

@[simp] lemma valF_comap (F : M.S → ENNReal) (k : ℕ) (s : M.S) :
    (M.comap h hh).valF O b F k s = M.valF O b F k s := by
  simp only [valF, costF, trajF_comap]

@[simp] lemma payF_comap (G : α → ENNReal) (i : ι') : (M.comap h hh).payF O b G i = M.payF O b G (h i) := by
  simp only [payF, valF_comap]

end Comap

section AndThen

variable {ι β α : Type} [MeasurableSpace ι] [MeasurableSpace β] [MeasurableSpace α]
  (M₁ : Machine X ι β) (M₂ : Machine X β α) {O : ROracle X} {b : X → ENNReal}

/-- The reward of the composite against `M₁`, when every `M₂` from `y` has a bill plus reward in relation `R` with
`g y`. -/
theorem payF_andThen_rel {R : ENNReal → ENNReal → Prop} (hR : IntRel R) (hb : Measurable b)
    {G : α → ENNReal} (hG : Measurable G) (i : ι) {g : β → ENNReal} (hg : Measurable g)
    (h2 : ∀ y, R (M₂.payF O b G y) (g y)) :
    R ((andThen M₁ M₂).payF O b G i) (M₁.payF O b g i) :=
  payF_bind_rel M₁ (M₂.comap Prod.snd measurable_snd) hR hb hG i hg
    (fun y => by rw [payF_comap]; exact h2 y)

/-- The expected bill of `andThen M₁ M₂`, when every `M₂` from `y` has a bill at most `g y`. -/
theorem ecostF_andThen_le (hb : Measurable b) (i : ι) {g : β → ENNReal}
    (hg : Measurable g) (h2 : ∀ y, M₂.ecostF O b y ≤ g y) :
    (andThen M₁ M₂).ecostF O b i ≤ M₁.ecostF O b i + ∫⁻ y, g y ∂(M₁.olawF O i) :=
  ecostF_bind_le M₁ (M₂.comap Prod.snd measurable_snd) hb i hg
    (fun y => by rw [ecostF_comap]; exact h2 y)

theorem ecostF_andThen_ge (hb : Measurable b) (i : ι) {g : β → ENNReal}
    (hg : Measurable g) (h2 : ∀ y, g y ≤ M₂.ecostF O b y) :
    M₁.ecostF O b i + ∫⁻ y, g y ∂(M₁.olawF O i) ≤ (andThen M₁ M₂).ecostF O b i :=
  ecostF_bind_ge M₁ (M₂.comap Prod.snd measurable_snd) hb i hg
    (fun y => by rw [ecostF_comap]; exact h2 y)

/-- The integral of a test function against the output law of `andThen M₁ M₂`. -/
theorem lintegral_olawF_andThen_le (i : ι) {G : α → ENNReal}
    (hG : Measurable G) {g : β → ENNReal} (hg : Measurable g)
    (h2 : ∀ y, ∫⁻ y', G y' ∂(M₂.olawF O y) ≤ g y) :
    ∫⁻ y, G y ∂((andThen M₁ M₂).olawF O i) ≤ ∫⁻ y, g y ∂(M₁.olawF O i) :=
  lintegral_olawF_bind_le M₁ (M₂.comap Prod.snd measurable_snd) i hG hg
    (fun y => by rw [olawF_comap]; exact h2 y)

/-- The probability of a set of outputs of `andThen M₁ M₂`. -/
theorem olawF_andThen_apply_le (i : ι) {A : Set α} (hA : MeasurableSet A) {g : β → ENNReal} (hg : Measurable g)
    (h2 : ∀ y, M₂.olawF O y A ≤ g y) :
    (andThen M₁ M₂).olawF O i A ≤ ∫⁻ y, g y ∂(M₁.olawF O i) :=
  olawF_bind_apply_le M₁ (M₂.comap Prod.snd measurable_snd) i hA hg
    (fun y => by rw [olawF_comap]; exact h2 y)

theorem olawF_andThen_apply_ge (i : ι) {A : Set α} (hA : MeasurableSet A) {g : β → ENNReal} (hg : Measurable g)
    (h2 : ∀ y, g y ≤ M₂.olawF O y A) :
    ∫⁻ y, g y ∂(M₁.olawF O i) ≤ (andThen M₁ M₂).olawF O i A :=
  olawF_bind_apply_ge M₁ (M₂.comap Prod.snd measurable_snd) i hA hg
    (fun y => by rw [olawF_comap]; exact h2 y)

end AndThen

/-- The first `k` plays of `andThen M₁ M₂` cost at most the bill of `M₁` plus the integral of `g` over the law of its
output, when every `M₂` from `y` costs at most `g y` in its first `k` plays. -/
theorem elvalF_andThen_le {ι β : Type} [MeasurableSpace ι] [MeasurableSpace β] (M₁ : Machine X ι β)
    (M₂ : Machine X β X) {O : ROracle X} {b : X → ENNReal} (hb : Measurable b) (k : ℕ) (i : ι) {g : β → ENNReal}
    (hg : Measurable g) (h2 : ∀ y, M₂.elvalF O b k y ≤ g y) :
    (andThen M₁ M₂).elvalF O b k i ≤ M₁.ecostF O b i + ∫⁻ y, g y ∂(M₁.olawF O i) :=
  elvalF_bind_le M₁ (M₂.comap Prod.snd measurable_snd) hb k i hg
    (fun y => by rw [elvalF_comap]; exact h2 y)

/-! ### Deterministic first and last steps -/

section PureSteps

variable {ι β α : Type} [MeasurableSpace ι] [MeasurableSpace β] [MeasurableSpace α] [Inhabited X]
  {O : ROracle X} {b : X → ENNReal}

/-- A deterministic first step: the second machine runs from the start, against the same oracle. -/
lemma payF_pure_andThen (hb : Measurable b) {g : ι → β} (hg : Measurable g)
    (M : Machine X β α) {G : α → ENNReal} (hG : Measurable G) (i : ι) :
    (andThen (pure (X := X) g hg) M).payF O b G i = M.payF O b G (g i) := by
  have hF : Measurable (G ∘ (andThen (pure (X := X) g hg) M).out) :=
    hG.comp (andThen (pure (X := X) g hg) M).measurable_out
  have hmeas : Measurable fun ω : (andThen (pure (X := X) g hg) M).Ω =>
      (andThen (pure (X := X) g hg) M).valF O b (G ∘ (andThen (pure (X := X) g hg) M).out)
        (andThen (pure (X := X) g hg) M).bound ((andThen (pure (X := X) g hg) M).init i ω) :=
    (measurable_valF hb hF _).comp ((andThen (pure (X := X) g hg) M).measurable_init_left i)
  have h1 : ∀ ω₁ : (pure (X := X) g hg).Ω, ∫⁻ ω₂, (andThen (pure (X := X) g hg) M).valF O b
      (G ∘ (andThen (pure (X := X) g hg) M).out) (andThen (pure (X := X) g hg) M).bound
        ((andThen (pure (X := X) g hg) M).init i (ω₁, ω₂)) ∂(M.comap Prod.snd measurable_snd).μ =
      ∫⁻ ω, M.valF O b (G ∘ M.out) M.bound (M.init (g i) ω) ∂M.μ := fun ω₁ =>
    lintegral_congr fun ω₂ => (bind_valF_of_mem (pure (X := X) g hg) (M.comap Prod.snd measurable_snd)
      (x := (i, i, ω₂)) (Set.mem_univ _) (Nat.le_add_left _ _)).trans (valF_comap M _ _ _ _)
  unfold payF
  change ∫⁻ ω, _ ∂((pure (X := X) g hg).μ.prod (M.comap Prod.snd measurable_snd).μ) = _
  rw [lintegral_prod _ hmeas.aemeasurable, lintegral_congr h1, lintegral_const, measure_univ, mul_one]

lemma ecostF_pure_andThen (hb : Measurable b) {g : ι → β} (hg : Measurable g)
    (M : Machine X β α) (i : ι) : (andThen (pure (X := X) g hg) M).ecostF O b i = M.ecostF O b (g i) := by
  rw [← payF_zero_reward hb, ← payF_zero_reward hb, payF_pure_andThen hb hg M measurable_const i]

lemma olawF_pure_andThen {g : ι → β} (hg : Measurable g) (M : Machine X β α) (i : ι)
    {A : Set α} (hA : MeasurableSet A) :
    (andThen (pure (X := X) g hg) M).olawF O i A = M.olawF O (g i) A := by
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
    ← payF_zero_bill (measurable_one.indicator hA), ← payF_zero_bill (measurable_one.indicator hA),
    payF_pure_andThen measurable_const hg M (measurable_one.indicator hA)]

/-- A deterministic last step costs nothing. -/
lemma ecostF_andThen_pure (hb : Measurable b) (M : Machine X ι β) {g : β → α}
    (hg : Measurable g) (i : ι) : (andThen M (pure (X := X) g hg)).ecostF O b i = M.ecostF O b i := by
  have h0 : ∀ y, (pure (X := X) g hg).ecostF O b y = 0 := fun y => ecostF_pure hg y
  refine le_antisymm ?_ ?_
  · have h := ecostF_andThen_le M (pure (X := X) g hg) hb i (g := fun _ => 0) measurable_const
      (fun y => (h0 y).le)
    simpa using h
  · have h := ecostF_andThen_ge M (pure (X := X) g hg) hb i (g := fun _ => 0) measurable_const
      (fun y => (h0 y).ge)
    simpa using h

/-- A deterministic last step maps the output. -/
lemma olawF_andThen_pure (M : Machine X ι β) {g : β → α} (hg : Measurable g) (i : ι)
    {A : Set α} (hA : MeasurableSet A) :
    (andThen M (pure (X := X) g hg)).olawF O i A = M.olawF O i (g ⁻¹' A) := by
  have h1 : ∀ y, (pure (X := X) g hg).olawF O y A = (g ⁻¹' A).indicator 1 y := by
    intro y
    rw [olawF_pure, Measure.dirac_apply' _ hA]
    by_cases hy : g y ∈ A
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ g ⁻¹' A from hy)]; rfl
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show y ∉ g ⁻¹' A from hy)]
  have hm : Measurable ((g ⁻¹' A).indicator (1 : β → ENNReal)) := measurable_one.indicator (hg hA)
  refine le_antisymm ?_ ?_
  · have h := olawF_andThen_apply_le M (pure (X := X) g hg) i hA hm (fun y => (h1 y).le)
    rwa [lintegral_indicator_one (hg hA)] at h
  · have h := olawF_andThen_apply_ge M (pure (X := X) g hg) i hA hm (fun y => (h1 y).ge)
    rwa [lintegral_indicator_one (hg hA)] at h

end PureSteps

/-! ### Iteration -/

section Iter

variable {Y : Type} [MeasurableSpace Y] [Inhabited X] {b : X → ENNReal} {O : ROracle X}
  (R : Machine X Y Y)

lemma olawF_iter_zero (y : Y) : (iter R 0).olawF O y = Measure.dirac y := olawF_pure _ y

lemma ecostF_iter_zero (y : Y) : (iter R 0).ecostF O b y = 0 := ecostF_pure _ y

/-- The bill of `m` runs from a measurable set that every run keeps almost surely, each run costing at most `K` from
it, is at most `m K`. -/
theorem ecostF_iter_le (hb : Measurable b) {V : Set Y}
    (hVm : MeasurableSet V) {K : ENNReal} (hK : ∀ y ∈ V, R.ecostF O b y ≤ K)
    (hV : ∀ y ∈ V, R.olawF O y Vᶜ = 0) :
    ∀ m, ∀ y ∈ V, (iter R m).ecostF O b y ≤ m * K := by
  classical
  intro m
  induction m with
  | zero => intro y _; rw [ecostF_iter_zero]; positivity
  | succ m ih =>
    intro y hy
    have hg : Measurable fun y' : Y => if y' ∈ V then (m : ENNReal) * K else ⊤ :=
      Measurable.ite hVm measurable_const measurable_const
    have h2 : ∀ y', (iter R m).ecostF O b y' ≤ if y' ∈ V then (m : ENNReal) * K else ⊤ := by
      intro y'
      by_cases hy' : y' ∈ V
      · rw [ite_eq_left_iff.2 (fun h => absurd hy' h)]
        exact ih y' hy'
      · rw [ite_eq_right_iff.2 (fun h => absurd h hy')]
        exact le_top
    have hae : ∀ᵐ y' ∂(R.olawF O y), y' ∈ V := by
      rw [ae_iff]; exact hV y hy
    calc (iter R (m + 1)).ecostF O b y
        ≤ R.ecostF O b y + ∫⁻ y', (if y' ∈ V then (m : ENNReal) * K else ⊤) ∂(R.olawF O y) :=
          ecostF_andThen_le R (iter R m) hb y hg h2
      _ ≤ K + ∫⁻ _, (m : ENNReal) * K ∂(R.olawF O y) := by
          refine add_le_add (hK y hy) (lintegral_mono_ae (hae.mono fun y' hy' => ?_))
          rw [ite_eq_left_iff.2 (fun h => absurd hy' h)]
      _ = ((m + 1 : ℕ) : ENNReal) * K := by
          rw [lintegral_const, measure_univ, mul_one]
          push_cast
          ring

/-- A potential raised by at most `c` per run, the bill of the run weighted by `a` included, is raised by at most
`m c` over `m` runs. -/
theorem iter_potentialF (hb : Measurable b) {Φ : Y → ENNReal}
    (hΦ : Measurable Φ) {a : ENNReal} (ha : a ≠ ⊤) (c : ENNReal)
    (h1 : ∀ y, a * R.ecostF O b y + ∫⁻ y', Φ y' ∂(R.olawF O y) ≤ Φ y + c) :
    ∀ m, ∀ y, a * (iter R m).ecostF O b y + ∫⁻ y', Φ y' ∂((iter R m).olawF O y) ≤ Φ y + m * c := by
  have hab : Measurable fun x => a * b x := hb.const_mul a
  have hpay : ∀ {M : Machine X Y Y} {G : Y → ENNReal} (hG : Measurable G) (y : Y),
      M.payF O (fun x => a * b x) G y = a * M.ecostF O b y + ∫⁻ y', G y' ∂(M.olawF O y) := by
    intro M G hG y
    rw [payF_eq hab hG, ecostF_const_mul_bill ha]
  intro m
  induction m with
  | zero =>
    intro y
    rw [ecostF_iter_zero, olawF_iter_zero, lintegral_dirac' _ hΦ]
    simp
  | succ m ih =>
    intro y
    have hg : Measurable fun y' => Φ y' + (m : ENNReal) * c := hΦ.add measurable_const
    have h := payF_andThen_rel R (iter R m) intRel_le hab hΦ y hg
      (fun y' => by rw [hpay hΦ]; exact ih y')
    rw [hpay hΦ, hpay hg] at h
    calc a * (iter R (m + 1)).ecostF O b y + ∫⁻ y', Φ y' ∂((iter R (m + 1)).olawF O y)
        ≤ a * R.ecostF O b y + ∫⁻ y', (Φ y' + (m : ENNReal) * c) ∂(R.olawF O y) := h
      _ = a * R.ecostF O b y + ∫⁻ y', Φ y' ∂(R.olawF O y) + m * c := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, add_assoc]
      _ ≤ Φ y + c + m * c := add_le_add (h1 y) le_rfl
      _ = Φ y + ((m + 1 : ℕ) : ENNReal) * c := by push_cast; ring

end Iter

/-! ### A chain of stages -/

/-- The bill of the first `T` plays of a chain of stages, under bounds on the stages and measurable success sets. -/
theorem elvalF_chain_le [Inhabited X] {b : X → ENNReal} {O : ROracle X} (hb : Measurable b)
    (hb2 : ∀ x, b x ≤ 2) (T : ℕ) (η E : ENNReal) :
    ∀ (m : ℕ) (S : ℕ → Machine X X X) (V : ℕ → Set X) (B : ℕ → ENNReal), (∀ j, MeasurableSet (V j)) →
      (∀ j < m, ∀ c ∈ V j, (S j).ecostF O b c ≤ B j ∧ (S j).olawF O c (V (j + 1))ᶜ ≤ η) →
      (∀ c ∈ V m, (T : ENNReal) * b c ≤ E) →
      ∀ c ∈ V 0, (chain m S).elvalF O b T c ≤ ∑ j ∈ Finset.range m, B j + m * (2 * T * η) + E := by
  intro m
  induction m with
  | zero =>
    intro S V B _ _ hE c hc
    simp only [chain, Finset.range_zero, Finset.sum_empty, zero_add, CharP.cast_eq_zero, zero_mul]
    rw [elvalF_pure]
    exact hE c hc
  | succ m ih =>
    intro S V B hVm hS hE c hc
    obtain ⟨hcost, hfail⟩ := hS 0 (Nat.succ_pos m) c hc
    set K := ∑ j ∈ Finset.range m, B (j + 1) + m * (2 * T * η) + E with hK
    have hg : Measurable fun y => K + (V 1)ᶜ.indicator (fun _ => (2 * T : ENNReal)) y :=
      measurable_const.add (measurable_const.indicator (hVm 1).compl)
    have hrest : ∀ y, (chain m fun j => S (j + 1)).elvalF O b T y ≤
        K + (V 1)ᶜ.indicator (fun _ => (2 * T : ENNReal)) y := by
      intro y
      by_cases hy : y ∈ V 1
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hy), add_zero]
        exact ih (fun j => S (j + 1)) (fun j => V (j + 1)) (fun j => B (j + 1)) (fun j => hVm (j + 1))
          (fun j hj c' hc' => hS (j + 1) (by omega) c' hc') hE y hy
      · rw [Set.indicator_of_mem (show y ∈ (V 1)ᶜ from hy)]
        calc (chain m fun j => S (j + 1)).elvalF O b T y ≤ T * 2 := elvalF_le _ hb2 T y
          _ = 2 * T := mul_comm _ _
          _ ≤ K + 2 * T := le_add_self
    calc (chain (m + 1) S).elvalF O b T c
        ≤ (S 0).ecostF O b c + ∫⁻ y, (K + (V 1)ᶜ.indicator (fun _ => (2 * T : ENNReal)) y)
            ∂((S 0).olawF O c) :=
          elvalF_andThen_le (S 0) _ hb T c hg hrest
      _ = (S 0).ecostF O b c + (K + ∫⁻ y, (V 1)ᶜ.indicator (fun _ => (2 * T : ENNReal)) y
            ∂((S 0).olawF O c)) := by
          rw [lintegral_const_add_prob]
      _ ≤ B 0 + (K + 2 * T * η) := by
          gcongr
          calc ∫⁻ y, (V 1)ᶜ.indicator (fun _ => (2 * T : ENNReal)) y ∂((S 0).olawF O c)
              ≤ 2 * T * (S 0).olawF O c (V 1)ᶜ := lintegral_indicator_const_le _ _
            _ ≤ 2 * T * η := by gcongr
      _ = ∑ j ∈ Finset.range (m + 1), B j + ((m + 1 : ℕ) : ENNReal) * (2 * T * η) + E := by
          rw [Finset.sum_range_succ', hK]
          push_cast
          ring

/-! ### A fixed schedule of reads -/

section FixedRead

variable {ι α Ω : Type} [MeasurableSpace ι] [MeasurableSpace α] [MeasurableSpace Ω] (ν : Measure Ω)
  [IsProbabilityMeasure ν] (n : ℕ) {pt : ℕ → ι × Ω → X} (hpt : ∀ t, Measurable (pt t))
  {g : ι × Ω → (ℕ → ℝ) → α} (hg : Measurable fun p : (ι × Ω) × (ℕ → ℝ) => g p.1 p.2) {O : ROracle X}
  {b : X → ENNReal}

/-- The state of a fixed schedule in round `t ≤ n` against the oracle `O`: the round, the input and seed, the
observations so far. -/
lemma fixedRead_trajF (i : ι) (ω : Ω) (θ : ℕ → O.Θ) : ∀ t ≤ n,
    (fixedRead ν n hpt hg).trajF O ((fixedRead ν n hpt hg).init i ω) θ t =
      (t, ((i, ω), fun u => if u < t then O.ev (θ u) (pt u (i, ω)) else 0))
  | 0, _ => by
    refine Prod.ext rfl (Prod.ext rfl (funext fun u => ?_))
    simp only [trajF_zero, not_lt_zero, ite_false]
    rfl
  | t + 1, ht => by
    have ih := fixedRead_trajF i ω θ t (by omega)
    have hnm : (fixedRead ν n hpt hg).trajF O ((fixedRead ν n hpt hg).init i ω) θ t ∉
        (fixedRead ν n hpt hg).halt := by
      rw [ih]; show ¬ n ≤ t; omega
    rw [trajF_succ_of_not_mem hnm, ih]
    refine Prod.ext rfl (Prod.ext rfl (funext fun u => ?_))
    show Function.update _ t _ u = _
    dsimp only
    rcases lt_trichotomy u t with hu | rfl | hu
    · simp only [Function.update_of_ne hu.ne, hu, show u < t + 1 by omega, ↓reduceIte]
    · simp only [Function.update_self, show u < u + 1 by omega, ↓reduceIte]
    · simp only [Function.update_of_ne (show u ≠ t by omega), show ¬ u < t by omega,
        show ¬ u < t + 1 by omega, ↓reduceIte]

/-- The final state of a fixed schedule: the history is `fixedHistF`. -/
lemma fixedRead_finalF (i : ι) (ω : Ω) (θ : ℕ → O.Θ) :
    (fixedRead ν n hpt hg).trajF O ((fixedRead ν n hpt hg).init i ω) θ n =
      (n, ((i, ω), fixedHistF O pt n (i, ω) θ)) :=
  fixedRead_trajF ν n hpt hg i ω θ n le_rfl

/-- The bill of the `n` rounds of a fixed schedule: the bill of the scheduled points, whatever the parameters. -/
lemma fixedRead_costF (i : ι) (ω : Ω) (θ : ℕ → O.Θ) :
    (fixedRead ν n hpt hg).costF O b n ((fixedRead ν n hpt hg).init i ω) θ =
      ∑ t ∈ Finset.range n, b (pt t (i, ω)) := by
  unfold costF
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at ht
  have hnm : (fixedRead ν n hpt hg).trajF O ((fixedRead ν n hpt hg).init i ω) θ t ∈
      (fixedRead ν n hpt hg).haltᶜ := by
    rw [fixedRead_trajF ν n hpt hg i ω θ t ht.le]; show ¬ n ≤ t; omega
  rw [Set.indicator_of_mem hnm, fixedRead_trajF ν n hpt hg i ω θ t ht.le]

/-- The expected bill of a fixed schedule does not depend on the parameters. -/
lemma fixedRead_ecostF (hb : Measurable b) (i : ι) : (fixedRead ν n hpt hg).ecostF O b i =
    ∫⁻ ω, ∑ t ∈ Finset.range n, b (pt t (i, ω)) ∂ν := by
  have hm : Measurable fun ω : Ω => ∑ t ∈ Finset.range n, b (pt t (i, ω)) :=
    Finset.measurable_sum _ fun t _ => hb.comp ((hpt t).comp (measurable_const.prodMk measurable_id))
  unfold ecostF PF
  show ∫⁻ p, (fixedRead ν n hpt hg).costF O b n ((fixedRead ν n hpt hg).init i p.1) p.2
    ∂((fixedRead ν n hpt hg).μ.prod O.seqLaw) = _
  simp_rw [fixedRead_costF ν n hpt hg]
  rw [lintegral_prod (fun p : Ω × (ℕ → O.Θ) => ∑ t ∈ Finset.range n, b (pt t (i, p.1)))
    (hm.comp measurable_fst).aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]

/-- The law of the output of a fixed schedule against `O`, integrated: the output is `g` of the input, the seed and the
history read through the parameters. -/
lemma lintegral_olawF_fixedRead (i : ι) {F : α → ENNReal} (hF : Measurable F) :
    ∫⁻ y, F y ∂((fixedRead ν n hpt hg).olawF O i) =
      ∫⁻ ω, ∫⁻ θ, F (g (i, ω) (fixedHistF O pt n (i, ω) θ)) ∂O.seqLaw ∂ν := by
  rw [lintegral_olawF i hF]
  refine lintegral_congr fun ω => ?_
  rw [valF_zero_bill]
  refine lintegral_congr fun θ => ?_
  have hfin : (fixedRead ν n hpt hg).trajF O ((fixedRead ν n hpt hg).init i ω) θ
      (fixedRead ν n hpt hg).bound = (n, ((i, ω), fixedHistF O pt n (i, ω) θ)) :=
    fixedRead_finalF ν n hpt hg i ω θ
  rw [hfin]
  rfl

end FixedRead

end Machine

end BcoDim.Lib.Bandit
