/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Field.Run
public import BcoDim.Lib.Bandit.N3.Bind
public import BcoDim.Lib.Bandit.Bind

@[expose] public section

/-!
# Sequential composition against a random oracle

The semantics of Field/Run.lean for the sequential composition of Bind.lean, lemma for lemma as in N3/Bind.lean.
`bind M₁ M₂` runs `M₂` from `(i, y)` once `M₁` halts with output `y`. Against a random oracle `O` the parameters of
the rounds have one law at every round and are independent of the seed, so the rounds after the halting time of `M₁`
face the same oracle as the rounds before it: no shift of the law appears (`valF_succ`), and the bound on `M₂` is
stated for the oracle `O` itself, where N3/Bind.lean states it for every noise sequence of a class closed under the
shift.

* `payF O b G i`: the expected bill of a run from `i` plus the expected reward `G` of its output; it is
  `ecostF + ∫ G d olawF` (`payF_eq`).
* `payF_bind_rel`: if `M₂` from `(i, y)` has a value in relation `R` with `g y`, then the composite has a value in
  relation `R` with the value of `M₁` with the reward `g`; `R` is `≤` or `≥` (`IntRel`, N3/Bind.lean). Proved by
  induction on the halting bound of `M₁` through the one-step recursion `valF_succ`, the seed of `M₂` integrated
  inside, since the bound on `M₂` holds only after its seed is integrated.
* Its forms: `ecostF_bind_le` (and `_ge`), `lintegral_olawF_bind_le` (and `_ge`), `olawF_bind_apply_le` (and `_ge`).
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib.Bandit

namespace Machine

variable {X ι β γ : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace β] [MeasurableSpace γ]

/-! ### Helpers of the field semantics -/

section Helpers

variable {α : Type} [MeasurableSpace α] (M : Machine X ι α) {O : ROracle X} {b : X → ENNReal}
  {F : M.S → ENNReal}

/-- The reward and the bill of a run split: the value is the value of the bill plus the value of the reward. -/
lemma valF_add_split (hb : Measurable b) (k : ℕ) (s : M.S) :
    M.valF O b F k s = M.valF O b (fun _ => 0) k s + M.valF O (fun _ => 0) F k s := by
  have hm : Measurable fun θ => M.costF O b k s θ :=
    (measurable_costF (M := M) (O := O) hb k).comp (measurable_const.prodMk measurable_id)
  simp only [valF, add_zero, costF_zero_bill, zero_add]
  exact lintegral_add_left hm _

end Helpers

/-! ### The bill plus a reward of the output -/

section Pay

variable {α : Type} [MeasurableSpace α] (M : Machine X ι α)

/-- The expected bill of a run from `i` against the oracle `O`, plus the expected reward `G` of its output. -/
noncomputable def payF (O : ROracle X) (b : X → ENNReal) (G : α → ENNReal) (i : ι) : ENNReal :=
  ∫⁻ ω, M.valF O b (G ∘ M.out) M.bound (M.init i ω) ∂M.μ

variable {M} {O : ROracle X} {b : X → ENNReal}

lemma payF_eq (hb : Measurable b) {G : α → ENNReal} (hG : Measurable G) (i : ι) :
    M.payF O b G i = M.ecostF O b i + ∫⁻ y, G y ∂(M.olawF O i) := by
  have hm : Measurable fun ω => M.valF O b (fun _ => 0) M.bound (M.init i ω) :=
    (measurable_valF hb measurable_const _).comp (M.measurable_init_left i)
  rw [ecostF_eq_valF hb, lintegral_olawF i hG, ← lintegral_add_left hm]
  unfold payF
  congr 1
  funext ω
  exact valF_add_split M hb _ _

lemma payF_zero_reward (hb : Measurable b) (i : ι) : M.payF O b (fun _ => 0) i = M.ecostF O b i := by
  rw [ecostF_eq_valF hb]
  rfl

lemma payF_zero_bill {G : α → ENNReal} (hG : Measurable G) (i : ι) :
    M.payF O (fun _ => 0) G i = ∫⁻ y, G y ∂(M.olawF O i) := by
  rw [lintegral_olawF i hG]
  rfl

end Pay

/-! ### The composite against the first machine -/

section Bind

variable (M₁ : Machine X ι β) (M₂ : Machine X (ι × β) γ) {O : ROracle X} {b : X → ENNReal}
  {R : ENNReal → ENNReal → Prop}

/-- The composite's trajectory from a state of `M₂` is the trajectory of `M₂`. -/
lemma bind_trajF_inr (s₂ : M₂.S) (θ : ℕ → O.Θ) :
    ∀ t, (bind M₁ M₂).trajF O (Sum.inr s₂) θ t = Sum.inr (M₂.trajF O s₂ θ t)
  | 0 => rfl
  | t + 1 => by
    have ih := bind_trajF_inr s₂ θ t
    by_cases h : M₂.trajF O s₂ θ t ∈ M₂.halt
    · have h' : (bind M₁ M₂).trajF O (Sum.inr s₂) θ t ∈ (bind M₁ M₂).halt := by
        rw [ih]; exact (mem_inr_image_iff M₁ M₂).2 h
      rw [trajF_succ_of_mem h', ih, trajF_succ_of_mem h]
    · have h' : (bind M₁ M₂).trajF O (Sum.inr s₂) θ t ∉ (bind M₁ M₂).halt := by
        rw [ih]; exact fun h'' => h ((mem_inr_image_iff M₁ M₂).1 h'')
      rw [trajF_succ_of_not_mem h', ih, trajF_succ_of_not_mem h]
      rfl

lemma bind_valF_inr {F : (bind M₁ M₂).S → ENNReal} (k : ℕ) (s₂ : M₂.S) :
    (bind M₁ M₂).valF O b F k (Sum.inr s₂) = M₂.valF O b (F ∘ Sum.inr) k s₂ := by
  unfold valF costF
  congr 1
  funext θ
  simp only [bind_trajF_inr]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : M₂.trajF O s₂ θ t ∈ M₂.halt
  · have h' : (Sum.inr (M₂.trajF O s₂ θ t) : (bind M₁ M₂).S) ∉ (bind M₁ M₂).haltᶜ :=
      Set.notMem_compl_iff.2 ((mem_inr_image_iff M₁ M₂).2 h)
    exact (Set.indicator_of_notMem h' _).trans (Set.indicator_of_notMem (Set.notMem_compl_iff.2 h) _).symm
  · have h' : (Sum.inr (M₂.trajF O s₂ θ t) : (bind M₁ M₂).S) ∈ (bind M₁ M₂).haltᶜ :=
      fun h'' => h ((mem_inr_image_iff M₁ M₂).1 h'')
    exact (Set.indicator_of_mem h' _).trans
      (Set.indicator_of_mem (show M₂.trajF O s₂ θ t ∈ M₂.haltᶜ from h) (fun s' => b (M₂.act s'))).symm

/-- Once `M₁` has halted, the composite is `M₂` from its initial state. -/
lemma bind_valF_of_mem {F : (bind M₁ M₂).S → ENNReal} {x : M₁.S × ι × M₂.Ω} (hx : x.1 ∈ M₁.halt) {k : ℕ}
    (hk : M₂.bound ≤ k) :
    (bind M₁ M₂).valF O b F k (bindNorm M₁ M₂ x) =
      M₂.valF O b (F ∘ Sum.inr) M₂.bound (M₂.init (x.2.1, M₁.out x.1) x.2.2) := by
  rw [bindNorm_of_mem M₁ M₂ hx, bind_valF_inr, valF_stable (M₂.haltsWithin_init _ _) hk]

lemma bind_valF_rel_of_mem {F : (bind M₁ M₂).S → ENNReal} (i : ι) {g : β → ENNReal}
    (h2 : ∀ y, R (∫⁻ ω₂, M₂.valF O b (F ∘ Sum.inr) M₂.bound (M₂.init (i, y) ω₂) ∂M₂.μ) (g y))
    {s₁ : M₁.S} (hs : s₁ ∈ M₁.halt) (k₁ : ℕ) {k : ℕ} (hk : M₂.bound ≤ k) :
    R (∫⁻ ω₂, (bind M₁ M₂).valF O b F k (bindNorm M₁ M₂ (s₁, i, ω₂)) ∂M₂.μ)
      (M₁.valF O b (g ∘ M₁.out) k₁ s₁) := by
  have : ∀ ω₂, (bind M₁ M₂).valF O b F k (bindNorm M₁ M₂ (s₁, i, ω₂)) =
      M₂.valF O b (F ∘ Sum.inr) M₂.bound (M₂.init (i, M₁.out s₁) ω₂) := fun ω₂ =>
    bind_valF_of_mem M₁ M₂ (x := (s₁, i, ω₂)) hs hk
  rw [lintegral_congr this, valF_of_mem hs, Function.comp_apply]
  exact h2 (M₁.out s₁)

/-- The composite from the state where `M₁` is in `s₁`, the seed of `M₂` integrated, against the value of `M₁` from
`s₁` with the reward `g` of its output, when every `M₂` from `(i, y)` has a value in relation `R` with `g y`. -/
theorem bind_valF_rel (hR : IntRel R) (hb : Measurable b)
    {F : (bind M₁ M₂).S → ENNReal} (hF : Measurable F) (i : ι) {g : β → ENNReal} (hg : Measurable g)
    (h2 : ∀ y, R (∫⁻ ω₂, M₂.valF O b (F ∘ Sum.inr) M₂.bound (M₂.init (i, y) ω₂) ∂M₂.μ) (g y))
    (k₁ : ℕ) : ∀ (s₁ : M₁.S) (k : ℕ), M₁.HaltsWithin s₁ k₁ → k₁ + M₂.bound ≤ k →
      R (∫⁻ ω₂, (bind M₁ M₂).valF O b F k (bindNorm M₁ M₂ (s₁, i, ω₂)) ∂M₂.μ)
        (M₁.valF O b (g ∘ M₁.out) k₁ s₁) := by
  induction k₁ with
  | zero =>
    intro s₁ k h hk
    exact bind_valF_rel_of_mem M₁ M₂ i h2 (haltsWithin_zero.1 h) 0 (by omega)
  | succ k₁ ih =>
    intro s₁ k h hk
    by_cases hs : s₁ ∈ M₁.halt
    · exact bind_valF_rel_of_mem M₁ M₂ i h2 hs _ (by omega)
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hstep : ∀ ω₂, (bind M₁ M₂).valF O b F (k' + 1) (bindNorm M₁ M₂ (s₁, i, ω₂)) =
          b (M₁.act s₁) + ∫⁻ a, (bind M₁ M₂).valF O b F k'
            (bindNorm M₁ M₂ (M₁.step s₁ (O.ev a (M₁.act s₁)), i, ω₂)) ∂O.P := by
        intro ω₂
        rw [bindNorm_of_not_mem M₁ M₂ (x := (s₁, i, ω₂)) hs,
          valF_succ hb hF (inl_not_mem_inr_image M₁ M₂ _)]
        rfl
      have hobs : Measurable fun p : M₂.Ω × O.Θ => O.ev p.2 (M₁.act s₁) :=
        O.measurable_ev.comp (measurable_snd.prodMk measurable_const)
      have hsm : Measurable fun p : M₂.Ω × O.Θ => M₁.step s₁ (O.ev p.2 (M₁.act s₁)) :=
        M₁.measurable_step.comp (measurable_const.prodMk hobs)
      have hmeas : Measurable fun p : M₂.Ω × O.Θ => (bind M₁ M₂).valF O b F k'
          (bindNorm M₁ M₂ (M₁.step s₁ (O.ev p.2 (M₁.act s₁)), i, p.1)) :=
        (measurable_valF hb hF k').comp ((measurable_bindNorm M₁ M₂).comp
          (hsm.prodMk (measurable_const.prodMk measurable_fst)))
      rw [lintegral_congr hstep, lintegral_const_add_prob, valF_succ hb (hg.comp M₁.measurable_out) hs,
        lintegral_lintegral_swap hmeas.aemeasurable]
      exact hR.add _ (hR.lintegral _ fun a =>
        ih (M₁.step s₁ (O.ev a (M₁.act s₁))) k' (h.step hs (O.ev a (M₁.act s₁))) (by omega))

/-- The composite against `M₁` with the reward `g`, when every `M₂` from `(i, y)` has a bill plus reward in relation
`R` with `g y`. -/
theorem payF_bind_rel (hR : IntRel R) (hb : Measurable b)
    {G : γ → ENNReal} (hG : Measurable G) (i : ι) {g : β → ENNReal} (hg : Measurable g)
    (h2 : ∀ y, R (M₂.payF O b G (i, y)) (g y)) :
    R ((bind M₁ M₂).payF O b G i) (M₁.payF O b g i) := by
  have hF : Measurable (G ∘ (bind M₁ M₂).out) := hG.comp (bind M₁ M₂).measurable_out
  have hmeas : Measurable fun ω : (bind M₁ M₂).Ω =>
      (bind M₁ M₂).valF O b (G ∘ (bind M₁ M₂).out) (bind M₁ M₂).bound ((bind M₁ M₂).init i ω) :=
    (measurable_valF hb hF _).comp ((bind M₁ M₂).measurable_init_left i)
  unfold payF
  change R (∫⁻ ω, _ ∂(M₁.μ.prod M₂.μ)) _
  rw [lintegral_prod _ hmeas.aemeasurable]
  exact hR.lintegral _ fun ω₁ => bind_valF_rel M₁ M₂ hR hb hF i hg h2 M₁.bound (M₁.init i ω₁) _
    (M₁.haltsWithin_init i ω₁) le_rfl

/-! ### The expected bill and the law of the output -/

/-- The expected bill of the composite against the oracle `O`, when every `M₂` from `(i, y)` has a bill at most
`g y`. -/
theorem ecostF_bind_le (hb : Measurable b) (i : ι) {g : β → ENNReal}
    (hg : Measurable g) (h2 : ∀ y, M₂.ecostF O b (i, y) ≤ g y) :
    (bind M₁ M₂).ecostF O b i ≤ M₁.ecostF O b i + ∫⁻ y, g y ∂(M₁.olawF O i) := by
  have := payF_bind_rel M₁ M₂ intRel_le hb (G := fun _ => 0) measurable_const i hg
    (fun y => by rw [payF_zero_reward hb]; exact h2 y)
  rwa [payF_zero_reward hb, payF_eq hb hg] at this

theorem ecostF_bind_ge (hb : Measurable b) (i : ι) {g : β → ENNReal}
    (hg : Measurable g) (h2 : ∀ y, g y ≤ M₂.ecostF O b (i, y)) :
    M₁.ecostF O b i + ∫⁻ y, g y ∂(M₁.olawF O i) ≤ (bind M₁ M₂).ecostF O b i := by
  have := payF_bind_rel M₁ M₂ intRel_ge hb (G := fun _ => 0) measurable_const i hg
    (fun y => by rw [payF_zero_reward hb]; exact h2 y)
  rwa [payF_zero_reward hb, payF_eq hb hg] at this

/-- The law of the output of the composite against a test function `G`, when every `M₂` from `(i, y)` gives the
output law an integral of `G` at most `g y`. -/
theorem lintegral_olawF_bind_le (i : ι) {G : γ → ENNReal}
    (hG : Measurable G) {g : β → ENNReal} (hg : Measurable g)
    (h2 : ∀ y, ∫⁻ y', G y' ∂(M₂.olawF O (i, y)) ≤ g y) :
    ∫⁻ y, G y ∂((bind M₁ M₂).olawF O i) ≤ ∫⁻ y, g y ∂(M₁.olawF O i) := by
  have := payF_bind_rel M₁ M₂ intRel_le (b := fun _ => 0) measurable_const hG i hg
    (fun y => by rw [payF_zero_bill hG]; exact h2 y)
  rwa [payF_zero_bill hG, payF_zero_bill hg] at this

theorem lintegral_olawF_bind_ge (i : ι) {G : γ → ENNReal}
    (hG : Measurable G) {g : β → ENNReal} (hg : Measurable g)
    (h2 : ∀ y, g y ≤ ∫⁻ y', G y' ∂(M₂.olawF O (i, y))) :
    ∫⁻ y, g y ∂(M₁.olawF O i) ≤ ∫⁻ y, G y ∂((bind M₁ M₂).olawF O i) := by
  have := payF_bind_rel M₁ M₂ intRel_ge (b := fun _ => 0) measurable_const hG i hg
    (fun y => by rw [payF_zero_bill hG]; exact h2 y)
  rwa [payF_zero_bill hG, payF_zero_bill hg] at this

/-- The probability of a set of outputs of the composite, when every `M₂` from `(i, y)` gives it probability at most
`g y`. -/
theorem olawF_bind_apply_le (i : ι) {A : Set γ} (hA : MeasurableSet A)
    {g : β → ENNReal} (hg : Measurable g) (h2 : ∀ y, M₂.olawF O (i, y) A ≤ g y) :
    (bind M₁ M₂).olawF O i A ≤ ∫⁻ y, g y ∂(M₁.olawF O i) := by
  have := lintegral_olawF_bind_le M₁ M₂ i (measurable_one.indicator hA) hg
    (fun y => by rw [lintegral_indicator_one hA]; exact h2 y)
  rwa [lintegral_indicator_one hA] at this

theorem olawF_bind_apply_ge (i : ι) {A : Set γ} (hA : MeasurableSet A)
    {g : β → ENNReal} (hg : Measurable g) (h2 : ∀ y, g y ≤ M₂.olawF O (i, y) A) :
    ∫⁻ y, g y ∂(M₁.olawF O i) ≤ (bind M₁ M₂).olawF O i A := by
  have := lintegral_olawF_bind_ge M₁ M₂ i (measurable_one.indicator hA) hg
    (fun y => by rw [lintegral_indicator_one hA]; exact h2 y)
  rwa [lintegral_indicator_one hA] at this

end Bind

end Machine

end BcoDim.Lib.Bandit
