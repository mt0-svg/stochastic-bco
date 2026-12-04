/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.N3.Run
public import BcoDim.Lib.Bandit.Bind

@[expose] public section

/-!
# Sequential composition under a noise sequence: bounds uniform over a class

`bind M₁ M₂` (Bind.lean) runs `M₂` from `(i, y)` once `M₁` halts with output `y`. Under i.i.d. noise the rounds after
the halting time of `M₁` carry the same noise law, which gives the equalities of Bind.lean. Under a noise sequence
`N` the rounds after a random halting time carry the shifted laws `shiftN^τ N`, with `τ` random; so the composite is
compared with `M₁` through a bound on `M₂` that holds for every noise sequence of a class `C` closed under the shift
(`ShiftClosed`, N3/Noise.lean), such as the class N3.

* `payN N ℓ b G i`: the expected bill of a run from `i` plus the expected reward `G` of its output; it is
  `ecostN + ∫ G d olawN` (`payN_eq`).
* `payN_bind_rel`: if every `N' ∈ C` gives `M₂` from `(i, y)` a value in relation `R` with `g y`, then the composite
  under `N ∈ C` is in relation `R` with the value of `M₁` with the reward `g`; `R` is `≤`, `≥` or `=` (`IntRel`).
  Proved by induction on the halting bound of `M₁` through the one-step recursion `valN_succ`, the seed of `M₂`
  integrated inside, since the bound on `M₂` holds only after its seed is integrated.
* Its forms: `ecostN_bind_le` (and `_ge`), `lintegral_olawN_bind_le` (and `_ge`), `olawN_bind_apply_le`
  (and `_ge`). With `C = {gaussSeq}` and `R` the equality they give back the equalities of Bind.lean.
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib.Bandit

/-- A relation between values preserved by the addition of a constant and by integrals: `≤`, `≥` and `=`. -/
structure IntRel (R : ENNReal → ENNReal → Prop) : Prop where
  add : ∀ (c : ENNReal) {u v : ENNReal}, R u v → R (c + u) (c + v)
  lintegral : ∀ {Ω' : Type} [MeasurableSpace Ω'] (ν : Measure Ω') {f g : Ω' → ENNReal},
    (∀ x, R (f x) (g x)) → R (∫⁻ x, f x ∂ν) (∫⁻ x, g x ∂ν)

lemma intRel_le : IntRel (· ≤ ·) :=
  ⟨fun _ _ _ h => add_le_add le_rfl h, fun _ _ _ h => lintegral_mono h⟩

lemma intRel_ge : IntRel (· ≥ ·) :=
  ⟨fun _ _ _ h => add_le_add le_rfl h, fun _ _ _ h => lintegral_mono h⟩

namespace Machine

variable {X ι β γ : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace β] [MeasurableSpace γ]

/-! ### The bill plus a reward of the output -/

section Pay

variable {α : Type} [MeasurableSpace α] (M : Machine X ι α)

/-- The expected bill of a run from `i` under the noise laws `N`, plus the expected reward `G` of its output. -/
noncomputable def payN (N : NoiseSeq) (ℓ : X → ℝ) (b : X → ENNReal) (G : α → ENNReal) (i : ι) : ENNReal :=
  ∫⁻ ω, M.valN N ℓ b (G ∘ M.out) M.bound (M.init i ω) ∂M.μ

variable {M} {N : NoiseSeq} {ℓ : X → ℝ} {b : X → ENNReal}

lemma payN_eq (hℓ : Measurable ℓ) (hb : Measurable b) {G : α → ENNReal} (hG : Measurable G) (i : ι) :
    M.payN N ℓ b G i = M.ecostN N ℓ b i + ∫⁻ y, G y ∂(M.olawN N ℓ i) := by
  have hm : Measurable fun ω => M.valN N ℓ b (fun _ => 0) M.bound (M.init i ω) :=
    (measurable_valN hℓ hb measurable_const _).comp (M.measurable_init_left i)
  rw [ecostN_eq_valN hℓ hb, lintegral_olawN hℓ i hG, ← lintegral_add_left hm]
  unfold payN
  congr 1
  funext ω
  exact valN_add_split hℓ hb _ _

lemma payN_zero_reward (hℓ : Measurable ℓ) (hb : Measurable b) (i : ι) :
    M.payN N ℓ b (fun _ => 0) i = M.ecostN N ℓ b i := by
  rw [ecostN_eq_valN hℓ hb]
  rfl

lemma payN_zero_bill (hℓ : Measurable ℓ) {G : α → ENNReal} (hG : Measurable G) (i : ι) :
    M.payN N ℓ (fun _ => 0) G i = ∫⁻ y, G y ∂(M.olawN N ℓ i) := by
  rw [lintegral_olawN hℓ i hG]
  rfl

end Pay

/-! ### The composite against the first machine -/

section Bind

variable (M₁ : Machine X ι β) (M₂ : Machine X (ι × β) γ) {N : NoiseSeq} {ℓ : X → ℝ} {b : X → ENNReal}

lemma bind_valN_inr {F : (bind M₁ M₂).S → ENNReal} (k : ℕ) (s₂ : M₂.S) :
    (bind M₁ M₂).valN N ℓ b F k (Sum.inr s₂) = M₂.valN N ℓ b (F ∘ Sum.inr) k s₂ := by
  unfold valN costN
  congr 1
  funext z
  simp only [bind_traj_inr]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : M₂.traj ℓ s₂ z t ∈ M₂.halt
  · have h' : (Sum.inr (M₂.traj ℓ s₂ z t) : (bind M₁ M₂).S) ∉ (bind M₁ M₂).haltᶜ :=
      Set.notMem_compl_iff.2 ((mem_inr_image_iff M₁ M₂).2 h)
    exact (Set.indicator_of_notMem h' _).trans (Set.indicator_of_notMem (Set.notMem_compl_iff.2 h) _).symm
  · have h' : (Sum.inr (M₂.traj ℓ s₂ z t) : (bind M₁ M₂).S) ∈ (bind M₁ M₂).haltᶜ :=
      fun h'' => h ((mem_inr_image_iff M₁ M₂).1 h'')
    exact (Set.indicator_of_mem h' _).trans
      (Set.indicator_of_mem (show M₂.traj ℓ s₂ z t ∈ M₂.haltᶜ from h) (fun s' => b (M₂.act s'))).symm

/-- Once `M₁` has halted, the composite is `M₂` from its initial state. -/
lemma bind_valN_of_mem {F : (bind M₁ M₂).S → ENNReal} {x : M₁.S × ι × M₂.Ω} (hx : x.1 ∈ M₁.halt) {k : ℕ}
    (hk : M₂.bound ≤ k) :
    (bind M₁ M₂).valN N ℓ b F k (bindNorm M₁ M₂ x) =
      M₂.valN N ℓ b (F ∘ Sum.inr) M₂.bound (M₂.init (x.2.1, M₁.out x.1) x.2.2) := by
  rw [bindNorm_of_mem M₁ M₂ hx, bind_valN_inr, valN_stable (M₂.haltsWithin_init _ _) hk]

variable {R : ENNReal → ENNReal → Prop} {C : Set NoiseSeq}

lemma bind_valN_rel_of_mem {F : (bind M₁ M₂).S → ENNReal} (i : ι) {g : β → ENNReal}
    (h2 : ∀ N' ∈ C, ∀ y, R (∫⁻ ω₂, M₂.valN N' ℓ b (F ∘ Sum.inr) M₂.bound (M₂.init (i, y) ω₂) ∂M₂.μ) (g y))
    (hN : N ∈ C) {s₁ : M₁.S} (hs : s₁ ∈ M₁.halt) (k₁ : ℕ) {k : ℕ} (hk : M₂.bound ≤ k) :
    R (∫⁻ ω₂, (bind M₁ M₂).valN N ℓ b F k (bindNorm M₁ M₂ (s₁, i, ω₂)) ∂M₂.μ)
      (M₁.valN N ℓ b (g ∘ M₁.out) k₁ s₁) := by
  have : ∀ ω₂, (bind M₁ M₂).valN N ℓ b F k (bindNorm M₁ M₂ (s₁, i, ω₂)) =
      M₂.valN N ℓ b (F ∘ Sum.inr) M₂.bound (M₂.init (i, M₁.out s₁) ω₂) := fun ω₂ =>
    bind_valN_of_mem M₁ M₂ (x := (s₁, i, ω₂)) hs hk
  rw [lintegral_congr this, valN_of_mem hs, Function.comp_apply]
  exact h2 N hN (M₁.out s₁)

/-- The composite from the state where `M₁` is in `s₁`, the seed of `M₂` integrated, against the value of `M₁` from
`s₁` with the reward `g` of its output, when every `N' ∈ C` gives `M₂` from `(i, y)` a value in relation `R` with
`g y`. -/
theorem bind_valN_rel (hR : IntRel R) (hC : ShiftClosed C) (hℓ : Measurable ℓ) (hb : Measurable b)
    {F : (bind M₁ M₂).S → ENNReal} (hF : Measurable F) (i : ι) {g : β → ENNReal} (hg : Measurable g)
    (h2 : ∀ N' ∈ C, ∀ y, R (∫⁻ ω₂, M₂.valN N' ℓ b (F ∘ Sum.inr) M₂.bound (M₂.init (i, y) ω₂) ∂M₂.μ) (g y))
    (k₁ : ℕ) : ∀ N ∈ C, ∀ (s₁ : M₁.S) (k : ℕ), M₁.HaltsWithin s₁ k₁ → k₁ + M₂.bound ≤ k →
      R (∫⁻ ω₂, (bind M₁ M₂).valN N ℓ b F k (bindNorm M₁ M₂ (s₁, i, ω₂)) ∂M₂.μ)
        (M₁.valN N ℓ b (g ∘ M₁.out) k₁ s₁) := by
  induction k₁ with
  | zero =>
    intro N hN s₁ k h hk
    exact bind_valN_rel_of_mem M₁ M₂ i h2 hN (haltsWithin_zero.1 h) 0 (by omega)
  | succ k₁ ih =>
    intro N hN s₁ k h hk
    by_cases hs : s₁ ∈ M₁.halt
    · exact bind_valN_rel_of_mem M₁ M₂ i h2 hN hs _ (by omega)
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hstep : ∀ ω₂, (bind M₁ M₂).valN N ℓ b F (k' + 1) (bindNorm M₁ M₂ (s₁, i, ω₂)) =
          b (M₁.act s₁) + ∫⁻ a, (bind M₁ M₂).valN (shiftN N) ℓ b F k'
            (bindNorm M₁ M₂ (M₁.step s₁ (ℓ (M₁.act s₁) + a), i, ω₂)) ∂(N 0 : Measure ℝ) := by
        intro ω₂
        rw [bindNorm_of_not_mem M₁ M₂ (x := (s₁, i, ω₂)) hs,
          valN_succ hℓ hb hF (inl_not_mem_inr_image M₁ M₂ _)]
        rfl
      have hmeas : Measurable fun p : M₂.Ω × ℝ => (bind M₁ M₂).valN (shiftN N) ℓ b F k'
          (bindNorm M₁ M₂ (M₁.step s₁ (ℓ (M₁.act s₁) + p.2), i, p.1)) :=
        (measurable_valN hℓ hb hF k').comp ((measurable_bindNorm M₁ M₂).comp
          ((M₁.measurable_step.comp (measurable_const.prodMk (measurable_const.add measurable_snd))).prodMk
            (measurable_const.prodMk measurable_fst)))
      rw [lintegral_congr hstep, lintegral_const_add_prob, valN_succ hℓ hb (hg.comp M₁.measurable_out) hs,
        lintegral_lintegral_swap hmeas.aemeasurable]
      exact hR.add _ (hR.lintegral _ fun a =>
        ih (shiftN N) (hC N hN) _ k' (h.step hs _) (by omega))

/-- The composite against `M₁` with the reward `g`, when every `N' ∈ C` gives `M₂` from `(i, y)` a bill plus reward
in relation `R` with `g y`. -/
theorem payN_bind_rel (hR : IntRel R) (hC : ShiftClosed C) (hℓ : Measurable ℓ) (hb : Measurable b)
    {G : γ → ENNReal} (hG : Measurable G) (i : ι) {g : β → ENNReal} (hg : Measurable g)
    (h2 : ∀ N' ∈ C, ∀ y, R (M₂.payN N' ℓ b G (i, y)) (g y)) (hN : N ∈ C) :
    R ((bind M₁ M₂).payN N ℓ b G i) (M₁.payN N ℓ b g i) := by
  have hF : Measurable (G ∘ (bind M₁ M₂).out) := hG.comp (bind M₁ M₂).measurable_out
  have hmeas : Measurable fun ω : (bind M₁ M₂).Ω =>
      (bind M₁ M₂).valN N ℓ b (G ∘ (bind M₁ M₂).out) (bind M₁ M₂).bound ((bind M₁ M₂).init i ω) :=
    (measurable_valN hℓ hb hF _).comp ((bind M₁ M₂).measurable_init_left i)
  unfold payN
  change R (∫⁻ ω, _ ∂(M₁.μ.prod M₂.μ)) _
  rw [lintegral_prod _ hmeas.aemeasurable]
  exact hR.lintegral _ fun ω₁ => bind_valN_rel M₁ M₂ hR hC hℓ hb hF i hg (fun N' hN' y => h2 N' hN' y)
    M₁.bound N hN (M₁.init i ω₁) _ (M₁.haltsWithin_init i ω₁) le_rfl

/-! ### The expected bill and the law of the output -/

/-- The expected bill of the composite under `N ∈ C`, when every `N' ∈ C` gives `M₂` from `(i, y)` a bill at most
`g y`. -/
theorem ecostN_bind_le (hC : ShiftClosed C) (hℓ : Measurable ℓ) (hb : Measurable b) (i : ι) {g : β → ENNReal}
    (hg : Measurable g) (h2 : ∀ N' ∈ C, ∀ y, M₂.ecostN N' ℓ b (i, y) ≤ g y) (hN : N ∈ C) :
    (bind M₁ M₂).ecostN N ℓ b i ≤ M₁.ecostN N ℓ b i + ∫⁻ y, g y ∂(M₁.olawN N ℓ i) := by
  have := payN_bind_rel M₁ M₂ intRel_le hC hℓ hb (G := fun _ => 0) measurable_const i hg
    (fun N' hN' y => by rw [payN_zero_reward hℓ hb]; exact h2 N' hN' y) hN
  rwa [payN_zero_reward hℓ hb, payN_eq hℓ hb hg] at this

theorem ecostN_bind_ge (hC : ShiftClosed C) (hℓ : Measurable ℓ) (hb : Measurable b) (i : ι) {g : β → ENNReal}
    (hg : Measurable g) (h2 : ∀ N' ∈ C, ∀ y, g y ≤ M₂.ecostN N' ℓ b (i, y)) (hN : N ∈ C) :
    M₁.ecostN N ℓ b i + ∫⁻ y, g y ∂(M₁.olawN N ℓ i) ≤ (bind M₁ M₂).ecostN N ℓ b i := by
  have := payN_bind_rel M₁ M₂ intRel_ge hC hℓ hb (G := fun _ => 0) measurable_const i hg
    (fun N' hN' y => by rw [payN_zero_reward hℓ hb]; exact h2 N' hN' y) hN
  rwa [payN_zero_reward hℓ hb, payN_eq hℓ hb hg] at this

/-- The law of the output of the composite against a test function `G`, when every `N' ∈ C` gives the output law of
`M₂` from `(i, y)` an integral of `G` at most `g y`. -/
theorem lintegral_olawN_bind_le (hC : ShiftClosed C) (hℓ : Measurable ℓ) (i : ι) {G : γ → ENNReal}
    (hG : Measurable G) {g : β → ENNReal} (hg : Measurable g)
    (h2 : ∀ N' ∈ C, ∀ y, ∫⁻ y', G y' ∂(M₂.olawN N' ℓ (i, y)) ≤ g y) (hN : N ∈ C) :
    ∫⁻ y, G y ∂((bind M₁ M₂).olawN N ℓ i) ≤ ∫⁻ y, g y ∂(M₁.olawN N ℓ i) := by
  have := payN_bind_rel M₁ M₂ intRel_le hC hℓ measurable_const hG i hg
    (fun N' hN' y => by rw [payN_zero_bill hℓ hG]; exact h2 N' hN' y) hN
  rwa [payN_zero_bill hℓ hG, payN_zero_bill hℓ hg] at this

theorem lintegral_olawN_bind_ge (hC : ShiftClosed C) (hℓ : Measurable ℓ) (i : ι) {G : γ → ENNReal}
    (hG : Measurable G) {g : β → ENNReal} (hg : Measurable g)
    (h2 : ∀ N' ∈ C, ∀ y, g y ≤ ∫⁻ y', G y' ∂(M₂.olawN N' ℓ (i, y))) (hN : N ∈ C) :
    ∫⁻ y, g y ∂(M₁.olawN N ℓ i) ≤ ∫⁻ y, G y ∂((bind M₁ M₂).olawN N ℓ i) := by
  have := payN_bind_rel M₁ M₂ intRel_ge hC hℓ measurable_const hG i hg
    (fun N' hN' y => by rw [payN_zero_bill hℓ hG]; exact h2 N' hN' y) hN
  rwa [payN_zero_bill hℓ hG, payN_zero_bill hℓ hg] at this

/-- The probability of a set of outputs of the composite, when every `N' ∈ C` gives it probability at most `g y`
for `M₂` from `(i, y)`. -/
theorem olawN_bind_apply_le (hC : ShiftClosed C) (hℓ : Measurable ℓ) (i : ι) {A : Set γ} (hA : MeasurableSet A)
    {g : β → ENNReal} (hg : Measurable g) (h2 : ∀ N' ∈ C, ∀ y, M₂.olawN N' ℓ (i, y) A ≤ g y) (hN : N ∈ C) :
    (bind M₁ M₂).olawN N ℓ i A ≤ ∫⁻ y, g y ∂(M₁.olawN N ℓ i) := by
  have := lintegral_olawN_bind_le M₁ M₂ hC hℓ i (measurable_one.indicator hA) hg
    (fun N' hN' y => by rw [lintegral_indicator_one hA]; exact h2 N' hN' y) hN
  rwa [lintegral_indicator_one hA] at this

theorem olawN_bind_apply_ge (hC : ShiftClosed C) (hℓ : Measurable ℓ) (i : ι) {A : Set γ} (hA : MeasurableSet A)
    {g : β → ENNReal} (hg : Measurable g) (h2 : ∀ N' ∈ C, ∀ y, g y ≤ M₂.olawN N' ℓ (i, y) A) (hN : N ∈ C) :
    ∫⁻ y, g y ∂(M₁.olawN N ℓ i) ≤ (bind M₁ M₂).olawN N ℓ i A := by
  have := lintegral_olawN_bind_ge M₁ M₂ hC hℓ i (measurable_one.indicator hA) hg
    (fun N' hN' y => by rw [lintegral_indicator_one hA]; exact h2 N' hN' y) hN
  rwa [lintegral_indicator_one hA] at this

end Bind

end Machine

end BcoDim.Lib.Bandit
