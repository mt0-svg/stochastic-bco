/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.N3.Bind
public import BcoDim.Lib.Bandit.Play
public import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# A machine used as a learner, under a noise sequence

Play.lean under the noise laws `N` (N3/Run.lean). A machine whose output is a point of `X` plays its action until it
halts, then its output for ever (`playPt`, `playN` of Play.lean, which do not involve the law of the noise).

* `lvalN N k s`: the expected bill of the first `k` plays from `s`; `elvalN N k i` from the input `i`.
  `lvalN_succ`: the one-step recursion, the first observation of law `N 0`, the rest under `shiftN N`.
* `elvalN_bind_le`: the first `k` plays of `bind M₁ M₂` under `N ∈ C` cost at most the expected bill of `M₁` plus
  `∫ g` over the law of its output, when every `N' ∈ C` of a class closed under the shift gives the first `k` plays of
  `M₂` from `(i, y)` a bill at most `g y`.
* `pure` and `comap` under `N`: `ecostN_pure`, `olawN_pure`, `elvalN_pure`, `ecostN_comap`, `olawN_comap`,
  `elvalN_comap`.
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib.Bandit

namespace Machine

variable {X ι : Type} [MeasurableSpace X] [MeasurableSpace ι]

section Play

variable (M : Machine X ι X) {N : NoiseSeq} {ℓ : X → ℝ} {b : X → ENNReal} {s : M.S}

/-- The expected bill of the first `k` plays from `s` under the noise laws `N`. -/
noncomputable def lvalN (N : NoiseSeq) (ℓ : X → ℝ) (b : X → ENNReal) (k : ℕ) (s : M.S) : ENNReal :=
  ∫⁻ z, M.playN ℓ b k s z ∂noiseOf N

/-- The expected bill of the first `k` plays from the input `i` under the noise laws `N`. -/
noncomputable def elvalN (N : NoiseSeq) (ℓ : X → ℝ) (b : X → ENNReal) (k : ℕ) (i : ι) : ENNReal :=
  ∫⁻ ω, M.lvalN N ℓ b k (M.init i ω) ∂M.μ

lemma measurable_lvalN (hℓ : Measurable ℓ) (hb : Measurable b) (k : ℕ) : Measurable (M.lvalN N ℓ b k) :=
  (measurable_playN M hℓ hb k).lintegral_prod_right'

lemma lvalN_zero : M.lvalN N ℓ b 0 s = 0 := by
  simp [lvalN, playN_zero]

lemma lvalN_of_mem (hs : s ∈ M.halt) (k : ℕ) : M.lvalN N ℓ b k s = k * b (M.out s) := by
  simp only [lvalN, playN_of_mem M hs, lintegral_const, measure_univ, mul_one]

lemma lvalN_succ (hℓ : Measurable ℓ) (hb : Measurable b) (hs : s ∉ M.halt) (k : ℕ) :
    M.lvalN N ℓ b (k + 1) s =
      b (M.act s) + ∫⁻ a, M.lvalN (shiftN N) ℓ b k (M.step s (ℓ (M.act s) + a)) ∂(N 0 : Measure ℝ) := by
  have hm : Measurable fun z => M.playN ℓ b (k + 1) s z :=
    (measurable_playN M hℓ hb (k + 1)).comp (measurable_const.prodMk measurable_id)
  rw [lvalN, lintegral_noiseOf_cons N hm]
  have : ∀ a, ∫⁻ w, M.playN ℓ b (k + 1) s (consSeq a w) ∂noiseOf (shiftN N) =
      b (M.act s) + M.lvalN (shiftN N) ℓ b k (M.step s (ℓ (M.act s) + a)) := by
    intro a
    simp_rw [playN_succ_shift M hs, consSeq_zero, tailSeq_consSeq]
    rw [lintegral_const_add_prob]
    rfl
  simp_rw [this]
  rw [lintegral_const_add_prob]

lemma lvalN_mono {k k' : ℕ} (hk : k ≤ k') : M.lvalN N ℓ b k s ≤ M.lvalN N ℓ b k' s :=
  lintegral_mono fun _ => playN_mono M hk

lemma lvalN_le {c : ENNReal} (hb : ∀ x, b x ≤ c) (k : ℕ) : M.lvalN N ℓ b k s ≤ k * c := by
  calc M.lvalN N ℓ b k s ≤ ∫⁻ _, (k * c : ENNReal) ∂noiseOf N := lintegral_mono fun _ => playN_le M hb k
    _ = k * c := by rw [lintegral_const, measure_univ, mul_one]

lemma elvalN_le {c : ENNReal} (hb : ∀ x, b x ≤ c) (k : ℕ) (i : ι) : M.elvalN N ℓ b k i ≤ k * c := by
  calc M.elvalN N ℓ b k i ≤ ∫⁻ _, (k * c : ENNReal) ∂M.μ := lintegral_mono fun _ => lvalN_le M hb k
    _ = k * c := by rw [lintegral_const, measure_univ, mul_one]

end Play

/-! ### The plays of a composite -/

section Bind

variable {β : Type} [MeasurableSpace β] (M₁ : Machine X ι β) (M₂ : Machine X (ι × β) X)
  {N : NoiseSeq} {ℓ : X → ℝ} {b : X → ENNReal} {C : Set NoiseSeq}

lemma bind_lvalN_inr (k : ℕ) (s₂ : M₂.S) : (bind M₁ M₂).lvalN N ℓ b k (Sum.inr s₂) = M₂.lvalN N ℓ b k s₂ := by
  unfold lvalN playN
  congr 1
  funext z
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [bind_traj_inr, bind_playPt_inr]

/-- The first `k` plays of the composite from the state where `M₁` is in `s₁`, the seed of `M₂` integrated, against
the value of `M₁` with the reward `g` of its output, when every `N' ∈ C` gives the first `K ≥ k` plays of `M₂` from
`(i, y)` a bill at most `g y`. -/
theorem bind_lvalN_le (hC : ShiftClosed C) (hℓ : Measurable ℓ) (hb : Measurable b) (i : ι) {K : ℕ}
    {g : β → ENNReal} (hg : Measurable g) (h2 : ∀ N' ∈ C, ∀ y, M₂.elvalN N' ℓ b K (i, y) ≤ g y) (k : ℕ) :
    ∀ N ∈ C, ∀ (k₁ : ℕ) (s₁ : M₁.S), k ≤ k₁ → k ≤ K →
      ∫⁻ ω₂, (bind M₁ M₂).lvalN N ℓ b k (bindNorm M₁ M₂ (s₁, i, ω₂)) ∂M₂.μ ≤ M₁.valN N ℓ b (g ∘ M₁.out) k₁ s₁ := by
  induction k with
  | zero => intro N _ k₁ s₁ _ _; simp only [lvalN_zero, lintegral_zero]; exact zero_le
  | succ k ih =>
    intro N hN k₁ s₁ hk hK
    by_cases hs : s₁ ∈ M₁.halt
    · have : ∀ ω₂, (bind M₁ M₂).lvalN N ℓ b (k + 1) (bindNorm M₁ M₂ (s₁, i, ω₂)) =
          M₂.lvalN N ℓ b (k + 1) (M₂.init (i, M₁.out s₁) ω₂) := fun ω₂ => by
        rw [bindNorm_of_mem M₁ M₂ (x := (s₁, i, ω₂)) hs, bind_lvalN_inr]
      rw [lintegral_congr this, valN_of_mem hs, Function.comp_apply]
      calc ∫⁻ ω₂, M₂.lvalN N ℓ b (k + 1) (M₂.init (i, M₁.out s₁) ω₂) ∂M₂.μ
          ≤ M₂.elvalN N ℓ b K (i, M₁.out s₁) := lintegral_mono fun ω₂ => lvalN_mono M₂ hK
        _ ≤ g (M₁.out s₁) := h2 N hN _
    · obtain ⟨k₁', rfl⟩ : ∃ k', k₁ = k' + 1 := ⟨k₁ - 1, by omega⟩
      have hstep : ∀ ω₂, (bind M₁ M₂).lvalN N ℓ b (k + 1) (bindNorm M₁ M₂ (s₁, i, ω₂)) =
          b (M₁.act s₁) + ∫⁻ a, (bind M₁ M₂).lvalN (shiftN N) ℓ b k
            (bindNorm M₁ M₂ (M₁.step s₁ (ℓ (M₁.act s₁) + a), i, ω₂)) ∂(N 0 : Measure ℝ) := by
        intro ω₂
        rw [bindNorm_of_not_mem M₁ M₂ (x := (s₁, i, ω₂)) hs,
          lvalN_succ _ hℓ hb (inl_not_mem_inr_image M₁ M₂ _)]
        rfl
      have hmeas : Measurable fun p : M₂.Ω × ℝ => (bind M₁ M₂).lvalN (shiftN N) ℓ b k
          (bindNorm M₁ M₂ (M₁.step s₁ (ℓ (M₁.act s₁) + p.2), i, p.1)) :=
        (measurable_lvalN _ hℓ hb k).comp ((measurable_bindNorm M₁ M₂).comp
          ((M₁.measurable_step.comp (measurable_const.prodMk (measurable_const.add measurable_snd))).prodMk
            (measurable_const.prodMk measurable_fst)))
      rw [lintegral_congr hstep, lintegral_const_add_prob, valN_succ hℓ hb (hg.comp M₁.measurable_out) hs,
        lintegral_lintegral_swap hmeas.aemeasurable]
      exact add_le_add le_rfl (lintegral_mono fun a =>
        ih (shiftN N) (hC N hN) k₁' _ (by omega) (by omega))

/-- The first `k` plays of `bind M₁ M₂` under `N ∈ C` cost at most the expected bill of `M₁` plus `∫ g` over the law
of its output, when every `N' ∈ C` gives the first `k` plays of `M₂` from `(i, y)` a bill at most `g y`. -/
theorem elvalN_bind_le (hC : ShiftClosed C) (hℓ : Measurable ℓ) (hb : Measurable b) (k : ℕ) (i : ι)
    {g : β → ENNReal} (hg : Measurable g) (h2 : ∀ N' ∈ C, ∀ y, M₂.elvalN N' ℓ b k (i, y) ≤ g y) (hN : N ∈ C) :
    (bind M₁ M₂).elvalN N ℓ b k i ≤ M₁.ecostN N ℓ b i + ∫⁻ y, g y ∂(M₁.olawN N ℓ i) := by
  have hmeas : Measurable fun ω : (bind M₁ M₂).Ω => (bind M₁ M₂).lvalN N ℓ b k ((bind M₁ M₂).init i ω) :=
    (measurable_lvalN _ hℓ hb k).comp ((bind M₁ M₂).measurable_init_left i)
  rw [← payN_eq hℓ hb hg]
  unfold elvalN payN
  change ∫⁻ ω, _ ∂(M₁.μ.prod M₂.μ) ≤ _
  rw [lintegral_prod _ hmeas.aemeasurable]
  refine lintegral_mono fun ω₁ => ?_
  calc ∫⁻ ω₂, (bind M₁ M₂).lvalN N ℓ b k ((bind M₁ M₂).init i (ω₁, ω₂)) ∂M₂.μ
      ≤ M₁.valN N ℓ b (g ∘ M₁.out) (max k M₁.bound) (M₁.init i ω₁) :=
        bind_lvalN_le M₁ M₂ hC hℓ hb i hg h2 k N hN (max k M₁.bound) (M₁.init i ω₁) (le_max_left _ _) le_rfl
    _ = M₁.valN N ℓ b (g ∘ M₁.out) M₁.bound (M₁.init i ω₁) :=
        valN_stable (M₁.haltsWithin_init i ω₁) (le_max_right _ _)

end Bind

/-! ### Two elementary machines -/

section Pure

variable {α : Type} [MeasurableSpace α] [Inhabited X] {g : ι → α} (hg : Measurable g) {N : NoiseSeq}
  {ℓ : X → ℝ} {b : X → ENNReal}

lemma ecostN_pure (i : ι) : (pure (X := X) g hg).ecostN N ℓ b i = 0 := by
  unfold ecostN cost
  simp only [show (pure (X := X) g hg).bound = 0 from rfl, Finset.range_zero, Finset.sum_empty, lintegral_zero]

lemma olawN_pure (i : ι) : (pure (X := X) g hg).olawN N ℓ i = Measure.dirac (g i) := by
  change Measure.map (fun _ => g i) _ = _
  rw [Measure.map_const, measure_univ, one_smul]

end Pure

lemma elvalN_pure [Inhabited X] {g : ι → X} (hg : Measurable g) {N : NoiseSeq} {ℓ : X → ℝ} {b : X → ENNReal}
    (k : ℕ) (i : ι) : (pure (X := X) g hg).elvalN N ℓ b k i = k * b (g i) := by
  simp only [elvalN, lvalN_of_mem (M := pure (X := X) g hg) (Set.mem_univ _)]
  show ∫⁻ _ : Unit, (k : ENNReal) * b (g i) ∂Measure.dirac () = _
  rw [lintegral_const, measure_univ, mul_one]

section Comap

variable {ι' α : Type} [MeasurableSpace ι'] [MeasurableSpace α] (M : Machine X ι α) {h : ι' → ι}
  (hh : Measurable h) {N : NoiseSeq} {ℓ : X → ℝ} {b : X → ENNReal}

@[simp] lemma ecostN_comap (i : ι') : (M.comap h hh).ecostN N ℓ b i = M.ecostN N ℓ b (h i) := by
  simp only [ecostN, cost, PN, traj_comap]

@[simp] lemma olawN_comap (i : ι') : (M.comap h hh).olawN N ℓ i = M.olawN N ℓ (h i) := by
  simp only [olawN, final, PN, traj_comap]

end Comap

@[simp] lemma elvalN_comap {ι' : Type} [MeasurableSpace ι'] (M : Machine X ι X) {h : ι' → ι} (hh : Measurable h)
    {N : NoiseSeq} {ℓ : X → ℝ} {b : X → ENNReal} (k : ℕ) (i : ι') :
    (M.comap h hh).elvalN N ℓ b k i = M.elvalN N ℓ b k (h i) := by
  simp only [elvalN, lvalN, playN, traj_comap]
  rfl

end Machine

end BcoDim.Lib.Bandit
