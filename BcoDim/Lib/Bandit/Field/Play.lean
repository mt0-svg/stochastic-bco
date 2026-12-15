/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Field.Bind
public import BcoDim.Lib.Bandit.Play

@[expose] public section

/-!
# A machine used as a learner, against a random oracle

Play.lean against a random oracle `O` (Field/Run.lean), lemma for lemma as in N3/Play.lean. A machine whose output is a
point of `X` plays its action until it halts, then its output for ever (`playPt`, Play.lean). The rounds draw their
parameters from the one law of `O`, so the one-step recursion of the plays has no shift of the law (`lvalF_succ`).

* `playF O b k s θ`: the bill of the first `k` plays from `s` with the parameters `θ`; `lvalF O b k s` its expectation
  under `O.seqLaw`; `elvalF O b k i` that expectation from the input `i`.
* `elvalF_bind_le`: the first `k` plays of `bind M₁ M₂` cost at most the expected bill of `M₁` plus `∫ g` over the law
  of its output, when `M₂` from `(i, y)` costs at most `g y` in its first `k` plays.
* `pure` and `comap` against `O`: `ecostF_pure`, `olawF_pure`, `elvalF_pure`, `ecostF_comap`, `olawF_comap`,
  `elvalF_comap`.
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib.Bandit

namespace Machine

variable {X ι : Type} [MeasurableSpace X] [MeasurableSpace ι]

/-! ### Helpers of the field semantics -/

section Helpers

variable (M : Machine X ι X)

/-- The bill of the first `k` plays from `s` against the oracle `O` with the parameters `θ`. -/
noncomputable def playF (O : ROracle X) (b : X → ENNReal) (k : ℕ) (s : M.S) (θ : ℕ → O.Θ) : ENNReal :=
  ∑ t ∈ Finset.range k, b (M.playPt (M.trajF O s θ t))

variable {O : ROracle X} {b : X → ENNReal} {s : M.S} {θ : ℕ → O.Θ}

lemma measurable_playF (hb : Measurable b) (k : ℕ) :
    Measurable fun p : M.S × (ℕ → O.Θ) => M.playF O b k p.1 p.2 :=
  Finset.measurable_sum _ fun t _ => (hb.comp M.measurable_playPt).comp (measurable_trajF t)

lemma playF_zero : M.playF O b 0 s θ = 0 := by
  simp [playF]

lemma playF_of_mem (hs : s ∈ M.halt) (k : ℕ) : M.playF O b k s θ = k * b (M.out s) := by
  simp only [playF, trajF_of_mem hs, playPt_of_mem M hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma playF_succ_shift (hs : s ∉ M.halt) (k : ℕ) :
    M.playF O b (k + 1) s θ = b (M.act s) + M.playF O b k (M.step s (O.ev (θ 0) (M.act s))) (tailP θ) := by
  unfold playF
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  · rw [trajF_zero, playPt_of_not_mem M hs]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [trajF_succ_shift hs]

lemma playF_mono {k k' : ℕ} (hk : k ≤ k') : M.playF O b k s θ ≤ M.playF O b k' s θ :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hk)

lemma playF_le {c : ENNReal} (hb : ∀ x, b x ≤ c) (k : ℕ) : M.playF O b k s θ ≤ k * c := by
  calc M.playF O b k s θ ≤ ∑ _t ∈ Finset.range k, c := Finset.sum_le_sum fun t _ => hb _
    _ = k * c := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Helpers

section ComapHelpers

variable {ι' α : Type} [MeasurableSpace ι'] [MeasurableSpace α] (M : Machine X ι α) {h : ι' → ι}
  (hh : Measurable h) {O : ROracle X}

/-- Playing through a comap is playing the machine: the trajectory is the same. -/
lemma trajF_comap (s : M.S) (θ : ℕ → O.Θ) : ∀ t, (M.comap h hh).trajF O s θ t = M.trajF O s θ t
  | 0 => rfl
  | t + 1 => by
    have ih := trajF_comap s θ t
    by_cases hm : M.trajF O s θ t ∈ M.halt
    · have hm' : (M.comap h hh).trajF O s θ t ∈ (M.comap h hh).halt := by rw [ih]; exact hm
      rw [trajF_succ_of_mem hm', ih, trajF_succ_of_mem hm]
    · have hm' : (M.comap h hh).trajF O s θ t ∉ (M.comap h hh).halt := by rw [ih]; exact hm
      rw [trajF_succ_of_not_mem hm', ih, trajF_succ_of_not_mem hm]

end ComapHelpers

/-! ### The plays of a machine against `O` -/

section Play

variable (M : Machine X ι X)

/-- The expected bill of the first `k` plays from `s` against the oracle `O`. -/
noncomputable def lvalF (O : ROracle X) (b : X → ENNReal) (k : ℕ) (s : M.S) : ENNReal :=
  ∫⁻ θ, M.playF O b k s θ ∂O.seqLaw

/-- The expected bill of the first `k` plays from the input `i` against the oracle `O`. -/
noncomputable def elvalF (O : ROracle X) (b : X → ENNReal) (k : ℕ) (i : ι) : ENNReal :=
  ∫⁻ ω, M.lvalF O b k (M.init i ω) ∂M.μ

variable {O : ROracle X} {b : X → ENNReal} {s : M.S}

lemma measurable_lvalF (hb : Measurable b) (k : ℕ) : Measurable (M.lvalF O b k) :=
  (measurable_playF (O := O) M hb k).lintegral_prod_right'

lemma lvalF_zero : M.lvalF O b 0 s = 0 := by
  simp [lvalF, playF_zero]

lemma lvalF_of_mem (hs : s ∈ M.halt) (k : ℕ) : M.lvalF O b k s = k * b (M.out s) := by
  simp only [lvalF, playF_of_mem M hs, lintegral_const, measure_univ, mul_one]

/-- The one-step recursion: the first observation has the law `O.P`, and the rest of the run faces the same oracle. -/
lemma lvalF_succ (hb : Measurable b) (hs : s ∉ M.halt) (k : ℕ) :
    M.lvalF O b (k + 1) s = b (M.act s) + ∫⁻ a, M.lvalF O b k (M.step s (O.ev a (M.act s))) ∂O.P := by
  have hm : Measurable fun θ => M.playF O b (k + 1) s θ :=
    (measurable_playF M hb (k + 1)).comp (measurable_const.prodMk measurable_id)
  rw [lvalF, ROracle.seqLaw, lintegral_infinitePi_cons O.P hm]
  have : ∀ a, ∫⁻ w, M.playF O b (k + 1) s (consP a w) ∂(Measure.infinitePi fun _ : ℕ => O.P) =
      b (M.act s) + M.lvalF O b k (M.step s (O.ev a (M.act s))) := by
    intro a
    simp_rw [playF_succ_shift M hs, consP_zero, tailP_consP]
    rw [lintegral_const_add_prob]
    rfl
  simp_rw [this]
  rw [lintegral_const_add_prob]

lemma lvalF_mono {k k' : ℕ} (hk : k ≤ k') : M.lvalF O b k s ≤ M.lvalF O b k' s :=
  lintegral_mono fun _ => playF_mono M hk

lemma lvalF_le {c : ENNReal} (hb : ∀ x, b x ≤ c) (k : ℕ) : M.lvalF O b k s ≤ k * c := by
  calc M.lvalF O b k s ≤ ∫⁻ _, (k * c : ENNReal) ∂O.seqLaw := lintegral_mono fun _ => playF_le M hb k
    _ = k * c := by rw [lintegral_const, measure_univ, mul_one]

lemma elvalF_le {c : ENNReal} (hb : ∀ x, b x ≤ c) (k : ℕ) (i : ι) : M.elvalF O b k i ≤ k * c := by
  calc M.elvalF O b k i ≤ ∫⁻ _, (k * c : ENNReal) ∂M.μ := lintegral_mono fun _ => lvalF_le M hb k
    _ = k * c := by rw [lintegral_const, measure_univ, mul_one]

end Play

/-! ### The plays of a composite -/

section Bind

variable {β : Type} [MeasurableSpace β] (M₁ : Machine X ι β) (M₂ : Machine X (ι × β) X) {O : ROracle X}
  {b : X → ENNReal}

lemma bind_lvalF_inr (k : ℕ) (s₂ : M₂.S) : (bind M₁ M₂).lvalF O b k (Sum.inr s₂) = M₂.lvalF O b k s₂ := by
  unfold lvalF playF
  congr 1
  funext θ
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [bind_trajF_inr, bind_playPt_inr]

/-- The first `k` plays of the composite from the state where `M₁` is in `s₁`, the seed of `M₂` integrated, against
the value of `M₁` with the reward `g` of its output, when every `M₂` from `(i, y)` costs at most `g y` in its first
`K ≥ k` plays. -/
theorem bind_lvalF_le (hb : Measurable b) (i : ι) {K : ℕ}
    {g : β → ENNReal} (hg : Measurable g) (h2 : ∀ y, M₂.elvalF O b K (i, y) ≤ g y) (k : ℕ) :
    ∀ (k₁ : ℕ) (s₁ : M₁.S), k ≤ k₁ → k ≤ K →
      ∫⁻ ω₂, (bind M₁ M₂).lvalF O b k (bindNorm M₁ M₂ (s₁, i, ω₂)) ∂M₂.μ ≤ M₁.valF O b (g ∘ M₁.out) k₁ s₁ := by
  induction k with
  | zero => intro k₁ s₁ _ _; simp only [lvalF_zero, lintegral_zero]; exact zero_le
  | succ k ih =>
    intro k₁ s₁ hk hK
    by_cases hs : s₁ ∈ M₁.halt
    · have : ∀ ω₂, (bind M₁ M₂).lvalF O b (k + 1) (bindNorm M₁ M₂ (s₁, i, ω₂)) =
          M₂.lvalF O b (k + 1) (M₂.init (i, M₁.out s₁) ω₂) := fun ω₂ => by
        rw [bindNorm_of_mem M₁ M₂ (x := (s₁, i, ω₂)) hs, bind_lvalF_inr]
      rw [lintegral_congr this, valF_of_mem hs, Function.comp_apply]
      calc ∫⁻ ω₂, M₂.lvalF O b (k + 1) (M₂.init (i, M₁.out s₁) ω₂) ∂M₂.μ
          ≤ M₂.elvalF O b K (i, M₁.out s₁) := lintegral_mono fun ω₂ => lvalF_mono M₂ hK
        _ ≤ g (M₁.out s₁) := h2 _
    · obtain ⟨k₁', rfl⟩ : ∃ k', k₁ = k' + 1 := ⟨k₁ - 1, by omega⟩
      have hstep : ∀ ω₂, (bind M₁ M₂).lvalF O b (k + 1) (bindNorm M₁ M₂ (s₁, i, ω₂)) =
          b (M₁.act s₁) + ∫⁻ a, (bind M₁ M₂).lvalF O b k
            (bindNorm M₁ M₂ (M₁.step s₁ (O.ev a (M₁.act s₁)), i, ω₂)) ∂O.P := by
        intro ω₂
        rw [bindNorm_of_not_mem M₁ M₂ (x := (s₁, i, ω₂)) hs,
          lvalF_succ (bind M₁ M₂) hb (inl_not_mem_inr_image M₁ M₂ _)]
        rfl
      have hobs : Measurable fun p : M₂.Ω × O.Θ => O.ev p.2 (M₁.act s₁) :=
        O.measurable_ev.comp (measurable_snd.prodMk measurable_const)
      have hsm : Measurable fun p : M₂.Ω × O.Θ => M₁.step s₁ (O.ev p.2 (M₁.act s₁)) :=
        M₁.measurable_step.comp (measurable_const.prodMk hobs)
      have hmeas : Measurable fun p : M₂.Ω × O.Θ => (bind M₁ M₂).lvalF O b k
          (bindNorm M₁ M₂ (M₁.step s₁ (O.ev p.2 (M₁.act s₁)), i, p.1)) :=
        (measurable_lvalF (bind M₁ M₂) hb k).comp ((measurable_bindNorm M₁ M₂).comp
          (hsm.prodMk (measurable_const.prodMk measurable_fst)))
      rw [lintegral_congr hstep, lintegral_const_add_prob, valF_succ hb (hg.comp M₁.measurable_out) hs,
        lintegral_lintegral_swap hmeas.aemeasurable]
      exact add_le_add le_rfl (lintegral_mono fun a =>
        ih k₁' (M₁.step s₁ (O.ev a (M₁.act s₁))) (by omega) (by omega))

/-- The first `k` plays of `bind M₁ M₂` against `O` cost at most the expected bill of `M₁` plus `∫ g` over the law of
its output, when every `M₂` from `(i, y)` costs at most `g y` in its first `k` plays. -/
theorem elvalF_bind_le (hb : Measurable b) (k : ℕ) (i : ι)
    {g : β → ENNReal} (hg : Measurable g) (h2 : ∀ y, M₂.elvalF O b k (i, y) ≤ g y) :
    (bind M₁ M₂).elvalF O b k i ≤ M₁.ecostF O b i + ∫⁻ y, g y ∂(M₁.olawF O i) := by
  have hmeas : Measurable fun ω : (bind M₁ M₂).Ω => (bind M₁ M₂).lvalF O b k ((bind M₁ M₂).init i ω) :=
    (measurable_lvalF (bind M₁ M₂) hb k).comp ((bind M₁ M₂).measurable_init_left i)
  rw [← payF_eq hb hg]
  unfold elvalF payF
  change ∫⁻ ω, _ ∂(M₁.μ.prod M₂.μ) ≤ _
  rw [lintegral_prod _ hmeas.aemeasurable]
  refine lintegral_mono fun ω₁ => ?_
  calc ∫⁻ ω₂, (bind M₁ M₂).lvalF O b k ((bind M₁ M₂).init i (ω₁, ω₂)) ∂M₂.μ
      ≤ M₁.valF O b (g ∘ M₁.out) (max k M₁.bound) (M₁.init i ω₁) :=
        bind_lvalF_le M₁ M₂ hb i hg h2 k (max k M₁.bound) (M₁.init i ω₁) (le_max_left _ _) le_rfl
    _ = M₁.valF O b (g ∘ M₁.out) M₁.bound (M₁.init i ω₁) :=
        valF_stable (M₁.haltsWithin_init i ω₁) (le_max_right _ _)

end Bind

/-! ### Two elementary machines -/

section Pure

variable {α : Type} [MeasurableSpace α] [Inhabited X] {g : ι → α} (hg : Measurable g) {O : ROracle X}
  {b : X → ENNReal}

lemma ecostF_pure (i : ι) : (pure (X := X) g hg).ecostF O b i = 0 := by
  unfold ecostF costF
  simp only [show (pure (X := X) g hg).bound = 0 from rfl, Finset.range_zero, Finset.sum_empty, lintegral_zero]

lemma olawF_pure (i : ι) : (pure (X := X) g hg).olawF O i = Measure.dirac (g i) := by
  change Measure.map (fun _ => g i) _ = _
  rw [Measure.map_const, measure_univ, one_smul]

end Pure

lemma elvalF_pure [Inhabited X] {g : ι → X} (hg : Measurable g) {O : ROracle X} {b : X → ENNReal}
    (k : ℕ) (i : ι) : (pure (X := X) g hg).elvalF O b k i = k * b (g i) := by
  simp only [elvalF, lvalF_of_mem (M := pure (X := X) g hg) (Set.mem_univ _)]
  show ∫⁻ _ : Unit, (k : ENNReal) * b (g i) ∂Measure.dirac () = _
  rw [lintegral_const, measure_univ, mul_one]

section Comap

variable {ι' α : Type} [MeasurableSpace ι'] [MeasurableSpace α] (M : Machine X ι α) {h : ι' → ι}
  (hh : Measurable h) {O : ROracle X} {b : X → ENNReal}

@[simp] lemma ecostF_comap (i : ι') : (M.comap h hh).ecostF O b i = M.ecostF O b (h i) := by
  simp only [ecostF, costF, PF, trajF_comap]

@[simp] lemma olawF_comap (i : ι') : (M.comap h hh).olawF O i = M.olawF O (h i) := by
  simp only [olawF, PF, trajF_comap]

end Comap

@[simp] lemma elvalF_comap {ι' : Type} [MeasurableSpace ι'] (M : Machine X ι X) {h : ι' → ι} (hh : Measurable h)
    {O : ROracle X} {b : X → ENNReal} (k : ℕ) (i : ι') :
    (M.comap h hh).elvalF O b k i = M.elvalF O b k (h i) := by
  simp only [elvalF, lvalF, playF, trajF_comap]
  rfl

end Machine

end BcoDim.Lib.Bandit
