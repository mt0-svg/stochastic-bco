/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.N3.Calculus
public import BcoDim.Stage.BatchUla.Chain
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

/-!
# The law of an iterated fixed schedule under a noise sequence

BcoDim/Lib/Bandit/N3/Bind.lean compares a composite `bind M₁ M₂` under a noise sequence `N` with `M₁` through bounds on `M₂` that
hold for every sequence of a shift-closed class, since in general `M₁` halts at a random time. When every run of
`M₁` reads exactly `k₀` rounds (a count `rem` of the reads left, `0` exactly on the halted states and lowered by one
at each step), `M₂` runs under `shiftN^[k₀] N` and the comparison is an equality (`bind_valN_exact`,
`payN_bind_exact`). A fixed schedule of `n` reads (`fixedRead`, BcoDim/Lib/Bandit/FixedRead.lean) is such a machine, with
`rem s = n - s.1` (`lintegral_olawN_andThen_fixedRead`).

Iterated, `m` runs of one fixed schedule `R` of `n` reads under `N` are the path of the step map
`(y, (ω, z)) ↦ g (y, ω) (fixedHist ℓ pt n (y, ω) z)` (`fixedStep`) under the product of the laws
`ν ⊗ noiseOf (shiftN^[n k] N)`, `k < m` (`runLaw`, `lintegral_olawN_iter_fixedRead`): the runs read disjoint blocks
of rounds, whose noises are independent with laws that may differ from block to block.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open BcoDim.Lib.Bandit

namespace BcoDim.Stage.N3

open BcoDim BcoDim.Lib.Bandit.Machine BcoDim.Stage

/-! ### Paths read from the first step -/

section PathCons

variable {Q Ξ : Type} (S : Q → Ξ → Q)

theorem init_cons {m : ℕ} (ξ : Ξ) (ω : Fin (m + 1) → Ξ) :
    (Fin.init (Fin.cons ξ ω : Fin (m + 2) → Ξ) : Fin (m + 1) → Ξ) =
      (Fin.cons ξ (Fin.init ω : Fin m → Ξ) : Fin (m + 1) → Ξ) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · simp only [Fin.init, Fin.cons_succ]
    rfl

/-- The first step of a path, then the rest. -/
theorem pathMap_cons : ∀ (m : ℕ) (q : Q) (ξ : Ξ) (ω : Fin m → Ξ),
    pathMap S (m + 1) q (Fin.cons ξ ω) = pathMap S m (S q ξ) ω
  | 0, q, ξ, ω => rfl
  | m + 1, q, ξ, ω => by
    have ih := pathMap_cons m q ξ (Fin.init ω)
    have h2 : (Fin.cons ξ ω : Fin (m + 2) → Ξ) (Fin.last (m + 1)) = ω (Fin.last m) := by
      rw [← Fin.succ_last, Fin.cons_succ]
    have e : pathMap S (m + 1 + 1) q (Fin.cons ξ ω) =
        S (pathMap S (m + 1) q (Fin.init (Fin.cons ξ ω : Fin (m + 2) → Ξ)))
          ((Fin.cons ξ ω : Fin (m + 2) → Ξ) (Fin.last (m + 1))) := rfl
    rw [e, init_cons, ih, h2]
    rfl

end PathCons

/-! ### A machine of a known number of reads, then any machine -/

section Exact

variable {X ι β γ : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace β] [MeasurableSpace γ]
  (M₁ : Machine X ι β) (M₂ : Machine X (ι × β) γ) {ℓ : X → ℝ} {b : X → ℝ≥0∞}

/-- The composite from a state of `M₁` with `k₁` reads left: the value of `M₁` with the reward of `M₂` run under the
laws shifted by `k₁`. -/
theorem bind_valN_exact (rem : M₁.S → ℕ) (hrem0 : ∀ s, s ∈ M₁.halt ↔ rem s = 0)
    (hrem1 : ∀ s a, s ∉ M₁.halt → rem (M₁.step s a) + 1 = rem s) (hℓ : Measurable ℓ) (hb : Measurable b)
    {F : (bind M₁ M₂).S → ℝ≥0∞} (hF : Measurable F) (i : ι) :
    ∀ (k₁ : ℕ) (N : NoiseSeq) (s₁ : M₁.S) (k : ℕ), rem s₁ = k₁ → k₁ + M₂.bound ≤ k →
      ∫⁻ ω₂, (bind M₁ M₂).valN N ℓ b F k (bindNorm M₁ M₂ (s₁, i, ω₂)) ∂M₂.μ =
        M₁.valN N ℓ b
          ((fun y => ∫⁻ ω₂, M₂.valN (shiftN^[k₁] N) ℓ b (F ∘ Sum.inr) M₂.bound (M₂.init (i, y) ω₂) ∂M₂.μ) ∘
            M₁.out) k₁ s₁ := by
  have hgm : ∀ N' : NoiseSeq, Measurable fun y : β =>
      ∫⁻ ω₂, M₂.valN N' ℓ b (F ∘ Sum.inr) M₂.bound (M₂.init (i, y) ω₂) ∂M₂.μ := fun N' =>
    ((measurable_valN hℓ hb (hF.comp measurable_inr) _).comp (M₂.measurable_init.comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))).lintegral_prod_right'
  intro k₁
  induction k₁ with
  | zero =>
    intro N s₁ k h hk
    have hs : s₁ ∈ M₁.halt := (hrem0 s₁).2 h
    have e : ∀ ω₂, (bind M₁ M₂).valN N ℓ b F k (bindNorm M₁ M₂ (s₁, i, ω₂)) =
        M₂.valN N ℓ b (F ∘ Sum.inr) M₂.bound (M₂.init (i, M₁.out s₁) ω₂) := fun ω₂ =>
      bind_valN_of_mem M₁ M₂ (x := (s₁, i, ω₂)) hs (by omega)
    rw [lintegral_congr e, valN_of_mem hs]
    rfl
  | succ k₁ ih =>
    intro N s₁ k h hk
    have hs : s₁ ∉ M₁.halt := fun h' => by rw [(hrem0 s₁).1 h'] at h; omega
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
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
    rw [lintegral_congr hstep, lintegral_const_add_prob, valN_succ hℓ hb ((hgm _).comp M₁.measurable_out) hs,
      lintegral_lintegral_swap hmeas.aemeasurable]
    congr 1
    refine lintegral_congr fun a => ?_
    have h' : rem (M₁.step s₁ (ℓ (M₁.act s₁) + a)) = k₁ := by
      have := hrem1 s₁ (ℓ (M₁.act s₁) + a) hs
      omega
    rw [ih (shiftN N) _ k' h' (by omega), ← Function.iterate_succ_apply]

/-- `M₁` of exactly `k₀ ≤ bound` reads from every start, then `M₂`: `M₂` runs under the laws shifted by `k₀`. -/
theorem payN_bind_exact (rem : M₁.S → ℕ) (hrem0 : ∀ s, s ∈ M₁.halt ↔ rem s = 0)
    (hrem1 : ∀ s a, s ∉ M₁.halt → rem (M₁.step s a) + 1 = rem s) {k₀ : ℕ}
    (hinit : ∀ i ω, rem (M₁.init i ω) = k₀) (hk₀ : k₀ ≤ M₁.bound) (hℓ : Measurable ℓ) (hb : Measurable b)
    {G : γ → ℝ≥0∞} (hG : Measurable G) (i : ι) (N : NoiseSeq) :
    (bind M₁ M₂).payN N ℓ b G i = M₁.payN N ℓ b (fun y => M₂.payN (shiftN^[k₀] N) ℓ b G (i, y)) i := by
  have hF : Measurable (G ∘ (bind M₁ M₂).out) := hG.comp (bind M₁ M₂).measurable_out
  have hmeas : Measurable fun ω : (bind M₁ M₂).Ω =>
      (bind M₁ M₂).valN N ℓ b (G ∘ (bind M₁ M₂).out) (bind M₁ M₂).bound ((bind M₁ M₂).init i ω) :=
    (measurable_valN hℓ hb hF _).comp ((bind M₁ M₂).measurable_init_left i)
  unfold payN
  change ∫⁻ ω, _ ∂(M₁.μ.prod M₂.μ) = _
  rw [lintegral_prod _ hmeas.aemeasurable]
  refine lintegral_congr fun ω₁ => ?_
  rw [bind_valN_exact M₁ M₂ rem hrem0 hrem1 hℓ hb hF i k₀ N (M₁.init i ω₁) _ (hinit i ω₁)
    (show k₀ + M₂.bound ≤ M₁.bound + M₂.bound by omega)]
  have hs : M₁.HaltsWithin (M₁.init i ω₁) M₁.bound := M₁.haltsWithin_init i ω₁
  have hk : M₁.HaltsWithin (M₁.init i ω₁) k₀ := by
    clear hmeas hF
    have key : ∀ (j : ℕ) (s : M₁.S), rem s = j → M₁.HaltsWithin s j := by
      intro j
      induction j with
      | zero => intro s h; exact haltsWithin_zero.2 ((hrem0 s).2 h)
      | succ j ihj =>
        intro s h
        by_cases hs' : s ∈ M₁.halt
        · exact (haltsWithin_zero.2 hs').mono (Nat.zero_le _)
        · intro y
          rw [feed_succ_shift hs']
          exact ihj _ (by have := hrem1 s (y 0) hs'; omega) (tailSeq y)
    exact key k₀ _ (hinit i ω₁)
  rw [valN_stable hk hk₀]
  rfl

end Exact

/-! ### Fixed schedules -/

section FixedRead

variable {X ι β Ω : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace β] [MeasurableSpace Ω]
  {ℓ : X → ℝ}

/-- The law of the output of `andThen R M₂` for a fixed schedule `R` of `n` reads: `M₂` runs from the output of `R`
under the laws shifted by `n`. -/
theorem lintegral_olawN_andThen_fixedRead (ν : Measure Ω) [IsProbabilityMeasure ν] (n : ℕ)
    {pt : ℕ → ι × Ω → X} (hpt : ∀ t, Measurable (pt t)) {g : ι × Ω → (ℕ → ℝ) → β}
    (hg : Measurable fun p : (ι × Ω) × (ℕ → ℝ) => g p.1 p.2) {α : Type} [MeasurableSpace α]
    (M₂ : Machine X β α) (hℓ : Measurable ℓ) {G : α → ℝ≥0∞} (hG : Measurable G) (i : ι) (N : NoiseSeq) :
    ∫⁻ y, G y ∂((andThen (fixedRead ν n hpt hg) M₂).olawN N ℓ i) =
      ∫⁻ y, (∫⁻ y', G y' ∂(M₂.olawN (shiftN^[n] N) ℓ y)) ∂((fixedRead ν n hpt hg).olawN N ℓ i) := by
  have hg2 : Measurable fun y => ∫⁻ y', G y' ∂(M₂.olawN (shiftN^[n] N) ℓ y) := measurable_lintegral_olawN M₂ hℓ hG
  have h := payN_bind_exact (fixedRead ν n hpt hg) (M₂.comap Prod.snd measurable_snd)
    (fun s => n - s.1) (fun s => by show n ≤ s.1 ↔ n - s.1 = 0; omega)
    (fun s a hs => by
      have hs' : ¬ n ≤ s.1 := hs
      show n - (s.1 + 1) + 1 = n - s.1
      omega)
    (k₀ := n) (fun i ω => by show n - 0 = n; omega) le_rfl hℓ (b := fun _ => 0) measurable_const hG i N
  rw [payN_zero_bill hℓ hG] at h
  rw [h]
  have e : (fun y => (M₂.comap Prod.snd measurable_snd).payN (shiftN^[n] N) ℓ (fun _ => 0) G (i, y)) =
      fun y => ∫⁻ y', G y' ∂(M₂.olawN (shiftN^[n] N) ℓ y) := by
    funext y
    rw [payN_zero_bill hℓ hG, olawN_comap]
  rw [e, payN_zero_bill hℓ hg2]

end FixedRead

/-! ### Iterated fixed schedules -/

section Iter

variable {X Y Ω : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]

/-- One run of a fixed schedule of `n` reads, as a map of its input, its seed and its noise. -/
noncomputable def fixedStep (n : ℕ) (pt : ℕ → Y × Ω → X) (g : Y × Ω → (ℕ → ℝ) → Y) (ℓ : X → ℝ) (y : Y)
    (p : Ω × (ℕ → ℝ)) : Y :=
  g (y, p.1) (fixedHist ℓ pt n (y, p.1) p.2)

theorem measurable_fixedStep (n : ℕ) {pt : ℕ → Y × Ω → X} (hpt : ∀ t, Measurable (pt t))
    {g : Y × Ω → (ℕ → ℝ) → Y} (hg : Measurable fun p : (Y × Ω) × (ℕ → ℝ) => g p.1 p.2) {ℓ : X → ℝ}
    (hℓ : Measurable ℓ) : Measurable fun q : Y × (Ω × (ℕ → ℝ)) => fixedStep n pt g ℓ q.1 q.2 := by
  have h1 : Measurable fun q : Y × (Ω × (ℕ → ℝ)) => ((q.1, q.2.1) : Y × Ω) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  exact hg.comp (h1.prodMk ((measurable_fixedHist hℓ hpt n).comp (h1.prodMk (measurable_snd.comp measurable_snd))))

/-- The law of run `k`: the seed and the noise of the rounds from `n k` on. -/
noncomputable def runLaw (ν : Measure Ω) (n : ℕ) (N : NoiseSeq) (k : ℕ) : Measure (Ω × (ℕ → ℝ)) :=
  ν.prod (noiseOf (shiftN^[n * k] N))

instance (ν : Measure Ω) [IsProbabilityMeasure ν] (n : ℕ) (N : NoiseSeq) (k : ℕ) :
    IsProbabilityMeasure (runLaw ν n N k) := by
  unfold runLaw; infer_instance

theorem runLaw_succ (ν : Measure Ω) (n : ℕ) (N : NoiseSeq) (k : ℕ) :
    runLaw ν n N (k + 1) = runLaw ν n (shiftN^[n] N) k := by
  unfold runLaw
  rw [show n * (k + 1) = n * k + n by ring, Function.iterate_add_apply]

variable [Inhabited X]

/-- `m` runs of a fixed schedule of `n` reads under `N`: the path of `fixedStep` under the product of the laws of
the runs. -/
theorem lintegral_olawN_iter_fixedRead (ν : Measure Ω) [IsProbabilityMeasure ν] (n : ℕ)
    {pt : ℕ → Y × Ω → X} (hpt : ∀ t, Measurable (pt t)) {g : Y × Ω → (ℕ → ℝ) → Y}
    (hg : Measurable fun p : (Y × Ω) × (ℕ → ℝ) => g p.1 p.2) {ℓ : X → ℝ} (hℓ : Measurable ℓ) {F : Y → ℝ≥0∞}
    (hF : Measurable F) :
    ∀ (m : ℕ) (N : NoiseSeq) (y : Y),
      ∫⁻ y', F y' ∂((iter (fixedRead ν n hpt hg) m).olawN N ℓ y) =
        ∫⁻ ω, F (pathMap (fixedStep n pt g ℓ) m y ω) ∂(Measure.pi fun k : Fin m => runLaw ν n N k) := by
  have hS := measurable_fixedStep n hpt hg hℓ
  intro m
  induction m with
  | zero =>
    intro N y
    rw [olawN_iter_zero, lintegral_dirac' _ hF]
    simp only [pathMap, lintegral_const, measure_univ, mul_one]
  | succ m ih =>
    intro N y
    show ∫⁻ y', F y' ∂((andThen (fixedRead ν n hpt hg) (iter (fixedRead ν n hpt hg) m)).olawN N ℓ y) = _
    rw [lintegral_olawN_andThen_fixedRead ν n hpt hg _ hℓ hF y N]
    have hG : Measurable fun y' => ∫⁻ y'', F y'' ∂((iter (fixedRead ν n hpt hg) m).olawN (shiftN^[n] N) ℓ y') :=
      measurable_lintegral_olawN _ hℓ hF
    rw [lintegral_olawN_fixedRead ν n hpt hg hℓ y hG]
    simp_rw [ih (shiftN^[n] N)]
    -- the product over the runs, split at the first run
    have he := (measurePreserving_piFinSuccAbove (fun k : Fin (m + 1) => runLaw ν n N k) 0).symm
    rw [← he.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
      (fun ω => F (pathMap (fixedStep n pt g ℓ) (m + 1) y ω))]
    have hrest : (Measure.pi fun j : Fin m => runLaw ν n N ((0 : Fin (m + 1)).succAbove j)) =
        Measure.pi fun k : Fin m => runLaw ν n (shiftN^[n] N) k := by
      congr 1
      funext j
      rw [Fin.succAbove_zero, Fin.val_succ]
      exact runLaw_succ ν n N j
    have hK : Measurable fun q : (Ω × (ℕ → ℝ)) × (Fin m → Ω × (ℕ → ℝ)) =>
        F (pathMap (fixedStep n pt g ℓ) m (fixedStep n pt g ℓ y q.1) q.2) :=
      hF.comp ((measurable_pathMap _ hS m).comp
        ((hS.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))
    have e : ∀ q : (Ω × (ℕ → ℝ)) × (Fin m → Ω × (ℕ → ℝ)),
        F (pathMap (fixedStep n pt g ℓ) (m + 1) y
          ((MeasurableEquiv.piFinSuccAbove (fun _ => Ω × (ℕ → ℝ)) 0).symm q)) =
        F (pathMap (fixedStep n pt g ℓ) m (fixedStep n pt g ℓ y q.1) q.2) := by
      intro q
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
        Fin.insertNth_zero']
      rw [pathMap_cons]
    simp_rw [e]
    rw [hrest, lintegral_prod _ hK.aemeasurable]
    have h0 : runLaw ν n N ((0 : Fin (m + 1)) : ℕ) = ν.prod (noiseOf N) := by
      simp only [runLaw, Fin.val_zero, mul_zero, Function.iterate_zero, id_eq]
    have hK2 : Measurable fun x : Ω × (ℕ → ℝ) => ∫⁻ ω', F (pathMap (fixedStep n pt g ℓ) m
        (fixedStep n pt g ℓ y x) ω') ∂(Measure.pi fun k : Fin m => runLaw ν n (shiftN^[n] N) k) :=
      hK.lintegral_prod_right'
    dsimp only
    rw [h0, lintegral_prod (fun x : Ω × (ℕ → ℝ) => ∫⁻ ω', F (pathMap (fixedStep n pt g ℓ) m
        (fixedStep n pt g ℓ y x) ω') ∂(Measure.pi fun k : Fin m => runLaw ν n (shiftN^[n] N) k))
      hK2.aemeasurable]
    rfl

end Iter

end BcoDim.Stage.N3
