/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.RunInv

@[expose] public section

/-!
# The run of Theorem 6.2 of the paper stays good, with probability

A union bound through the machine of RunM.lean, written as a potential of bill `0` (Pot.lean): from a state with
`t` stages left, the potential is `min 1 (t p_st + (N_tot - c) δ_L)` when the state is good (`RGood`, and stage `K`
within reach: `K ≤ k + t`), and `1` otherwise; inside a peel with `s` slots left, it is the same bound when the peel
is good (`PGood`, stage `K` within reach after the step, and the peel stopped or `N ≤ j + s`), with the calls `c`
of the peel. A stage fails with probability at most `p_st`, a call of the oracle with probability at most `δ_L`, and
each of them spends its share of the bound. Since a good peel
never reaches the cap of `N_tot` calls (`calls_lt_of_pgood`), a good peel has stopped after its `N ≥ N_tot` slots,
and the step that follows is good (`runPot_finish`). The bounds of one transition are stated on their own, so that
the potential of the bill (RunCost.lean) uses them as well.

After the `K` stages from the state at the start, the run is alive at stage `K` with the invariant
`NInv` of CountPath.lean, off an event of probability at most `K p_st + N_tot δ_L`. The event is measurable when
`Φ` is (`measurableSet_runEnd`), which turns the bound on the mean of its indicator into a probability.

`runM_goodN`: the same bound under every noise sequence of the class N3, when the stage and the oracle meet their
bounds under every noise sequence of the class (`peelPot_slotN`, `runPot_stageN` through `PotLeN`); the bounds of
one transition are stated under one noise sequence (`lintegral_peelPot_callN`, `lintegral_runPot_stageN`), and
their Gaussian cases keep the former names.
-/

open MeasureTheory RealInnerProductSpace Submodule
open scoped ENNReal

namespace BcoDim.Oct30.Count

open BcoDim.Oct30

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {m N : ℕ}

attribute [local instance] inhabE

section Facts

variable (P : OctParams)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma rk_callUpd (a : PeelSt E m N × (Bool × E)) : rk (pr (callUpd a)) = rk (pr a.1) := by
  unfold callUpd; split_ifs <;> rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma rcalls_callUpd (a : PeelSt E m N × (Bool × E)) : rcalls (pr (callUpd a)) = rcalls (pr a.1) + 1 := by
  unfold callUpd; split_ifs <;> rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma done_or_j_callUpd (a : PeelSt E m N × (Bool × E)) :
    pdone (callUpd a) = true ∨ pj (callUpd a) = pj a.1 + 1 := by
  unfold callUpd; split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

omit [MeasurableSpace E] [BorelSpace E] in
lemma rcalls_finish (p : PeelSt E m N) : rcalls (finish P p) = rcalls (pr p) := by
  unfold finish; split_ifs <;> rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma rcalls_peelInit (a : RunSt E m × E) : rcalls (pr (peelInit (N := N) P a)) = rcalls a.1 := rfl

end Facts

section Pots

variable (P : OctParams) (Φ : E → ℝ) (grad : E → E) (fs : ℝ) (x0 u w0 : E) (Kout : Set E) (pst δL : ℝ≥0∞)

/-- The share of the bound left: `t p_st + (N_tot - c) δ_L`. -/
noncomputable def budget (t c : ℕ) : ℝ≥0∞ := (t : ℝ≥0∞) * pst + ((P.Ntot - c : ℕ) : ℝ≥0∞) * δL

/-- A good state with `t` stages left. -/
def RGoodT (t : ℕ) (r : RunSt E m) : Prop := RGood P Φ fs x0 u w0 r ∧ P.K ≤ rk r + t

/-- A good peel of a stage with `t` stages left after it, with `s` slots left. -/
def PGoodT (t s : ℕ) (p : PeelSt E m N) : Prop :=
  PGood P Φ grad fs x0 u w0 Kout p ∧ P.K ≤ rk (pr p) + 1 + t ∧ (pdone p = true ∨ N ≤ pj p + s)

open Classical in
/-- The potential of a state with `t` stages left. -/
noncomputable def runPot (t : ℕ) (r : RunSt E m) : ℝ≥0∞ :=
  if RGoodT P Φ fs x0 u w0 t r then min 1 (budget P pst δL t (rcalls r)) else 1

open Classical in
/-- The potential of a peel state with `t` stages left after the stage and `s` slots left. -/
noncomputable def peelPot (t s : ℕ) (p : PeelSt E m N) : ℝ≥0∞ :=
  if PGoodT P Φ grad fs x0 u w0 Kout t s p then min 1 (budget P pst δL t (rcalls (pr p))) else 1

/-- The state at the end: alive at stage `K`, with the invariant `NInv`. -/
def RunEnd (r : RunSt E m) : Prop :=
  rdead r = false ∧ rk r = P.K ∧ NInv Φ fs P.γa P.G P.D P.R x0 u P.K (rx r) (rxm r) (rz r) (rs r)

end Pots

section Arith

variable {P : OctParams} {pst δL : ℝ≥0∞}

lemma budget_succ (t c : ℕ) : pst + budget P pst δL t c = budget P pst δL (t + 1) c := by
  unfold budget; push_cast; ring

lemma budget_call {c : ℕ} (hc : c < P.Ntot) (t : ℕ) : δL + budget P pst δL t (c + 1) = budget P pst δL t c := by
  unfold budget
  have e : P.Ntot - c = (P.Ntot - (c + 1)) + 1 := by omega
  rw [e]; push_cast; ring

lemma budget_mono {t t' : ℕ} (h : t ≤ t') (c : ℕ) : budget P pst δL t c ≤ budget P pst δL t' c := by
  unfold budget
  gcongr

lemma lintegral_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ≥0∞}
    (hf : ∀ x, f x ≤ 1) : ∫⁻ x, f x ∂μ ≤ 1 :=
  (lintegral_mono hf).trans (by rw [lintegral_const, measure_univ, one_mul])

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma rp_ecostN_zero {ι β : Type} [MeasurableSpace ι] [MeasurableSpace β] (M : Machine E ι β) (Nz : NoiseSeq)
    {ℓ : E → ℝ} (i : ι) : M.ecostN Nz ℓ (fun _ => 0) i = 0 := by
  simp [Machine.ecostN, Machine.cost_eq_costN, Machine.costN_zero_bill]

end Arith

section Path

variable {P : OctParams} {Φ : E → ℝ} {grad : E → E} {fs : ℝ} {x0 u w0 : E} {Kout : Set E} {pst δL : ℝ≥0∞}
  {ℓ : E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma runPot_le_one (t : ℕ) (r : RunSt E m) : runPot P Φ fs x0 u w0 pst δL t r ≤ 1 := by
  unfold runPot; split_ifs
  · exact min_le_left _ _
  · exact le_rfl

omit [MeasurableSpace E] [BorelSpace E] in
lemma peelPot_le_one (t s : ℕ) (p : PeelSt E m N) : peelPot P Φ grad fs x0 u w0 Kout pst δL t s p ≤ 1 := by
  unfold peelPot; split_ifs
  · exact min_le_left _ _
  · exact le_rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma runPot_of {t : ℕ} {r : RunSt E m} (h : RGoodT P Φ fs x0 u w0 t r) :
    runPot P Φ fs x0 u w0 pst δL t r = min 1 (budget P pst δL t (rcalls r)) := by
  unfold runPot; rw [ite_eq_left h]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma runPot_of_not {t : ℕ} {r : RunSt E m} (h : ¬ RGoodT P Φ fs x0 u w0 t r) :
    runPot P Φ fs x0 u w0 pst δL t r = 1 := by
  unfold runPot; rw [ite_eq_right h]

omit [MeasurableSpace E] [BorelSpace E] in
lemma peelPot_of {t s : ℕ} {p : PeelSt E m N} (h : PGoodT P Φ grad fs x0 u w0 Kout t s p) :
    peelPot P Φ grad fs x0 u w0 Kout pst δL t s p = min 1 (budget P pst δL t (rcalls (pr p))) := by
  unfold peelPot; rw [ite_eq_left h]

omit [MeasurableSpace E] [BorelSpace E] in
lemma peelPot_of_not {t s : ℕ} {p : PeelSt E m N} (h : ¬ PGoodT P Φ grad fs x0 u w0 Kout t s p) :
    peelPot P Φ grad fs x0 u w0 Kout pst δL t s p = 1 := by
  unfold peelPot; rw [ite_eq_right h]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A stopped or dead peel: nothing happens. -/
lemma peelPot_id_le {p : PeelSt E m N} (hdd : rdead (pr p) = true ∨ pdone p = true) (t s : ℕ) :
    peelPot P Φ grad fs x0 u w0 Kout pst δL t s p ≤ peelPot P Φ grad fs x0 u w0 Kout pst δL t (s + 1) p := by
  by_cases hg : PGoodT P Φ grad fs x0 u w0 Kout t (s + 1) p
  · obtain ⟨h, hK, hd⟩ := hg
    have hdone : pdone p = true := by
      rcases hdd with hdead | hdone
      · rw [h.core.alive] at hdead; exact absurd hdead Bool.false_ne_true
      · exact hdone
    rw [peelPot_of ⟨h, hK, hd⟩, peelPot_of ⟨h, hK, Or.inl hdone⟩]
  · rw [peelPot_of_not hg]; exact peelPot_le_one t s _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A skipped stage: nothing happens. -/
lemma runPot_skip_le {r : RunSt E m} (hr : rdead r = true ∨ P.K ≤ rk r) (t : ℕ) :
    runPot P Φ fs x0 u w0 pst δL t r ≤ runPot P Φ fs x0 u w0 pst δL (t + 1) r := by
  by_cases hg : RGoodT P Φ fs x0 u w0 (t + 1) r
  · obtain ⟨h, hK⟩ := hg
    have hkK : P.K ≤ rk r := by
      rcases hr with hd | hk
      · rw [h.alive] at hd; exact absurd hd Bool.false_ne_true
      · exact hk
    rw [runPot_of ⟨h, by omega⟩, runPot_of ⟨h, hK⟩]
    exact min_le_min_left _ (budget_mono (Nat.le_succ t) _)
  · rw [runPot_of_not hg]; exact runPot_le_one t _

variable (hp : PathHyp Φ grad fs P.γa P.G P.D P.R 0.001 0.0085 P.K x0 u)
include hp

omit [MeasurableSpace E] [BorelSpace E] in
/-- The step after the peel: a good peel with no slot left has stopped, and gives a good state. -/
lemma runPot_finish (hm : P.K + 2 ≤ m) (hNt : P.Ntot ≤ N) (t : ℕ) (p : PeelSt E m N) :
    runPot P Φ fs x0 u w0 pst δL t (finish P p) ≤ peelPot P Φ grad fs x0 u w0 Kout pst δL t 0 p := by
  by_cases hg : PGoodT P Φ grad fs x0 u w0 Kout t 0 p
  · obtain ⟨h, hK, hd⟩ := hg
    have hdn : pdone p = true := by
      rcases hd with hd | hd
      · exact hd
      · by_contra hne
        have hc := calls_lt_of_pgood hp h (by simpa using hne)
        have := h.j_le
        omega
    obtain ⟨hr, hk⟩ := rgood_finish hp hm h hdn
    rw [peelPot_of ⟨h, hK, hd⟩, runPot_of ⟨hr, by omega⟩, rcalls_finish]
  · rw [peelPot_of_not hg]; exact runPot_le_one t _

omit [MeasurableSpace E] [BorelSpace E] in
/-- A small point: the peel stops. -/
lemma peelPot_setDone_le {p : PeelSt E m N} (hdd : ¬ (rdead (pr p) = true ∨ pdone p = true))
    (hs : P.D * ‖peelPoint P p‖ ≤ P.τ0 / 8) (t s : ℕ) :
    peelPot P Φ grad fs x0 u w0 Kout pst δL t s (setDone p) ≤
      peelPot P Φ grad fs x0 u w0 Kout pst δL t (s + 1) p := by
  by_cases hg : PGoodT P Φ grad fs x0 u w0 Kout t (s + 1) p
  · obtain ⟨h, hK, hd⟩ := hg
    have hdn : pdone p = false := by simpa using (not_or.mp hdd).2
    have h' := pgood_setDone hp.pos_G hp.u_norm h hdn hs
    rw [peelPot_of ⟨h, hK, hd⟩, peelPot_of (p := setDone p) ⟨h', hK, Or.inl rfl⟩]
    rfl
  · rw [peelPot_of_not hg]; exact peelPot_le_one t s _

omit [MeasurableSpace E] [BorelSpace E] in
/-- The cap: never reached by a good peel. -/
lemma peelPot_setDead_le {p : PeelSt E m N} (hdd : ¬ (rdead (pr p) = true ∨ pdone p = true))
    (hc : P.Ntot ≤ rcalls (pr p)) (t s : ℕ) :
    peelPot P Φ grad fs x0 u w0 Kout pst δL t s (setDead p) ≤
      peelPot P Φ grad fs x0 u w0 Kout pst δL t (s + 1) p := by
  by_cases hg : PGoodT P Φ grad fs x0 u w0 Kout t (s + 1) p
  · obtain ⟨h, hK, hd⟩ := hg
    have hdn : pdone p = false := by simpa using (not_or.mp hdd).2
    have := calls_lt_of_pgood hp h hdn
    omega
  · rw [peelPot_of_not hg]; exact peelPot_le_one t s _

omit [BorelSpace E] in
/-- A call of the oracle spends `δ_L` of the bound. -/
lemma lintegral_peelPot_callN (O : Machine E E (Bool × E)) {Dir : Set E} (Nz : NoiseSeq) (hNt : P.Ntot ≤ N)
    (hO : ∀ g ∈ Dir, O.olawN Nz ℓ g {o | ¬ OracleGood P u Kout g o} ≤ δL)
    (hOb : ∀ g, O.olawN Nz ℓ g {o | ¬ (o.1 = true → ‖o.2‖ ≤ 2 * P.D ∧ P.τ1 - P.τ0 / 8 < ⟪g, o.2⟫)} = 0)
    (hDir : ∀ g : E, ⟪x0, g⟫ = 0 → ⟪w0, g⟫ = 0 → g ∈ Dir) {p : PeelSt E m N}
    (hdd : ¬ (rdead (pr p) = true ∨ pdone p = true)) (t s : ℕ) :
    ∫⁻ o, peelPot P Φ grad fs x0 u w0 Kout pst δL t s (callUpd (p, o)) ∂(O.olawN Nz ℓ (peelPoint P p)) ≤
      peelPot P Φ grad fs x0 u w0 Kout pst δL t (s + 1) p := by
  have hG := hp.pos_G
  by_cases hg : PGoodT P Φ grad fs x0 u w0 Kout t (s + 1) p
  · obtain ⟨h, hK, hd⟩ := hg
    have hdn : pdone p = false := by simpa using (not_or.mp hdd).2
    have hc := calls_lt_of_pgood hp h hdn
    have hξ := peelPoint_mem hG h
    have hdir : peelPoint P p ∈ Dir :=
      hDir _ (inner_right_of_mem_orthogonal h.core.x0_mem hξ) (inner_right_of_mem_orthogonal h.core.w0_mem hξ)
    set A : Set (Bool × E) := {o | ¬ OracleGood P u Kout (peelPoint P p) o} ∪
      {o | ¬ (o.1 = true → ‖o.2‖ ≤ 2 * P.D ∧ P.τ1 - P.τ0 / 8 < ⟪peelPoint P p, o.2⟫)} with hA
    have hμA : O.olawN Nz ℓ (peelPoint P p) A ≤ δL := by
      refine (measure_union_le _ _).trans ?_
      rw [hOb (peelPoint P p), add_zero]
      exact hO _ hdir
    have hoff : ∀ o, o ∉ A → peelPot P Φ grad fs x0 u w0 Kout pst δL t s (callUpd (p, o)) ≤
        budget P pst δL t (rcalls (pr p) + 1) := by
      intro o ho
      simp only [hA, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at ho
      have h' := pgood_callUpd hp hNt h hdn ho.1 ho.2
      have hK' : P.K ≤ rk (pr (callUpd (p, o))) + 1 + t := by rw [rk_callUpd]; exact hK
      have hd' : pdone (callUpd (p, o)) = true ∨ N ≤ pj (callUpd (p, o)) + s := by
        rcases done_or_j_callUpd (p, o) with hd'' | hj
        · exact Or.inl hd''
        · right
          rw [hj]
          rcases hd with hd | hd
          · rw [hdn] at hd; exact absurd hd Bool.false_ne_true
          · simp only at hd ⊢; omega
      rw [peelPot_of ⟨h', hK', hd'⟩, rcalls_callUpd]
      exact min_le_right _ _
    calc ∫⁻ o, peelPot P Φ grad fs x0 u w0 Kout pst δL t s (callUpd (p, o)) ∂(O.olawN Nz ℓ (peelPoint P p))
        ≤ min 1 (δL + budget P pst δL t (rcalls (pr p) + 1)) :=
          lintegral_le_min _ (fun o => peelPot_le_one t s _) hoff hμA
      _ = peelPot P Φ grad fs x0 u w0 Kout pst δL t (s + 1) p := by
          rw [budget_call hc, peelPot_of ⟨h, hK, hd⟩]
  · rw [peelPot_of_not hg]
    exact lintegral_le_one _ fun o => peelPot_le_one t s _

omit [BorelSpace E] in
/-- A live stage spends `p_st` of the bound, then its peel starts good. -/
lemma lintegral_runPot_stageN (hu : u ∈ Kout) (St : Machine E E E) (Nz : NoiseSeq)
    (hSt : ∀ r : RunSt E m, RGood P Φ fs x0 u w0 r → rk r < P.K →
      St.olawN Nz ℓ (center P r) {xb | ¬ SGood P grad Kout (center P r) (fspan (re r)) xb} ≤ pst)
    {r : RunSt E m} (hr : ¬ (rdead r = true ∨ P.K ≤ rk r)) (t : ℕ) :
    ∫⁻ xb, peelPot P Φ grad fs x0 u w0 Kout pst δL t N (peelInit (N := N) P (r, xb)) ∂(St.olawN Nz ℓ (center P r)) ≤
      runPot P Φ fs x0 u w0 pst δL (t + 1) r := by
  have hG := hp.pos_G
  by_cases hg : RGoodT P Φ fs x0 u w0 (t + 1) r
  · obtain ⟨h, hK⟩ := hg
    have hkK : rk r < P.K := Nat.lt_of_not_le (not_or.mp hr).2
    have hoff : ∀ xb, xb ∉ {xb | ¬ SGood P grad Kout (center P r) (fspan (re r)) xb} →
        peelPot P Φ grad fs x0 u w0 Kout pst δL t N (peelInit (N := N) P (r, xb)) ≤ budget P pst δL t (rcalls r) := by
      intro xb hxb
      simp only [Set.mem_ofPred_eq, not_not] at hxb
      have h' := pgood_init (N := N) hG hu h hkK hxb
      have hpr := pr_peelInit (N := N) (P := P) h.alive hxb.2.2
      have hK' : P.K ≤ rk (pr (peelInit (N := N) P (r, xb))) + 1 + t := by rw [hpr]; omega
      have hd' : pdone (peelInit (N := N) P (r, xb)) = true ∨ N ≤ pj (peelInit (N := N) P (r, xb)) + N :=
        Or.inr (Nat.le_add_left _ _)
      rw [peelPot_of ⟨h', hK', hd'⟩, hpr]
      exact min_le_right _ _
    calc ∫⁻ xb, peelPot P Φ grad fs x0 u w0 Kout pst δL t N (peelInit (N := N) P (r, xb)) ∂(St.olawN Nz ℓ (center P r))
        ≤ min 1 (pst + budget P pst δL t (rcalls r)) :=
          lintegral_le_min _ (fun xb => peelPot_le_one t N _) hoff (hSt r h hkK)
      _ = runPot P Φ fs x0 u w0 pst δL (t + 1) r := by rw [budget_succ, runPot_of ⟨h, hK⟩]
  · rw [runPot_of_not hg]
    exact lintegral_le_one _ fun xb => peelPot_le_one t N _

variable (hℓ : Measurable ℓ) (O : Machine E E (Bool × E)) (hτ : 0 < P.τ0) {Dir : Set E}
include hℓ


/-- One slot of the peel under the class N3, as a potential of bill `0`. -/
lemma peelPot_slotN (hNt : P.Ntot ≤ N)
    (hO : ∀ Nz ∈ noiseN3, ∀ g ∈ Dir, O.olawN Nz ℓ g {o | ¬ OracleGood P u Kout g o} ≤ δL)
    (hOb : ∀ Nz ∈ noiseN3, ∀ g,
      O.olawN Nz ℓ g {o | ¬ (o.1 = true → ‖o.2‖ ≤ 2 * P.D ∧ P.τ1 - P.τ0 / 8 < ⟪g, o.2⟫)} = 0)
    (hDir : ∀ g : E, ⟪x0, g⟫ = 0 → ⟪w0, g⟫ = 0 → g ∈ Dir) (t s : ℕ) :
    PotLeN (slotM (m := m) (N := N) P O hτ) ℓ (fun _ => 0)
      (peelPot P Φ grad fs x0 u w0 Kout pst δL t (s + 1)) (peelPot P Φ grad fs x0 u w0 Kout pst δL t s) := by
  have hb : Measurable fun _ : E => (0 : ℝ≥0∞) := measurable_const
  unfold slotM callM
  refine PotLeN.condM' hℓ hb measurableSet_deadOrDone
    (potLeN_pure _ fun p => le_potOn fun hp' => peelPot_id_le hp' t s)
    (PotLeN.condM' hℓ hb (measurableSet_small P hτ) (potLeN_pure _ fun p => le_potOn fun hs' => le_potOn fun hdd =>
        peelPot_setDone_le hp hdd hs' t s)
      (PotLeN.condM' hℓ hb (measurableSet_cap P)
        (potLeN_pure _ fun p => le_potOn fun hc' => le_potOn fun _ => le_potOn fun hdd =>
          peelPot_setDead_le hp hdd hc' t s)
        (PotLeN.bind hℓ hb (fun Nz hNz p => le_potOn fun _ => le_potOn fun _ => le_potOn fun hdd => ?_)
          (potLeN_pure _ fun _ => le_rfl))))
  rw [rp_ecostN_zero, zero_add, Machine.olawN_comap]
  exact lintegral_peelPot_callN hp O Nz hNt (hO Nz hNz) (hOb Nz hNz) hDir hdd t s

/-- One stage under the class N3, as a potential of bill `0`. -/
lemma runPot_stageN (hm : P.K + 2 ≤ m) (hNt : P.Ntot ≤ N) (hu : u ∈ Kout) (St : Machine E E E)
    (hSt : ∀ Nz ∈ noiseN3, ∀ r : RunSt E m, RGood P Φ fs x0 u w0 r → rk r < P.K →
      St.olawN Nz ℓ (center P r) {xb | ¬ SGood P grad Kout (center P r) (fspan (re r)) xb} ≤ pst)
    (hO : ∀ Nz ∈ noiseN3, ∀ g ∈ Dir, O.olawN Nz ℓ g {o | ¬ OracleGood P u Kout g o} ≤ δL)
    (hOb : ∀ Nz ∈ noiseN3, ∀ g,
      O.olawN Nz ℓ g {o | ¬ (o.1 = true → ‖o.2‖ ≤ 2 * P.D ∧ P.τ1 - P.τ0 / 8 < ⟪g, o.2⟫)} = 0)
    (hDir : ∀ g : E, ⟪x0, g⟫ = 0 → ⟪w0, g⟫ = 0 → g ∈ Dir) (t : ℕ) :
    PotLeN (stageM (m := m) (N := N) P St O hτ) ℓ (fun _ => 0)
      (runPot P Φ fs x0 u w0 pst δL (t + 1)) (runPot P Φ fs x0 u w0 pst δL t) := by
  have hb : Measurable fun _ : E => (0 : ℝ≥0∞) := measurable_const
  have hpeel : PotLeN (iterM (slotM (m := m) (N := N) P O hτ) N) ℓ (fun _ => 0)
      (peelPot P Φ grad fs x0 u w0 Kout pst δL t N) (peelPot P Φ grad fs x0 u w0 Kout pst δL t 0) :=
    PotLeN.iterM_idx hℓ hb (Ψ := fun s => peelPot P Φ grad fs x0 u w0 Kout pst δL t s)
      (fun s => peelPot_slotN hp hℓ O hτ hNt hO hOb hDir t s) N
  unfold stageM liveStage
  refine PotLeN.condM' hℓ hb (measurableSet_skip P)
    (potLeN_pure _ fun r => le_potOn fun hr => runPot_skip_le hr t)
    (PotLeN.bind hℓ hb (fun Nz hNz r => le_potOn fun hr => ?_)
      (PotLeN.andThen hℓ hb (PotLeN.comap _ hpeel) (potLeN_pure _ fun p => runPot_finish hp hm hNt t p)))
  rw [rp_ecostN_zero, zero_add, Machine.olawN_comap]
  exact lintegral_runPot_stageN hp hu St Nz (hSt Nz hNz) hr t

end Path

section Final

variable {P : OctParams} {Φ : E → ℝ} {grad : E → E} {fs : ℝ} {x0 u w0 : E} {Kout : Set E} {pst δL : ℝ≥0∞}
  {ℓ : E → ℝ}

lemma measurableSet_runEnd (hΦ : Measurable Φ) : MeasurableSet {r : RunSt E m | RunEnd P Φ fs x0 u r} := by
  have h1 : Measurable fun r : RunSt E m =>
      Φ (rx r) - fs + ‖rx r - rxm r‖ ^ 2 / (2 * P.γa) + P.γa / 4 * rs r :=
    (((hΦ.comp measurable_rx).sub_const fs).add
      (((measurable_rx.sub measurable_rxm).norm.pow_const 2).div_const _)).add (measurable_rs.const_mul _)
  have h2 : Measurable fun r : RunSt E m => wA P.γa P.K * (Φ (rx r) - Φ u) + ‖rz r - u‖ ^ 2 / 2 :=
    (((hΦ.comp measurable_rx).sub_const _).const_mul _).add
      (((measurable_rz.sub_const u).norm.pow_const 2).div_const _)
  have h3 : Measurable fun r : RunSt E m => ‖rx r - u‖ := (measurable_rx.sub_const u).norm
  simp only [RunEnd, NInv, en, po, Set.ofPred_and]
  exact (measurable_rdead (measurableSet_singleton false)).inter
    ((measurable_rk (measurableSet_singleton P.K)).inter
      ((measurableSet_le h1 measurable_const).inter ((measurableSet_le h2 measurable_const).inter
        ((measurableSet_le h3 measurable_const).inter (measurableSet_le measurable_const measurable_rs)))))

/-- Theorem 6.2 of the paper, the good event, under the class N3: for every noise sequence of the class,
after the `K` stages, the run is alive at stage `K` with the invariant `NInv`, off an event of probability at
most `K p_st + N_tot δ_L`, when the stage and the oracle meet their bounds under every noise sequence of the class. -/
theorem runM_goodN (hp : PathHyp Φ grad fs P.γa P.G P.D P.R 0.001 0.0085 P.K x0 u) (hΦ : Measurable Φ)
    (hℓ : Measurable ℓ) (St : Machine E E E) (O : Machine E E (Bool × E)) (hτ : 0 < P.τ0) {Dir : Set E}
    (hu : u ∈ Kout)
    (hSt : ∀ Nz ∈ noiseN3, ∀ r : RunSt E (P.K + 2), RGood P Φ fs x0 u w0 r → rk r < P.K →
      St.olawN Nz ℓ (center P r) {xb | ¬ SGood P grad Kout (center P r) (fspan (re r)) xb} ≤ pst)
    (hO : ∀ Nz ∈ noiseN3, ∀ g ∈ Dir, O.olawN Nz ℓ g {o | ¬ OracleGood P u Kout g o} ≤ δL)
    (hOb : ∀ Nz ∈ noiseN3, ∀ g,
      O.olawN Nz ℓ g {o | ¬ (o.1 = true → ‖o.2‖ ≤ 2 * P.D ∧ P.τ1 - P.τ0 / 8 < ⟪g, o.2⟫)} = 0)
    (hDir : ∀ g : E, ⟪x0, g⟫ = 0 → ⟪w0, g⟫ = 0 → g ∈ Dir) {Nz : NoiseSeq} (hNz : Nz ∈ noiseN3) :
    (runM P St O hτ).olawN Nz ℓ (initRun w0 x0) {r | ¬ RunEnd P Φ fs x0 u r} ≤ P.K * pst + P.Ntot * δL := by
  have hb : Measurable fun _ : E => (0 : ℝ≥0∞) := measurable_const
  have hpot := PotLeN.iterM_idx hℓ hb (Ψ := fun t => runPot (m := P.K + 2) P Φ fs x0 u w0 pst δL t)
    (fun t => runPot_stageN hp hℓ O hτ le_rfl (Nat.le_succ _) hu St hSt hO hOb hDir t) P.K Nz hNz (initRun w0 x0)
  have hmeas := (measurableSet_runEnd (m := P.K + 2) (P := P) (fs := fs) (x0 := x0) (u := u) hΦ).compl
  have hind : ∀ r : RunSt E (P.K + 2), {r | ¬ RunEnd P Φ fs x0 u r}.indicator 1 r ≤
      runPot P Φ fs x0 u w0 pst δL 0 r := by
    intro r
    by_cases hg : RGoodT P Φ fs x0 u w0 0 r
    · obtain ⟨h, hK⟩ := hg
      have hk : rk r = P.K := le_antisymm h.k_le (by omega)
      have hend : RunEnd P Φ fs x0 u r := ⟨h.alive, hk, by have h' := h.ninv; rwa [hk] at h'⟩
      rw [Set.indicator_of_notMem (by simpa using hend)]
      exact zero_le
    · rw [runPot_of_not hg]
      by_cases hr : r ∈ {r | ¬ RunEnd P Φ fs x0 u r}
      · rw [Set.indicator_of_mem hr, Pi.one_apply]
      · rw [Set.indicator_of_notMem hr]; exact zero_le
  have hinit : runPot P Φ fs x0 u w0 pst δL P.K (initRun (m := P.K + 2) w0 x0) ≤ P.K * pst + P.Ntot * δL := by
    have hK0 : P.K ≤ rk (initRun (m := P.K + 2) w0 x0) + P.K := Nat.le_add_left _ _
    rw [runPot_of ⟨rgood_init hp (by omega), hK0⟩]
    refine (min_le_right _ _).trans (le_of_eq ?_)
    simp [budget, initRun, rcalls]
  calc (runM P St O hτ).olawN Nz ℓ (initRun w0 x0) {r | ¬ RunEnd P Φ fs x0 u r}
      = ∫⁻ r, {r | ¬ RunEnd P Φ fs x0 u r}.indicator 1 r ∂((runM P St O hτ).olawN Nz ℓ (initRun w0 x0)) :=
        (lintegral_indicator_one hmeas).symm
    _ ≤ ∫⁻ r, runPot P Φ fs x0 u w0 pst δL 0 r ∂((runM P St O hτ).olawN Nz ℓ (initRun w0 x0)) :=
        lintegral_mono hind
    _ ≤ runPot P Φ fs x0 u w0 pst δL P.K (initRun w0 x0) := le_trans le_add_self hpot
    _ ≤ P.K * pst + P.Ntot * δL := hinit

end Final

end BcoDim.Oct30.Count
