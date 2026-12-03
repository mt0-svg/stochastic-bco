/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.Pot
public import BcoDim.Oct30.Model.N3.Calculus

@[expose] public section

/-!
# The leader core: repetitions, the discard and the value test

The leader-output bounds of Lemma 7.2 of the paper and of Lemma 7.6 of the paper, for any attempt machine
`Att` (a learner run for `T` rounds and its mean play) and any test machine
`Tst` of its candidates: `R` rounds; a round runs `Att` with a fresh seed and fresh observations, then `Tst` on its
candidate `y`; the first accepted candidate is kept and the later rounds play nothing. The output is filtered by
`lrFilter` (a candidate outside `lead` is never returned), so that a returned point is in `lead` on every path.

For a set `Bad` of candidates, a set `Gd` of good ones and `δ`, with `Tst` accepting a candidate of `Bad` with
probability at most `δ` and rejecting one of `Gd` with probability at most `δ`, and `ℓ` measurable:
* on every path a returned point is in `lead`;
* a returned point is in `Bad` with probability at most `R δ`;
* if `Att` outputs a point of `Gd` except with probability at most `1/4`, and `Bad` holds the
  complement of `lead`, the procedure stops with probability at most `4^{-R} + 2 R δ`;
* the expected bill is at most `R (E bill(Att) + E bill(test of the output of Att))`.

The test of the leaders (`lrTest`): no play and a rejection off `lead`, else a test `V` with the property of the value
value test for a function `ℓ'` of the candidate and two levels
`lo ≤ hi`: then `Bad = {hi ≤ ℓ'} ∪ leadᶜ` and `Gd = lead ∩ {ℓ' < lo}`.

Under the class N3 of noise sequences: `leaderOut_olawN_bad`, `leaderOut_olawN_stop` and `leaderOut_ecostN`, with
the hypotheses on `Att` and `Tst` asked under every `N ∈ noiseN3` and uniform bounds; `TestSpecN`, `lrTest_olawN_bad`,
and the same for the test.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BcoDim.Oct30.Count

open BcoDim.Oct30 BcoDim.Oct30.Machine

section Rep

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [Inhabited X]
  (Att : Machine X Unit Y) (Tst : Machine X Y (Bool × Y)) {lead : Set Y} (hlead : MeasurableSet lead)

lemma measurable_swapBool : Measurable fun p : Y × Bool => (p.2, p.1) := measurable_snd.prodMk measurable_fst

lemma measurableSet_found : MeasurableSet {s : Bool × Y | s.1 = true} :=
  (measurableSet_singleton true).preimage measurable_fst

lemma measurableSet_notFound : MeasurableSet {s : Bool × Y | s.1 = false} :=
  (measurableSet_singleton false).preimage measurable_fst

/-- One attempt and the test of its candidate. -/
@[reducible] noncomputable def lrAttempt : Machine X Unit (Bool × Y) := Machine.andThen Att Tst

/-- One round: nothing once a candidate is accepted, else an attempt. -/
@[reducible] noncomputable def lrRound : Machine X (Bool × Y) (Bool × Y) :=
  condM (Machine.pure id measurable_id) ((lrAttempt Att Tst).comap (fun _ => ()) measurable_const)
    measurableSet_found

/-- `R` rounds from no candidate (`y₀` is a placeholder). -/
@[reducible] noncomputable def leaderM (y0 : Y) (R : ℕ) : Machine X Unit (Bool × Y) :=
  Machine.andThen (Machine.pure (fun _ => (false, y0)) measurable_const) (iterM (lrRound Att Tst) R)

open Classical in
/-- The filter of the output: a candidate outside `lead` is never returned. -/
noncomputable def lrFilter (lead : Set Y) (s : Bool × Y) : Bool × Y :=
  if s.1 = true ∧ s.2 ∈ lead then (true, s.2) else (false, s.2)

lemma measurable_lrFilter (hlead : MeasurableSet lead) : Measurable (lrFilter lead) := by
  classical
  have hA : MeasurableSet {s : Bool × Y | s.1 = true ∧ s.2 ∈ lead} :=
    measurableSet_found.inter (hlead.preimage measurable_snd)
  exact Measurable.ite hA (measurable_const.prodMk measurable_snd) (measurable_const.prodMk measurable_snd)

/-- The procedure: `R` rounds, then the filter. -/
@[reducible] noncomputable def leaderOut (y0 : Y) (R : ℕ) : Machine X Unit (Bool × Y) :=
  Machine.andThen (leaderM Att Tst y0 R) (Machine.pure (lrFilter lead) (measurable_lrFilter hlead))

variable {ℓ : X → ℝ} {b : X → ENNReal}

/-- The accepted candidates in `Bad`. -/
def accIn (Bad : Set Y) : Set (Bool × Y) := {s | s.1 = true ∧ s.2 ∈ Bad}

omit [MeasurableSpace X] [Inhabited X] in
lemma measurableSet_accIn {Bad : Set Y} (hBad : MeasurableSet Bad) : MeasurableSet (accIn Bad) :=
  measurableSet_found.inter (hBad.preimage measurable_snd)

omit [MeasurableSpace X] [MeasurableSpace Y] [Inhabited X] in
lemma not_mem_accIn_false (Bad : Set Y) (y : Y) : (false, y) ∉ accIn Bad := fun h => by
  simp [accIn] at h

/-! ### The potentials of a round -/

/-- The potential of the accepted candidates of `Bad` with `j` rounds left. -/
noncomputable def potAcc (Bad : Set Y) (δ : ℝ≥0∞) (j : ℕ) (s : Bool × Y) : ℝ≥0∞ :=
  (accIn Bad).indicator 1 s + j * δ

/-- The potential of a stop with `j` rounds left, `min 1 (4^{-j} + j δ)` before an acceptance. -/
noncomputable def potStop (δ : ℝ≥0∞) (j : ℕ) : Bool × Y → ℝ≥0∞ :=
  {s : Bool × Y | s.1 = false}.indicator fun _ => min 1 ((1 / 4) ^ j + j * δ)

lemma stop_step_le (δ : ℝ≥0∞) (j : ℕ) {p : ℝ≥0∞} (hp : p ≤ 1 / 4 + δ) (hp1 : p ≤ 1) :
    min 1 ((1 / 4) ^ j + j * δ) * p ≤ min 1 ((1 / 4) ^ (j + 1) + ((j + 1 : ℕ) : ℝ≥0∞) * δ) := by
  set m := min 1 ((1 / 4 : ℝ≥0∞) ^ j + j * δ)
  refine le_min ?_ ?_
  · calc m * p ≤ 1 * 1 := mul_le_mul' (min_le_left _ _) hp1
      _ = 1 := one_mul 1
  · calc m * p ≤ m * (1 / 4 + δ) := mul_le_mul' le_rfl hp
      _ = m * (1 / 4) + m * δ := mul_add _ _ _
      _ ≤ ((1 / 4) ^ j + j * δ) * (1 / 4) + 1 * δ := add_le_add (mul_le_mul' (min_le_right _ _) le_rfl)
          (mul_le_mul' (min_le_left _ _) le_rfl)
      _ = (1 / 4) ^ (j + 1) + j * δ * (1 / 4) + δ := by rw [add_mul, pow_succ, one_mul]
      _ ≤ (1 / 4) ^ (j + 1) + j * δ * 1 + δ := by gcongr; norm_num
      _ = (1 / 4) ^ (j + 1) + ((j + 1 : ℕ) : ℝ≥0∞) * δ := by push_cast; ring

end Rep

/-! ### The procedure under the class N3

The same bounds for every noise sequence of the class N3: each hypothesis on `Att` and `Tst` is asked under every
`N ∈ noiseN3` (a later round sees a shift of `N`), with uniform bounds `δ` and `BR`. -/

section RepN

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [Inhabited X]
  (Att : Machine X Unit Y) (Tst : Machine X Y (Bool × Y)) {lead : Set Y} (hlead : MeasurableSet lead)
  {ℓ : X → ℝ} {b : X → ℝ≥0∞}

omit [Inhabited X] in
lemma lr_ecostN_zero {ι β : Type} [MeasurableSpace ι] [MeasurableSpace β] (M : Machine X ι β) (N : NoiseSeq)
    (i : ι) : M.ecostN N ℓ (fun _ => 0) i = 0 := by
  simp [ecostN, cost_eq_costN, costN_zero_bill]

omit [Inhabited X] in
/-- The attempt of a round accepts a candidate of `Bad` with probability at most `δ`, under the class N3. -/
lemma lrAttempt_olawN_accIn (hℓ : Measurable ℓ) {Bad : Set Y} (hBad : MeasurableSet Bad) {δ : ℝ≥0∞}
    (hT : ∀ N ∈ noiseN3, ∀ y, Tst.olawN N ℓ y (accIn Bad) ≤ δ) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (lrAttempt Att Tst).olawN N ℓ () (accIn Bad) ≤ δ := by
  refine (olawN_andThen_apply_le Att Tst shiftClosed_noiseN3 hℓ () (measurableSet_accIn hBad) (g := fun _ => δ)
    measurable_const hT hN).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

lemma lrRound_potAccN (hℓ : Measurable ℓ) {Bad : Set Y} (hBad : MeasurableSet Bad) {δ : ℝ≥0∞}
    (hT : ∀ N ∈ noiseN3, ∀ y, Tst.olawN N ℓ y (accIn Bad) ≤ δ) (j : ℕ) :
    PotLeN (lrRound Att Tst) ℓ (fun _ => 0) (potAcc Bad δ (j + 1)) (potAcc Bad δ j) := by
  refine PotLeN.condM hℓ measurable_const measurableSet_found (fun N _ s _ => ?_) (fun N hN s hs => ?_)
  · rw [ecostN_pure, olawN_pure, zero_add]
    refine (lintegral_dirac_le _ _).trans ?_
    unfold potAcc
    exact add_le_add le_rfl (mul_le_mul' (by exact_mod_cast Nat.le_succ j) le_rfl)
  · rw [lr_ecostN_zero, zero_add, olawN_comap]
    unfold potAcc
    rw [lintegral_add_right _ measurable_const, lintegral_indicator_one (measurableSet_accIn hBad),
      lintegral_const, measure_univ, mul_one]
    have hs' : s ∉ accIn Bad := fun h => hs h.1
    rw [Set.indicator_of_notMem hs', zero_add]
    have h1 := lrAttempt_olawN_accIn Att Tst hℓ hBad hT hN
    calc (lrAttempt Att Tst).olawN N ℓ () (accIn Bad) + j * δ ≤ δ + j * δ := by gcongr
      _ = ((j + 1 : ℕ) : ℝ≥0∞) * δ := by push_cast; ring

omit [Inhabited X] in
/-- The attempt of a round stops with probability at most `1/4 + δ` under the class N3, when its candidate is in
`Gd` except with probability at most `1/4` under every `N ∈ noiseN3`. -/
lemma lrAttempt_olawN_stop (hℓ : Measurable ℓ) {Gd : Set Y} (hGd : MeasurableSet Gd) {δ : ℝ≥0∞}
    (hT2 : ∀ N ∈ noiseN3, ∀ y ∈ Gd, Tst.olawN N ℓ y {s | s.1 = false} ≤ δ)
    (hAtt : ∀ N ∈ noiseN3, Att.olawN N ℓ () Gdᶜ ≤ 1 / 4) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (lrAttempt Att Tst).olawN N ℓ () {s | s.1 = false} ≤ 1 / 4 + δ := by
  refine (olawN_andThen_apply_le Att Tst shiftClosed_noiseN3 hℓ () measurableSet_notFound
    (g := fun y => Gdᶜ.indicator 1 y + δ) ((measurable_one.indicator hGd.compl).add measurable_const)
    (fun N' hN' y => ?_) hN).trans ?_
  · by_cases hy : y ∈ Gd
    · exact (hT2 N' hN' y hy).trans le_add_self
    · rw [Set.indicator_of_mem (show y ∈ Gdᶜ from hy), Pi.one_apply]
      exact prob_le_one.trans le_self_add
  · rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_indicator_one hGd.compl]
    gcongr
    exact hAtt N hN

lemma lrRound_potStopN (hℓ : Measurable ℓ) {Gd : Set Y} (hGd : MeasurableSet Gd) {δ : ℝ≥0∞}
    (hT2 : ∀ N ∈ noiseN3, ∀ y ∈ Gd, Tst.olawN N ℓ y {s | s.1 = false} ≤ δ)
    (hAtt : ∀ N ∈ noiseN3, Att.olawN N ℓ () Gdᶜ ≤ 1 / 4) (j : ℕ) :
    PotLeN (lrRound Att Tst) ℓ (fun _ => 0) (potStop δ (j + 1)) (potStop δ j) := by
  refine PotLeN.condM hℓ measurable_const measurableSet_found (fun N _ s hs => ?_) (fun N hN s hs => ?_)
  · rw [ecostN_pure, olawN_pure, zero_add]
    refine (lintegral_dirac_le _ _).trans ?_
    have hs' : s ∉ {s : Bool × Y | s.1 = false} := fun h => by
      simp only [Set.mem_ofPred_eq] at h hs; rw [h] at hs; exact Bool.false_ne_true hs
    show potStop δ j s ≤ potStop δ (j + 1) s
    unfold potStop
    rw [Set.indicator_of_notMem hs', Set.indicator_of_notMem hs']
  · rw [lr_ecostN_zero, zero_add, olawN_comap]
    have hs' : s ∈ {s : Bool × Y | s.1 = false} := by
      simp only [Set.mem_ofPred_eq] at hs ⊢; exact Bool.eq_false_iff.2 hs
    unfold potStop
    rw [Set.indicator_of_mem hs', lintegral_indicator_const measurableSet_notFound]
    exact stop_step_le δ j (lrAttempt_olawN_stop Att Tst hℓ hGd hT2 hAtt hN) prob_le_one

omit [Inhabited X] in
/-- The bill of one attempt and the test of its candidate, under the class N3. -/
lemma lrAttempt_ecostN_le (hℓ : Measurable ℓ) (hb : Measurable b) {BA Ct : ℝ≥0∞}
    (hA : ∀ N ∈ noiseN3, Att.ecostN N ℓ b () ≤ BA) (hT : ∀ N ∈ noiseN3, ∀ y, Tst.ecostN N ℓ b y ≤ Ct)
    {N : NoiseSeq} (hN : N ∈ noiseN3) : (lrAttempt Att Tst).ecostN N ℓ b () ≤ BA + Ct := by
  refine (ecostN_andThen_le Att Tst shiftClosed_noiseN3 hℓ hb () (g := fun _ => Ct) measurable_const hT hN).trans ?_
  rw [lintegral_const, measure_univ, mul_one]
  gcongr
  exact hA N hN

lemma lrRound_potCostN (hℓ : Measurable ℓ) (hb : Measurable b) {BR : ℝ≥0∞}
    (hBR : ∀ N ∈ noiseN3, (lrAttempt Att Tst).ecostN N ℓ b () ≤ BR) (j : ℕ) :
    PotLeN (lrRound Att Tst) ℓ b (fun _ => (j + 1 : ℕ) * BR) (fun _ => (j : ℕ) * BR) := by
  refine PotLeN.condM hℓ hb measurableSet_found (fun N _ s _ => ?_) (fun N hN s _ => ?_)
  · rw [ecostN_pure, olawN_pure, zero_add, lintegral_dirac' _ measurable_const]
    gcongr
    exact Nat.le_succ j
  · rw [ecostN_comap, olawN_comap, lintegral_const, measure_univ, mul_one]
    calc (lrAttempt Att Tst).ecostN N ℓ b ((fun _ => ()) s) + ((j : ℕ) : ℝ≥0∞) * BR
        ≤ BR + ((j : ℕ) : ℝ≥0∞) * BR := by gcongr; exact hBR N hN
      _ = ((j + 1 : ℕ) : ℝ≥0∞) * BR := by push_cast; ring

lemma leaderM_potLeN {Ψ : ℕ → Bool × Y → ℝ≥0∞} {b' : X → ℝ≥0∞} (hℓ : Measurable ℓ) (hb' : Measurable b')
    (h : ∀ j, PotLeN (lrRound Att Tst) ℓ b' (Ψ (j + 1)) (Ψ j)) (y0 : Y) (R : ℕ) :
    PotLeN (leaderM Att Tst y0 R) ℓ b' (fun _ => Ψ R (false, y0)) (Ψ 0) :=
  PotLeN.andThen hℓ hb' (potLeN_pure measurable_const fun _ => le_rfl) (PotLeN.iterM_idx hℓ hb' h R)

/-- The `R` rounds accept a candidate of `Bad` with probability at most `R δ`, under the class N3. -/
lemma leaderM_olawN_accIn (hℓ : Measurable ℓ) {Bad : Set Y} (hBad : MeasurableSet Bad) {δ : ℝ≥0∞}
    (hT : ∀ N ∈ noiseN3, ∀ y, Tst.olawN N ℓ y (accIn Bad) ≤ δ) (y0 : Y) (R : ℕ) {N : NoiseSeq}
    (hN : N ∈ noiseN3) : (leaderM Att Tst y0 R).olawN N ℓ () (accIn Bad) ≤ R * δ := by
  have hP := leaderM_potLeN Att Tst hℓ measurable_const (lrRound_potAccN Att Tst hℓ hBad hT) y0 R N hN ()
  rw [lr_ecostN_zero, zero_add] at hP
  calc (leaderM Att Tst y0 R).olawN N ℓ () (accIn Bad)
      = ∫⁻ s, (accIn Bad).indicator 1 s ∂((leaderM Att Tst y0 R).olawN N ℓ ()) :=
        (lintegral_indicator_one (measurableSet_accIn hBad)).symm
    _ ≤ ∫⁻ s, potAcc Bad δ 0 s ∂((leaderM Att Tst y0 R).olawN N ℓ ()) :=
        lintegral_mono fun s => by unfold potAcc; simp
    _ ≤ potAcc Bad δ R (false, y0) := hP
    _ = R * δ := by
        unfold potAcc
        rw [Set.indicator_of_notMem (not_mem_accIn_false Bad y0), zero_add]

/-- **The bad answers** under the class N3: a returned point is in `Bad` with probability at most `R δ`. -/
theorem leaderOut_olawN_bad (hℓ : Measurable ℓ) {Bad : Set Y} (hBad : MeasurableSet Bad) {δ : ℝ≥0∞}
    (hT : ∀ N ∈ noiseN3, ∀ y, Tst.olawN N ℓ y (accIn Bad) ≤ δ) (y0 : Y) (R : ℕ) {N : NoiseSeq}
    (hN : N ∈ noiseN3) : (leaderOut Att Tst hlead y0 R).olawN N ℓ () (accIn Bad) ≤ R * δ := by
  classical
  rw [olawN_andThen_pure hℓ _ (measurable_lrFilter hlead) () (measurableSet_accIn hBad)]
  have hsub : lrFilter lead ⁻¹' accIn Bad ⊆ accIn Bad := by
    intro s hs
    simp only [Set.mem_preimage, accIn, Set.mem_ofPred_eq, lrFilter] at hs
    split_ifs at hs with hc
    · exact ⟨hc.1, hs.2⟩
    · simp at hs
  exact (measure_mono hsub).trans (leaderM_olawN_accIn Att Tst hℓ hBad hT y0 R hN)

/-- **The stops** under the class N3: if `Att` outputs a point of `Gd` except with probability at most `1/4` under
every `N ∈ noiseN3`, and `Bad` holds the complement of `lead`, the procedure stops with probability at most
`4^{-R} + 2 R δ`. -/
theorem leaderOut_olawN_stop (hℓ : Measurable ℓ) {Bad Gd : Set Y} (hBad : MeasurableSet Bad)
    (hGd : MeasurableSet Gd) (hlB : leadᶜ ⊆ Bad) {δ : ℝ≥0∞}
    (hT : ∀ N ∈ noiseN3, ∀ y, Tst.olawN N ℓ y (accIn Bad) ≤ δ)
    (hT2 : ∀ N ∈ noiseN3, ∀ y ∈ Gd, Tst.olawN N ℓ y {s | s.1 = false} ≤ δ)
    (hAtt : ∀ N ∈ noiseN3, Att.olawN N ℓ () Gdᶜ ≤ 1 / 4) (y0 : Y) (R : ℕ) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (leaderOut Att Tst hlead y0 R).olawN N ℓ () {o | o.1 = false} ≤ (1 / 4) ^ R + 2 * R * δ := by
  classical
  rw [olawN_andThen_pure hℓ _ (measurable_lrFilter hlead) () measurableSet_notFound]
  have hsub : lrFilter lead ⁻¹' {o : Bool × Y | o.1 = false} ⊆ {s : Bool × Y | s.1 = false} ∪ accIn Bad := by
    intro s hs
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, lrFilter] at hs
    split_ifs at hs with hc
    · by_cases h1 : s.1 = true
      · exact Or.inr ⟨h1, hlB fun h2 => hc ⟨h1, h2⟩⟩
      · exact Or.inl (Bool.eq_false_iff.2 h1)
  have hP := leaderM_potLeN Att Tst hℓ measurable_const (lrRound_potStopN Att Tst hℓ hGd hT2 hAtt) y0 R N hN ()
  rw [lr_ecostN_zero, zero_add] at hP
  have h1 : (leaderM Att Tst y0 R).olawN N ℓ () {s | s.1 = false} ≤ (1 / 4) ^ R + R * δ := by
    have e : ∫⁻ s, potStop δ 0 s ∂((leaderM Att Tst y0 R).olawN N ℓ ()) =
        (leaderM Att Tst y0 R).olawN N ℓ () {s | s.1 = false} := by
      unfold potStop
      rw [lintegral_indicator_const measurableSet_notFound]
      simp
    rw [← e]
    refine hP.trans ?_
    unfold potStop
    rw [Set.indicator_of_mem (show ((false, y0) : Bool × Y) ∈ {s : Bool × Y | s.1 = false} from rfl)]
    exact min_le_right _ _
  calc (leaderM Att Tst y0 R).olawN N ℓ () (lrFilter lead ⁻¹' {o | o.1 = false})
      ≤ (leaderM Att Tst y0 R).olawN N ℓ () ({s | s.1 = false} ∪ accIn Bad) := measure_mono hsub
    _ ≤ (leaderM Att Tst y0 R).olawN N ℓ () {s | s.1 = false} +
          (leaderM Att Tst y0 R).olawN N ℓ () (accIn Bad) := measure_union_le _ _
    _ ≤ ((1 / 4) ^ R + R * δ) + R * δ := add_le_add h1 (leaderM_olawN_accIn Att Tst hℓ hBad hT y0 R hN)
    _ = (1 / 4) ^ R + 2 * R * δ := by ring

/-- **The bill** under the class N3: at most `R` rounds, each at the bound `BR` of one attempt and the test of its
candidate. -/
theorem leaderOut_ecostN (hℓ : Measurable ℓ) (hb : Measurable b) {BR : ℝ≥0∞}
    (hBR : ∀ N ∈ noiseN3, (lrAttempt Att Tst).ecostN N ℓ b () ≤ BR) (y0 : Y) (R : ℕ) {N : NoiseSeq}
    (hN : N ∈ noiseN3) : (leaderOut Att Tst hlead y0 R).ecostN N ℓ b () ≤ R * BR := by
  rw [ecostN_andThen_pure hℓ hb _ (measurable_lrFilter hlead)]
  have hP := leaderM_potLeN Att Tst hℓ hb (Ψ := fun j _ => (j : ℕ) * BR) (lrRound_potCostN Att Tst hℓ hb hBR) y0 R
    N hN ()
  simp only [Nat.cast_zero, zero_mul, lintegral_zero, add_zero] at hP
  exact hP

end RepN

/-! ### The test of a candidate -/

section Test

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [Inhabited X] {lead : Set Y} (hlead : MeasurableSet lead)
  (V : Machine X Y (Bool × Y)) {ℓ : X → ℝ}

/-- The test of a candidate `y`: no play and a rejection off `lead`, else the test `V`. -/
@[reducible] noncomputable def lrTest : Machine X Y (Bool × Y) :=
  condM V (Machine.pure (fun y => (false, y)) (measurable_const.prodMk measurable_id)) hlead

/-- The property of the test under every noise sequence of the noise class, with a uniform `δ`. -/
def TestSpecN (V : Machine X Y (Bool × Y)) (ℓ : X → ℝ) (lead : Set Y) (ℓ' : Y → ℝ) (lo hi : ℝ) (δ : ℝ≥0∞) : Prop :=
  ∀ N ∈ noiseN3, ∀ y ∈ lead, ∀ A : Set (Bool × Y), MeasurableSet A →
    (∀ a : Bool, (a = true → ℓ' y < hi) → (a = false → lo ≤ ℓ' y) → (a, y) ∈ A) → V.olawN N ℓ y Aᶜ ≤ δ

/-- Under the class N3, the test accepts a candidate with `ℓ' ≥ hi` or off `lead` with probability at most `δ`. -/
lemma lrTest_olawN_bad (hℓ : Measurable ℓ) {ℓ' : Y → ℝ} (hℓ' : Measurable ℓ') {lo hi : ℝ} {δ : ℝ≥0∞}
    (hV : TestSpecN V ℓ lead ℓ' lo hi δ) {N : NoiseSeq} (hN : N ∈ noiseN3) (y : Y) :
    (lrTest hlead V).olawN N ℓ y (accIn ({y | hi ≤ ℓ' y} ∪ leadᶜ)) ≤ δ := by
  have hB : MeasurableSet ({y | hi ≤ ℓ' y} ∪ leadᶜ) := (measurableSet_le measurable_const hℓ').union hlead.compl
  by_cases hy : y ∈ lead
  · rw [olawN_condM_of_mem _ _ hlead hℓ N hy]
    have h := hV N hN y hy _ (measurableSet_accIn hB).compl (fun a ha _ hbad => by
      obtain ⟨h1, h2⟩ := hbad
      rcases h2 with h2 | h2
      · exact absurd (ha h1) (not_lt.2 h2)
      · exact h2 hy)
    rwa [compl_compl] at h
  · rw [olawN_condM_of_not_mem _ _ hlead hℓ N hy, olawN_pure, Measure.dirac_apply' _ (measurableSet_accIn hB),
      Set.indicator_of_notMem (not_mem_accIn_false _ y)]
    exact zero_le

/-- Under the class N3, the test rejects a candidate of `lead` with `ℓ' < lo` with probability at most `δ`. -/
lemma lrTest_olawN_reject (hℓ : Measurable ℓ) {ℓ' : Y → ℝ} {lo hi : ℝ} {δ : ℝ≥0∞}
    (hV : TestSpecN V ℓ lead ℓ' lo hi δ) {N : NoiseSeq} (hN : N ∈ noiseN3) {y : Y} (hy : y ∈ lead)
    (hlo : ℓ' y < lo) : (lrTest hlead V).olawN N ℓ y {s | s.1 = false} ≤ δ := by
  rw [olawN_condM_of_mem _ _ hlead hℓ N hy]
  have h := hV N hN y hy _ measurableSet_notFound.compl (fun a _ hb hf => absurd (hb hf) (not_le.2 hlo))
  rwa [compl_compl] at h

end Test

end BcoDim.Oct30.Count
