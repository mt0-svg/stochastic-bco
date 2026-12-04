/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Screen
public import BcoDim.Lib.Bandit.Calculus
public import BcoDim.Lib.Bandit.N3.Calculus
public import BcoDim.Lib.Bandit.Octave
public import BcoDim.Lib.Bandit.Loss

@[expose] public section

/-!
# Lemma 2.5 of the paper: independent runs of a stage and the selection by screened comparisons

Lemma 2.5 of the paper. From the centre `c`, `pickBest S P M` runs `M` rounds; a round runs the stage `S`
from `c` with a
fresh seed and fresh observations, then compares its output `y` with `c` by the screen of parameters `P`
(Screen.lean, threshold `θ = G`), and keeps `y` if its estimate is below the best estimate so far (the centre counts
as a candidate of estimate `0`). The output is the best point.

* `pickBest_olaw_bad`: if `S` from `c` outputs a point of excess above `G / 2` with probability at most `q`, the
  output has excess above `G / 2 + 2 w L` with probability at most `M δ + q ^ M`, where `δ` is the probability that
  the noise of a screen leaves its good event (`ScreenPar.noiseOf_not_good_le`), both uniformly over the noise
  sequences of the class N3.
* `pickBest_ecost_le`: from a centre of excess at most `G` and a screen of threshold `θ ≤ G`, the expected bill is at
  most `M (B_S + B_scr)`, with `B_S` the expected bill of `S` from `c` and `B_scr` the bound of `scr_ecost_le` on a
  screen.

The proof of the first is the induction of Lemma 2.5 of the paper: the invariant `PBGood` (the best estimate is
at most `2 G` and the best point is at most `w L` above its estimate) and the event `PBFound` (some candidate of
excess at most `G / 2` was compared) hold after the round of a good screen, and a good candidate is missed in all
`M` rounds with probability at most `q ^ M`, each round's stage running from the same centre.
-/

open MeasureTheory ProbabilityTheory Real

namespace BcoDim.Lib.Bandit

variable {D : ℕ}

/-- The state of the selection: the centre, the best point so far and its estimate. -/
abbrev PBState (D : ℕ) := Euc D × Euc D × ℝ

/-- The update by a candidate `y` with estimate `e`: keep the candidate if its estimate is below the best one. -/
noncomputable def pbUpd (q : PBState D × Euc D) (e : ℝ) : PBState D := by
  classical exact (q.1.1, if e < q.1.2.2 then q.2 else q.1.2.1, min e q.1.2.2)

lemma measurable_pbUpd : Measurable fun p : (PBState D × Euc D) × ℝ => pbUpd p.1 p.2 := by
  unfold pbUpd
  have heb : Measurable fun p : (PBState D × Euc D) × ℝ => p.1.1.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
  exact (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
    ((Measurable.ite (measurableSet_lt measurable_snd heb) (measurable_snd.comp measurable_fst)
      (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))).prodMk
      (measurable_snd.min heb))

lemma pbUpd_fst (q : PBState D × Euc D) (e : ℝ) : (pbUpd q e).1 = q.1.1 := rfl

/-- One round: a run of the stage from the centre, then the screened comparison of its output with the centre. -/
noncomputable def pbRound (S : Stage D) (P : ScreenPar) : Machine (Euc D) (PBState D) (PBState D) :=
  Machine.bind (S.comap (fun w : PBState D => w.1) measurable_fst)
    (screen P (pc := fun q : PBState D × Euc D => q.1.1) (py := fun q => q.2)
      (measurable_fst.comp measurable_fst) measurable_snd measurable_pbUpd)

/-- Lemma 2.5 of the paper: `M` rounds from the state `(c, c, 0)`, then the best point. -/
noncomputable def pickBest (S : Stage D) (P : ScreenPar) (M : ℕ) : Stage D :=
  Machine.andThen (Machine.pure (X := Euc D) (fun c : Euc D => ((c, c, 0) : PBState D))
      (measurable_id.prodMk (measurable_id.prodMk measurable_const)))
    (Machine.andThen (Machine.iter (pbRound S P) M)
      (Machine.pure (X := Euc D) (fun w : PBState D => w.2.1) (measurable_fst.comp measurable_snd)))

section Analysis

variable {f : Euc D → ℝ} (hf : f ∈ LossB D) (P : ScreenPar) {G : ℝ}

/-- The invariant of the selection from the centre `c`. -/
def PBGood (f : Euc D → ℝ) (P : ScreenPar) (G : ℝ) (c : Euc D) (w : PBState D) : Prop :=
  w.1 = c ∧ w.2.2 ≤ 2 * G ∧ excess f w.2.1 ≤ excess f c + w.2.2 + P.w P.L

/-- A candidate of excess at most `G / 2` has been compared. -/
def PBFound (f : Euc D → ℝ) (P : ScreenPar) (G : ℝ) (c : Euc D) (w : PBState D) : Prop :=
  w.2.2 ≤ G / 2 - excess f c + P.w P.L

noncomputable instance (f : Euc D → ℝ) (P : ScreenPar) (G : ℝ) (c : Euc D) (w : PBState D) :
    Decidable (PBFound f P G c w) := by
  unfold PBFound; infer_instance

include hf

lemma measurable_excess : Measurable (excess f) := (LossB.measurable_physOracle hf).sub_const _

lemma measurableSet_pbGood (c : Euc D) : MeasurableSet {w : PBState D | PBGood f P G c w} := by
  have h1 : MeasurableSet {w : PBState D | w.1 = c} := measurable_fst (measurableSet_singleton c)
  have h2 : MeasurableSet {w : PBState D | w.2.2 ≤ 2 * G} :=
    measurableSet_le (measurable_snd.comp measurable_snd) measurable_const
  have h3 : MeasurableSet {w : PBState D | excess f w.2.1 ≤ excess f c + w.2.2 + P.w P.L} :=
    measurableSet_le ((measurable_excess hf).comp (measurable_fst.comp measurable_snd))
      ((measurable_const.add (measurable_snd.comp measurable_snd)).add measurable_const)
  exact h1.inter (h2.inter h3)

omit hf in
lemma measurableSet_pbFound (c : Euc D) : MeasurableSet {w : PBState D | PBFound f P G c w} :=
  measurableSet_le (measurable_snd.comp measurable_snd) measurable_const

lemma measurableSet_pbBad (c : Euc D) :
    MeasurableSet {w : PBState D | ¬ (PBGood f P G c w ∧ PBFound f P G c w)} :=
  ((measurableSet_pbGood hf P c).inter (measurableSet_pbFound (f := f) (G := G) P c)).compl

omit hf in
lemma physOracle_sub (x c : Euc D) : physOracle f x - physOracle f c = excess f x - excess f c := by
  unfold excess physOracle; ring

/-- One screen keeps the invariant, and records a good candidate, outside its bad event, under any noise sequence. -/
lemma pb_screen_compl_le (hθ : P.θ = G) (hG : 0 ≤ G) (hn : ∀ k ≤ P.L, P.n k ≠ 0) (N : NoiseSeq) {c : Euc D}
    {w : PBState D} (hw : PBGood f P G c w) (y : Euc D) :
    (screen P (pc := fun q : PBState D × Euc D => q.1.1) (py := fun q => q.2)
      (measurable_fst.comp measurable_fst) measurable_snd measurable_pbUpd).olawN N (physOracle f) (w, y)
      {w' | PBGood f P G c w' ∧ ((PBFound f P G c w ∨ excess f y ≤ G / 2) → PBFound f P G c w')}ᶜ ≤
      noiseOf N {z | ¬ P.Good z} := by
  have hA : MeasurableSet {w' : PBState D | PBGood f P G c w' ∧
      ((PBFound f P G c w ∨ excess f y ≤ G / 2) → PBFound f P G c w')} :=
    (measurableSet_pbGood hf P c).inter (ScreenPar.measurableSet_imp _ (measurableSet_pbFound (f := f) (G := G) P c))
  refine Machine.screen_olawN_compl_le P _ _ _ (LossB.measurable_physOracle hf) hn N (w, y) hA ?_
  obtain ⟨hw1, hw2, hw3⟩ := hw
  subst hw1
  intro e hspec hspec'
  dsimp only at hspec hspec'
  rw [physOracle_sub] at hspec hspec'
  have hc0 := LossB.excess_nonneg hf w.1
  unfold pbUpd
  refine ⟨⟨rfl, (min_le_right _ _).trans hw2, ?_⟩, ?_⟩
  · dsimp only
    split_ifs with he
    · rw [min_eq_left he.le]
      rcases hspec with h | h
      · rw [hθ] at h; linarith
      · have := (abs_le.1 h).1; linarith
    · rw [min_eq_right (not_lt.1 he)]
      exact hw3
  · rintro (hF | hy)
    · exact (min_le_right _ _).trans hF
    · have h := (abs_le.1 (hspec' (by rw [hθ]; linarith))).2
      show min e w.2.2 ≤ _
      exact (min_le_left _ _).trans (by linarith)

/-- The induction of Lemma 2.5 of the paper, under every noise sequence of the class N3: `δ` bounds
the bad event of a screen and `q` the failure of the stage from the centre, both uniformly over the class. -/
theorem pb_iter_bad (hθ : P.θ = G) (hG : 0 ≤ G) (hn : ∀ k ≤ P.L, P.n k ≠ 0) (S : Stage D) (c : Euc D)
    {q δ : ENNReal} (hδ : ∀ N ∈ noiseN3, noiseOf N {z | ¬ P.Good z} ≤ δ)
    (hS : ∀ N ∈ noiseN3, S.olawN N (physOracle f) c {y | excess f y ≤ G / 2}ᶜ ≤ q) :
    ∀ m, ∀ N ∈ noiseN3, ∀ w, PBGood f P G c w →
      (Machine.iter (pbRound S P) m).olawN N (physOracle f) w
          {w' | ¬ (PBGood f P G c w' ∧ PBFound f P G c w')} ≤
        m * δ + (if PBFound f P G c w then 0 else q ^ m) := by
  have hℓ := LossB.measurable_physOracle hf
  have hBad := measurableSet_pbBad hf P (G := G) c
  intro m
  induction m with
  | zero =>
    intro N _ w hw
    rw [Machine.olawN_iter_zero, Measure.dirac_apply' _ hBad]
    split_ifs with hF
    · rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq, not_not]; exact ⟨hw, hF⟩)]
      exact zero_le
    · simp only [CharP.cast_eq_zero, zero_mul, zero_add, pow_zero]
      exact Set.indicator_le_self' (fun _ _ => zero_le_one) w |>.trans (by simp)
  | succ m ih =>
    intro N hN w hw
    set g : PBState D → ENNReal := fun w' => min 1 (m * δ +
      {w' | ¬ PBFound f P G c w'}.indicator (fun _ => q ^ m) w' +
      {w' | ¬ PBGood f P G c w'}.indicator (fun _ => (1 : ENNReal)) w') with hg_def
    have hgm : Measurable g := measurable_const.min ((measurable_const.add
      (measurable_const.indicator (measurableSet_pbFound (f := f) (G := G) P c).compl)).add
      (measurable_const.indicator (measurableSet_pbGood hf P c).compl))
    have hle : ∀ N' ∈ noiseN3, ∀ w', (Machine.iter (pbRound S P) m).olawN N' (physOracle f) w'
        {w' | ¬ (PBGood f P G c w' ∧ PBFound f P G c w')} ≤ g w' := by
      intro N' hN' w'
      refine le_min prob_le_one ?_
      by_cases hgw : PBGood f P G c w'
      · refine (ih N' hN' w' hgw).trans ?_
        rw [Set.indicator_of_notMem (show w' ∉ {w' | ¬ PBGood f P G c w'} from fun h => h hgw), add_zero]
        refine add_le_add le_rfl ?_
        split_ifs with hF
        · exact zero_le
        · rw [Set.indicator_of_mem (show w' ∈ {w' | ¬ PBFound f P G c w'} from hF)]
      · rw [Set.indicator_of_mem (show w' ∈ {w' | ¬ PBGood f P G c w'} from hgw)]
        exact prob_le_one.trans le_add_self
    refine (Machine.olawN_andThen_apply_le (pbRound S P) (Machine.iter (pbRound S P) m) shiftClosed_noiseN3 hℓ w
      hBad hgm hle hN).trans ?_
    have hwc : w.1 = c := hw.1
    set c' : Euc D → ENNReal := fun y => if PBFound f P G c w ∨ excess f y ≤ G / 2 then 0 else q ^ m
    have hsc : MeasurableSet {y : Euc D | PBFound f P G c w ∨ excess f y ≤ G / 2} := by
      rw [Set.ofPred_or]
      exact (MeasurableSet.const _).union (measurableSet_le (measurable_excess hf) measurable_const)
    have hc'm : Measurable c' := Measurable.ite hsc measurable_const measurable_const
    have hinner : ∀ N' ∈ noiseN3, ∀ y, ∫⁻ w', g w' ∂((screen P (pc := fun q : PBState D × Euc D => q.1.1)
        (py := fun q => q.2) (measurable_fst.comp measurable_fst) measurable_snd measurable_pbUpd).olawN N'
          (physOracle f) (w, y)) ≤ (m * δ + c' y) + δ := by
      intro N' hN' y
      set A := {w' : PBState D | PBGood f P G c w' ∧
        ((PBFound f P G c w ∨ excess f y ≤ G / 2) → PBFound f P G c w')}
      calc _ ≤ ∫⁻ w', ((m * δ + c' y) + Aᶜ.indicator (fun _ => (1 : ENNReal)) w') ∂((screen P
              (pc := fun q : PBState D × Euc D => q.1.1) (py := fun q => q.2) (measurable_fst.comp measurable_fst)
              measurable_snd measurable_pbUpd).olawN N' (physOracle f) (w, y)) := by
            refine lintegral_mono fun w' => ?_
            by_cases hA : w' ∈ A
            · refine (min_le_right _ _).trans (le_trans ?_ le_self_add)
              rw [Set.indicator_of_notMem (show w' ∉ {w' | ¬ PBGood f P G c w'} from fun h => h hA.1), add_zero]
              refine add_le_add le_rfl ?_
              by_cases hp : PBFound f P G c w ∨ excess f y ≤ G / 2
              · rw [Set.indicator_of_notMem (show w' ∉ {w' | ¬ PBFound f P G c w'} from fun h => h (hA.2 hp))]
                exact zero_le
              · simp only [c', ite_eq_right hp]
                exact Set.indicator_le_self' (fun _ _ => zero_le) w'
            · rw [Set.indicator_of_mem (show w' ∈ Aᶜ from hA)]
              exact (min_le_left _ _).trans le_add_self
        _ = (m * δ + c' y) + ∫⁻ w', Aᶜ.indicator (fun _ => (1 : ENNReal)) w' ∂((screen P
              (pc := fun q : PBState D × Euc D => q.1.1) (py := fun q => q.2) (measurable_fst.comp measurable_fst)
              measurable_snd measurable_pbUpd).olawN N' (physOracle f) (w, y)) := lintegral_const_add_prob _ _
        _ ≤ (m * δ + c' y) + δ := by
            refine add_le_add le_rfl ((lintegral_indicator_const_le _ _).trans ?_)
            rw [one_mul]
            exact (pb_screen_compl_le hf P hθ hG hn N' (c := c) (w := w) hw y).trans (hδ N' hN')
    unfold pbRound
    refine (Machine.lintegral_olawN_bind_le _ _ shiftClosed_noiseN3 hℓ w hgm
      (g := fun y => (m * δ + c' y) + δ) ((measurable_const.add hc'm).add measurable_const) hinner hN).trans ?_
    rw [Machine.olawN_comap, hwc]
    have hSN := hS N hN
    calc ∫⁻ y, (m * δ + c' y) + δ ∂(S.olawN N (physOracle f) c)
        = ∫⁻ y, ((m * δ + δ) + c' y) ∂(S.olawN N (physOracle f) c) := lintegral_congr fun y => by ring
      _ = (m * δ + δ) + ∫⁻ y, c' y ∂(S.olawN N (physOracle f) c) := lintegral_const_add_prob _ _
      _ ≤ (m * δ + δ) + (if PBFound f P G c w then 0 else q ^ (m + 1)) := by
          refine add_le_add le_rfl ?_
          split_ifs with hF
          · simp only [c', hF, true_or, ↓reduceIte, lintegral_zero, le_refl]
          · have hc'eq : c' = {y | excess f y ≤ G / 2}ᶜ.indicator (fun _ => q ^ m) := by
              funext y
              simp only [c', hF, false_or, Set.indicator, Set.mem_compl_iff, Set.mem_ofPred_eq]
              by_cases h : excess f y ≤ G / 2 <;> simp [h]
            rw [hc'eq]
            refine (lintegral_indicator_const_le _ _).trans ?_
            rw [pow_succ]
            gcongr
      _ = ((m + 1 : ℕ) : ENNReal) * δ + (if PBFound f P G c w then 0 else q ^ (m + 1)) := by
          push_cast; ring

/-- Lemma 2.5 of the paper, the confidence of the output, under every noise sequence of the class N3: the output
has excess above `G / 2 + 2 w L` with probability at most `M δ + q ^ M`. -/
theorem pickBest_olaw_bad (hθ : P.θ = G) (hG : 0 ≤ G) (hn : ∀ k ≤ P.L, P.n k ≠ 0) (hwL : 0 ≤ P.w P.L)
    (S : Stage D) (M : ℕ) (c : Euc D) {q δ : ENNReal} (hδ : ∀ N ∈ noiseN3, noiseOf N {z | ¬ P.Good z} ≤ δ)
    (hS : ∀ N ∈ noiseN3, S.olawN N (physOracle f) c {y | excess f y ≤ G / 2}ᶜ ≤ q) {N : NoiseSeq}
    (hN : N ∈ noiseN3) :
    (pickBest S P M).olawN N (physOracle f) c {y | excess f y ≤ G / 2 + 2 * P.w P.L}ᶜ ≤ M * δ + q ^ M := by
  have hℓ := LossB.measurable_physOracle hf
  have hA : MeasurableSet {y : Euc D | excess f y ≤ G / 2 + 2 * P.w P.L}ᶜ :=
    (measurableSet_le (measurable_excess hf) measurable_const).compl
  unfold pickBest
  rw [Machine.olawN_pure_andThen hℓ _ _ c hA, Machine.olawN_andThen_pure hℓ _ _ _ hA]
  have hw0 : PBGood f P G c ((c, c, 0) : PBState D) := ⟨rfl, by simp only; linarith, by simp only; linarith⟩
  refine (measure_mono ?_).trans ((pb_iter_bad hf P hθ hG hn S c hδ hS M N hN _ hw0).trans ?_)
  · intro w hw hgood
    apply hw
    obtain ⟨⟨_, _, h3⟩, h4⟩ := hgood
    simp only [Set.mem_ofPred_eq]
    unfold PBFound at h4
    linarith
  · refine add_le_add le_rfl ?_
    split_ifs
    · exact zero_le
    · exact le_rfl

/-- The expected bill of a screen of threshold `θ ≤ G` from a centre of excess at most `G` under `N`: the coarse
levels read the candidate at a bill of at most `2`, level `k + 1` at most `2 G + 2 w k`, the centre at most `G`; off
the good event every read costs at most `2`. -/
lemma scr_ecost_le (hθ : P.θ ≤ G) (hG : 0 ≤ G) (hn : ∀ k ≤ P.L, P.n k ≠ 0) (hw : ∀ k ≤ P.L, 0 ≤ P.w k)
    (N : NoiseSeq) {w : PBState D} (hc : excess f w.1 ≤ G) (y : Euc D) :
    (screen P (pc := fun q : PBState D × Euc D => q.1.1) (py := fun q => q.2)
      (measurable_fst.comp measurable_fst) measurable_snd measurable_pbUpd).ecostN N (physOracle f) (physBill f)
        (w, y) ≤
      (∑ k ∈ Finset.range (P.L + 1), (P.n k : ENNReal) *
          ((if k = 0 then 2 else ENNReal.ofReal (2 * G + 2 * P.w (k - 1))) + ENNReal.ofReal G)) +
        (∑ k ∈ Finset.range (P.L + 1), (P.n k : ENNReal) * (2 + 2)) * noiseOf N {z | ¬ P.Good z} := by
  have hℓ := LossB.measurable_physOracle hf
  have hb := LossB.measurable_physBill hf
  have hbc : physBill f w.1 ≤ ENNReal.ofReal G := ENNReal.ofReal_le_ofReal hc
  refine Machine.screen_ecostN_le P _ _ _ hℓ hb N (w, y) (fun z hz => ?_) (fun z => ?_)
  · rw [Machine.screen_cost_eq]
    refine Finset.sum_le_sum fun k hk => mul_le_mul' le_rfl (add_le_add ?_ hbc)
    have hk' : k ≤ P.L := by rw [Finset.mem_range] at hk; omega
    rcases k with _ | j
    · simp only [↓reduceIte]
      exact LossB.physBill_le_two hf _
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hH := Machine.isHist_screenHist P (measurable_fst.comp measurable_fst) measurable_snd
        measurable_pbUpd (ℓ := physOracle f) (w, y) z
      split_ifs with hab
      · have h := ScreenPar.le_of_AB_succ hH hn hz (by omega) hab
        simp only [Function.comp_apply] at h
        rw [physOracle_sub] at h
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · exact hbc.trans (ENNReal.ofReal_le_ofReal (by linarith [hw j (by omega)]))
  · rw [Machine.screen_cost_eq]
    refine Finset.sum_le_sum fun k _ => mul_le_mul' le_rfl (add_le_add ?_ ?_)
    · split_ifs <;> exact LossB.physBill_le_two hf _
    · exact LossB.physBill_le_two hf _

/-- Lemma 2.5 of the paper, the bill, under every noise sequence of the class N3: from a centre of excess at most
`G`, with a screen of threshold `θ ≤ G`, `M` rounds cost at most `M (B_S + B_scr)`, with `B_S` a bound on the
stage's bill and `δ` on the bad event of a screen, both uniform over the class. -/
theorem pickBest_ecost_le (hθ : P.θ ≤ G) (hG : 0 ≤ G) (hn : ∀ k ≤ P.L, P.n k ≠ 0) (hw : ∀ k ≤ P.L, 0 ≤ P.w k)
    (S : Stage D) (M : ℕ) {c : Euc D} (hc : excess f c ≤ G) {BS δ : ENNReal}
    (hδ : ∀ N ∈ noiseN3, noiseOf N {z | ¬ P.Good z} ≤ δ)
    (hS : ∀ N ∈ noiseN3, S.ecostN N (physOracle f) (physBill f) c ≤ BS) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (pickBest S P M).ecostN N (physOracle f) (physBill f) c ≤ M * (BS +
      ((∑ k ∈ Finset.range (P.L + 1), (P.n k : ENNReal) *
          ((if k = 0 then 2 else ENNReal.ofReal (2 * G + 2 * P.w (k - 1))) + ENNReal.ofReal G)) +
        (∑ k ∈ Finset.range (P.L + 1), (P.n k : ENNReal) * (2 + 2)) * δ)) := by
  have hℓ := LossB.measurable_physOracle hf
  have hb := LossB.measurable_physBill hf
  set BC := (∑ k ∈ Finset.range (P.L + 1), (P.n k : ENNReal) *
          ((if k = 0 then 2 else ENNReal.ofReal (2 * G + 2 * P.w (k - 1))) + ENNReal.ofReal G)) +
        (∑ k ∈ Finset.range (P.L + 1), (P.n k : ENNReal) * (2 + 2)) * δ
  have hVm : MeasurableSet {w : PBState D | w.1 = c} := measurable_fst (measurableSet_singleton c)
  have hV : ∀ N' ∈ noiseN3, ∀ w ∈ {w : PBState D | w.1 = c},
      (pbRound S P).olawN N' (physOracle f) w {w : PBState D | w.1 = c}ᶜ = 0 := by
    intro N' hN' w hw'
    unfold pbRound
    refine le_antisymm ((Machine.olawN_bind_apply_le _ _ shiftClosed_noiseN3 hℓ w hVm.compl (g := fun _ => 0)
      measurable_const (fun N'' _ y => ?_) hN').trans (by simp)) zero_le
    rw [Machine.screen_olawN_apply P _ _ _ hℓ N'' (w, y) hVm.compl]
    show _ ≤ (0 : ENNReal)
    exact le_of_eq (measure_mono_null (fun z hz => hz hw') measure_empty)
  have hK : ∀ N' ∈ noiseN3, ∀ w ∈ {w : PBState D | w.1 = c},
      (pbRound S P).ecostN N' (physOracle f) (physBill f) w ≤ BS + BC := by
    intro N' hN' w hw'
    rw [Set.mem_ofPred_eq] at hw'
    unfold pbRound
    refine (Machine.ecostN_bind_le _ _ shiftClosed_noiseN3 hℓ hb w (g := fun _ => BC) measurable_const
      (fun N'' hN'' y => ?_) hN').trans ?_
    · exact (scr_ecost_le hf P hθ hG hn hw N'' (w := w) (by rw [hw']; exact hc) y).trans
        (add_le_add le_rfl (mul_le_mul' le_rfl (hδ N'' hN'')))
    · rw [Machine.ecostN_comap, lintegral_const, measure_univ, mul_one, hw']
      exact add_le_add (hS N' hN') le_rfl
  unfold pickBest
  rw [Machine.ecostN_pure_andThen hℓ hb, Machine.ecostN_andThen_pure hℓ hb]
  exact Machine.ecostN_iter_le _ shiftClosed_noiseN3 hℓ hb hVm hK hV M N hN _ rfl

end Analysis

end BcoDim.Lib.Bandit
