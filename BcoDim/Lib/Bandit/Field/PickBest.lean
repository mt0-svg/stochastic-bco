/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.PickBest
public import BcoDim.Lib.Bandit.Field.Model
public import BcoDim.Lib.Bandit.Field.Screen
public import BcoDim.Lib.Bandit.Field.Bind
public import BcoDim.Lib.Bandit.Field.Calculus

@[expose] public section

/-!
# Lemma 2.5 of the paper for random losses: the selection by screened comparisons

The field form of PickBest.lean. A random loss `R : RandLoss D` takes the place of the loss `f` and of the noise
sequence `N`: the rounds read the oracle `R.oracle` (Field/Run.lean), the excess and the bill are those of the mean
`R.mean`, and the bad event of a screen is read at its plays: a screen with candidate `a` and centre `b` leaves its
good event with probability `R.oracle.seqLaw {θ | ¬ P.GoodF (physOracle R.mean) a b θ}` (Field/Screen.lean). The
hypothesis `hδ` bounds it at every pair of plays, which is what the bound of Hoeffding's inequality gives
(`ScreenPar.seqLaw_not_goodF_le_exp`).

The noise-free declarations (`pbUpd`, `pbRound`, `pickBest`, `PBGood`, `PBFound`, `measurableSet_pbGood`,
`measurableSet_pbFound`, `measurableSet_pbBad`, `physOracle_sub`, `measurable_excess`, `scrL`, `boostPar`) are those of
PickBest.lean, called with `R.mean_mem` in place of `hf`.

* `pb_screen_compl_leF`: one screen keeps the invariant `PBGood`, and records a good candidate, outside its bad event.
* `pb_iter_badF`: the induction of Lemma 2.5, the bad event of `m` rounds.
* `pickBest_olaw_badF`: the confidence of the output.
* `scr_ecost_leF`: the expected bill of a screen from a centre of excess at most `G`.
* `pickBest_ecost_leF`: the expected bill of `M` rounds.
-/

open MeasureTheory ProbabilityTheory Real

namespace BcoDim.Lib.Bandit

variable {D : ℕ}

/-- One screen keeps the invariant, and records a good candidate, outside its bad event, against a random loss. -/
lemma pb_screen_compl_leF (R : RandLoss D) (P : ScreenPar) {G : ℝ} (hθ : P.θ = G) (hG : 0 ≤ G)
    (hn : ∀ k ≤ P.L, P.n k ≠ 0) {c : Euc D} {w : PBState D} (hw : PBGood R.mean P G c w) (y : Euc D) :
    (screen P (pc := fun q : PBState D × Euc D => q.1.1) (py := fun q => q.2)
      (measurable_fst.comp measurable_fst) measurable_snd measurable_pbUpd).olawF R.oracle (w, y)
      {w' | PBGood R.mean P G c w' ∧ ((PBFound R.mean P G c w ∨ excess R.mean y ≤ G / 2) →
        PBFound R.mean P G c w')}ᶜ ≤
      R.oracle.seqLaw {θ | ¬ P.GoodF (physOracle R.mean) y w.1 θ} := by
  have hA : MeasurableSet {w' : PBState D | PBGood R.mean P G c w' ∧
      ((PBFound R.mean P G c w ∨ excess R.mean y ≤ G / 2) → PBFound R.mean P G c w')} :=
    (measurableSet_pbGood R.mean_mem P c).inter
      (ScreenPar.measurableSet_imp _ (measurableSet_pbFound (f := R.mean) (G := G) P c))
  refine Machine.screen_olawF_compl_le P _ _ _ R.oracle hn (w, y) hA ?_
  obtain ⟨hw1, hw2, hw3⟩ := hw
  subst hw1
  intro e hspec hspec'
  dsimp only at hspec hspec'
  rw [physOracle_sub] at hspec hspec'
  have hc0 := LossB.excess_nonneg R.mean_mem w.1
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

/-- The induction of Lemma 2.5 of the paper against a random loss: `δ` bounds the bad event of a screen at every pair
of plays and `q` the failure of the stage from the centre. -/
theorem pb_iter_badF (R : RandLoss D) (P : ScreenPar) {G : ℝ} (hθ : P.θ = G) (hG : 0 ≤ G)
    (hn : ∀ k ≤ P.L, P.n k ≠ 0) (S : Stage D) (c : Euc D) {q δ : ENNReal}
    (hδ : ∀ a b : Euc D, R.oracle.seqLaw {θ | ¬ P.GoodF (physOracle R.mean) a b θ} ≤ δ)
    (hS : S.olawF R.oracle c {y | excess R.mean y ≤ G / 2}ᶜ ≤ q) :
    ∀ m, ∀ w : PBState D, PBGood R.mean P G c w →
      (Machine.iter (pbRound S P) m).olawF R.oracle w
          {w' | ¬ (PBGood R.mean P G c w' ∧ PBFound R.mean P G c w')} ≤
        m * δ + (if PBFound R.mean P G c w then 0 else q ^ m) := by
  have hBad := measurableSet_pbBad R.mean_mem P (G := G) c
  intro m
  induction m with
  | zero =>
    intro w hw
    rw [Machine.olawF_iter_zero, Measure.dirac_apply' _ hBad]
    split_ifs with hF
    · rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq, not_not]; exact ⟨hw, hF⟩)]
      exact zero_le
    · simp only [CharP.cast_eq_zero, zero_mul, zero_add, pow_zero]
      exact Set.indicator_le_self' (fun _ _ => zero_le_one) w |>.trans (by simp)
  | succ m ih =>
    intro w hw
    set g : PBState D → ENNReal := fun w' => min 1 (m * δ +
      {w' | ¬ PBFound R.mean P G c w'}.indicator (fun _ => q ^ m) w' +
      {w' | ¬ PBGood R.mean P G c w'}.indicator (fun _ => (1 : ENNReal)) w') with hg_def
    have hgm : Measurable g := measurable_const.min ((measurable_const.add
      (measurable_const.indicator (measurableSet_pbFound (f := R.mean) (G := G) P c).compl)).add
      (measurable_const.indicator (measurableSet_pbGood R.mean_mem P c).compl))
    have hle : ∀ w', (Machine.iter (pbRound S P) m).olawF R.oracle w'
        {w' | ¬ (PBGood R.mean P G c w' ∧ PBFound R.mean P G c w')} ≤ g w' := by
      intro w'
      refine le_min prob_le_one ?_
      by_cases hgw : PBGood R.mean P G c w'
      · refine (ih w' hgw).trans ?_
        rw [Set.indicator_of_notMem (show w' ∉ {w' | ¬ PBGood R.mean P G c w'} from fun h => h hgw), add_zero]
        refine add_le_add le_rfl ?_
        split_ifs with hF
        · exact zero_le
        · rw [Set.indicator_of_mem (show w' ∈ {w' | ¬ PBFound R.mean P G c w'} from hF)]
      · rw [Set.indicator_of_mem (show w' ∈ {w' | ¬ PBGood R.mean P G c w'} from hgw)]
        exact prob_le_one.trans le_add_self
    refine (Machine.olawF_andThen_apply_le (pbRound S P) (Machine.iter (pbRound S P) m) w hBad hgm hle).trans ?_
    have hwc : w.1 = c := hw.1
    set c' : Euc D → ENNReal := fun y => if PBFound R.mean P G c w ∨ excess R.mean y ≤ G / 2 then 0 else q ^ m
    have hsc : MeasurableSet {y : Euc D | PBFound R.mean P G c w ∨ excess R.mean y ≤ G / 2} := by
      rw [Set.ofPred_or]
      exact (MeasurableSet.const _).union (measurableSet_le (measurable_excess R.mean_mem) measurable_const)
    have hc'm : Measurable c' := Measurable.ite hsc measurable_const measurable_const
    have hinner : ∀ y, ∫⁻ w', g w' ∂((screen P (pc := fun q : PBState D × Euc D => q.1.1)
        (py := fun q => q.2) (measurable_fst.comp measurable_fst) measurable_snd measurable_pbUpd).olawF
          R.oracle (w, y)) ≤ (m * δ + c' y) + δ := by
      intro y
      set A := {w' : PBState D | PBGood R.mean P G c w' ∧
        ((PBFound R.mean P G c w ∨ excess R.mean y ≤ G / 2) → PBFound R.mean P G c w')}
      calc _ ≤ ∫⁻ w', ((m * δ + c' y) + Aᶜ.indicator (fun _ => (1 : ENNReal)) w') ∂((screen P
              (pc := fun q : PBState D × Euc D => q.1.1) (py := fun q => q.2) (measurable_fst.comp measurable_fst)
              measurable_snd measurable_pbUpd).olawF R.oracle (w, y)) := by
            refine lintegral_mono fun w' => ?_
            by_cases hA : w' ∈ A
            · refine (min_le_right _ _).trans (le_trans ?_ le_self_add)
              rw [Set.indicator_of_notMem (show w' ∉ {w' | ¬ PBGood R.mean P G c w'} from fun h => h hA.1), add_zero]
              refine add_le_add le_rfl ?_
              by_cases hp : PBFound R.mean P G c w ∨ excess R.mean y ≤ G / 2
              · rw [Set.indicator_of_notMem (show w' ∉ {w' | ¬ PBFound R.mean P G c w'} from fun h => h (hA.2 hp))]
                exact zero_le
              · simp only [c', ite_eq_right hp]
                exact Set.indicator_le_self' (fun _ _ => zero_le) w'
            · rw [Set.indicator_of_mem (show w' ∈ Aᶜ from hA)]
              exact (min_le_left _ _).trans le_add_self
        _ = (m * δ + c' y) + ∫⁻ w', Aᶜ.indicator (fun _ => (1 : ENNReal)) w' ∂((screen P
              (pc := fun q : PBState D × Euc D => q.1.1) (py := fun q => q.2) (measurable_fst.comp measurable_fst)
              measurable_snd measurable_pbUpd).olawF R.oracle (w, y)) := lintegral_const_add_prob _ _
        _ ≤ (m * δ + c' y) + δ := by
            refine add_le_add le_rfl ((lintegral_indicator_const_le _ _).trans ?_)
            rw [one_mul]
            exact (pb_screen_compl_leF R P hθ hG hn (c := c) (w := w) hw y).trans (hδ y w.1)
    unfold pbRound
    refine (Machine.lintegral_olawF_bind_le _ _ w hgm (g := fun y => (m * δ + c' y) + δ)
      ((measurable_const.add hc'm).add measurable_const) hinner).trans ?_
    rw [Machine.olawF_comap, hwc]
    calc ∫⁻ y, (m * δ + c' y) + δ ∂(S.olawF R.oracle c)
        = ∫⁻ y, ((m * δ + δ) + c' y) ∂(S.olawF R.oracle c) := lintegral_congr fun y => by ring
      _ = (m * δ + δ) + ∫⁻ y, c' y ∂(S.olawF R.oracle c) := lintegral_const_add_prob _ _
      _ ≤ (m * δ + δ) + (if PBFound R.mean P G c w then 0 else q ^ (m + 1)) := by
          refine add_le_add le_rfl ?_
          split_ifs with hF
          · simp only [c', hF, true_or, ↓reduceIte, lintegral_zero, le_refl]
          · have hc'eq : c' = {y | excess R.mean y ≤ G / 2}ᶜ.indicator (fun _ => q ^ m) := by
              funext y
              simp only [c', hF, false_or, Set.indicator, Set.mem_compl_iff, Set.mem_ofPred_eq]
              by_cases h : excess R.mean y ≤ G / 2 <;> simp [h]
            rw [hc'eq]
            refine (lintegral_indicator_const_le _ _).trans ?_
            rw [pow_succ]
            gcongr
      _ = ((m + 1 : ℕ) : ENNReal) * δ + (if PBFound R.mean P G c w then 0 else q ^ (m + 1)) := by
          push_cast; ring

/-- Lemma 2.5 of the paper, the confidence of the output, against a random loss: the output has excess above
`G / 2 + 2 w L` with probability at most `M δ + q ^ M`. -/
theorem pickBest_olaw_badF (R : RandLoss D) (P : ScreenPar) {G : ℝ} (hθ : P.θ = G) (hG : 0 ≤ G)
    (hn : ∀ k ≤ P.L, P.n k ≠ 0) (hwL : 0 ≤ P.w P.L) (S : Stage D) (M : ℕ) (c : Euc D) {q δ : ENNReal}
    (hδ : ∀ a b : Euc D, R.oracle.seqLaw {θ | ¬ P.GoodF (physOracle R.mean) a b θ} ≤ δ)
    (hS : S.olawF R.oracle c {y | excess R.mean y ≤ G / 2}ᶜ ≤ q) :
    (pickBest S P M).olawF R.oracle c {y | excess R.mean y ≤ G / 2 + 2 * P.w P.L}ᶜ ≤ M * δ + q ^ M := by
  have hA : MeasurableSet {y : Euc D | excess R.mean y ≤ G / 2 + 2 * P.w P.L}ᶜ :=
    (measurableSet_le (measurable_excess R.mean_mem) measurable_const).compl
  unfold pickBest
  rw [Machine.olawF_pure_andThen _ _ c hA, Machine.olawF_andThen_pure _ _ _ hA]
  have hw0 : PBGood R.mean P G c ((c, c, 0) : PBState D) :=
    ⟨rfl, by simp only; linarith, by simp only; linarith⟩
  refine (measure_mono ?_).trans ((pb_iter_badF R P hθ hG hn S c hδ hS M _ hw0).trans ?_)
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

/-- The expected bill of a screen of threshold `θ ≤ G` from a centre of excess at most `G` against a random loss: the
coarse levels read the candidate at a bill of at most `2`, level `k + 1` at most `2 G + 2 w k`, the centre at most `G`;
off the good event every read costs at most `2`. -/
lemma scr_ecost_leF (R : RandLoss D) (P : ScreenPar) {G : ℝ} (hθ : P.θ ≤ G) (hG : 0 ≤ G)
    (hn : ∀ k ≤ P.L, P.n k ≠ 0) (hw : ∀ k ≤ P.L, 0 ≤ P.w k) {w : PBState D} (hc : excess R.mean w.1 ≤ G)
    (y : Euc D) :
    (screen P (pc := fun q : PBState D × Euc D => q.1.1) (py := fun q => q.2)
      (measurable_fst.comp measurable_fst) measurable_snd measurable_pbUpd).ecostF R.oracle (physBill R.mean)
        (w, y) ≤
      (∑ k ∈ Finset.range (P.L + 1), (P.n k : ENNReal) *
          ((if k = 0 then 2 else ENNReal.ofReal (2 * G + 2 * P.w (k - 1))) + ENNReal.ofReal G)) +
        (∑ k ∈ Finset.range (P.L + 1), (P.n k : ENNReal) * (2 + 2)) *
          R.oracle.seqLaw {θ | ¬ P.GoodF (physOracle R.mean) y w.1 θ} := by
  have hb := LossB.measurable_physBill R.mean_mem
  have hbc : physBill R.mean w.1 ≤ ENNReal.ofReal G := ENNReal.ofReal_le_ofReal hc
  refine Machine.screen_ecostF_le P _ _ _ R.oracle hb (w, y) (fun θ hz => ?_) (fun θ => ?_)
  · rw [Machine.screen_costF_eq]
    refine Finset.sum_le_sum fun k hk => mul_le_mul' le_rfl (add_le_add ?_ hbc)
    have hk' : k ≤ P.L := by rw [Finset.mem_range] at hk; omega
    rcases k with _ | j
    · simp only [↓reduceIte]
      exact LossB.physBill_le_two R.mean_mem _
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hH := Machine.isHist_screenHistF P (measurable_fst.comp measurable_fst) measurable_snd
        measurable_pbUpd R.oracle (w, y) θ
      split_ifs with hab
      · have h := ScreenPar.le_of_AB_succF P hH hn hz (by omega) hab
        simp only [Function.comp_apply] at h
        rw [physOracle_sub] at h
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · exact hbc.trans (ENNReal.ofReal_le_ofReal (by linarith [hw j (by omega)]))
  · rw [Machine.screen_costF_eq]
    refine Finset.sum_le_sum fun k _ => mul_le_mul' le_rfl (add_le_add ?_ ?_)
    · split_ifs <;> exact LossB.physBill_le_two R.mean_mem _
    · exact LossB.physBill_le_two R.mean_mem _

/-- Lemma 2.5 of the paper, the bill, against a random loss: from a centre of excess at most `G`, with a screen of
threshold `θ ≤ G`, `M` rounds cost at most `M (B_S + B_scr)`, with `B_S` a bound on the stage's bill and `δ` on the bad
event of a screen at every pair of plays. -/
theorem pickBest_ecost_leF (R : RandLoss D) (P : ScreenPar) {G : ℝ} (hθ : P.θ ≤ G) (hG : 0 ≤ G)
    (hn : ∀ k ≤ P.L, P.n k ≠ 0) (hw : ∀ k ≤ P.L, 0 ≤ P.w k) (S : Stage D) (M : ℕ) {c : Euc D}
    (hc : excess R.mean c ≤ G) {BS δ : ENNReal}
    (hδ : ∀ a b : Euc D, R.oracle.seqLaw {θ | ¬ P.GoodF (physOracle R.mean) a b θ} ≤ δ)
    (hS : S.ecostF R.oracle (physBill R.mean) c ≤ BS) :
    (pickBest S P M).ecostF R.oracle (physBill R.mean) c ≤ M * (BS +
      ((∑ k ∈ Finset.range (P.L + 1), (P.n k : ENNReal) *
          ((if k = 0 then 2 else ENNReal.ofReal (2 * G + 2 * P.w (k - 1))) + ENNReal.ofReal G)) +
        (∑ k ∈ Finset.range (P.L + 1), (P.n k : ENNReal) * (2 + 2)) * δ)) := by
  have hb := LossB.measurable_physBill R.mean_mem
  set BC := (∑ k ∈ Finset.range (P.L + 1), (P.n k : ENNReal) *
          ((if k = 0 then 2 else ENNReal.ofReal (2 * G + 2 * P.w (k - 1))) + ENNReal.ofReal G)) +
        (∑ k ∈ Finset.range (P.L + 1), (P.n k : ENNReal) * (2 + 2)) * δ
  have hVm : MeasurableSet {w : PBState D | w.1 = c} := measurable_fst (measurableSet_singleton c)
  have hV : ∀ w ∈ {w : PBState D | w.1 = c},
      (pbRound S P).olawF R.oracle w {w : PBState D | w.1 = c}ᶜ = 0 := by
    intro w hw'
    unfold pbRound
    refine le_antisymm ((Machine.olawF_bind_apply_le _ _ w hVm.compl (g := fun _ => 0) measurable_const
      (fun y => ?_)).trans (by simp)) zero_le
    rw [Machine.screen_olawF_apply P _ _ _ R.oracle (w, y) hVm.compl]
    show _ ≤ (0 : ENNReal)
    exact le_of_eq (measure_mono_null (fun θ hθ' => hθ' hw') measure_empty)
  have hK : ∀ w ∈ {w : PBState D | w.1 = c}, (pbRound S P).ecostF R.oracle (physBill R.mean) w ≤ BS + BC := by
    intro w hw'
    rw [Set.mem_ofPred_eq] at hw'
    unfold pbRound
    refine (Machine.ecostF_bind_le _ _ hb w (g := fun _ => BC) measurable_const (fun y => ?_)).trans ?_
    · exact (scr_ecost_leF R P hθ hG hn hw (w := w) (by rw [hw']; exact hc) y).trans
        (add_le_add le_rfl (mul_le_mul' le_rfl (hδ y w.1)))
    · rw [Machine.ecostF_comap, lintegral_const, measure_univ, mul_one, hw']
      exact add_le_add hS le_rfl
  unfold pickBest
  rw [Machine.ecostF_pure_andThen hb, Machine.ecostF_andThen_pure hb]
  exact Machine.ecostF_iter_le _ hb hVm hK hV M _ rfl

end BcoDim.Lib.Bandit
