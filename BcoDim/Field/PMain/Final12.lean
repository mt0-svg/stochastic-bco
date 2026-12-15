/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.PMain.TopAt
public import BcoDim.Field.PMain.Params.Bill
public import BcoDim.Field.PMain.RegimeF
public import BcoDim.Field.PMain.Ranges
public import BcoDim.Field.Anchor.Alone
public import BcoDim.Field.Persp.Solve
public import BcoDim.Field.PRun.LoopFail
public import BcoDim.Field.Stage.Machine

/-!
# `TheoremField12` from the field stage lemma

The field form of BcoDim/PMain/{Run,Final12,TheoremOf,TheoremOf12}.lean.

* `RunAt12F C s D G`: a stage of the octave of `G` in dimension `D`, fixed before the loss, which against every
  random loss reaches excess at most `0.46 G` from every centre of excess at most `G` with probability at least
  `1/5`, with a mean bill `B` such that `G B ≤ C D^{17/6} log^s(2D/G)`. At every large `D`, uniformly in `G` in the
  middle range, it gives the middle range for random losses (`stageRange12F_of_run`).
* `runAt12F_of_point`: at the field point `psPointAtF D G`, the run `topPS_atF` gives `RunAt12F` when the point is
  valid (`PSPoint.ValidF`), its failure is at most `4/5` and its bill is bounded.
* `LemmaStageAtStageF`: the field stage lemma for the machine `N3.stageF` of the parameters, the form the assembly
  uses; with its plays `N3.stageF_bound_le`, it serves `topPS_atF` at every point.
* `theoremField12_of_stage`: `LemmaStageAtStageF` gives `TheoremField12`, through the anchor alone (`anchorAloneF`),
  the count (`runSpecPSF`), the solve (`psSolveSpecF`), link 1 (`link1NF_kStar6`, in the point's constant) and the
  point's validity, failure and bill at every large `D` (`eventually12_validF` with `eventually12_regimeF`,
  `eventually12_failF`, `eventually12_billF`).
-/

@[expose] public section

open MeasureTheory Real

namespace BcoDim.PMain

open BcoDim.Lib.Bandit BcoDim.Stage

/-- The run's facts at `(D, G)` for random losses: failure at most `4/5` at `0.46 G` and a bill that the octave's
price absorbs. -/
def RunAt12F (CS : ℝ) (s : ℕ) (D : ℕ) (G : ℝ) : Prop :=
  ∃ (S : Stage D) (B : ℝ), 0 ≤ B ∧ G * B ≤ CS * (D : ℝ) ^ (17 / 6 : ℝ) * log (2 * D / G) ^ s ∧
    ∀ RL : RandLoss D, ∀ c : Euc D, excess RL.mean c ≤ G →
      S.olawF RL.oracle c {y | excess RL.mean y ≤ 23 / 50 * G}ᶜ ≤ 4 / 5 ∧
      S.ecostF RL.oracle (physBill RL.mean) c ≤ ENNReal.ofReal B

/-- **The middle range at the exponent `17/12` for random losses from the run.** -/
theorem stageRange12F_of_run {c1 : ℝ} {D0 : ℕ} {CS : ℝ} {s : ℕ}
    (hrun : ∀ D : ℕ, D0 ≤ D → 1 ≤ D → ∀ G : ℝ, 0 < G → G ≤ 1 → exp (-(D : ℝ) ^ c1) ≤ G →
      G < (D : ℝ) ^ (-(5 / 12 : ℝ)) → RunAt12F CS s D G) :
    StageRangeBound12F c1 D0 CS s := by
  intro D hD0 hD1 G hG hG1 hexp hGD
  obtain ⟨S, B, hB0, hbill, hS⟩ := hrun D hD0 hD1 G hG hG1 hexp hGD
  have hsucc : OctaveSucceedsF D G S := by
    intro RL c hc
    have hA : MeasurableSet {y : Euc D | excess RL.mean y ≤ 23 / 50 * G} :=
      measurableSet_le (measurable_excess RL.mean_mem) measurable_const
    have hsub : {y : Euc D | excess RL.mean y ≤ 23 / 50 * G} ⊆ {y | excess RL.mean y ≤ G / 2} := fun y hy => by
      simp only [Set.mem_ofPred_eq] at hy ⊢
      linarith
    have h := (hS RL c hc).1
    rw [prob_compl_eq_one_sub hA, tsub_le_iff_right] at h
    have e : (1 / 5 : ENNReal) = 1 - 4 / 5 :=
      ENNReal.eq_sub_of_add_eq (ENNReal.div_ne_top (by norm_num) (by norm_num))
        (by rw [ENNReal.div_add_div_same, show (1 : ENNReal) + 4 = 5 by norm_num,
          ENNReal.div_self (by norm_num) (by norm_num)])
    refine le_trans ?_ (measure_mono hsub)
    rw [e, tsub_le_iff_left]
    exact h
  refine (octavePriceF_le_of_stage hG.le hsucc fun RL c hc => (hS RL c hc).2).trans ?_
  exact ENNReal.ofReal_le_ofReal hbill

/-- The field stage lemma for the machine `N3.stageF` of the parameters: in the regime (R') with the field
additions, `N3.stageF S.toOctParams` meets the field stage hypothesis at every frame. -/
def LemmaStageAtStageF : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (S : StageParams), S.Regime' → S.RegimeF → ∀ (φ : E → ℝ) (ψs : ℝ) (Kout : Set E),
      StageFrame' S φ ψs Kout → StageSpecAtF S φ ψs Kout (N3.stageF S.toOctParams)

/-- **The field run's facts at the point `(D, G)`.** -/
theorem runAt12F_of_point {D : ℕ} {G CS : ℝ} {s : ℕ} (hStage : LemmaStageAtStageF)
    (hV : (psPointAtF D G).ValidF) (hF : (psPointAtF D G).topFail12 ≤ 4 / 5) (hB0 : 0 ≤ (psPointAtF D G).topBill12)
    (hB : G * (psPointAtF D G).topBill12 ≤ CS * (D : ℝ) ^ (17 / 6 : ℝ) * log (2 * D / G) ^ s) :
    RunAt12F CS s D G := by
  obtain ⟨S, hS⟩ := topPS_atF (psPointAtF D G) hV.valid hV.pstF (psPointAtF.link1NF D G) PRun.runSpecPSF
    Persp.psSolveSpecF (N3.stageF (psPointAtF D G).Q)
    (fun φ ψs Kout hfr => hStage _ (psPointAtF D G).stage hV.valid.stage_reg hV.regF φ ψs Kout hfr)
    (N3.stageF_bound_le _)
  refine ⟨S, (psPointAtF D G).topBill12, hB0, hB, fun RL c hc => ?_⟩
  obtain ⟨xo, hxo, hfxo⟩ := LossB.exists_minimizer RL.mean_mem
  have hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, RL.mean xo ≤ RL.mean x := by
    intro x hx
    rw [hfxo]
    exact LossB.minB_le RL.mean_mem hx
  have hc' : RL.mean (retr c) ≤ RL.mean xo + G := by
    have : excess RL.mean c = RL.mean (retr c) - minB RL.mean := rfl
    rw [hfxo]
    linarith
  obtain ⟨hfail, hbill⟩ := hS RL xo hxo hmin c hc'
  refine ⟨?_, hbill⟩
  have hset : {y | excess RL.mean y ≤ 23 / 50 * G}ᶜ = {y | 23 / 50 * G < excess RL.mean y} := by
    ext y
    simp [not_le]
  rw [hset]
  refine hfail.trans ((ENNReal.ofReal_le_ofReal hF).trans (le_of_eq ?_))
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- **`TheoremField12` from the field stage lemma.** -/
theorem theoremField12_of_stage (hStage : LemmaStageAtStageF) : TheoremField12 := by
  obtain ⟨D0, h0⟩ := ((eventually12_validF eventually12_regimeF).and eventually12_failF).and eventually12_billF
  obtain ⟨CA, hA⟩ := anchorAloneF
  refine theoremField12_of_ranges CA PSAtF.Bill.CS c1R 8 30 D0 (by norm_num [c1R]) hA
    (stageRange12F_of_run fun D hD _ G _ _ hexp hGD => ?_)
  obtain ⟨⟨hV, hF⟩, hB0, hB⟩ := h0 D hD G ⟨hexp, hGD⟩
  exact runAt12F_of_point hStage hV hF hB0 hB

end BcoDim.PMain
