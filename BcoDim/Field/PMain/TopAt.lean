/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.TopAt
public import BcoDim.Field.PMain.TopFinal
public import BcoDim.Field.PMain.TopComp
public import BcoDim.Field.PRun.Ref
public import BcoDim.Field.Spec.Anchor

/-!
# The run of the octave by route PS at a point against a random loss: its failure and its bill

The field form of BcoDim/PMain/TopAt.lean. At a point `P` with `PSPoint.Valid`, the field stage's failure inside the
count's (`P.stage.pstF ≤ P.count.pst`), and a stage machine `St` meeting the field stage hypothesis at every frame
within `stagePlaysN` plays, the run `topRunPSF P L Sv St` is `topPS` with link 1's machine `L` (from `Link1NF`), the
reference reads `refPS J_ref N_ref`, the loop `loopM` of the count over `stagePS R St` and the solve `solvePS Sv` of
Theorem "The solve", and the final phase `P.Fm`. All are chosen from the parameters alone, before the loss.

`topPS_atF`: for every random loss `RL`, every minimiser `x°` of its mean on the ball and every centre `c` with
`f(retr c) ≤ f(x°) + G` (`f` the mean), the output's excess is above `0.46 G` with probability at most `topFail12 P`
and the bill is at most `topBill12 P`, the constants of the N3 statement. Each phase faces the frame oracle
`frameOracle RL fr` (BcoDim/Field/Main/Sim.lean): link 1 by `Link1NF`, the reference value by Lemma "Reference value" against a
random oracle (`ref_devF`, `ref_billF`), the loop by the count `RunSpecPSF` on the hypotheses `countHyps_atF`, and
the final phase by `final_fail_atF`, `final_bill_atF`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace BcoDim.PMain

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count BcoDim.Main BcoDim.Persp BcoDim.PRun BcoDim.Stage

/-- **The run of the octave by route PS at a point against random losses**, from link 1's machine `L`, the solve
`Sv` and the stage machine `St`. -/
noncomputable def topRunPSF (P : PSPoint) (L : Machine (Euc P.n) (Euc P.n) (LinkFrame P.n))
    (Sv : Machine (Euc P.n) (PSIn (Euc P.n) (Euc P.n)) (Euc P.n)) (St : Machine (Euc P.n) (Euc P.n) (Euc P.n)) :
    Stage P.n :=
  topPS P.stage.R (startPS P.stage.s) (measurable_startPS P.stage.s) L (refPS P.Jr P.Nr)
    (loopM P.count (stagePS P.stage.R St) (solvePS Sv)) P.Fm

/-- **The run of the octave by route PS at a point against random losses**: a machine chosen from the parameters
alone such that, for every random loss with mean `f`, every minimiser `x°` of `f` on the ball and every centre `c`
with `f(retr c) ≤ f(x°) + G`, the output's excess is above `0.46 G` with probability at most `topFail12 P` and the
bill is at most `topBill12 P`. -/
theorem topPS_atF (P : PSPoint) (hV : P.Valid) (hpstF : P.stage.pstF ≤ P.count.pst) (hL : Link1NF P.k P.Cw P.aw)
    (hRun : RunSpecPSF) (hSolve : PSSolveSpecF) (St : Machine (Euc P.n) (Euc P.n) (Euc P.n))
    (hSt : ∀ (φ : Euc P.n → ℝ) (ψs : ℝ) (Kout : Set (Euc P.n)), StageFrame' P.stage φ ψs Kout →
      StageSpecAtF P.stage φ ψs Kout St)
    (hStb : St.bound ≤ stagePlaysN P.Q) :
    ∃ S : Stage P.n, ∀ RL : RandLoss P.n, ∀ xo ∈ Metric.closedBall (0 : Euc P.n) 1,
      (∀ x ∈ Metric.closedBall (0 : Euc P.n) 1, RL.mean xo ≤ RL.mean x) → ∀ c : Euc P.n,
      RL.mean (retr c) ≤ RL.mean xo + P.G →
        S.olawF RL.oracle c {y | 23 / 50 * P.G < excess RL.mean y} ≤ ENNReal.ofReal P.topFail12 ∧
        S.ecostF RL.oracle (physBill RL.mean) c ≤ ENNReal.ofReal P.topBill12 := by
  classical
  obtain ⟨hFail, hLevel, hBill, hPath⟩ := hRun
  have hh0 := hV.h_pos
  obtain ⟨L, hLok, -, hLM⟩ := hL P.n hV.n_pos (P.h / 2) (by linarith) (by linarith [hV.h_le]) P.δ1 hV.δ1_pos
    hV.δ1_lt
  obtain ⟨Sv, hSvb, hSv⟩ := hSolve (Euc P.n) (Euc P.n) P.solve hV.solve_valid hV.solve_regime
    (by rw [finrank_euclideanSpace_fin, hV.solve_d])
  have hSv' : SolveGuarF P.solve Sv := hSv
  refine ⟨topRunPSF P L Sv St, fun RL xo hxo hmin c hc => ?_⟩
  have hf : RL.mean ∈ LossB P.n := RL.mean_mem
  have hRc := hV.stage_reg.toRegimeCore
  have hG : 0 < P.G := hV.stage_G ▸ hRc.pos_G
  have hxm : RL.mean xo = minB RL.mean :=
    le_antisymm (le_csInf ⟨RL.mean xo, Set.mem_image_of_mem RL.mean hxo⟩
      (by rintro _ ⟨x, hx, rfl⟩; exact hmin x hx)) (LossB.minB_le hf hxo)
  have hxoB : ‖xo‖ ≤ 1 := by simpa using hxo
  have hL0 : (0 : ℝ) ≤ 5 / 2 * √(2 / (P.n : ℝ)) := by positivity
  have hφm : ∀ fr : LinkFrame P.n, Measurable (frameLoss RL.mean fr) := fun fr =>
    (show Continuous fun z => ext RL.mean (fr.1 + fr.2.1 z) from
      (LossB.ext_lipschitz hf).continuous.comp (continuous_const.add fr.2.1.continuous)).measurable
  have hbm : ∀ fr : LinkFrame P.n, Measurable (octBill (frameLoss RL.mean fr) (RL.mean xo)) := fun fr =>
    ENNReal.measurable_ofReal.comp ((hφm fr).sub_const _)
  -- link 1
  obtain ⟨hLcost, hLgood⟩ := hLM RL xo hxo hmin
  have hρc : linkRho P.k (P.h / 2) RL.mean xo (retr c) ≤ 1 := by
    refine hV.rho RL.mean xo (retr c) ?_
    unfold Anchor.anchorLoss
    rw [LossB.ext_eq_of_mem hf (retr_mem c), LossB.ext_eq_of_mem hf hxo]
    nlinarith
  have hnorm : ‖retr c‖ ≤ √(P.n : ℝ) :=
    (norm_retr_le c).trans (Real.one_le_sqrt.2 (by exact_mod_cast hV.n_pos))
  have hLfail := hLgood (retr c) hnorm (by linarith)
  -- the good sets
  set T1 : Set (LinkFrame P.n) :=
    {fr | LinkFrameOK P.k (P.h / 2) fr ∧ Link1Good P.k P.Cw P.aw (P.h / 2) RL.mean xo (retr c) fr} with hT1
  set T2 : LinkFrame P.n → Set ℝ := fun fr => {r | |r - smoothed (frameLoss RL.mean fr) (1 / 2) 0| ≤ P.h / 4}
    with hT2
  set ubF : LinkFrame P.n → Euc P.n := fun fr => P.stage.R⁻¹ • compPS P.stage.s fr xo with hubF
  set JF : LinkFrame P.n → Euc P.n → ℝ := fun fr => JS P.stage (frameLoss RL.mean fr) (RL.mean xo) with hJF
  set T3 : LinkFrame P.n → ℝ → Set (Euc P.n × Bool) := fun fr _ =>
    {o | o.2 = false ∧ JF fr o.1 ≤ P.count.cout ∧ ‖o.1 - ubF fr‖ ≤ P.count.Cxi * P.count.K} with hT3
  set Lp := loopM P.count (stagePS P.stage.R St) (solvePS Sv) with hLp
  have hcount := fun fr (hfr : fr ∈ T1) r (hr : r ∈ T2 fr) =>
    countHyps_atF P hV hpstF hSt RL hxm hxoB hc hfr.1 hfr.2 hr Sv hSv'
  -- link 1's failure
  have h1 : L.olawF RL.oracle (retr c) T1ᶜ ≤ ENNReal.ofReal P.topP1 := by
    have hOK0 : L.olawF RL.oracle (retr c) {fr | LinkFrameOK P.k (P.h / 2) fr}ᶜ = 0 := by
      have hT : MeasurableSet {fr : LinkFrame P.n | LinkFrameOK P.k (P.h / 2) fr} :=
        (isClosed_linkFrameOK P.k (P.h / 2)).measurableSet
      unfold Machine.olawF
      rw [Measure.map_apply (L.measurable_out_finalF (O := RL.oracle) _) hT.compl]
      convert measure_empty (μ := L.PF RL.oracle)
      ext p
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_not]
      exact hLok _ _ _ _
    have hsub : T1ᶜ ⊆ {fr | LinkFrameOK P.k (P.h / 2) fr}ᶜ ∪
        {fr | ¬ Link1Good P.k P.Cw P.aw (P.h / 2) RL.mean xo (retr c) fr} := by
      intro fr hfr
      simp only [hT1, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or] at hfr
      rcases hfr with h | h
      · exact Or.inl h
      · exact Or.inr h
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [hOK0, zero_add]
    exact hLfail
  -- the reference value's failure
  have h2 : ∀ fr ∈ T1,
      (refPS P.Jr P.Nr).olawF (frameOracle RL fr) (fr, ()) (T2 fr)ᶜ ≤ ENNReal.ofReal P.topPRef := by
    intro fr hfr
    have hd := ref_devF (Euc P.n) (LinkFrame P.n × Unit) Unit (Euc P.n) P.Jr P.Nr hV.Nr_pos (fun _ y => y)
      measurable_snd (fun _ => ()) measurable_const (refStat_measurable (Euc P.n) P.Jr P.Nr) _ P.vr hL0 hV.vr_ge
      (frameOracle RL fr) (frameLoss RL.mean fr) (frameOracle_centred_one RL fr) (fr, ()) (frameLoss_lip hf hfr.1)
    refine (measure_mono fun r hr => ?_).trans hd
    simp only [hT2, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hr
    show 2 * √(P.vr / P.Nr) < |r - smoothed (frameLoss RL.mean fr) (1 / 2) 0|
    linarith [hV.ref_dev]
  -- the loop's failure
  have h3 : ∀ fr ∈ T1, ∀ r ∈ T2 fr,
      Lp.olawF (frameOracle RL fr) ((fr.1, fr.2.1, r), P.stage.R⁻¹ • startPS P.stage.s fr c)
        (T3 fr r)ᶜ ≤ ENNReal.ofReal P.count.epsRun := by
    intro fr hfr r hr
    obtain ⟨hFr, hVo, hStH, -, hSh, -⟩ := hcount fr hfr r hr
    have hfl := hFail P.count (Euc P.n) (PTheta P.n) (Euc P.n) hV.count_valid (stagePS P.stage.R St) (solvePS Sv)
      (fr.1, fr.2.1, r) (frameOracle RL fr) _ _ _ _ _ _ hFr hVo hStH hSh
    have hpa := hPath P.count (Euc P.n) (PTheta P.n) (Euc P.n) hV.count_valid (stagePS P.stage.R St) (solvePS Sv)
      (fr.1, fr.2.1, r) (frameOracle RL fr) _ _ _ _ _ hFr
    have hsub : (T3 fr r)ᶜ ⊆ {o | o.2 = true ∨ P.count.cout < JF fr o.1} ∪
        {o | ¬ ‖o.1 - ubF fr‖ ≤ P.count.Cxi * P.count.K} := by
      intro o ho
      simp only [hT3, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le, Bool.not_eq_false] at ho
      rcases ho with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (not_le.2 h)
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    calc _ ≤ ENNReal.ofReal P.count.epsRun + 0 := add_le_add hfl (le_of_eq (ae_iff.1 hpa))
      _ = _ := add_zero _
  -- the final phase's failure
  have h4 : ∀ fr ∈ T1, ∀ r ∈ T2 fr, ∀ o ∈ T3 fr r,
      P.Fm.olawF (frameOracle RL fr) (P.stage.R • o.1)
        (framePt fr ⁻¹' {y | 23 / 50 * P.G < excess RL.mean y}) ≤ ENNReal.ofReal P.topPFin := by
    intro fr hfr r hr o ho
    obtain ⟨hFr, -⟩ := hcount fr hfr r hr
    exact final_fail_atF P hV RL hxm hfr.1 ho.2.1 (psFrame_level_le hV.count_valid hFr ho.2.2)
  have hA : MeasurableSet {y : Euc P.n | 23 / 50 * P.G < excess RL.mean y} :=
    measurableSet_lt measurable_const ((LossB.measurable_physOracle hf).sub_const _)
  obtain ⟨hepsR, hcout0, hlev0, hbillB0⟩ := count_consts_nonneg hV.count_valid
  have hp1 : 0 ≤ P.topP1 := by unfold PSPoint.topP1; have := hV.Cw_nonneg; have := hV.δ1_pos; positivity
  have hpR : 0 ≤ P.topPRef := (Real.exp_pos _).le
  have hpF : 0 ≤ P.topPFin := by unfold PSPoint.topPFin; positivity
  refine ⟨(topPS_olawF_le P.stage.R (startPS P.stage.s) (measurable_startPS P.stage.s) RL L (refPS P.Jr P.Nr) Lp
    P.Fm c hA h1 h2 h3 (fun _ _ _ _ o ho => ho.1) h4).trans (le_of_eq ?_), ?_⟩
  · unfold PSPoint.topFail12
    rw [ENNReal.ofReal_add (by positivity) hpF, ENNReal.ofReal_add (by positivity) hepsR,
      ENNReal.ofReal_add hp1 hpR]
    simp only [add_assoc]
  -- the bill
  set gF : LinkFrame P.n → ℝ → Euc P.n × Bool → ℝ≥0∞ := fun fr _ o =>
    if fr ∈ T1 ∧ ‖o.1 - ubF fr‖ ≤ P.count.Cxi * P.count.K then
      ENNReal.ofReal (finalT P.Q * (2.12 * (P.G * JF fr o.1) + 0.01335 * P.G)) else ⊤ with hgF
  have hgFm : ∀ fr r, Measurable (gF fr r) := by
    intro fr r
    by_cases hfr : fr ∈ T1
    · have hS := smoothPhiAt_point P hV hf hxm hfr.1
      have hcont : Continuous (JF fr) := continuous_of_bounds (jS_upper P.stage hRc hS) (jS_lower P.stage hRc hS)
      have e : gF fr r = fun o => if ‖o.1 - ubF fr‖ ≤ P.count.Cxi * P.count.K then
          ENNReal.ofReal (finalT P.Q * (2.12 * (P.G * JF fr o.1) + 0.01335 * P.G)) else ⊤ := by
        funext o
        simp only [hgF, hfr, true_and]
      rw [e]
      refine Measurable.ite (measurableSet_le (measurable_fst.sub measurable_const).norm measurable_const) ?_
        measurable_const
      exact ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))
    · have e : gF fr r = fun _ => ⊤ := by
        funext o
        simp only [hgF, hfr, false_and, ite_false]
      rw [e]
      exact measurable_const
  have hRef : ∀ fr ∈ T1,
      (refPS P.Jr P.Nr).ecostF (frameOracle RL fr) (octBill (frameLoss RL.mean fr) (RL.mean xo)) (fr, ()) ≤
        ENNReal.ofReal P.topBRef := by
    intro fr hfr
    have hbill := ref_billF (Euc P.n) (LinkFrame P.n × Unit) Unit (Euc P.n) P.Jr P.Nr (fun _ y => y) measurable_snd
      (fun _ => ()) measurable_const (refStat_measurable (Euc P.n) P.Jr P.Nr) _ 1 (RL.mean xo) hL0 zero_le_one
      (frameOracle RL fr) (frameLoss RL.mean fr) (frameOracle_centred_one RL fr)
      (octBill (frameLoss RL.mean fr) (RL.mean xo)) (hbm fr) (fr, ()) (frameLoss_lip hf hfr.1) (frameLoss_ge hf hxm)
      (fun y => by rw [one_mul]; rfl)
    refine hbill.trans (ENNReal.ofReal_le_ofReal ?_)
    obtain ⟨hF1, -⟩ := cutPS_anchor hf hfr.1 hfr.2
    have hmono := Origin.smoothed_le_smoothed_of_le (Euc P.n) (frameLoss RL.mean fr) _ (1 / 2) 1 hL0
      (frameLoss_lip hf hfr.1) (frameLoss_convex hf) (by norm_num) (by norm_num) 0
    have hJN : (0 : ℝ) ≤ P.Jr * P.Nr := by positivity
    have hle : smoothed (frameLoss RL.mean fr) (1 / 2) 0 - RL.mean xo ≤ P.h := by linarith
    show 2 * (P.Jr * P.Nr * (1 * (smoothed (frameLoss RL.mean fr) (1 / 2) 0 - RL.mean xo))) ≤
      2 * (P.Jr * P.Nr * P.h)
    rw [one_mul]
    nlinarith
  have hLoopB : ∀ fr ∈ T1, ∀ r ∈ T2 fr,
      Lp.ecostF (frameOracle RL fr) (octBill (frameLoss RL.mean fr) (RL.mean xo))
        ((fr.1, fr.2.1, r), P.stage.R⁻¹ • startPS P.stage.s fr c) ≤ ENNReal.ofReal P.count.billB := by
    intro fr hfr r hr
    obtain ⟨hFr, hVo, hStH, hSb, hSh, hSbl⟩ := hcount fr hfr r hr
    exact hBill P.count (Euc P.n) (PTheta P.n) (Euc P.n) hV.count_valid (stagePS P.stage.R St) (solvePS Sv)
      (fr.1, fr.2.1, r) (frameOracle RL fr) (octBill (frameLoss RL.mean fr) (RL.mean xo)) _ _ _ _ _ _ (hbm fr) hFr
      hVo hStH hSb hSh hSbl
  have hF : ∀ fr ∈ T1, ∀ r ∈ T2 fr, ∀ o : Euc P.n × Bool, o.2 = false →
      P.Fm.ecostF (frameOracle RL fr) (octBill (frameLoss RL.mean fr) (RL.mean xo)) (P.stage.R • o.1) ≤
        gF fr r o := by
    intro fr hfr r hr o _
    by_cases hd : ‖o.1 - ubF fr‖ ≤ P.count.Cxi * P.count.K
    · obtain ⟨hFr, -⟩ := hcount fr hfr r hr
      have e : gF fr r o = ENNReal.ofReal (finalT P.Q * (2.12 * (P.G * JF fr o.1) + 0.01335 * P.G)) := by
        simp only [hgF, hfr, hd, and_self, ite_true]
      rw [e]
      exact final_bill_atF P hV RL hxm hfr.1 (psFrame_level_le hV.count_valid hFr hd)
    · have e : gF fr r o = ⊤ := by simp only [hgF, hd, and_false, ite_false]
      rw [e]
      exact le_top
  have hFint : ∀ fr ∈ T1, ∀ r ∈ T2 fr,
      ∫⁻ o, gF fr r o ∂(Lp.olawF (frameOracle RL fr)
        ((fr.1, fr.2.1, r), P.stage.R⁻¹ • startPS P.stage.s fr c)) ≤ ENNReal.ofReal P.topBFin := by
    intro fr hfr r hr
    obtain ⟨hFr, hVo, hStH, -, hSh, -⟩ := hcount fr hfr r hr
    have hpa := hPath P.count (Euc P.n) (PTheta P.n) (Euc P.n) hV.count_valid (stagePS P.stage.R St) (solvePS Sv)
      (fr.1, fr.2.1, r) (frameOracle RL fr) _ _ _ _ _ hFr
    have hlv := hLevel P.count (Euc P.n) (PTheta P.n) (Euc P.n) hV.count_valid (stagePS P.stage.R St) (solvePS Sv)
      (fr.1, fr.2.1, r) (frameOracle RL fr) _ _ _ _ _ _ hFr hVo hStH hSh
    have hT0 : (0 : ℝ) ≤ finalT P.Q := Nat.cast_nonneg _
    have hae : gF fr r =ᵐ[Lp.olawF (frameOracle RL fr)
        ((fr.1, fr.2.1, r), P.stage.R⁻¹ • startPS P.stage.s fr c)] fun o =>
        ENNReal.ofReal (finalT P.Q * 2.12 * P.G) * ENNReal.ofReal (JF fr o.1) +
          ENNReal.ofReal (finalT P.Q * 0.01335 * P.G) := by
      filter_upwards [hpa] with o ho
      have hJ0 : 0 ≤ JF fr o.1 := hFr.nonneg o.1
      have e : gF fr r o = ENNReal.ofReal (finalT P.Q * (2.12 * (P.G * JF fr o.1) + 0.01335 * P.G)) :=
        ite_eq_left ⟨hfr, ho⟩
      rw [e]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    rw [lintegral_congr_ae hae, lintegral_add_right _ measurable_const,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ, mul_one]
    calc ENNReal.ofReal (finalT P.Q * 2.12 * P.G) * ∫⁻ o, ENNReal.ofReal (JF fr o.1) ∂(Lp.olawF
          (frameOracle RL fr) ((fr.1, fr.2.1, r), P.stage.R⁻¹ • startPS P.stage.s fr c)) +
          ENNReal.ofReal (finalT P.Q * 0.01335 * P.G)
        ≤ ENNReal.ofReal (finalT P.Q * 2.12 * P.G) * ENNReal.ofReal P.count.levelB +
          ENNReal.ofReal (finalT P.Q * 0.01335 * P.G) := by gcongr
      _ = ENNReal.ofReal P.topBFin := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          unfold PSPoint.topBFin
          congr 1
          ring
  have hb := topPS_ecostF_le P.stage.R (startPS P.stage.s) (measurable_startPS P.stage.s) RL hxm L
    (refPS P.Jr P.Nr) Lp P.Fm c gF hgFm h1 hRef h2 hLoopB hF hFint
  refine hb.trans ?_
  -- the plays
  have hStb' : (stagePS P.stage.R St).bound ≤ stagePlaysN P.Q := by
    rw [stagePS_bound]
    exact hStb
  have hLb : (Lp.bound : ℝ) ≤ P.topNLoop := by
    rw [hLp, loopM_bound, solvePS_bound]
    unfold PSPoint.topNLoop
    push_cast
    have h1' : ((stagePS P.stage.R St).bound : ℝ) ≤ stagePlaysN P.Q := by exact_mod_cast hStb'
    have h2' : (Sv.bound : ℝ) ≤ 6 * P.solve.Nst P.solve.j1 := by exact_mod_cast hSvb
    gcongr
  have hFb : ((max 0 P.Fm.bound : ℕ) : ℝ) = P.topNFin := by
    rw [max_eq_right (Nat.zero_le _), PSPoint.Fm, finalM_bound_eq]
    unfold PSPoint.topNFin
    push_cast
    rw [mul_comm]
    rfl
  have hRb : ((refPS (n := P.n) P.Jr P.Nr).bound : ℝ) = P.topNRef := by
    rw [refPS_bound]
    unfold PSPoint.topNRef
    push_cast
    ring
  have hX1 := topAt_natCast_mul_le (m := (refPS (n := P.n) P.Jr P.Nr).bound + (Lp.bound + max 0 P.Fm.bound))
    (x := P.topNRef + P.topNLoop + P.topNFin) (by rw [Nat.cast_add, Nat.cast_add, hRb, hFb]; linarith) hp1
  have hX2 := topAt_natCast_mul_le (m := Lp.bound + max 0 P.Fm.bound) (x := P.topNLoop + P.topNFin)
    (by rw [Nat.cast_add, hFb]; linarith) hpR
  have hL1 : L.ecostF RL.oracle (physBill RL.mean) (retr c) ≤ ENNReal.ofReal P.topBL := hLcost (retr c)
  have hnR : 0 ≤ P.topNRef := by unfold PSPoint.topNRef; positivity
  have hnL : 0 ≤ P.topNLoop := by unfold PSPoint.topNLoop; positivity
  have hnF : 0 ≤ P.topNFin := by unfold PSPoint.topNFin; positivity
  have hBL : 0 ≤ P.topBL := by
    unfold PSPoint.topBL
    have := hV.Cw_nonneg
    positivity
  have hBR : 0 ≤ P.topBRef := by unfold PSPoint.topBRef; positivity
  have hBF : 0 ≤ P.topBFin := by unfold PSPoint.topBFin; positivity
  have e : P.topBill12 = P.topBL + (2 * (P.topNRef + P.topNLoop + P.topNFin) * P.topP1 + (P.topBRef +
      (2 * (P.topNLoop + P.topNFin) * P.topPRef + (P.count.billB + P.topBFin)))) := by
    unfold PSPoint.topBill12
    ring
  rw [e, ENNReal.ofReal_add hBL (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add hBR (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add hbillB0 hBF]
  gcongr

end BcoDim.PMain
