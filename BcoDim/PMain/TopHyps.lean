/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.TopDef
public import BcoDim.PMain.BridgeSolve
public import BcoDim.PMain.BridgeFrame
public import BcoDim.PMain.BridgeKout
public import BcoDim.Stage.Centre.Lemma
public import BcoDim.Main.Final.Params

/-!
# The count's hypotheses at a point, on a good frame and a good reference value

At a point `P` with `PSPoint.Valid`, for a loss `f ∈ LossB n` with its minimiser `x°` on the ball and a centre `c` with
`f(retr c) ≤ f(x°) + G`, on link 1's checks and good event at the level `h/2` and on the reference value's good event
`|f_ref - F_{1/2}(0)| ≤ h/4`, the six hypotheses of the count (`RunSpecPS`) hold for the loss in the frame
`φ = frameLoss f fr`, the scaled free energy `J = JS`, the stage `stagePS R (stageN Q)` of `lemmaStage_at`, the solve
`solvePS Sv` of Theorem "The solve" at `θ = (m₀, L₁, f_ref)` and its exact operation (`countHyps_at`): the frame
(bridge d), the exact operation (bridge c), the stage's good event and bill (bridge a, on the stage's frame of bridge
e), the solve's moments and bill (bridge b, on Lemma "The cut"'s `cut_psHyp`).

`SolveGuar P Sv` is the conclusion of `PSSolveSpec` for the machine `Sv`, after its plays bound.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal Pointwise

namespace BcoDim.PMain

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count BcoDim.Main BcoDim.Persp BcoDim.PRun BcoDim.Stage

attribute [local instance] Count.inhabE

/-- The guarantees of Theorem "The solve" for the machine `Sv`, at every input meeting (S1) to (S7). -/
def SolveGuar {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (P : Persp.PSParams) (Sv : Machine E (PSIn E E) E) : Prop :=
  ∀ (φ : E → ℝ) (b : E → ℝ≥0∞) (fs : ℝ) (i : PSIn E E), Measurable b → PSHyp P φ b fs i →
    ∀ N ∈ noiseN3,
      MemLp id 2 (Sv.olawN N φ i) ∧ ‖(∫ x, x ∂(Sv.olawN N φ i)) - psV P φ i‖ ≤ P.c / P.K ∧
        ∫ x, ‖x - psV P φ i‖ ^ 2 ∂(Sv.olawN N φ i) ≤ P.c / P.K ∧
        Sv.ecostN N φ b i ≤ ENNReal.ofReal (P.rate * P.playsBound)

namespace PSPoint

variable (P : PSPoint)

/-- The set `S = {w ∈ cut : M(w) ≤ B + 1}` at the frame `fr` and the reference value `f_ref`. -/
def Sset (f : Euc P.n → ℝ) (fr : LinkFrame P.n) (fref : ℝ) : Set (Euc P.n) :=
  {w | w ∈ psCut P.solve fr.1 fr.2.1 ∧ psM P.solve (frameLoss f fr) fref w ≤ P.solve.B + 1}

/-- The stage of the stage lemma at the point. -/
noncomputable def St : Machine (Euc P.n) (Euc P.n) (Euc P.n) := N3.stageN P.Q

/-- The count's stage: the stage read in scaled coordinates. -/
noncomputable def StPS : Machine (Euc P.n) (Euc P.n) (Euc P.n) := stagePS P.stage.R P.St

end PSPoint

/-- The loss in the frame is `(5/2)(2/n)^{1/2}`-Lipschitz in the final phase's form. -/
theorem frameLoss_finalL (P : PSPoint) (hV : P.Valid) {f : Euc P.n → ℝ} (hf : f ∈ LossB P.n) {fr : LinkFrame P.n}
    {k : Anchor.LGConst} {h : ℝ} (hok : LinkFrameOK k h fr) (x y : Euc P.n) :
    |frameLoss f fr x - frameLoss f fr y| ≤ finalL P.Q * ‖x - y‖ := by
  have e : finalL P.Q = 5 / 2 * √(2 / (P.n : ℝ)) := by
    show 5 / 2 * P.stage.CL / √(P.stage.n : ℝ) = _
    rw [hV.stage_CL, hV.stage_n, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [e]
  exact frameLoss_lip hf hok x y

/-- Lemma 4.2 of the paper for the loss in the frame at the stage's parameters. -/
theorem smoothPhiAt_point (P : PSPoint) (hV : P.Valid) {f : Euc P.n → ℝ} (hf : f ∈ LossB P.n) {xo : Euc P.n}
    (hxo : f xo = minB f) {fr : LinkFrame P.n} {k : Anchor.LGConst} {h : ℝ} (hok : LinkFrameOK k h fr) :
    SmoothPhiAt P.Q (smoothed (frameLoss f fr) P.stage.s) (f xo) :=
  final_smoothPhiAt hV.stage_reg.toRegimeCore (by rw [finrank_euclideanSpace_fin]; exact hV.stage_n.symm)
    (frameLoss_convex hf) (frameLoss_finalL P hV hf hok) (frameLoss_ge hf hxo)

/-- **The count's hypotheses at a good frame and a good reference value.** -/
theorem countHyps_at (P : PSPoint) (hV : P.Valid) {f : Euc P.n → ℝ} (hf : f ∈ LossB P.n) {xo : Euc P.n}
    (hxo : f xo = minB f) (hxoB : ‖xo‖ ≤ 1) {c : Euc P.n} (hc : f (retr c) ≤ f xo + P.G) {fr : LinkFrame P.n}
    (hok : LinkFrameOK P.k (P.h / 2) fr) (hgood : Link1Good P.k P.Cw P.aw (P.h / 2) f xo (retr c) fr) {fref : ℝ}
    (href : |fref - smoothed (frameLoss f fr) (1 / 2) 0| ≤ P.h / 4)
    (Sv : Machine (Euc P.n) (PSIn (Euc P.n) (Euc P.n)) (Euc P.n)) (hSv : SolveGuar P.solve Sv) :
    PSFrame P.count (JS P.stage (frameLoss f fr) (f xo)) (gJS P.stage (frameLoss f fr)) (P.Sset f fr fref)
        (P.stage.R⁻¹ • compPS P.stage.s fr xo) (P.stage.R⁻¹ • startPS P.stage.s fr c) ∧
      VOpHyp P.count (P.Sset f fr fref) (P.stage.R⁻¹ • compPS P.stage.s fr xo)
        (vOpPS P.solve (frameLoss f fr) (fr.1, fr.2.1, fref)) ∧
      StageHypPS P.count (frameLoss f fr) (JS P.stage (frameLoss f fr) (f xo)) (gJS P.stage (frameLoss f fr))
        (P.Sset f fr fref) P.StPS ∧
      StageBillPS P.count (frameLoss f fr) (octBill (frameLoss f fr) (f xo)) (JS P.stage (frameLoss f fr) (f xo))
        P.StPS ∧
      SolveHypPS P.count (frameLoss f fr) (vOpPS P.solve (frameLoss f fr) (fr.1, fr.2.1, fref)) (solvePS Sv)
        (fr.1, fr.2.1, fref) ∧
      SolveBillPS P.count (frameLoss f fr) (octBill (frameLoss f fr) (f xo)) (solvePS Sv) (fr.1, fr.2.1, fref) := by
  have hR := hV.stage_reg
  have hRc := hR.toRegimeCore
  have hRp : 0 < P.stage.R := hRc.pos_R
  have hh : 0 < P.solve.h := hV.solve_h ▸ hV.h_pos
  have hh1 : P.solve.h ≤ 4 / 5 := hV.solve_h ▸ hV.h_le
  have hRR : P.solve.R = P.stage.R := hV.solve_R.trans hV.stage_R.symm
  have hok' : LinkFrameOK P.k (P.solve.h / 2) fr := by rw [hV.solve_h]; exact hok
  have hgood' : Link1Good P.k P.Cw P.aw (P.solve.h / 2) f xo (retr c) fr := by rw [hV.solve_h]; exact hgood
  have href' : |fref - smoothed (frameLoss f fr) (1 / 2) 0| ≤ P.solve.h / 4 := by rw [hV.solve_h]; exact href
  have hKpos : 0 < P.count.K := lt_of_lt_of_le one_pos hV.count_valid.K_ge
  have hφ : Measurable (frameLoss f fr) := (show Continuous fun z => ext f (fr.1 + fr.2.1 z) from
    (LossB.ext_lipschitz hf).continuous.comp (continuous_const.add fr.2.1.continuous)).measurable
  have hS := smoothPhiAt_point P hV hf hxo hok
  have hρ : linkRho P.k (P.solve.h / 2) f xo (retr c) ≤ 1 := by
    rw [hV.solve_h]
    refine hV.rho f xo (retr c) ?_
    unfold Anchor.anchorLoss
    rw [LossB.ext_eq_of_mem hf (retr_mem c), LossB.ext_eq_of_mem hf (by simpa using hxoB)]
    have hG := hRc.pos_G
    rw [hV.stage_G] at hG
    nlinarith
  have hD1 : (Anchor.anchorPar P.k P.n (Anchor.anchorHorizon P.k P.n (P.solve.h / 2))).D1 ≤
      P.count.K * P.stage.R := by
    rw [hV.solve_h, hV.stage_R]
    exact hV.D1_le
  -- bridge d
  have hframe := psFrame_at P.count P.stage P.solve hRc hS hV.cut hh hh1 hRR hV.solve_CK hV.K_eq hf hxo hxoB hok'
    hgood' (by rw [hV.stage_G]; exact hc) hρ href' hD1 (by rw [hV.solve_h, hV.stage_G]; exact hV.Jub)
    (by rw [hV.solve_h, hV.stage_G]; exact hV.Jxi0) hV.cxi0
  -- bridge e and the stage lemma
  have hlog : 1 ≤ 2 * (P.n : ℝ) / (P.solve.h / 2) := by
    rw [hV.solve_h, le_div_iff₀ (by linarith [hV.h_pos])]
    have : (1 : ℝ) ≤ P.n := by exact_mod_cast hV.n_pos
    linarith [hV.h_le]
  have hDpos : 0 < P.stage.D := lt_of_lt_of_le hRp hRc.R_le_D
  have hkout := stageFrame_at P.stage P.solve P.count hV.stage_n hV.stage_CL hDpos hV.cut hh hh1 hRR hRp
    hV.solve_CK hV.K_eq hf hxo hok' hgood' href' hV.Cw_nonneg hlog
    (by rw [hV.solve_h]; exact hV.D1_pos) hD1 (by rw [hV.solve_h, hV.stage_R]; exact hV.KR_le)
    (by rw [hV.stage_R]; exact hV.stage_D) (by rw [hV.solve_h]; exact hV.width)
  have hspec := lemmaStage_at P.stage hR (frameLoss f fr) (f xo) _ hkout
  -- bridge a
  have hst := stageHypPS_of_at P.stage hR P.count hφ hspec hKpos (by rw [hV.stage_R]; exact hV.stage_D)
    hV.bSF hV.bU (by rw [hV.stage_R, hV.stage_G]; exact hV.eNorm) hV.pst
  have hsb := stageBillPS_of_at P.stage hRc P.count hφ hspec hS (by rw [hV.stage_G]; exact hV.B0)
    (by rw [hV.stage_G]; exact hV.B1)
  -- the solve's hypotheses (S1) to (S7) by Lemma "The cut"
  have hhyp : ∀ a s : Euc P.n, ‖a‖ ≤ P.count.aAb →
      PSHyp P.solve (frameLoss f fr) (octBill (frameLoss f fr) (f xo)) (f xo) (fr.1, fr.2.1, fref, a, s) :=
    fun a s ha => cut_psHyp P.solve hV.cut hV.solve_d hh hh1 hf hxo hxoB hok hgood' href' (ha.trans hV.aAb_le)
  have hb : Measurable (octBill (frameLoss f fr) (f xo)) := ENNReal.measurable_ofReal.comp (hφ.sub_const _)
  have hSv' := fun i hi => hSv (frameLoss f fr) (octBill (frameLoss f fr) (f xo)) (f xo) i hb hi
  -- bridge c
  have hpsh := hhyp 0 0 (by rw [norm_zero]; linarith [hV.count_valid.aAb_ge])
  have hdata := perspData_ps P.solve hV.solve_valid (by positivity) (frameLoss_lip hf hok) (frameLoss_convex hf)
    fr.1 fr.2.1 fref hpsh.m_le hpsh.level_le
  have hnu : ‖P.solve.R⁻¹ • compPS P.stage.s fr xo‖ ≤ P.solve.CK * P.solve.K := by
    rw [hV.solve_CK, one_mul, hV.K_eq, hRR]
    exact hframe.ub_le
  obtain ⟨hhalf, hMhalf⟩ := cut_half P.solve hV.cut hh hh1 (hRR ▸ hRp) hf hxo hxoB hok' hgood' href'
    hRc.pos_s.le hRc.s_le hnu
  rw [hRR] at hhalf hMhalf
  have hvop := vOpHyp_of_persp P.solve P.count (φ := frameLoss f fr) (fr.1, fr.2.1, fref) hdata hhalf hMhalf
    hframe.ub_le hV.K_eq hV.Csg hV.bp hV.blead hV.vmax
  exact ⟨hframe, hvop, hst, hsb,
    solveHypPS_of_spec P.solve P.count Sv hSv' (fr.1, fr.2.1, fref) hhyp hV.K_eq hKpos hV.cs,
    solveBillPS_of_spec P.solve P.count Sv hSv' (fr.1, fr.2.1, fref) hhyp hV.Bsv⟩

end BcoDim.PMain
