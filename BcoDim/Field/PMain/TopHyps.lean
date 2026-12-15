/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.TopHyps
public import BcoDim.Field.PMain.BridgeStage
public import BcoDim.Field.PMain.BridgeSolve
public import BcoDim.Field.Main.Sim

@[expose] public section

/-!
# The count's hypotheses at a point against a random loss

The field form of BcoDim/PMain/TopHyps.lean. At a point `P` with `PSPoint.Valid`, the field failure `p^F_st ≤ p_st`
of the count, a stage `St` meeting the field stage lemma at the point (`StageSpecAtF` at every frame), a random loss
`RL` with a minimiser `x°` of its mean and a centre with `RL.mean (retr c) ≤ RL.mean x° + G`, on link 1's checks and
good event and on the reference value's good event, the six hypotheses of the field count (`RunSpecPSF`) hold against
the frame oracle `frameOracle RL fr` (`countHyps_atF`).

* `frameOracle_stageOracleF`, `frameOracle_psOracleF`: the frame oracle of a good frame is in the stage's class and in
  the solve's class: centred at the frame loss of the mean with proxy `1/4`, two reads at one point within `1` (the
  losses take values in `[0, 1]` on the ball and the correction is known), every realisation `ext (L θ) (m + A ·)`
  Lipschitz as the radial extension of a loss of `LossB`.
* `SolveGuarF P Sv`: the conclusion of `PSSolveSpecF` for the machine `Sv`, after its plays bound.
-/

open MeasureTheory
open scoped ENNReal Pointwise

namespace BcoDim.PMain

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count BcoDim.Main BcoDim.Persp BcoDim.PRun BcoDim.Stage

attribute [local instance] Count.inhabE

/-- The guarantees of Theorem "The solve" for the machine `Sv`, at every input meeting (S1) to (S7) and every oracle of
the solve's class. -/
def SolveGuarF {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (P : Persp.PSParams) (Sv : Machine E (PSIn E E) E) : Prop :=
  ∀ (O : ROracle E) (φ : E → ℝ) (b : E → ℝ≥0∞) (fs : ℝ) (i : PSIn E E), Measurable b → PSHyp P φ b fs i →
    PSOracleF O φ i →
      MemLp id 2 (Sv.olawF O i) ∧ ‖(∫ x, x ∂(Sv.olawF O i)) - psV P φ i‖ ≤ P.c / P.K ∧
        ∫ x, ‖x - psV P φ i‖ ^ 2 ∂(Sv.olawF O i) ≤ P.c / P.K ∧
        Sv.ecostF O b i ≤ ENNReal.ofReal (P.rate * P.playsBound)

variable {n : ℕ}

/-- Two reads of the frame oracle at one point differ by at most `1`. -/
theorem frameOracle_range (RL : RandLoss n) (fr : LinkFrame n) (x : Euc n) (θ θ' : (frameOracle RL fr).Θ) :
    |(frameOracle RL fr).ev θ x - (frameOracle RL fr).ev θ' x| ≤ 1 := by
  rw [frameOracle_ev, frameOracle_ev, ext_eq_add_corr, ext_eq_add_corr]
  have h1 := RL.mem_Icc θ _ (retr_mem (framePt fr x))
  have h2 := RL.mem_Icc θ' _ (retr_mem (framePt fr x))
  rw [abs_le]
  simp only [physOracle] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Every realisation of the frame oracle is `5/2`-Lipschitz in the physical coordinates `m + A ·`. -/
theorem frameOracle_lip (RL : RandLoss n) (fr : LinkFrame n) (θ : (frameOracle RL fr).Θ) (x y : Euc n) :
    |(frameOracle RL fr).ev θ x - (frameOracle RL fr).ev θ y| ≤ 5 / 2 * ‖fr.2.1 (x - y)‖ := by
  rw [frameOracle_ev, frameOracle_ev]
  have hl := (LossB.ext_lipschitz (RL.mem θ)).dist_le_mul (framePt fr x) (framePt fr y)
  rw [Real.dist_eq, dist_eq_norm] at hl
  have e : framePt fr x - framePt fr y = fr.2.1 (x - y) := by
    simp only [framePt, add_sub_add_left_eq_sub, map_sub]
  rw [e] at hl
  simpa using hl

/-- On a good frame the frame oracle is in the stage's class at the frame's Lipschitz constant. -/
theorem frameOracle_stageOracleF (P : PSPoint) (hV : P.Valid) (RL : RandLoss P.n) {fr : LinkFrame P.n}
    {k : Anchor.LGConst} {h : ℝ} (hok : LinkFrameOK k h fr) :
    StageOracleF (frameOracle RL fr) (frameLoss RL.mean fr) (5 / 2 * P.stage.CL / √(P.stage.n : ℝ)) := by
  have e : 5 / 2 * P.stage.CL / √(P.stage.n : ℝ) = 5 / 2 * √(2 / (P.n : ℝ)) := by
    rw [hV.stage_CL, hV.stage_n, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  refine ⟨frameOracle_centred RL fr, frameOracle_range RL fr, fun θ x y => ?_⟩
  rw [e, frameOracle_ev, frameOracle_ev]
  exact frameLoss_lip (RL.mem θ) hok x y

/-- The frame oracle is in the solve's class at every input of the frame. -/
theorem frameOracle_psOracleF (RL : RandLoss n) (fr : LinkFrame n) (fref : ℝ) (a s : Euc n) :
    PSOracleF (frameOracle RL fr) (frameLoss RL.mean fr) (fr.1, fr.2.1, fref, a, s) :=
  ⟨frameOracle_centred RL fr, frameOracle_range RL fr, frameOracle_lip RL fr⟩

/-- **The count's hypotheses at a good frame and a good reference value, against a random loss.** -/
theorem countHyps_atF (P : PSPoint) (hV : P.Valid) (hpstF : P.stage.pstF ≤ P.count.pst)
    {St : Machine (Euc P.n) (Euc P.n) (Euc P.n)}
    (hSt : ∀ (φ : Euc P.n → ℝ) (ψs : ℝ) (Kout : Set (Euc P.n)), StageFrame' P.stage φ ψs Kout →
      StageSpecAtF P.stage φ ψs Kout St)
    (RL : RandLoss P.n) {xo : Euc P.n}
    (hxo : RL.mean xo = minB RL.mean) (hxoB : ‖xo‖ ≤ 1) {c : Euc P.n} (hc : RL.mean (retr c) ≤ RL.mean xo + P.G)
    {fr : LinkFrame P.n} (hok : LinkFrameOK P.k (P.h / 2) fr)
    (hgood : Link1Good P.k P.Cw P.aw (P.h / 2) RL.mean xo (retr c) fr) {fref : ℝ}
    (href : |fref - smoothed (frameLoss RL.mean fr) (1 / 2) 0| ≤ P.h / 4)
    (Sv : Machine (Euc P.n) (PSIn (Euc P.n) (Euc P.n)) (Euc P.n)) (hSv : SolveGuarF P.solve Sv) :
    PSFrame P.count (JS P.stage (frameLoss RL.mean fr) (RL.mean xo)) (gJS P.stage (frameLoss RL.mean fr))
        (P.Sset RL.mean fr fref) (P.stage.R⁻¹ • compPS P.stage.s fr xo) (P.stage.R⁻¹ • startPS P.stage.s fr c) ∧
      VOpHyp P.count (P.Sset RL.mean fr fref) (P.stage.R⁻¹ • compPS P.stage.s fr xo)
        (vOpPS P.solve (frameLoss RL.mean fr) (fr.1, fr.2.1, fref)) ∧
      StageHypPSF P.count (frameOracle RL fr) (JS P.stage (frameLoss RL.mean fr) (RL.mean xo))
        (gJS P.stage (frameLoss RL.mean fr)) (P.Sset RL.mean fr fref) (stagePS P.stage.R St) ∧
      StageBillPSF P.count (frameOracle RL fr) (octBill (frameLoss RL.mean fr) (RL.mean xo))
        (JS P.stage (frameLoss RL.mean fr) (RL.mean xo)) (stagePS P.stage.R St) ∧
      SolveHypPSF P.count (frameOracle RL fr) (vOpPS P.solve (frameLoss RL.mean fr) (fr.1, fr.2.1, fref))
        (solvePS Sv) (fr.1, fr.2.1, fref) ∧
      SolveBillPSF P.count (frameOracle RL fr) (octBill (frameLoss RL.mean fr) (RL.mean xo)) (solvePS Sv)
        (fr.1, fr.2.1, fref) := by
  set f := RL.mean with hfdef
  have hf : f ∈ LossB P.n := RL.mean_mem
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
  have hspec := hSt (frameLoss f fr) (f xo) _ hkout
  have hOst := frameOracle_stageOracleF P hV RL hok
  -- bridge a
  have hst := stageHypPSF_of_at P.stage hR P.count hspec hOst hKpos (by rw [hV.stage_R]; exact hV.stage_D)
    hV.bSF hV.bU (by rw [hV.stage_R, hV.stage_G]; exact hV.eNorm) hpstF
  have hsb := stageBillPSF_of_at P.stage hRc P.count hφ hspec hOst hS (by rw [hV.stage_G]; exact hV.B0)
    (by rw [hV.stage_G]; exact hV.B1)
  -- the solve's hypotheses (S1) to (S7) by Lemma "The cut"
  have hhyp : ∀ a s : Euc P.n, ‖a‖ ≤ P.count.aAb →
      PSHyp P.solve (frameLoss f fr) (octBill (frameLoss f fr) (f xo)) (f xo) (fr.1, fr.2.1, fref, a, s) :=
    fun a s ha => cut_psHyp P.solve hV.cut hV.solve_d hh hh1 hf hxo hxoB hok hgood' href' (ha.trans hV.aAb_le)
  have hb : Measurable (octBill (frameLoss f fr) (f xo)) := ENNReal.measurable_ofReal.comp (hφ.sub_const _)
  have hSv' := fun i hi hO =>
    hSv (frameOracle RL fr) (frameLoss f fr) (octBill (frameLoss f fr) (f xo)) (f xo) i hb hi hO
  have hOps : ∀ a s : Euc P.n, PSOracleF (frameOracle RL fr) (frameLoss f fr) (fr.1, fr.2.1, fref, a, s) :=
    fun a s => frameOracle_psOracleF RL fr fref a s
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
    solveHypPSF_of_spec P.solve P.count Sv hSv' (fr.1, fr.2.1, fref) hhyp hOps hV.K_eq hKpos hV.cs,
    solveBillPSF_of_spec P.solve P.count Sv hSv' (fr.1, fr.2.1, fref) hhyp hOps hV.Bsv⟩

end BcoDim.PMain
