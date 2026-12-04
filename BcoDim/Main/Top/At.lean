/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Top.At.Run
public import BcoDim.Main.Top.BillDef
public import BcoDim.Main.Top.Bill
public import BcoDim.Count.InductionAlg
public import BcoDim.Origin.OriginHP
public import BcoDim.Origin.Tilt
public import BcoDim.Stage.Mom.Item3
public import BcoDim.Main.SolveHyp
public import BcoDim.Solve.HypGood
public import BcoDim.Count.Bill.Out
public import BcoDim.Main.Final.Frame
public import BcoDim.Main.TiltHyp
public import BcoDim.Main.Top.Fail

@[expose] public section

/-!
# The run of the octave at a point: its machines, its failure and its bill

At a point `P` of the inputs `inputs18 k C a` (valid, with the first orders `Point.Pos`), the run of the octave
`topRun P L Om St Tm Sv` is `topM` with the start `frameX0 P`, the first link `L` of `Link1N k C a` at the level `h₁`
and the confidence `δ₁ = (G/n)²`, the origin `Om` of Proposition F.8 of the paper on the frame itself,
the run of the count
`Run.runM P.count (stageGrad γ St) Tm Sv` with the stage `St` of the stage lemma and the tilt `Tm` of the tilt lemma,
and the final stage `finalM (finalPar P)`, and the solve `pointSv P hV` (whose `SolveHyp` is `solveHyp_at`). All are
chosen from the parameters alone. `topM_at`: from every centre `c` with `f(retr c) ≤ f(x°) + G`, under every noise
of the class N3,

* the output's excess is above `0.46 G` with probability at most `topFail = p₁ + δ_o + p_A + c_fin/0.46`
  (Top/BillDef.lean): link 1 fails with probability at most `p₁ = C/n₁ + δ₁` (its checks hold on every path), the
  origin with `δ_o`, the run of the count with `p_A` (`RunSpec` at a good frame and a good origin,
  `run_fail_frame`), and from a point with `Φ(z) - f(x°) ≤ c_out G` the final stage lands above `0.46 G` with
  probability at most `c_fin/0.46` (Markov's inequality on its value
  `Φ(z) - f(x°) + (0.02 G + 4(Φ(z) - f(x°)))/200 + 0.04 G ≤ c_fin G`, `final_fail_frame`; `c_out ≤ 0.29` from
  `c_fin ≤ c̄_fin`);
* the bill is at most `topBill` (`topM_ecostN_le` with link 1's bill, the origin's in the frame's currency, the run's
  `runBill` from `RunBillSpec`, the final stage's `0.64 G T` at a good centre, and the plays of the later phases at
  excess at most `2` weighted by the failures); the solve's bills are `c_Vg + c_Vz (Z)₊` at a good stage and
  `c_Vb` at an admissible input (`Solve.ecostN_hypSv_good_le`, `Solve.ecostN_hypSv_adm_le` at the bill's scale `1`).
  Off the run's good set the final stage starts within `55 D` of the comparator `u`: the run's output lies within
  `K R₀ E_max^{1/2} ≤ 2 voteB D` of its start almost surely (`Run.runM_out_near`), and the start within
  `(1 + √2) D₁` of `u`; there `f̂(u) - f(x°) ≤ G/40` (`smoothed_frameComp_le`) and the final stage bills at most
  `topBFfar = G T (0.07 + 91 (D/R₀)²)` (`frameLoss_final_bill_far`), weighted by the run's failure `p_A`.

The run's guarantees `RunSpec` and `RunBillSpec` are read as hypotheses. The one fact of large `n` read here is the
centre's, `ρ_v ≤ 1` for `φ(v) - φ(x°) ≤ G` (`hρ`, which `eventually_linkRho_le_one` gives at `c = 1`).
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Main

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count BcoDim.Stage BcoDim.Origin Anchor

attribute [local instance] Run.inhab

/-! ### The plays of the machines -/

theorem topAt_iterM_bound {X β : Type} [MeasurableSpace X] [MeasurableSpace β] [Inhabited X]
    (R : Machine X β β) : ∀ m, (iterM R m).bound = m * R.bound
  | 0 => (zero_mul _).symm
  | m + 1 => by
    show R.bound + (iterM R m).bound = (m + 1) * R.bound
    rw [topAt_iterM_bound R m]
    ring

/-- The plays of the run of the count, `K (plays of the tilt + of the stage + of the solve)`. -/
theorem runM_bound (C : CountParams) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (St : Machine E E E) (Tm : Machine E (E × Run.Fam E) E)
    (Sv : Machine E (E × Run.Fam E × E × E) E) :
    (Run.runM C St Tm Sv).bound = C.K * (Tm.bound + (St.bound + Sv.bound)) := by
  show 0 + ((Run.stagesM C St Tm Sv C.K).bound + 0) = _
  rw [Run.stagesM, Machine.seqM_bound]
  simp [Run.stageM, Run.liveM, Run.tiltQ, Run.stageQ, Run.solveQ, Machine.queryStep_bound, Count.condM,
    Machine.pure]

attribute [local instance] Count.inhabE in
/-- The plays of the final stage, `2 T`. -/
theorem finalM_bound (n : ℕ) (F : FinPar) (Q : OctParams) : (finalM (E := Euc n) F Q).bound = F.T * 2 := by
  show (iterM (pairM F Q) F.T).bound + 0 = _
  rw [topAt_iterM_bound]
  rfl

/-! ### The run of the octave from its machines -/

/-- The run of the octave from its machines: link 1, the origin, the run of the count with the stage read as a
gradient estimate, and the final stage. -/
noncomputable def topRun (P : Point) (L : Machine (Euc P.n) (Euc P.n) (LinkFrame P.n))
    (Om : Machine (Euc P.n) Unit (Euc P.n × Bool)) (St : Machine (Euc P.n) (Euc P.n) (Euc P.n))
    (Tm : Machine (Euc P.n) (Euc P.n × Run.Fam (Euc P.n)) (Euc P.n))
    (Sv : Machine (Euc P.n) (Euc P.n × Run.Fam (Euc P.n) × Euc P.n × Euc P.n) (Euc P.n)) : Stage P.n :=
  topM (frameX0 P) (measurable_frameX0 P) L Om (Run.runM P.count (stageGrad P.stage.γ St) Tm Sv)
    (finalM (finalPar P) P.stage.toOctParams)

/-! ### The final stage on the run's good set -/

/-- `c_out ≤ 0.29`: from `c_fin ≤ c̄_fin` at `abs18`. -/
theorem cout_le (P : Point) (hV : P.Valid) {k : LGConst} {C : ℝ} {a : ℕ} (hP : P.toInputs = inputs18 k C a) :
    P.count.cout ≤ 0.29 := by
  have hA := Point.A_eq hP
  have h := hV.count.cfin_le
  have hg : P.count.gapE = 1 / 50 := by show P.A.gapE = _; rw [hA]; rfl
  have hr : P.count.finReg = 100 := by show P.A.finReg = _; rw [hA]; rfl
  have ht : P.count.finTol = 1 / 25 := by show P.A.finTol = _; rw [hA]; rfl
  have hb : P.count.cfinBar = 1 / 5 := by show P.A.cfinBar = _; rw [hA]; rfl
  unfold CountParams.cfin at h
  rw [hg, hr, ht, hb] at h
  norm_num at h ⊢
  linarith

/-- **The final stage's failure at `0.46 G`** from a point of the run's good set `Φ(z) - f(x°) ≤ c_out G`: at most
`c_fin/0.46`, by Markov's inequality on its value. -/
theorem final_fail_frame (P : Point) (hV : P.Valid) (hp : P.Pos) {k : LGConst} {C : ℝ} {a : ℕ}
    (hP : P.toInputs = inputs18 k C a) {f : Euc P.n → ℝ} (hf : f ∈ LossB P.n) {xo : Euc P.n}
    (hxm : f xo = minB f) {fr : LinkFrame P.n} {h : ℝ} (hok : LinkFrameOK k h fr) {z : Euc P.n}
    (hz : freeEnergy (smoothed (frameLoss f fr) P.stage.s) P.stage.ν P.stage.γ z - f xo ≤ P.count.cout * P.count.G)
    {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (finalM (finalPar P) P.stage.toOctParams).olawN N (frameLoss f fr) z
      {w | 23 / 50 * P.G < frameLoss f fr w - f xo} ≤ ENNReal.ofReal (topP4 P) := by
  have hA := Point.A_eq hP
  have hG : 0 < P.G := hp.G_pos
  have hc := cout_le P hV hP
  set X := freeEnergy (smoothed (frameLoss f fr) P.stage.s) P.stage.ν P.stage.γ z - f xo with hX
  have hz' : X ≤ P.count.cout * P.G := hz
  have hX8 : X ≤ 0.8 * P.G := by nlinarith
  have hval := frameLoss_final_value hV hf hok hxm hX8 hN
  have hφ : Measurable (frameLoss f fr) := (continuous_of_lip (frameLoss_lip hf hok)).measurable
  have hgm : Measurable fun w => ENNReal.ofReal (frameLoss f fr w - f xo) :=
    ENNReal.measurable_ofReal.comp (hφ.sub_const _)
  have hε : ENNReal.ofReal (23 / 50 * P.G) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hsub : {w | 23 / 50 * P.G < frameLoss f fr w - f xo} ⊆
      {w | ENNReal.ofReal (23 / 50 * P.G) ≤ ENNReal.ofReal (frameLoss f fr w - f xo)} :=
    fun w hw => ENNReal.ofReal_le_ofReal (le_of_lt hw)
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hgm.aemeasurable hε ENNReal.ofReal_ne_top).trans ?_)
  have hcf : X + (0.02 * P.G + 4 * X) / 200 + 0.04 * P.G ≤ P.count.cfin * P.G := by
    have hg : P.count.gapE = 1 / 50 := by show P.A.gapE = _; rw [hA]; rfl
    have hr : P.count.finReg = 100 := by show P.A.finReg = _; rw [hA]; rfl
    have ht : P.count.finTol = 1 / 25 := by show P.A.finTol = _; rw [hA]; rfl
    unfold CountParams.cfin
    rw [hg, hr, ht]
    norm_num
    nlinarith
  calc (∫⁻ w, ENNReal.ofReal (frameLoss f fr w - f xo)
          ∂(finalM (finalPar P) P.stage.toOctParams).olawN N (frameLoss f fr) z) / ENNReal.ofReal (23 / 50 * P.G)
      ≤ ENNReal.ofReal (P.count.cfin * P.G) / ENNReal.ofReal (23 / 50 * P.G) :=
        ENNReal.div_le_div_right (hval.trans (ENNReal.ofReal_le_ofReal hcf)) _
    _ = ENNReal.ofReal (topP4 P) := by
        rw [← ENNReal.ofReal_div_of_pos (by positivity)]
        congr 1
        unfold topP4
        field_simp

/-! ### The run of the octave -/

theorem topAt_natCast_mul_le {m m' : ℕ} (hm : m ≤ m') (p : ℝ) :
    (m : ℝ≥0∞) * 2 * ENNReal.ofReal p ≤ ENNReal.ofReal ((m' : ℝ) * 2 * p) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_ofNat]
  gcongr

/-- The rows of the failure and of the bill are nonnegative at a valid point. -/
theorem topBill_rows_nonneg (P : Point) (hV : P.Valid) (hp : P.Pos) {k : LGConst} {C : ℝ} {a : ℕ}
    (hP : P.toInputs = inputs18 k C a) (hC : 0 ≤ C) :
    0 ≤ topP1 P ∧ 0 ≤ P.δo ∧ 0 ≤ runFail P ∧ 0 ≤ topBL P ∧ 0 ≤ topBO P ∧
      0 ≤ runBill P (Solve.cVgOf P.count P.solve 1) (Solve.cVzOf P.count P.solve 1) (Solve.cVbOf P.count P.solve 1) ∧
      0 ≤ topBFfar P ∧ 0 ≤ topBF P := by
  have hA := Point.A_eq hP
  have hG : 0 < P.G := hp.G_pos
  have hn0 : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hCw : P.Cw = C := by rw [show P.Cw = P.toInputs.Cw from rfl, hP]; rfl
  have hδ0 : 0 ≤ topδ1 P := by unfold topδ1; positivity
  have hpA : 0 ≤ runFail P := by
    have := hV.count.pst_nonneg
    have := hV.count.δc_pos
    have := hV.count.pv_nonneg
    have := hV.count.δT_nonneg
    unfold runFail
    positivity
  refine ⟨by unfold topP1; rw [hCw]; positivity, by show 0 ≤ P.G / (P.n : ℝ) ^ 2; positivity, hpA, ?_, ?_, ?_,
    by unfold topBFfar; positivity, by unfold topBF; positivity⟩
  · unfold topBL
    rw [hCw]
    have := hp.h1_pos
    positivity
  · have hd : 0 ≤ P.A.dMean := by rw [hA]; norm_num [abs18]
    have : 0 ≤ P.A.C1 := hV.count.C1_nonneg
    have := hp.h_pos
    show 0 ≤ P.origin.m1 * (P.A.C1 * P.h) * _
    positivity
  · have hVg : 0 ≤ Solve.cVgOf P.count P.solve 1 :=
      Solve.cVgOf_nonneg (C := P.count) hV.solve hV.peel hV.count zero_le_one
    have hVz : 0 ≤ Solve.cVzOf P.count P.solve 1 := Solve.cVzOf_nonneg (C := P.count) P.solve hV.peel zero_le_one
    have hVb : 0 ≤ Solve.cVbOf P.count P.solve 1 :=
      Solve.cVbOf_nonneg (C := P.count) hV.solve hV.peel hV.count zero_le_one
    obtain ⟨hγa, -, -, -, -, -, -, -, -, -, -, hcs, -, -, -, -, -, -, hcZ, -⟩ :=
      CountParams.consts_nonneg hV.peel hV.count
    have : 0 ≤ P.A.lo := hV.count.lo_nonneg
    have : 0 ≤ P.A.C1 := hV.count.C1_nonneg
    have : 0 < P.A.Emax := hV.count.Emax_pos
    have := hp.h_pos
    have : 0 < P.C0 := by linarith [hp.C0_ge]
    have : 0 ≤ P.count.G := hG.le
    unfold runBill runCT runCG runCB
    positivity

/-- The bill of the run of the octave is nonnegative at a valid point. -/
theorem topBill_nonneg (P : Point) (hV : P.Valid) (hp : P.Pos) {k : LGConst} {C : ℝ} {a : ℕ}
    (hP : P.toInputs = inputs18 k C a) (hC : 0 ≤ C) : 0 ≤ topBill P := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := topBill_rows_nonneg P hV hp hP hC
  unfold topBill
  positivity

/-- **The run of the octave at a point**: machines chosen from the parameters alone (link 1, the origin, the stage,
the tilt, with the solve `pointSv` and the final stage) such that, for every loss of `LossB n` with its minimiser `x°`
on the ball, every centre `c` with `f(retr c) ≤ f(x°) + G` and every noise of the class N3, the output's excess is
above `0.46 G` with probability at most `topFail` and the bill is at most `topBill`. -/
theorem topM_at (P : Point) (hV : P.Valid) (hp : P.Pos) (hI : P.toInputs.Valid) {k : LGConst} {C : ℝ} {a : ℕ}
    (hP : P.toInputs = inputs18 k C a) (hC : 0 ≤ C) (hL : Link1N k C a)
    (hρ : ∀ (f : Euc P.n → ℝ) (xo v : Euc P.n), anchorLoss f v - anchorLoss f xo ≤ 1 * P.G →
      linkRho k P.h1 f xo v ≤ 1)
    (hRun : RunSpec) (hRunBill : RunBillSpec) :
    ∃ (L : Machine (Euc P.n) (Euc P.n) (LinkFrame P.n)) (Om : Machine (Euc P.n) Unit (Euc P.n × Bool))
      (St : Machine (Euc P.n) (Euc P.n) (Euc P.n)) (Tm : Machine (Euc P.n) (Euc P.n × Run.Fam (Euc P.n)) (Euc P.n)),
      ∀ f ∈ LossB P.n, ∀ xo ∈ Metric.closedBall (0 : Euc P.n) 1,
      (∀ x ∈ Metric.closedBall (0 : Euc P.n) 1, f xo ≤ f x) → ∀ c : Euc P.n, f (retr c) ≤ f xo + P.G →
      ∀ N ∈ noiseN3,
        (topRun P L Om St Tm (pointSv P hV (Euc P.n))).olawN N (physOracle f) c {y | 23 / 50 * P.G < excess f y} ≤
          ENNReal.ofReal (topFail P) ∧
        (topRun P L Om St Tm (pointSv P hV (Euc P.n))).ecostN N (physOracle f) (physBill f) c ≤
          ENNReal.ofReal (topBill P) := by
  have hA := Point.A_eq hP
  have hG : 0 < P.G := hp.G_pos
  have hn0 : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hCw : P.Cw = C := by rw [show P.Cw = P.toInputs.Cw from rfl, hP]; rfl
  have hn1 : 1 ≤ P.n := by have := hp.n_ge; omega
  -- link 1
  have hδ0 : 0 < topδ1 P := by unfold topδ1; positivity
  have hδ1 : topδ1 P < 1 := by
    unfold topδ1
    have h1 : P.G / P.n < 1 := by rw [div_lt_one (by linarith)]; linarith [hp.G_le_one]
    have h0 : 0 ≤ P.G / P.n := by positivity
    nlinarith
  obtain ⟨L, hLok, -, hLM⟩ := hL P.n hn1 P.h1 hp.h1_pos hp.h1_le (topδ1 P) hδ0 hδ1
  -- the origin
  have hfrm : Measurable fun p : Unit × Euc P.n => (fun (_ : Unit) (x : Euc P.n) => x) p.1 p.2 := measurable_snd
  obtain ⟨Om, hOb, hOm⟩ := exists_originHP_machine (Euc P.n) Unit (Euc P.n) P.origin P.A (fun _ x => x) hfrm
    hV.origin hI.abs rfl rfl finrank_euclideanSpace_fin
  -- the stage
  obtain ⟨St, hSt⟩ := Mom.lemmaStage' (Euc P.n) P.stage hV.stage
  have hStb : St.bound ≤ stagePlaysN P.stage.toOctParams := by
    have hw : gaussianWidth ({0} : Set (Euc P.n)) (stdGaussian (Euc P.n)) ≤ P.stage.w := by
      have h0 : gaussianWidth ({0} : Set (Euc P.n)) (stdGaussian (Euc P.n)) = 0 := by
        unfold gaussianWidth supportFn
        simp
      rw [h0]
      exact hV.stage.w_nonneg
    have hD : (0 : ℝ) ≤ 3 * P.stage.D := by
      show 0 ≤ 3 * P.D
      linarith [hp.D1_le_D, hp.D1_ge]
    refine (hSt (fun _ => 0) 0 {0} ⟨finrank_euclideanSpace_fin, convexOn_const _ convex_univ, fun x y => ?_,
      fun _ => le_rfl, rfl, Set.singleton_subset_iff.2 (Metric.mem_closedBall_self hD),
      Bornology.isBounded_singleton, hw⟩).plays
    show |(0 : ℝ) - 0| ≤ 5 / 2 * √2 / √(P.n : ℝ) * ‖x - y‖
    rw [sub_self, abs_zero]
    positivity
  -- the tilt
  have hK0 : (0 : ℝ) < P.K := by
    have := hp.K_ge
    have : 0 < 8 * √2 * P.r := by have := hp.r_ge; positivity
    linarith
  have hfail : (P.tilt.r : ℝ) * Real.exp (-(P.tilt.Jt : ℝ) / 8) ≤ P.count.δT / P.count.K := by
    rw [le_div_iff₀ (show (0 : ℝ) < P.count.K from hK0)]
    have h := hV.tilt.Jt_ok
    calc (P.tilt.r : ℝ) * Real.exp (-(P.tilt.Jt : ℝ) / 8) * P.count.K =
          P.tilt.r * P.tilt.K * Real.exp (-(P.tilt.Jt : ℝ) / 8) := by
          show (P.tilt.r : ℝ) * Real.exp (-(P.tilt.Jt : ℝ) / 8) * P.K = P.tilt.r * P.K * _
          ring
      _ ≤ P.tilt.δT := h
  obtain ⟨Tm, hTb, hTm⟩ := tiltHyp_of_spec (E := Euc P.n) exists_tilt_machine hV.tilt hV.origin rfl
    (by show 5 ≤ P.A.dS; rw [hA]; decide) rfl hfail
  -- the solve
  set Sv := pointSv P hV (Euc P.n) with hSvdef
  have hSv : ∀ (φ M : Euc P.n → ℝ) (o : Euc P.n) (fs : ℝ), Measurable φ →
      (∀ x y, |φ x - φ y| ≤ P.Λ * ‖x - y‖) → ConvexOn ℝ Set.univ φ → (∀ x, M x = smoothed φ (1 / 2) x) →
      (∀ x, fs ≤ M x) → M o - fs ≤ P.count.lo * (P.count.C1 * P.count.h) → SolveHyp P.count φ M o Sv :=
    fun φ M o fs hφ hL hc hM hfs ho => solveHyp_at P hV (Euc P.n) finrank_euclideanSpace_fin hφ hL hc hM hfs ho
  have hSvb : Sv.bound ≤ topNS P :=
    (Solve.hypSv_spec P.count 5 (Euc P.n) P.solve hV.solve hV.bridge.svA_sq hV.bridge.svB_ge (fun _ => 0)
      (fun _ => 0) ∅ (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) measurable_const
      measurable_const ⟨fun _ _ i hi => (Set.notMem_empty i hi).elim, fun _ _ i hi => (Set.notMem_empty i hi).elim,
        fun _ _ i hi => (Set.notMem_empty i hi).elim, fun _ _ i hi => (Set.notMem_empty i hi).elim⟩
      (fun i hi => (Set.notMem_empty i hi).elim) (fun i hi => (Set.notMem_empty i hi).elim)
      (fun i hi => (Set.notMem_empty i hi).elim) (fun i hi => (Set.notMem_empty i hi).elim)
      (fun i hi => (Set.notMem_empty i hi).elim) (fun i hi => (Set.notMem_empty i hi).elim)).plays
  refine ⟨L, Om, St, Tm, fun f hf xo hxo hmin c hc N hN => ?_⟩
  -- the loss
  have hxm : f xo = minB f :=
    le_antisymm (le_csInf ⟨f xo, Set.mem_image_of_mem f hxo⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hmin x hx))
      (LossB.minB_le hf hxo)
  have hρc : linkRho k P.h1 f xo (retr c) ≤ 1 := by
    refine hρ f xo (retr c) ?_
    unfold anchorLoss
    rw [LossB.ext_eq_of_mem hf (retr_mem c), LossB.ext_eq_of_mem hf hxo]
    nlinarith
  obtain ⟨hLcost, hLgood⟩ := hLM f hf xo hxo hmin N hN
  have hnorm : ‖retr c‖ ≤ √(P.n : ℝ) :=
    (norm_retr_le c).trans (Real.one_le_sqrt.2 (by linarith))
  have hn1eq : anchorHorizon k P.n P.h1 = P.n1 := (P.n1_eq hP).symm
  have hLfail := hLgood (retr c) hnorm (by linarith)
  rw [hn1eq] at hLfail
  -- the good sets
  set T1 : Set (LinkFrame P.n) := {fr | LinkFrameOK k P.h1 fr ∧ Link1Good k C a P.h1 f xo (retr c) fr} with hT1
  set T2 : LinkFrame P.n → Set (Euc P.n × Bool) :=
    fun fr => {p | OriginEvent P.origin P.A (frameLoss f fr) (f xo) p} with hT2
  set T3 : LinkFrame P.n → Euc P.n × Bool → Set (Euc P.n) := fun fr _ =>
    {z | freeEnergy (smoothed (frameLoss f fr) P.stage.s) P.stage.ν P.stage.γ z - f xo ≤
      P.count.cout * P.count.G} with hT3
  have h1 : L.olawN N (physOracle f) (retr c) T1ᶜ ≤ ENNReal.ofReal (topP1 P) := by
    have hOK0 : L.olawN N (physOracle f) (retr c) {fr | LinkFrameOK k P.h1 fr}ᶜ = 0 := by
      have hT : MeasurableSet {fr : LinkFrame P.n | LinkFrameOK k P.h1 fr} :=
        (isClosed_linkFrameOK k P.h1).measurableSet
      unfold Machine.olawN
      rw [Measure.map_apply (L.measurable_out_final (LossB.measurable_physOracle hf) _) hT.compl]
      convert measure_empty (μ := L.PN N)
      ext p
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_not]
      exact hLok _ _ _ _
    have hsub : T1ᶜ ⊆ {fr | LinkFrameOK k P.h1 fr}ᶜ ∪ {fr | ¬ Link1Good k C a P.h1 f xo (retr c) fr} := by
      intro fr hfr
      simp only [hT1, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or] at hfr
      rcases hfr with h | h
      · exact Or.inl h
      · exact Or.inr h
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [hOK0, zero_add]
    refine hLfail.trans (le_of_eq ?_)
    unfold topP1
    rw [hCw]
  -- the origin at a good frame
  have hOfr : ∀ fr ∈ T1, ∀ N' ∈ noiseN3,
      Om.olawN N' (frameLoss f fr) () (T2 fr)ᶜ ≤ ENNReal.ofReal P.δo ∧
      Om.ecostN N' (frameLoss f fr) (octBill (frameLoss f fr) (f xo)) () ≤ ENNReal.ofReal (topBO P) := by
    intro fr hfr N' hN'
    have hok := hfr.1
    have hlip := frameLoss_lip hf hok
    have hφ : Measurable (frameLoss f fr) := (continuous_of_lip hlip).measurable
    have hbp : Measurable fun x => ENNReal.ofReal (P.origin.G * (frameLoss f fr x - f xo)) :=
      ENNReal.measurable_ofReal.comp ((hφ.sub_const _).const_mul _)
    have hsm : smoothed (frameLoss f fr) 1 0 ≤ f xo + P.origin.C1 * P.origin.h := by
      rw [smoothed_frameLoss_one_zero]
      have e : 2 * P.h1 = P.A.C1 * P.h := by
        show 2 * (P.A.C1 * P.h / 2) = _
        ring
      show _ ≤ f xo + P.A.C1 * P.h
      linarith [hfr.2.1]
    obtain ⟨hfail, -, hbill⟩ := hOm (frameLoss f fr) _ Set.univ (fun _ => f xo) hφ hbp
      (fun _ _ => frameLoss_convex hf) (fun _ _ => hlip) (fun _ _ => frameLoss_ge hf hxm) (fun _ _ => hsm)
      (fun _ _ _ => le_rfl) N' hN' () trivial
    refine ⟨hfail, ?_⟩
    have h' : Om.ecostN N' (frameLoss f fr) (fun x => ENNReal.ofReal (P.G * (frameLoss f fr x - f xo))) () ≤
        ENNReal.ofReal (P.G * topBO P) := by
      refine hbill.trans (le_of_eq ?_)
      unfold topBO
      congr 1
      show P.origin.m1 * (P.G * (P.origin.C1 * P.origin.h)) * _ = _
      ring
    exact ecostN_octBill_le_of_price Om hG () h'
  have hOE : ∀ fr ∈ T1, ∀ y ∈ T2 fr, OriginEvent P.origin P.A (frameLoss f fr) (f xo) (y.1, false) := by
    rintro fr - ⟨y1, y2⟩ hy
    have h2 : y2 = false := hy.1
    subst h2
    exact hy
  -- the run of the count at a good frame and a good origin
  have h3 : ∀ N' ∈ noiseN3, ∀ fr ∈ T1, ∀ y ∈ T2 fr,
      (Run.runM P.count (stageGrad P.stage.γ St) Tm Sv).olawN (complSeq 1 0 N') (frameLoss f fr)
        (frameX0 P fr c, y.1) (T3 fr y)ᶜ ≤ ENNReal.ofReal (runFail P) := by
    intro N' hN' fr hfr y hy
    have h := run_fail_frame P hV hp hI hP hSt hTm hSv hf hxo hmin hfr.1 hfr.2 hc hρc (hOE fr hfr y hy) hRun
      (complSeq_one_zero_mem hN')
    refine le_trans (le_of_eq ?_) h
    congr 1
    ext z
    simp only [hT3, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  -- the final stage from the run's good set
  have hAm : MeasurableSet {y : Euc P.n | 23 / 50 * P.G < excess f y} :=
    measurableSet_lt measurable_const ((LossB.measurable_physOracle hf).sub_const _)
  have h4 : ∀ N' ∈ noiseN3, ∀ fr ∈ T1, ∀ y ∈ T2 fr, ∀ z ∈ T3 fr y,
      (finalM (finalPar P) P.stage.toOctParams).olawN (complSeq 1 0 N') (frameLoss f fr) z
        (framePt fr ⁻¹' {y | 23 / 50 * P.G < excess f y}) ≤ ENNReal.ofReal (topP4 P) := by
    intro N' hN' fr hfr y _ z hz
    refine (measure_mono ?_).trans (final_fail_frame P hV hp hP hf hxm hfr.1 hz (complSeq_one_zero_mem hN'))
    intro w hw
    have h := excess_le_ext (f := f) (framePt fr w)
    have hw' : 23 / 50 * P.G < excess f (framePt fr w) := hw
    show 23 / 50 * P.G < ext f (fr.1 + fr.2.1 w) - f xo
    rw [hxm]
    exact lt_of_lt_of_le hw' h
  -- nonnegativity
  obtain ⟨hP1, hδo, hpA, hBL, hBO, hBR, hBFfar, hBF⟩ := topBill_rows_nonneg P hV hp hP hC
  refine ⟨?_, ?_⟩
  · -- the failure
    refine (topM_olawN_le (frameX0 P) (measurable_frameX0 P) hf L Om _ _ hN c hAm (T1 := T1) (T2 := T2)
      (T3 := T3) h1 (fun N' hN' fr hfr => (hOfr fr hfr (complSeq 1 0 N') (complSeq_one_zero_mem hN')).1)
      (fun fr _ y hy => hy.1) h3 h4).trans
      (le_of_eq ?_)
    have hp4 : 0 ≤ topP4 P := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmu, -, -, -, -, hcL, hcp, -, hAlo⟩ :=
        CountParams.consts_nonneg hV.peel hV.count
      have := hV.count.cmpLev_pos
      have := hV.count.gapE_pos
      have := hV.count.finReg_pos
      have := hV.count.finTol_pos
      have hτ : 0 < P.count.τ0 := hV.peel.τ0_pos
      have hGc : 0 < P.count.G := hG
      unfold topP4 CountParams.cfin CountParams.cout CountParams.uLev CountParams.P0
      positivity
    unfold topFail
    rw [ENNReal.ofReal_add (add_nonneg (add_nonneg hP1 hδo) hpA) hp4, ENNReal.ofReal_add (add_nonneg hP1 hδo) hpA,
      ENNReal.ofReal_add hP1 hδo]
    simp only [add_assoc]
  · -- the bill
    -- the solve's bills
    have hVg : 0 ≤ Solve.cVgOf P.count P.solve 1 :=
      Solve.cVgOf_nonneg (C := P.count) hV.solve hV.peel hV.count zero_le_one
    have hVz : 0 ≤ Solve.cVzOf P.count P.solve 1 := Solve.cVzOf_nonneg (C := P.count) P.solve hV.peel zero_le_one
    have hVb : 0 ≤ Solve.cVbOf P.count P.solve 1 :=
      Solve.cVbOf_nonneg (C := P.count) hV.solve hV.peel hV.count zero_le_one
    have h2 : ∀ r : ℕ, r ≤ 5 → (P.count.κf / P.count.lam) ^ 2 * (3 * Real.exp 1 * (5 / 2 * √(2 / (P.n : ℝ))) ^ 2 + 2) *
        ((Module.finrank ℝ (Euc P.n) : ℝ) - r + r / P.count.ε) ≤ (√2 * P.solve.ν) ^ 2 := by
      intro r hr
      rw [finrank_euclideanSpace_fin]
      exact hV.bridge.oracle r hr
    have hΛ : (0 : ℝ) ≤ 5 / 2 * √(2 / (P.n : ℝ)) := by positivity
    have hbill : ∀ fr : LinkFrame P.n, ∀ x, octBill (frameLoss f fr) (f xo) x ≤
        ENNReal.ofReal (1 * (frameLoss f fr x - f xo)) := fun fr x => by rw [one_mul]; rfl
    have hSvG : ∀ (fr : LinkFrame P.n) (o x0 : Euc P.n), LinkFrameOK k P.h1 fr →
        RunFrame P.count (freeEnergy (smoothed (frameLoss f fr) P.stage.s) P.stage.ν P.stage.γ)
          (fun y => (-P.stage.γ⁻¹) • gibbsMean (smoothed (frameLoss f fr) P.stage.s) P.stage.ν P.stage.γ y)
          (smoothed (frameLoss f fr) (1 / 2)) (steinGrad (frameLoss f fr) (1 / 2)) (f xo) o (frameComp P fr xo) x0 →
        SolveBillGood P.count (frameLoss f fr) (freeEnergy (smoothed (frameLoss f fr) P.stage.s) P.stage.ν P.stage.γ)
          (smoothed (frameLoss f fr) (1 / 2))
          (fun y => (-P.stage.γ⁻¹) • gibbsMean (smoothed (frameLoss f fr) P.stage.s) P.stage.ν P.stage.γ y)
          (steinGrad (frameLoss f fr) (1 / 2)) (f xo) o (frameComp P fr xo) (octBill (frameLoss f fr) (f xo)) Sv
          (Solve.cVgOf P.count P.solve 1) (Solve.cVzOf P.count P.solve 1) := by
      intro fr o x0 hok hRF N' hN' v c' y' gh hv hc' hcM _ hok' _
      have hlip := frameLoss_lip hf hok
      have hφ : Measurable (frameLoss f fr) := (continuous_of_lip hlip).measurable
      have hb : Measurable (octBill (frameLoss f fr) (f xo)) := ENNReal.measurable_ofReal.comp (hφ.sub_const _)
      exact Solve.ecostN_hypSv_good_le P.count P.solve hV.solve hV.bridge.svA_sq hV.bridge.svB_ge hV.peel hV.count
        hV.bridge.amax_le hV.bridge.radius hRF (fun _ => rfl) hφ hΛ hlip (frameLoss_convex hf) (frameLoss_ge hf hxm)
        h2 hb zero_le_one (hbill fr) hN' hv hc' hcM hok'
    have hSvA : ∀ (fr : LinkFrame P.n) (o : Euc P.n), LinkFrameOK k P.h1 fr →
        smoothed (frameLoss f fr) (1 / 2) o - f xo ≤ P.count.lo * (P.count.C1 * P.count.h) →
        SolveBillAdm P.count (frameLoss f fr) o (octBill (frameLoss f fr) (f xo)) Sv
          (Solve.cVbOf P.count P.solve 1) := by
      intro fr o hok hlev N' hN' v a' c' hv ha haM hc' hcM
      have hlip := frameLoss_lip hf hok
      have hφ : Measurable (frameLoss f fr) := (continuous_of_lip hlip).measurable
      have hb : Measurable (octBill (frameLoss f fr) (f xo)) := ENNReal.measurable_ofReal.comp (hφ.sub_const _)
      exact Solve.ecostN_hypSv_adm_le P.count P.solve hV.solve hV.bridge.svA_sq hV.bridge.svB_ge hV.bridge.ε_pos
        hV.bridge.lam_pos hV.bridge.κf_pos hV.bridge.amax_le hV.bridge.radius hφ hΛ hlip (frameLoss_convex hf)
        (frameLoss_ge hf hxm) hlev h2 hb zero_le_one (hbill fr) hN' hv ha haM hc' hcM
    have hR : ∀ N' ∈ noiseN3, ∀ fr ∈ T1, ∀ y ∈ T2 fr,
        (Run.runM P.count (stageGrad P.stage.γ St) Tm Sv).ecostN (complSeq 1 0 N') (frameLoss f fr)
          (octBill (frameLoss f fr) (f xo)) (frameX0 P fr c, y.1) ≤ ENNReal.ofReal
          (runBill P (Solve.cVgOf P.count P.solve 1) (Solve.cVzOf P.count P.solve 1) (Solve.cVbOf P.count P.solve 1)) :=
      fun N' hN' fr hfr y hy => run_bill_frame P hV hp hI hP hSt hTm hSv hf hxo hmin hfr.1 hfr.2 hc hρc
        (hOE fr hfr y hy) hRunBill hVg hVz hVb
        (hSvG fr y.1 (frameX0 P fr c) hfr.1
          (runFrame_at P hV hp hI hP hf hxo hmin hfr.1 hfr.2 hc hρc (hOE fr hfr y hy)))
        (hSvA fr y.1 hfr.1
          (runFrame_at P hV hp hI hP hf hxo hmin hfr.1 hfr.2 hc hρc (hOE fr hfr y hy)).Mo_le)
        (complSeq_one_zero_mem hN')
    have hF : ∀ N' ∈ noiseN3, ∀ fr ∈ T1, ∀ y ∈ T2 fr, ∀ z ∈ T3 fr y,
        (finalM (finalPar P) P.stage.toOctParams).ecostN (complSeq 1 0 N') (frameLoss f fr)
          (octBill (frameLoss f fr) (f xo)) z ≤ ENNReal.ofReal (topBF P) := by
      intro N' hN' fr hfr y _ z hz
      have hc29 := cout_le P hV hP
      have hz' : freeEnergy (smoothed (frameLoss f fr) P.stage.s) P.stage.ν P.stage.γ z - f xo ≤ 0.29 * P.G := by
        have hz1 : freeEnergy (smoothed (frameLoss f fr) P.stage.s) P.stage.ν P.stage.γ z - f xo ≤
            P.count.cout * P.G := hz
        nlinarith
      exact frameLoss_final_bill_good hV hf hfr.1 hxm hz' (complSeq_one_zero_mem hN')
    -- off the run's good set: the final stage starts within `55 D` of the comparator
    set T3' : LinkFrame P.n → Euc P.n × Bool → Set (Euc P.n) := fun fr _ =>
      {z | ‖z - frameComp P fr xo‖ ≤ 55 * P.D} with hT3'
    have hreach : (P.count.K : ℝ) * (P.count.R0 * √P.count.Emax) + (1 + √2) * P.count.D1 ≤ 55 * P.D := by
      have hs2 : √2 ≤ 57 / 40 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      have hE : P.count.Emax = 11 / 10 := by show P.A.Emax = _; rw [hA]; rfl
      have hsE : √P.count.Emax ≤ 2 := by
        rw [hE]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 11 / 10 by norm_num), Real.sqrt_nonneg (11 / 10 : ℝ)]
      have hvB : P.A.voteB = 62 / 5 := by rw [hA]; rfl
      have hD1p : 0 < P.D1 := by linarith [hp.D1_ge]
      have hD : 0 < P.D := lt_of_lt_of_le hD1p hp.D1_le_D
      have he : P.R0 / P.D ≤ P.A.voteB - 8 * √2 := by
        have : P.R0 / P.D ≤ 1 := (div_le_one hD).2 hp.R0_le
        rw [hvB]
        linarith
      have hKR : (P.count.K : ℝ) * P.count.R0 ≤ 62 / 5 * P.D := by
        have hr : P.r * P.R0 = P.D := by show P.D / P.R0 * P.R0 = P.D; field_simp [hp.R0_pos.ne']
        have he' : P.R0 ≤ (62 / 5 - 8 * √2) * P.D := by rw [← hvB]; rwa [div_le_iff₀ hD] at he
        calc (P.count.K : ℝ) * P.count.R0 = (P.K : ℝ) * P.R0 := rfl
          _ ≤ (8 * √2 * P.r + 1) * P.R0 := mul_le_mul_of_nonneg_right hp.K_le hp.R0_pos.le
          _ = 8 * √2 * P.D + P.R0 := by rw [← hr]; ring
          _ ≤ 62 / 5 * P.D := by linarith
      have hKR0 : 0 ≤ (P.count.K : ℝ) * P.count.R0 := by
        have : 0 < P.count.R0 := hp.R0_pos
        positivity
      have e1 : (P.count.K : ℝ) * P.count.R0 * √P.count.Emax ≤ 62 / 5 * P.D * 2 :=
        mul_le_mul hKR hsE (Real.sqrt_nonneg _) (by positivity)
      have e2 : (1 + √2) * P.count.D1 ≤ (1 + 57 / 40) * P.D :=
        mul_le_mul (by linarith) hp.D1_le_D hD1p.le (by norm_num)
      calc (P.count.K : ℝ) * (P.count.R0 * √P.count.Emax) + (1 + √2) * P.count.D1
          = (P.count.K : ℝ) * P.count.R0 * √P.count.Emax + (1 + √2) * P.count.D1 := by ring
        _ ≤ 62 / 5 * P.D * 2 + (1 + 57 / 40) * P.D := add_le_add e1 e2
        _ ≤ 55 * P.D := by linarith
    have hr : 0 ≤ P.count.R0 * √P.count.Emax := mul_nonneg hp.R0_pos.le (Real.sqrt_nonneg _)
    have h0 : ∀ N' ∈ noiseN3, ∀ fr ∈ T1, ∀ y ∈ T2 fr,
        (Run.runM P.count (stageGrad P.stage.γ St) Tm Sv).olawN (complSeq 1 0 N') (frameLoss f fr)
          (frameX0 P fr c, y.1) (T3' fr y)ᶜ = 0 := by
      intro N' _ fr hfr y hy
      have hφ : Measurable (frameLoss f fr) := (continuous_of_lip (frameLoss_lip hf hfr.1)).measurable
      have hnear := Run.runM_out_near P.count (stageGrad P.stage.γ St) Tm Sv hφ hr (complSeq 1 0 N')
        (frameX0 P fr c) y.1
      have hst := (runFrame_at P hV hp hI hP hf hxo hmin hfr.1 hfr.2 hc hρc (hOE fr hfr y hy)).start_u
      refine measure_mono_null ?_ (ae_iff.1 hnear)
      intro z hz hzx
      refine hz ?_
      show ‖z - frameComp P fr xo‖ ≤ 55 * P.D
      calc ‖z - frameComp P fr xo‖ ≤ ‖z - frameX0 P fr c‖ + ‖frameX0 P fr c - frameComp P fr xo‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ P.count.K * (P.count.R0 * √P.count.Emax) + (1 + √2) * P.count.D1 := add_le_add hzx hst
        _ ≤ 55 * P.D := hreach
    have hFb' : ∀ N' ∈ noiseN3, ∀ fr ∈ T1, ∀ y ∈ T2 fr, ∀ z ∈ T3' fr y,
        (finalM (finalPar P) P.stage.toOctParams).ecostN (complSeq 1 0 N') (frameLoss f fr)
          (octBill (frameLoss f fr) (f xo)) z ≤ ENNReal.ofReal (topBFfar P) := by
      intro N' hN' fr hfr y _ z hz
      have hz' : ‖frameComp P fr xo - z‖ ≤ 55 * P.D := by rw [norm_sub_rev]; exact hz
      exact frameLoss_final_bill_far hV hf hfr.1 hxm (smoothed_frameComp_le P hp hP hf hxo hfr.1 hfr.2) hz'
        (complSeq_one_zero_mem hN')
    have hb := topM_ecostN_le (frameX0 P) (measurable_frameX0 P) hf hxm L Om
      (Run.runM P.count (stageGrad P.stage.γ St) Tm Sv) (finalM (finalPar P) P.stage.toOctParams) hN c
      (T1 := T1) (T2 := T2) (T3 := T3) (T3' := T3') h1
      (fun N' hN' fr hfr => (hOfr fr hfr (complSeq 1 0 N') (complSeq_one_zero_mem hN')).2)
      (fun N' hN' fr hfr => (hOfr fr hfr (complSeq 1 0 N') (complSeq_one_zero_mem hN')).1) (fun fr _ y hy => hy.1) h3
      h0 hR hF hFb'
    refine hb.trans ?_
    -- the plays
    have hRb : (Run.runM P.count (stageGrad P.stage.γ St) Tm Sv).bound ≤ topNR P := by
      rw [runM_bound]
      show P.K * (Tm.bound + (St.bound + 0 + Sv.bound)) ≤ _
      unfold topNR
      exact Nat.mul_le_mul_left _ (add_le_add hTb (by omega))
    have hFb : (finalM (E := Euc P.n) (finalPar P) P.stage.toOctParams).bound = topNF P :=
      finalM_bound P.n (finalPar P) P.stage.toOctParams
    have hN1 : Om.bound + max 0 ((Run.runM P.count (stageGrad P.stage.γ St) Tm Sv).bound +
        (finalM (E := Euc P.n) (finalPar P) P.stage.toOctParams).bound) ≤ topNO P + (topNR P + topNF P) := by
      rw [max_eq_right (Nat.zero_le _), hFb]
      exact add_le_add hOb (add_le_add hRb le_rfl)
    have hN2 : max 0 ((Run.runM P.count (stageGrad P.stage.γ St) Tm Sv).bound +
        (finalM (E := Euc P.n) (finalPar P) P.stage.toOctParams).bound) ≤ topNR P + topNF P := by
      rw [max_eq_right (Nat.zero_le _), hFb]
      exact add_le_add hRb le_rfl
    have hL1 : L.ecostN N (physOracle f) (physBill f) (retr c) ≤ ENNReal.ofReal (topBL P) := by
      have h := hLcost (retr c)
      rw [hn1eq, ← hCw] at h
      exact h
    have hX1 := topAt_natCast_mul_le hN1 (topP1 P)
    have hX2 := topAt_natCast_mul_le hN2 P.δo
    unfold topBill
    rw [ENNReal.ofReal_add hBL (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add hBO (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add hBR (by positivity), ENNReal.ofReal_add (mul_nonneg hBFfar hpA) hBF,
      ENNReal.ofReal_mul hBFfar]
    gcongr

end BcoDim.Main
