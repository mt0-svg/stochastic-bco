/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.TopFinal
public import BcoDim.PMain.TopComp

/-!
# The run of the octave by route PS at a point: its failure and its bill

At a point `P` with `PSPoint.Valid`, the run `topRunPS P L Sv` is `topPS` with the frame scale `R`, the start
`x₀ = (1 - s) S₁(retr c - m₀)` (`startPS`), link 1's machine `L` (from `Link1N` at the level `h/2` and the confidence
`δ₁`), the reference reads `refPS J_ref N_ref`, the loop `loopM` of the count over the stage `stagePS R (stageN Q)` of
the stage lemma and the solve `solvePS Sv` of Theorem "The solve", and the final phase `finalM (finalParRho Q ρ_f) Q`.
All are chosen from the parameters alone.

`topPS_at`: from every centre `c` with `f(retr c) ≤ f(x°) + G`, under every noise of the class N3, the output's excess
is above `0.46 G` with probability at most `topFail12 P` and the bill is at most `topBill12 P`
(BcoDim/PMain/TopDef.lean), given `Link1N`, the count's guarantees `RunSpecPS` and the solve's `PSSolveSpec`:

* failure (`topPS_olawN_le`): link 1 off its checks (never) or its good event (`C_w/n₁ + δ₁`); the reference value
  off `|f_ref - F_{1/2}(0)| ≤ h/4` (`e^{-J_ref/8}`, Lemma "Reference value" with `2 (v/N)^{1/2} ≤ h/4`); the loop's abort or its end
  above `c_out` (`ε_run`, `LoopFailSpec` on the count's hypotheses `countHyps_at`) or far from `ū` (never,
  `LoopPathSpec`); the final phase above `0.46 G` from an output with `J(ξ) ≤ c_out` (`final_fail_at`);
* bill (`topPS_ecostN_le`): link 1's; the plays of the later phases at excess at most `2` weighted by link 1's and
  the reference value's failures; the reference reads at `F_{1/2}(0) - f⋆ ≤ h` (`ref_bill`); the loop's
  (`LoopBillSpec`); and the final phase's `T (2.12 G J(ξ) + 0.01335 G)` (`final_bill_at`, on every path by
  `LoopPathSpec`) integrated against the loop's law, `𝔼 J(ξ) ≤ P̄/(c_A K²)` (`LoopLevelSpec`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace BcoDim.PMain

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count BcoDim.Main BcoDim.Persp BcoDim.PRun BcoDim.Stage

section

variable {n : ℕ}

theorem continuous_startPS (s : ℝ) : Continuous fun p : LinkFrame n × Euc n => startPS s p.1 p.2 := by
  unfold startPS
  have hS : Continuous fun q : LinkFrame n × Euc n => q.1.2.2 := continuous_fst.snd.snd
  have hm : Continuous fun q : LinkFrame n × Euc n => q.1.1 := continuous_fst.fst
  have hr : Continuous fun q : LinkFrame n × Euc n => retr q.2 := continuous_retr.comp continuous_snd
  exact (hS.clm_apply (hr.sub hm)).const_smul (1 - s)

theorem measurable_startPS (s : ℝ) : Measurable fun p : LinkFrame n × Euc n => startPS s p.1 p.2 :=
  (continuous_startPS s).measurable

end

/-- **The run of the octave by route PS at a point**, from link 1's machine `L` and the solve `Sv`. -/
noncomputable def topRunPS (P : PSPoint) (L : Machine (Euc P.n) (Euc P.n) (LinkFrame P.n))
    (Sv : Machine (Euc P.n) (PSIn (Euc P.n) (Euc P.n)) (Euc P.n)) : Stage P.n :=
  topPS P.stage.R (startPS P.stage.s) (measurable_startPS P.stage.s) L (refPS P.Jr P.Nr)
    (loopM P.count P.StPS (solvePS Sv)) P.Fm

/-- A function with the two first-order bounds of a `1`-smooth convex function is continuous. -/
theorem continuous_of_bounds {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : E → ℝ} {g : E → E}
    (hup : ∀ x x', J x' ≤ J x + ⟪g x, x' - x⟫ + 1 / 2 * ‖x' - x‖ ^ 2) (hlo : ∀ x x', J x + ⟪g x, x' - x⟫ ≤ J x') :
    Continuous J := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  refine continuousAt_of_locally_lipschitz zero_lt_one (‖g x‖ + 1 / 2) fun y hy => ?_
  rw [Real.dist_eq, dist_eq_norm] at *
  have h1 := hup x y
  have h2 := hlo x y
  have hc := abs_real_inner_le_norm (g x) (y - x)
  have hn := norm_nonneg (y - x)
  rw [abs_le] at hc ⊢
  have hsq : ‖y - x‖ ^ 2 ≤ ‖y - x‖ := by nlinarith
  constructor <;> nlinarith

/-- `(m : ℝ≥0∞) 2 ofReal p ≤ ofReal (2 x p)` for `m ≤ x` and `p ≥ 0`. -/
theorem topAt_natCast_mul_le {m : ℕ} {x p : ℝ} (hm : (m : ℝ) ≤ x) (hp : 0 ≤ p) :
    (m : ℝ≥0∞) * 2 * ENNReal.ofReal p ≤ ENNReal.ofReal (2 * x * p) := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- The count's constants are nonnegative under its validity. -/
theorem count_consts_nonneg {C : PRun.PSParams} (hV : C.Valid) :
    0 ≤ C.epsRun ∧ 0 ≤ C.cout ∧ 0 ≤ C.levelB ∧ 0 ≤ C.billB := by
  have hK : 0 < C.K := lt_of_lt_of_le one_pos hV.K_ge
  have := hV.cA_pos
  have := hV.ck_pos
  have := hV.Crun_nonneg
  have := hV.x_pos
  have := hV.Jub_nonneg
  have hJ := hV.Jub_le
  have := hV.pst_nonneg
  have := hV.cs_nonneg
  have := hV.bSF_nonneg
  have := hV.bU_nonneg
  have := hV.Csg_nonneg
  have := hV.blead_nonneg
  have := hV.B0_nonneg
  have := hV.B1_pos.le
  have := hV.Bsv_nonneg
  have := hV.vmax_nonneg
  have hdv : 0 < C.dv := by unfold PRun.PSParams.dv; linarith [hV.vmax_lt]
  have haAb : 0 ≤ C.aAb := by linarith [hV.aAb_ge]
  have hCv : 0 ≤ C.Cv := by linarith [hV.vmax_lt]
  have hJxi : 0 ≤ C.Jxi0 := by linarith
  have hamax : 0 ≤ C.amax := by unfold PRun.PSParams.amax; positivity
  have hcbar : 0 ≤ C.cbar := by unfold PRun.PSParams.cbar; positivity
  have hcxi : 0 ≤ C.cxi0 := by linarith [hV.cxi0_ge]
  have hCxi : 0 ≤ C.Cxi := by unfold PRun.PSParams.Cxi; positivity
  have hYm : 0 ≤ C.Ymax := by unfold PRun.PSParams.Ymax; positivity
  have hDc : 0 ≤ C.Dc := by unfold PRun.PSParams.Dc; positivity
  have hmu : 0 ≤ C.muD := by unfold PRun.PSParams.muD; positivity
  have hcr0 : 0 ≤ C.cr0 := by unfold PRun.PSParams.cr0; positivity
  have hcr1 : 0 ≤ C.cr1 := by unfold PRun.PSParams.cr1; positivity
  have hrD : 0 ≤ C.rD := by unfold PRun.PSParams.rD; positivity
  have hcD : 0 ≤ C.cD := by unfold PRun.PSParams.cD; positivity
  have hPbar : 0 ≤ C.Pbar := by unfold PRun.PSParams.Pbar; positivity
  have hlev : 0 ≤ C.levelB := by unfold PRun.PSParams.levelB; positivity
  have hCy : 0 ≤ C.Cy := by unfold PRun.PSParams.Cy; positivity
  refine ⟨?_, ?_, hlev, ?_⟩
  · have : 0 ≤ C.pcheb := by unfold PRun.PSParams.pcheb; positivity
    have : 0 ≤ C.kolW := by unfold PRun.PSParams.kolW; positivity
    have : 0 ≤ C.mrkQ := by unfold PRun.PSParams.mrkQ; positivity
    have : 0 < C.aY := by unfold PRun.PSParams.aY; positivity
    unfold PRun.PSParams.epsRun
    positivity
  · unfold PRun.PSParams.cout
    positivity
  · unfold PRun.PSParams.billB
    positivity

/-- **The run of the octave by route PS at a point**: a machine chosen from the parameters alone such that, for
every loss of `LossB n` with its minimiser `x°` on the ball, every centre `c` with `f(retr c) ≤ f(x°) + G` and every
noise of the class N3, the output's excess is above `0.46 G` with probability at most `topFail12 P` and the bill is
at most `topBill12 P`. -/
theorem topPS_at (P : PSPoint) (hV : P.Valid) (hL : Link1N P.k P.Cw P.aw) (hRun : RunSpecPS)
    (hSolve : PSSolveSpec) :
    ∃ S : Stage P.n, ∀ f ∈ LossB P.n, ∀ xo ∈ Metric.closedBall (0 : Euc P.n) 1,
      (∀ x ∈ Metric.closedBall (0 : Euc P.n) 1, f xo ≤ f x) → ∀ c : Euc P.n, f (retr c) ≤ f xo + P.G →
      ∀ N ∈ noiseN3,
        S.olawN N (physOracle f) c {y | 23 / 50 * P.G < excess f y} ≤ ENNReal.ofReal P.topFail12 ∧
        S.ecostN N (physOracle f) (physBill f) c ≤ ENNReal.ofReal P.topBill12 := by
  classical
  obtain ⟨hFail, hLevel, hBill, hPath⟩ := hRun
  have hh0 := hV.h_pos
  obtain ⟨L, hLok, -, hLM⟩ := hL P.n hV.n_pos (P.h / 2) (by linarith) (by linarith [hV.h_le]) P.δ1 hV.δ1_pos
    hV.δ1_lt
  obtain ⟨Sv, hSvb, hSv⟩ := hSolve (Euc P.n) (Euc P.n) P.solve hV.solve_valid hV.solve_regime
    (by rw [finrank_euclideanSpace_fin, hV.solve_d])
  have hSv' : SolveGuar P.solve Sv := hSv
  refine ⟨topRunPS P L Sv, fun f hf xo hxo hmin c hc N hN => ?_⟩
  have hRc := hV.stage_reg.toRegimeCore
  have hG : 0 < P.G := hV.stage_G ▸ hRc.pos_G
  have hxm : f xo = minB f :=
    le_antisymm (le_csInf ⟨f xo, Set.mem_image_of_mem f hxo⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hmin x hx))
      (LossB.minB_le hf hxo)
  have hxoB : ‖xo‖ ≤ 1 := by simpa using hxo
  have hℓ := LossB.measurable_physOracle hf
  have hL0 : (0 : ℝ) ≤ 5 / 2 * √(2 / (P.n : ℝ)) := by positivity
  have hφm : ∀ fr : LinkFrame P.n, Measurable (frameLoss f fr) := fun fr =>
    (show Continuous fun z => ext f (fr.1 + fr.2.1 z) from
      (LossB.ext_lipschitz hf).continuous.comp (continuous_const.add fr.2.1.continuous)).measurable
  have hbm : ∀ fr : LinkFrame P.n, Measurable (octBill (frameLoss f fr) (f xo)) := fun fr =>
    ENNReal.measurable_ofReal.comp ((hφm fr).sub_const _)
  -- link 1
  obtain ⟨hLcost, hLgood⟩ := hLM f hf xo hxo hmin N hN
  have hρc : linkRho P.k (P.h / 2) f xo (retr c) ≤ 1 := by
    refine hV.rho f xo (retr c) ?_
    unfold Anchor.anchorLoss
    rw [LossB.ext_eq_of_mem hf (retr_mem c), LossB.ext_eq_of_mem hf hxo]
    nlinarith
  have hnorm : ‖retr c‖ ≤ √(P.n : ℝ) :=
    (norm_retr_le c).trans (Real.one_le_sqrt.2 (by exact_mod_cast hV.n_pos))
  have hLfail := hLgood (retr c) hnorm (by linarith)
  -- the good sets
  set T1 : Set (LinkFrame P.n) :=
    {fr | LinkFrameOK P.k (P.h / 2) fr ∧ Link1Good P.k P.Cw P.aw (P.h / 2) f xo (retr c) fr} with hT1
  set T2 : LinkFrame P.n → Set ℝ := fun fr => {r | |r - smoothed (frameLoss f fr) (1 / 2) 0| ≤ P.h / 4}
    with hT2
  set ubF : LinkFrame P.n → Euc P.n := fun fr => P.stage.R⁻¹ • compPS P.stage.s fr xo with hubF
  set JF : LinkFrame P.n → Euc P.n → ℝ := fun fr => JS P.stage (frameLoss f fr) (f xo) with hJF
  set T3 : LinkFrame P.n → ℝ → Set (Euc P.n × Bool) := fun fr _ =>
    {o | o.2 = false ∧ JF fr o.1 ≤ P.count.cout ∧ ‖o.1 - ubF fr‖ ≤ P.count.Cxi * P.count.K} with hT3
  set Lp := loopM P.count P.StPS (solvePS Sv) with hLp
  have hcount := fun fr (hfr : fr ∈ T1) r (hr : r ∈ T2 fr) =>
    countHyps_at P hV hf hxm hxoB hc hfr.1 hfr.2 hr Sv hSv'
  -- link 1's failure
  have h1 : L.olawN N (physOracle f) (retr c) T1ᶜ ≤ ENNReal.ofReal P.topP1 := by
    have hOK0 : L.olawN N (physOracle f) (retr c) {fr | LinkFrameOK P.k (P.h / 2) fr}ᶜ = 0 := by
      have hT : MeasurableSet {fr : LinkFrame P.n | LinkFrameOK P.k (P.h / 2) fr} :=
        (isClosed_linkFrameOK P.k (P.h / 2)).measurableSet
      unfold Machine.olawN
      rw [Measure.map_apply (L.measurable_out_final hℓ _) hT.compl]
      convert measure_empty (μ := L.PN N)
      ext p
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_not]
      exact hLok _ _ _ _
    have hsub : T1ᶜ ⊆ {fr | LinkFrameOK P.k (P.h / 2) fr}ᶜ ∪
        {fr | ¬ Link1Good P.k P.Cw P.aw (P.h / 2) f xo (retr c) fr} := by
      intro fr hfr
      simp only [hT1, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or] at hfr
      rcases hfr with h | h
      · exact Or.inl h
      · exact Or.inr h
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [hOK0, zero_add]
    exact hLfail
  -- the reference value's failure
  have h2 : ∀ N' ∈ noiseN3, ∀ fr ∈ T1,
      (refPS P.Jr P.Nr).olawN (complSeq 1 0 N') (frameLoss f fr) (fr, ()) (T2 fr)ᶜ ≤ ENNReal.ofReal P.topPRef := by
    intro N' hN' fr hfr
    have hd := ref_dev (Euc P.n) (LinkFrame P.n × Unit) Unit (Euc P.n) P.Jr P.Nr hV.Nr_pos (fun _ y => y)
      measurable_snd (fun _ => ()) measurable_const (refStat_measurable (Euc P.n) P.Jr P.Nr) _ P.vr hL0 hV.vr_ge
      (frameLoss f fr) (hφm fr) (complSeq 1 0 N') (complSeq_one_zero_mem hN') (fr, ()) (frameLoss_lip hf hfr.1)
    refine (measure_mono fun r hr => ?_).trans hd
    simp only [hT2, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hr
    show 2 * √(P.vr / P.Nr) < |r - smoothed (frameLoss f fr) (1 / 2) 0|
    linarith [hV.ref_dev]
  -- the loop's failure
  have h3 : ∀ N' ∈ noiseN3, ∀ fr ∈ T1, ∀ r ∈ T2 fr,
      Lp.olawN (complSeq 1 0 N') (frameLoss f fr) ((fr.1, fr.2.1, r), P.stage.R⁻¹ • startPS P.stage.s fr c)
        (T3 fr r)ᶜ ≤ ENNReal.ofReal P.count.epsRun := by
    intro N' hN' fr hfr r hr
    obtain ⟨hFr, hVo, hSt, -, hSh, -⟩ := hcount fr hfr r hr
    have hfl := hFail P.count (Euc P.n) (PTheta P.n) (Euc P.n) hV.count_valid P.StPS (solvePS Sv) (fr.1, fr.2.1, r)
      (frameLoss f fr) _ _ _ _ _ _ (hφm fr) hFr hVo hSt hSh (complSeq 1 0 N') (complSeq_one_zero_mem hN')
    have hpa := hPath P.count (Euc P.n) (PTheta P.n) (Euc P.n) hV.count_valid P.StPS (solvePS Sv) (fr.1, fr.2.1, r)
      (frameLoss f fr) _ _ _ _ _ (hφm fr) hFr (complSeq 1 0 N') (complSeq_one_zero_mem hN')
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
  have h4 : ∀ N' ∈ noiseN3, ∀ fr ∈ T1, ∀ r ∈ T2 fr, ∀ o ∈ T3 fr r,
      P.Fm.olawN (complSeq 1 0 N') (frameLoss f fr) (P.stage.R • o.1)
        (framePt fr ⁻¹' {y | 23 / 50 * P.G < excess f y}) ≤ ENNReal.ofReal P.topPFin := by
    intro N' hN' fr hfr r hr o ho
    obtain ⟨hFr, -⟩ := hcount fr hfr r hr
    exact final_fail_at P hV hf hxm hfr.1 ho.2.1 (psFrame_level_le hV.count_valid hFr ho.2.2)
      (complSeq_one_zero_mem hN')
  have hA : MeasurableSet {y : Euc P.n | 23 / 50 * P.G < excess f y} :=
    measurableSet_lt measurable_const ((LossB.measurable_physOracle hf).sub_const _)
  obtain ⟨hepsR, hcout0, hlev0, hbillB0⟩ := count_consts_nonneg hV.count_valid
  have hp1 : 0 ≤ P.topP1 := by unfold PSPoint.topP1; have := hV.Cw_nonneg; have := hV.δ1_pos; positivity
  have hpR : 0 ≤ P.topPRef := (Real.exp_pos _).le
  have hpF : 0 ≤ P.topPFin := by unfold PSPoint.topPFin; positivity
  refine ⟨(topPS_olawN_le P.stage.R (startPS P.stage.s) (measurable_startPS P.stage.s) hf L (refPS P.Jr P.Nr) Lp
    P.Fm hN c hA h1 h2 h3 (fun _ _ _ _ o ho => ho.1) h4).trans (le_of_eq ?_), ?_⟩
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
  have hRef : ∀ N' ∈ noiseN3, ∀ fr ∈ T1,
      (refPS P.Jr P.Nr).ecostN (complSeq 1 0 N') (frameLoss f fr) (octBill (frameLoss f fr) (f xo)) (fr, ()) ≤
        ENNReal.ofReal P.topBRef := by
    intro N' hN' fr hfr
    have hbill := ref_bill (Euc P.n) (LinkFrame P.n × Unit) Unit (Euc P.n) P.Jr P.Nr (fun _ y => y) measurable_snd
      (fun _ => ()) measurable_const (refStat_measurable (Euc P.n) P.Jr P.Nr) _ 1 (f xo) hL0 zero_le_one
      (complSeq 1 0 N') (frameLoss f fr) (octBill (frameLoss f fr) (f xo)) (hbm fr) (fr, ())
      (frameLoss_lip hf hfr.1) (frameLoss_ge hf hxm) (fun y => by rw [one_mul]; rfl)
    refine hbill.trans (ENNReal.ofReal_le_ofReal ?_)
    obtain ⟨hF1, -⟩ := cutPS_anchor hf hfr.1 hfr.2
    have hmono := Origin.smoothed_le_smoothed_of_le (Euc P.n) (frameLoss f fr) _ (1 / 2) 1 hL0
      (frameLoss_lip hf hfr.1) (frameLoss_convex hf) (by norm_num) (by norm_num) 0
    have hJN : (0 : ℝ) ≤ P.Jr * P.Nr := by positivity
    have hle : smoothed (frameLoss f fr) (1 / 2) 0 - f xo ≤ P.h := by linarith
    show 2 * (P.Jr * P.Nr * (1 * (smoothed (frameLoss f fr) (1 / 2) 0 - f xo))) ≤ 2 * (P.Jr * P.Nr * P.h)
    rw [one_mul]
    nlinarith
  have hLoopB : ∀ N' ∈ noiseN3, ∀ fr ∈ T1, ∀ r ∈ T2 fr,
      Lp.ecostN (complSeq 1 0 N') (frameLoss f fr) (octBill (frameLoss f fr) (f xo))
        ((fr.1, fr.2.1, r), P.stage.R⁻¹ • startPS P.stage.s fr c) ≤ ENNReal.ofReal P.count.billB := by
    intro N' hN' fr hfr r hr
    obtain ⟨hFr, hVo, hSt, hSb, hSh, hSbl⟩ := hcount fr hfr r hr
    exact hBill P.count (Euc P.n) (PTheta P.n) (Euc P.n) hV.count_valid P.StPS (solvePS Sv) (fr.1, fr.2.1, r)
      (frameLoss f fr) (octBill (frameLoss f fr) (f xo)) _ _ _ _ _ _ (hφm fr) (hbm fr) hFr hVo hSt hSb hSh hSbl
      (complSeq 1 0 N') (complSeq_one_zero_mem hN')
  have hF : ∀ N' ∈ noiseN3, ∀ fr ∈ T1, ∀ r ∈ T2 fr, ∀ o : Euc P.n × Bool, o.2 = false →
      P.Fm.ecostN (complSeq 1 0 N') (frameLoss f fr) (octBill (frameLoss f fr) (f xo)) (P.stage.R • o.1) ≤
        gF fr r o := by
    intro N' hN' fr hfr r hr o _
    by_cases hd : ‖o.1 - ubF fr‖ ≤ P.count.Cxi * P.count.K
    · obtain ⟨hFr, -⟩ := hcount fr hfr r hr
      have e : gF fr r o = ENNReal.ofReal (finalT P.Q * (2.12 * (P.G * JF fr o.1) + 0.01335 * P.G)) := by
        simp only [hgF, hfr, hd, and_self, ite_true]
      rw [e]
      exact final_bill_at P hV hf hxm hfr.1 (psFrame_level_le hV.count_valid hFr hd) (complSeq_one_zero_mem hN')
    · have e : gF fr r o = ⊤ := by simp only [hgF, hd, and_false, ite_false]
      rw [e]
      exact le_top
  have hFint : ∀ N' ∈ noiseN3, ∀ fr ∈ T1, ∀ r ∈ T2 fr,
      ∫⁻ o, gF fr r o ∂(Lp.olawN (complSeq 1 0 N') (frameLoss f fr)
        ((fr.1, fr.2.1, r), P.stage.R⁻¹ • startPS P.stage.s fr c)) ≤ ENNReal.ofReal P.topBFin := by
    intro N' hN' fr hfr r hr
    obtain ⟨hFr, hVo, hSt, -, hSh, -⟩ := hcount fr hfr r hr
    have hpa := hPath P.count (Euc P.n) (PTheta P.n) (Euc P.n) hV.count_valid P.StPS (solvePS Sv) (fr.1, fr.2.1, r)
      (frameLoss f fr) _ _ _ _ _ (hφm fr) hFr (complSeq 1 0 N') (complSeq_one_zero_mem hN')
    have hlv := hLevel P.count (Euc P.n) (PTheta P.n) (Euc P.n) hV.count_valid P.StPS (solvePS Sv)
      (fr.1, fr.2.1, r) (frameLoss f fr) _ _ _ _ _ _ (hφm fr) hFr hVo hSt hSh (complSeq 1 0 N')
      (complSeq_one_zero_mem hN')
    have hT0 : (0 : ℝ) ≤ finalT P.Q := Nat.cast_nonneg _
    have hae : gF fr r =ᵐ[Lp.olawN (complSeq 1 0 N') (frameLoss f fr)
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
    calc ENNReal.ofReal (finalT P.Q * 2.12 * P.G) * ∫⁻ o, ENNReal.ofReal (JF fr o.1) ∂(Lp.olawN (complSeq 1 0 N')
          (frameLoss f fr) ((fr.1, fr.2.1, r), P.stage.R⁻¹ • startPS P.stage.s fr c)) +
          ENNReal.ofReal (finalT P.Q * 0.01335 * P.G)
        ≤ ENNReal.ofReal (finalT P.Q * 2.12 * P.G) * ENNReal.ofReal P.count.levelB +
          ENNReal.ofReal (finalT P.Q * 0.01335 * P.G) := by gcongr
      _ = ENNReal.ofReal P.topBFin := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          unfold PSPoint.topBFin
          congr 1
          ring
  have hb := topPS_ecostN_le P.stage.R (startPS P.stage.s) (measurable_startPS P.stage.s) hf hxm L
    (refPS P.Jr P.Nr) Lp P.Fm hN c gF hgFm h1 hRef h2 hLoopB hF hFint
  refine hb.trans ?_
  -- the plays
  have hStb : P.StPS.bound ≤ stagePlaysN P.Q := by
    unfold PSPoint.StPS PSPoint.St
    rw [stagePS_bound]
    exact N3.stageN_bound_le P.Q
  have hLb : (Lp.bound : ℝ) ≤ P.topNLoop := by
    rw [hLp, loopM_bound, solvePS_bound]
    unfold PSPoint.topNLoop
    push_cast
    have h1' : (P.StPS.bound : ℝ) ≤ stagePlaysN P.Q := by exact_mod_cast hStb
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
  have hL1 : L.ecostN N (physOracle f) (physBill f) (retr c) ≤ ENNReal.ofReal P.topBL := hLcost (retr c)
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
