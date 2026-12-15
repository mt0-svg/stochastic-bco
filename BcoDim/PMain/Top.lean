/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Sim
public import BcoDim.Count.Cond
public import BcoDim.Count.FinalStage
public import BcoDim.PRun.LoopDefs
public import BcoDim.PRun.Ref
public import BcoDim.Persp.Spec.Solve
public import BcoDim.Lib.Bandit.Compose
public import BcoDim.Lib.Bandit.Octave

@[expose] public section

/-!
# The run of the octave by route PS as one machine

From the supplied centre `c`, the run is four phases, each reading the input and the outputs before it
(`Machine.bind`), on the pattern of the run of the `1/18` proof (BcoDim/Main/Top/Machine.lean):

1. link 1 from `retr c`, which hands on a frame `fr = (m₀, L₁, S₁)`;
2. the reference reads `Rf`, a machine of the frame (input `()`), which return the reference value `f_ref`;
3. the loop `Lp`, a machine of the frame, from `(θ, ξ₀)` with `θ = (m₀, L₁, f_ref)` and `ξ₀ = x₀/R`, `x₀ = x0 fr c`
   the start in the frame; it returns `(ξ, flag)`;
4. on the flag, the point `m₀ + L₁ x₀` with no further play; otherwise the final phase `Fm` from the centre `R ξ`,
   whose output `z` is sent to `m₀ + L₁ z`.

Every machine of the frame is played on the physical game through `frameSimIn` (inner phases) or `frameSim` (the
last phase), against the loss in the frame. The machines are parameters here (`topPS`); the instance of route PS is
`topRunPS` (BcoDim/PMain/TopAt.lean), with the loop `loopM` of the count (BcoDim/PRun/LoopDefs.lean) over the stage read
in scaled coordinates (`stagePS`: centre `R y`, output `x̄/R`) and the solve read at the frame parameter (`solvePS`).
-/

open MeasureTheory

namespace BcoDim.PMain

open BcoDim.Lib.Bandit BcoDim.Count BcoDim.Main

variable {n : ℕ}

/-- The frame parameter of the loop: the frame's centre and factor and the reference value. -/
abbrev PTheta (n : ℕ) := Euc n × (Euc n →L[ℝ] Euc n) × ℝ

/-! ### The count's stage and solve from the components -/

section Comp

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The stage read in scaled coordinates: the stage at the centre `R y`, its output `x̄` read as `x̄/R`. -/
noncomputable def stagePS [Inhabited E] (R : ℝ) (St : Machine E E E) : Machine E E E :=
  Machine.andThen (St.comap (fun y : E => R • y) (measurable_const_smul R))
    (Machine.pure (X := E) (fun x : E => R⁻¹ • x) (measurable_const_smul R⁻¹))

/-- The solve's input from the count's: `((m, L, f_ref), (a, s)) ↦ (m, L, f_ref, a, s)`. -/
def solveInPS (q : (E × (E →L[ℝ] E) × ℝ) × (E × E)) : Persp.PSIn E E := (q.1.1, q.1.2.1, q.1.2.2, q.2.1, q.2.2)

omit [BorelSpace E] in
theorem measurable_solveInPS : Measurable (solveInPS (E := E)) :=
  measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.prodMk
    (measurable_snd.fst.prodMk measurable_snd.snd)))

/-- The solve read at the count's input `(θ, (a, s))`. -/
noncomputable def solvePS (Sv : Machine E (Persp.PSIn E E) E) : Machine E ((E × (E →L[ℝ] E) × ℝ) × (E × E)) E :=
  Sv.comap solveInPS measurable_solveInPS

end Comp

/-! ### The reference reads in the frame -/

/-- The reference reads in the frame's coordinates: `J N` pairs at `W/2`, `W'/2` about `0`. -/
noncomputable def refPS (J N : ℕ) : Machine (Euc n) (LinkFrame n × Unit) ℝ :=
  PRun.refTest J N (fr := fun (_ : Unit) (y : Euc n) => y) measurable_snd (ix := fun _ : LinkFrame n × Unit => ())
    measurable_const (PRun.refStat_measurable (Euc n) J N)

/-! ### The phases -/

/-- The input of the reference reads: the frame and `()`. -/
def topRefIn (q : Euc n × LinkFrame n) : LinkFrame n × Unit := (q.2, ())

theorem measurable_topRefIn : Measurable (topRefIn (n := n)) :=
  measurable_snd.prodMk measurable_const

variable (R : ℝ) (x0 : LinkFrame n → Euc n → Euc n) (hx0 : Measurable fun p : LinkFrame n × Euc n => x0 p.1 p.2)

/-- The input of the loop: the frame and `(θ, ξ₀)`, `θ = (m₀, L₁, f_ref)`, `ξ₀ = x₀/R`. -/
noncomputable def topLoopIn (q : (Euc n × LinkFrame n) × ℝ) : LinkFrame n × (PTheta n × Euc n) :=
  (q.1.2, ((q.1.2.1, q.1.2.2.1, q.2), R⁻¹ • x0 q.1.2 q.1.1))

include hx0 in
theorem measurable_topLoopIn : Measurable (topLoopIn R x0) :=
  measurable_fst.snd.prodMk ((measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.fst.prodMk measurable_snd)).prodMk
    ((hx0.comp (measurable_fst.snd.prodMk measurable_fst.fst)).const_smul R⁻¹))

/-- The flagged branch: the loop aborted. -/
def topFlagPS : Set (((Euc n × LinkFrame n) × ℝ) × (Euc n × Bool)) := {q | q.2.2 = true}

theorem measurableSet_topFlagPS : MeasurableSet (topFlagPS (n := n)) :=
  measurable_snd.snd (measurableSet_singleton true)

/-- The output on the flag: the start sent to the physical game, `m₀ + L₁ x₀`. -/
def topFlagOutPS (q : ((Euc n × LinkFrame n) × ℝ) × (Euc n × Bool)) : Euc n :=
  framePt q.1.1.2 (x0 q.1.1.2 q.1.1.1)

include hx0 in
theorem measurable_topFlagOutPS : Measurable (topFlagOutPS x0) :=
  measurable_framePt.comp (measurable_fst.fst.snd.prodMk (hx0.comp (measurable_fst.fst.snd.prodMk
    measurable_fst.fst.fst)))

/-- The input of the final phase: the frame and the loop's iterate. -/
def topFinalIn (q : ((Euc n × LinkFrame n) × ℝ) × (Euc n × Bool)) : LinkFrame n × Euc n := (q.1.1.2, q.2.1)

theorem measurable_topFinalIn : Measurable (topFinalIn (n := n)) :=
  measurable_fst.fst.snd.prodMk measurable_snd.fst

/-- The final phase's centre `R ξ` from the frame and the iterate. -/
def topCentre (p : LinkFrame n × Euc n) : Euc n := R • p.2

theorem measurable_topCentre : Measurable (topCentre (n := n) R) :=
  measurable_snd.const_smul R

/-- The final phase from the loop's output: the start on the flag, else the final phase from `R ξ`. -/
noncomputable def topEndPS (Fm : Machine (Euc n) (Euc n) (Euc n)) :
    Machine (Euc n) (((Euc n × LinkFrame n) × ℝ) × (Euc n × Bool)) (Euc n) :=
  condM (Machine.pure (topFlagOutPS x0) (measurable_topFlagOutPS x0 hx0))
    ((frameSim (Fm.comap (topCentre R) (measurable_topCentre R))).comap topFinalIn measurable_topFinalIn)
    measurableSet_topFlagPS

/-- The loop's phase on the physical game. -/
noncomputable def topLoopPS (Lp : Machine (Euc n) (PTheta n × Euc n) (Euc n × Bool)) :
    Machine (Euc n) ((Euc n × LinkFrame n) × ℝ) (Euc n × Bool) :=
  (frameSimIn (Lp.comap Prod.snd measurable_snd)).comap (topLoopIn R x0) (measurable_topLoopIn R x0 hx0)

/-- The reference phase on the physical game. -/
noncomputable def topRefPS (Rf : Machine (Euc n) (LinkFrame n × Unit) ℝ) :
    Machine (Euc n) (Euc n × LinkFrame n) ℝ :=
  (frameSimIn Rf).comap topRefIn measurable_topRefIn

/-- **The run of the octave by route PS** from the supplied centre: link 1, the reference reads, the loop, then on
the flag the start, else the final phase. -/
noncomputable def topPS (L : Machine (Euc n) (Euc n) (LinkFrame n)) (Rf : Machine (Euc n) (LinkFrame n × Unit) ℝ)
    (Lp : Machine (Euc n) (PTheta n × Euc n) (Euc n × Bool)) (Fm : Machine (Euc n) (Euc n) (Euc n)) : Stage n :=
  Machine.bind (L.comap retr continuous_retr.measurable)
    (Machine.bind (topRefPS Rf)
      (Machine.bind (topLoopPS R x0 hx0 Lp) (topEndPS R x0 hx0 Fm)))

end BcoDim.PMain
