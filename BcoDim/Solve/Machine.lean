/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Const.Solve
public import BcoDim.Count.Cond
public import BcoDim.Stage.N3.Law
public import BcoDim.Lib.Probability.Median.SpecVote
public import BcoDim.Lib.StochApprox.SpecRtMeasure
public import BcoDim.Lib.Probability.Median.VoteMeas
public import BcoDim.Lib.Convex.ClipErr
public import BcoDim.Lib.StochApprox.RtMeasure
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Procedure SOLVE as a machine

Procedure SOLVE (the solve and the levels of a run) with an oracle that is a fixed schedule of two
reads. The state holds the input, the number of oracle calls made and the iterates written so far: call `k` asks the
oracle at the iterate of its run (`0` at the start of a run) and writes the next iterate at index `k + 1`. The first
`m N₀` calls are the `m` runs of the vote, `N₀` calls each; the calls from `m N₀` on are the last run. The machine of
level `λ` makes `m N₀ + N₀ 2^λ` calls and outputs the clipped vote on the ends of the first `m` runs plus the clipped
bracket of the levels `0, ..., λ` of the last run. The level is drawn from `rtMeasure L` by a schedule of no read,
then the machine of that level runs (`caseM`, a chain of `condM`).
-/

@[expose] public section

open MeasureTheory BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Bandit.Machine BcoDim.Stage BcoDim.Stage.N3 BcoDim.Count
open scoped ENNReal

namespace BcoDim.Solve

instance (L : ℕ) : IsProbabilityMeasure (rtMeasure L) := (rtMeasure_isProbability_and_integral L).2.2.1

section Defs

variable (V : SolveParams) {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The state of the solve: the input, the number of oracle calls made, the iterates written so far. -/
abbrev SState (ι E : Type) : Type := ι × ℕ × (ℕ → E)

/-- The step of call `k` in its run, from `1`: `m` runs of `N₀` calls, then the last run. -/
def runIdx (k : ℕ) : ℕ := if k < V.msv * V.N0 then k % V.N0 + 1 else k - V.msv * V.N0 + 1

/-- The point of the next call: the iterate of its run, `0` at the start of a run. -/
def query (y : SState ι E) : E := if runIdx V y.2.1 = 1 then 0 else y.2.2 y.2.1

/-- One step of the iteration, `x - (t + t_s)⁻¹ (x - a + γ)`. -/
noncomputable def sgdStep (t : ℕ) (a x γ : E) : E := x - (((t + V.ts : ℕ) : ℝ))⁻¹ • (x - a + γ)

/-- The state after the call answered by the estimate `γ`. -/
noncomputable def update (a : ι → E) (y : SState ι E) (γ : E) : SState ι E :=
  (y.1, y.2.1 + 1, Function.update y.2.2 (y.2.1 + 1) (sgdStep V (runIdx V y.2.1) (a y.1) (query V y) γ))

/-- The vote on the ends of the first `m` runs, clipped to the ball of radius `ρ_v`, with the window
`4 t₀^{1/2}`. -/
noncomputable def voteOut (h : ℕ → E) : E :=
  clipBall V.ρv (voteRule (4 * Real.sqrt V.t0) fun j : Fin V.msv => h ((j + 1) * V.N0))

/-- The iterate of the last run after `N₀ 2^l` steps. -/
def level (h : ℕ → E) (l : ℕ) : E := h (V.msv * V.N0 + V.N0 * 2 ^ l)

/-- The bracket of the levels up to `lv`: `(ξ₀ - ξ') + ∑_{1 ≤ l ≤ lv} 2^l (ξ_l - ξ_{l-1})`. -/
noncomputable def bracket (lv : ℕ) (h : ℕ → E) : E :=
  (level V h 0 - voteOut V h) +
    ∑ l ∈ Finset.Icc 1 V.Lsv, if l ≤ lv then (2 : ℝ) ^ l • (level V h l - level V h (l - 1)) else 0

/-- The output of the level `lv`: the vote plus the bracket clipped at `c_cl`. -/
noncomputable def finalOut (lv : ℕ) (h : ℕ → E) : E := voteOut V h + clipBall V.ccl (bracket V lv h)

/-- The number of calls at the level `lv`. -/
def callsAt (lv : ℕ) : ℕ := V.msv * V.N0 + V.N0 * 2 ^ lv

/-- The start state. -/
def initS (i : ι) : SState ι E := (i, 0, 0)

end Defs

section Measurability

variable (V : SolveParams) {ι E : Type} [MeasurableSpace ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_query : Measurable (query V : SState ι E → E) := by
  have h : Measurable fun q : ℕ × (ℕ → E) => if runIdx V q.1 = 1 then (0 : E) else q.2 q.1 :=
    measurable_from_prod_countable_right fun k => by
      by_cases hk : runIdx V k = 1
      · simp only [hk, ↓reduceIte]
        exact measurable_const
      · simp only [hk, ↓reduceIte]
        exact measurable_pi_apply k
  exact h.comp measurable_snd

theorem measurable_sgdStep (t : ℕ) : Measurable fun p : E × E × E => sgdStep V t p.1 p.2.1 p.2.2 := by
  unfold sgdStep
  fun_prop

theorem measurable_update {a : ι → E} (ha : Measurable a) :
    Measurable fun p : SState ι E × E => update V a p.1 p.2 := by
  classical
  have hk : Measurable fun q : ℕ × (ι × (ℕ → E) × E) =>
      ((q.2.1, q.1 + 1, Function.update q.2.2.1 (q.1 + 1)
        (sgdStep V (runIdx V q.1) (a q.2.1) (query V (q.2.1, q.1, q.2.2.1)) q.2.2.2)) : SState ι E) :=
    measurable_from_prod_countable_right fun k => by
      dsimp only
      have hq : Measurable fun r : ι × (ℕ → E) × E => query V ((r.1, k, r.2.1) : SState ι E) :=
        (measurable_query V).comp (measurable_fst.prodMk (measurable_const.prodMk (measurable_fst.comp measurable_snd)))
      have hs : Measurable fun r : ι × (ℕ → E) × E =>
          sgdStep V (runIdx V k) (a r.1) (query V ((r.1, k, r.2.1) : SState ι E)) r.2.2 :=
        (measurable_sgdStep V _).comp ((ha.comp measurable_fst).prodMk (hq.prodMk (measurable_snd.comp measurable_snd)))
      exact measurable_fst.prodMk (measurable_const.prodMk
        ((measurable_update' (a := k + 1)).comp ((measurable_fst.comp measurable_snd).prodMk hs)))
  have he : Measurable fun p : SState ι E × E => ((p.1.2.1, (p.1.1, p.1.2.2, p.2)) : ℕ × (ι × (ℕ → E) × E)) :=
    (measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
  exact hk.comp he

theorem measurable_voteOut : Measurable (voteOut V : (ℕ → E) → E) := by
  unfold voteOut
  exact (measurable_clipBall E _).comp ((measurable_voteRule E V.msv _).comp
    (measurable_pi_iff.2 fun j => measurable_pi_apply _))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_level (l : ℕ) : Measurable fun h : ℕ → E => level V h l :=
  measurable_pi_apply _

theorem measurable_bracket (lv : ℕ) : Measurable (bracket V lv : (ℕ → E) → E) := by
  unfold bracket
  refine ((measurable_level V 0).sub (measurable_voteOut V)).add (Finset.measurable_sum _ fun l _ => ?_)
  by_cases hl : l ≤ lv
  · simp only [hl, ↓reduceIte]
    exact ((measurable_level V l).sub (measurable_level V (l - 1))).const_smul _
  · simp only [hl, ↓reduceIte]
    exact measurable_const

theorem measurable_finalOut (lv : ℕ) : Measurable (finalOut V lv : (ℕ → E) → E) :=
  (measurable_voteOut V).add ((measurable_clipBall E _).comp (measurable_bracket V lv))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_initS : Measurable (initS : ι → SState ι E) :=
  measurable_id.prodMk measurable_const

end Measurability

section Machines

variable (V : SolveParams) {X ι E : Type} [MeasurableSpace X] [Inhabited X] [MeasurableSpace ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω₀ : Type} [MeasurableSpace Ω₀] (ν₀ : Measure Ω₀) [IsProbabilityMeasure ν₀]
  {pt : ℕ → (ι × E) × Ω₀ → X} (hpt : ∀ t, Measurable (pt t))
  {o : (ι × E) × Ω₀ → (ℕ → ℝ) → E} (ho : Measurable fun p : ((ι × E) × Ω₀) × (ℕ → ℝ) => o p.1 p.2)
  {a : ι → E} (ha : Measurable a)

/-- The point of read `s` of the call from the state `p.1` with the seed `p.2`. -/
def stepPt (pt : ℕ → (ι × E) × Ω₀ → X) (s : ℕ) (p : SState ι E × Ω₀) : X := pt s ((p.1.1, query V p.1), p.2)

/-- The state after the call from `p.1` with the seed `p.2` and the history `H`. -/
noncomputable def stepOut (a : ι → E) (o : (ι × E) × Ω₀ → (ℕ → ℝ) → E) (p : SState ι E × Ω₀) (H : ℕ → ℝ) :
    SState ι E :=
  update V a p.1 (o ((p.1.1, query V p.1), p.2) H)

omit [Inhabited X] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
include hpt in
theorem measurable_stepPt (s : ℕ) : Measurable (stepPt V pt s) :=
  (hpt s).comp ((measurable_fst.comp measurable_fst |>.prodMk ((measurable_query V).comp measurable_fst)).prodMk
    measurable_snd)

include ho ha in
theorem measurable_stepOut :
    Measurable fun p : (SState ι E × Ω₀) × (ℕ → ℝ) => stepOut V a o p.1 p.2 := by
  have hin : Measurable fun p : (SState ι E × Ω₀) × (ℕ → ℝ) => ((((p.1.1.1, query V p.1.1), p.1.2), p.2) :
      ((ι × E) × Ω₀) × (ℕ → ℝ)) :=
    (((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_query V).comp (measurable_fst.comp measurable_fst))).prodMk
        (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  exact (measurable_update V ha).comp ((measurable_fst.comp measurable_fst).prodMk (ho.comp hin))

/-- One oracle call: the fixed schedule of the oracle's two reads at the point of the call. -/
noncomputable def stepR : Machine X (SState ι E) (SState ι E) :=
  fixedRead ν₀ 2 (measurable_stepPt V hpt) (measurable_stepOut V ho ha)

/-- The machine of the level `lv`: `callsAt lv` oracle calls from the start state, then the output. -/
noncomputable def solveAt (lv : ℕ) : Machine X ι E :=
  (andThen (iter (stepR V ν₀ hpt ho ha) (callsAt V lv))
    (pure (fun y : SState ι E => finalOut V lv y.2.2) ((measurable_finalOut V lv).comp
      (measurable_snd.comp measurable_snd)))).comap initS (measurable_initS)

/-- The machine `M lv` on the inputs `(lv, i)`, `lv ≤ L` (and `M 0` on the others). -/
noncomputable def caseM {α : Type} [MeasurableSpace α] (M : ℕ → Machine X ι α) : ℕ → Machine X (ℕ × ι) α
  | 0 => (M 0).comap Prod.snd measurable_snd
  | L + 1 => condM ((M (L + 1)).comap Prod.snd measurable_snd) (caseM M L)
      (show MeasurableSet {p : ℕ × ι | p.1 = L + 1} from measurable_fst (measurableSet_singleton (L + 1)))

/-- The draw of the level from `rtMeasure L`, a schedule of no read. -/
noncomputable def drawM (L : ℕ) : Machine X ι (ℕ × ι) :=
  fixedRead (rtMeasure L) 0 (pt := fun _ _ => (default : X)) (fun _ => measurable_const)
    (g := fun p _ => (p.2, p.1)) ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))

/-- Procedure SOLVE: draw the level, then run the machine of that level. -/
noncomputable def solveM : Machine X ι E :=
  andThen (drawM V.Lsv) (caseM (solveAt V ν₀ hpt ho ha) V.Lsv)

end Machines

end BcoDim.Solve
