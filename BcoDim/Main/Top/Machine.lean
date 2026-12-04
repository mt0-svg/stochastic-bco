/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Sim
public import BcoDim.Count.Cond
public import BcoDim.Lib.Bandit.Octave

@[expose] public section

/-!
# The run of the octave as one machine

From the supplied centre `c`, the run is four phases, each reading the input and the outputs before it
(`Machine.bind`):
1. the first link from `retr c`, which hands on a frame `fr = (m, A, S)`;
2. the origin, a machine of the frame (input `()`), which returns `(o, flag)`;
3. on a flag, the point `m + A x₀` with no further play, `x₀ = x0 fr c` the start; otherwise
4. the run of the count from `(x₀, o)`, a machine of the frame, then the final stage from its output, whose output is
   sent to `m + A z`.
Every machine of the frame is played on the physical game through `frameSimIn` (inner phases) or `frameSim` (the last
phase). The machines are parameters here (`topM`); their properties are combined by the composition lemmas of the
bind.
-/

open MeasureTheory

namespace BcoDim.Main

open BcoDim.Lib.Bandit BcoDim.Count

variable {n : ℕ}

/-- The input of the origin: the frame and `()`. -/
def topOriginIn (q : Euc n × LinkFrame n) : LinkFrame n × Unit := (q.2, ())

theorem measurable_topOriginIn : Measurable (topOriginIn (n := n)) :=
  measurable_snd.prodMk measurable_const

/-- The flagged branch: the origin's flag is up. -/
def topFlag : Set ((Euc n × LinkFrame n) × (Euc n × Bool)) := {q | q.2.2 = true}

theorem measurableSet_topFlag : MeasurableSet (topFlag (n := n)) :=
  measurable_snd.snd (measurableSet_singleton true)

variable (x0 : LinkFrame n → Euc n → Euc n) (hx0 : Measurable fun p : LinkFrame n × Euc n => x0 p.1 p.2)

/-- The output on a flag: the start sent to the physical game, `m + A x₀`. -/
def topFlagOut (q : (Euc n × LinkFrame n) × (Euc n × Bool)) : Euc n := framePt q.1.2 (x0 q.1.2 q.1.1)

include hx0 in
theorem measurable_topFlagOut : Measurable (topFlagOut x0) :=
  measurable_framePt.comp (measurable_fst.snd.prodMk (hx0.comp (measurable_fst.snd.prodMk measurable_fst.fst)))

/-- The input of the run: the frame and `(x₀, o)`. -/
def topRunIn (q : (Euc n × LinkFrame n) × (Euc n × Bool)) : LinkFrame n × (Euc n × Euc n) :=
  (q.1.2, (x0 q.1.2 q.1.1, q.2.1))

include hx0 in
theorem measurable_topRunIn : Measurable (topRunIn x0) :=
  measurable_fst.snd.prodMk ((hx0.comp (measurable_fst.snd.prodMk measurable_fst.fst)).prodMk measurable_snd.fst)

/-- The input of the final stage: the frame and the run's output. -/
def topFinalIn (p : ((Euc n × LinkFrame n) × (Euc n × Bool)) × Euc n) : LinkFrame n × Euc n := (p.1.1.2, p.2)

theorem measurable_topFinalIn : Measurable (topFinalIn (n := n)) :=
  measurable_fst.fst.snd.prodMk measurable_snd

/-- The live branch: the run of the count, then the final stage. -/
noncomputable def topLive (Rm : Machine (Euc n) (Euc n × Euc n) (Euc n)) (Fm : Machine (Euc n) (Euc n) (Euc n)) :
    Machine (Euc n) ((Euc n × LinkFrame n) × (Euc n × Bool)) (Euc n) :=
  Machine.bind ((frameSimIn (Rm.comap Prod.snd measurable_snd)).comap (topRunIn x0) (measurable_topRunIn x0 hx0))
    ((frameSim (Fm.comap Prod.snd measurable_snd)).comap topFinalIn measurable_topFinalIn)

/-- **The run of the octave** from the supplied centre: the first link, the origin, then on a flag the start, else
the run of the count and the final stage. -/
noncomputable def topM (L : Machine (Euc n) (Euc n) (LinkFrame n)) (Om : Machine (Euc n) Unit (Euc n × Bool))
    (Rm : Machine (Euc n) (Euc n × Euc n) (Euc n)) (Fm : Machine (Euc n) (Euc n) (Euc n)) : Stage n :=
  Machine.bind (L.comap retr continuous_retr.measurable)
    (Machine.bind ((frameSimIn (Om.comap Prod.snd measurable_snd)).comap topOriginIn measurable_topOriginIn)
      (condM (Machine.pure (topFlagOut x0) (measurable_topFlagOut x0 hx0)) (topLive x0 hx0 Rm Fm)
        measurableSet_topFlag))

end BcoDim.Main
