/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.Params
public import BcoDim.Count.OnFam
public import BcoDim.Count.Weights
public import BcoDim.Count.Cond
public import BcoDim.Lib.Bandit.N3.PotC
public import BcoDim.Lib.Convex.ClipErr

@[expose] public section

/-!
# The run of the count as a machine

The run of the count in the raise to `δ = 1/18`, from the start `x₀` and the origin `o`, built before the loss from
three machines: the tilt `Tm` (from the origin and a family spanning `S` to an estimate of `Π_S ∇M(o)`), the stage `St`
(from a centre `y` to an estimate `ĝ` of `∇Φ(y)`) and the solve `Sv` (from the origin, the family, `θ' = -Π_{S^⊥} ĝ`
and the tilt `ĉ` to a point whose part off the span is the kept part `T`). It plays only through them.

A state (`RS E`) holds `x_k`, `x_{k-1}`, `z_k`; the records of the stages done (`Rec`: `x`, `x₋`, `z` at the stage's
start, the centre, the span's family, `ĉ`, `ĝ`, `T`), which only the analysis reads; the scratch `(ĉ, ĝ)` of the stage
under way; `x₀`, the origin `o`, the index `k` and the abort flag. The span of stage `k` is
`S_k = span(x_k, x_{k-1}, z_k) + span(x₀, o)`, of dimension at most `5`, rebuilt at each stage (not accumulated) as the
family `famOf` of Gram and Schmidt on `(x₀, o, x_k, x_{k-1}, z_k)`: five pairwise orthogonal vectors of norm one or
zero (OnFam.lean). At `k = 0`, `S_0 = span(x₀, o)`. A stage (`stageM`), skipped once the run has aborted or after
stage `K`:

1. the tilt at `(o, S_k)` returns `c`; `ĉ = (κ_f/λ') clip_{clip η}(Π_S c)` (`setTilt`), so `ĉ ∈ S_k` and
   `‖ĉ‖ ≤ c_max` on every path;
2. the stage at the centre `y = (A_k x_k + a_{k+1} z_k)/A_{k+1}` (`center`) returns `ĝ`; abort if `‖ĝ‖ > a_max`
   (`setGh`);
3. the solve at `(o, S_k, θ', ĉ)` returns `w`; `T = Π_{S^⊥} w`, `g = Π_S ĝ - T`, `x_{k+1} = y - γ_a g`,
   `z_{k+1} = z_k - a_{k+1} g`; abort if `‖x_{k+1} - x_k‖ > R₀ E_max^{1/2}` (`stepUpd`). An abort writes the record
   of the stage under way (with `T = 0` after the stage's abort) and raises the flag, the iterates kept (`abortRec`).

`runM` starts from `x₀ = x_{-1} = z₀` (`init`), runs `K` stages and returns `x_K`, or `x₀` after an abort (`outOf`;
an abort ends the run, which returns `x₀`).
-/

open MeasureTheory
open scoped RealInnerProductSpace
open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Count.Run

section State

/-- A family of five vectors, the span's. -/
abbrev Fam (E : Type) := Fin 5 → E

/-- The record of a stage: `x`, `x₋`, `z` at its start, the centre `y`, the span's family, `ĉ`, `ĝ`, `T`. -/
abbrev Rec (E : Type) := E × E × E × E × Fam E × E × E × E

/-- A state of the run: `x_k`, `x_{k-1}`, `z_k`; the records of the stages done; the scratch `(ĉ, ĝ)` of the stage under
way; `x₀`, the origin, the index `k`, the abort flag. -/
abbrev RS (E : Type) := (E × E × E) × (ℕ → Rec E) × (E × E) × (E × E × ℕ × Bool)

variable {E : Type}

def sx (s : RS E) : E := s.1.1
def sxm (s : RS E) : E := s.1.2.1
def sz (s : RS E) : E := s.1.2.2
def sh (s : RS E) : ℕ → Rec E := s.2.1
def sc (s : RS E) : E := s.2.2.1.1
def sg (s : RS E) : E := s.2.2.1.2
def sx0 (s : RS E) : E := s.2.2.2.1
def so (s : RS E) : E := s.2.2.2.2.1
def sk (s : RS E) : ℕ := s.2.2.2.2.2.1
def sdead (s : RS E) : Bool := s.2.2.2.2.2.2

def rx (r : Rec E) : E := r.1
def rxm (r : Rec E) : E := r.2.1
def rz (r : Rec E) : E := r.2.2.1
def ry (r : Rec E) : E := r.2.2.2.1
def re (r : Rec E) : Fam E := r.2.2.2.2.1
def rc (r : Rec E) : E := r.2.2.2.2.2.1
def rg (r : Rec E) : E := r.2.2.2.2.2.2.1
def rT (r : Rec E) : E := r.2.2.2.2.2.2.2

/-- The history with the record `r` in the slot `sk s`. -/
def putRec (s : RS E) (r : Rec E) : ℕ → Rec E := fun j => if j = sk s then r else sh s j

/-- The abort: the record `r` of the stage under way is kept and the abort flag raised. -/
def abortRec (s : RS E) (r : Rec E) : RS E := (s.1, putRec s r, s.2.2.1, (sx0 s, so s, sk s, true))

/-- The output: `x_K`, or `x₀` after an abort. -/
def outOf (s : RS E) : E := if sdead s then sx0 s else sx s

variable [MeasurableSpace E]

@[fun_prop] lemma measurable_sx : Measurable (sx : RS E → E) := by unfold sx; fun_prop
@[fun_prop] lemma measurable_sxm : Measurable (sxm : RS E → E) := by unfold sxm; fun_prop
@[fun_prop] lemma measurable_sz : Measurable (sz : RS E → E) := by unfold sz; fun_prop
@[fun_prop] lemma measurable_sh : Measurable (sh : RS E → ℕ → Rec E) := by unfold sh; fun_prop
@[fun_prop] lemma measurable_sc : Measurable (sc : RS E → E) := by unfold sc; fun_prop
@[fun_prop] lemma measurable_sg : Measurable (sg : RS E → E) := by unfold sg; fun_prop
@[fun_prop] lemma measurable_sx0 : Measurable (sx0 : RS E → E) := by unfold sx0; fun_prop
@[fun_prop] lemma measurable_so : Measurable (so : RS E → E) := by unfold so; fun_prop
@[fun_prop] lemma measurable_sk : Measurable (sk : RS E → ℕ) := by unfold sk; fun_prop
@[fun_prop] lemma measurable_sdead : Measurable (sdead : RS E → Bool) := by unfold sdead; fun_prop

lemma measurableSet_dead : MeasurableSet {s : RS E | sdead s = true} :=
  measurable_sdead (measurableSet_singleton true)

lemma measurable_putRec : Measurable fun q : RS E × Rec E => putRec q.1 q.2 := by
  unfold putRec
  rw [measurable_pi_iff]
  intro j
  have hs : MeasurableSet {q : RS E × Rec E | j = sk q.1} := by
    convert (measurable_sk.comp measurable_fst : Measurable fun q : RS E × Rec E => sk q.1)
      (measurableSet_singleton j) using 1
    ext q
    simp [eq_comm]
  exact Measurable.ite hs measurable_snd ((measurable_pi_apply j).comp (measurable_sh.comp measurable_fst))

lemma measurable_abortRec : Measurable fun q : RS E × Rec E => abortRec q.1 q.2 := by
  unfold abortRec
  refine Measurable.prodMk (by fun_prop) (Measurable.prodMk measurable_putRec (Measurable.prodMk (by fun_prop) ?_))
  exact (measurable_sx0.comp measurable_fst).prodMk ((measurable_so.comp measurable_fst).prodMk
    ((measurable_sk.comp measurable_fst).prodMk measurable_const))

lemma measurable_outOf : Measurable (outOf : RS E → E) := by
  unfold outOf
  exact Measurable.ite measurableSet_dead measurable_sx0 measurable_sx

end State

section Alg

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {m : ℕ} (C : CountParams)

/-- `w - Π_S w`, the part of `w` off the span `S` of the family `e`. -/
noncomputable def perp (e : Fin m → E) (w : E) : E := w - fproj e w

/-- The span's family of stage `k`: Gram and Schmidt on `(x₀, o, x_k, x_{k-1}, z_k)`. -/
noncomputable def famOf (s : RS E) : Fam E :=
  gsAdd (gsAdd (gsAdd (gsAdd (gsAdd (fun _ => 0) 0 (sx0 s)) 1 (so s)) 2 (sx s)) 3 (sxm s)) 4 (sz s)

/-- The centre `y = (A_k x_k + a_{k+1} z_k)/A_{k+1}`. -/
noncomputable def center (s : RS E) : E :=
  (wA C.γa (sk s + 1))⁻¹ • (wA C.γa (sk s) • sx s + wa C.γa (sk s + 1) • sz s)

/-- The tilt's input: the origin and the span's family. -/
noncomputable def tiltIn (s : RS E) : E × Fam E := (so s, famOf s)

/-- The tilt's update: `ĉ = (κ_f/λ') clip_{clip η}(Π_S c)`. -/
noncomputable def setTilt (p : RS E × E) : RS E :=
  (p.1.1, p.1.2.1, ((C.κf / C.lam) • clipBall (C.clip * C.η) (fproj (famOf p.1) p.2), sg p.1), p.1.2.2.2)

/-- The stage's update: `ĝ` kept, or the abort when `‖ĝ‖ > a_max`. -/
noncomputable def setGh (p : RS E × E) : RS E :=
  if ‖p.2‖ ≤ C.amax then (p.1.1, p.1.2.1, (sc p.1, p.2), p.1.2.2.2)
  else abortRec p.1 (sx p.1, sxm p.1, sz p.1, center C p.1, famOf p.1, sc p.1, p.2, 0)

/-- The solve's input: the origin, the family, `θ' = -Π_{S^⊥} ĝ` and `ĉ`. -/
noncomputable def solveIn (s : RS E) : E × Fam E × E × E := (so s, famOf s, -perp (famOf s) (sg s), sc s)

/-- The kept part `T = Π_{S^⊥} w` of the solve's output `w`. -/
noncomputable def stepT (p : RS E × E) : E := perp (famOf p.1) p.2

/-- The step `g = Π_S ĝ - T`. -/
noncomputable def stepG (p : RS E × E) : E := fproj (famOf p.1) (sg p.1) - stepT p

/-- The next iterate `x_{k+1} = y - γ_a g`. -/
noncomputable def stepX (p : RS E × E) : E := center C p.1 - C.γa • stepG p

/-- The record of the stage. -/
noncomputable def recOf (p : RS E × E) : Rec E :=
  (sx p.1, sxm p.1, sz p.1, center C p.1, famOf p.1, sc p.1, sg p.1, stepT p)

/-- The state after a stage that does not abort. -/
noncomputable def advance (p : RS E × E) : RS E :=
  ((stepX C p, sx p.1, sz p.1 - wa C.γa (sk p.1 + 1) • stepG p), putRec p.1 (recOf C p), p.1.2.2.1,
    (sx0 p.1, so p.1, sk p.1 + 1, false))

/-- The step's update: the next state, or the abort when `‖x_{k+1} - x_k‖ > R₀ E_max^{1/2}`. -/
noncomputable def stepUpd (p : RS E × E) : RS E :=
  if ‖stepX C p - sx p.1‖ ≤ C.R0 * √C.Emax then advance C p else abortRec p.1 (recOf C p)

/-- The start: `x₀ = x_{-1} = z₀`, no record, `k = 0`. -/
def init (a : E × E) : RS E := ((a.1, a.1, a.1), fun _ => 0, (0, 0), (a.1, a.2, 0, false))

/-! ### Measurability -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma continuous_perp : Continuous fun p : (Fin m → E) × E => perp p.1 p.2 :=
  continuous_snd.sub continuous_fproj

lemma measurable_perp : Measurable fun p : (Fin m → E) × E => perp p.1 p.2 := continuous_perp.measurable

lemma measurable_fproj : Measurable fun p : (Fin m → E) × E => fproj p.1 p.2 := continuous_fproj.measurable

lemma measurable_gsAdd (j : Fin m) : Measurable fun p : (Fin m → E) × E => gsAdd p.1 j p.2 := by
  rw [measurable_pi_iff]
  intro i
  by_cases hi : i = j
  · subst hi
    simp only [gsAdd, Function.update_self]
    exact measurable_nrm.comp measurable_perp
  · simp only [gsAdd, Function.update_of_ne hi]
    exact (measurable_pi_apply i).comp measurable_fst

lemma measurable_famOf : Measurable (famOf : RS E → Fam E) := by
  unfold famOf
  have h0 : Measurable fun s : RS E => gsAdd (fun _ : Fin 5 => (0 : E)) 0 (sx0 s) :=
    (measurable_gsAdd 0).comp (measurable_const.prodMk measurable_sx0)
  have h1 := (measurable_gsAdd 1).comp (h0.prodMk measurable_so)
  have h2 := (measurable_gsAdd 2).comp (h1.prodMk measurable_sx)
  have h3 := (measurable_gsAdd 3).comp (h2.prodMk measurable_sxm)
  exact (measurable_gsAdd 4).comp (h3.prodMk measurable_sz)

lemma measurable_center : Measurable (center C : RS E → E) := by
  unfold center
  have h1 : Measurable fun s : RS E => wA C.γa (sk s + 1) :=
    (measurable_from_nat (f := wA C.γa)).comp (measurable_sk.add_const 1)
  have h2 : Measurable fun s : RS E => wA C.γa (sk s) := (measurable_from_nat (f := wA C.γa)).comp measurable_sk
  have h3 : Measurable fun s : RS E => wa C.γa (sk s + 1) :=
    (measurable_from_nat (f := wa C.γa)).comp (measurable_sk.add_const 1)
  exact h1.inv.smul ((h2.smul measurable_sx).add (h3.smul measurable_sz))

lemma measurable_tiltIn : Measurable (tiltIn : RS E → E × Fam E) :=
  measurable_so.prodMk measurable_famOf

lemma measurable_setTilt : Measurable (setTilt C : RS E × E → RS E) := by
  unfold setTilt
  have hc : Measurable fun p : RS E × E => clipBall (C.clip * C.η) (fproj (famOf p.1) p.2) :=
    (measurable_clipBall E _).comp (measurable_fproj.comp ((measurable_famOf.comp measurable_fst).prodMk
      measurable_snd))
  refine Measurable.prodMk (by fun_prop) (Measurable.prodMk (by fun_prop) (Measurable.prodMk ?_ (by fun_prop)))
  exact (hc.const_smul _).prodMk (measurable_sg.comp measurable_fst)

lemma measurable_setGh : Measurable (setGh C : RS E × E → RS E) := by
  unfold setGh
  have hrec : Measurable fun p : RS E × E =>
      ((sx p.1, sxm p.1, sz p.1, center C p.1, famOf p.1, sc p.1, p.2, (0 : E)) : Rec E) :=
    (measurable_sx.comp measurable_fst).prodMk ((measurable_sxm.comp measurable_fst).prodMk
      ((measurable_sz.comp measurable_fst).prodMk (((measurable_center C).comp measurable_fst).prodMk
      ((measurable_famOf.comp measurable_fst).prodMk ((measurable_sc.comp measurable_fst).prodMk
      (measurable_snd.prodMk measurable_const))))))
  refine Measurable.ite (measurableSet_le measurable_snd.norm measurable_const) ?_
    (measurable_abortRec.comp (measurable_fst.prodMk hrec))
  refine Measurable.prodMk (by fun_prop) (Measurable.prodMk (by fun_prop) (Measurable.prodMk ?_ (by fun_prop)))
  exact (measurable_sc.comp measurable_fst).prodMk measurable_snd

lemma measurable_solveIn : Measurable (solveIn : RS E → E × Fam E × E × E) := by
  unfold solveIn
  refine measurable_so.prodMk (measurable_famOf.prodMk (Measurable.prodMk ?_ measurable_sc))
  exact (measurable_perp.comp (measurable_famOf.prodMk measurable_sg)).neg

lemma measurable_stepT : Measurable (stepT : RS E × E → E) :=
  measurable_perp.comp ((measurable_famOf.comp measurable_fst).prodMk measurable_snd)

lemma measurable_stepG : Measurable (stepG : RS E × E → E) :=
  (measurable_fproj.comp ((measurable_famOf.comp measurable_fst).prodMk (measurable_sg.comp measurable_fst))).sub
    measurable_stepT

lemma measurable_stepX : Measurable (stepX C : RS E × E → E) :=
  ((measurable_center C).comp measurable_fst).sub (measurable_stepG.const_smul _)

lemma measurable_recOf : Measurable (recOf C : RS E × E → Rec E) := by
  unfold recOf
  exact (measurable_sx.comp measurable_fst).prodMk ((measurable_sxm.comp measurable_fst).prodMk
    ((measurable_sz.comp measurable_fst).prodMk (((measurable_center C).comp measurable_fst).prodMk
    ((measurable_famOf.comp measurable_fst).prodMk ((measurable_sc.comp measurable_fst).prodMk
    ((measurable_sg.comp measurable_fst).prodMk measurable_stepT))))))

lemma measurable_advance : Measurable (advance C : RS E × E → RS E) := by
  unfold advance
  have hk : Measurable fun p : RS E × E => sk p.1 := measurable_sk.comp measurable_fst
  have hwa : Measurable fun p : RS E × E => wa C.γa (sk p.1 + 1) :=
    (measurable_from_nat (f := wa C.γa)).comp (hk.add_const 1)
  refine Measurable.prodMk ?_ (Measurable.prodMk (measurable_putRec.comp (measurable_fst.prodMk
    (measurable_recOf C))) (Measurable.prodMk (by fun_prop) ?_))
  · exact (measurable_stepX C).prodMk ((measurable_sx.comp measurable_fst).prodMk
      ((measurable_sz.comp measurable_fst).sub (hwa.smul measurable_stepG)))
  · exact (measurable_sx0.comp measurable_fst).prodMk ((measurable_so.comp measurable_fst).prodMk
      ((hk.add_const 1).prodMk measurable_const))

lemma measurable_stepUpd : Measurable (stepUpd C : RS E × E → RS E) := by
  unfold stepUpd
  exact Measurable.ite (measurableSet_le ((measurable_stepX C).sub (measurable_sx.comp measurable_fst)).norm
    measurable_const) (measurable_advance C) (measurable_abortRec.comp (measurable_fst.prodMk (measurable_recOf C)))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma measurable_init : Measurable (init : E × E → RS E) := by
  unfold init
  exact Measurable.prodMk (measurable_fst.prodMk (measurable_fst.prodMk measurable_fst))
    (measurable_const.prodMk (measurable_const.prodMk (measurable_fst.prodMk (measurable_snd.prodMk
      measurable_const))))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma measurableSet_skip : MeasurableSet {s : RS E | sdead s = true ∨ C.K ≤ sk s} :=
  measurableSet_dead.union (measurable_sk (measurableSet_Ici (a := C.K)))

/-! ### The machines -/

/-- `E` is inhabited by `0` (the machines' play type). -/
@[reducible] def inhab : Inhabited E := ⟨0⟩

attribute [local instance] inhab

variable (St : Machine E E E) (Tm : Machine E (E × Fam E) E) (Sv : Machine E (E × Fam E × E × E) E)

/-- The tilt's call and update. -/
noncomputable def tiltQ : Machine E (RS E) (RS E) :=
  Machine.queryStep Tm measurable_tiltIn (measurable_setTilt C)

/-- The stage's call and update. -/
noncomputable def stageQ : Machine E (RS E) (RS E) :=
  Machine.queryStep St (measurable_center C) (measurable_setGh C)

/-- The solve's call and the step, skipped after the stage's abort. -/
noncomputable def solveQ : Machine E (RS E) (RS E) :=
  condM (Machine.pure id measurable_id) (Machine.queryStep Sv measurable_solveIn (measurable_stepUpd C))
    measurableSet_dead

/-- A live stage: the tilt, the stage, the solve and the step. -/
noncomputable def liveM : Machine E (RS E) (RS E) :=
  Machine.andThen (tiltQ C Tm) (Machine.andThen (stageQ C St) (solveQ C Sv))

/-- A stage, skipped once the run has aborted or after stage `K`. -/
noncomputable def stageM : Machine E (RS E) (RS E) :=
  condM (Machine.pure id measurable_id) (liveM C St Tm Sv) (measurableSet_skip C)

/-- The `k` first stages of the run, from a state. -/
noncomputable def stagesM (k : ℕ) : Machine E (RS E) (RS E) :=
  Machine.seqM (fun _ => stageM C St Tm Sv) k

/-- The run: from `(x₀, o)`, `K` stages, then `x_K`, or `x₀` after an abort. -/
noncomputable def runM : Machine E (E × E) E :=
  Machine.andThen (Machine.pure init measurable_init)
    (Machine.andThen (stagesM C St Tm Sv C.K) (Machine.pure outOf measurable_outOf))

end Alg

end BcoDim.Count.Run
