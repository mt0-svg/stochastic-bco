/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Cond
public import BcoDim.Lib.Bandit.N3.PotC
public import BcoDim.Lib.Convex.ClipErr

@[expose] public section

/-!
# The loop of the perspective run as a machine

The parameters of the loop and of its count (`PSParams`), and the loop of the perspective run built from two
machines: the stage `St` (from a scaled centre `y` to an estimate `a` of the force `-∇J(y)`) and the solve `Sv` (from
`(θ, (a, s))` to an estimate `v̂` of the exact perspective output at `a` with the held line `span(s)`, for the frame
parameter `θ` fixed before the loop: the anchor's frame and the reference value). The loop plays only through them.

A state (`PState Θ E`) holds the iterate `ξ`, the held vector `s`, the stage's output `a` of the stage under way, the
index `t`, the abort flag, the records of the stages done (`PRec`: `ξ_t`, `s_t`, `a_t`, `v̂_t`), which only the analysis
reads, and the parameter `θ`, which no update changes. With `A_t = c_A K² + t k`, `k = c_k K`, a stage (`stageM`), skipped once the loop has aborted or after
stage `N`:

1. the stage at the centre `y_t = (A_t ξ_t + k s_t)/A_{t+1}` (`cen`) returns `a_t`; abort if `‖a_t‖ > a_ab`
   (`setA`);
2. the solve at `(θ, (a_t, s_t))` returns `v̂_t`; abort if `‖v̂_t‖ > C_v`; else `ξ_{t+1} = y_t + v̂_t/2`,
   `s_{t+1} = Π_{K B}(s_t + k v̂_t)` (`stepUpd`).

An abort writes the record of the stage under way (with `v̂ = 0` after the stage's abort), raises the flag and keeps
`ξ_t`, `s_t` and `t`. `loopM` starts from `(θ, ξ₀)` with `s₀ = 0` (`initS`), runs `N` stages and returns `(ξ, abort flag)`
(`outS`): `ξ_N` without abort, the frozen iterate after one.

Junk values: `A_{t+1}⁻¹` reads `(c_A K² + (t + 1) c_k K)⁻¹`, positive under the count's hypotheses
(`PSParams.Valid`, BcoDim/PRun/Spec/Run.lean); the machine is defined for all parameters.
-/

open MeasureTheory
open scoped RealInnerProductSpace
open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.PRun

/-- The parameters of the loop (`K`, `c_A`, `c_k`, `N`, the two abort thresholds) and of its count: `C_run` and the
margin `x`; the frame's constants (`J(ū) ≤ J_ū`, `J(ξ₀) ≤ J_{ξ₀}`, `‖ξ₀ - ū‖ ≤ c_{ξ₀} K`); the stage's level `C_J`,
failure `p_st` and shares `b^S_F`, `b_U`; the perspective's sign constant `C`, its `b` and the lead `β_lead`; the
solve's share `c_s` and the size `v_max` of the exact output; the bills (`B₀ + B₁ J(y)` a stage, `B_sv` a solve). -/
structure PSParams where
  /-- The radius of the held ball (`K = ⌈D₁/R⌉`). -/
  K : ℝ
  /-- `A₀ = c_A K²`. -/
  cA : ℝ
  /-- `k = c_k K`. -/
  ck : ℝ
  /-- The number of stages. -/
  N : ℕ
  /-- The stage's abort threshold (`12`). -/
  aAb : ℝ
  /-- The solve's abort threshold (`30`). -/
  Cv : ℝ
  /-- `C_run K ≤ N ≤ C_run K + 1`. -/
  Crun : ℝ
  /-- The margin of the high probability bound. -/
  x : ℝ
  /-- A bound of the exact output for admissible inputs (`24.01`). -/
  vmax : ℝ
  /-- `J(ū) ≤ J_ū`. -/
  Jub : ℝ
  /-- `J(ξ₀) ≤ J_{ξ₀}`. -/
  Jxi0 : ℝ
  /-- `‖ξ₀ - ū‖ ≤ c_{ξ₀} K`. -/
  cxi0 : ℝ
  /-- The stage's centres are read at `J(y) ≤ C_J K²`. -/
  CJ : ℝ
  /-- The stage's failure probability. -/
  pst : ℝ
  /-- The stage's share on the set `S`. -/
  bSF : ℝ
  /-- The stage's share on the held line. -/
  bU : ℝ
  /-- The constant `C = 1 + C_P` of the sign bound. -/
  Csg : ℝ
  /-- The constant `b` of the perspective problem. -/
  bp : ℝ
  /-- The lead `β_lead`. -/
  blead : ℝ
  /-- The solve's share `c_s`. -/
  cs : ℝ
  /-- The stage's bill `B₀ + B₁ J(y)`. -/
  B0 : ℝ
  /-- The stage's bill `B₀ + B₁ J(y)`. -/
  B1 : ℝ
  /-- The solve's bill. -/
  Bsv : ℝ

namespace PSParams

/-- The increment `k = c_k K`. -/
noncomputable def kk (P : PSParams) : ℝ := P.ck * P.K

/-- The weight `A_t = c_A K² + t k`. -/
noncomputable def wA (P : PSParams) (t : ℕ) : ℝ := P.cA * P.K ^ 2 + t * P.kk

end PSParams

/-- The record of a stage: `ξ_t`, `s_t`, `a_t`, `v̂_t`. -/
abbrev PRec (E : Type) := E × E × E × E

/-- A state of the loop: `ξ`, `s`, the stage's output `a` of the stage under way, the index `t`, the abort flag, the
records, the frame parameter `θ` of the solve (fixed along the loop). -/
abbrev PState (Θ E : Type) := E × E × E × ℕ × Bool × (ℕ → PRec E) × Θ

section State

variable {Θ E : Type}

/-- The iterate `ξ`. -/
def sξ (s : PState Θ E) : E := s.1
/-- The held vector `s`. -/
def ss (s : PState Θ E) : E := s.2.1
/-- The stage's output of the stage under way. -/
def sa (s : PState Θ E) : E := s.2.2.1
/-- The index. -/
def sk (s : PState Θ E) : ℕ := s.2.2.2.1
/-- The abort flag. -/
def sdead (s : PState Θ E) : Bool := s.2.2.2.2.1
/-- The records. -/
def sh (s : PState Θ E) : ℕ → PRec E := s.2.2.2.2.2.1
/-- The frame parameter of the solve. -/
def sθ (s : PState Θ E) : Θ := s.2.2.2.2.2.2

/-- `ξ_t` of a record. -/
def rξ (r : PRec E) : E := r.1
/-- `s_t` of a record. -/
def rs (r : PRec E) : E := r.2.1
/-- `a_t` of a record. -/
def ra (r : PRec E) : E := r.2.2.1
/-- `v̂_t` of a record. -/
def rv (r : PRec E) : E := r.2.2.2

/-- The records with `r` in the slot of the index. -/
def putRec (s : PState Θ E) (r : PRec E) : ℕ → PRec E := fun j => if j = sk s then r else sh s j

/-- The abort: the record `r` of the stage under way written, the flag raised, `ξ`, `s` and the index kept. -/
def abortRec (s : PState Θ E) (r : PRec E) : PState Θ E := (sξ s, ss s, sa s, sk s, true, putRec s r, sθ s)

/-- The output: the iterate and the abort flag. -/
def outS (s : PState Θ E) : E × Bool := (sξ s, sdead s)

variable [MeasurableSpace Θ] [MeasurableSpace E]

@[fun_prop] lemma measurable_sξ : Measurable (sξ : PState Θ E → E) := by unfold sξ; fun_prop
@[fun_prop] lemma measurable_ss : Measurable (ss : PState Θ E → E) := by unfold ss; fun_prop
@[fun_prop] lemma measurable_sa : Measurable (sa : PState Θ E → E) := by unfold sa; fun_prop
@[fun_prop] lemma measurable_sk : Measurable (sk : PState Θ E → ℕ) := by unfold sk; fun_prop
@[fun_prop] lemma measurable_sdead : Measurable (sdead : PState Θ E → Bool) := by unfold sdead; fun_prop
@[fun_prop] lemma measurable_sh : Measurable (sh : PState Θ E → ℕ → PRec E) := by unfold sh; fun_prop
@[fun_prop] lemma measurable_sθ : Measurable (sθ : PState Θ E → Θ) := by unfold sθ; fun_prop

lemma measurableSet_dead : MeasurableSet {s : PState Θ E | sdead s = true} :=
  measurable_sdead (measurableSet_singleton true)

lemma measurable_putRec : Measurable fun q : PState Θ E × PRec E => putRec q.1 q.2 := by
  unfold putRec
  rw [measurable_pi_iff]
  intro j
  have hs : MeasurableSet {q : PState Θ E × PRec E | j = sk q.1} := by
    convert (measurable_sk.comp measurable_fst : Measurable fun q : PState Θ E × PRec E => sk q.1)
      (measurableSet_singleton j) using 1
    ext q
    simp [eq_comm]
  exact Measurable.ite hs measurable_snd ((measurable_pi_apply j).comp (measurable_sh.comp measurable_fst))

lemma measurable_abortRec : Measurable fun q : PState Θ E × PRec E => abortRec q.1 q.2 := by
  unfold abortRec
  refine (measurable_sξ.comp measurable_fst).prodMk ((measurable_ss.comp measurable_fst).prodMk
    ((measurable_sa.comp measurable_fst).prodMk ((measurable_sk.comp measurable_fst).prodMk
    (measurable_const.prodMk (measurable_putRec.prodMk (measurable_sθ.comp measurable_fst))))))

lemma measurable_outS : Measurable (outS : PState Θ E → E × Bool) :=
  measurable_sξ.prodMk measurable_sdead

end State

section Alg

variable {Θ E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P : PSParams)

/-- The centre `y = (A_t ξ + k s)/A_{t+1}` at the index `t`. -/
noncomputable def yAt (t : ℕ) (ξ s : E) : E := (P.wA (t + 1))⁻¹ • (P.wA t • ξ + P.kk • s)

/-- The centre of the stage under way. -/
noncomputable def cen (s : PState Θ E) : E := yAt P (sk s) (sξ s) (ss s)

/-- The stage's update: the output `a` kept, or the abort when `‖a‖ > a_ab`. -/
noncomputable def setA (p : PState Θ E × E) : PState Θ E :=
  if ‖p.2‖ ≤ P.aAb then (sξ p.1, ss p.1, p.2, sk p.1, sdead p.1, sh p.1, sθ p.1)
  else abortRec p.1 (sξ p.1, ss p.1, p.2, 0)

/-- The solve's input: the frame parameter, the stage's output and the held vector. -/
def solveIn (s : PState Θ E) : Θ × (E × E) := (sθ s, (sa s, ss s))

/-- The record of the stage under way with the solve's output `v̂`. -/
def recOf (p : PState Θ E × E) : PRec E := (sξ p.1, ss p.1, sa p.1, p.2)

/-- The step without abort: `ξ₊ = y + v̂/2`, `s₊ = Π_{K B}(s + k v̂)`, the record written, the index advanced. -/
noncomputable def advance (p : PState Θ E × E) : PState Θ E :=
  (cen P p.1 + (1 / 2 : ℝ) • p.2, clipBall P.K (ss p.1 + P.kk • p.2), sa p.1, sk p.1 + 1, false,
    putRec p.1 (recOf p), sθ p.1)

/-- The solve's update: the step, or the abort when `‖v̂‖ > C_v`. -/
noncomputable def stepUpd (p : PState Θ E × E) : PState Θ E :=
  if ‖p.2‖ ≤ P.Cv then advance P p else abortRec p.1 (recOf p)

/-- The start from `(θ, ξ₀)`: `ξ₀`, `s₀ = 0`, no record, index `0`, the parameter `θ`. -/
def initS (q : Θ × E) : PState Θ E := (q.2, 0, 0, 0, false, fun _ => 0, q.1)

variable [MeasurableSpace Θ] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

omit [MeasurableSpace Θ] in
lemma measurable_yAt : Measurable fun q : ℕ × E × E => yAt P q.1 q.2.1 q.2.2 := by
  unfold yAt
  have h1 : Measurable fun q : ℕ × E × E => P.wA (q.1 + 1) :=
    (measurable_from_nat (f := fun t => P.wA (t + 1))).comp measurable_fst
  have h2 : Measurable fun q : ℕ × E × E => P.wA q.1 := (measurable_from_nat (f := P.wA)).comp measurable_fst
  exact h1.inv.smul ((h2.smul (measurable_fst.comp measurable_snd)).add
    ((measurable_snd.comp measurable_snd).const_smul _))

lemma measurable_cen : Measurable (cen P : PState Θ E → E) := by
  have h : Measurable fun s : PState Θ E => ((sk s, sξ s, ss s) : ℕ × E × E) :=
    measurable_sk.prodMk (measurable_sξ.prodMk measurable_ss)
  have h2 := (measurable_yAt (E := E) P).comp h
  unfold cen
  exact h2

omit [InnerProductSpace ℝ E] in
lemma measurable_setA : Measurable (setA P : PState Θ E × E → PState Θ E) := by
  unfold setA
  have hrec : Measurable fun p : PState Θ E × E => ((sξ p.1, ss p.1, p.2, (0 : E)) : PRec E) :=
    (measurable_sξ.comp measurable_fst).prodMk ((measurable_ss.comp measurable_fst).prodMk
      (measurable_snd.prodMk measurable_const))
  refine Measurable.ite (measurableSet_le measurable_snd.norm measurable_const) ?_
    (measurable_abortRec.comp (measurable_fst.prodMk hrec))
  exact (measurable_sξ.comp measurable_fst).prodMk ((measurable_ss.comp measurable_fst).prodMk
    (measurable_snd.prodMk ((measurable_sk.comp measurable_fst).prodMk
    ((measurable_sdead.comp measurable_fst).prodMk ((measurable_sh.comp measurable_fst).prodMk
    (measurable_sθ.comp measurable_fst))))))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma measurable_solveIn : Measurable (solveIn : PState Θ E → Θ × (E × E)) :=
  measurable_sθ.prodMk (measurable_sa.prodMk measurable_ss)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma measurable_recOf : Measurable (recOf : PState Θ E × E → PRec E) :=
  (measurable_sξ.comp measurable_fst).prodMk ((measurable_ss.comp measurable_fst).prodMk
    ((measurable_sa.comp measurable_fst).prodMk measurable_snd))

lemma measurable_advance : Measurable (advance P : PState Θ E × E → PState Θ E) := by
  unfold advance
  have hcl : Measurable fun p : PState Θ E × E => clipBall P.K (ss p.1 + P.kk • p.2) :=
    (measurable_clipBall E P.K).comp ((measurable_ss.comp measurable_fst).add (measurable_snd.const_smul _))
  exact (((measurable_cen P).comp measurable_fst).add (measurable_snd.const_smul _)).prodMk (hcl.prodMk
    ((measurable_sa.comp measurable_fst).prodMk (((measurable_sk.comp measurable_fst).add_const 1).prodMk
    (measurable_const.prodMk ((measurable_putRec.comp (measurable_fst.prodMk measurable_recOf)).prodMk
    (measurable_sθ.comp measurable_fst))))))

lemma measurable_stepUpd : Measurable (stepUpd P : PState Θ E × E → PState Θ E) := by
  unfold stepUpd
  exact Measurable.ite (measurableSet_le measurable_snd.norm measurable_const) (measurable_advance P)
    (measurable_abortRec.comp (measurable_fst.prodMk measurable_recOf))

omit [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma measurable_initS : Measurable (initS : Θ × E → PState Θ E) := by
  unfold initS
  exact measurable_snd.prodMk (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
    (measurable_const.prodMk (measurable_const.prodMk measurable_fst)))))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma measurableSet_skip : MeasurableSet {s : PState Θ E | sdead s = true ∨ P.N ≤ sk s} :=
  measurableSet_dead.union (measurable_sk (measurableSet_Ici (a := P.N)))

/-! ### The machines -/

variable {X : Type} [MeasurableSpace X] [Inhabited X] (St : Machine X E E) (Sv : Machine X (Θ × (E × E)) E)

/-- The stage's call and update. -/
noncomputable def stageQ : Machine X (PState Θ E) (PState Θ E) :=
  Machine.queryStep St (measurable_cen P) (measurable_setA P)

/-- The solve's call and the step, skipped after the stage's abort. -/
noncomputable def solveQ : Machine X (PState Θ E) (PState Θ E) :=
  BcoDim.Count.condM (Machine.pure id measurable_id)
    (Machine.queryStep Sv measurable_solveIn (measurable_stepUpd P)) measurableSet_dead

/-- A live stage: the stage, the solve and the step. -/
noncomputable def liveM : Machine X (PState Θ E) (PState Θ E) :=
  Machine.andThen (stageQ P St) (solveQ P Sv)

/-- A stage, skipped once the loop has aborted or after stage `N`. -/
noncomputable def stageM : Machine X (PState Θ E) (PState Θ E) :=
  BcoDim.Count.condM (Machine.pure id measurable_id) (liveM P St Sv) (measurableSet_skip P)

/-- The `j` first stages of the loop, from a state. -/
noncomputable def stagesM (j : ℕ) : Machine X (PState Θ E) (PState Θ E) :=
  Machine.seqM (fun _ => stageM P St Sv) j

/-- The loop: from `(θ, ξ₀)`, `N` stages, then the iterate and the abort flag. -/
noncomputable def loopM : Machine X (Θ × E) (E × Bool) :=
  Machine.andThen (Machine.pure initS measurable_initS)
    (Machine.andThen (stagesM P St Sv P.N) (Machine.pure outS measurable_outS))

end Alg

end BcoDim.PRun
