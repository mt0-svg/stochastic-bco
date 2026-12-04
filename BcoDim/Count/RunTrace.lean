/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.RunDefs
public import BcoDim.Lib.Convex.Clip
public import BcoDim.Count.FamOf

@[expose] public section

/-!
# The trace of the run and the invariants of its reachable states

The run's records (RunDefs.lean) determine the sequences that Proposition 7.17 of the paper reads: `x_0 = x₀`,
`x_{j+1} = y_j - γ_a g_j`, `x_{j-1}`, `z_0 = x₀`, `z_{j+1} = z_j - a_{j+1} g_j` with `g_j = Π_S ĝ_j - T_j` the step of
the record `j` (`xOf`, `xmOf`, `zOf`, `rStep`). A record is the run's (`RecOK`) when its iterates are these, its centre
is `(A_j x_j + a_{j+1} z_j)/A_{j+1}`, its family is Gram and Schmidt on `(x₀, o, x_j, x_{j-1}, z_j)`, its tilt lies in
the span with norm at most `c_max` and its kept part off the span.

`Inv0` holds at the start of every stage: the records written are the run's, the iterates are the trace's at the
index, and an aborted run carries the abort's reason in its last record. `Inv1` holds after the tilt (the tilt in the
span, `‖ĉ‖ ≤ c_max`) and `Inv2` after the stage when it does not abort (`‖ĝ‖ ≤ a_max`). Each machine of a stage keeps
them for every answer (`inv1_setTilt`, `inv2_setGh`, `inv0_setGh`, `inv0_stepUpd`).
-/

open MeasureTheory
open scoped RealInnerProductSpace
open BcoDim.Lib

namespace BcoDim.Count.Run

section Trace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : CountParams)

/-- The step `g = Π_S ĝ - T` of a record. -/
noncomputable def rStep (r : Rec E) : E := fproj (re r) (rg r) - rT r

/-- The iterates read from a history from `x₀`: `x_0 = x₀`, `x_{j+1} = y_j - γ_a g_j`. -/
noncomputable def xOf (x0 : E) (h : ℕ → Rec E) : ℕ → E
  | 0 => x0
  | j + 1 => ry (h j) - C.γa • rStep (h j)

/-- The previous iterates: `x₀` at `0`, `x_j` at `j + 1`. -/
noncomputable def xmOf (x0 : E) (h : ℕ → Rec E) : ℕ → E
  | 0 => x0
  | j + 1 => xOf C x0 h j

/-- The mirror points: `z_0 = x₀`, `z_{j+1} = z_j - a_{j+1} g_j`. -/
noncomputable def zOf (x0 : E) (h : ℕ → Rec E) : ℕ → E
  | 0 => x0
  | j + 1 => zOf x0 h j - wa C.γa (j + 1) • rStep (h j)

/-- The centre of stage `k` at `x` and `z`. -/
noncomputable def cenAt (k : ℕ) (x z : E) : E :=
  (wA C.γa (k + 1))⁻¹ • (wA C.γa k • x + wa C.γa (k + 1) • z)

/-- The span's family at `x₀, o, x, x₋, z`. -/
noncomputable def famAt (x0 o x xm z : E) : Fam E :=
  gsAdd (gsAdd (gsAdd (gsAdd (gsAdd (fun _ => 0) 0 x0) 1 o) 2 x) 3 xm) 4 z

/-- The number of records written: the index, and the abort's record. -/
def nrec (s : RS E) : ℕ := sk s + if sdead s then 1 else 0

lemma xOf_congr {x0 : E} {h h' : ℕ → Rec E} {j : ℕ} (hh : ∀ i < j, h' i = h i) :
    xOf C x0 h' j = xOf C x0 h j := by
  cases j with
  | zero => rfl
  | succ j => simp only [xOf, hh j (Nat.lt_succ_self j)]

lemma xmOf_congr {x0 : E} {h h' : ℕ → Rec E} {j : ℕ} (hh : ∀ i < j, h' i = h i) :
    xmOf C x0 h' j = xmOf C x0 h j := by
  cases j with
  | zero => rfl
  | succ j => exact xOf_congr C fun i hi => hh i (Nat.lt_succ_of_lt hi)

lemma zOf_congr {x0 : E} {h h' : ℕ → Rec E} : ∀ {j : ℕ}, (∀ i < j, h' i = h i) →
    zOf C x0 h' j = zOf C x0 h j
  | 0, _ => rfl
  | j + 1, hh => by
    simp only [zOf, hh j (Nat.lt_succ_self j), zOf_congr fun i hi => hh i (Nat.lt_succ_of_lt hi)]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma putRec_of_lt {s : RS E} {r : Rec E} {i : ℕ} (hi : i < sk s) : putRec s r i = sh s i := by
  simp [putRec, Nat.ne_of_lt hi]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma putRec_self (s : RS E) (r : Rec E) : putRec s r (sk s) = r := by
  simp [putRec]

lemma famOf_eq (s : RS E) : famOf s = famAt (sx0 s) (so s) (sx s) (sxm s) (sz s) := rfl

lemma center_eq (s : RS E) : center C s = cenAt C (sk s) (sx s) (sz s) := rfl

end Trace

section Inv

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : CountParams)

/-- The record `j` of the history `h` is the run's. -/
structure RecOK (x0 o : E) (h : ℕ → Rec E) (j : ℕ) : Prop where
  x : rx (h j) = xOf C x0 h j
  xm : rxm (h j) = xmOf C x0 h j
  z : rz (h j) = zOf C x0 h j
  y : ry (h j) = cenAt C j (rx (h j)) (rz (h j))
  e : re (h j) = famAt x0 o (rx (h j)) (rxm (h j)) (rz (h j))
  c_mem : rc (h j) ∈ fspan (re (h j))
  c_le : ‖rc (h j)‖ ≤ C.cmax
  T_mem : rT (h j) ∈ (fspan (re (h j)))ᗮ

/-- The invariant at the start of a stage, for the run from `x₀` and the origin `o`. -/
structure Inv0 (x0 o : E) (s : RS E) : Prop where
  x0_eq : sx0 s = x0
  o_eq : so s = o
  k_le : sk s ≤ C.K
  dead_lt : sdead s = true → sk s < C.K
  recs : ∀ j < nrec s, RecOK C x0 o (sh s) j
  x_eq : sx s = xOf C x0 (sh s) (sk s)
  xm_eq : sxm s = xmOf C x0 (sh s) (sk s)
  z_eq : sz s = zOf C x0 (sh s) (sk s)
  abort : sdead s = true → C.amax < ‖rg (sh s (sk s))‖ ∨
    C.R0 * √C.Emax < ‖xOf C x0 (sh s) (sk s + 1) - xOf C x0 (sh s) (sk s)‖

/-- The invariant after the tilt: a live stage before `K`, the tilt in the span with norm at most `c_max`. -/
structure Inv1 (x0 o : E) (s : RS E) : Prop where
  inv0 : Inv0 C x0 o s
  alive : sdead s = false
  k_lt : sk s < C.K
  c_mem : sc s ∈ fspan (famOf s)
  c_le : ‖sc s‖ ≤ C.cmax

/-- The invariant after a stage that does not abort: `‖ĝ‖ ≤ a_max`. -/
structure Inv2 (x0 o : E) (s : RS E) : Prop where
  inv1 : Inv1 C x0 o s
  g_le : ‖sg s‖ ≤ C.amax

variable {C}

lemma inv0_init (x0 o : E) : Inv0 C x0 o (init (x0, o)) where
  x0_eq := rfl
  o_eq := rfl
  k_le := Nat.zero_le _
  dead_lt := fun h => absurd h (by simp [sdead, init])
  recs := fun j hj => absurd hj (by simp [nrec, sk, sdead, init])
  x_eq := rfl
  xm_eq := rfl
  z_eq := rfl
  abort := fun h => absurd h (by simp [sdead, init])

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma nrec_of_alive {s : RS E} (h : sdead s = false) : nrec s = sk s := by simp [nrec, h]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma nrec_of_dead {s : RS E} (h : sdead s = true) : nrec s = sk s + 1 := by simp [nrec, h]

/-- `Inv0` reads only the iterates, the history and the last block of a state. -/
lemma Inv0.of_parts {x0 o : E} {s s' : RS E} (hs : Inv0 C x0 o s) (h1 : s'.1 = s.1) (h2 : s'.2.1 = s.2.1)
    (h3 : s'.2.2.2 = s.2.2.2) : Inv0 C x0 o s' := by
  obtain ⟨a, b, c, d⟩ := s'
  obtain ⟨a', b', c', d'⟩ := s
  simp only at h1 h2 h3
  subst h1 h2 h3
  exact ⟨hs.x0_eq, hs.o_eq, hs.k_le, hs.dead_lt, hs.recs, hs.x_eq, hs.xm_eq, hs.z_eq, hs.abort⟩

/-- `Inv1` reads only the iterates, the history, the tilt and the last block of a state. -/
lemma Inv1.of_parts {x0 o : E} {s s' : RS E} (hs : Inv1 C x0 o s) (h1 : s'.1 = s.1) (h2 : s'.2.1 = s.2.1)
    (hc : sc s' = sc s) (h3 : s'.2.2.2 = s.2.2.2) : Inv1 C x0 o s' := by
  obtain ⟨a, b, c, d⟩ := s'
  obtain ⟨a', b', c', d'⟩ := s
  simp only at h1 h2 h3
  subst h1 h2 h3
  exact ⟨hs.inv0.of_parts rfl rfl rfl, hs.alive, hs.k_lt, hc ▸ hs.c_mem, hc ▸ hs.c_le⟩

/-- The tilt keeps the state but the scratch `ĉ`, which lands in the span with norm at most `c_max`. -/
lemma inv1_setTilt (hcl : 0 ≤ C.κf / C.lam ∧ 0 ≤ C.clip * C.η ∧ C.κf / C.lam * (C.clip * C.η) ≤ C.cmax)
    {x0 o : E} {s : RS E} (hs : Inv0 C x0 o s) (hal : sdead s = false) (hk : sk s < C.K) (a : E) :
    Inv1 C x0 o (setTilt C (s, a)) where
  inv0 := hs.of_parts rfl rfl rfl
  alive := hal
  k_lt := hk
  c_mem := by
    show (C.κf / C.lam) • clipBall (C.clip * C.η) (fproj (famOf s) a) ∈ fspan (famOf s)
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (fproj_mem _ _))
  c_le := by
    show ‖(C.κf / C.lam) • clipBall (C.clip * C.η) (fproj (famOf s) a)‖ ≤ C.cmax
    have h1 := (norm_clipBall_le_and_norm_sub_le E (C.clip * C.η) (fproj (famOf s) a) 0 hcl.2.1
      (by simpa using hcl.2.1)).1
    rw [norm_smul, Real.norm_of_nonneg hcl.1]
    exact (mul_le_mul_of_nonneg_left h1 hcl.1).trans hcl.2.2

/-- The stage's update without abort keeps the state but the scratch `ĝ`. -/
lemma inv2_setGh {x0 o : E} {s : RS E} (hs : Inv1 C x0 o s) {g : E} (hg : ‖g‖ ≤ C.amax) :
    Inv2 C x0 o (setGh C (s, g)) := by
  have he : setGh C (s, g) = (s.1, s.2.1, (sc s, g), s.2.2.2) := by simp [setGh, hg]
  rw [he]
  exact ⟨hs.of_parts rfl rfl rfl rfl, hg⟩

/-- A record of the run stays the run's when the history changes after it. -/
lemma RecOK.congr {x0 o : E} {h h' : ℕ → Rec E} {j : ℕ} (hr : RecOK C x0 o h j) (hh : ∀ i ≤ j, h' i = h i) :
    RecOK C x0 o h' j := by
  have hj := hh j le_rfl
  have hlt : ∀ i < j, h' i = h i := fun i hi => hh i hi.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hj, xOf_congr C hlt]; exact hr.x
  · rw [hj, xmOf_congr C hlt]; exact hr.xm
  · rw [hj, zOf_congr C hlt]; exact hr.z
  · rw [hj]; exact hr.y
  · rw [hj]; exact hr.e
  · rw [hj]; exact hr.c_mem
  · rw [hj]; exact hr.c_le
  · rw [hj]; exact hr.T_mem

/-- Writing the run's record of the stage under way keeps the records of a live state the run's. -/
lemma recs_putRec {x0 o : E} {s : RS E} (hs : Inv0 C x0 o s) (hal : sdead s = false) {r : Rec E}
    (hx : rx r = sx s) (hxm : rxm r = sxm s) (hz : rz r = sz s) (hy : ry r = center C s) (he : re r = famOf s)
    (hc : rc r ∈ fspan (re r)) (hcl : ‖rc r‖ ≤ C.cmax) (hT : rT r ∈ (fspan (re r))ᗮ) :
    ∀ j < sk s + 1, RecOK C x0 o (putRec s r) j := by
  have hold : ∀ i < sk s, putRec s r i = sh s i := fun i hi => putRec_of_lt hi
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · refine (hs.recs j (by rw [nrec_of_alive hal]; exact hlt)).congr fun i hi => hold i (lt_of_le_of_lt hi hlt)
  · have hself : putRec s r (sk s) = r := putRec_self s r
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hself, xOf_congr C hold, hx]; exact hs.x_eq
    · rw [hself, xmOf_congr C hold, hxm]; exact hs.xm_eq
    · rw [hself, zOf_congr C hold, hz]; exact hs.z_eq
    · rw [hself, hy, hx, hz]; rfl
    · rw [hself, he, hx, hxm, hz, famOf_eq, hs.x0_eq, hs.o_eq]
    · rw [hself]; exact hc
    · rw [hself]; exact hcl
    · rw [hself]; exact hT

/-- The stage's abort writes the record of the stage under way and raises the flag. -/
lemma inv0_setGh_abort {x0 o : E} {s : RS E} (hs : Inv1 C x0 o s) {g : E} (hg : C.amax < ‖g‖) :
    Inv0 C x0 o (setGh C (s, g)) ∧ sdead (setGh C (s, g)) = true := by
  set r : Rec E := (sx s, sxm s, sz s, center C s, famOf s, sc s, g, 0) with hr
  have he : setGh C (s, g) = abortRec s r := by simp [setGh, not_le.mpr hg, hr]
  rw [he]
  have h0 := hs.inv0
  have hold : ∀ i < sk s, putRec s r i = sh s i := fun i hi => putRec_of_lt hi
  refine ⟨⟨h0.x0_eq, h0.o_eq, h0.k_le, fun _ => hs.k_lt, ?_, ?_, ?_, ?_, fun _ => Or.inl ?_⟩, rfl⟩
  · show ∀ j < sk s + 1, RecOK C x0 o (putRec s r) j
    exact recs_putRec h0 hs.alive rfl rfl rfl rfl rfl hs.c_mem hs.c_le (Submodule.zero_mem _)
  · show sx s = xOf C x0 (putRec s r) (sk s)
    rw [xOf_congr C hold]; exact h0.x_eq
  · show sxm s = xmOf C x0 (putRec s r) (sk s)
    rw [xmOf_congr C hold]; exact h0.xm_eq
  · show sz s = zOf C x0 (putRec s r) (sk s)
    rw [zOf_congr C hold]; exact h0.z_eq
  · show C.amax < ‖rg (putRec s r (sk s))‖
    rw [putRec_self]; exact hg

/-- The solve's update keeps the invariant: the record of the stage is the run's, and either the iterates advance
along the trace or the step's abort is recorded. -/
lemma inv0_stepUpd [FiniteDimensional ℝ E] {x0 o : E} {s : RS E} (hs : Inv2 C x0 o s) (w : E) :
    Inv0 C x0 o (stepUpd C (s, w)) := by
  have h1 := hs.inv1
  have h0 := h1.inv0
  have hfam : OnFam (famOf s) := ((famOf_spec E).2 s).1
  have hT : stepT (s, w) ∈ (fspan (famOf s))ᗮ := sub_fproj_mem_orthogonal hfam w
  have hold : ∀ i < sk s, putRec s (recOf C (s, w)) i = sh s i := fun i hi => putRec_of_lt hi
  have hrecs := recs_putRec h0 h1.alive (r := recOf C (s, w)) rfl rfl rfl rfl rfl h1.c_mem h1.c_le hT
  have hxk : xOf C x0 (putRec s (recOf C (s, w))) (sk s + 1) = stepX C (s, w) := by
    show ry (putRec s (recOf C (s, w)) (sk s)) - C.γa • rStep (putRec s (recOf C (s, w)) (sk s)) = stepX C (s, w)
    rw [putRec_self]; rfl
  by_cases hst : ‖stepX C (s, w) - sx s‖ ≤ C.R0 * √C.Emax
  · have he : stepUpd C (s, w) = advance C (s, w) := by simp [stepUpd, hst]
    rw [he]
    refine ⟨h0.x0_eq, h0.o_eq, h1.k_lt, fun h => absurd h (by simp [sdead, advance]), ?_, ?_, ?_, ?_,
      fun h => absurd h (by simp [sdead, advance])⟩
    · show ∀ j < sk s + 1 + 0, RecOK C x0 o (putRec s (recOf C (s, w))) j
      simpa using hrecs
    · show stepX C (s, w) = xOf C x0 (putRec s (recOf C (s, w))) (sk s + 1)
      exact hxk.symm
    · show sx s = xOf C x0 (putRec s (recOf C (s, w))) (sk s)
      rw [xOf_congr C hold]; exact h0.x_eq
    · show sz s - wa C.γa (sk s + 1) • stepG (s, w) = zOf C x0 (putRec s (recOf C (s, w))) (sk s + 1)
      show _ = zOf C x0 (putRec s (recOf C (s, w))) (sk s) -
        wa C.γa (sk s + 1) • rStep (putRec s (recOf C (s, w)) (sk s))
      rw [zOf_congr C hold, putRec_self, ← h0.z_eq]; rfl
  · have he : stepUpd C (s, w) = abortRec s (recOf C (s, w)) := by simp [stepUpd, hst]
    rw [he]
    refine ⟨h0.x0_eq, h0.o_eq, h0.k_le, fun _ => h1.k_lt, ?_, ?_, ?_, ?_, fun _ => Or.inr ?_⟩
    · show ∀ j < sk s + 1, RecOK C x0 o (putRec s (recOf C (s, w))) j
      exact hrecs
    · show sx s = xOf C x0 (putRec s (recOf C (s, w))) (sk s)
      rw [xOf_congr C hold]; exact h0.x_eq
    · show sxm s = xmOf C x0 (putRec s (recOf C (s, w))) (sk s)
      rw [xmOf_congr C hold]; exact h0.xm_eq
    · show sz s = zOf C x0 (putRec s (recOf C (s, w))) (sk s)
      rw [zOf_congr C hold]; exact h0.z_eq
    · show C.R0 * √C.Emax < ‖xOf C x0 (putRec s (recOf C (s, w))) (sk s + 1) -
        xOf C x0 (putRec s (recOf C (s, w))) (sk s)‖
      rw [hxk, xOf_congr C hold, ← h0.x_eq]
      exact not_le.mp hst

end Inv

end BcoDim.Count.Run
