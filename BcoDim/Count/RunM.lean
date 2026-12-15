/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Pot
public import BcoDim.Count.OnFam
public import BcoDim.Count.Peel
public import BcoDim.Count.Weights
public import BcoDim.Count.Defs

@[expose] public section

/-!
# The run of Algorithm "The accelerated learner" of version 1.2 of the paper as a machine

The run of Algorithm "The accelerated learner" of version 1.2 of the paper, with a threshold oracle, as a machine, built from a stage `St` (a
machine from a centre to a point `x̄`) and an oracle `O` (a machine from a direction to a flag and a point).
It plays only through `St` and `O`.

The state of the run (`RunSt`) holds `x_k`, `x_{k-1}`, `z_k`, the sum `Σ_{j ≤ k} |g_j|²` (read by the analysis only),
the span `S_{k+1}` as an orthogonal family of unit or zero vectors in `K + 2` slots (OnFam.lean), the index `k`, the
oracle calls so far and the abort flag. A stage (`stageM`), skipped once the run has aborted or after stage `K`:

1. the centre `y = (A_k x_k + a_{k+1} z_k)/A_{k+1}` (`center`) and a run of `St` at `y`, `ĝ = -x̄/γ`; abort if
   `|x̄| > 12 R` (`peelInit`);
2. the peel of `θ = -Π_V ĝ`, `V = S^⊥`, in `N_tot + 1` slots (`slotM`): its point is the projection of `θ` on the
   polyhedron `{x : ⟪x, q_i⟫ ≤ τ₀}` of the normals listed so far (`peelPoint`); a slot stops the peel if
   `D |x| ≤ τ₀/8`, aborts if the run has made `N_tot` calls, else calls `O` along the point and lists `Π_V p` if the
   flag is up, stops the peel if not (`callUpd`);
3. the step (`finish`): `ξ` the last point, `g = ĝ + ξ`, `x_{k+1} = y - γa g`, `z_{k+1} = z_k - a_{k+1} g`,
   `v = Π_V ĝ + ξ` added to the span by one step of Gram and Schmidt in the slot `k + 2`; abort if
   `|x_{k+1} - x_k| > 3√2 R`, keeping the state.

`runM` is `K` stages from `initRun x₀`, whose span holds `x₀` and the direction `w₀`.
-/

open MeasureTheory RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Count

open BcoDim

section State

/-- The continuous part of a state of the run: `x_k`, `x_{k-1}`, `z_k`, `Σ_{j ≤ k} |g_j|²`, the span family. -/
abbrev RunC (E : Type) (m : ℕ) := E × E × E × ℝ × (Fin m → E)

/-- A state of the run: the continuous part, then `k`, the oracle calls, the abort flag. -/
abbrev RunSt (E : Type) (m : ℕ) := RunC E m × (ℕ × ℕ × Bool)

/-- The continuous part of a state of the peel: that of the run, the centre `y`, the estimate `ĝ`, the normals. -/
abbrev PeelC (E : Type) (m N : ℕ) := RunC E m × E × E × (Fin N → E)

/-- A state of the peel: the continuous part, the discrete part of the run, the listed count `j`, the stop flag. -/
abbrev PeelSt (E : Type) (m N : ℕ) := PeelC E m N × ((ℕ × ℕ × Bool) × ℕ × Bool)

variable {E : Type} {m N : ℕ}

def rx (r : RunSt E m) : E := r.1.1
def rxm (r : RunSt E m) : E := r.1.2.1
def rz (r : RunSt E m) : E := r.1.2.2.1
def rs (r : RunSt E m) : ℝ := r.1.2.2.2.1
def re (r : RunSt E m) : Fin m → E := r.1.2.2.2.2
def rk (r : RunSt E m) : ℕ := r.2.1
def rcalls (r : RunSt E m) : ℕ := r.2.2.1
def rdead (r : RunSt E m) : Bool := r.2.2.2

/-- The run part of a peel state. -/
def pr (p : PeelSt E m N) : RunSt E m := (p.1.1, p.2.1)
def py (p : PeelSt E m N) : E := p.1.2.1
def pgh (p : PeelSt E m N) : E := p.1.2.2.1
def pq (p : PeelSt E m N) : Fin N → E := p.1.2.2.2
def pj (p : PeelSt E m N) : ℕ := p.2.2.1
def pdone (p : PeelSt E m N) : Bool := p.2.2.2

variable [MeasurableSpace E]

@[fun_prop] lemma measurable_rx : Measurable (rx : RunSt E m → E) := measurable_fst.comp measurable_fst
@[fun_prop] lemma measurable_rxm : Measurable (rxm : RunSt E m → E) :=
  measurable_fst.comp (measurable_snd.comp measurable_fst)
@[fun_prop] lemma measurable_rz : Measurable (rz : RunSt E m → E) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
@[fun_prop] lemma measurable_rs : Measurable (rs : RunSt E m → ℝ) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
@[fun_prop] lemma measurable_re : Measurable (re : RunSt E m → Fin m → E) :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
@[fun_prop] lemma measurable_rk : Measurable (rk : RunSt E m → ℕ) := measurable_fst.comp measurable_snd
@[fun_prop] lemma measurable_rcalls : Measurable (rcalls : RunSt E m → ℕ) :=
  measurable_fst.comp (measurable_snd.comp measurable_snd)
@[fun_prop] lemma measurable_rdead : Measurable (rdead : RunSt E m → Bool) :=
  measurable_snd.comp (measurable_snd.comp measurable_snd)
@[fun_prop] lemma measurable_pr : Measurable (pr : PeelSt E m N → RunSt E m) :=
  (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
@[fun_prop] lemma measurable_py : Measurable (py : PeelSt E m N → E) :=
  measurable_fst.comp (measurable_snd.comp measurable_fst)
@[fun_prop] lemma measurable_pgh : Measurable (pgh : PeelSt E m N → E) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
@[fun_prop] lemma measurable_pq : Measurable (pq : PeelSt E m N → Fin N → E) :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
@[fun_prop] lemma measurable_pj : Measurable (pj : PeelSt E m N → ℕ) :=
  measurable_fst.comp (measurable_snd.comp measurable_snd)
@[fun_prop] lemma measurable_pdone : Measurable (pdone : PeelSt E m N → Bool) :=
  measurable_snd.comp (measurable_snd.comp measurable_snd)

end State

section Alg

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {m N : ℕ}

/-- `w - Π_S w`, the part of `w` off the span `S` of the family `e`. -/
noncomputable def perp (e : Fin m → E) (w : E) : E := w - fproj e w

/-- The family `e` with `nrm (v - Π_S v)` in the slot `n` (when `n < m`). -/
noncomputable def gsAddN (e : Fin m → E) (n : ℕ) (v : E) : Fin m → E :=
  fun i => if (i : ℕ) = n then nrm (perp e v) else e i

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma gsAddN_eq (e : Fin m → E) {n : ℕ} (hn : n < m) (v : E) : gsAddN e n v = gsAdd e ⟨n, hn⟩ v := by
  funext i
  simp only [gsAddN, gsAdd, perp, Function.update_apply, Fin.ext_iff]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma continuous_perp : Continuous fun p : (Fin m → E) × E => perp p.1 p.2 :=
  continuous_snd.sub continuous_fproj

variable (P : OctParams)

/-- The centre `y = (A_k x_k + a_{k+1} z_k)/A_{k+1}`. -/
noncomputable def center (r : RunSt E m) : E :=
  (wA P.γa (rk r + 1))⁻¹ • (wA P.γa (rk r) • rx r + wa P.γa (rk r + 1) • rz r)

/-- `θ = -Π_V ĝ`. -/
noncomputable def theta (p : PeelSt E m N) : E := -perp (re (pr p)) (pgh p)

/-- The point of the peel: the projection of `θ` on the polyhedron of the listed normals. -/
noncomputable def peelPoint (p : PeelSt E m N) : E := cproj (polyh (pq p) P.τ0) (theta p)

/-- The peel at the start: the stage at the centre returned `x̄`; abort if `|x̄| > 12 R`. -/
noncomputable def peelInit (a : RunSt E m × E) : PeelSt E m N :=
  ((a.1.1, center P a.1, -(P.γ⁻¹ • a.2), fun _ => 0),
    ((rk a.1, rcalls a.1, decide (rdead a.1 = true ∨ 12 * P.R < ‖a.2‖)), 0, false))

/-- The peel stops. -/
def setDone (p : PeelSt E m N) : PeelSt E m N := (p.1, (p.2.1, p.2.2.1, true))

/-- The run aborts. -/
def setDead (p : PeelSt E m N) : PeelSt E m N := (p.1, ((p.2.1.1, p.2.1.2.1, true), p.2.2))

/-- After a call of the oracle: list `Π_V p` if the flag is up, else stop the peel. -/
noncomputable def callUpd (a : PeelSt E m N × (Bool × E)) : PeelSt E m N :=
  if a.2.1 = true then
    ((a.1.1.1, py a.1, pgh a.1, fun i => if pj a.1 = (i : ℕ) then perp (re (pr a.1)) a.2.2 else pq a.1 i),
      ((rk (pr a.1), rcalls (pr a.1) + 1, rdead (pr a.1)), pj a.1 + 1, pdone a.1))
  else (a.1.1, ((rk (pr a.1), rcalls (pr a.1) + 1, rdead (pr a.1)), pj a.1, true))

/-- The step after the peel, `g = ĝ + ξ`. -/
noncomputable def stepG (p : PeelSt E m N) : E := pgh p + peelPoint P p

/-- The kept part `v = Π_V ĝ + ξ`. -/
noncomputable def stepV (p : PeelSt E m N) : E := perp (re (pr p)) (pgh p) + peelPoint P p

/-- The state after a successful step. -/
noncomputable def stepNext (p : PeelSt E m N) : RunSt E m :=
  ((py p - P.γa • stepG P p, rx (pr p), rz (pr p) - wa P.γa (rk (pr p) + 1) • stepG P p,
      rs (pr p) + ‖stepG P p‖ ^ 2, gsAddN (re (pr p)) (rk (pr p) + 2) (stepV P p)),
    (rk (pr p) + 1, rcalls (pr p), false))

/-- The step, with its abort: an aborted peel is passed on; a step longer than `3√2 R` aborts. -/
noncomputable def finish (p : PeelSt E m N) : RunSt E m :=
  if rdead (pr p) = true then pr p
  else if 3 * Real.sqrt 2 * P.R < ‖rx (stepNext P p) - rx (pr p)‖ then (p.1.1, (rk (pr p), rcalls (pr p), true))
  else stepNext P p

/-- The span at the start: `x₀` in the slot `0`, then `w₀` in the slot `1`. -/
noncomputable def span0 (x0 w0 : E) : Fin m → E := gsAddN (gsAddN (fun _ => 0) 0 x0) 1 w0

/-- The state at the start. -/
noncomputable def initRun (w0 x0 : E) : RunSt E m := ((x0, x0, x0, 0, span0 x0 w0), (0, 0, false))

/-! ### Measurability -/

lemma measurable_center : Measurable (center P : RunSt E m → E) := by
  unfold center
  have h1 : Measurable fun r : RunSt E m => wA P.γa (rk r + 1) :=
    (measurable_from_nat (f := wA P.γa)).comp (measurable_rk.add_const 1)
  have h2 : Measurable fun r : RunSt E m => wA P.γa (rk r) := (measurable_from_nat (f := wA P.γa)).comp measurable_rk
  have h3 : Measurable fun r : RunSt E m => wa P.γa (rk r + 1) :=
    (measurable_from_nat (f := wa P.γa)).comp (measurable_rk.add_const 1)
  exact h1.inv.smul ((h2.smul measurable_rx).add (h3.smul measurable_rz))

omit [MeasurableSpace E] [BorelSpace E] in
lemma continuous_peelPoint_c (hτ : 0 < P.τ0) :
    Continuous fun c : PeelC E m N => cproj (polyh c.2.2.2 P.τ0) (-perp c.1.2.2.2.2 c.2.2.1) := by
  have hf : Continuous fun c : PeelC E m N => (c.2.2.2, -perp c.1.2.2.2.2 c.2.2.1) := by
    refine (continuous_snd.comp (continuous_snd.comp continuous_snd)).prodMk ?_
    exact ((continuous_perp (E := E) (m := m)).comp ((continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp continuous_fst)))).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_snd)))).neg
  exact (continuous_cproj_polyh (E := E) (N := N) hτ).comp hf

lemma measurable_peelPoint (hτ : 0 < P.τ0) : Measurable (peelPoint P : PeelSt E m N → E) :=
  (continuous_peelPoint_c P hτ).measurable.comp measurable_fst

lemma measurable_perp : Measurable fun p : (Fin m → E) × E => perp p.1 p.2 := continuous_perp.measurable

lemma measurable_gsAddN (n : ℕ) : Measurable fun p : (Fin m → E) × E => gsAddN p.1 n p.2 := by
  rw [measurable_pi_iff]
  intro i
  simp only [gsAddN]
  by_cases hi : (i : ℕ) = n
  · simp only [hi, ↓reduceIte]
    exact measurable_nrm.comp measurable_perp
  · simp only [hi, ↓reduceIte]
    exact (measurable_pi_apply i).comp measurable_fst

lemma measurable_peelInit : Measurable (peelInit (N := N) P : RunSt E m × E → PeelSt E m N) := by
  unfold peelInit
  refine Measurable.prodMk ?_ ?_
  · refine (measurable_fst.comp measurable_fst).prodMk ?_
    refine ((measurable_center P).comp measurable_fst).prodMk ?_
    exact (measurable_snd.const_smul _).neg.prodMk measurable_const
  · refine Measurable.prodMk ?_ measurable_const
    refine (measurable_rk.comp measurable_fst).prodMk ((measurable_rcalls.comp measurable_fst).prodMk ?_)
    refine measurable_to_bool ?_
    have : (fun a : RunSt E m × E => decide (rdead a.1 = true ∨ 12 * P.R < ‖a.2‖)) ⁻¹' {true} =
        (fun a : RunSt E m × E => rdead a.1) ⁻¹' {true} ∪ {a | 12 * P.R < ‖a.2‖} := by
      ext a; simp
    rw [this]
    exact ((measurable_rdead.comp measurable_fst) (measurableSet_singleton true)).union
      (measurableSet_lt measurable_const (measurable_norm.comp measurable_snd))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma measurable_setDone : Measurable (setDone : PeelSt E m N → PeelSt E m N) := by
  unfold setDone; fun_prop

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma measurable_setDead : Measurable (setDead : PeelSt E m N → PeelSt E m N) := by
  unfold setDead; fun_prop

lemma measurable_callUpd : Measurable (callUpd : PeelSt E m N × (Bool × E) → PeelSt E m N) := by
  unfold callUpd
  have hb : MeasurableSet {a : PeelSt E m N × (Bool × E) | a.2.1 = true} :=
    (measurable_fst.comp measurable_snd) (measurableSet_singleton true)
  refine Measurable.ite hb ?_ ?_
  · refine Measurable.prodMk ?_ ?_
    · refine (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk ?_
      refine (measurable_py.comp measurable_fst).prodMk ((measurable_pgh.comp measurable_fst).prodMk ?_)
      rw [measurable_pi_iff]
      intro i
      refine Measurable.ite ?_ ?_ ?_
      · exact (measurable_pj.comp measurable_fst) (measurableSet_singleton (i : ℕ))
      · exact measurable_perp.comp ((measurable_re.comp (measurable_pr.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_snd))
      · exact (measurable_pi_apply i).comp (measurable_pq.comp measurable_fst)
    · exact (measurable_of_countable (fun d : (ℕ × ℕ × Bool) × ℕ × Bool =>
        ((d.1.1, d.1.2.1 + 1, d.1.2.2), d.2.1 + 1, d.2.2))).comp (measurable_snd.comp measurable_fst)
  · exact (measurable_fst.comp measurable_fst).prodMk
      ((measurable_of_countable (fun d : (ℕ × ℕ × Bool) × ℕ × Bool =>
        ((d.1.1, d.1.2.1 + 1, d.1.2.2), d.2.1, true))).comp (measurable_snd.comp measurable_fst))

lemma measurable_stepNext (hτ : 0 < P.τ0) : Measurable (stepNext P : PeelSt E m N → RunSt E m) := by
  have hξ := measurable_peelPoint (E := E) (N := N) (m := m) P hτ
  have hg : Measurable (stepG P : PeelSt E m N → E) := measurable_pgh.add hξ
  have hv : Measurable (stepV P : PeelSt E m N → E) :=
    (measurable_perp.comp ((measurable_re.comp measurable_pr).prodMk measurable_pgh)).add hξ
  have hk : Measurable fun p : PeelSt E m N => rk (pr p) := measurable_rk.comp measurable_pr
  unfold stepNext
  refine Measurable.prodMk ?_ ?_
  · refine (measurable_py.sub (hg.const_smul _)).prodMk ?_
    refine (measurable_rx.comp measurable_pr).prodMk ?_
    refine ((measurable_rz.comp measurable_pr).sub
      (((measurable_from_nat (f := wa P.γa)).comp (hk.add_const 1)).smul hg)).prodMk ?_
    refine ((measurable_rs.comp measurable_pr).add (hg.norm.pow_const 2)).prodMk ?_
    -- the slot depends on the discrete part
    have hG : Measurable fun q : ℕ × ((Fin m → E) × E) => gsAddN q.2.1 q.1 q.2.2 :=
      measurable_from_prod_countable_right fun n => measurable_gsAddN n
    exact hG.comp ((hk.add_const 2).prodMk ((measurable_re.comp measurable_pr).prodMk hv))
  · exact (hk.add_const 1).prodMk ((measurable_rcalls.comp measurable_pr).prodMk measurable_const)

lemma measurable_finish (hτ : 0 < P.τ0) : Measurable (finish P : PeelSt E m N → RunSt E m) := by
  unfold finish
  refine Measurable.ite ((measurable_rdead.comp measurable_pr) (measurableSet_singleton true)) measurable_pr ?_
  refine Measurable.ite ?_ ?_ (measurable_stepNext P hτ)
  · exact measurableSet_lt measurable_const
      (((measurable_rx.comp (measurable_stepNext P hτ)).sub (measurable_rx.comp measurable_pr)).norm)
  · exact (measurable_fst.comp measurable_fst).prodMk ((measurable_rk.comp measurable_pr).prodMk
      ((measurable_rcalls.comp measurable_pr).prodMk measurable_const))

/-! ### The machines -/

/-- A zero point, for the machines that halt at once. -/
@[reducible] def inhabE : Inhabited E := ⟨0⟩

attribute [local instance] inhabE

variable (St : Machine E E E) (O : Machine E E (Bool × E)) (hτ : 0 < P.τ0)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma measurableSet_deadOrDone :
    MeasurableSet {p : PeelSt E m N | rdead (pr p) = true ∨ pdone p = true} :=
  ((measurable_rdead.comp measurable_pr) (measurableSet_singleton true)).union
    (measurable_pdone (measurableSet_singleton true))

lemma measurableSet_small (hτ : 0 < P.τ0) : MeasurableSet {p : PeelSt E m N | P.D * ‖peelPoint P p‖ ≤ P.τ0 / 8} :=
  measurableSet_le ((measurable_peelPoint P hτ).norm.const_mul _) measurable_const

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma measurableSet_cap : MeasurableSet {p : PeelSt E m N | P.Ntot ≤ rcalls (pr p)} :=
  (measurable_rcalls.comp measurable_pr) (measurableSet_Ici (a := P.Ntot))

/-- A call of the oracle along the point of the peel, then the update. -/
noncomputable def callM : Machine E (PeelSt E m N) (PeelSt E m N) :=
  Machine.bind (O.comap (peelPoint P) (measurable_peelPoint P hτ)) (Machine.pure callUpd measurable_callUpd)

/-- One slot of the peel. -/
noncomputable def slotM : Machine E (PeelSt E m N) (PeelSt E m N) :=
  condM (Machine.pure id measurable_id)
    (condM (Machine.pure setDone measurable_setDone)
      (condM (Machine.pure setDead measurable_setDead) (callM P O hτ) (measurableSet_cap P))
      (measurableSet_small P hτ))
    measurableSet_deadOrDone

/-- A live stage: the stage at the centre, the peel in `N` slots, the step. -/
noncomputable def liveStage : Machine E (RunSt E m) (RunSt E m) :=
  Machine.bind (St.comap (center P) (measurable_center P))
    (Machine.andThen ((iterM (slotM (N := N) P O hτ) N).comap (peelInit P) (measurable_peelInit P))
      (Machine.pure (finish P) (measurable_finish P hτ)))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma measurableSet_skip : MeasurableSet {r : RunSt E m | rdead r = true ∨ P.K ≤ rk r} :=
  (measurable_rdead (measurableSet_singleton true)).union (measurable_rk (measurableSet_Ici (a := P.K)))

/-- A stage, skipped once the run has aborted or after stage `K`. -/
noncomputable def stageM : Machine E (RunSt E m) (RunSt E m) :=
  condM (Machine.pure id measurable_id) (liveStage (N := N) P St O hτ) (measurableSet_skip P)

/-- The `K` stages of the run, from a state. -/
noncomputable def runM : Machine E (RunSt E (P.K + 2)) (RunSt E (P.K + 2)) :=
  iterM (stageM (N := P.Ntot + 1) P St O hτ) P.K

end Alg

end BcoDim.Count
