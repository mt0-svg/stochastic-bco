/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Bill.Path

/-!
# The run's states that the bill reads: the step bound, the sign terms and their sum

`StepOK`: every step of the trace before the stage's index is at most `R₀ E_max^{1/2}`, the step's abort radius; with
`Inv0` of RunTrace.lean it holds at every state of the run, since a step that does not abort passes the test
(`stepOK_stepUpd`), and it puts the centre of every live stage within `K R₀ E_max^{1/2}` of `x₀`
(`norm_center_sub_x0_le`). The sign term of Lemma 8.2 of the paper at a stage (`zSign`), read from a record
(`zRec`) or from the state before the solve (`zPre`); the sum of their positive parts over the records before `k`
(`zSum`), which a stage that does not abort raises by the positive part of its own (`zSum_stepUpd_advance`).
-/

public section

open MeasureTheory Finset
open scoped RealInnerProductSpace
open BcoDim.Lib

namespace BcoDim.Count.Run

section Defs

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (C : CountParams) (grad : E → E) (M : E → ℝ) (o : E)

/-- The sign term of Lemma 8.2 of the paper at the family `v`, the tilt `c`, the centre `y` and the stage's
estimate `ĝ`:
`⟪θ* - x*, x*⟫` with `θ* = -Π_{S^⊥} ∇Φ(y)` and `x*` the kept point at `θ' = -Π_{S^⊥} ĝ`. -/
@[expose] noncomputable def zSign (v : Fam E) (c y gh : E) : ℝ :=
  ⟪-(fspan v)ᗮ.starProjection (grad y) - keptPoint C M o (fspan v) (-(fspan v)ᗮ.starProjection gh) c,
    keptPoint C M o (fspan v) (-(fspan v)ᗮ.starProjection gh) c⟫

/-- The sign term of a record. -/
@[expose] noncomputable def zRec (r : Rec E) : ℝ := zSign C grad M o (re r) (rc r) (ry r) (rg r)

/-- The sign term of the stage under way, before the solve. -/
@[expose] noncomputable def zPre (t : RS E) : ℝ := zSign C grad M o (famOf t) (sc t) (center C t) (sg t)

/-- The sum of the positive parts of the sign terms of the records before `k`. -/
@[expose] noncomputable def zSum (h : ℕ → Rec E) (k : ℕ) : ℝ := ∑ j ∈ range k, max (zRec C grad M o (h j)) 0

/-- Every step of the trace before the stage's index is at most `R₀ E_max^{1/2}`. -/
@[expose] def StepOK (x0 : E) (s : RS E) : Prop :=
  ∀ j < sk s, ‖xOf C x0 (sh s) (j + 1) - xOf C x0 (sh s) j‖ ≤ C.R0 * √C.Emax

end Defs

section Lemmas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {C : CountParams} {grad : E → E} {M : E → ℝ} {o : E}

lemma zRec_recOf [FiniteDimensional ℝ E] (t : RS E) (w : E) : zRec C grad M o (recOf C (t, w)) = zPre C grad M o t := rfl

/-- The sum of the sign terms after a stage that does not abort. -/
lemma zSum_putRec [FiniteDimensional ℝ E] (t : RS E) (r : Rec E) :
    zSum C grad M o (putRec t r) (sk t + 1) = zSum C grad M o (sh t) (sk t) + max (zRec C grad M o r) 0 := by
  unfold zSum
  rw [sum_range_succ, putRec_self]
  congr 1
  exact sum_congr rfl fun i hi => by rw [putRec_of_lt (mem_range.1 hi)]

/-- `StepOK` reads only the history and the index. -/
lemma StepOK.of_parts {x0 : E} {s s' : RS E} (hs : StepOK C x0 s) (h2 : sh s' = sh s) (hk : sk s' = sk s) :
    StepOK C x0 s' := by
  intro j hj
  rw [h2]
  exact hs j (hk ▸ hj)

lemma stepOK_setTilt {x0 : E} {s : RS E} (hs : StepOK C x0 s) (a : E) : StepOK C x0 (setTilt C (s, a)) :=
  hs.of_parts rfl rfl

lemma stepOK_setGh {x0 : E} {s : RS E} (hs : StepOK C x0 s) (g : E) : StepOK C x0 (setGh C (s, g)) := by
  by_cases hg : ‖g‖ ≤ C.amax
  · exact hs.of_parts (by simp [setGh, hg, sh]) (by simp [setGh, hg, sk])
  · have he : setGh C (s, g) = abortRec s (sx s, sxm s, sz s, center C s, famOf s, sc s, g, 0) := by
      simp [setGh, hg]
    rw [he]
    intro j hj
    change j < sk s at hj
    change ‖xOf C x0 (putRec s _) (j + 1) - xOf C x0 (putRec s _) j‖ ≤ _
    rw [xOf_congr C fun i hi => putRec_of_lt (by omega), xOf_congr C fun i hi => putRec_of_lt (by omega)]
    exact hs j hj

/-- A step that does not abort passes the test, so `StepOK` holds after it. -/
lemma stepOK_stepUpd {x0 o' : E} {s : RS E} (h0 : Inv0 C x0 o' s) (hs : StepOK C x0 s) (w : E) :
    StepOK C x0 (stepUpd C (s, w)) := by
  have hold : ∀ i < sk s, putRec s (recOf C (s, w)) i = sh s i := fun i hi => putRec_of_lt hi
  by_cases hst : ‖stepX C (s, w) - sx s‖ ≤ C.R0 * √C.Emax
  · have he : stepUpd C (s, w) = advance C (s, w) := by simp [stepUpd, hst]
    rw [he]
    intro j hj
    change j < sk s + 1 at hj
    change ‖xOf C x0 (putRec s (recOf C (s, w))) (j + 1) - xOf C x0 (putRec s (recOf C (s, w))) j‖ ≤ _
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [xOf_congr C fun i hi => hold i (by omega), xOf_congr C fun i hi => hold i (by omega)]
      exact hs j hj
    · have hxk : xOf C x0 (putRec s (recOf C (s, w))) (sk s + 1) = stepX C (s, w) := by
        show ry (putRec s (recOf C (s, w)) (sk s)) - C.γa • rStep (putRec s (recOf C (s, w)) (sk s)) =
          stepX C (s, w)
        rw [putRec_self]; rfl
      rw [hxk, xOf_congr C hold, ← h0.x_eq]
      exact hst
  · have he : stepUpd C (s, w) = abortRec s (recOf C (s, w)) := by simp [stepUpd, hst]
    rw [he]
    intro j hj
    change j < sk s at hj
    change ‖xOf C x0 (putRec s (recOf C (s, w))) (j + 1) - xOf C x0 (putRec s (recOf C (s, w))) j‖ ≤ _
    rw [xOf_congr C fun i hi => hold i (by omega), xOf_congr C fun i hi => hold i (by omega)]
    exact hs j hj

/-- The sum of the sign terms after a stage that does not abort, from the state before the solve. -/
lemma zSum_stepUpd_advance [FiniteDimensional ℝ E] {s : RS E} {w : E} (hst : ‖stepX C (s, w) - sx s‖ ≤ C.R0 * √C.Emax) :
    zSum C grad M o (sh (stepUpd C (s, w))) (sk (stepUpd C (s, w))) =
      zSum C grad M o (sh s) (sk s) + max (zPre C grad M o s) 0 := by
  have he : stepUpd C (s, w) = advance C (s, w) := by simp [stepUpd, hst]
  rw [he]
  exact zSum_putRec s (recOf C (s, w))

/-- The centre of a live stage lies within `(k + 1) R₀ E_max^{1/2}` of `x₀`. -/
lemma norm_center_sub_x0_le (hγ : 0 < C.γa) {x0 o' : E} {s : RS E} (h0 : Inv0 C x0 o' s) (hal : sdead s = false)
    (hs : StepOK C x0 s) (hr : 0 ≤ C.R0 * √C.Emax) :
    ‖center C s - x0‖ ≤ (sk s + 1) * (C.R0 * √C.Emax) := by
  have hrec : ∀ j < sk s, RecOK C x0 o' (sh s) j := fun j hj => h0.recs j (by rw [nrec_of_alive hal]; exact hj)
  have hy : ∀ j < sk s, ry (sh s j) = cenAt C j (xOf C x0 (sh s) j) (zOf C x0 (sh s) j) := fun j hj => by
    rw [(hrec j hj).y, (hrec j hj).x, (hrec j hj).z]
  rw [center_eq, h0.x_eq, h0.z_eq]
  exact norm_cenAt_sub_x0_le C hγ x0 (sh s) (sk s) hr hy hs

end Lemmas

end BcoDim.Count.Run
