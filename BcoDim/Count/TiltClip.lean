/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.LedgerParts
public import BcoDim.Lib.Convex.Clip

/-!
# The clip of the projected tilt is no farther from the projected target than the tilt

Proof of `TiltClipSpec` (Spec/LedgerParts.lean). On an orthogonal family `v` of unit or zero vectors the projection
`fproj v` is the orthogonal projection on the span (`starProjection_fspan`), so it does not increase norms and fixes
the projected target `fproj v q`. The radial clip of the ball of radius `r` is no farther from a point of that ball
than its argument (`norm_clipBall_le_and_norm_sub_le`), and `fproj v c - fproj v q` is the projection of
`c - fproj v q`, so it has norm at most `‖c - fproj v q‖`.
-/

public section

open scoped RealInnerProductSpace
open BcoDim.Lib

namespace BcoDim.Count

theorem tiltClip_le : TiltClipSpec := by
  intro E _ _ _ m v r c q hv hq
  have hr : 0 ≤ r := le_trans (norm_nonneg q) hq
  have hP : ∀ w : E, fproj v w = (fspan v).starProjection w := fun w => (starProjection_fspan hv w).symm
  have hY : ‖fproj v q‖ ≤ r := by
    rw [hP q]
    exact le_trans ((fspan v).norm_starProjection_apply_le q) hq
  have h1 : ‖clipBall r (fproj v c) - fproj v q‖ ≤ ‖fproj v c - fproj v q‖ :=
    (norm_clipBall_le_and_norm_sub_le E r (fproj v c) (fproj v q) hr hY).2
  have hsub : fproj v c - fproj v q = (fspan v).starProjection (c - fproj v q) := by
    rw [map_sub, ← hP c, (fspan v).starProjection_eq_self_iff.mpr (fproj_mem v q)]
  have h2 : ‖fproj v c - fproj v q‖ ≤ ‖c - fproj v q‖ := by
    rw [hsub]
    exact (fspan v).norm_starProjection_apply_le _
  exact h1.trans h2

end BcoDim.Count
