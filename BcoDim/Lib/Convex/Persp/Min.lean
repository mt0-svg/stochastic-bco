/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Convex.Persp.SpecOp
public import BcoDim.Lib.Convex.Persp.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Module

/-!
# The perspective problem has exactly one minimiser

`perspMin_spec : PerspMinSpec`. Existence: the cone `{(p, z) : z ≥ λ, p/z ∈ E}` is closed, the objective is
continuous on it and at least `(ω/2) z²`, and `|p| ≤ z R_E` on it for a radius `R_E` of the compact cut, so the
objective is minimised on the compact part `z ≤ Z` of the cone, where `(ω/2) Z²` exceeds its value at `(0, λ)`, and
that minimiser is global. Uniqueness: the objective is the sum of the perspective term, convex on the cone, and a
quadratic that is strongly convex in `(Π_V p, Π_U p, z)`; at the midpoint of two minimisers the quadratic loses
`(|Π_V Δp|² + ρ |Π_U Δp|² + ω Δz²)/8`, which must vanish.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Set

namespace BcoDim.Lib

namespace PerspMinAux

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Submodule ℝ E} {Ecut : Set E} {M : E → ℝ} {P : ℝ → ℝ} {B b ρ ω lam CP : ℝ} {a : E}

/-- The penalty is continuous (it is `2`-Lipschitz). -/
theorem continuous_chiPen (hP0 : P 0 = 0) (hP : ∀ q ∈ Icc (0 : ℝ) 2, 0 ≤ P q) : Continuous (chiPen P B) := by
  have hL := (chiPen_spec P B hP0 hP).2.2.2.2.2
  refine Metric.continuous_iff.2 fun x ε hε => ⟨ε / 2, by positivity, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  calc |chiPen P B y - chiPen P B x| ≤ 2 * |y - x| := hL y x
    _ < 2 * (ε / 2) := by linarith
    _ = ε := by ring

omit [FiniteDimensional ℝ E] in
/-- The ratio `p/z` is continuous on the cone. -/
theorem continuousOn_ratio (hlam : 0 < lam) :
    ContinuousOn (fun x : E × ℝ => x.2⁻¹ • x.1) {x : E × ℝ | lam ≤ x.2} := fun _x hx =>
  ((continuous_snd.continuousAt.inv₀ (lt_of_lt_of_le hlam hx).ne').smul
    continuous_fst.continuousAt).continuousWithinAt

omit [FiniteDimensional ℝ E] in
/-- The cone is closed. -/
theorem isClosed_cone (hlam : 0 < lam) (hE : IsClosed Ecut) : IsClosed (perspCone Ecut lam) :=
  (continuousOn_ratio hlam).preimage_isClosed_of_isClosed (isClosed_le continuous_const continuous_snd) hE

omit [FiniteDimensional ℝ E] in
/-- On the cone, `|p| ≤ z R_E` for a radius `R_E` of the cut. -/
theorem norm_fst_le {RE : ℝ} (hRE : ∀ w ∈ Ecut, ‖w‖ ≤ RE) (hlam : 0 < lam) {x : E × ℝ}
    (hx : x ∈ perspCone Ecut lam) : ‖x.1‖ ≤ x.2 * RE := by
  have hz : 0 < x.2 := lt_of_lt_of_le hlam hx.1
  have h := hRE _ hx.2
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hz] at h
  exact (inv_mul_le_iff₀ hz).1 h

/-- The objective is at least `(ω/2) z²` on the cone. -/
theorem obj_ge (D : PerspData Ecut M P B b ρ ω lam CP) {x : E × ℝ} (hx : x ∈ perspCone Ecut lam) :
    ω / 2 * x.2 ^ 2 ≤ perspObj U M P B b ρ ω a x := by
  have hz : 0 < x.2 := lt_of_lt_of_le D.lam_pos hx.1
  have hchi := (chiPen_spec P B D.P_zero D.P_nonneg).1 (M (x.2⁻¹ • x.1))
  have h1 : 0 ≤ 1 / 2 * ‖Uᗮ.starProjection (x.1 - a)‖ ^ 2 := by positivity
  have h2 : 0 ≤ ρ / 2 * ‖U.starProjection x.1‖ ^ 2 := by have := D.ρ_pos; positivity
  have h3 : 0 ≤ x.2 * (b + chiPen P B (M (x.2⁻¹ • x.1))) := mul_nonneg hz.le (by linarith [D.b_nonneg])
  unfold perspObj persp
  linarith

/-- The objective is continuous on the cone. -/
theorem continuousOn_obj (D : PerspData Ecut M P B b ρ ω lam CP) :
    ContinuousOn (perspObj U M P B b ρ ω a) (perspCone Ecut lam) := by
  have hchi := continuous_chiPen (B := B) D.P_zero D.P_nonneg
  have hg : ContinuousOn (fun x : E × ℝ => x.2⁻¹ • x.1) (perspCone Ecut lam) :=
    (continuousOn_ratio D.lam_pos).mono fun x hx => hx.1
  have hM : ContinuousOn (fun x : E × ℝ => M (x.2⁻¹ • x.1)) (perspCone Ecut lam) :=
    D.M_cont.comp hg fun x hx => hx.2
  have hq : Continuous fun x : E × ℝ => 1 / 2 * ‖Uᗮ.starProjection (x.1 - a)‖ ^ 2 +
      ρ / 2 * ‖U.starProjection x.1‖ ^ 2 + ω / 2 * x.2 ^ 2 := by
    have h1 : Continuous fun x : E × ℝ => Uᗮ.starProjection (x.1 - a) :=
      (Uᗮ.starProjection).continuous.comp (continuous_fst.sub continuous_const)
    have h2 : Continuous fun x : E × ℝ => U.starProjection x.1 :=
      (U.starProjection).continuous.comp continuous_fst
    exact ((continuous_const.mul (h1.norm.pow 2)).add (continuous_const.mul (h2.norm.pow 2))).add
      (continuous_const.mul (continuous_snd.pow 2))
  exact hq.continuousOn.add (continuous_snd.continuousOn.mul (continuousOn_const.add (hchi.comp_continuousOn hM)))

/-- A minimiser exists. -/
theorem exists_min (D : PerspData Ecut M P B b ρ ω lam CP) :
    ∃ x ∈ perspCone Ecut lam, ∀ y ∈ perspCone Ecut lam,
      perspObj U M P B b ρ ω a x ≤ perspObj U M P B b ρ ω a y := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).1 D.cut_compact.isBounded
  have hRE : ∀ w ∈ Ecut, ‖w‖ ≤ r := fun w hw => by simpa using hr hw
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hRE 0 D.zero_mem)
  set f := perspObj U M P B b ρ ω a with hf
  set x0 : E × ℝ := (0, lam) with hx0def
  have hx0 : x0 ∈ perspCone Ecut lam := ⟨le_rfl, by simpa [x0] using D.zero_mem⟩
  set Z := max lam (Real.sqrt (2 * |f x0| / ω) + 1) with hZ
  have hlamZ : lam ≤ Z := le_max_left _ _
  set Kc := perspCone Ecut lam ∩ {x : E × ℝ | x.2 ≤ Z} with hKc_def
  have hKc : IsCompact Kc := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_cone D.lam_pos D.cut_compact.isClosed).inter (isClosed_le continuous_snd continuous_const)) ?_
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨max (Z * r) Z, fun x hx => ?_⟩
    have hz : 0 < x.2 := lt_of_lt_of_le D.lam_pos hx.1.1
    have h1 : ‖x.1‖ ≤ Z * r :=
      (norm_fst_le hRE D.lam_pos hx.1).trans (mul_le_mul_of_nonneg_right hx.2 hr0)
    have h2 : ‖x.2‖ ≤ Z := by rw [Real.norm_eq_abs, abs_of_pos hz]; exact hx.2
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le_max h1 h2
  have hx0K : x0 ∈ Kc := ⟨hx0, hlamZ⟩
  obtain ⟨x, hxK, hmin⟩ := hKc.exists_isMinOn ⟨x0, hx0K⟩ ((continuousOn_obj D).mono inter_subset_left)
  refine ⟨x, hxK.1, fun y hy => ?_⟩
  by_cases hyZ : y.2 ≤ Z
  · exact isMinOn_iff.1 hmin y ⟨hy, hyZ⟩
  · rw [not_le] at hyZ
    have hω := D.ω_pos
    have hs : Real.sqrt (2 * |f x0| / ω) < Z := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hs0 : 0 ≤ Real.sqrt (2 * |f x0| / ω) := Real.sqrt_nonneg _
    have hsq : 2 * |f x0| / ω < Z ^ 2 := by
      have := Real.sq_sqrt (show 0 ≤ 2 * |f x0| / ω by positivity)
      nlinarith
    have hZy : Z ^ 2 < y.2 ^ 2 := by
      have hZ0 : 0 ≤ Z := le_trans D.lam_pos.le hlamZ
      nlinarith
    have hfx0 : |f x0| < ω / 2 * y.2 ^ 2 := by
      rw [div_lt_iff₀ hω] at hsq
      nlinarith
    calc f x ≤ f x0 := isMinOn_iff.1 hmin x0 hx0K
      _ ≤ |f x0| := le_abs_self _
      _ ≤ ω / 2 * y.2 ^ 2 := hfx0.le
      _ ≤ f y := obj_ge D hy

omit [FiniteDimensional ℝ E] in
/-- The midpoint identity of the squared norm. -/
theorem mid_sq (u v : E) :
    ‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v‖ ^ 2 = 1 / 2 * ‖u‖ ^ 2 + 1 / 2 * ‖v‖ ^ 2 - 1 / 4 * ‖u - v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm u v]
  ring

/-- The algebra of the midpoint: two minimisers whose quadratic parts lose `S/8` at the midpoint force `S ≤ 0`. -/
theorem mid_alg {fx fy qx qy qm Jx Jy Jm S : ℝ} (h1 : fx = qx + Jx) (h2 : fy = qy + Jy)
    (hq : qm = qx / 2 + qy / 2 - S / 8) (hJ : Jm ≤ Jx / 2 + Jy / 2) (hxm : fx ≤ qm + Jm) (hyx : fy ≤ fx) :
    S ≤ 0 := by
  linarith

/-- The objective as its quadratic part plus its perspective part. -/
theorem obj_split (x : E × ℝ) : perspObj U M P B b ρ ω a x =
    (1 / 2 * ‖Uᗮ.starProjection (x.1 - a)‖ ^ 2 + ρ / 2 * ‖U.starProjection x.1‖ ^ 2 + ω / 2 * x.2 ^ 2) +
      persp (fun w => b + chiPen P B (M w)) x := rfl

/-- The minimiser is unique. -/
theorem unique_min (D : PerspData Ecut M P B b ρ ω lam CP) {x y : E × ℝ} (hx : x ∈ perspCone Ecut lam)
    (hy : y ∈ perspCone Ecut lam)
    (hxm : ∀ w ∈ perspCone Ecut lam, perspObj U M P B b ρ ω a x ≤ perspObj U M P B b ρ ω a w)
    (hym : ∀ w ∈ perspCone Ecut lam, perspObj U M P B b ρ ω a y ≤ perspObj U M P B b ρ ω a w) : x = y := by
  obtain ⟨m, hm⟩ : ∃ m : E × ℝ, m = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := ⟨_, rfl⟩
  have hmC : m ∈ perspCone Ecut lam := by
    rw [hm]
    exact perspCone_convex E Ecut lam D.cut_convex D.lam_pos hx hy (by norm_num) (by norm_num) (by norm_num)
  have hJ : ConvexOn ℝ (perspCone Ecut lam) (persp fun w => b + chiPen P B (M w)) :=
    (persp_convexOn E Ecut _ (chiKernel_convexOn E Ecut M P B b D.M_convex D.P_zero D.P_nonneg)).subset
      (fun w hw => ⟨lt_of_lt_of_le D.lam_pos hw.1, hw.2⟩) (perspCone_convex E Ecut lam D.cut_convex D.lam_pos)
  have hJm : persp (fun w => b + chiPen P B (M w)) m ≤
      persp (fun w => b + chiPen P B (M w)) x / 2 + persp (fun w => b + chiPen P B (M w)) y / 2 := by
    have h := hJ.2 hx hy (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    rw [hm]
    simp only [smul_eq_mul] at h
    linarith
  have hm1' : m.1 = (1 / 2 : ℝ) • x.1 + (1 / 2 : ℝ) • y.1 := by rw [hm]; rfl
  have hm2 : m.2 = 1 / 2 * x.2 + 1 / 2 * y.2 := by rw [hm]; rfl
  have hm1 : m.1 - a = (1 / 2 : ℝ) • (x.1 - a) + (1 / 2 : ℝ) • (y.1 - a) := by rw [hm1']; module
  have hV : ‖Uᗮ.starProjection (m.1 - a)‖ ^ 2 = 1 / 2 * ‖Uᗮ.starProjection (x.1 - a)‖ ^ 2 +
      1 / 2 * ‖Uᗮ.starProjection (y.1 - a)‖ ^ 2 - 1 / 4 * ‖Uᗮ.starProjection (x.1 - y.1)‖ ^ 2 := by
    rw [hm1, map_add, map_smul, map_smul, mid_sq, ← map_sub, sub_sub_sub_cancel_right]
  have hU : ‖U.starProjection m.1‖ ^ 2 = 1 / 2 * ‖U.starProjection x.1‖ ^ 2 +
      1 / 2 * ‖U.starProjection y.1‖ ^ 2 - 1 / 4 * ‖U.starProjection (x.1 - y.1)‖ ^ 2 := by
    rw [hm1', map_add, map_smul, map_smul, mid_sq, ← map_sub]
  have hq : 1 / 2 * ‖Uᗮ.starProjection (m.1 - a)‖ ^ 2 + ρ / 2 * ‖U.starProjection m.1‖ ^ 2 + ω / 2 * m.2 ^ 2 =
      (1 / 2 * ‖Uᗮ.starProjection (x.1 - a)‖ ^ 2 + ρ / 2 * ‖U.starProjection x.1‖ ^ 2 + ω / 2 * x.2 ^ 2) / 2 +
      (1 / 2 * ‖Uᗮ.starProjection (y.1 - a)‖ ^ 2 + ρ / 2 * ‖U.starProjection y.1‖ ^ 2 + ω / 2 * y.2 ^ 2) / 2 -
      (‖Uᗮ.starProjection (x.1 - y.1)‖ ^ 2 + ρ * ‖U.starProjection (x.1 - y.1)‖ ^ 2 +
        ω * (x.2 - y.2) ^ 2) / 8 := by
    rw [hV, hU, hm2]; ring
  have hfm := hxm m hmC
  rw [obj_split m] at hfm
  have hS := mid_alg (obj_split x) (obj_split y) hq hJm hfm (hym x hx)
  have hρ := D.ρ_pos
  have hω := D.ω_pos
  have hA : 0 ≤ ‖Uᗮ.starProjection (x.1 - y.1)‖ ^ 2 := sq_nonneg _
  have hB : 0 ≤ ρ * ‖U.starProjection (x.1 - y.1)‖ ^ 2 := mul_nonneg hρ.le (sq_nonneg _)
  have hC : 0 ≤ ω * (x.2 - y.2) ^ 2 := mul_nonneg hω.le (sq_nonneg _)
  have hA0 : ‖Uᗮ.starProjection (x.1 - y.1)‖ = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (by linarith)
  have hB0 : ‖U.starProjection (x.1 - y.1)‖ = 0 := by
    have h : ρ * ‖U.starProjection (x.1 - y.1)‖ ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 ((mul_eq_zero.1 h).resolve_left hρ.ne')
  have hC0 : x.2 - y.2 = 0 := by
    have h : ω * (x.2 - y.2) ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 ((mul_eq_zero.1 h).resolve_left hω.ne')
  have hd : x.1 - y.1 = 0 := by
    rw [← U.starProjection_add_starProjection_orthogonal (x.1 - y.1), norm_eq_zero.1 hB0, norm_eq_zero.1 hA0,
      add_zero]
  exact Prod.ext (sub_eq_zero.1 hd) (sub_eq_zero.1 hC0)

end PerspMinAux

/-- The perspective problem has exactly one minimiser on the cone. -/
theorem perspMin_spec : PerspMinSpec := by
  intro E _ _ _ U Ecut M P B b ρ ω lam CP a D
  obtain ⟨x, hx, hmin⟩ := PerspMinAux.exists_min (U := U) (a := a) D
  exact ⟨x, ⟨hx, hmin⟩, fun y hy => PerspMinAux.unique_min D hy.1 hx hy.2 hmin⟩

end BcoDim.Lib
