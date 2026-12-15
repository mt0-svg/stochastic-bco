/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Convex.Persp.SpecOp
public import BcoDim.Lib.Convex.Persp.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The sign identity and the sign bound of the perspective problem

Proof of `PerspSignSpec`, items (3), (4) and (6). At a minimiser `x = (p, z)`, comparing the objective with its
values at the points `((1 - t) p, z)`, `0 < t ≤ 1`, gives the inequality `z χ(r) ≤ T` of (3); comparing it with the
ray points `(s p, s z)` on both sides of `1` gives the equality of (4), with `T = ⟪Π_V (a - p), Π_V p⟫ - ρ |Π_U p|²`
and `r = M(p/z)`. The sign bound (6) bounds the noise term `⟪Π_V n, p⟫` through the budget `ν` on the cut at
level `B + 1`, and uses (3) and (4) in the two cases `λ < z` and `λ = z`.

Notation: `⟪u, v⟫` is the real inner product, `Uᗮ.starProjection` is `Π_V` and `U.starProjection` is `Π_U`.
-/

open scoped RealInnerProductSpace

namespace BcoDim.Lib

namespace PerspSignAux

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A quantity `c` with `0 ≤ c + t H` for all small `t > 0` is nonnegative. -/
theorem le_of_forall_small {c H δ : ℝ} (hH : 0 ≤ H) (hδ : 0 < δ)
    (h : ∀ t : ℝ, 0 < t → t ≤ δ → 0 ≤ c + t * H) : 0 ≤ c := by
  by_contra hc
  have hc' : c < 0 := not_le.1 hc
  have hH1 : 0 < H + 1 := by linarith
  have hpos : 0 < -c / (2 * (H + 1)) := div_pos (by linarith) (by linarith)
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = min δ (-c / (2 * (H + 1))) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht_def]; exact lt_min hδ hpos
  have htδ : t ≤ δ := by rw [ht_def]; exact min_le_left _ _
  have htc : t ≤ -c / (2 * (H + 1)) := by rw [ht_def]; exact min_le_right _ _
  have h2 : -c / (2 * (H + 1)) * (H + 1) = -c / 2 := by
    field_simp
  have h1 : t * (H + 1) ≤ -c / 2 := by
    calc t * (H + 1) ≤ -c / (2 * (H + 1)) * (H + 1) := mul_le_mul_of_nonneg_right htc hH1.le
      _ = -c / 2 := h2
  have h3 : t * H ≤ t * (H + 1) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
  have h4 := h t ht0 htδ
  linarith

/-- The squared norm of a shifted vector. -/
theorem norm_sq_add_smul' (u v : E) (t : ℝ) :
    ‖u + t • v‖ ^ 2 = ‖u‖ ^ 2 + 2 * t * ⟪u, v⟫ + t ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The projections onto `U` and `Uᗮ` sum to the identity. -/
theorem proj_perp_add (U : Submodule ℝ E) [U.HasOrthogonalProjection] (x : E) :
    Uᗮ.starProjection x + U.starProjection x = x := by
  rw [add_comm]
  exact Submodule.starProjection_add_starProjection_orthogonal (K := U) x

/-- The `Uᗮ` part of a vector is orthogonal to the `U` part of another. -/
theorem inner_perp_proj (U : Submodule ℝ E) [U.HasOrthogonalProjection] (x y : E) :
    ⟪Uᗮ.starProjection x, U.starProjection y⟫ = 0 :=
  Submodule.inner_left_of_mem_orthogonal (U.starProjection_apply_mem y) (Uᗮ.starProjection_apply_mem x)

/-- The point `(p, z)` lies in the cone over `Ecut` above `lam`. -/
theorem mem_cone {Ecut : Set E} {lam : ℝ} {p : E} {z : ℝ} (h1 : lam ≤ z) (h2 : z⁻¹ • p ∈ Ecut) :
    (p, z) ∈ perspCone Ecut lam := by
  show lam ≤ z ∧ z⁻¹ • p ∈ Ecut
  exact ⟨h1, h2⟩

/-- The point `z⁻¹ ((1 - t) p)` lies in the cut for `t ∈ [0, 1]`, since the cut holds `0`. -/
theorem shrink_mem {Ecut : Set E} (hEc : Convex ℝ Ecut) {p : E} {z t : ℝ} (hzero : (0 : E) ∈ Ecut)
    (hw : z⁻¹ • p ∈ Ecut) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : z⁻¹ • ((1 - t) • p) ∈ Ecut := by
  have h := hEc hw hzero (sub_nonneg.2 ht1) ht0 (by ring)
  have e : (1 - t) • (z⁻¹ • p) + t • (0 : E) = z⁻¹ • ((1 - t) • p) := by module
  rw [e] at h
  exact h

/-- On the ray, `(s z)⁻¹ (s p) = z⁻¹ p`. -/
theorem ray_inv_smul {s z : ℝ} (p : E) (hs : s ≠ 0) (hz : z ≠ 0) :
    (s * z)⁻¹ • (s • p) = z⁻¹ • p := by
  rw [smul_smul]
  congr 1
  field_simp

/-- The shrink identity: the quadratic part of the objective at `((1 - t) p, z)`. -/
theorem quad_shrink (U : Submodule ℝ E) [U.HasOrthogonalProjection] (p a : E) (ρ ω z t : ℝ) :
    1 / 2 * ‖Uᗮ.starProjection ((1 - t) • p - a)‖ ^ 2 + ρ / 2 * ‖U.starProjection ((1 - t) • p)‖ ^ 2 +
        ω / 2 * z ^ 2 =
      (1 / 2 * ‖Uᗮ.starProjection (p - a)‖ ^ 2 + ρ / 2 * ‖U.starProjection p‖ ^ 2 + ω / 2 * z ^ 2) +
        (t * (⟪Uᗮ.starProjection (a - p), Uᗮ.starProjection p⟫ - ρ * ‖U.starProjection p‖ ^ 2) +
          t ^ 2 * (1 / 2 * ‖Uᗮ.starProjection p‖ ^ 2 + ρ / 2 * ‖U.starProjection p‖ ^ 2)) := by
  have e1 : (1 - t) • p - a = -((a - p) + t • p) := by module
  have hV : ‖Uᗮ.starProjection ((1 - t) • p - a)‖ ^ 2 =
      ‖Uᗮ.starProjection (a - p)‖ ^ 2 + 2 * t * ⟪Uᗮ.starProjection (a - p), Uᗮ.starProjection p⟫ +
        t ^ 2 * ‖Uᗮ.starProjection p‖ ^ 2 := by
    rw [e1, map_neg, norm_neg, map_add, map_smul, norm_sq_add_smul']
  have hV' : ‖Uᗮ.starProjection (p - a)‖ ^ 2 = ‖Uᗮ.starProjection (a - p)‖ ^ 2 := by
    rw [← neg_sub a p, map_neg, norm_neg]
  have hU : ‖U.starProjection ((1 - t) • p)‖ ^ 2 = (1 - t) ^ 2 * ‖U.starProjection p‖ ^ 2 := by
    rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [hV, hU, hV']
  ring

/-- The ray identity: the quadratic part of the objective at `(s p, s z)`. -/
theorem quad_ray (U : Submodule ℝ E) [U.HasOrthogonalProjection] (p a : E) (ρ ω z s : ℝ) :
    1 / 2 * ‖Uᗮ.starProjection (s • p - a)‖ ^ 2 + ρ / 2 * ‖U.starProjection (s • p)‖ ^ 2 +
        ω / 2 * (s * z) ^ 2 =
      (1 / 2 * ‖Uᗮ.starProjection (p - a)‖ ^ 2 + ρ / 2 * ‖U.starProjection p‖ ^ 2 + ω / 2 * z ^ 2) +
        ((s - 1) * (-(⟪Uᗮ.starProjection (a - p), Uᗮ.starProjection p⟫ - ρ * ‖U.starProjection p‖ ^ 2) +
          ω * z ^ 2) +
          (s - 1) ^ 2 * (1 / 2 * ‖Uᗮ.starProjection p‖ ^ 2 + ρ / 2 * ‖U.starProjection p‖ ^ 2 +
            ω / 2 * z ^ 2)) := by
  have e1 : s • p - a = -((a - p) + (1 - s) • p) := by module
  have hV : ‖Uᗮ.starProjection (s • p - a)‖ ^ 2 =
      ‖Uᗮ.starProjection (a - p)‖ ^ 2 + 2 * (1 - s) * ⟪Uᗮ.starProjection (a - p), Uᗮ.starProjection p⟫ +
        (1 - s) ^ 2 * ‖Uᗮ.starProjection p‖ ^ 2 := by
    rw [e1, map_neg, norm_neg, map_add, map_smul, norm_sq_add_smul']
  have hV' : ‖Uᗮ.starProjection (p - a)‖ ^ 2 = ‖Uᗮ.starProjection (a - p)‖ ^ 2 := by
    rw [← neg_sub a p, map_neg, norm_neg]
  have hU : ‖U.starProjection (s • p)‖ ^ 2 = s ^ 2 * ‖U.starProjection p‖ ^ 2 := by
    rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [hV, hU, hV']
  ring

/-- The perspective is positively homogeneous: `persp φ (s p, s z) = s persp φ (p, z)`. -/
theorem persp_pair (φ : E → ℝ) (p : E) (z s : ℝ) (hs : 0 < s) :
    persp φ (s • p, s * z) = s * persp φ (p, z) := by
  have h := BcoDim.Lib.persp_smul E φ (p, z) s hs
  rw [Prod.smul_mk, smul_eq_mul] at h
  exact h

/-- The perspective at `((1 - t) p, z)` against `(p, z)`: convexity of `φ = b + χ(M ·)` on the cut. -/
theorem persp_shrink_le (Ecut : Set E) (M : E → ℝ) (P : ℝ → ℝ) (B b : ℝ) (p : E) (z t : ℝ)
    (hMc : ConvexOn ℝ Ecut M) (hzero : (0 : E) ∈ Ecut) (hM0 : M 0 ≤ B) (hP0 : P 0 = 0)
    (hP : ∀ q ∈ Set.Icc (0 : ℝ) 2, 0 ≤ P q) (hz : 0 < z) (hw : z⁻¹ • p ∈ Ecut) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    persp (fun w => b + chiPen P B (M w)) ((1 - t) • p, z) ≤
      persp (fun w => b + chiPen P B (M w)) (p, z) - t * (z * chiPen P B (M (z⁻¹ • p))) := by
  have hφ : ConvexOn ℝ Ecut (fun w => b + chiPen P B (M w)) :=
    chiKernel_convexOn E Ecut M P B b hMc hP0 hP
  have hχ0 : chiPen P B (M 0) = 0 := (chiPen_spec P B hP0 hP).2.1 (M 0) hM0
  have hc : b + chiPen P B (M ((1 - t) • (z⁻¹ • p) + t • (0 : E))) ≤
      (1 - t) * (b + chiPen P B (M (z⁻¹ • p))) + t * (b + chiPen P B (M 0)) :=
    hφ.2 hw hzero (sub_nonneg.2 ht1) ht0 (by ring)
  have hmid : (1 - t) • (z⁻¹ • p) + t • (0 : E) = z⁻¹ • ((1 - t) • p) := by module
  rw [hmid, hχ0] at hc
  unfold persp
  dsimp only
  linarith [mul_le_mul_of_nonneg_left hc hz.le]

/-- The objective at `((1 - t) p, z)` is at least the objective at `(p, z)` minus `t (T - z χ) + t² H`. -/
theorem shrink_nonneg (U : Submodule ℝ E) [U.HasOrthogonalProjection] (Ecut : Set E) (M : E → ℝ)
    (P : ℝ → ℝ) (B b ρ ω : ℝ) (a p : E) (z t : ℝ) (hMc : ConvexOn ℝ Ecut M) (hzero : (0 : E) ∈ Ecut)
    (hM0 : M 0 ≤ B) (hP0 : P 0 = 0) (hP : ∀ q ∈ Set.Icc (0 : ℝ) 2, 0 ≤ P q) (hz : 0 < z)
    (hw : z⁻¹ • p ∈ Ecut) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hmin : perspObj U M P B b ρ ω a (p, z) ≤ perspObj U M P B b ρ ω a ((1 - t) • p, z)) :
    0 ≤ t * ((⟪Uᗮ.starProjection (a - p), Uᗮ.starProjection p⟫ - ρ * ‖U.starProjection p‖ ^ 2 -
        z * chiPen P B (M (z⁻¹ • p))) +
      t * (1 / 2 * ‖Uᗮ.starProjection p‖ ^ 2 + ρ / 2 * ‖U.starProjection p‖ ^ 2)) := by
  have hq := quad_shrink U p a ρ ω z t
  have hj := persp_shrink_le Ecut M P B b p z t hMc hzero hM0 hP0 hP hz hw ht0 ht1
  unfold perspObj at hmin
  dsimp only at hmin
  linarith

/-- (3): at a minimiser `(p, z)`, `z χ(M(p/z)) ≤ ⟪Π_V (a - p), Π_V p⟫ - ρ |Π_U p|²`. -/
theorem lower_T (U : Submodule ℝ E) [U.HasOrthogonalProjection] (Ecut : Set E) (M : E → ℝ) (P : ℝ → ℝ)
    (B b ρ ω lam : ℝ) (a p : E) (z : ℝ) (hEc : Convex ℝ Ecut) (hzero : (0 : E) ∈ Ecut)
    (hMc : ConvexOn ℝ Ecut M) (hM0 : M 0 ≤ B) (hP0 : P 0 = 0) (hP : ∀ q ∈ Set.Icc (0 : ℝ) 2, 0 ≤ P q)
    (hρ : 0 ≤ ρ) (hz : 0 < z) (hlz : lam ≤ z) (hw : z⁻¹ • p ∈ Ecut)
    (hmin : ∀ y ∈ perspCone Ecut lam, perspObj U M P B b ρ ω a (p, z) ≤ perspObj U M P B b ρ ω a y) :
    z * chiPen P B (M (z⁻¹ • p)) ≤
      ⟪Uᗮ.starProjection (a - p), Uᗮ.starProjection p⟫ - ρ * ‖U.starProjection p‖ ^ 2 := by
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ, H = 1 / 2 * ‖Uᗮ.starProjection p‖ ^ 2 + ρ / 2 * ‖U.starProjection p‖ ^ 2 :=
    ⟨_, rfl⟩
  have hHnn : 0 ≤ H := by
    rw [hHdef]
    have h1 : 0 ≤ 1 / 2 * ‖Uᗮ.starProjection p‖ ^ 2 := by positivity
    have h2 : 0 ≤ ρ / 2 * ‖U.starProjection p‖ ^ 2 :=
      mul_nonneg (div_nonneg hρ zero_le_two) (sq_nonneg _)
    linarith
  have hc : 0 ≤ ⟪Uᗮ.starProjection (a - p), Uᗮ.starProjection p⟫ - ρ * ‖U.starProjection p‖ ^ 2 -
      z * chiPen P B (M (z⁻¹ • p)) := by
    refine le_of_forall_small hHnn one_pos (fun t ht0 ht1 => ?_)
    have hmt := hmin ((1 - t) • p, z) (mem_cone hlz (shrink_mem hEc hzero hw ht0.le ht1))
    have h := shrink_nonneg U Ecut M P B b ρ ω a p z t hMc hzero hM0 hP0 hP hz hw ht0.le ht1 hmt
    rw [hHdef]
    exact (mul_nonneg_iff_of_pos_left ht0).1 h
  linarith

/-- The ray inequality: for `s > 0` with `λ ≤ s z`, `0 ≤ (s - 1) G + (s - 1)² H` with `G`, `H` as in `eq_T`. -/
theorem ray_nonneg (U : Submodule ℝ E) [U.HasOrthogonalProjection] (M : E → ℝ) (P : ℝ → ℝ) (B b ρ ω : ℝ)
    (a p : E) (z s : ℝ) (hs : 0 < s)
    (hmin : perspObj U M P B b ρ ω a (p, z) ≤ perspObj U M P B b ρ ω a (s • p, s * z)) :
    0 ≤ (s - 1) * (-(⟪Uᗮ.starProjection (a - p), Uᗮ.starProjection p⟫ - ρ * ‖U.starProjection p‖ ^ 2) +
        ω * z ^ 2 + z * (b + chiPen P B (M (z⁻¹ • p)))) +
      (s - 1) ^ 2 * (1 / 2 * ‖Uᗮ.starProjection p‖ ^ 2 + ρ / 2 * ‖U.starProjection p‖ ^ 2 +
        ω / 2 * z ^ 2) := by
  have hq := quad_ray U p a ρ ω z s
  have hj := persp_pair (fun w => b + chiPen P B (M w)) p z s hs
  have hJ : persp (fun w => b + chiPen P B (M w)) (p, z) = z * (b + chiPen P B (M (z⁻¹ • p))) := rfl
  rw [hJ] at hj
  unfold perspObj at hmin
  dsimp only at hmin
  rw [hJ] at hmin
  linarith

/-- (4): at a minimiser `(p, z)` with `λ < z`, `⟪Π_V (a - p), Π_V p⟫ - ρ |Π_U p|² = z (b + χ(M(p/z))) + ω z²`. -/
theorem eq_T (U : Submodule ℝ E) [U.HasOrthogonalProjection] (Ecut : Set E) (M : E → ℝ) (P : ℝ → ℝ)
    (B b ρ ω lam : ℝ) (a p : E) (z : ℝ) (hρ : 0 ≤ ρ) (hω : 0 ≤ ω) (hlam : 0 < lam) (hz : 0 < z)
    (hlz : lam < z) (hw : z⁻¹ • p ∈ Ecut)
    (hmin : ∀ y ∈ perspCone Ecut lam, perspObj U M P B b ρ ω a (p, z) ≤ perspObj U M P B b ρ ω a y) :
    ⟪Uᗮ.starProjection (a - p), Uᗮ.starProjection p⟫ - ρ * ‖U.starProjection p‖ ^ 2 =
      z * (b + chiPen P B (M (z⁻¹ • p))) + ω * z ^ 2 := by
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = -(⟪Uᗮ.starProjection (a - p), Uᗮ.starProjection p⟫ -
      ρ * ‖U.starProjection p‖ ^ 2) + ω * z ^ 2 + z * (b + chiPen P B (M (z⁻¹ • p))) := ⟨_, rfl⟩
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ, H = 1 / 2 * ‖Uᗮ.starProjection p‖ ^ 2 + ρ / 2 * ‖U.starProjection p‖ ^ 2 +
      ω / 2 * z ^ 2 := ⟨_, rfl⟩
  have hHnn : 0 ≤ H := by
    rw [hHdef]
    have h1 : 0 ≤ 1 / 2 * ‖Uᗮ.starProjection p‖ ^ 2 := by positivity
    have h2 : 0 ≤ ρ / 2 * ‖U.starProjection p‖ ^ 2 :=
      mul_nonneg (div_nonneg hρ zero_le_two) (sq_nonneg _)
    have h3 : 0 ≤ ω / 2 * z ^ 2 := mul_nonneg (div_nonneg hω zero_le_two) (sq_nonneg _)
    linarith
  have hmem : ∀ s : ℝ, 0 < s → (s * z)⁻¹ • (s • p) ∈ Ecut := fun s hs => by
    rw [ray_inv_smul p hs.ne' hz.ne']
    exact hw
  have hray : ∀ s : ℝ, 0 < s → lam ≤ s * z → 0 ≤ (s - 1) * G + (s - 1) ^ 2 * H := by
    intro s hs hsz
    rw [hGdef, hHdef]
    exact ray_nonneg U M P B b ρ ω a p z s hs (hmin (s • p, s * z) (mem_cone hsz (hmem s hs)))
  have hGnn : 0 ≤ G := by
    refine le_of_forall_small hHnn one_pos (fun t ht0 _ => ?_)
    have h := hray (1 + t) (by linarith) (by nlinarith [mul_nonneg ht0.le hz.le])
    have e : ((1 + t) - 1) * G + ((1 + t) - 1) ^ 2 * H = t * (G + t * H) := by ring
    rw [e] at h
    exact (mul_nonneg_iff_of_pos_left ht0).1 h
  have hδ : 0 < (z - lam) / z := div_pos (by linarith) hz
  have hδ1 : (z - lam) / z < 1 := (div_lt_one hz).2 (by linarith)
  have hGnp : 0 ≤ -G := by
    refine le_of_forall_small hHnn hδ (fun t ht0 ht1 => ?_)
    have htz : t * z ≤ z - lam := by
      have h := mul_le_mul_of_nonneg_right ht1 hz.le
      rwa [div_mul_cancel₀ _ hz.ne'] at h
    have hs : 0 < 1 - t := by linarith
    have hsz : lam ≤ (1 - t) * z := by nlinarith
    have h := hray (1 - t) hs hsz
    have e : ((1 - t) - 1) * G + ((1 - t) - 1) ^ 2 * H = t * (-G + t * H) := by ring
    rw [e] at h
    exact (mul_nonneg_iff_of_pos_left ht0).1 h
  have hGz : G = 0 := le_antisymm (by linarith) hGnn
  linarith

/-- The budget of the noise: `⟪Π_V n, w⟫ ≤ (1 + CP + χ(M w)) ν` for `w` in the cut. -/
theorem inner_budget (U : Submodule ℝ E) [U.HasOrthogonalProjection] (Ecut : Set E) (M : E → ℝ)
    (P : ℝ → ℝ) (B CP ν : ℝ) (n w : E) (hEc : Convex ℝ Ecut) (hzero : (0 : E) ∈ Ecut)
    (hMc : ConvexOn ℝ Ecut M) (hM0 : M 0 ≤ B) (hP0 : P 0 = 0) (hP : ∀ q ∈ Set.Icc (0 : ℝ) 2, 0 ≤ P q)
    (hP1 : P 1 ≤ CP) (hν : ∀ w ∈ Ecut, M w ≤ B + 1 → ⟪Uᗮ.starProjection n, w⟫ ≤ ν) (hν0 : 0 ≤ ν)
    (hw : w ∈ Ecut) :
    ⟪Uᗮ.starProjection n, w⟫ ≤ (1 + CP + chiPen P B (M w)) * ν := by
  obtain ⟨hχnn, -, hχlow, -, -, -⟩ := chiPen_spec P B hP0 hP
  have hCP0 : 0 ≤ CP := le_trans (hP 1 ⟨zero_le_one, one_le_two⟩) hP1
  have hχ0 : 0 ≤ chiPen P B (M w) := hχnn (M w)
  have hlow : M w - B - CP ≤ chiPen P B (M w) := by
    have h := hχlow (M w) 1 ⟨zero_le_one, one_le_two⟩
    linarith
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = max 1 (M w - B) := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := by rw [ht_def]; exact le_max_left _ _
  have ht2 : M w - B ≤ t := by rw [ht_def]; exact le_max_right _ _
  have htpos : 0 < t := by linarith
  have htle : t ≤ 1 + CP + chiPen P B (M w) := by
    rw [ht_def]
    exact max_le (by linarith) (by linarith)
  have hinv0 : 0 ≤ t⁻¹ := inv_nonneg.2 htpos.le
  have hinv1 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
  have hmem : t⁻¹ • w ∈ Ecut := by
    have h := hEc hw hzero hinv0 (sub_nonneg.2 hinv1) (by ring)
    simpa only [smul_zero, add_zero] using h
  have hMle : M (t⁻¹ • w) ≤ B + 1 := by
    have h := hMc.2 hw hzero hinv0 (sub_nonneg.2 hinv1) (by ring)
    simp only [smul_zero, add_zero, smul_eq_mul] at h
    have h2 : t⁻¹ * (M w - B) ≤ 1 := by
      calc t⁻¹ * (M w - B) ≤ t⁻¹ * t := mul_le_mul_of_nonneg_left ht2 hinv0
        _ = 1 := inv_mul_cancel₀ htpos.ne'
    have h3 : (1 - t⁻¹) * M 0 ≤ (1 - t⁻¹) * B :=
      mul_le_mul_of_nonneg_left hM0 (sub_nonneg.2 hinv1)
    linarith
  have hνt := hν (t⁻¹ • w) hmem hMle
  rw [real_inner_smul_right] at hνt
  have h4 : ⟪Uᗮ.starProjection n, w⟫ ≤ t * ν := by
    have e : ⟪Uᗮ.starProjection n, w⟫ = t * (t⁻¹ * ⟪Uᗮ.starProjection n, w⟫) := by
      rw [← mul_assoc, mul_inv_cancel₀ htpos.ne', one_mul]
    rw [e]
    exact mul_le_mul_of_nonneg_left hνt htpos.le
  have h5 : t * ν ≤ (1 + CP + chiPen P B (M w)) * ν := mul_le_mul_of_nonneg_right htle hν0
  linarith

/-- The algebra of the discarded part: `⟪g - v, v⟫` with `v = Π_V p + Π_U a` and `a = g + n`. -/
theorem sign_algebra (U : Submodule ℝ E) [U.HasOrthogonalProjection] (a g n p : E) (hga : a = g + n) :
    ⟪g - (Uᗮ.starProjection p + U.starProjection a), Uᗮ.starProjection p + U.starProjection a⟫ =
      ⟪Uᗮ.starProjection (a - p), Uᗮ.starProjection p⟫ - ⟪Uᗮ.starProjection n, p⟫ -
        ⟪U.starProjection n, U.starProjection a⟫ := by
  have hsum : Uᗮ.starProjection a + U.starProjection a = a := proj_perp_add U a
  have hg : g = a - n := by
    rw [hga]
    abel
  have hsplit : g - (Uᗮ.starProjection p + U.starProjection a) =
      Uᗮ.starProjection (a - p) - n := by
    rw [map_sub, hg]
    have e : a - n - (Uᗮ.starProjection p + U.starProjection a) =
        (Uᗮ.starProjection a - Uᗮ.starProjection p - n) -
          ((Uᗮ.starProjection a + U.starProjection a) - a) := by
      abel
    rw [e, hsum, sub_self, sub_zero]
  have h1 : ⟪Uᗮ.starProjection (a - p), U.starProjection a⟫ = 0 :=
    inner_perp_proj U (a - p) a
  have h2 : ⟪Uᗮ.starProjection n, p⟫ = ⟪n, Uᗮ.starProjection p⟫ :=
    Submodule.inner_starProjection_left_eq_right Uᗮ n p
  have h3 : ⟪U.starProjection n, U.starProjection a⟫ = ⟪n, U.starProjection a⟫ := by
    rw [Submodule.inner_starProjection_left_eq_right U n (U.starProjection a),
      (Submodule.starProjection_eq_self_iff (K := U)).mpr (U.starProjection_apply_mem a)]
  rw [hsplit]
  simp only [inner_sub_left, inner_add_right]
  rw [h1, h2, h3]
  ring

/-- (6): the sign bound at a minimiser `(p, z)` for `a = g + n`. -/
theorem sign_ineq (U : Submodule ℝ E) [U.HasOrthogonalProjection] (Ecut : Set E) (M : E → ℝ) (P : ℝ → ℝ)
    (B b ρ ω lam CP : ℝ) (a g n p : E) (z ν : ℝ) (hEc : Convex ℝ Ecut) (hzero : (0 : E) ∈ Ecut)
    (hMc : ConvexOn ℝ Ecut M) (hM0 : M 0 ≤ B) (hP0 : P 0 = 0) (hP : ∀ q ∈ Set.Icc (0 : ℝ) 2, 0 ≤ P q)
    (hP1 : P 1 ≤ CP) (hρ : 0 ≤ ρ) (hω : 0 ≤ ω) (hlam : 0 < lam) (hz : 0 < z) (hlz : lam ≤ z)
    (hw : z⁻¹ • p ∈ Ecut)
    (hT : z * chiPen P B (M (z⁻¹ • p)) ≤
      ⟪Uᗮ.starProjection (a - p), Uᗮ.starProjection p⟫ - ρ * ‖U.starProjection p‖ ^ 2)
    (hTeq : lam < z → ⟪Uᗮ.starProjection (a - p), Uᗮ.starProjection p⟫ - ρ * ‖U.starProjection p‖ ^ 2 =
      z * (b + chiPen P B (M (z⁻¹ • p))) + ω * z ^ 2)
    (hga : a = g + n) (hν : ∀ w ∈ Ecut, M w ≤ B + 1 → ⟪Uᗮ.starProjection n, w⟫ ≤ ν) (hν0 : 0 ≤ ν)
    (hC : (1 + CP) * ν ≤ min b 1) :
    -((1 + CP) * ν * lam) - ⟪U.starProjection n, U.starProjection a⟫ ≤
      ⟪g - (Uᗮ.starProjection p + U.starProjection a), Uᗮ.starProjection p + U.starProjection a⟫ := by
  have hCP0 : 0 ≤ CP := le_trans (hP 1 ⟨zero_le_one, one_le_two⟩) hP1
  have hCb : (1 + CP) * ν ≤ b := le_trans hC (min_le_left _ _)
  have hC1 : (1 + CP) * ν ≤ 1 := le_trans hC (min_le_right _ _)
  have hνle : ν ≤ 1 := by nlinarith [mul_nonneg hCP0 hν0]
  have hχ0 : 0 ≤ chiPen P B (M (z⁻¹ • p)) := (chiPen_spec P B hP0 hP).1 (M (z⁻¹ • p))
  have hbudget := inner_budget U Ecut M P B CP ν n (z⁻¹ • p) hEc hzero hMc hM0 hP0 hP hP1 hν hν0 hw
  have hpz : ⟪Uᗮ.starProjection n, p⟫ ≤
      z * ((1 + CP + chiPen P B (M (z⁻¹ • p))) * ν) := by
    have e : ⟪Uᗮ.starProjection n, p⟫ = z * ⟪Uᗮ.starProjection n, z⁻¹ • p⟫ := by
      rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hz.ne', one_mul]
    rw [e]
    exact mul_le_mul_of_nonneg_left hbudget hz.le
  have hsplit := sign_algebra U a g n p hga
  have hρp : 0 ≤ ρ * ‖U.starProjection p‖ ^ 2 := mul_nonneg hρ (sq_nonneg _)
  have hz2 : 0 ≤ ω * z ^ 2 := mul_nonneg hω (sq_nonneg z)
  have h2 : 0 ≤ z * chiPen P B (M (z⁻¹ • p)) * (1 - ν) :=
    mul_nonneg (mul_nonneg hz.le hχ0) (by linarith)
  have hkey : -((1 + CP) * ν * lam) ≤
      ⟪Uᗮ.starProjection (a - p), Uᗮ.starProjection p⟫ - ⟪Uᗮ.starProjection n, p⟫ := by
    rcases hlz.lt_or_eq with hlt | heq
    · have hE := hTeq hlt
      have h1 : 0 ≤ z * (b - (1 + CP) * ν) := mul_nonneg hz.le (by linarith)
      have h5 : 0 ≤ (1 + CP) * ν * lam := mul_nonneg (mul_nonneg (by linarith) hν0) hlam.le
      linarith
    · have h6 : z * ((1 + CP) * ν) = (1 + CP) * ν * lam := by
        rw [heq]
        ring
      linarith
  linarith

end PerspSignAux

/-- (3), (4) and (6): the two forms of the sign identity at a minimiser, and the sign bound for `a = g + n`. -/
theorem persp_sign : PerspSignSpec := by
  intro E _ _ _ U Ecut M P B b ρ ω lam CP a x hdata hx hmin
  obtain ⟨p, z⟩ := x
  obtain ⟨hlz, hw⟩ := hx
  have hz : 0 < z := lt_of_lt_of_le hdata.lam_pos hlz
  have hlam := hdata.lam_pos
  refine ⟨?_, ?_, ?_⟩
  · exact PerspSignAux.lower_T U Ecut M P B b ρ ω lam a p z hdata.cut_convex hdata.zero_mem hdata.M_convex
      hdata.M_zero hdata.P_zero hdata.P_nonneg hdata.ρ_pos.le hz hlz hw hmin
  · intro hlt
    exact PerspSignAux.eq_T U Ecut M P B b ρ ω lam a p z hdata.ρ_pos.le hdata.ω_pos.le hlam hz hlt hw hmin
  · intro g n ν hga hν hC
    have hν0 : 0 ≤ ν := by
      have h := hν 0 hdata.zero_mem (by linarith [hdata.M_zero])
      rwa [inner_zero_right] at h
    exact PerspSignAux.sign_ineq U Ecut M P B b ρ ω lam CP a g n p z ν hdata.cut_convex hdata.zero_mem
      hdata.M_convex hdata.M_zero hdata.P_zero hdata.P_nonneg hdata.P_one hdata.ρ_pos.le
      hdata.ω_pos.le hlam hz hlz hw
      (PerspSignAux.lower_T U Ecut M P B b ρ ω lam a p z hdata.cut_convex hdata.zero_mem hdata.M_convex
        hdata.M_zero hdata.P_zero hdata.P_nonneg hdata.ρ_pos.le hz hlz hw hmin)
      (fun hlt => PerspSignAux.eq_T U Ecut M P B b ρ ω lam a p z hdata.ρ_pos.le hdata.ω_pos.le hlam hz hlt hw
        hmin)
      hga hν hν0 hC

end BcoDim.Lib
