/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Convex.Persp.SpecOp
public import BcoDim.Lib.Convex.Persp.Basic

@[expose] public section

/-!
# The lead of a minimiser of the perspective problem: `PerspLeadSpec`

Let `x = (p, z)` minimise the objective `perspObj` over the cone, and let `v = Π_V p + Π_U a`. Comparing the
objective at `x` with its value at `(0, lam)` gives the size bound (5), since the perspective term is at least
`z b` and the kernel vanishes at the origin. A step from `x` along `(u, 1)`, for `u` in the cut with `M u ≤ B`,
costs at most `ε b` in the perspective term, so the first-order coefficient of the objective is nonnegative,
which gives the lead bound (2) on `⟪a - v, u⟫`. Only the values of the objective at feasible points are compared,
so the minimiser need not be differentiable.
-/

open scoped RealInnerProductSpace

namespace BcoDim.Lib

namespace PerspLeadAux

/-- The square of `‖v + ε • w‖` expands in `ε`: `‖v‖² + 2 ε ⟪v, w⟫ + ε² ‖w‖²`. -/
theorem norm_sq_add_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v w : E) (ε : ℝ) :
    ‖v + ε • w‖ ^ 2 = ‖v‖ ^ 2 + 2 * ε * ⟪v, w⟫ + ε ^ 2 * ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- The discarded part of the output: `a - (Π_V p + Π_U a) = Π_V (a - p)`. -/
theorem sub_out {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Submodule ℝ E) (a p : E) :
    a - (Uᗮ.starProjection p + U.starProjection a) = Uᗮ.starProjection (a - p) := by
  have h := Submodule.starProjection_add_starProjection_orthogonal (K := U) a
  have h0 : a - U.starProjection a - Uᗮ.starProjection a = 0 := by
    rw [sub_sub, h, sub_self]
  rw [map_sub]
  calc a - (Uᗮ.starProjection p + U.starProjection a)
        = (a - U.starProjection a - Uᗮ.starProjection a) + (Uᗮ.starProjection a - Uᗮ.starProjection p) := by
          abel
    _ = Uᗮ.starProjection a - Uᗮ.starProjection p := by rw [h0, zero_add]

/-- The inner product of `Π_V w` with `u` equals the one with `Π_V u`, since `Π_V w` is orthogonal to `Π_U u`. -/
theorem inner_perp_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Submodule ℝ E) (w u : E) :
    ⟪Uᗮ.starProjection w, u⟫ = ⟪Uᗮ.starProjection w, Uᗮ.starProjection u⟫ := by
  have h := Submodule.starProjection_add_starProjection_orthogonal (K := U) u
  have hperp : ⟪Uᗮ.starProjection w, U.starProjection u⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Submodule.starProjection_apply_mem U u)
      (Submodule.starProjection_apply_mem Uᗮ w)
  conv_lhs => rw [← h]
  rw [inner_add_right, hperp, zero_add]

/-- A real number `c` is nonnegative when `c + ε H` is nonnegative for every `ε > 0` and `H ≥ 0`. -/
theorem nonneg_of_eps (c H : ℝ) (hH : 0 ≤ H) (h : ∀ ε : ℝ, 0 < ε → 0 ≤ c + ε * H) : 0 ≤ c := by
  by_contra hc
  have hc' : c < 0 := not_le.mp hc
  have hH1 : 0 < H + 1 := by linarith
  have hε : 0 < -c / (H + 1) := div_pos (by linarith) hH1
  have key := h _ hε
  have e2 : -c / (H + 1) * (H + 1) = -c := div_mul_cancel₀ (-c) hH1.ne'
  have e3 : (c + -c / (H + 1) * H) * (H + 1) = c := by linear_combination H * e2
  have hnn : 0 ≤ (c + -c / (H + 1) * H) * (H + 1) := mul_nonneg key hH1.le
  rw [e3] at hnn
  linarith

end PerspLeadAux

/-- The lead of the discarded part `a - v` on the cut at level at most `B`, and the size of a minimiser,
(2) and (5) of the perspective problem. -/
theorem persp_lead : PerspLeadSpec := by
  unfold PerspLeadSpec
  intro E _ _ _ U Ecut M P B b ρ ω lam CP a x hd hx hmin
  obtain ⟨hz, hpz⟩ := hx
  have hz0 : 0 < x.2 := lt_of_lt_of_le hd.lam_pos hz
  have hP0 : P 0 = 0 := hd.P_zero
  have hPnn : ∀ q ∈ Set.Icc (0 : ℝ) 2, 0 ≤ P q := hd.P_nonneg
  obtain ⟨hchi_nn, hchi_zero, -, -, -, -⟩ := chiPen_spec P B hP0 hPnn
  have hkern : ConvexOn ℝ Ecut (fun w => b + chiPen P B (M w)) :=
    chiKernel_convexOn E Ecut M P B b hd.M_convex hP0 hPnn
  constructor
  · -- (2): the lead bound, from the step along `(u, 1)`
    intro u hu hMu
    have hcu : chiPen P B (M u) = 0 := hchi_zero _ hMu
    have hstep : ∀ ε : ℝ, 0 < ε →
        0 ≤ (⟪Uᗮ.starProjection (x.1 - a), Uᗮ.starProjection u⟫ + ρ * ⟪U.starProjection x.1, U.starProjection u⟫
          + ω * x.2 + b) + ε * (1 / 2 * ‖Uᗮ.starProjection u‖ ^ 2 + ρ / 2 * ‖U.starProjection u‖ ^ 2 + ω / 2) := by
      intro ε hε
      have hadd := persp_add_dir E Ecut (fun w => b + chiPen P B (M w)) hkern x hz0 hpz u hu ε hε.le
      obtain ⟨hadd1, hadd2⟩ := hadd
      have hy1 : (x + ε • ((u : E), (1 : ℝ))).1 = x.1 + ε • u := by simp
      have hy2 : (x + ε • ((u : E), (1 : ℝ))).2 = x.2 + ε := by simp
      have hmem : x + ε • ((u : E), (1 : ℝ)) ∈ perspCone Ecut lam := by
        refine ⟨?_, ?_⟩
        · rw [hy2]
          linarith
        · exact hadd1
      have hm := hmin _ hmem
      unfold perspObj at hm
      rw [hy1, hy2] at hm
      have hadd2' : persp (fun w => b + chiPen P B (M w)) (x + ε • ((u : E), (1 : ℝ))) ≤
          persp (fun w => b + chiPen P B (M w)) x + ε * b := by
        refine hadd2.trans (le_of_eq ?_)
        simp only [hcu, add_zero]
      have hQ : 1 / 2 * ‖Uᗮ.starProjection (x.1 + ε • u - a)‖ ^ 2
          + ρ / 2 * ‖U.starProjection (x.1 + ε • u)‖ ^ 2 + ω / 2 * (x.2 + ε) ^ 2 =
          (1 / 2 * ‖Uᗮ.starProjection (x.1 - a)‖ ^ 2 + ρ / 2 * ‖U.starProjection x.1‖ ^ 2 + ω / 2 * x.2 ^ 2)
          + ε * (⟪Uᗮ.starProjection (x.1 - a), Uᗮ.starProjection u⟫ + ρ * ⟪U.starProjection x.1,
              U.starProjection u⟫ + ω * x.2)
          + ε ^ 2 * (1 / 2 * ‖Uᗮ.starProjection u‖ ^ 2 + ρ / 2 * ‖U.starProjection u‖ ^ 2 + ω / 2) := by
        have e1 : x.1 + ε • u - a = (x.1 - a) + ε • u := by abel
        rw [e1]
        simp only [map_add, map_smul]
        rw [PerspLeadAux.norm_sq_add_smul, PerspLeadAux.norm_sq_add_smul]
        ring
      have key : 0 ≤ ε * ((⟪Uᗮ.starProjection (x.1 - a), Uᗮ.starProjection u⟫ + ρ * ⟪U.starProjection x.1,
          U.starProjection u⟫ + ω * x.2 + b) + ε * (1 / 2 * ‖Uᗮ.starProjection u‖ ^ 2
          + ρ / 2 * ‖U.starProjection u‖ ^ 2 + ω / 2)) := by
        linarith
      exact (mul_nonneg_iff_of_pos_left hε).1 key
    have hH : 0 ≤ 1 / 2 * ‖Uᗮ.starProjection u‖ ^ 2 + ρ / 2 * ‖U.starProjection u‖ ^ 2 + ω / 2 := by
      have h1 := sq_nonneg ‖Uᗮ.starProjection u‖
      have h2 := mul_nonneg hd.ρ_pos.le (sq_nonneg ‖U.starProjection u‖)
      have h3 := hd.ω_pos.le
      linarith
    have hG := PerspLeadAux.nonneg_of_eps _ _ hH hstep
    unfold perspOut
    rw [PerspLeadAux.sub_out U a x.1, PerspLeadAux.inner_perp_eq U (a - x.1) u]
    have hneg : ⟪Uᗮ.starProjection (a - x.1), Uᗮ.starProjection u⟫
        = -⟪Uᗮ.starProjection (x.1 - a), Uᗮ.starProjection u⟫ := by
      rw [← neg_sub x.1 a, map_neg, inner_neg_left]
    rw [hneg]
    have hcs : ρ * ⟪U.starProjection x.1, U.starProjection u⟫
        ≤ ρ * (‖U.starProjection x.1‖ * ‖U.starProjection u‖) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hd.ρ_pos.le
    linarith
  · -- (5): the size of the minimiser, from the point `(0, lam)` of the cone
    have hy0 : ((0 : E), lam) ∈ perspCone Ecut lam := by
      refine ⟨le_refl lam, ?_⟩
      show lam⁻¹ • (0 : E) ∈ Ecut
      rw [smul_zero]
      exact hd.zero_mem
    have h5 := hmin _ hy0
    have hO0 : perspObj U M P B b ρ ω a ((0 : E), lam)
        = 1 / 2 * ‖Uᗮ.starProjection a‖ ^ 2 + ω / 2 * lam ^ 2 + lam * b := by
      have h1 : ‖Uᗮ.starProjection ((0 : E) - a)‖ = ‖Uᗮ.starProjection a‖ := by
        rw [zero_sub, map_neg, norm_neg]
      have h2 : ‖U.starProjection (0 : E)‖ = 0 := by
        rw [map_zero, norm_zero]
      have h3 : chiPen P B (M (lam⁻¹ • (0 : E))) = 0 := by
        rw [smul_zero]
        exact hchi_zero _ hd.M_zero
      unfold perspObj persp
      dsimp only
      rw [h1, h2, h3]
      ring
    rw [hO0] at h5
    unfold perspObj at h5
    have hJx : x.2 * b ≤ persp (fun w => b + chiPen P B (M w)) x := by
      show x.2 * b ≤ x.2 * (b + chiPen P B (M (x.2⁻¹ • x.1)))
      linarith [mul_nonneg hz0.le (hchi_nn (M (x.2⁻¹ • x.1)))]
    have hzb : 0 ≤ x.2 * b := mul_nonneg hz0.le hd.b_nonneg
    linarith

end BcoDim.Lib
