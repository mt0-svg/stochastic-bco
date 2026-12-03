/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Interfaces.Model.Link1
public import BcoDim.Oct30.Model.Extension
public import BcoDim.Oct30.Model.Compile
public import BcoDim.Oct30.Stage.Gauss.Transfer

@[expose] public section

/-!
# Lemma 4.8 of the paper: the ellipsoid `E''`, the loss `ε` and the second frame read from Theorem 4.7 of the paper

Its deterministic part. The first frame gives a centre `m₁`, the inverse factor
`S₁ = L₁⁻¹` and `r_z = 1.1 D₁`. The ellipsoid is
`E'' = {x : |x - m₁|²/18 + |S₁(x - m₁)|²/(2 r_z²) ≤ 1} = m₁ + T_E B₂`, written through a linear equivalence `R` with
`|R z|² = |z|²/18 + |S₁ z|²/(2 r_z²)` (`R` a square root of a positive definite operator), `T_E = R⁻¹`, so
`E'' = {x : |R(x - m₁)| ≤ 1}`.

* `|z| ≤ 3` and `|S₁ z| ≤ r_z` give `|R z| ≤ 1`.
* `|z| ≤ 3√2 |R z|` and `|S₁ z| ≤ √2 r_z |R z|`.
* `f2_symm_le`: `|T_E w| ≤ 3√2 |w|`; the loss `ε(w) = e(m₁ + T_E w)/c_E` (`f2Loss`, `e = ext f`,
  `c_E = 15√2/2`) is convex and `1`-Lipschitz on `ℝ^d` (`f2Loss_mem`: in `LossB d`), its minimum over the unit ball is
  `f(x°)/c_E`, at `w° = R(x° - m₁)` (`minB_f2Loss`).
* The read and the bill of a play of the second anchor: `physOracle_f2Loss` (a read of `ε` at `w` is a read of `f` at
  `x = m₁ + T_E(retr w)` plus `β(max 1 |x|)`, divided by `c_E`), `excess_f2_le` (the physical excess at `x` is at most
  `c_E` times the excess of `ε` at `w`).
* The second frame `(m, A, S)` of Theorem 4.7 of the paper for `ε` (in the coordinates `w`), on `LinkFrameOK`
  and `Link1Good`: `f2_cloud_le` (the cloud value bound `E F(W) ≤ f(x°) + 2 c_E h` for `F(y) = c_E e₂(m + A y)`,
  `e₂ = ext ε`), `f2_F_lip` (`F` is `c_E (5/2) (2/d)^{1/2}`-Lipschitz), `f2_centre_le` (`|m| ≤ 1 + h`), and the
  hypotheses of Lemma 7.4 of the paper when `2 c_E h ≤ 5 κ₂ G`. The depth bound: every point of the segment from
  `m₁` to `x°` lies at depth at most `max(D₁, (1 + ρ₀)^{1/2} D₁)` in the second frame, where `ρ₀` is the `ρ_v` of
  Theorem 4.7 of the paper at `v = 0`, computed in `f2_linkRho_zero`. The width bound is the form that Lemma 7.4
  of the paper reads.
-/

open MeasureTheory ProbabilityTheory Real Set Metric
open scoped RealInnerProductSpace

namespace BcoDim.Oct30.Count

open Anchor BcoDim.Oct30.Stage

variable {d : ℕ}

/-! ### The ellipsoid `E''` -/

/-- The operator `T = I/18 + S₁ᵀS₁/(2 r_z²)` of `E''`. -/
noncomputable def f2Op (S1 : Euc d →L[ℝ] Euc d) (rz : ℝ) : Euc d →L[ℝ] Euc d :=
  (1 / 18 : ℝ) • ContinuousLinearMap.id ℝ (Euc d) + (1 / (2 * rz ^ 2)) • (ContinuousLinearMap.adjoint S1 ∘L S1)

lemma f2Op_inner (S1 : Euc d →L[ℝ] Euc d) (rz : ℝ) (x y : Euc d) :
    ⟪f2Op S1 rz x, y⟫ = ⟪x, y⟫ / 18 + ⟪S1 x, S1 y⟫ / (2 * rz ^ 2) := by
  simp only [f2Op, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, inner_add_left, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left]
  ring

section Ellipsoid

variable {S1 : Euc d →L[ℝ] Euc d} {rz : ℝ} {R : Euc d ≃L[ℝ] Euc d}

/-- (b): `|z| ≤ 3√2 |R z|`. -/
lemma f2_norm_le (hR : ∀ z, ‖R z‖ ^ 2 = ‖z‖ ^ 2 / 18 + ‖S1 z‖ ^ 2 / (2 * rz ^ 2)) (z : Euc d) :
    ‖z‖ ≤ 3 * √2 * ‖R z‖ := by
  have h0 : 0 ≤ ‖S1 z‖ ^ 2 / (2 * rz ^ 2) := by positivity
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h : ‖z‖ ^ 2 ≤ (3 * √2 * ‖R z‖) ^ 2 := by
    rw [mul_pow, mul_pow, hs, hR]
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

/-- (c): `|T_E w| ≤ 3√2 |w|`. -/
lemma f2_symm_le (hR : ∀ z, ‖R z‖ ^ 2 = ‖z‖ ^ 2 / 18 + ‖S1 z‖ ^ 2 / (2 * rz ^ 2)) (w : Euc d) :
    ‖R.symm w‖ ≤ 3 * √2 * ‖w‖ := by
  simpa using f2_norm_le hR (R.symm w)

end Ellipsoid

/-! ### The loss `ε` of the second anchor -/

/-- `c_E = 15√2/2 = (5/2) · 3√2`. -/
noncomputable def f2cE : ℝ := 15 * √2 / 2

lemma f2cE_pos : 0 < f2cE := by unfold f2cE; positivity

lemma f2cE_eq : 5 / 2 * (3 * √2) = f2cE := by unfold f2cE; ring

/-- The loss `ε(w) = e(m₁ + T_E w)/c_E`, `e = ext f`, `T_E = R⁻¹`. -/
noncomputable def f2Loss (f : Euc d → ℝ) (m1 : Euc d) (R : Euc d ≃L[ℝ] Euc d) (w : Euc d) : ℝ :=
  ext f (m1 + R.symm w) / f2cE

lemma betaR_max_nonneg (x : Euc d) : 0 ≤ betaR (max 1 ‖x‖) := by
  have h1 : (1 : ℝ) ≤ max 1 ‖x‖ := le_max_left _ _
  have h2 : 0 ≤ (max 1 ‖x‖ - 1) ^ 2 / (2 * max 1 ‖x‖) := div_nonneg (sq_nonneg _) (by linarith)
  unfold betaR
  linarith

/-- `f ∘ retr ≤ ext f`. -/
lemma le_ext (f : Euc d → ℝ) (x : Euc d) : f (retr x) ≤ ext f x := by
  have := betaR_max_nonneg x
  unfold ext
  linarith

/-- The minimum over the ball at a minimiser. -/
lemma minB_eq_of_min {f : Euc d → ℝ} {xo : Euc d} (hxo : xo ∈ closedBall (0 : Euc d) 1)
    (hmin : ∀ x ∈ closedBall (0 : Euc d) 1, f xo ≤ f x) : minB f = f xo :=
  le_antisymm (csInf_le ⟨f xo, by rintro _ ⟨x, hx, rfl⟩; exact hmin x hx⟩ ⟨xo, hxo, rfl⟩)
    (le_csInf ⟨f xo, xo, hxo, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hmin x hx))

section Loss

variable {f : Euc d → ℝ} {m1 : Euc d} {S1 : Euc d →L[ℝ] Euc d} {rz : ℝ} {R : Euc d ≃L[ℝ] Euc d}

lemma f2Loss_convex (hf : f ∈ LossB d) : ConvexOn ℝ univ (f2Loss f m1 R) := by
  have hc := (ext_convex_lipschitz hf).1
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have e : m1 + R.symm (a • x + b • y) = a • (m1 + R.symm x) + b • (m1 + R.symm y) := by
    have hm : m1 = a • m1 + b • m1 := by rw [← add_smul, hab, one_smul]
    rw [map_add, map_smul, map_smul]
    conv_lhs => rw [hm]
    simp only [smul_add]
    abel
  have h := hc.2 (mem_univ (m1 + R.symm x)) (mem_univ (m1 + R.symm y)) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  unfold f2Loss
  rw [e]
  have hc0 := f2cE_pos
  rw [div_le_iff₀ hc0]
  calc ext f (a • (m1 + R.symm x) + b • (m1 + R.symm y))
      ≤ a * ext f (m1 + R.symm x) + b * ext f (m1 + R.symm y) := h
    _ = (a * (ext f (m1 + R.symm x) / f2cE) + b * (ext f (m1 + R.symm y) / f2cE)) * f2cE := by
        field_simp

lemma ext_lip (hf : f ∈ LossB d) (x y : Euc d) : |ext f x - ext f y| ≤ 5 / 2 * ‖x - y‖ := by
  have h := (ext_convex_lipschitz hf).2.dist_le_mul x y
  rw [Real.dist_eq, dist_eq_norm] at h
  have hK : (((5 / 2 : NNReal)) : ℝ) = 5 / 2 := by norm_num
  rwa [hK] at h

lemma f2Loss_lip (hf : f ∈ LossB d) (hR : ∀ z, ‖R z‖ ^ 2 = ‖z‖ ^ 2 / 18 + ‖S1 z‖ ^ 2 / (2 * rz ^ 2))
    (x y : Euc d) : |f2Loss f m1 R x - f2Loss f m1 R y| ≤ ‖x - y‖ := by
  have h1 := ext_lip hf (m1 + R.symm x) (m1 + R.symm y)
  have h2 : ‖m1 + R.symm x - (m1 + R.symm y)‖ ≤ 3 * √2 * ‖x - y‖ := by
    rw [add_sub_add_left_eq_sub, ← map_sub]
    exact f2_symm_le hR (x - y)
  have hc0 := f2cE_pos
  unfold f2Loss
  rw [← sub_div, abs_div, abs_of_pos hc0, div_le_iff₀ hc0, ← f2cE_eq]
  nlinarith [norm_nonneg (x - y)]

/-- (c): `ε ∈ LossB d`. -/
theorem f2Loss_mem (hf : f ∈ LossB d) (hR : ∀ z, ‖R z‖ ^ 2 = ‖z‖ ^ 2 / 18 + ‖S1 z‖ ^ 2 / (2 * rz ^ 2)) :
    f2Loss f m1 R ∈ LossB d := by
  refine ⟨(f2Loss_convex hf).subset (subset_univ _) (convex_closedBall _ _), ?_⟩
  refine (LipschitzWith.of_dist_le_mul fun x y => ?_).lipschitzOnWith
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
  exact f2Loss_lip hf hR x y

lemma f2Loss_ge {xo : Euc d} (hmin : ∀ x ∈ closedBall (0 : Euc d) 1, f xo ≤ f x) (w : Euc d) :
    f xo / f2cE ≤ f2Loss f m1 R w := by
  unfold f2Loss
  exact div_le_div_of_nonneg_right ((hmin _ (retr_mem _)).trans (le_ext f _)) f2cE_pos.le

lemma f2Loss_at {xo : Euc d} (hxo : xo ∈ closedBall (0 : Euc d) 1) : f2Loss f m1 R (R (xo - m1)) = f xo / f2cE := by
  unfold f2Loss
  rw [ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel, ext_of_norm_le f (mem_closedBall_zero_iff.1 hxo)]

/-- (c): the minimum of `ε` over the unit ball is `f(x°)/c_E`, when `w° = R(x° - m₁)` is in the ball. -/
theorem minB_f2Loss {xo : Euc d} (hxo : xo ∈ closedBall (0 : Euc d) 1)
    (hmin : ∀ x ∈ closedBall (0 : Euc d) 1, f xo ≤ f x) (hw : ‖R (xo - m1)‖ ≤ 1) :
    minB (f2Loss f m1 R) = f xo / f2cE := by
  rw [← f2Loss_at (m1 := m1) (R := R) hxo]
  exact minB_eq_of_min (mem_closedBall_zero_iff.2 hw) fun x _ => by
    rw [f2Loss_at hxo]
    exact f2Loss_ge hmin x

/-- The read of the second anchor: a read of `ε` at `w` is a read of `f` at `x = m₁ + T_E(retr w)` plus the known
`β(max 1 |x|)`, divided by `c_E`. -/
lemma physOracle_f2Loss (w : Euc d) :
    physOracle (f2Loss f m1 R) w =
      (physOracle f (m1 + R.symm (retr w)) + betaR (max 1 ‖m1 + R.symm (retr w)‖)) / f2cE := rfl

/-- The bill of the second anchor: the physical excess of a play at `x = m₁ + T_E(retr w)` is at most `c_E` times
the excess of `ε` at `w`. -/
theorem excess_f2_le {xo : Euc d} (hxo : xo ∈ closedBall (0 : Euc d) 1)
    (hmin : ∀ x ∈ closedBall (0 : Euc d) 1, f xo ≤ f x) (hw : ‖R (xo - m1)‖ ≤ 1) (w : Euc d) :
    excess f (m1 + R.symm (retr w)) ≤ f2cE * excess (f2Loss f m1 R) w := by
  unfold excess
  rw [minB_f2Loss hxo hmin hw, minB_eq_of_min hxo hmin]
  have h := le_ext f (m1 + R.symm (retr w))
  have hc0 := f2cE_pos
  unfold f2Loss
  rw [mul_sub, mul_div_cancel₀ _ hc0.ne', mul_div_cancel₀ _ hc0.ne']
  linarith

end Loss

/-! ### The second frame -/

/-- Jensen for a Gaussian cloud: `g(m) ≤ E g(m + A W)` for `g` convex and Lipschitz on `ℝ^d`. -/
lemma le_integral_cloud {g : Euc d → ℝ} {K : ℝ} (hK : 0 ≤ K) (hc : ConvexOn ℝ univ g)
    (hl : ∀ x y, |g x - g y| ≤ K * ‖x - y‖) (m : Euc d) (A : L d) :
    g m ≤ ∫ w, g (m + A w) ∂(gam d) := by
  set F : Euc d → ℝ := fun w => g (m + A w) with hF
  have hFl : ∀ x y, |F x - F y| ≤ K * ‖A‖ * ‖x - y‖ := fun x y => by
    refine (hl _ _).trans ?_
    rw [add_sub_add_left_eq_sub, ← map_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (A.le_opNorm _) hK
  have hFc : ConvexOn ℝ univ F := by
    have h1 := (hc.translate_right m).comp_linearMap (A : Euc d →ₗ[ℝ] Euc d)
    exact ⟨convex_univ, fun x _ y _ a b ha hb hab => h1.2 trivial trivial ha hb hab⟩
  have hint : Integrable F (gam d) := by
    simpa using integrable_comp_affine (mul_nonneg hK (norm_nonneg A)) hFl 0 1
  have h := hFc.map_integral_le (f := fun y : Euc d => y) (μ := gam d)
    (continuous_of_lip hFl).continuousOn isClosed_univ (ae_of_all _ fun _ => mem_univ _)
    IsGaussian.integrable_id hint
  rw [integral_id_stdGaussian] at h
  have h0 : F 0 = g m := by simp [hF]
  rw [h0] at h
  exact h

/-- On `LinkFrameOK`, the factor has `|A y| ≤ (2/d)^{1/2} |y|`. -/
lemma linkFrameOK_norm_A_le {k : LGConst} {h : ℝ} {fr : LinkFrame d} (hok : LinkFrameOK k h fr) (y : Euc d) :
    ‖fr.2.1 y‖ ≤ √(2 / d) * ‖y‖ := by
  have hadj : ‖ContinuousLinearMap.adjoint fr.2.1‖ ≤ √(2 / d) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    have h1 := hok.1.1 x
    have h2 : (√(2 / (d : ℝ)) * ‖x‖) ^ 2 = 2 / d * ‖x‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h2 ▸ h1)
  have hA : ‖fr.2.1‖ ≤ √(2 / d) := by
    rwa [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint fr.2.1]
  exact (fr.2.1.le_opNorm y).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg y))

section Frame

variable {f : Euc d → ℝ} {m1 : Euc d} {S1 : Euc d →L[ℝ] Euc d} {rz : ℝ} {R : Euc d ≃L[ℝ] Euc d}
  {k : LGConst} {C : ℝ} {a : ℕ} {h : ℝ} {fr : LinkFrame d}

/-- The loss of the second frame in its coordinates: `F(y) = c_E e₂(m + A y)`, `e₂ = ext ε`. In the coordinates `x`
this is `E₂(m⋆ + L⋆ y)` with `m⋆ = m₁ + T_E m`, `L⋆ = T_E A`. -/
noncomputable def f2F (f : Euc d → ℝ) (m1 : Euc d) (R : Euc d ≃L[ℝ] Euc d) (fr : LinkFrame d) (y : Euc d) : ℝ :=
  f2cE * ext (f2Loss f m1 R) (fr.1 + fr.2.1 y)

variable {xo : Euc d}

/-- (2a): the cloud of the second frame, `E F(W) ≤ f(x°) + 2 c_E h`. -/
theorem f2_cloud_le (hxo : xo ∈ closedBall (0 : Euc d) 1)
    (hg : Link1Good k C a h (f2Loss f m1 R) (R (xo - m1)) 0 fr) :
    ∫ y, f2F f m1 R fr y ∂(gam d) ≤ f xo + 2 * f2cE * h := by
  have h1 := hg.1
  rw [f2Loss_at hxo] at h1
  have hc0 := f2cE_pos
  unfold f2F
  rw [integral_const_mul]
  have e : f2cE * (f xo / f2cE + 2 * h) = f xo + 2 * f2cE * h := by field_simp
  rw [← e]
  exact mul_le_mul_of_nonneg_left (by linarith) hc0.le

/-- The centre of the second frame: `|m| ≤ 1 + h` (Jensen, then the growth of `e₂` outside the ball). -/
theorem f2_centre_le (hf : f ∈ LossB d) (hR : ∀ z, ‖R z‖ ^ 2 = ‖z‖ ^ 2 / 18 + ‖S1 z‖ ^ 2 / (2 * rz ^ 2))
    (hxo : xo ∈ closedBall (0 : Euc d) 1) (hmin : ∀ x ∈ closedBall (0 : Euc d) 1, f xo ≤ f x)
    (hg : Link1Good k C a h (f2Loss f m1 R) (R (xo - m1)) 0 fr) : ‖fr.1‖ ≤ 1 + h := by
  have hε := f2Loss_mem (m1 := m1) hf hR
  have hJ := le_integral_cloud (by norm_num) (ext_convex_lipschitz hε).1 (ext_lip hε) fr.1 fr.2.1
  have h1 := hg.1
  rw [f2Loss_at hxo] at h1
  have hge := f2Loss_ge (m1 := m1) (R := R) hmin (retr fr.1)
  rcases le_or_gt ‖fr.1‖ 1 with hm | hm
  · have hle := le_ext (f2Loss f m1 R) fr.1
    linarith
  · have h4 := (radialExtFacts d (f2Loss f m1 R) hε).2.2.2 fr.1 hm.le
    linarith

/-- `ρ_v` of link 1 for `ε` at `v = 0`: `η n₁ (2/5) (e(m₁) - f(x°))/(c_E F_max)`. -/
theorem f2_linkRho_zero (hxo : xo ∈ closedBall (0 : Euc d) 1) (hw : ‖R (xo - m1)‖ ≤ 1) :
    linkRho k h (f2Loss f m1 R) (R (xo - m1)) 0 =
      (anchorPar k d (anchorHorizon k d h)).eta * anchorHorizon k d h * (2 / 5 * ((ext f m1 - f xo) / f2cE)) /
        (anchorPar k d (anchorHorizon k d h)).Fmax := by
  unfold linkRho anchorLoss
  rw [ext_of_norm_le _ (by simp), ext_of_norm_le _ hw, f2Loss_at hxo]
  unfold f2Loss
  rw [map_zero, add_zero]
  congr 2
  ring

end Frame

end BcoDim.Oct30.Count
