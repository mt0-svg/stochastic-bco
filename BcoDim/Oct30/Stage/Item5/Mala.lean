/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Stage.Item5.Metro
public import BcoDim.Oct30.Stage.Item5.Kernel

@[expose] public section

/-!
# Item 5 of Lemma 5.6 of the paper: the adjusted proposal on standard coordinates (for the defect bound)

On standard coordinates the target is `e^{-F(u)} N(0, I)(du)` with `F` convex, `L_F`-smooth, `‖∇F‖ ≤ ℓ_F`. The
proposal `y = (1 - τ) u - τ ∇F(u) + β ξ`, `β = √(τ(2 - τ))`, is `ystep` with the shift `v = -(τ/β) ∇F`
(`ystep_vT`). Its log acceptance ratio is `F(u) - F(y) + κ(⟨∇F(u), y - (1-τ)u⟩ - ⟨∇F(y), u - (1-τ)y⟩)
+ (τκ/2)(‖∇F(u)‖² - ‖∇F(y)‖²)`, `κ = τ/β² = 1/(2 - τ)` (`mlp_ratio`), at most
`(L_F/4)‖y - u‖² + τ ‖y - u‖ (2ℓ_F + L_F ‖u‖ + L_F ℓ_F)` (`ratio_bound`: the trapezoid rule for `F` and the
Lipschitz gradient, no third derivative). With `‖y - u‖ ≤ √τ c₀ (1 + ‖u‖ + ‖ξ‖)` this gives the Metropolis defect
`C e^{-F_lo - log Z} τ^{3/2} K M₃` (`mala_defect`).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BcoDim.Oct30.Stage

open BcoDim.Oct30.Count

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- `β = √(τ(2 - τ))`, so that `(1 - τ)² + β² = 1`. -/
noncomputable def betaT (τ : ℝ) : ℝ := √(τ * (2 - τ))

theorem betaT_sq {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 2) : betaT τ ^ 2 = τ * (2 - τ) :=
  Real.sq_sqrt (mul_nonneg h0 (by linarith))

theorem betaT_pos {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 2) : 0 < betaT τ :=
  Real.sqrt_pos.2 (mul_pos h0 (by linarith))

theorem rot_betaT {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 2) : (1 - τ) ^ 2 + betaT τ ^ 2 = 1 := by
  rw [betaT_sq h0 h1]; ring

theorem betaT_le {τ : ℝ} (h0 : 0 ≤ τ) : betaT τ ≤ √2 * √τ := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- The mean shift `v(u) = -(τ/β) G(u)` of the adjusted proposal. -/
noncomputable def vT (G : E → E) (τ : ℝ) (u : E) : E := (-(τ / betaT τ)) • G u

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ystep_vT (G : E → E) {τ : ℝ} (hβ : betaT τ ≠ 0) (u ξ : E) :
    ystep (1 - τ) (betaT τ) (vT G τ) u ξ = (1 - τ) • u - τ • G u + betaT τ • ξ := by
  have e : betaT τ * -(τ / betaT τ) = -τ := by field_simp
  rw [ystep, vT, smul_add, smul_smul, e, neg_smul]
  abel

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The log acceptance ratio of the adjusted proposal. -/
theorem mlp_ratio (F : E → ℝ) (G : E → E) {a β τ : ℝ} (hβ : β ≠ 0) (lZ : ℝ) (y u : E) :
    mlp a β (fun w => -F w - lZ) (fun w => (-(τ / β)) • G w) (y, u) -
        mlp a β (fun w => -F w - lZ) (fun w => (-(τ / β)) • G w) (u, y) =
      F u - F y + τ / β ^ 2 * (⟪G u, y - a • u⟫ - ⟪G y, u - a • y⟫) +
        τ * (τ / β ^ 2) / 2 * (‖G u‖ ^ 2 - ‖G y‖ ^ 2) := by
  simp only [mlp, real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The log acceptance ratio is `O(‖y - u‖² + τ ‖y - u‖ (1 + ‖u‖))`, by the trapezoid rule. -/
theorem ratio_bound {F : E → ℝ} {G : E → E} {LF ℓF : ℝ} (hF : FirstOrder F G LF) (hLF : 0 < LF)
    (hG : ∀ u, ‖G u‖ ≤ ℓF) {τ κ : ℝ} (hτ0 : 0 ≤ τ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hκ : |κ - 1 / 2| ≤ τ / 2)
    (u y : E) :
    |F u - F y + κ * (⟪G u, y - (1 - τ) • u⟫ - ⟪G y, u - (1 - τ) • y⟫) + τ * κ / 2 * (‖G u‖ ^ 2 - ‖G y‖ ^ 2)| ≤
      LF / 4 * ‖y - u‖ ^ 2 + τ * ‖y - u‖ * (2 * ℓF + LF * ‖u‖ + LF * ℓF) := by
  have hℓ : 0 ≤ ℓF := (norm_nonneg _).trans (hG 0)
  have c1 := hF.convex u y
  have c2 := hF.convex y u
  have d1 := hF.descent u y
  have d2 := hF.descent y u
  have hlip : ‖G u - G y‖ ≤ LF * ‖y - u‖ := by
    rw [norm_sub_rev y u]; exact hF.norm_sub_le hLF u y
  have e3 : ⟪G y, u - y⟫ = -⟪G y, y - u⟫ := by rw [← inner_neg_right, neg_sub]
  rw [norm_sub_rev u y, e3] at d2
  rw [e3] at c2
  have e1 : ⟪G u, y - (1 - τ) • u⟫ = ⟪G u, y - u⟫ + τ * ⟪G u, u⟫ := by
    rw [show y - (1 - τ) • u = (y - u) + τ • u by rw [sub_smul, one_smul]; abel, inner_add_right,
      real_inner_smul_right]
  have e2 : ⟪G y, u - (1 - τ) • y⟫ = -⟪G y, y - u⟫ + τ * ⟪G y, y⟫ := by
    rw [show u - (1 - τ) • y = -(y - u) + τ • y by rw [sub_smul, one_smul]; abel, inner_add_right,
      real_inner_smul_right, inner_neg_right]
  have hS : |⟪G u, y - u⟫ + ⟪G y, y - u⟫| ≤ 2 * ℓF * ‖y - u‖ := by
    have h1 := (abs_real_inner_le_norm (G u) (y - u)).trans
      (mul_le_mul_of_nonneg_right (hG u) (norm_nonneg _))
    have h2 := (abs_real_inner_le_norm (G y) (y - u)).trans
      (mul_le_mul_of_nonneg_right (hG y) (norm_nonneg _))
    have := abs_add_le ⟪G u, y - u⟫ ⟪G y, y - u⟫
    linarith
  have hP : |⟪G u, u⟫ - ⟪G y, y⟫| ≤ LF * ‖y - u‖ * ‖u‖ + ℓF * ‖y - u‖ := by
    have e : ⟪G u, u⟫ - ⟪G y, y⟫ = ⟪G u - G y, u⟫ - ⟪G y, y - u⟫ := by
      rw [inner_sub_left, inner_sub_right]; ring
    rw [e]
    have h1 := (abs_real_inner_le_norm (G u - G y) u).trans
      (mul_le_mul_of_nonneg_right hlip (norm_nonneg _))
    have h2 := (abs_real_inner_le_norm (G y) (y - u)).trans
      (mul_le_mul_of_nonneg_right (hG y) (norm_nonneg _))
    have := abs_sub (⟪G u - G y, u⟫) (⟪G y, y - u⟫)
    linarith
  have hQ : |‖G u‖ ^ 2 - ‖G y‖ ^ 2| ≤ LF * ‖y - u‖ * (2 * ℓF) := by
    have e : ‖G u‖ ^ 2 - ‖G y‖ ^ 2 = ⟪G u - G y, G u + G y⟫ := by
      rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm (G u) (G y)]
      ring
    rw [e]
    have h3 : ‖G u + G y‖ ≤ 2 * ℓF := by
      have := norm_add_le (G u) (G y); linarith [hG u, hG y]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hlip h3 (norm_nonneg _) (by positivity))
  have hT : |F y - F u - (⟪G u, y - u⟫ + ⟪G y, y - u⟫) / 2| ≤ LF / 4 * ‖y - u‖ ^ 2 :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have hexpr : F u - F y + κ * (⟪G u, y - (1 - τ) • u⟫ - ⟪G y, u - (1 - τ) • y⟫) +
      τ * κ / 2 * (‖G u‖ ^ 2 - ‖G y‖ ^ 2) =
      -(F y - F u - (⟪G u, y - u⟫ + ⟪G y, y - u⟫) / 2) + (κ - 1 / 2) * (⟪G u, y - u⟫ + ⟪G y, y - u⟫) +
        κ * τ * (⟪G u, u⟫ - ⟪G y, y⟫) + τ * κ / 2 * (‖G u‖ ^ 2 - ‖G y‖ ^ 2) := by
    rw [e1, e2]; ring
  rw [hexpr]
  have h1 : |(κ - 1 / 2) * (⟪G u, y - u⟫ + ⟪G y, y - u⟫)| ≤ τ / 2 * (2 * ℓF * ‖y - u‖) := by
    rw [abs_mul]; exact mul_le_mul hκ hS (abs_nonneg _) (by positivity)
  have h2 : |κ * τ * (⟪G u, u⟫ - ⟪G y, y⟫)| ≤ τ * (LF * ‖y - u‖ * ‖u‖ + ℓF * ‖y - u‖) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hκ0 hτ0)]
    exact mul_le_mul (by nlinarith) hP (abs_nonneg _) hτ0
  have h3 : |τ * κ / 2 * (‖G u‖ ^ 2 - ‖G y‖ ^ 2)| ≤ τ / 2 * (LF * ‖y - u‖ * (2 * ℓF)) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (by nlinarith) hQ (abs_nonneg _) (by positivity)
  have t1 := abs_add_le (-(F y - F u - (⟪G u, y - u⟫ + ⟪G y, y - u⟫) / 2) +
    (κ - 1 / 2) * (⟪G u, y - u⟫ + ⟪G y, y - u⟫) + κ * τ * (⟪G u, u⟫ - ⟪G y, y⟫))
    (τ * κ / 2 * (‖G u‖ ^ 2 - ‖G y‖ ^ 2))
  have t2 := abs_add_le (-(F y - F u - (⟪G u, y - u⟫ + ⟪G y, y - u⟫) / 2) +
    (κ - 1 / 2) * (⟪G u, y - u⟫ + ⟪G y, y - u⟫)) (κ * τ * (⟪G u, u⟫ - ⟪G y, y⟫))
  have t3 := abs_add_le (-(F y - F u - (⟪G u, y - u⟫ + ⟪G y, y - u⟫) / 2))
    ((κ - 1 / 2) * (⟪G u, y - u⟫ + ⟪G y, y - u⟫))
  rw [abs_neg] at t3
  linarith

/-- `(1 + x + y)³ ≤ 9 (1 + x³ + y³)` for `x, y ≥ 0`. -/
theorem cube_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : (1 + x + y) ^ 3 ≤ 9 * (1 + x ^ 3 + y ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg zero_le_one hx) (sq_nonneg (1 - x)),
    mul_nonneg (add_nonneg zero_le_one hy) (sq_nonneg (1 - y)), mul_nonneg (add_nonneg hx hy) (sq_nonneg (x - y)),
    mul_nonneg (add_nonneg (add_nonneg zero_le_one hx) hy) (sq_nonneg (1 - x)),
    mul_nonneg (add_nonneg (add_nonneg zero_le_one hx) hy) (sq_nonneg (1 - y)),
    mul_nonneg (add_nonneg (add_nonneg zero_le_one hx) hy) (sq_nonneg (x - y))]

theorem integrable_lin2 :
    Integrable (fun p : E × E => 1 + ‖p.1‖ + ‖p.2‖) ((stdGaussian E).prod (stdGaussian E)) := by
  have hn : Integrable (fun x : E => ‖x‖) (stdGaussian E) := integrable_norm_of_sq (integrable_norm_pow_std 2)
  exact ((integrable_const 1).add (hn.comp_fst _)).add (hn.comp_snd _)

theorem integrable_cube2 :
    Integrable (fun p : E × E => (1 + ‖p.1‖ + ‖p.2‖) ^ 3) ((stdGaussian E).prod (stdGaussian E)) := by
  have h3 : Integrable (fun x : E => ‖x‖ ^ 3) (stdGaussian E) := integrable_norm_pow_std 3
  refine Integrable.mono' ((((integrable_const 1).add (h3.comp_fst _)).add (h3.comp_snd _)).const_mul 9)
    (((continuous_const.add continuous_fst.norm).add continuous_snd.norm).pow 3).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact cube_le (norm_nonneg _) (norm_nonneg _)

/-- `c₀ = 1 + ℓ_F + √2`. -/
noncomputable def malaC0 (ℓF : ℝ) : ℝ := 1 + ℓF + √2

/-- The constant of the Metropolis defect. -/
noncomputable def malaK (LF ℓF : ℝ) : ℝ := LF / 4 * malaC0 ℓF ^ 3 + malaC0 ℓF ^ 2 * (2 * ℓF + LF * ℓF + LF)

/-- `E (1 + ‖u‖ + ‖ξ‖)³` under `N(0, I) ⊗ N(0, I)`. -/
noncomputable def malaM3 : ℝ :=
  ∫ p : E × E, (1 + ‖p.1‖ + ‖p.2‖) ^ 3 ∂((stdGaussian E).prod (stdGaussian E))

theorem malaK_nonneg {LF ℓF : ℝ} (h1 : 0 ≤ LF) (h2 : 0 ≤ ℓF) : 0 ≤ malaK LF ℓF := by
  have : 0 ≤ malaC0 ℓF := by unfold malaC0; positivity
  unfold malaK
  positivity

omit [BorelSpace E] in
theorem malaM3_nonneg : 0 ≤ malaM3 (E := E) :=
  integral_nonneg fun p => by positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The step of the adjusted proposal: `‖y - u‖ ≤ √τ c₀ (1 + ‖u‖ + ‖ξ‖)`. -/
theorem norm_ystep_sub_le {G : E → E} {ℓF : ℝ} (hG : ∀ u, ‖G u‖ ≤ ℓF) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (u ξ : E) : ‖ystep (1 - τ) (betaT τ) (vT G τ) u ξ - u‖ ≤ √τ * (malaC0 ℓF * (1 + ‖u‖ + ‖ξ‖)) := by
  have hβ := betaT_pos hτ0 (by linarith)
  have hℓ : 0 ≤ ℓF := (norm_nonneg _).trans (hG 0)
  have hsτ := Real.sqrt_nonneg τ
  have hsτ2 : √τ ^ 2 = τ := Real.sq_sqrt hτ0.le
  have hsτ1 : √τ ≤ 1 := Real.sqrt_le_one.2 hτ1
  have hτs : τ ≤ √τ := by nlinarith
  have hs2 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  rw [ystep_vT G hβ.ne', show (1 - τ) • u - τ • G u + betaT τ • ξ - u = -(τ • u) - τ • G u + betaT τ • ξ by
    rw [sub_smul, one_smul]; abel]
  have h1 : ‖-(τ • u) - τ • G u + betaT τ • ξ‖ ≤ τ * ‖u‖ + τ * ℓF + betaT τ * ‖ξ‖ := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) ?_))
      (le_of_eq ?_))
    · rw [norm_neg, norm_smul, Real.norm_of_nonneg hτ0.le]
    · rw [norm_smul, Real.norm_of_nonneg hτ0.le]; exact mul_le_mul_of_nonneg_left (hG u) hτ0.le
    · rw [norm_smul, Real.norm_of_nonneg hβ.le]
  have h2 := mul_le_mul_of_nonneg_right (betaT_le hτ0.le) (norm_nonneg ξ)
  have hu := norm_nonneg u
  have hξ := norm_nonneg ξ
  have h3 : τ * ‖u‖ + τ * ℓF + √2 * √τ * ‖ξ‖ ≤ √τ * (‖u‖ + ℓF + √2 * ‖ξ‖) := by
    nlinarith [mul_le_mul_of_nonneg_right hτs hu, mul_le_mul_of_nonneg_right hτs hℓ]
  have h4 : ‖u‖ + ℓF + √2 * ‖ξ‖ ≤ malaC0 ℓF * (1 + ‖u‖ + ‖ξ‖) := by
    unfold malaC0
    nlinarith [mul_nonneg hℓ hu, mul_nonneg hs2 hu, mul_nonneg hℓ hξ]
  nlinarith [mul_le_mul_of_nonneg_left h4 hsτ]

/-- The Metropolis defect of the adjusted proposal: `C e^{-F_lo - log Z} τ^{3/2} K M₃`. -/
theorem mala_defect {F : E → ℝ} {G : E → E} {LF ℓF : ℝ} (hF : FirstOrder F G LF) (hLF : 0 < LF)
    (hG : ∀ u, ‖G u‖ ≤ ℓF) (hFm : Measurable F) (hGm : Measurable G) {Flo : ℝ} (hlo : ∀ u, Flo ≤ F u)
    (lZ : ℝ) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {C : ℝ} (hC : 0 ≤ C) {H : E → ℝ} (hH : LipR C H) :
    |∫ q, Real.exp (mlp (1 - τ) (betaT τ) (fun w => -F w - lZ) (vT G τ) q) * (H q.2 - H q.1)
        ∂jlaw (1 - τ) (betaT τ)| ≤
      C * (Real.exp (-Flo - lZ) * (τ * √τ * (malaK LF ℓF * malaM3 (E := E)))) := by
  have hβ := betaT_pos hτ0 (by linarith)
  have hβ0 := hβ.ne'
  have hβ2 := betaT_sq hτ0.le (by linarith : τ ≤ 2)
  have hℓ : 0 ≤ ℓF := (norm_nonneg _).trans (hG 0)
  have hsτ := Real.sqrt_nonneg τ
  have hsτ2 : √τ ^ 2 = τ := Real.sq_sqrt hτ0.le
  have hsτ1 : √τ ≤ 1 := Real.sqrt_le_one.2 hτ1
  have hτs : τ ≤ √τ := by nlinarith
  have hs2 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  have hc0 : 0 ≤ malaC0 ℓF := by unfold malaC0; positivity
  -- the step
  have hd : ∀ u ξ, ‖ystep (1 - τ) (betaT τ) (vT G τ) u ξ - u‖ ≤ √τ * (malaC0 ℓF * (1 + ‖u‖ + ‖ξ‖)) :=
    norm_ystep_sub_le hG hτ0 hτ1
  -- the log acceptance ratio
  have h2τ : 1 ≤ 2 - τ := by linarith
  have hκe : τ / betaT τ ^ 2 = 1 / (2 - τ) := by rw [hβ2]; field_simp
  have hκ0 : 0 ≤ τ / betaT τ ^ 2 := by positivity
  have hκ1 : τ / betaT τ ^ 2 ≤ 1 := by rw [hκe, div_le_one (by linarith)]; linarith
  have hκ : |τ / betaT τ ^ 2 - 1 / 2| ≤ τ / 2 := by
    have e : 1 / (2 - τ) - 1 / 2 = τ / (2 * (2 - τ)) := by field_simp; ring
    rw [hκe, e, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hv : vT G τ = fun w => (-(τ / betaT τ)) • G w := rfl
  have hr : ∀ u ξ, |mlp (1 - τ) (betaT τ) (fun w => -F w - lZ) (vT G τ) (ystep (1 - τ) (betaT τ) (vT G τ) u ξ, u) -
      mlp (1 - τ) (betaT τ) (fun w => -F w - lZ) (vT G τ) (u, ystep (1 - τ) (betaT τ) (vT G τ) u ξ)| *
        ‖ystep (1 - τ) (betaT τ) (vT G τ) u ξ - u‖ ≤
      τ * √τ * (malaK LF ℓF * (1 + ‖u‖ + ‖ξ‖) ^ 3) := by
    intro u ξ
    obtain ⟨y, hy⟩ : ∃ y, y = ystep (1 - τ) (betaT τ) (vT G τ) u ξ := ⟨_, rfl⟩
    rw [← hy]
    have hdy := hd u ξ
    rw [← hy] at hdy
    rw [hv, mlp_ratio F G hβ0 lZ y u]
    have hrat := ratio_bound hF hLF hG hτ0.le hκ0 hκ1 hκ u y
    obtain ⟨s, hs⟩ : ∃ s, s = 1 + ‖u‖ + ‖ξ‖ := ⟨_, rfl⟩
    rw [← hs] at hdy ⊢
    have hs1 : 1 ≤ s := by rw [hs]; linarith [norm_nonneg u, norm_nonneg ξ]
    have hD0 := norm_nonneg (y - u)
    have hA0 : 0 ≤ malaC0 ℓF * s := by positivity
    have p2 : ‖y - u‖ ^ 2 ≤ τ * (malaC0 ℓF * s) ^ 2 := by
      have := pow_le_pow_left₀ hD0 hdy 2
      rwa [mul_pow, hsτ2] at this
    have p3 : ‖y - u‖ ^ 3 ≤ τ * √τ * (malaC0 ℓF * s) ^ 3 := by
      have := pow_le_pow_left₀ hD0 hdy 3
      rwa [mul_pow, show √τ ^ 3 = τ * √τ by rw [pow_succ, hsτ2]] at this
    have hW : 2 * ℓF + LF * ‖u‖ + LF * ℓF ≤ (2 * ℓF + LF * ℓF + LF) * s := by
      rw [hs]; nlinarith [norm_nonneg u, norm_nonneg ξ, mul_nonneg hLF.le (norm_nonneg ξ),
        mul_nonneg hℓ (norm_nonneg u), mul_nonneg hℓ (norm_nonneg ξ), mul_nonneg (mul_nonneg hLF.le hℓ) (norm_nonneg u),
        mul_nonneg (mul_nonneg hLF.le hℓ) (norm_nonneg ξ)]
    have hW0 : 0 ≤ 2 * ℓF + LF * ‖u‖ + LF * ℓF := by positivity
    calc _ ≤ (LF / 4 * ‖y - u‖ ^ 2 + τ * ‖y - u‖ * (2 * ℓF + LF * ‖u‖ + LF * ℓF)) * ‖y - u‖ :=
          mul_le_mul_of_nonneg_right hrat hD0
      _ = LF / 4 * ‖y - u‖ ^ 3 + τ * ‖y - u‖ ^ 2 * (2 * ℓF + LF * ‖u‖ + LF * ℓF) := by ring
      _ ≤ LF / 4 * (τ * √τ * (malaC0 ℓF * s) ^ 3) +
            τ * (τ * (malaC0 ℓF * s) ^ 2) * ((2 * ℓF + LF * ℓF + LF) * s) :=
          add_le_add (mul_le_mul_of_nonneg_left p3 (by positivity))
            (mul_le_mul (mul_le_mul_of_nonneg_left p2 hτ0.le) hW hW0 (by positivity))
      _ ≤ LF / 4 * (τ * √τ * (malaC0 ℓF * s) ^ 3) +
            τ * (√τ * (malaC0 ℓF * s) ^ 2) * ((2 * ℓF + LF * ℓF + LF) * s) := by
          gcongr
      _ = τ * √τ * (malaK LF ℓF * s ^ 3) := by unfold malaK; ring
  -- the Metropolis defect
  have hlW : Measurable fun w => -F w - lZ := hFm.neg.sub_const lZ
  have hvm : Measurable (vT G τ) := hGm.const_smul _
  have hB₁ : Integrable (fun p : E × E => √τ * (malaC0 ℓF * (1 + ‖p.1‖ + ‖p.2‖)))
      ((stdGaussian E).prod (stdGaussian E)) := (integrable_lin2.const_mul _).const_mul _
  have hB₂ : Integrable (fun p : E × E => τ * √τ * (malaK LF ℓF * (1 + ‖p.1‖ + ‖p.2‖) ^ 3))
      ((stdGaussian E).prod (stdGaussian E)) := (integrable_cube2.const_mul _).const_mul _
  have := mh_defect (rot_betaT hτ0.le (by linarith)) hβ hlW hvm
    (fun u => Real.exp_le_exp.2 (show -F u - lZ ≤ -Flo - lZ by linarith [hlo u])) hB₁ hB₂ hd hr hC hH
  rwa [integral_const_mul, integral_const_mul] at this

/-- The noise scales: `√(2τ) - √(τ(2 - τ)) ≤ τ^{3/2}`. -/
theorem sqrt_two_mul_sub_betaT_le {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 2) : √2 * √τ - betaT τ ≤ τ * √τ := by
  have hs := Real.sqrt_nonneg τ
  have hs2 : √τ ^ 2 = τ := Real.sq_sqrt h0
  have h22 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h21 : 1 ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hβ0 : 0 ≤ betaT τ := Real.sqrt_nonneg _
  have hβ2 := betaT_sq h0 h1
  have e : (√2 * √τ - betaT τ) * (√2 * √τ + betaT τ) = τ ^ 2 := by
    rw [show (√2 * √τ - betaT τ) * (√2 * √τ + betaT τ) = √2 ^ 2 * √τ ^ 2 - betaT τ ^ 2 by ring, h22, hs2, hβ2]
    ring
  have e3 : τ * √τ * √τ = τ ^ 2 := by rw [mul_assoc, ← sq, hs2]; ring
  have hA : √τ ≤ √2 * √τ + betaT τ := by nlinarith [mul_le_mul_of_nonneg_right h21 hs]
  by_contra hne
  replace hne := not_le.1 hne
  have hτs := mul_nonneg h0 hs
  have hpos : 0 < √2 * √τ + betaT τ := by linarith
  nlinarith [mul_lt_mul_of_pos_right hne hpos, mul_le_mul_of_nonneg_left hA hτs]

/-- The unadjusted step on standard coordinates: `u ↦ (1 - τ) u - τ G(u) + √(2τ) ξ`. -/
noncomputable def ulaU (G : E → E) (τ : ℝ) (u ξ : E) : E := (1 - τ) • u - τ • G u + (√2 * √τ) • ξ

/-- The defect of the unadjusted step against `e^{-F - lZ} N(0, I)` on `C`-Lipschitz test functions: the Metropolis
defect of the adjusted proposal (`mala_defect`) plus the gap `√(2τ) - β ≤ τ^{3/2}` of the noise scales. -/
theorem ula_defect {F : E → ℝ} {G : E → E} {LF ℓF : ℝ} (hF : FirstOrder F G LF) (hLF : 0 < LF)
    (hG : ∀ u, ‖G u‖ ≤ ℓF) (hFm : Measurable F) (hGm : Measurable G) {Flo : ℝ} (hlo : ∀ u, Flo ≤ F u)
    (lZ : ℝ) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {C : ℝ} (hC : 0 ≤ C) {H : E → ℝ} (hH : LipR C H) :
    |∫ u, Real.exp (-F u - lZ) * ∫ ξ, H (ulaU G τ u ξ) ∂stdGaussian E ∂stdGaussian E -
        ∫ u, Real.exp (-F u - lZ) * H u ∂stdGaussian E| ≤
      C * (Real.exp (-Flo - lZ) *
        (τ * √τ * (malaK LF ℓF * malaM3 (E := E) + ∫ ξ, ‖ξ‖ ∂stdGaussian E))) := by
  have hβ := betaT_pos hτ0 (by linarith)
  have hβ0 := hβ.ne'
  have hHm := (hH.continuous hC).measurable
  have hn : Integrable (fun x : E => ‖x‖) (stdGaussian E) := integrable_norm_of_sq (integrable_norm_pow_std 2)
  obtain ⟨Wm, hWm⟩ : ∃ Wm, Wm = Real.exp (-Flo - lZ) := ⟨_, rfl⟩
  have hw : ∀ u, Real.exp (-F u - lZ) ≤ Wm := fun u => by
    rw [hWm]; exact Real.exp_le_exp.2 (by linarith [hlo u])
  have hWm0 : 0 ≤ Wm := (Real.exp_pos _).le.trans (hw 0)
  have hlW : Measurable fun w => -F w - lZ := hFm.neg.sub_const lZ
  have hwm : Measurable fun u => Real.exp (-F u - lZ) := Real.measurable_exp.comp hlW
  -- the adjusted proposal `y` and the unadjusted step differ in the noise scale only
  obtain ⟨y, hy⟩ : ∃ y : E → E → E, y = ystep (1 - τ) (betaT τ) (vT G τ) := ⟨_, rfl⟩
  have hyu : ∀ u ξ, y u ξ = (1 - τ) • u - τ • G u + betaT τ • ξ := fun u ξ => by
    rw [hy, ystep_vT G hβ0]
  have hgap : ∀ u ξ, |H (ulaU G τ u ξ) - H (y u ξ)| ≤ C * (τ * √τ * ‖ξ‖) := fun u ξ => by
    refine (hH _ _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [hyu, ulaU, show (1 - τ) • u - τ • G u + (√2 * √τ) • ξ - ((1 - τ) • u - τ • G u + betaT τ • ξ) =
      (√2 * √τ - betaT τ) • ξ by rw [sub_smul (√2 * √τ)]; abel, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.2 (betaT_le hτ0.le))]
    exact mul_le_mul_of_nonneg_right (sqrt_two_mul_sub_betaT_le hτ0.le (by linarith)) (norm_nonneg _)
  have hiU : ∀ u, Integrable (fun ξ => H (ulaU G τ u ξ)) (stdGaussian E) := fun u =>
    integrable_comp_affine hC hH ((1 - τ) • u - τ • G u) (√2 * √τ)
  have hiY : ∀ u, Integrable (fun ξ => H (y u ξ)) (stdGaussian E) := fun u => by
    simp_rw [hyu]
    exact integrable_comp_affine hC hH ((1 - τ) • u - τ • G u) (betaT τ)
  have hUm : Measurable fun p : E × E => ulaU G τ p.1 p.2 :=
    show Measurable fun p : E × E => (1 - τ) • p.1 - τ • G p.1 + (√2 * √τ) • p.2 from
      ((measurable_fst.const_smul _).sub ((hGm.comp measurable_fst).const_smul _)).add
        (measurable_snd.const_smul _)
  have hYm : Measurable fun p : E × E => y p.1 p.2 := by
    simp_rw [hyu]
    exact ((measurable_fst.const_smul _).sub ((hGm.comp measurable_fst).const_smul _)).add
      (measurable_snd.const_smul _)
  -- the two parts of the defect
  obtain ⟨D1, hD1⟩ : ∃ D1 : E → ℝ, ∀ u, D1 u = ∫ ξ, (H (y u ξ) - H u) ∂stdGaussian E := ⟨_, fun u => rfl⟩
  obtain ⟨D2, hD2⟩ : ∃ D2 : E → ℝ, ∀ u, D2 u = ∫ ξ, (H (ulaU G τ u ξ) - H (y u ξ)) ∂stdGaussian E :=
    ⟨_, fun u => rfl⟩
  have hsplit : ∀ u, ∫ ξ, H (ulaU G τ u ξ) ∂stdGaussian E = H u + D1 u + D2 u := fun u => by
    rw [hD1 u, hD2 u, integral_sub (hiY u) (integrable_const _), integral_sub (hiU u) (hiY u), integral_const,
      probReal_univ, one_smul]
    ring
  have hD1m : Measurable D1 := by
    have hf : Measurable fun p : E × E => H (y p.1 p.2) - H p.1 := (hHm.comp hYm).sub (hHm.comp measurable_fst)
    rw [show D1 = fun u => ∫ ξ, (H (y u ξ) - H u) ∂stdGaussian E from funext hD1]
    exact hf.stronglyMeasurable.integral_prod_right'.measurable
  have hD2m : Measurable D2 := by
    have hf : Measurable fun p : E × E => H (ulaU G τ p.1 p.2) - H (y p.1 p.2) :=
      (hHm.comp hUm).sub (hHm.comp hYm)
    rw [show D2 = fun u => ∫ ξ, (H (ulaU G τ u ξ) - H (y u ξ)) ∂stdGaussian E from funext hD2]
    exact hf.stronglyMeasurable.integral_prod_right'.measurable
  have hD1b : ∀ u, |D1 u| ≤ C * (√τ * (malaC0 ℓF * (1 + ‖u‖ + ∫ ξ, ‖ξ‖ ∂stdGaussian E))) := fun u => by
    rw [hD1 u, ← Real.norm_eq_abs]
    have hb : Integrable (fun ξ : E => C * (√τ * (malaC0 ℓF * (1 + ‖u‖ + ‖ξ‖)))) (stdGaussian E) :=
      ((((integrable_const (1 + ‖u‖)).add hn).const_mul _).const_mul _).const_mul _
    calc ‖∫ ξ, (H (y u ξ) - H u) ∂stdGaussian E‖
        ≤ ∫ ξ, C * (√τ * (malaC0 ℓF * (1 + ‖u‖ + ‖ξ‖))) ∂stdGaussian E :=
          norm_integral_le_of_norm_le hb (Eventually.of_forall fun ξ => by
            rw [Real.norm_eq_abs]
            exact (hH _ _).trans (mul_le_mul_of_nonneg_left
              (by rw [hy]; exact norm_ystep_sub_le hG hτ0 hτ1 u ξ) hC))
      _ = C * (√τ * (malaC0 ℓF * (1 + ‖u‖ + ∫ ξ, ‖ξ‖ ∂stdGaussian E))) := by
          rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_add (integrable_const _) hn,
            integral_const, probReal_univ, one_smul]
  have hD2b : ∀ u, |D2 u| ≤ C * (τ * √τ * ∫ ξ, ‖ξ‖ ∂stdGaussian E) := fun u => by
    rw [hD2 u, ← Real.norm_eq_abs]
    calc _ ≤ ∫ ξ, C * (τ * √τ * ‖ξ‖) ∂stdGaussian E :=
          norm_integral_le_of_norm_le ((hn.const_mul _).const_mul _) (Eventually.of_forall fun ξ => by
            rw [Real.norm_eq_abs]; exact hgap u ξ)
      _ = _ := by rw [integral_const_mul, integral_const_mul]
  -- integrability in `u`
  have hI0 : Integrable (fun u => Real.exp (-F u - lZ) * H u) (stdGaussian E) := by
    refine Integrable.mono' (((integrable_const |H 0|).add (hn.const_mul C)).const_mul Wm)
      (hwm.mul hHm).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hw u) (hH.abs_le u) (abs_nonneg _) hWm0
  have hI1 : Integrable (fun u => Real.exp (-F u - lZ) * D1 u) (stdGaussian E) := by
    have hb : Integrable (fun u : E => Wm * (C * (√τ * (malaC0 ℓF * (1 + ‖u‖ + ∫ ξ, ‖ξ‖ ∂stdGaussian E)))))
        (stdGaussian E) :=
      (((((integrable_const 1).add hn).add (integrable_const _)).const_mul _).const_mul _).const_mul _
        |>.const_mul _
    refine Integrable.mono' hb (hwm.mul hD1m).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hw u) (hD1b u) (abs_nonneg _) hWm0
  have hI2 : Integrable (fun u => Real.exp (-F u - lZ) * D2 u) (stdGaussian E) :=
    Integrable.of_bound (hwm.mul hD2m).aestronglyMeasurable (Wm * (C * (τ * √τ * ∫ ξ, ‖ξ‖ ∂stdGaussian E)))
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (hw u) (hD2b u) (abs_nonneg _) hWm0)
  have hsum : ∀ u, Real.exp (-F u - lZ) * ∫ ξ, H (ulaU G τ u ξ) ∂stdGaussian E =
      Real.exp (-F u - lZ) * H u + (Real.exp (-F u - lZ) * D1 u + Real.exp (-F u - lZ) * D2 u) := fun u => by
    rw [hsplit u]; ring
  have hI12 : Integrable (fun u => Real.exp (-F u - lZ) * D1 u + Real.exp (-F u - lZ) * D2 u)
      (stdGaussian E) := hI1.add hI2
  simp_rw [hsum]
  rw [integral_add hI0 hI12, integral_add hI1 hI2, add_sub_cancel_left]
  -- the adjusted part is the Metropolis defect
  have hD1e : ∫ u, Real.exp (-F u - lZ) * D1 u ∂stdGaussian E =
      ∫ q, Real.exp (mlp (1 - τ) (betaT τ) (fun w => -F w - lZ) (vT G τ) q) * (H q.2 - H q.1)
        ∂jlaw (1 - τ) (betaT τ) := by
    have hbB : ∀ u ξ, |H (ystep (1 - τ) (betaT τ) (vT G τ) u ξ) - H u| ≤
        C * (√τ * (malaC0 ℓF * (1 + ‖u‖ + ‖ξ‖))) := fun u ξ =>
      (hH _ _).trans (mul_le_mul_of_nonneg_left (norm_ystep_sub_le hG hτ0 hτ1 u ξ) hC)
    have hi := integrable_jlaw_of_le (lW := fun w => -F w - lZ) (v := vT G τ) (g := fun q : E × E => H q.2 - H q.1)
      (B := fun p : E × E => C * (√τ * (malaC0 ℓF * (1 + ‖p.1‖ + ‖p.2‖)))) hβ0 hlW (hGm.const_smul _) hw
      ((hHm.comp measurable_snd).sub (hHm.comp measurable_fst))
      (((integrable_lin2.const_mul _).const_mul _).const_mul _) hbB
    rw [integral_jlaw hβ0 hi]
    exact integral_congr_ae (Eventually.of_forall fun u => by simp only [hD1 u, hy])
  have h1 := mala_defect hF hLF hG hFm hGm hlo lZ hτ0 hτ1 hC hH
  rw [← hD1e, ← hWm] at h1
  have h2 : |∫ u, Real.exp (-F u - lZ) * D2 u ∂stdGaussian E| ≤
      Wm * (C * (τ * √τ * ∫ ξ, ‖ξ‖ ∂stdGaussian E)) := by
    rw [← Real.norm_eq_abs]
    calc _ ≤ Wm * (C * (τ * √τ * ∫ ξ, ‖ξ‖ ∂stdGaussian E)) * (stdGaussian E).real Set.univ :=
          norm_integral_le_of_norm_le_const (Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul (hw u) (hD2b u) (abs_nonneg _) hWm0)
      _ = _ := by rw [probReal_univ, mul_one]
  calc _ ≤ |∫ u, Real.exp (-F u - lZ) * D1 u ∂stdGaussian E| + |∫ u, Real.exp (-F u - lZ) * D2 u ∂stdGaussian E| :=
        abs_add_le _ _
    _ ≤ C * (Wm * (τ * √τ * (malaK LF ℓF * malaM3 (E := E)))) +
          Wm * (C * (τ * √τ * ∫ ξ, ‖ξ‖ ∂stdGaussian E)) := add_le_add h1 h2
    _ = _ := by rw [hWm]; ring

end BcoDim.Oct30.Stage
