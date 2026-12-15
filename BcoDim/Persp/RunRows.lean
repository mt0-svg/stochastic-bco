/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Spec.RunHyp

/-!
# Lemma "Moments of the estimate", the rows of a step

The four rows of the dual norm of a step `g = sadG U pen dP B b ρ ω a x r` are bounded almost surely from bounds on
the read (`PSRowsBoundSpec`), and pointwise by squares of the read (`PSRowsSqSpec`). The projections onto `U` and
`Uᗮ` annihilate each other's parts, so the first two rows split into the step's own part and the read's part; each
scalar row is then bounded by the triangle inequality, the elementary bounds of the coordinates of the state and the
read, and the root of the metric weight `ρ`.
-/

@[expose] public section

open scoped RealInnerProductSpace

open BcoDim.Lib

namespace BcoDim.Persp

/-! ### The projections of a step -/

/-- The projection onto `Uᗮ` fixes its values. -/
theorem psRows_aux_perp_perp {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Submodule ℝ E) (v : E) :
    Uᗮ.starProjection (Uᗮ.starProjection v) = Uᗮ.starProjection v :=
  (Submodule.starProjection_eq_self_iff (K := Uᗮ)).mpr (Submodule.starProjection_apply_mem Uᗮ v)

/-- The projection onto `Uᗮ` kills the values of the projection onto `U`. -/
theorem psRows_aux_perp_par {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Submodule ℝ E) (v : E) :
    Uᗮ.starProjection (U.starProjection v) = 0 :=
  Submodule.starProjection_orthogonal_apply_eq_zero (Submodule.starProjection_apply_mem U v)

/-- The projection onto `U` kills the values of the projection onto `Uᗮ`. -/
theorem psRows_aux_par_perp {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Submodule ℝ E) (v : E) :
    U.starProjection (Uᗮ.starProjection v) = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff (K := U)).mpr (Submodule.starProjection_apply_mem Uᗮ v)

/-- The projection onto `U` fixes its values. -/
theorem psRows_aux_par_par {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Submodule ℝ E) (v : E) :
    U.starProjection (U.starProjection v) = U.starProjection v :=
  (Submodule.starProjection_eq_self_iff (K := U)).mpr (Submodule.starProjection_apply_mem U v)

/-- The `Uᗮ`-component of the first row of a step. -/
theorem psRows_aux_perp_g {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Submodule ℝ E) (y p r : E) (ρ q : ℝ) :
    Uᗮ.starProjection (Uᗮ.starProjection y + ρ • U.starProjection p + q • r) =
      Uᗮ.starProjection y + q • Uᗮ.starProjection r := by
  rw [map_add, map_add, map_smul, map_smul, psRows_aux_perp_perp, psRows_aux_perp_par, smul_zero, add_zero]

/-- The `U`-component of the second row of a step. -/
theorem psRows_aux_par_g {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Submodule ℝ E) (y p r : E) (ρ q : ℝ) :
    U.starProjection (Uᗮ.starProjection y + ρ • U.starProjection p + q • r) =
      ρ • U.starProjection p + q • U.starProjection r := by
  rw [map_add, map_add, map_smul, map_smul, psRows_aux_par_perp, psRows_aux_par_par, zero_add]

/-! ### Norm and square elementary bounds -/

/-- The projection onto `Uᗮ` of `p - a` is bounded by `3 Δ0 + Ca`. -/
theorem psRows_aux_norm_perp_sub {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Submodule ℝ E) (p a : E) (Δ0 Ca : ℝ)
    (hp : ‖Uᗮ.starProjection p‖ ≤ 3 * Δ0) (ha : ‖a‖ ≤ Ca) :
    ‖Uᗮ.starProjection (p - a)‖ ≤ 3 * Δ0 + Ca := by
  rw [map_sub]
  exact (norm_sub_le _ _).trans (add_le_add hp ((Uᗮ.norm_starProjection_apply_le a).trans ha))

/-- The norm of a sum is at most `2` times the sum of the squared norms. -/
theorem psRows_aux_norm_add_sq_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (y z : E) :
    ‖y + z‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * ‖z‖ ^ 2 := by
  have h : ‖y + z‖ ≤ ‖y‖ + ‖z‖ := norm_add_le y z
  have h0 : 0 ≤ ‖y + z‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖y‖ - ‖z‖), pow_le_pow_left₀ h0 h 2]

/-- A scalar multiple `q • v` with `0 ≤ q ≤ 2` and `‖v‖ ≤ G` has squared norm at most `4 G²`. -/
theorem psRows_aux_norm_smul_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (q : ℝ) (v : E)
    (G : ℝ) (hq0 : 0 ≤ q) (hq2 : q ≤ 2) (hv : ‖v‖ ≤ G) :
    ‖q • v‖ ^ 2 ≤ 4 * G ^ 2 := by
  rw [norm_smul, Real.norm_of_nonneg hq0]
  have h0 : 0 ≤ q * ‖v‖ := mul_nonneg hq0 (norm_nonneg v)
  have h1 : q * ‖v‖ ≤ 2 * G := by
    have := mul_le_mul_of_nonneg_right hq2 (norm_nonneg v)
    linarith
  have := pow_le_pow_left₀ h0 h1 2
  nlinarith [this]

/-- The first row's `Uᗮ`-part, with the bound `3 Δ0 + Ca + 2 G1`. -/
theorem psRows_aux_norm_perp_g {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Submodule ℝ E) (p a r : E) (Δ0 Ca G1 q : ℝ)
    (hq0 : 0 ≤ q) (hq2 : q ≤ 2) (hp : ‖Uᗮ.starProjection p‖ ≤ 3 * Δ0) (ha : ‖a‖ ≤ Ca) (hr : ‖r‖ ≤ G1) :
    ‖Uᗮ.starProjection (p - a) + q • Uᗮ.starProjection r‖ ≤ 3 * Δ0 + Ca + 2 * G1 := by
  have h1 := psRows_aux_norm_perp_sub U p a Δ0 Ca hp ha
  have h3 : ‖Uᗮ.starProjection r‖ ≤ ‖r‖ := Uᗮ.norm_starProjection_apply_le r
  have h2 : ‖q • Uᗮ.starProjection r‖ ≤ 2 * G1 := by
    rw [norm_smul, Real.norm_of_nonneg hq0]
    have k1 := mul_le_mul_of_nonneg_left h3 hq0
    have k2 := mul_le_mul_of_nonneg_right hq2 (norm_nonneg r)
    linarith
  calc ‖Uᗮ.starProjection (p - a) + q • Uᗮ.starProjection r‖
      ≤ ‖Uᗮ.starProjection (p - a)‖ + ‖q • Uᗮ.starProjection r‖ := norm_add_le _ _
    _ ≤ 3 * Δ0 + Ca + 2 * G1 := by linarith

/-- The second row's `U`-part divided by `ρ`, with the bound `(3 Δ0 + 2 G2 / √ρ)²`. -/
theorem psRows_aux_par_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Submodule ℝ E) (p r : E) (ρ q Δ0 G2 : ℝ) (hρ : 0 < ρ) (hq0 : 0 ≤ q)
    (hq2 : q ≤ 2) (hpar : ρ * ‖U.starProjection p‖ ^ 2 ≤ (3 * Δ0) ^ 2)
    (hp : ‖Uᗮ.starProjection p‖ ≤ 3 * Δ0) (hr : ‖U.starProjection r‖ ≤ G2) :
    ‖ρ • U.starProjection p + q • U.starProjection r‖ ^ 2 / ρ ≤ (3 * Δ0 + 2 * G2 / √ρ) ^ 2 := by
  have hΔ : 0 ≤ 3 * Δ0 := (norm_nonneg _).trans hp
  have hs : 0 < √ρ := Real.sqrt_pos.mpr hρ
  have hG2 : 0 ≤ G2 := (norm_nonneg _).trans hr
  have hN : ‖ρ • U.starProjection p + q • U.starProjection r‖ ≤ ρ * ‖U.starProjection p‖ + 2 * G2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hρ.le, Real.norm_of_nonneg hq0]
    have k1 := mul_le_mul_of_nonneg_left hr hq0
    have k2 := mul_le_mul_of_nonneg_right hq2 hG2
    linarith
  have hq' : ρ * ‖U.starProjection p‖ / √ρ = √ρ * ‖U.starProjection p‖ := by
    rw [div_eq_iff hs.ne']
    linear_combination (-‖U.starProjection p‖) * Real.mul_self_sqrt hρ.le
  have ht : √ρ * ‖U.starProjection p‖ ≤ 3 * Δ0 := by
    rw [← sq_le_sq₀ (by positivity) hΔ, mul_pow, Real.sq_sqrt hρ.le]
    exact hpar
  have hle : ‖ρ • U.starProjection p + q • U.starProjection r‖ / √ρ ≤ 3 * Δ0 + 2 * G2 / √ρ := by
    have k1 : ‖ρ • U.starProjection p + q • U.starProjection r‖ / √ρ ≤
        (ρ * ‖U.starProjection p‖ + 2 * G2) / √ρ := div_le_div_of_nonneg_right hN hs.le
    have k2 : (ρ * ‖U.starProjection p‖ + 2 * G2) / √ρ = √ρ * ‖U.starProjection p‖ + 2 * G2 / √ρ := by
      rw [add_div, hq']
    linarith
  have hsq : ‖ρ • U.starProjection p + q • U.starProjection r‖ ^ 2 / ρ =
      (‖ρ • U.starProjection p + q • U.starProjection r‖ / √ρ) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hρ.le]
  rw [hsq]
  exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hs.le) hle 2

/-- The second row's `U`-part divided by `ρ`, pointwise in the read, with the bound `2 (3 Δ0)² + 8 ‖U r‖² / ρ`. -/
theorem psRows_aux_par_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Submodule ℝ E) (p r : E) (ρ q Δ0 : ℝ) (hρ : 0 < ρ) (hq0 : 0 ≤ q)
    (hq2 : q ≤ 2) (hpar : ρ * ‖U.starProjection p‖ ^ 2 ≤ (3 * Δ0) ^ 2) :
    ‖ρ • U.starProjection p + q • U.starProjection r‖ ^ 2 / ρ ≤
      2 * (3 * Δ0) ^ 2 + 8 * ‖U.starProjection r‖ ^ 2 / ρ := by
  have h1 := psRows_aux_norm_add_sq_le (ρ • U.starProjection p) (q • U.starProjection r)
  have h2 : ‖ρ • U.starProjection p‖ ^ 2 = ρ ^ 2 * ‖U.starProjection p‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hρ.le, mul_pow]
  have h3 := psRows_aux_norm_smul_sq q (U.starProjection r) ‖U.starProjection r‖ hq0 hq2 le_rfl
  have h4 : ρ ^ 2 * ‖U.starProjection p‖ ^ 2 ≤ ρ * (3 * Δ0) ^ 2 := by
    calc ρ ^ 2 * ‖U.starProjection p‖ ^ 2 = ρ * (ρ * ‖U.starProjection p‖ ^ 2) := by ring
      _ ≤ ρ * (3 * Δ0) ^ 2 := mul_le_mul_of_nonneg_left hpar hρ.le
  have h5 : ‖ρ • U.starProjection p + q • U.starProjection r‖ ^ 2 ≤
      2 * (3 * Δ0) ^ 2 * ρ + 8 * ‖U.starProjection r‖ ^ 2 := by
    linarith
  have h6 : (2 * (3 * Δ0) ^ 2 + 8 * ‖U.starProjection r‖ ^ 2 / ρ) * ρ =
      2 * (3 * Δ0) ^ 2 * ρ + 8 * ‖U.starProjection r‖ ^ 2 := by
    rw [add_mul, div_mul_cancel₀ _ hρ.ne']
  rw [div_le_iff₀ hρ, h6]
  exact h5

/-! ### The scalar rows -/

/-- The bounds of `A = ω z + b` in `[0, Z + 1]` on the state's box. -/
theorem psRows_aux_A_bounds (ω z b Z : ℝ) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hz0 : 0 ≤ z) (hzZ : z ≤ Z)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ ω * z + b ∧ ω * z + b ≤ Z + 1 := by
  constructor
  · exact add_nonneg (mul_nonneg hω0 hz0) hb0
  · have := mul_le_mul_of_nonneg_right hω1 hz0
    linarith

/-- The third row, bounded: `|A + q (m - c) - D| ≤ Z + 1 + Pm + 2 H + 2 G3`. -/
theorem psRows_aux_row3_abs (A q m c D Z Pm H G3 : ℝ) (hA0 : 0 ≤ A) (hAZ : A ≤ Z + 1) (hq0 : 0 ≤ q)
    (hq2 : q ≤ 2) (hm : |m| ≤ H) (hc : |c| ≤ G3) (hD0 : 0 ≤ D) (hDP : D ≤ Pm) :
    |A + q * (m - c) - D| ≤ Z + 1 + Pm + 2 * H + 2 * G3 := by
  have hmc : |m - c| ≤ H + G3 := by
    have h1 := abs_le.mp hm
    have h2 := abs_le.mp hc
    exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have hqmc : |q * (m - c)| ≤ 2 * (H + G3) := by
    rw [abs_mul, abs_of_nonneg hq0]
    have := mul_le_mul_of_nonneg_right hq2 (abs_nonneg (m - c))
    linarith
  have h := abs_le.mp hqmc
  exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The sum of four reals has squared size at most `4` times the sum of their squares. -/
theorem psRows_aux_sum4 (a b c d : ℝ) : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c), sq_nonneg (b - d),
    sq_nonneg (c - d)]

/-- The third row, squared, pointwise in the read. -/
theorem psRows_aux_row3_sq (A q m c D Z Pm : ℝ) (hA0 : 0 ≤ A) (hAZ : A ≤ Z + 1) (hq0 : 0 ≤ q) (hq2 : q ≤ 2)
    (hD0 : 0 ≤ D) (hDP : D ≤ Pm) :
    (A + q * (m - c) - D) ^ 2 ≤ 4 * ((Z + 1) ^ 2 + Pm ^ 2 + 4 * m ^ 2 + 4 * c ^ 2) := by
  have hA : A ^ 2 ≤ (Z + 1) ^ 2 := pow_le_pow_left₀ hA0 hAZ 2
  have hq : q ^ 2 ≤ 4 := by nlinarith
  have hm : (q * m) ^ 2 ≤ 4 * m ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hq (sq_nonneg m)
  have hc : (q * c) ^ 2 ≤ 4 * c ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hq (sq_nonneg c)
  have hD : D ^ 2 ≤ Pm ^ 2 := pow_le_pow_left₀ hD0 hDP 2
  have key := psRows_aux_sum4 A (q * m) (-(q * c)) (-D)
  rw [neg_sq, neg_sq] at key
  have eq : A + q * (m - c) - D = A + q * m + -(q * c) + -D := by ring
  rw [eq]
  linarith

/-- The third row of a step, bounded in absolute value, squared. -/
theorem psRows_aux_row3_bound (A q m c D Z Pm H G3 : ℝ) (hA0 : 0 ≤ A) (hAZ : A ≤ Z + 1) (hq0 : 0 ≤ q)
    (hq2 : q ≤ 2) (hm : |m| ≤ H) (hc : |c| ≤ G3) (hD0 : 0 ≤ D) (hDP : D ≤ Pm) :
    (A + q * (m - c) - D) ^ 2 ≤ (Z + 1 + Pm + 2 * H + 2 * G3) ^ 2 := by
  have h := abs_le.mp (psRows_aux_row3_abs A q m c D Z Pm H G3 hA0 hAZ hq0 hq2 hm hc hD0 hDP)
  exact sq_le_sq' h.1 h.2

/-- The fourth row, `z (u - d)` with `0 ≤ z ≤ Z`, `|u| ≤ H`, `|d| ≤ Dm`, squared. -/
theorem psRows_aux_row4_sq (z u d Z H Dm : ℝ) (hz0 : 0 ≤ z) (hzZ : z ≤ Z) (hu : |u| ≤ H) (hd : |d| ≤ Dm) :
    (z * (u - d)) ^ 2 ≤ Z ^ 2 * (H + Dm) ^ 2 := by
  have hZ : 0 ≤ Z := hz0.trans hzZ
  have hud : |u - d| ≤ H + Dm := by
    have h1 := abs_le.mp hu
    have h2 := abs_le.mp hd
    exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have hw : |z * (u - d)| ≤ Z * (H + Dm) := by
    rw [abs_mul, abs_of_nonneg hz0]
    calc z * |u - d| ≤ Z * |u - d| := mul_le_mul_of_nonneg_right hzZ (abs_nonneg _)
      _ ≤ Z * (H + Dm) := mul_le_mul_of_nonneg_left hud hZ
  calc (z * (u - d)) ^ 2 = |z * (u - d)| ^ 2 := (sq_abs _).symm
    _ ≤ (Z * (H + Dm)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hw 2
    _ = Z ^ 2 * (H + Dm) ^ 2 := mul_pow _ _ _

/-- The fourth row, pointwise in the read, squared: `(z (u - d))² ≤ 2 Z² (u² + Dm²)`. -/
theorem psRows_aux_row4_sq2 (z u d Z Dm : ℝ) (hz0 : 0 ≤ z) (hzZ : z ≤ Z) (hd : |d| ≤ Dm) :
    (z * (u - d)) ^ 2 ≤ 2 * Z ^ 2 * (u ^ 2 + Dm ^ 2) := by
  have h3 : z ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ hz0 hzZ 2
  have h1 : (u - d) ^ 2 ≤ 2 * u ^ 2 + 2 * d ^ 2 := by nlinarith [sq_nonneg (u + d)]
  have h2 : d ^ 2 ≤ Dm ^ 2 := sq_le_sq' (abs_le.mp hd).1 (abs_le.mp hd).2
  calc (z * (u - d)) ^ 2 = z ^ 2 * (u - d) ^ 2 := by ring
    _ ≤ Z ^ 2 * (2 * u ^ 2 + 2 * d ^ 2) := mul_le_mul h3 h1 (sq_nonneg _) (sq_nonneg _)
    _ ≤ Z ^ 2 * (2 * u ^ 2 + 2 * Dm ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = 2 * Z ^ 2 * (u ^ 2 + Dm ^ 2) := by ring

/-- The fourth row divided by `σ`, bounded: `(-(z (u - d)))² / σ ≤ Z² / σ (H + Dm)²`. -/
theorem psRows_aux_row4_div (z u d Z H Dm σ : ℝ) (hz0 : 0 ≤ z) (hzZ : z ≤ Z) (hu : |u| ≤ H)
    (hd : |d| ≤ Dm) (hσ : 0 < σ) :
    (-(z * (u - d))) ^ 2 / σ ≤ Z ^ 2 / σ * (H + Dm) ^ 2 := by
  calc (-(z * (u - d))) ^ 2 / σ = (z * (u - d)) ^ 2 / σ := by rw [neg_sq]
    _ ≤ Z ^ 2 * (H + Dm) ^ 2 / σ :=
      div_le_div_of_nonneg_right (psRows_aux_row4_sq z u d Z H Dm hz0 hzZ hu hd) hσ.le
    _ = Z ^ 2 / σ * (H + Dm) ^ 2 := by ring

/-- The fourth row divided by `σ`, pointwise in the read. -/
theorem psRows_aux_row4_div2 (z u d Z Dm σ : ℝ) (hz0 : 0 ≤ z) (hzZ : z ≤ Z) (hd : |d| ≤ Dm) (hσ : 0 < σ) :
    (-(z * (u - d))) ^ 2 / σ ≤ 2 * Z ^ 2 / σ * (u ^ 2 + Dm ^ 2) := by
  calc (-(z * (u - d))) ^ 2 / σ = (z * (u - d)) ^ 2 / σ := by rw [neg_sq]
    _ ≤ 2 * Z ^ 2 * (u ^ 2 + Dm ^ 2) / σ :=
      div_le_div_of_nonneg_right (psRows_aux_row4_sq2 z u d Z Dm hz0 hzZ hd) hσ.le
    _ = 2 * Z ^ 2 / σ * (u ^ 2 + Dm ^ 2) := by ring

/-! ### The two statements -/

theorem psRows_bound : PSRowsBoundSpec := by
  unfold PSRowsBoundSpec
  intro E _ _ _ U pen dP B b ρ ω σ Δ0 Ca Z Pm Dm H G1 G2 G3 a x r hρ hσ hω0 hω1 hb0 hb1 hz0 hzZ hq0 hq2
    hX hXρ ha hp0 hpP hdP hH hG1 hG2 hG3
  unfold sadDualSq sadG
  dsimp only
  rw [psRows_aux_perp_g, psRows_aux_par_g]
  obtain ⟨hA0, hAZ⟩ := psRows_aux_A_bounds ω x.2.1 b Z hω0 hω1 hz0 hzZ hb0 hb1
  have e1 : ‖Uᗮ.starProjection (x.1 - a) + x.2.2 • Uᗮ.starProjection r.2‖ ^ 2 ≤
      (3 * Δ0 + Ca + 2 * G1) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (psRows_aux_norm_perp_g U x.1 a r.2 Δ0 Ca G1 x.2.2 hq0 hq2 hX ha hG1) 2
  have e2 : ‖ρ • U.starProjection x.1 + x.2.2 • U.starProjection r.2‖ ^ 2 / ρ ≤
      (3 * Δ0 + 2 * G2 / √ρ) ^ 2 :=
    psRows_aux_par_bound U x.1 r.2 ρ x.2.2 Δ0 G2 hρ hq0 hq2 hXρ hX hG2
  have e3 : (ω * x.2.1 + b + x.2.2 * (r.1 - B - ⟪r.2, x.2.1⁻¹ • x.1⟫) - pen x.2.2) ^ 2 ≤
      (Z + 1 + Pm + 2 * H + 2 * G3) ^ 2 :=
    psRows_aux_row3_bound (ω * x.2.1 + b) x.2.2 (r.1 - B) ⟪r.2, x.2.1⁻¹ • x.1⟫ (pen x.2.2) Z Pm H G3
      hA0 hAZ hq0 hq2 hH hG3 hp0 hpP
  have e4 : (-(x.2.1 * (r.1 - B - dP x.2.2))) ^ 2 / σ ≤ Z ^ 2 / σ * (H + Dm) ^ 2 :=
    psRows_aux_row4_div x.2.1 (r.1 - B) (dP x.2.2) Z H Dm σ hz0 hzZ hH hdP hσ
  linarith [e1, e2, e3, e4]

theorem psRows_sq : PSRowsSqSpec := by
  unfold PSRowsSqSpec
  intro E _ _ _ U pen dP B b ρ ω σ Δ0 Ca Z Pm Dm a x r hρ hσ hω0 hω1 hb0 hb1 hz0 hzZ hq0 hq2
    hX hXρ ha hp0 hpP hdP
  unfold sadDualSq sadG
  dsimp only
  rw [psRows_aux_perp_g, psRows_aux_par_g]
  obtain ⟨hA0, hAZ⟩ := psRows_aux_A_bounds ω x.2.1 b Z hω0 hω1 hz0 hzZ hb0 hb1
  have e1 : ‖Uᗮ.starProjection (x.1 - a) + x.2.2 • Uᗮ.starProjection r.2‖ ^ 2 ≤
      2 * (3 * Δ0 + Ca) ^ 2 + 8 * ‖r.2‖ ^ 2 := by
    have h1 := psRows_aux_norm_add_sq_le (Uᗮ.starProjection (x.1 - a)) (x.2.2 • Uᗮ.starProjection r.2)
    have h2 := psRows_aux_norm_perp_sub U x.1 a Δ0 Ca hX ha
    have h3 : ‖Uᗮ.starProjection (x.1 - a)‖ ^ 2 ≤ (3 * Δ0 + Ca) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h4 := psRows_aux_norm_smul_sq x.2.2 (Uᗮ.starProjection r.2) ‖r.2‖ hq0 hq2
      (Uᗮ.norm_starProjection_apply_le r.2)
    linarith
  have e2 := psRows_aux_par_sq U x.1 r.2 ρ x.2.2 Δ0 hρ hq0 hq2 hXρ
  have e3 := psRows_aux_row3_sq (ω * x.2.1 + b) x.2.2 (r.1 - B) ⟪r.2, x.2.1⁻¹ • x.1⟫ (pen x.2.2) Z Pm
    hA0 hAZ hq0 hq2 hp0 hpP
  have e4 := psRows_aux_row4_div2 x.2.1 (r.1 - B) (dP x.2.2) Z Dm σ hz0 hzZ hdP hσ
  linarith [e1, e2, e3, e4]

end BcoDim.Persp
