/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.CountStep
public import BcoDim.Oct30.Count.Energy

@[expose] public section

/-!
# Theorem 6.2 of the paper on a path: the numbers of one step

The error and the potential bounds of the step, at the accuracies
`b_S ≤ 0.001` and `b_F ≤ 0.0085` (with the far body in `3D B₂`), on variables.

With `γa = R²/(2G)`, `R ≤ D`, `p = ‖Π_S e‖ ≤ b_S G/D`, and the free energy at the centre at most `2.142 G` above
`f⋆`:

* `half_step_err_le`: `γa ⟪δ, g⟫ ≤ 0.0010354 (R/D) G` when the peel point satisfies the sign lemma;
* `step_energy_le`: one step raises the energy `E = Φ(x) - f⋆ + ‖x - x₋‖²/(2γa)` by at most
  `-(γa/4)‖g‖² + 0.0020703 (R/D) G` (the two error terms of Step 3, `2 · 1.0349 b_S + b_S²/2` in units of
  `(R/D) G`, with `√1.071 ≤ 1.0349`);
* `step_pot_le`: one step raises the potential `A(Φ(x) - Φ(u)) + ‖z - u‖²/2` by at most
  `A' · 0.0010354 (R/D) G + a · 0.05196 G` when `‖z‖ ≤ 5.96 D`, `⟪e, u⟫ ≤ b_F G` and `⟪ξ, u⟫ ≤ τ₁ = 3G/80`
  (`0.0085 + 0.0375 + 5.96 · 0.001 = 0.05196`).

-/

namespace BcoDim.Oct30.Count

open RealInnerProductSpace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Φ : E → ℝ} {grad : E → E} {fs γa G D R bS : ℝ}

/-- The product of the span error and the gradient: with `p ≤ q`, `γa ‖∇Φ(y)‖² ≤ Φ(y) - f⋆ ≤ 2.142 G` and
`γa = R²/(2G)`, `γa p ‖∇Φ(y)‖ ≤ 1.0349 q R`; also `(p ‖Δ‖)` with `‖Δ‖² ≤ 2γa · 1.071 G`. -/
lemma prod_err_le {p q a b : ℝ} (hG : 0 < G) (hγa : γa = R ^ 2 / (2 * G)) (hp0 : 0 ≤ p) (hpq : p ≤ q)
    (ha : γa * a ^ 2 ≤ 2.142 * G) (hb : b = γa * p * a) (hR : 0 ≤ R) :
    b ≤ 1.0349 * q * R := by
  have hγ0 : 0 ≤ γa := by rw [hγa]; positivity
  have hq0 : 0 ≤ q := hp0.trans hpq
  have hsq : b ^ 2 ≤ (1.0349 * q * R) ^ 2 := by
    have e1 : b ^ 2 = γa * p ^ 2 * (γa * a ^ 2) := by rw [hb]; ring
    have e2 : γa * p ^ 2 * (γa * a ^ 2) ≤ γa * q ^ 2 * (2.142 * G) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 hpq 2) hγ0) ha (by positivity)
        (by positivity)
    have e3 : γa * q ^ 2 * (2.142 * G) = 1.071 * q ^ 2 * R ^ 2 := by rw [hγa]; field_simp; ring
    rw [e1]
    nlinarith [sq_nonneg (q * R)]
  have h1 : 0 ≤ 1.0349 * q * R := by positivity
  nlinarith [sq_nonneg (b - 1.0349 * q * R), sq_nonneg (b + 1.0349 * q * R)]

/-- The span error squared: `γa p² ≤ 0.0005 q R` when `q R/G ≤ 0.001`. -/
lemma sq_err_le {p q : ℝ} (hG : 0 < G) (hγa : γa = R ^ 2 / (2 * G)) (hp0 : 0 ≤ p) (hpq : p ≤ q) (hR : 0 ≤ R)
    (hqR : q * R ≤ 0.001 * G) : γa * p ^ 2 ≤ 0.0005 * (q * R) := by
  have hq0 : 0 ≤ q := hp0.trans hpq
  have hγ0 : 0 ≤ γa := by rw [hγa]; positivity
  calc γa * p ^ 2 ≤ γa * q ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 hpq 2) hγ0
    _ = (q * R) * (q * R) / (2 * G) := by rw [hγa]; field_simp
    _ ≤ (q * R) * (0.001 * G) / (2 * G) := by
        gcongr
    _ = 0.0005 * (q * R) := by field_simp; ring

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma γa_pos (hG : 0 < G) (hγa : γa = R ^ 2 / (2 * G)) (hR : 0 < R) : 0 < γa := by rw [hγa]; positivity

section Steps

variable (hΦ : FirstOrder Φ grad (1 / (2 * γa))) (hlow : ∀ x, fs ≤ Φ x) (hG : 0 < G) (hR : 0 < R) (hRD : R ≤ D)
  (hγa : γa = R ^ 2 / (2 * G)) (hbS0 : 0 ≤ bS) (hbS : bS ≤ 0.001)
include hΦ hlow hG hR hRD hγa hbS0 hbS

omit hbS0 in
/-- `γa ⟪δ, g⟫ ≤ 0.0010354 (R/D) G` when the sign lemma holds, the span error is at most `b_S G/D` and
`Φ(y) - f⋆ ≤ 2.142 G`. -/
lemma half_step_err_le (S : Submodule ℝ E) {y gh ξ : E} (hξ : ξ ∈ Sᗮ)
    (hsign : ⟪Sᗮ.starProjection (gh - grad y) + ξ, Sᗮ.starProjection gh + ξ⟫ ≤ 0)
    (hspan : D * ‖S.starProjection (gh - grad y)‖ ≤ bS * G) (hy : Φ y - fs ≤ 2.142 * G) :
    γa * ⟪gh + ξ - grad y, gh + ξ⟫ ≤ 0.0010354 * (R / D) * G := by
  have hγ := γa_pos hG hγa hR
  have hD : 0 < D := hR.trans_le hRD
  set p := ‖S.starProjection (gh - grad y)‖
  set q := bS * G / D
  have hp0 : 0 ≤ p := norm_nonneg _
  have hpq : p ≤ q := by rw [le_div_iff₀ hD, mul_comm]; exact hspan
  have hqR : q * R ≤ 0.001 * G := by
    have : q * R = bS * G * (R / D) := by simp only [q]; ring
    rw [this]
    have hRD' : R / D ≤ 1 := (div_le_one hD).2 hRD
    calc bS * G * (R / D) ≤ 0.001 * G * 1 := by gcongr
      _ = 0.001 * G := by ring
  have hgy : γa * ‖grad y‖ ^ 2 ≤ 2.142 * G := by
    have := hΦ.sq_norm_le (by positivity) hlow y
    have e : ‖grad y‖ ^ 2 / (2 * (1 / (2 * γa))) = γa * ‖grad y‖ ^ 2 := by field_simp
    rw [e] at this
    linarith
  have h1 := inner_err_g_le S hξ hsign
  have h2 := prod_err_le hG hγa hp0 hpq hgy rfl hR.le
  have h3 := sq_err_le hG hγa hp0 hpq hR.le hqR
  have e4 : q * R = bS * (R / D) * G := by simp only [q]; field_simp
  have h5 : bS * (R / D) * G ≤ 0.001 * (R / D) * G := by gcongr
  calc γa * ⟪gh + ξ - grad y, gh + ξ⟫ ≤ γa * (p * (‖grad y‖ + p)) := mul_le_mul_of_nonneg_left h1 hγ.le
    _ = γa * p * ‖grad y‖ + γa * p ^ 2 := by ring
    _ ≤ 1.0349 * q * R + 0.0005 * (q * R) := add_le_add h2 h3
    _ ≤ 0.0010354 * (R / D) * G := by nlinarith

omit hbS0 in
/-- One step of the energy (Step 3, "The errors" and "The energy"). -/
lemma step_energy_le (S : Submodule ℝ E) {xmm xm y gh ξ : E} {β : ℝ}
    (hy : y - xm = β • (xm - xmm)) (hβ : |β| ≤ 1) (hΔ : xm - xmm ∈ S) (hξ : ξ ∈ Sᗮ)
    (hsign : ⟪Sᗮ.starProjection (gh - grad y) + ξ, Sᗮ.starProjection gh + ξ⟫ ≤ 0)
    (hspan : D * ‖S.starProjection (gh - grad y)‖ ≤ bS * G)
    (hE : Φ xm - fs + ‖xm - xmm‖ ^ 2 / (2 * γa) ≤ 1.071 * G) :
    (Φ (y - γa • (gh + ξ)) - fs + ‖y - γa • (gh + ξ) - xm‖ ^ 2 / (2 * γa)) -
      (Φ xm - fs + ‖xm - xmm‖ ^ 2 / (2 * γa)) ≤
      -(γa / 4) * ‖gh + ξ‖ ^ 2 + 0.0020703 * (R / D) * G := by
  have hγ := γa_pos hG hγa hR
  have hD : 0 < D := hR.trans_le hRD
  set Δ := xm - xmm
  set p := ‖S.starProjection (gh - grad y)‖
  set q := bS * G / D
  have hp0 : 0 ≤ p := norm_nonneg _
  have hpq : p ≤ q := by rw [le_div_iff₀ hD, mul_comm]; exact hspan
  -- the energy step of Energy.lean
  have hst := energy_step (g := gh + ξ) hΦ hγ hy
  -- the value at the centre: `Φ(y) - f⋆ ≤ 2 E`
  have hxm : fs ≤ Φ xm := hlow xm
  have hΔsq : ‖Δ‖ ^ 2 ≤ 2 * γa * (1.071 * G) := by
    have : ‖Δ‖ ^ 2 / (2 * γa) ≤ 1.071 * G := by linarith
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have hyx : ‖y - xm‖ ^ 2 ≤ ‖Δ‖ ^ 2 := by
    rw [hy, norm_smul, Real.norm_eq_abs, mul_pow]
    have : |β| ^ 2 ≤ 1 := by nlinarith [abs_nonneg β]
    nlinarith [sq_nonneg ‖Δ‖]
  have hvy := value_mirror_le hΦ hγ hlow xm y
  have hyv : Φ y - fs ≤ 2.142 * G := by
    have : ‖y - xm‖ ^ 2 / (2 * γa) ≤ ‖Δ‖ ^ 2 / (2 * γa) := by gcongr
    have : ‖Δ‖ ^ 2 / (2 * γa) ≥ 0 := by positivity
    linarith
  -- the first error term
  have he1 := half_step_err_le hΦ hlow hG hR hRD hγa hbS S hξ hsign hspan hyv
  -- the second error term: `-β ⟪δ, Δ⟫ ≤ p ‖Δ‖ ≤ 1.0349 q R`
  have hspan_eq := inner_err_span_eq (gh := gh) (gy := grad y) S hξ hΔ
  have he2 : -β * ⟪gh + ξ - grad y, Δ⟫ ≤ 1.0349 * q * R := by
    rw [hspan_eq]
    have c1 : -β * ⟪S.starProjection (gh - grad y), Δ⟫ ≤ p * ‖Δ‖ := by
      have := abs_real_inner_le_norm (S.starProjection (gh - grad y)) Δ
      calc -β * ⟪S.starProjection (gh - grad y), Δ⟫ ≤ |β| * |⟪S.starProjection (gh - grad y), Δ⟫| := by
            rw [neg_mul, ← abs_mul]; exact neg_le_abs _
        _ ≤ 1 * (p * ‖Δ‖) := mul_le_mul hβ this (abs_nonneg _) zero_le_one
        _ = p * ‖Δ‖ := one_mul _
    -- `p ‖Δ‖ = γa p (‖Δ‖/γa)` with `γa (‖Δ‖/γa)² ≤ 2.142 G`
    have c2 : p * ‖Δ‖ ≤ 1.0349 * q * R := by
      have ha : γa * (‖Δ‖ / γa) ^ 2 ≤ 2.142 * G := by
        rw [div_pow, ← mul_div_assoc, show γa * ‖Δ‖ ^ 2 / γa ^ 2 = ‖Δ‖ ^ 2 / γa by field_simp,
          div_le_iff₀ hγ]
        nlinarith
      exact prod_err_le hG hγa hp0 hpq ha (by field_simp) hR.le
    linarith
  have hβ2 : 0 ≤ (1 - β ^ 2) / (2 * γa) * ‖Δ‖ ^ 2 := by
    have : β ^ 2 ≤ 1 := by nlinarith [abs_nonneg β, sq_abs β]
    have : 0 ≤ 1 - β ^ 2 := by linarith
    positivity
  have e4 : 1.0349 * q * R = 1.0349 * bS * (R / D) * G := by simp only [q]; field_simp
  have h5 : bS * (R / D) * G ≤ 0.001 * (R / D) * G := by gcongr
  have hrd : 0 ≤ R / D * G := by positivity
  nlinarith

/-- One step of the potential (Step 3, "The potential"), with `A' = A + a`, `a² = γa A'`, `A' y = A x₋ + a z`. -/
lemma step_pot_le {bF : ℝ} (hbF : bF ≤ 0.0085) (S : Submodule ℝ E) {A A' a : ℝ} (hA0 : 0 ≤ A) (ha0 : 0 ≤ a)
    (hA : A' = A + a) (hsq : a ^ 2 = γa * A') {xm z y gh ξ u : E} (hyeq : A' • y = A • xm + a • z)
    (hz : z ∈ S) (hξ : ξ ∈ Sᗮ)
    (hsign : ⟪Sᗮ.starProjection (gh - grad y) + ξ, Sᗮ.starProjection gh + ξ⟫ ≤ 0)
    (hspan : D * ‖S.starProjection (gh - grad y)‖ ≤ bS * G) (hy : Φ y - fs ≤ 2.142 * G)
    (hcomp : ⟪gh - grad y, u⟫ ≤ bF * G) (hres : ⟪ξ, u⟫ ≤ 3 * G / 80) (hzn : ‖z‖ ≤ 5.96 * D) :
    (A' * (Φ (y - γa • (gh + ξ)) - Φ u) + ‖z - a • (gh + ξ) - u‖ ^ 2 / 2) -
      (A * (Φ xm - Φ u) + ‖z - u‖ ^ 2 / 2) ≤
      A' * (0.0010354 * (R / D) * G) + a * (0.05196 * G) := by
  have hγ := γa_pos hG hγa hR
  have hD : 0 < D := hR.trans_le hRD
  have hst := potential_step (g := gh + ξ) (u := u) hΦ hγ hA0 ha0 hA hsq hyeq
  have he1 := half_step_err_le hΦ hlow hG hR hRD hγa hbS S hξ hsign hspan hy
  have hA'0 : 0 ≤ A' := by rw [hA]; positivity
  have k1 : A' * γa * ⟪gh + ξ - grad y, gh + ξ⟫ ≤ A' * (0.0010354 * (R / D) * G) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left he1 hA'0
  have he3 := inner_err_comp_le (gh := gh) (gy := grad y) S hξ hz u
  have hp : ‖S.starProjection (gh - grad y)‖ * ‖z‖ ≤ bS * G / D * (5.96 * D) := by
    apply mul_le_mul _ hzn (norm_nonneg _) (by positivity)
    rw [le_div_iff₀ hD, mul_comm]; exact hspan
  have hp' : bS * G / D * (5.96 * D) = 5.96 * bS * G := by field_simp
  have k2 : ⟪gh + ξ - grad y, u - z⟫ ≤ 0.05196 * G := by
    have : 5.96 * bS * G ≤ 5.96 * 0.001 * G := by gcongr
    have : bF * G ≤ 0.0085 * G := mul_le_mul_of_nonneg_right hbF hG.le
    linarith
  have k3 : a * ⟪gh + ξ - grad y, u - z⟫ ≤ a * (0.05196 * G) := mul_le_mul_of_nonneg_left k2 ha0
  have k4 : 0 ≤ A' * γa / 4 * ‖gh + ξ‖ ^ 2 := by positivity
  linarith

end Steps

end BcoDim.Oct30.Count
