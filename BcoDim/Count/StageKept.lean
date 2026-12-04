/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Weights
public import BcoDim.Count.Energy
public import BcoDim.Count.KeptSize
public import BcoDim.Count.Resolvent

@[expose] public section

/-!
# One stage of the induction: the centre, the kept part and the weight of the solve's error

Three facts of one stage that Proposition 7.17 of the paper reads (Spec/Induction):

* `center_sub_eq_smul`: the next centre `y` moves from the new iterate `x` along the last step,
  `y - x = β (x - x₋)` with `β = wβ γ_a (j + 2)` (the momentum, Energy.lean item (1)).
* `norm_prox_le_add`: the proximal point `x` at `a` of `Ψ` on `S^⊥` is at most `‖a‖ + t` when `Ψ 0 ≤ Ψ v + t²/2` on
  `S^⊥` (Lemma H.4 of the paper, `KeptSizeSpec`).
* `norm_weight_le`: the weight `θ* - 2x*` of the solve's error, `θ* = -Π_{S^⊥} ∇Φ(y)`, `x*` the proximal point at
  `-Π_{S^⊥} ĝ`, is at most `‖∇Φ(y)‖ + 2(‖ĝ - ∇Φ(y)‖ + t)` (the reflected proximal bound, `ReflectProxSpec`, with
  Lemma H.4 of the paper at `-Π_{S^⊥}(ĝ - ∇Φ(y))`).
-/

open scoped RealInnerProductSpace

namespace BcoDim.Count

/-- The momentum of the accelerated method: if stage `j` takes `(x₋, z₋)` through the centre `y₋` and the step `g`
to `x = y₋ - γ_a g`, `z = z₋ - a_{j+1} g`, the next centre `y` has `y - x = wβ γ_a (j + 2) (x - x₋)`. -/
theorem center_sub_eq_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γa : ℝ} (hγ : 0 < γa)
    (j : ℕ) {xp zp yp g x z y : E}
    (hyp : wA γa (j + 1) • yp = wA γa j • xp + wa γa (j + 1) • zp)
    (hx : x = yp - γa • g) (hz : z = zp - wa γa (j + 1) • g)
    (hy : wA γa (j + 2) • y = wA γa (j + 1) • x + wa γa (j + 2) • z) :
    y - x = wβ γa (j + 2) • (x - xp) := by
  -- stage `j + 1` (momentum, Energy item (1)): `γa (z - x) = (wa (j+1) - γa) (x - xp)`
  have hm : γa • (z - x) = (wa γa (j + 1) - γa) • (x - xp) := by
    rw [hx, hz]
    exact momentum (wa_succ_pos hγ j).ne' (wA_succ j) (wa_sq hγ j) hyp
  have hA2 : wA γa (j + 2) = wA γa (j + 1) + wa γa (j + 2) := wA_succ (j + 1)
  have hsq2 : wa γa (j + 2) ^ 2 = γa * wA γa (j + 2) := wa_sq hγ (j + 1)
  have hb : 0 < wa γa (j + 2) := wa_succ_pos hγ (j + 1)
  have hAp : 0 < wA γa (j + 2) := wA_pos hγ (j + 1)
  have hbeta : wβ γa (j + 2) = (wa γa (j + 1) - γa) / wa γa (j + 2) := wβ_succ (j + 1)
  -- `wA(j+2) (y - x) = wa(j+2) (z - x)`
  have hyx : wA γa (j + 2) • (y - x) = wa γa (j + 2) • (z - x) := by
    rw [hA2] at hy ⊢
    linear_combination (norm := module) hy
  -- scaling by `wa(j+2)` and using `wa(j+2)^2 = γa wA(j+2)`
  have h5 : wA γa (j + 2) • (wa γa (j + 2) • (y - x)) = wA γa (j + 2) • (γa • (z - x)) := by
    linear_combination (norm := module) (wa γa (j + 2)) • hyx + hsq2 • (z - x)
  have h6 : wa γa (j + 2) • (y - x) = γa • (z - x) := smul_right_injective E hAp.ne' h5
  have h7 : wa γa (j + 2) • (y - x) = (wa γa (j + 1) - γa) • (x - xp) := h6.trans hm
  rw [hbeta]
  calc y - x = (wa γa (j + 2))⁻¹ • (wa γa (j + 2) • (y - x)) := (inv_smul_smul₀ hb.ne' _).symm
    _ = (wa γa (j + 2))⁻¹ • ((wa γa (j + 1) - γa) • (x - xp)) := by rw [h7]
    _ = ((wa γa (j + 1) - γa) / wa γa (j + 2)) • (x - xp) := by rw [smul_smul, div_eq_inv_mul]

/-- Lemma H.4 of the paper with the range `t²/2`: the proximal point at `a` of `Ψ` on `S^⊥` has norm at most
`‖a‖ + t`. -/
theorem norm_prox_le_add {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Submodule ℝ E) (Ψ : E → ℝ) (a x p₀ : E) (t : ℝ) (ht : 0 ≤ t) (hx : x ∈ Sᗮ) (hp₀ : p₀ ∈ Sᗮ)
    (prox_x : ∀ v ∈ Sᗮ, Ψ x + ⟪a - x, v - x⟫ ≤ Ψ v)
    (prox_p₀ : ∀ v ∈ Sᗮ, Ψ p₀ + ⟪-p₀, v - p₀⟫ ≤ Ψ v)
    (range : ∀ v ∈ Sᗮ, Ψ 0 ≤ Ψ v + t ^ 2 / 2) :
    ‖x‖ ≤ ‖a‖ + t := by
  -- Lemma H.4 of the paper at `m = t²/2`, and `√(t²/2) ≤ t`
  have key := norm_sub_le_of_prox_pair E Sᗮ Ψ a x p₀ (t ^ 2 / 2) hx hp₀ prox_x prox_p₀ range
  have hs : Real.sqrt (t ^ 2 / 2) ≤ t := (Real.sqrt_le_left ht).2 (by nlinarith [sq_nonneg t])
  linarith [key.2.2]

/-- The weight of the solve's error in the sign term: `‖θ* - 2x*‖ ≤ ‖∇Φ(y)‖ + 2(‖ĝ - ∇Φ(y)‖ + t)`, with
`θ* = -Π_{S^⊥} ∇Φ(y)`, `x*` the proximal point at `-Π_{S^⊥} ĝ` and `pq` the one at `-Π_{S^⊥}(ĝ - ∇Φ(y))`. -/
theorem norm_weight_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Submodule ℝ E) (Ψ : E → ℝ) (gh gy xs pq p₀ : E) (t : ℝ) (ht : 0 ≤ t)
    (hxs : xs ∈ Sᗮ) (hpq : pq ∈ Sᗮ) (hp₀ : p₀ ∈ Sᗮ)
    (prox_xs : ∀ v ∈ Sᗮ, Ψ xs + ⟪-Sᗮ.starProjection gh - xs, v - xs⟫ ≤ Ψ v)
    (prox_pq : ∀ v ∈ Sᗮ, Ψ pq + ⟪-Sᗮ.starProjection (gh - gy) - pq, v - pq⟫ ≤ Ψ v)
    (prox_p₀ : ∀ v ∈ Sᗮ, Ψ p₀ + ⟪-p₀, v - p₀⟫ ≤ Ψ v)
    (range : ∀ v ∈ Sᗮ, Ψ 0 ≤ Ψ v + t ^ 2 / 2) :
    ‖-Sᗮ.starProjection gy - (2 : ℝ) • xs‖ ≤ ‖gy‖ + 2 * (‖gh - gy‖ + t) := by
  -- the sum of the two centres is the centre at `gh`
  have hθq : -Sᗮ.starProjection gy + -Sᗮ.starProjection (gh - gy) = -Sᗮ.starProjection gh := by
    rw [map_sub]
    abel
  have prox_xs' : ∀ v ∈ Sᗮ, Ψ xs + ⟪-Sᗮ.starProjection gy + -Sᗮ.starProjection (gh - gy) - xs, v - xs⟫ ≤ Ψ v := by
    rw [hθq]
    exact prox_xs
  -- the reflected proximal bound
  have hR := norm_sub_two_smul_prox_le E Sᗮ Ψ (-Sᗮ.starProjection gy) (-Sᗮ.starProjection (gh - gy)) xs pq
    hxs hpq prox_xs' prox_pq
  -- Lemma H.4 of the paper at `a = -Π_{S^⊥}(gh - gy)`
  have hpq' := norm_prox_le_add S Ψ (-Sᗮ.starProjection (gh - gy)) pq p₀ t ht hpq hp₀ prox_pq prox_p₀ range
  rw [norm_neg] at hpq'
  have hP : ‖Sᗮ.starProjection (gh - gy)‖ ≤ ‖gh - gy‖ := Submodule.norm_starProjection_apply_le Sᗮ (gh - gy)
  have hG : ‖Sᗮ.starProjection gy‖ ≤ ‖gy‖ := Submodule.norm_starProjection_apply_le Sᗮ gy
  rw [norm_neg] at hR
  linarith [hR, hpq', hP, hG]

end BcoDim.Count
