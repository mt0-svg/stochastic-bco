/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PRun.Spec.VOp
public import BcoDim.Lib.Convex.Persp.Lead
public import BcoDim.Lib.Convex.Persp.Min
public import BcoDim.Lib.Convex.Persp.Sign

/-!
# The bridge from the perspective problem to the count's `VOpHyp`: `vOpBridge : VOpBridgeSpec`

The three facts of `VOpBridgeSpec` (BcoDim/PRun/Spec/VOp.lean) for the exact operation `v = Π_V p + Π_U a` at the
minimiser `(p, z)` of the perspective problem, from `perspMin_spec` (the minimiser exists), `persp_lead` (the lead (2)
and the size (5)) and `persp_sign` (the sign (6)). The helpers live in `BcoDim.PRun.VOpAux`.

* Lead: `a - v = Π_V (a - p)` is orthogonal to `s` in `U = span s`, so `⟪a - v, ū - s⟫ = 2 ⟪a - v, ū/2⟫`, and (2) at
  `u = ū/2` with `‖Π_U u‖ ≤ K/2` and `ωz ≤ ω^{1/2} Q^{1/2}`, `ρ|Π_U p| ≤ ρ^{1/2} Q^{1/2}` from (5), where
  `Q = a_ab² + 2bλ + ωλ²`.
* Sign: (6) at `U = span s` with `a = g + (a - g)`.
* Size: `‖Π_V p‖ ≤ 2 ‖Π_V a‖ + (2bλ + ωλ²)^{1/2}` from (5), then Pythagoras for `v`, `a`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace BcoDim.PRun

namespace VOpAux

/-- A real `x` is at most `T` when `x² ≤ T²` and `T ≥ 0`. -/
theorem le_of_sq_le_of_nonneg (x T : ℝ) (hT : 0 ≤ T) (h : x ^ 2 ≤ T ^ 2) : x ≤ T := by
  nlinarith

/-- `D ≤ A + s` from `D² ≤ A² + e` with `s = e^{1/2}`. -/
theorem le_add_of_sq_le (D A s e : ℝ) (hA : 0 ≤ A) (hs : 0 ≤ s) (hs2 : s ^ 2 = e) (h : D ^ 2 ≤ A ^ 2 + e) :
    D ≤ A + s :=
  le_of_sq_le_of_nonneg D (A + s) (add_nonneg hA hs) (by nlinarith [mul_nonneg hA hs])

/-- The minimiser chosen by `perspMin` lies in the cone and minimises the objective over it. -/
theorem perspMin_props {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Submodule ℝ E) (Ecut : Set E) (M : E → ℝ) (P : ℝ → ℝ) (B b ρ ω lam CP : ℝ) (a : E)
    (hD : BcoDim.Lib.PerspData Ecut M P B b ρ ω lam CP) :
    BcoDim.Lib.perspMin U Ecut M P B b ρ ω lam a ∈ BcoDim.Lib.perspCone Ecut lam ∧
      ∀ y ∈ BcoDim.Lib.perspCone Ecut lam,
        BcoDim.Lib.perspObj U M P B b ρ ω a (BcoDim.Lib.perspMin U Ecut M P B b ρ ω lam a) ≤
          BcoDim.Lib.perspObj U M P B b ρ ω a y :=
  Classical.epsilon_spec (BcoDim.Lib.perspMin_spec E U Ecut M P B b ρ ω lam CP a hD).exists

/-- The discarded part of the output: `a - (Π_V p + Π_U a) = Π_V (a - p)`. -/
theorem sub_out {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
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

/-- The `Π_V` part of a vector is orthogonal to the `Π_U` part of another. -/
theorem inner_perp_proj {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Submodule ℝ E) (x y : E) :
    ⟪Uᗮ.starProjection x, U.starProjection y⟫ = 0 :=
  Submodule.inner_left_of_mem_orthogonal (U.starProjection_apply_mem y) (Uᗮ.starProjection_apply_mem x)

/-- The real algebra of the size: `x ≤ 2 a_ab + s` from `x² = Pn² + Bn²`, `Pn ≤ 2A + s`, `n² = A² + Bn²` and
`A ≤ n ≤ a_ab`, with `s ≥ 0`. -/
theorem size_alg (x Pn A Bn n aAb s : ℝ) (hn0 : 0 ≤ n) (hn : n ≤ aAb) (hA0 : 0 ≤ A) (hAn : A ≤ n) (hs : 0 ≤ s)
    (hPn0 : 0 ≤ Pn) (hPn : Pn ≤ 2 * A + s) (hx : x ^ 2 = Pn ^ 2 + Bn ^ 2) (hn2 : n ^ 2 = A ^ 2 + Bn ^ 2) :
    x ≤ 2 * aAb + s := by
  have hAaa : A ≤ aAb := hAn.trans hn
  have hT : 0 ≤ 2 * aAb + s := by linarith
  have h1 : Pn * Pn ≤ (2 * A + s) * (2 * A + s) := mul_self_le_mul_self hPn0 hPn
  have h2 : A * s ≤ aAb * s := mul_le_mul_of_nonneg_right hAaa hs
  have h3 : A * A ≤ aAb * aAb := mul_self_le_mul_self hA0 hAaa
  have h4 : n * n ≤ aAb * aAb := mul_self_le_mul_self hn0 hn
  refine le_of_sq_le_of_nonneg x (2 * aAb + s) hT ?_
  nlinarith

/-- The size of `v = Π_V p + Π_U a` from the size (5) of the minimiser `(p, z)`. -/
theorem size_norm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Submodule ℝ E) (a p : E) (b ρ ω lam z aAb : ℝ) (hb : 0 ≤ b) (hlam : 0 < lam) (hω : 0 ≤ ω) (hρ : 0 ≤ ρ)
    (ha : ‖a‖ ≤ aAb)
    (h5 : ‖Uᗮ.starProjection (p - a)‖ ^ 2 + ρ * ‖U.starProjection p‖ ^ 2 + ω * z ^ 2 ≤
      ‖Uᗮ.starProjection a‖ ^ 2 + 2 * b * lam + ω * lam ^ 2) :
    ‖Uᗮ.starProjection p + U.starProjection a‖ ≤ 2 * aAb + Real.sqrt (2 * b * lam + ω * lam ^ 2) := by
  have he : 0 ≤ 2 * b * lam + ω * lam ^ 2 :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hb) hlam.le) (mul_nonneg hω (sq_nonneg lam))
  have hs0 : 0 ≤ Real.sqrt (2 * b * lam + ω * lam ^ 2) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (2 * b * lam + ω * lam ^ 2) ^ 2 = 2 * b * lam + ω * lam ^ 2 := Real.sq_sqrt he
  have hD2 : ‖Uᗮ.starProjection (p - a)‖ ^ 2 ≤
      ‖Uᗮ.starProjection a‖ ^ 2 + (2 * b * lam + ω * lam ^ 2) := by
    have h1 := mul_nonneg hρ (sq_nonneg ‖U.starProjection p‖)
    have h2 := mul_nonneg hω (sq_nonneg z)
    linarith
  have hD := le_add_of_sq_le _ _ _ _ (norm_nonneg _) hs0 hs2 hD2
  have hpv : Uᗮ.starProjection p = Uᗮ.starProjection (p - a) + Uᗮ.starProjection a := by
    rw [← map_add, sub_add_cancel]
  have hPn : ‖Uᗮ.starProjection p‖ ≤ 2 * ‖Uᗮ.starProjection a‖ + Real.sqrt (2 * b * lam + ω * lam ^ 2) := by
    rw [hpv]
    have := norm_add_le (Uᗮ.starProjection (p - a)) (Uᗮ.starProjection a)
    linarith
  have hperp_a : ⟪U.starProjection a, Uᗮ.starProjection a⟫ = 0 := by
    rw [real_inner_comm]
    exact inner_perp_proj U a a
  have hn2 : ‖a‖ ^ 2 = ‖Uᗮ.starProjection a‖ ^ 2 + ‖U.starProjection a‖ ^ 2 := by
    conv_lhs => rw [← Submodule.starProjection_add_starProjection_orthogonal (K := U) a]
    rw [norm_add_sq_real, hperp_a]
    ring
  have hperp_p : ⟪Uᗮ.starProjection p, U.starProjection a⟫ = 0 := inner_perp_proj U p a
  have hv2 : ‖Uᗮ.starProjection p + U.starProjection a‖ ^ 2 =
      ‖Uᗮ.starProjection p‖ ^ 2 + ‖U.starProjection a‖ ^ 2 := by
    rw [norm_add_sq_real, hperp_p]
    ring
  exact size_alg ‖Uᗮ.starProjection p + U.starProjection a‖ ‖Uᗮ.starProjection p‖ ‖Uᗮ.starProjection a‖
    ‖U.starProjection a‖ ‖a‖ aAb (Real.sqrt (2 * b * lam + ω * lam ^ 2)) (norm_nonneg a) ha (norm_nonneg _)
    (Uᗮ.norm_starProjection_apply_le a) hs0 (norm_nonneg _) hPn hv2 hn2

/-- The real algebra of the lead: `b + ωz + ρ y K/2 ≤ β_lead` from `ωz² ≤ Q` and `ρy² ≤ Q`. -/
theorem lead_alg (b ρ ω lam K aAb z y : ℝ) (hρ : 0 ≤ ρ) (hω : 0 ≤ ω) (hK : 0 ≤ K)
    (hz2 : ω * z ^ 2 ≤ aAb ^ 2 + 2 * b * lam + ω * lam ^ 2)
    (hy2 : ρ * y ^ 2 ≤ aAb ^ 2 + 2 * b * lam + ω * lam ^ 2) :
    b + ω * z + ρ * y * (K / 2) ≤ BcoDim.PRun.bleadOf b ρ ω lam K aAb := by
  unfold BcoDim.PRun.bleadOf
  have h1 : Real.sqrt ω * z ≤ Real.sqrt (aAb ^ 2 + 2 * b * lam + ω * lam ^ 2) :=
    Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt hω]; exact hz2)
  have h2 : Real.sqrt ρ * y ≤ Real.sqrt (aAb ^ 2 + 2 * b * lam + ω * lam ^ 2) :=
    Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt hρ]; exact hy2)
  have h3 : ω * z ≤ Real.sqrt ω * Real.sqrt (aAb ^ 2 + 2 * b * lam + ω * lam ^ 2) := by
    have e : ω * z = Real.sqrt ω * (Real.sqrt ω * z) := by
      rw [← mul_assoc, Real.mul_self_sqrt hω]
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
  have h4 : ρ * y ≤ Real.sqrt ρ * Real.sqrt (aAb ^ 2 + 2 * b * lam + ω * lam ^ 2) := by
    have e : ρ * y = Real.sqrt ρ * (Real.sqrt ρ * y) := by
      rw [← mul_assoc, Real.mul_self_sqrt hρ]
    rw [e]
    exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  have h5 : ρ * y * (K / 2) ≤ Real.sqrt ρ * Real.sqrt (aAb ^ 2 + 2 * b * lam + ω * lam ^ 2) * (K / 2) :=
    mul_le_mul_of_nonneg_right h4 (by linarith)
  linarith

/-- The lead bound (2) on `⟪a - v, ū - s⟫` for the minimiser `x` of the perspective problem with `s ∈ U`. -/
theorem lead_of_min {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Submodule ℝ E) (Ecut : Set E) (M : E → ℝ) (P : ℝ → ℝ) (B b ρ ω lam CP K aAb : ℝ)
    (hD : BcoDim.Lib.PerspData Ecut M P B b ρ ω lam CP) (ub a s : E) (x : E × ℝ)
    (hxc : x ∈ BcoDim.Lib.perspCone Ecut lam)
    (hxm : ∀ y ∈ BcoDim.Lib.perspCone Ecut lam,
      BcoDim.Lib.perspObj U M P B b ρ ω a x ≤ BcoDim.Lib.perspObj U M P B b ρ ω a y)
    (hu : (1 / 2 : ℝ) • ub ∈ Ecut) (hMu : M ((1 / 2 : ℝ) • ub) ≤ B) (hK : ‖ub‖ ≤ K) (ha : ‖a‖ ≤ aAb)
    (hsU : s ∈ U) :
    ⟪a - BcoDim.Lib.perspOut U a x, ub - s⟫ ≤ 2 * BcoDim.PRun.bleadOf b ρ ω lam K aAb := by
  have hK0 : 0 ≤ K := (norm_nonneg ub).trans hK
  obtain ⟨hL1, hL2⟩ := BcoDim.Lib.persp_lead E U Ecut M P B b ρ ω lam CP a x hD hxc hxm
  have hperp : ⟪a - BcoDim.Lib.perspOut U a x, s⟫ = 0 := by
    unfold BcoDim.Lib.perspOut
    rw [sub_out U a x.1]
    exact Submodule.inner_left_of_mem_orthogonal hsU (Uᗮ.starProjection_apply_mem _)
  have hsplit : ⟪a - BcoDim.Lib.perspOut U a x, ub - s⟫ =
      2 * ⟪a - BcoDim.Lib.perspOut U a x, (1 / 2 : ℝ) • ub⟫ := by
    rw [inner_sub_right, hperp, sub_zero, real_inner_smul_right]
    ring
  have hlead := hL1 ((1 / 2 : ℝ) • ub) hu hMu
  have hU : ‖U.starProjection ((1 / 2 : ℝ) • ub)‖ ≤ K / 2 := by
    refine (U.norm_starProjection_apply_le _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  have hy : ρ * ‖U.starProjection x.1‖ * ‖U.starProjection ((1 / 2 : ℝ) • ub)‖ ≤
      ρ * ‖U.starProjection x.1‖ * (K / 2) :=
    mul_le_mul_of_nonneg_left hU (mul_nonneg hD.ρ_pos.le (norm_nonneg _))
  have hAsq : ‖Uᗮ.starProjection a‖ ^ 2 ≤ aAb ^ 2 := by
    have h' : ‖Uᗮ.starProjection a‖ ≤ aAb := (Uᗮ.norm_starProjection_apply_le a).trans ha
    nlinarith [norm_nonneg (Uᗮ.starProjection a)]
  have hz2 : ω * x.2 ^ 2 ≤ aAb ^ 2 + 2 * b * lam + ω * lam ^ 2 := by
    linarith [mul_nonneg hD.ρ_pos.le (sq_nonneg ‖U.starProjection x.1‖),
      sq_nonneg ‖Uᗮ.starProjection (x.1 - a)‖]
  have hy2 : ρ * ‖U.starProjection x.1‖ ^ 2 ≤ aAb ^ 2 + 2 * b * lam + ω * lam ^ 2 := by
    linarith [mul_nonneg hD.ω_pos.le (sq_nonneg x.2), sq_nonneg ‖Uᗮ.starProjection (x.1 - a)‖]
  have hfin := lead_alg b ρ ω lam K aAb x.2 ‖U.starProjection x.1‖ hD.ρ_pos.le hD.ω_pos.le hK0 hz2 hy2
  rw [hsplit]
  linarith [hlead, hy, hfin]

/-- The size bound `‖v‖ ≤ v_max` of the exact operation at the minimiser `x`. -/
theorem size_of_min {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Submodule ℝ E) (Ecut : Set E) (M : E → ℝ) (P : ℝ → ℝ) (B b ρ ω lam CP aAb : ℝ)
    (hD : BcoDim.Lib.PerspData Ecut M P B b ρ ω lam CP) (a : E) (x : E × ℝ)
    (hxc : x ∈ BcoDim.Lib.perspCone Ecut lam)
    (hxm : ∀ y ∈ BcoDim.Lib.perspCone Ecut lam,
      BcoDim.Lib.perspObj U M P B b ρ ω a x ≤ BcoDim.Lib.perspObj U M P B b ρ ω a y)
    (ha : ‖a‖ ≤ aAb) :
    ‖BcoDim.Lib.perspOut U a x‖ ≤ BcoDim.PRun.vmaxOf b ω lam aAb := by
  obtain ⟨-, hL2⟩ := BcoDim.Lib.persp_lead E U Ecut M P B b ρ ω lam CP a x hD hxc hxm
  unfold BcoDim.Lib.perspOut BcoDim.PRun.vmaxOf
  exact size_norm U a x.1 b ρ ω lam x.2 aAb hD.b_nonneg hD.lam_pos hD.ω_pos.le hD.ρ_pos.le ha hL2

end VOpAux

/-- The three facts of `VOpBridgeSpec` for the exact operation: the lead, the sign and the size. -/
theorem vOpBridge : VOpBridgeSpec := by
  intro E _ _ _ Ecut M P B b ρ ω lam CP K aAb ub hD hu hMu hK
  refine ⟨?_, ?_, ?_⟩
  · intro a s ha _
    obtain ⟨hxc, hxm⟩ := VOpAux.perspMin_props (Submodule.span ℝ {s}) Ecut M P B b ρ ω lam CP a hD
    exact VOpAux.lead_of_min (Submodule.span ℝ {s}) Ecut M P B b ρ ω lam CP K aAb hD ub a s _ hxc hxm hu hMu hK
      ha (Submodule.mem_span_singleton_self s)
  · intro a s g ν hν hC
    obtain ⟨hxc, hxm⟩ := VOpAux.perspMin_props (Submodule.span ℝ {s}) Ecut M P B b ρ ω lam CP a hD
    exact (BcoDim.Lib.persp_sign E (Submodule.span ℝ {s}) Ecut M P B b ρ ω lam CP a _ hD hxc hxm).2.2
      g (a - g) ν (by abel) hν hC
  · intro a s ha
    obtain ⟨hxc, hxm⟩ := VOpAux.perspMin_props (Submodule.span ℝ {s}) Ecut M P B b ρ ω lam CP a hD
    exact VOpAux.size_of_min (Submodule.span ℝ {s}) Ecut M P B b ρ ω lam CP aAb hD a _ hxc hxm ha

end BcoDim.PRun
