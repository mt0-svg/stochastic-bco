/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.Saddle.SadAux
public import BcoDim.Lib.Convex.Persp.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Lemmas "The point x⋆" and "Strong monotonicity at x⋆"

`sad_of`: the saddle point of the perspective problem's saddle function and the inequality
`ω ‖x - x⋆‖²_M ≤ ⟪F(x), x - x⋆⟫` on `X₂ = C × [0, 2]` (`SadSpec`), from the two first-order inequalities of
`SadConvexSpec` and `SadConcaveSpec`.

* The level function `ψ_r(q) = q (r - B) - P(q)` has a maximiser on `[0, 2]` (`sad_exists_max`); at a maximiser `q`,
  `(r - B - P'(q))(q' - q) ≤ 0` on `[0, 2]` (Fermat's rule within the interval, `sad_max_deriv`), so
  `ψ_r(q') ≤ ψ_r(q) - (q' - q)²/2` (`sad_max_strong`), and maximisers at two levels are at most `|r - r'|` apart
  (`sad_max_lip`).
* Problem (1)'s objective is `L(u, q_u)` at a maximiser `q_u` of `ψ_{M(w)}` (`sad_obj_eq`), and at least `L(u, q)` for
  every `q ∈ [0, 2]` (`sad_le_obj`).
* The variational inequality in `(p, z)` at `x⋆ = (u⋆, q⋆)` (`sad_vi`): for `u_t = u⋆ + t (u - u⋆)` and a maximiser
  `q_t` at `u_t`, the first-order inequality at `(u_t, q_t)` towards `(u⋆, q_t)` and the minimality of `u⋆` give
  `t ⟪∇_u L(u_t, q_t), u - u⋆⟫ ≥ L(u_t, q_t) - L(u⋆, q_t) ≥ 0`; as `t → 0⁺`, `q_t → q⋆` (Lipschitz in the level) and
  the gradient is continuous.
* The combination (the four first-order inequalities of the proof of Lemma "Strong monotonicity at x⋆", with the variational inequality at `x⋆` and the
  maximality of `q⋆` in place of the values of `L`) gives `⟪F(x), x - x⋆⟫ ≥ ω ‖u - u⋆‖² + ((z + z⋆)/2)(q - q⋆)²`,
  and `(z + z⋆)/2 ≥ λ ≥ ω σ`.
-/

@[expose] public section

open Filter Topology Set
open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-! ### The level function in `q` -/

section Max

variable {P dP : ℝ → ℝ}

/-- The level function has a maximiser on `[0, 2]`. -/
theorem sad_exists_max (hP : ContinuousOn P (Icc 0 2)) (B r : ℝ) :
    ∃ q ∈ Icc (0 : ℝ) 2, ∀ q' ∈ Icc (0 : ℝ) 2, q' * (r - B) - P q' ≤ q * (r - B) - P q := by
  have hc : ContinuousOn (fun q => q * (r - B) - P q) (Icc 0 2) :=
    (continuousOn_id.mul continuousOn_const).sub hP
  obtain ⟨q, hq, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_two) hc
  exact ⟨q, hq, fun q' hq' => isMaxOn_iff.1 hmax q' hq'⟩

/-- Fermat's rule at a maximiser of the level function within `[0, 2]`. -/
theorem sad_max_deriv (hd : ∀ q ∈ Icc (0 : ℝ) 2, HasDerivAt P (dP q) q) {B r q : ℝ} (hq : q ∈ Icc (0 : ℝ) 2)
    (hmax : ∀ q' ∈ Icc (0 : ℝ) 2, q' * (r - B) - P q' ≤ q * (r - B) - P q) {q' : ℝ} (hq' : q' ∈ Icc (0 : ℝ) 2) :
    (r - B - dP q) * (q' - q) ≤ 0 := by
  have hD : HasDerivAt (fun x => x * (r - B) - P x) (1 * (r - B) - dP q) q :=
    ((hasDerivAt_id q).mul_const (r - B)).sub (hd q hq)
  have hloc : IsLocalMaxOn (fun x => x * (r - B) - P x) (Icc 0 2) q := (isMaxOn_iff.2 hmax).isLocalMaxOn
  have hy : q' - q ∈ posTangentConeAt (Icc (0 : ℝ) 2) q :=
    sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc 0 2).segment_subset hq hq')
  have h := hloc.hasFDerivWithinAt_nonpos hD.hasFDerivAt.hasFDerivWithinAt hy
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h
  linarith [mul_comm (q' - q) (r - B - dP q)]

/-- At a maximiser of the level function, `ψ_r(q') ≤ ψ_r(q) - (q' - q)²/2` on `[0, 2]`. -/
theorem sad_max_strong (hd : ∀ q ∈ Icc (0 : ℝ) 2, HasDerivAt P (dP q) q)
    (hcvx : ∀ q ∈ Icc (0 : ℝ) 2, ∀ q' ∈ Icc (0 : ℝ) 2, P q + dP q * (q' - q) + (q' - q) ^ 2 / 2 ≤ P q')
    {B r q : ℝ} (hq : q ∈ Icc (0 : ℝ) 2)
    (hmax : ∀ q' ∈ Icc (0 : ℝ) 2, q' * (r - B) - P q' ≤ q * (r - B) - P q) {q' : ℝ} (hq' : q' ∈ Icc (0 : ℝ) 2) :
    q' * (r - B) - P q' ≤ q * (r - B) - P q - (q' - q) ^ 2 / 2 := by
  have h1 := sad_max_deriv hd hq hmax hq'
  have h2 := hcvx q hq q' hq'
  have e : q' * (r - B) - P q' - (q * (r - B) - P q - (q' - q) ^ 2 / 2) =
      (r - B - dP q) * (q' - q) - (P q' - (P q + dP q * (q' - q) + (q' - q) ^ 2 / 2)) := by ring
  linarith

/-- Maximisers of the level function at two levels are at most the levels' distance apart. -/
theorem sad_max_lip (hd : ∀ q ∈ Icc (0 : ℝ) 2, HasDerivAt P (dP q) q)
    (hcvx : ∀ q ∈ Icc (0 : ℝ) 2, ∀ q' ∈ Icc (0 : ℝ) 2, P q + dP q * (q' - q) + (q' - q) ^ 2 / 2 ≤ P q')
    {B r r' q q' : ℝ} (hq : q ∈ Icc (0 : ℝ) 2) (hq' : q' ∈ Icc (0 : ℝ) 2)
    (hmax : ∀ x ∈ Icc (0 : ℝ) 2, x * (r - B) - P x ≤ q * (r - B) - P q)
    (hmax' : ∀ x ∈ Icc (0 : ℝ) 2, x * (r' - B) - P x ≤ q' * (r' - B) - P q') :
    |q - q'| ≤ |r - r'| := by
  have h1 := sad_max_strong hd hcvx hq hmax hq'
  have h2 := sad_max_strong hd hcvx hq' hmax' hq
  have h3 : (q - q') ^ 2 ≤ (q - q') * (r - r') := by nlinarith
  have h4 : (q - q') * (r - r') ≤ |q - q'| * |r - r'| := by
    rw [← abs_mul]; exact le_abs_self _
  have h5 : |q - q'| * |q - q'| ≤ |q - q'| * |r - r'| := by
    have : |q - q'| * |q - q'| = (q - q') ^ 2 := by rw [← abs_mul, abs_mul_self, sq]
    linarith
  by_contra hc
  push Not at hc
  have hpos : 0 < |q - q'| := lt_of_le_of_lt (abs_nonneg _) hc
  have := lt_of_le_of_lt h5 (mul_lt_mul_of_pos_left hc hpos)
  exact lt_irrefl _ this

end Max

/-! ### The objective of problem (1) as the maximum of the saddle function -/

section Obj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (U : Submodule ℝ E) [U.HasOrthogonalProjection]
  (M : E → ℝ) (P : ℝ → ℝ) (B b ρ ω : ℝ) (a : E)

/-- At a maximiser `q` of the level function at `u`, problem (1)'s objective is `L(u, q)`. -/
theorem sad_obj_eq {u : E × ℝ} {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 2)
    (hmax : ∀ q' ∈ Icc (0 : ℝ) 2,
      q' * (M (u.2⁻¹ • u.1) - B) - P q' ≤ q * (M (u.2⁻¹ • u.1) - B) - P q) :
    perspObj U M P B b ρ ω a u = sadL U M P B b ρ ω a (u.1, u.2, q) := by
  have hchi : chiPen P B (M (u.2⁻¹ • u.1)) = q * (M (u.2⁻¹ • u.1) - B) - P q := by
    refine le_antisymm (PerspAux.chiPen_le_of _ _ _ _ hmax) ?_
    unfold chiPen
    refine le_csSup ⟨q * (M (u.2⁻¹ • u.1) - B) - P q, ?_⟩ ⟨q, hq, rfl⟩
    rintro _ ⟨q', hq', rfl⟩
    exact hmax q' hq'
  unfold perspObj sadL persp
  simp only
  rw [hchi]
  ring

/-- With `u.2 ≥ 0` and a maximiser `q₀` at `u`, `L(u, q) ≤ L(u, q₀)` for every `q ∈ [0, 2]`. -/
theorem sad_le_at_max {u : E × ℝ} (hz : 0 ≤ u.2) {q₀ q : ℝ}
    (hmax : ∀ q' ∈ Icc (0 : ℝ) 2,
      q' * (M (u.2⁻¹ • u.1) - B) - P q' ≤ q₀ * (M (u.2⁻¹ • u.1) - B) - P q₀) (hq : q ∈ Icc (0 : ℝ) 2) :
    sadL U M P B b ρ ω a (u.1, u.2, q) ≤ sadL U M P B b ρ ω a (u.1, u.2, q₀) := by
  unfold sadL
  have := mul_le_mul_of_nonneg_left (hmax q hq) hz
  simp only
  nlinarith

end Obj

/-! ### The variational inequality at the saddle point -/

section VI

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {U : Submodule ℝ E}
  {K : Set E} {M : E → ℝ} {gM : E → E} {P dP : ℝ → ℝ} {B b ρ ω lam : ℝ} {a : E}

/-- The point `u + t (v - u)` of the segment. -/
private abbrev segPt (u v : E × ℝ) (t : ℝ) : E × ℝ := (u.1 + t • (v.1 - u.1), u.2 + t * (v.2 - u.2))

omit [FiniteDimensional ℝ E] in
private theorem segPt_mem (hK : Convex ℝ K) (hlam : 0 < lam) {u v : E × ℝ} (hu : u ∈ perspCone K lam)
    (hv : v ∈ perspCone K lam) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : segPt u v t ∈ perspCone K lam := by
  have hc := perspCone_convex E K lam hK hlam hu hv (by linarith : 0 ≤ 1 - t) ht0 (by ring)
  have e : (1 - t) • u + t • v = segPt u v t := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst]; module
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
  rwa [e] at hc

/-- The variational inequality in `(p, z)` at `x⋆ = (u⋆, q⋆)`: `⟪∇_u L(x⋆), v - u⋆⟫ ≥ 0` on the cone. -/
theorem sad_vi (hconv : SadConvexSpec) (hK : Convex ℝ K) (hM : ∀ w w', M w + ⟪gM w, w' - w⟫ ≤ M w')
    (hMc : Continuous M) (hgc : Continuous gM) (hd : ∀ q ∈ Icc (0 : ℝ) 2, HasDerivAt P (dP q) q)
    (hcvx : ∀ q ∈ Icc (0 : ℝ) 2, ∀ q' ∈ Icc (0 : ℝ) 2, P q + dP q * (q' - q) + (q' - q) ^ 2 / 2 ≤ P q')
    (hρ : 0 < ρ) (hω : 0 < ω) (hω1 : ω ≤ 1) (hlam : 0 < lam) {u : E × ℝ} (hu : u ∈ perspCone K lam)
    (hmin : ∀ y ∈ perspCone K lam, perspObj U M P B b ρ ω a u ≤ perspObj U M P B b ρ ω a y) {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 2)
    (hqmax : ∀ q' ∈ Icc (0 : ℝ) 2,
      q' * (M (u.2⁻¹ • u.1) - B) - P q' ≤ q * (M (u.2⁻¹ • u.1) - B) - P q)
    {v : E × ℝ} (hv : v ∈ perspCone K lam) :
    0 ≤ ⟪(sadF U M gM P dP B b ρ ω a (u.1, u.2, q)).1, v.1 - u.1⟫ +
      (sadF U M gM P dP B b ρ ω a (u.1, u.2, q)).2.1 * (v.2 - u.2) := by
  have hPc : ContinuousOn P (Icc 0 2) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  -- the maximiser along the segment
  have hex := fun t : ℝ => sad_exists_max hPc B (M ((segPt u v t).2⁻¹ • (segPt u v t).1))
  choose qt hqt hqtmax using hex
  set G : ℝ → ℝ := fun t => ⟪(sadF U M gM P dP B b ρ ω a ((segPt u v t).1, (segPt u v t).2, qt t)).1, v.1 - u.1⟫ +
      (sadF U M gM P dP B b ρ ω a ((segPt u v t).1, (segPt u v t).2, qt t)).2.1 * (v.2 - u.2) with hG
  have hz0 : 0 < u.2 := lt_of_lt_of_le hlam hu.1
  -- `G t ≥ 0` on `(0, 1]`
  have hpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ G t := by
    intro t ht
    have hmem := segPt_mem hK hlam hu hv ht.1.le ht.2
    have hzt : 0 < (segPt u v t).2 := lt_of_lt_of_le hlam hmem.1
    have h1 := hconv E U M gM P dP B b ρ ω a ((segPt u v t).1, (segPt u v t).2, qt t) (u.1, u.2, qt t) hM hρ.le
      hω.le hω1 hzt hz0 (hqt t).1 rfl
    have hN : 0 ≤ sadNormSq U ρ 0 ((u.1, u.2, qt t) - ((segPt u v t).1, (segPt u v t).2, qt t)) := by
      unfold sadNormSq; positivity
    have h2 : perspObj U M P B b ρ ω a (segPt u v t) =
        sadL U M P B b ρ ω a ((segPt u v t).1, (segPt u v t).2, qt t) := sad_obj_eq U M P B b ρ ω a (hqt t) (hqtmax t)
    have h3 := hmin _ hmem
    have h4 : sadL U M P B b ρ ω a (u.1, u.2, qt t) ≤ perspObj U M P B b ρ ω a u := by
      rw [sad_obj_eq U M P B b ρ ω a hq hqmax]
      exact sad_le_at_max U M P B b ρ ω a hz0.le hqmax (hqt t)
    have e1 : u.1 - (segPt u v t).1 = (-t) • (v.1 - u.1) := by module
    have e2 : u.2 - (segPt u v t).2 = -t * (v.2 - u.2) := by ring
    simp only [e1, e2, inner_smul_right] at h1
    have h5 : t * G t ≥ 0 := by
      rw [hG]
      simp only
      nlinarith
    exact nonneg_of_mul_nonneg_right (by linarith) ht.1
  -- the limit `t → 0⁺`
  have hp : Tendsto (fun t : ℝ => (segPt u v t).1) (𝓝 0) (𝓝 u.1) := by
    have : Continuous fun t : ℝ => (segPt u v t).1 := by fun_prop
    simpa [segPt] using this.tendsto 0
  have hz : Tendsto (fun t : ℝ => (segPt u v t).2) (𝓝 0) (𝓝 u.2) := by
    have : Continuous fun t : ℝ => (segPt u v t).2 := by fun_prop
    simpa [segPt] using this.tendsto 0
  have hw : Tendsto (fun t : ℝ => (segPt u v t).2⁻¹ • (segPt u v t).1) (𝓝 0) (𝓝 (u.2⁻¹ • u.1)) :=
    (hz.inv₀ hz0.ne').smul hp
  have hr : Tendsto (fun t : ℝ => M ((segPt u v t).2⁻¹ • (segPt u v t).1)) (𝓝 0) (𝓝 (M (u.2⁻¹ • u.1))) :=
    (hMc.tendsto _).comp hw
  have hq0 : Tendsto qt (𝓝 0) (𝓝 q) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hr0 : Tendsto (fun t : ℝ => ‖M ((segPt u v t).2⁻¹ • (segPt u v t).1) - M (u.2⁻¹ • u.1)‖) (𝓝 0)
        (𝓝 0) := (tendsto_iff_norm_sub_tendsto_zero.1 hr)
    refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) hr0
    simp only [Real.norm_eq_abs]
    exact sad_max_lip hd hcvx (hqt t) hq (hqtmax t) hqmax
  have hlim : Tendsto G (𝓝 0) (𝓝 (⟪(sadF U M gM P dP B b ρ ω a (u.1, u.2, q)).1, v.1 - u.1⟫ +
      (sadF U M gM P dP B b ρ ω a (u.1, u.2, q)).2.1 * (v.2 - u.2))) := by
    have hPq : Tendsto (fun t => P (qt t)) (𝓝 0) (𝓝 (P q)) := ((hd q hq).continuousAt.tendsto).comp hq0
    have hgw := (hgc.tendsto _).comp hw
    rw [hG]
    simp only [sadF]
    refine Tendsto.add (Tendsto.inner (((((Uᗮ.starProjection).continuous.tendsto _).comp (hp.sub tendsto_const_nhds)).add
      ((((U.starProjection).continuous.tendsto _).comp hp).const_smul ρ)).add (hq0.smul hgw)) tendsto_const_nhds)
      (Tendsto.mul ?_ tendsto_const_nhds)
    exact ((((tendsto_const_nhds.mul hz).add tendsto_const_nhds).add
      (hq0.mul ((hr.sub tendsto_const_nhds).sub (hgw.inner hw)))).sub hPq)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ G t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact hpos t ⟨ht.1, ht.2.le⟩
  exact ge_of_tendsto (hlim.mono_left nhdsWithin_le_nhds) hev

end VI

/-! ### Lemmas "The point x⋆" and "Strong monotonicity at x⋆" -/

/-- **Lemmas "The point x⋆" and "Strong monotonicity at x⋆"**, from the two first-order inequalities. -/
theorem sad_of (hconv : SadConvexSpec) (hconc : SadConcaveSpec) : SadSpec := by
  intro E _ _ _ U K M gM P dP B b ρ ω lam σ a u hK hM hMc hgc hd hcvx hρ hω hω1 hlam hσ hωσ hu hmin
  have hPc : ContinuousOn P (Icc 0 2) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  obtain ⟨q, hq, hqmax⟩ := sad_exists_max hPc B (M (u.2⁻¹ • u.1))
  refine ⟨q, hq, hqmax, fun x hx hxq => ?_⟩
  have hz0 : 0 < u.2 := lt_of_lt_of_le hlam hu.1
  have hzx : 0 < x.2.1 := lt_of_lt_of_le hlam hx.1
  have h1 := hconv E U M gM P dP B b ρ ω a x (u.1, u.2, x.2.2) hM hρ.le hω.le hω1 hzx hz0 hxq.1 rfl
  have h2 := hconc E U M gM P dP B b ρ ω a x (x.1, x.2.1, q) hcvx hzx.le hxq hq rfl rfl
  have hvi := sad_vi hconv hK hM hMc hgc hd hcvx hρ hω hω1 hlam hu hmin hq hqmax (v := (x.1, x.2.1)) hx
  have h3 := hconv E U M gM P dP B b ρ ω a (u.1, u.2, q) (x.1, x.2.1, q) hM hρ.le hω.le hω1 hz0 hzx hq.1 rfl
  have h4 := hconc E U M gM P dP B b ρ ω a (u.1, u.2, q) (u.1, u.2, x.2.2) hcvx hz0.le hq hxq rfl rfl
  have hfer := sad_max_deriv hd hq hqmax hxq
  have hF4 : 0 ≤ (sadF U M gM P dP B b ρ ω a (u.1, u.2, q)).2.2 * (x.2.2 - q) := by
    have h := mul_nonpos_of_nonneg_of_nonpos hz0.le hfer
    have e : (sadF U M gM P dP B b ρ ω a (u.1, u.2, q)).2.2 * (x.2.2 - q) =
        -(u.2 * ((M (u.2⁻¹ • u.1) - B - dP q) * (x.2.2 - q))) := by
      simp only [sadF]; ring
    rw [e]; linarith
  have hN : sadNormSq U ρ 0 ((u.1, u.2, x.2.2) - x) = sadNormSq U ρ 0 ((x.1, x.2.1, q) - (u.1, u.2, q)) := by
    simp only [sadNormSq, Prod.fst_sub, Prod.snd_sub, map_sub]
    rw [norm_sub_rev (Uᗮ.starProjection u.1), norm_sub_rev (U.starProjection u.1)]
    ring
  have hNσ : sadNormSq U ρ σ (x - (u.1, u.2, q)) =
      sadNormSq U ρ 0 ((x.1, x.2.1, q) - (u.1, u.2, q)) + σ * (x.2.2 - q) ^ 2 := by
    simp only [sadNormSq, Prod.fst_sub, Prod.snd_sub]
    ring
  have hpair : sadPair (sadF U M gM P dP B b ρ ω a x) (x - (u.1, u.2, q)) =
      ⟪(sadF U M gM P dP B b ρ ω a x).1, x.1 - u.1⟫ + (sadF U M gM P dP B b ρ ω a x).2.1 * (x.2.1 - u.2) +
        (sadF U M gM P dP B b ρ ω a x).2.2 * (x.2.2 - q) := by
    simp only [sadPair, Prod.fst_sub, Prod.snd_sub]
  have hin : ⟪(sadF U M gM P dP B b ρ ω a x).1, u.1 - x.1⟫ = -⟪(sadF U M gM P dP B b ρ ω a x).1, x.1 - u.1⟫ := by
    rw [← inner_neg_right, neg_sub]
  have hq2 : ω * σ * (x.2.2 - q) ^ 2 ≤ (x.2.1 + u.2) / 2 * (x.2.2 - q) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [hx.1, hu.1]) (sq_nonneg _)
  simp only at h1 h2 h3 h4 hvi
  rw [hin] at h1
  rw [hNσ, hpair]
  have e2 : (sadF U M gM P dP B b ρ ω a x).2.2 * (q - x.2.2) = -((sadF U M gM P dP B b ρ ω a x).2.2 * (x.2.2 - q)) :=
    by ring
  have e3 : (q - x.2.2) ^ 2 = (x.2.2 - q) ^ 2 := by ring
  rw [e2, e3] at h2
  rw [hN] at h1
  nlinarith

/-- **Lemmas "The point x⋆" and "Strong monotonicity at x⋆".** -/
theorem sad : SadSpec := sad_of sadL_convex_first sadL_concave_first

end BcoDim.Lib
