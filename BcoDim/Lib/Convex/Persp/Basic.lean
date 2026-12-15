/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Convex.Persp.Spec
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

/-!
# Proofs of the perspective and penalty statements

The statements of `BcoDim.Lib.Convex.Persp.Spec` are proved here. The perspective `z φ(p / z)` of a convex `φ` is convex
on the open cone over its domain and positively homogeneous of degree one. A step along `(u, 1)` with `u` in the
domain stays over the domain and costs at most `φ(u)` per unit. The cone over a convex set above a positive floor is
convex. The penalty `χ = sup_{0 ≤ q ≤ 2} (q (r - B) - P q)` is nonnegative, zero at levels at most `B`, nondecreasing,
convex and `2`-Lipschitz, so that `b + χ(M(·))` is convex where `M` is convex.
-/

namespace BcoDim.Lib

namespace PerspAux

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A weighted sum `a z + b z'` of two positive levels, with weights summing to one, is positive. -/
theorem comb_pos {z z' a b : ℝ} (hz : 0 < z) (hz' : 0 < z') (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : 0 < a * z + b * z' := by
  rcases ha.eq_or_lt with h | h
  · have hb1 : b = 1 := by linarith
    rw [← h, hb1]
    linarith
  · have h1 := mul_pos h hz
    have h2 := mul_nonneg hb hz'.le
    linarith

/-- A weighted sum of two levels at least `lam` is at least `lam`. -/
theorem comb_ge {z z' a b lam : ℝ} (hz : lam ≤ z) (hz' : lam ≤ z') (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : lam ≤ a * z + b * z' := by
  have h1 := mul_nonneg ha (sub_nonneg.2 hz)
  have h2 := mul_nonneg hb (sub_nonneg.2 hz')
  have e : a * z + b * z' = a * (z - lam) + b * (z' - lam) + lam * (a + b) := by ring
  rw [hab] at e
  linarith

/-- The point `(a p + b p') / (a z + b z')` is the convex combination of `p / z` and `p' / z'` with weights
`a z / (a z + b z')` and `b z' / (a z + b z')`. -/
theorem comb_point (p p' : E) {z z' a b : ℝ} (hz : 0 < z) (hz' : 0 < z') (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    (a * z + b * z')⁻¹ • (a • p + b • p') =
      (a * z / (a * z + b * z')) • (z⁻¹ • p) + (b * z' / (a * z + b * z')) • (z'⁻¹ • p') := by
  have hZ : a * z + b * z' ≠ 0 := (comb_pos hz hz' ha hb hab).ne'
  have hz0 : z ≠ 0 := hz.ne'
  have hz0' : z' ≠ 0 := hz'.ne'
  have h1 : a * z / (a * z + b * z') * z⁻¹ = (a * z + b * z')⁻¹ * a := by
    field_simp
  have h2 : b * z' / (a * z + b * z') * z'⁻¹ = (a * z + b * z')⁻¹ * b := by
    field_simp
  simp only [smul_add, smul_smul]
  rw [h1, h2]

/-- The convex combination of two points of the open cone over `K` stays over `K`. -/
theorem comb_mem {K : Set E} (hK : Convex ℝ K) {p p' : E} {z z' a b : ℝ} (hz : 0 < z) (hz' : 0 < z')
    (hv : z⁻¹ • p ∈ K) (hv' : z'⁻¹ • p' ∈ K) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * z + b * z')⁻¹ • (a • p + b • p') ∈ K := by
  have hZp : 0 < a * z + b * z' := comb_pos hz hz' ha hb hab
  have hZ : a * z + b * z' ≠ 0 := hZp.ne'
  have hc : 0 ≤ a * z / (a * z + b * z') := div_nonneg (mul_nonneg ha hz.le) hZp.le
  have hd : 0 ≤ b * z' / (a * z + b * z') := div_nonneg (mul_nonneg hb hz'.le) hZp.le
  have hcd : a * z / (a * z + b * z') + b * z' / (a * z + b * z') = 1 := by
    rw [← add_div, div_self hZ]
  rw [comb_point p p' hz hz' ha hb hab]
  exact hK hv hv' hc hd hcd

/-- The perspective inequality at two points `(p, z)`, `(p', z')` of the open cone over `K`. -/
theorem persp_combo {K : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ K φ) {p p' : E} {z z' a b : ℝ} (hz : 0 < z)
    (hz' : 0 < z') (hv : z⁻¹ • p ∈ K) (hv' : z'⁻¹ • p' ∈ K) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * z + b * z') * φ ((a * z + b * z')⁻¹ • (a • p + b • p')) ≤
      a * (z * φ (z⁻¹ • p)) + b * (z' * φ (z'⁻¹ • p')) := by
  have hZp : 0 < a * z + b * z' := comb_pos hz hz' ha hb hab
  have hZ : a * z + b * z' ≠ 0 := hZp.ne'
  have hc : 0 ≤ a * z / (a * z + b * z') := div_nonneg (mul_nonneg ha hz.le) hZp.le
  have hd : 0 ≤ b * z' / (a * z + b * z') := div_nonneg (mul_nonneg hb hz'.le) hZp.le
  have hcd : a * z / (a * z + b * z') + b * z' / (a * z + b * z') = 1 := by
    rw [← add_div, div_self hZ]
  have key := hφ.2 hv hv' hc hd hcd
  have hc' : (a * z + b * z') * (a * z / (a * z + b * z')) = a * z := by
    field_simp
  have hd' : (a * z + b * z') * (b * z' / (a * z + b * z')) = b * z' := by
    field_simp
  have step : φ ((a * z / (a * z + b * z')) • (z⁻¹ • p) + (b * z' / (a * z + b * z')) • (z'⁻¹ • p')) ≤
      a * z / (a * z + b * z') * φ (z⁻¹ • p) + b * z' / (a * z + b * z') * φ (z'⁻¹ • p') := by
    simpa only [smul_eq_mul] using key
  have e : (a * z + b * z') * (a * z / (a * z + b * z') * φ (z⁻¹ • p) +
      b * z' / (a * z + b * z') * φ (z'⁻¹ • p')) = a * (z * φ (z⁻¹ • p)) + b * (z' * φ (z'⁻¹ • p')) := by
    linear_combination φ (z⁻¹ • p) * hc' + φ (z'⁻¹ • p') * hd'
  rw [comb_point p p' hz hz' ha hb hab]
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left step hZp.le) e

/-- The perspective of a convex function is convex on the open cone over its domain. -/
theorem persp_convex {K : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ K φ) :
    ConvexOn ℝ {x : E × ℝ | 0 < x.2 ∧ x.2⁻¹ • x.1 ∈ K} (persp φ) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨p, z⟩ ⟨hz, hv⟩ ⟨p', z'⟩ ⟨hz', hv'⟩ a b ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    exact ⟨comb_pos hz hz' ha hb hab, comb_mem hφ.1 hz hz' hv hv' ha hb hab⟩
  · rintro ⟨p, z⟩ ⟨hz, hv⟩ ⟨p', z'⟩ ⟨hz', hv'⟩ a b ha hb hab
    simp only [persp, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    exact persp_combo hφ hz hz' hv hv' ha hb hab

/-- The cone over a convex set above a positive floor is convex. -/
theorem perspCone_convex_aux {K : Set E} {lam : ℝ} (hK : Convex ℝ K) (hlam : 0 < lam) :
    Convex ℝ (perspCone K lam) := by
  rintro ⟨p, z⟩ ⟨hz, hv⟩ ⟨p', z'⟩ ⟨hz', hv'⟩ a b ha hb hab
  simp only [perspCone, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  exact ⟨comb_ge hz hz' ha hb hab, comb_mem hK (hlam.trans_le hz) (hlam.trans_le hz') hv hv' ha hb hab⟩

/-- The perspective is positively homogeneous of degree one. -/
theorem persp_smul_aux (φ : E → ℝ) (x : E × ℝ) {t : ℝ} (ht : 0 < t) :
    persp φ (t • x) = t * persp φ x := by
  obtain ⟨p, z⟩ := x
  have h : (t * z)⁻¹ • (t • p) = z⁻¹ • p := by
    rw [smul_smul, mul_inv, mul_comm t⁻¹ z⁻¹, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]
  simp only [persp, Prod.smul_mk, smul_eq_mul]
  rw [h]
  ring

/-- A step along `(u, 1)` from a point of the open cone over `K` stays over `K`, and the perspective grows by at most
`ε φ(u)`. -/
theorem persp_add_dir_aux {K : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ K φ) (x : E × ℝ) (hz : 0 < x.2)
    (hx : x.2⁻¹ • x.1 ∈ K) {u : E} (hu : u ∈ K) {ε : ℝ} (hε : 0 ≤ ε) :
    (x + ε • (u, (1 : ℝ))).2⁻¹ • (x + ε • (u, (1 : ℝ))).1 ∈ K ∧
      persp φ (x + ε • (u, (1 : ℝ))) ≤ persp φ x + ε * φ u := by
  obtain ⟨p, z⟩ := x
  have hz' : 0 < z := hz
  have hx' : z⁻¹ • p ∈ K := hx
  have hZp : 0 < z + ε := by linarith
  have hZ : z + ε ≠ 0 := hZp.ne'
  have hz0 : z ≠ 0 := hz'.ne'
  have hc : 0 ≤ z / (z + ε) := div_nonneg hz'.le hZp.le
  have hd : 0 ≤ ε / (z + ε) := div_nonneg hε hZp.le
  have hcd : z / (z + ε) + ε / (z + ε) = 1 := by
    rw [← add_div, div_self hZ]
  have hmem := hφ.1 hx' hu hc hd hcd
  have key := hφ.2 hx' hu hc hd hcd
  simp only [smul_eq_mul] at key
  have h1 : (z + ε)⁻¹ = z / (z + ε) * z⁻¹ := by
    field_simp
  have h2 : (z + ε)⁻¹ * ε = ε / (z + ε) := by
    rw [inv_mul_eq_div]
  have eq1 : (z + ε)⁻¹ • (p + ε • u) = (z / (z + ε)) • (z⁻¹ • p) + (ε / (z + ε)) • u := by
    simp only [smul_add, smul_smul]
    rw [h2, h1]
  have hc' : (z + ε) * (z / (z + ε)) = z := by
    field_simp
  have hd' : (z + ε) * (ε / (z + ε)) = ε := by
    field_simp
  have step : φ ((z / (z + ε)) • (z⁻¹ • p) + (ε / (z + ε)) • u) ≤
      z / (z + ε) * φ (z⁻¹ • p) + ε / (z + ε) * φ u := by
    simpa only [smul_eq_mul] using key
  have e : (z + ε) * (z / (z + ε) * φ (z⁻¹ • p) + ε / (z + ε) * φ u) =
      z * φ (z⁻¹ • p) + ε * φ u := by
    linear_combination φ (z⁻¹ • p) * hc' + φ u * hd'
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, persp]
  rw [eq1]
  exact ⟨hmem, le_of_le_of_eq (mul_le_mul_of_nonneg_left step hZp.le) e⟩

/-- The support of the penalty supremum is bounded above when `P ≥ 0` on `[0, 2]`. -/
theorem chi_bdd (P : ℝ → ℝ) (B r : ℝ) (hP : ∀ q ∈ Set.Icc (0 : ℝ) 2, 0 ≤ P q) :
    BddAbove ((fun q => q * (r - B) - P q) '' Set.Icc (0 : ℝ) 2) := by
  refine ⟨2 * |r - B|, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have h1 : q * (r - B) ≤ q * |r - B| := mul_le_mul_of_nonneg_left (le_abs_self _) hq.1
  have h2 : q * |r - B| ≤ 2 * |r - B| := mul_le_mul_of_nonneg_right hq.2 (abs_nonneg _)
  have h3 := hP q hq
  show q * (r - B) - P q ≤ 2 * |r - B|
  linarith

/-- The set defining the penalty is nonempty. -/
theorem chi_nonempty (P : ℝ → ℝ) (B r : ℝ) :
    ((fun q => q * (r - B) - P q) '' Set.Icc (0 : ℝ) 2).Nonempty :=
  ⟨_, 0, Set.left_mem_Icc.2 zero_le_two, rfl⟩

/-- Each term `q (r - B) - P q`, `q ∈ [0, 2]`, is at most the penalty. -/
theorem le_chiPen (P : ℝ → ℝ) (B r q : ℝ) (hP : ∀ q ∈ Set.Icc (0 : ℝ) 2, 0 ≤ P q)
    (hq : q ∈ Set.Icc (0 : ℝ) 2) : q * (r - B) - P q ≤ chiPen P B r := by
  unfold chiPen
  exact le_csSup (chi_bdd P B r hP) ⟨q, hq, rfl⟩

/-- The penalty is at most any bound on its terms. -/
theorem chiPen_le_of (P : ℝ → ℝ) (B r a : ℝ) (h : ∀ q ∈ Set.Icc (0 : ℝ) 2, q * (r - B) - P q ≤ a) :
    chiPen P B r ≤ a := by
  unfold chiPen
  refine csSup_le (chi_nonempty P B r) ?_
  rintro _ ⟨q, hq, rfl⟩
  exact h q hq

/-- The penalty is nonnegative (the term at `q = 0` is `0`). -/
theorem chi_nonneg (P : ℝ → ℝ) (B r : ℝ) (h0 : P 0 = 0) (hP : ∀ q ∈ Set.Icc (0 : ℝ) 2, 0 ≤ P q) :
    0 ≤ chiPen P B r := by
  have h := le_chiPen P B r 0 hP (Set.left_mem_Icc.2 zero_le_two)
  rw [h0] at h
  linarith

/-- The penalty vanishes at levels at most `B`. -/
theorem chiPen_of_le (P : ℝ → ℝ) (B r : ℝ) (h0 : P 0 = 0) (hP : ∀ q ∈ Set.Icc (0 : ℝ) 2, 0 ≤ P q)
    (hr : r ≤ B) : chiPen P B r = 0 := by
  refine le_antisymm (chiPen_le_of P B r 0 (fun q hq => ?_)) (chi_nonneg P B r h0 hP)
  have h1 := mul_nonneg hq.1 (sub_nonneg.2 hr)
  have h2 := hP q hq
  nlinarith

/-- The penalty is nondecreasing. -/
theorem chiPen_mono (P : ℝ → ℝ) (B : ℝ) (hP : ∀ q ∈ Set.Icc (0 : ℝ) 2, 0 ≤ P q) :
    Monotone (chiPen P B) := by
  intro r r' hrr'
  refine chiPen_le_of P B r (chiPen P B r') (fun q hq => ?_)
  have h1 : q * (r - B) ≤ q * (r' - B) := mul_le_mul_of_nonneg_left (by linarith) hq.1
  have h2 := le_chiPen P B r' q hP hq
  linarith

/-- The penalty is convex, as a supremum of affine functions of the level. -/
theorem chiPen_convex (P : ℝ → ℝ) (B : ℝ) (hP : ∀ q ∈ Set.Icc (0 : ℝ) 2, 0 ≤ P q) :
    ConvexOn ℝ Set.univ (chiPen P B) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  refine chiPen_le_of P B _ _ (fun q hq => ?_)
  have e : q * (a * x + b * y - B) - P q = a * (q * (x - B) - P q) + b * (q * (y - B) - P q) := by
    linear_combination (q * B + P q) * hab
  rw [e]
  have h1 := le_chiPen P B x q hP hq
  have h2 := le_chiPen P B y q hP hq
  linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- The penalty grows at most by `2` per unit of level. -/
theorem chiPen_le_add (P : ℝ → ℝ) (B : ℝ) (hP : ∀ q ∈ Set.Icc (0 : ℝ) 2, 0 ≤ P q) (r r' : ℝ) :
    chiPen P B r ≤ chiPen P B r' + 2 * |r - r'| := by
  refine chiPen_le_of P B r _ (fun q hq => ?_)
  have h1 : q * (r - r') ≤ 2 * |r - r'| := by
    calc q * (r - r') ≤ q * |r - r'| := mul_le_mul_of_nonneg_left (le_abs_self _) hq.1
      _ ≤ 2 * |r - r'| := mul_le_mul_of_nonneg_right hq.2 (abs_nonneg _)
  have h2 := le_chiPen P B r' q hP hq
  linarith

/-- The penalty is `2`-Lipschitz. -/
theorem chiPen_lip (P : ℝ → ℝ) (B : ℝ) (hP : ∀ q ∈ Set.Icc (0 : ℝ) 2, 0 ≤ P q) (r r' : ℝ) :
    |chiPen P B r - chiPen P B r'| ≤ 2 * |r - r'| := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [chiPen_le_add P B hP r r']
  · have h := chiPen_le_add P B hP r' r
    rw [abs_sub_comm r' r] at h
    linarith

end PerspAux

/-- The perspective of a convex function is convex on the open cone over its domain. -/
theorem persp_convexOn : PerspConvexSpec := by
  unfold PerspConvexSpec
  intro E _ _ K φ hφ
  exact PerspAux.persp_convex hφ

/-- The cone over a convex set above a positive floor is convex. -/
theorem perspCone_convex : PerspConeConvexSpec := by
  unfold PerspConeConvexSpec
  intro E _ _ K lam hK hlam
  exact PerspAux.perspCone_convex_aux hK hlam

/-- The perspective is positively homogeneous of degree one. -/
theorem persp_smul : PerspSmulSpec := by
  unfold PerspSmulSpec
  intro E _ _ φ x t ht
  exact PerspAux.persp_smul_aux φ x ht

/-- A step along `(u, 1)` from the open cone over `K` stays over `K` and costs at most `ε φ(u)`. -/
theorem persp_add_dir : PerspAddDirSpec := by
  unfold PerspAddDirSpec
  intro E _ _ K φ hφ x hz hx u hu ε hε
  exact PerspAux.persp_add_dir_aux hφ x hz hx hu hε

/-- The penalty `χ` is nonnegative, zero below `B`, above `q (r - B) - P q`, nondecreasing, convex and `2`-Lipschitz. -/
theorem chiPen_spec : ChiPenSpec := by
  unfold ChiPenSpec
  intro P B h0 hP
  exact ⟨fun r => PerspAux.chi_nonneg P B r h0 hP,
    fun r hr => PerspAux.chiPen_of_le P B r h0 hP hr,
    fun r q hq => PerspAux.le_chiPen P B r q hP hq,
    PerspAux.chiPen_mono P B hP,
    PerspAux.chiPen_convex P B hP,
    fun r r' => PerspAux.chiPen_lip P B hP r r'⟩

/-- The kernel `w ↦ b + χ(M(w))` is convex where `M` is convex. -/
theorem chiKernel_convexOn : ChiKernelConvexSpec := by
  unfold ChiKernelConvexSpec
  intro E _ _ K M P B b hM h0 hP
  refine ⟨hM.1, fun x hx y hy s t hs ht hst => ?_⟩
  have h1 : M (s • x + t • y) ≤ s * M x + t * M y := hM.2 hx hy hs ht hst
  have h2 : chiPen P B (M (s • x + t • y)) ≤ chiPen P B (s * M x + t * M y) :=
    PerspAux.chiPen_mono P B hP h1
  have h3 : chiPen P B (s * M x + t * M y) ≤ s * chiPen P B (M x) + t * chiPen P B (M y) :=
    (PerspAux.chiPen_convex P B hP).2 (Set.mem_univ _) (Set.mem_univ _) hs ht hst
  have e : s * (b + chiPen P B (M x)) + t * (b + chiPen P B (M y)) =
      b + (s * chiPen P B (M x) + t * chiPen P B (M y)) := by
    linear_combination b * hst
  simp only [smul_eq_mul]
  linarith

end BcoDim.Lib
