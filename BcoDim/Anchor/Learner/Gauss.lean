/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Defs
public import BcoDim.Vendor.AdversarialBco.Poly.Df2SIFactsCore

@[expose] public section

/-!
# Gaussian tools for the cloud: moments, the rotation of a pair, and the merge identities

Items (c), (d) and (g) of the surrogate lemma of Lattimore and György (arXiv 2302.05371) compare an
average over the surrogate's variable
`Z = μ + β A g'` of an average over `X = μ + A g` with one Gaussian average: `(1 - λ) X + λ Z = μ + A (a g + b g')`
with `a = 1 - λ`, `b = λ β`, `a² + b² = 1`. Rotating the pair `(g', g)` to `(k, h)`, `h = a g + b g'`, leaves the
law `γ ⊗ γ` unchanged (`BcoDim.Vendor.AdversarialBco.stdGaussian_prod_rotation`), and `g = a h - b k`, `g' = b h + a k`; the
moments of `k` then give the merge identities `integral_merge_one`, `integral_merge_two` and `integral_merge_cross`
for a weight `G(a g + b g')` of linear growth.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

open BcoDim.Lib.Bandit

namespace BcoDim.Anchor

variable {d : ℕ}

/-! ## Moments of the standard Gaussian -/

theorem integrable_norm_pow_gam (k : ℕ) : Integrable (fun x : Euc d => ‖x‖ ^ k) (gam d) :=
  BcoDim.Vendor.AdversarialBco.Poly.Df2Play.integrable_norm_pow_stdGaussian d k

theorem one_add_pow_le (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : (1 + t) ^ k ≤ 2 ^ k * (1 + t ^ k) := by
  rcases le_total t 1 with h1 | h1
  · calc (1 + t) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ ≤ 2 ^ k * (1 + t ^ k) := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg ht k])
  · calc (1 + t) ^ k ≤ (2 * t) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ = 2 ^ k * t ^ k := mul_pow 2 t k
      _ ≤ 2 ^ k * (1 + t ^ k) := by gcongr; linarith

theorem integrable_one_add_norm_pow (k : ℕ) : Integrable (fun x : Euc d => (1 + ‖x‖) ^ k) (gam d) := by
  refine (((integrable_const (1 : ℝ)).add (integrable_norm_pow_gam k)).const_mul (2 ^ k)).mono' ?_ ?_
  · exact (continuous_const.add continuous_norm).pow k |>.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact one_add_pow_le k (norm_nonneg x)

theorem integrable_inner_gam (u : Euc d) : Integrable (fun x : Euc d => ⟪x, u⟫) (gam d) := by
  refine ((integrable_norm_pow_gam 1).const_mul ‖u‖).mono' (by fun_prop) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, pow_one, mul_comm]
  exact abs_real_inner_le_norm x u

theorem integral_inner_gam (u : Euc d) : ∫ x, ⟪x, u⟫ ∂(gam d) = 0 := by
  have h := integral_inner (𝕜 := ℝ) (μ := gam d) (f := id) IsGaussian.integrable_id u
  simp only [id] at h
  rw [show (∫ x, ⟪x, u⟫ ∂(gam d)) = ∫ x, ⟪u, x⟫ ∂(gam d) from
    integral_congr_ae (Filter.Eventually.of_forall fun x => real_inner_comm u x)]
  rw [h, integral_id_stdGaussian, inner_zero_right]
theorem integrable_inner_mul_inner_gam (u v : Euc d) :
    Integrable (fun x : Euc d => ⟪x, u⟫ * ⟪x, v⟫) (gam d) := by
  refine ((integrable_norm_pow_gam 2).const_mul (‖u‖ * ‖v‖)).mono' (by fun_prop) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := abs_real_inner_le_norm x u
  have h2 := abs_real_inner_le_norm x v
  calc |⟪x, u⟫| * |⟪x, v⟫| ≤ (‖x‖ * ‖u‖) * (‖x‖ * ‖v‖) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = ‖u‖ * ‖v‖ * ‖x‖ ^ 2 := by ring

theorem integral_inner_mul_inner_gam (u v : Euc d) : ∫ x, ⟪x, u⟫ * ⟪x, v⟫ ∂(gam d) = ⟪u, v⟫ := by
  rw [← BcoDim.Vendor.AdversarialBco.Poly.SIF.integral_inner_mul_inner u v]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [real_inner_comm u x, real_inner_comm v x]

theorem integral_norm_sq_gam : ∫ x, ‖x‖ ^ 2 ∂(gam d) = d := BcoDim.Vendor.AdversarialBco.Poly.SIF.integral_norm_sq

/-- The average over `k` of a polynomial of degree two in `k`:
`E (c + ⟪k, u⟫ + e ⟪k, x⟫ ⟪k, y⟫ + f ‖k‖²) = c + e ⟪x, y⟫ + f d`. -/
theorem integral_quad_gam (c e f : ℝ) (u x y : Euc d) :
    ∫ k, (c + ⟪k, u⟫ + e * (⟪k, x⟫ * ⟪k, y⟫) + f * ‖k‖ ^ 2) ∂(gam d) = c + e * ⟪x, y⟫ + f * d := by
  have h1 := integrable_inner_gam u
  have h2 := (integrable_inner_mul_inner_gam x y).const_mul e
  have h3 := (integrable_norm_pow_gam (d := d) 2).const_mul f
  have hc : Integrable (fun _ : Euc d => c) (gam d) := integrable_const c
  have h12 : Integrable (fun k : Euc d => c + ⟪k, u⟫) (gam d) := hc.add h1
  have h123 : Integrable (fun k : Euc d => c + ⟪k, u⟫ + e * (⟪k, x⟫ * ⟪k, y⟫)) (gam d) := h12.add h2
  rw [integral_add h123 h3, integral_add h12 h2, integral_add hc h1, integral_const, integral_const_mul,
    integral_const_mul, integral_inner_gam, integral_inner_mul_inner_gam, integral_norm_sq_gam]
  simp

/-! ## Integrability on the product -/

theorem integrable_prod_of_le {F : Euc d × Euc d → ℝ} (hF : AEStronglyMeasurable F ((gam d).prod (gam d)))
    (C : ℝ) (k : ℕ) (hle : ∀ p, |F p| ≤ C * ((1 + ‖p.1‖) ^ k * (1 + ‖p.2‖) ^ k)) :
    Integrable F ((gam d).prod (gam d)) := by
  have hi : Integrable (fun p : Euc d × Euc d => (1 + ‖p.1‖) ^ k * (1 + ‖p.2‖) ^ k) ((gam d).prod (gam d)) :=
    (integrable_one_add_norm_pow k).mul_prod (integrable_one_add_norm_pow k)
  refine (hi.const_mul C).mono' hF (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  exact hle p

/-! ## The rotation of a pair -/

/-- The rotation `(p₁, p₂) ↦ (b p₁ - a p₂, a p₁ + b p₂)` of a pair, `a² + b² = 1`. -/
noncomputable def rotEquiv (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) : (Euc d × Euc d) ≃ᵐ (Euc d × Euc d) where
  toFun p := (b • p.1 - a • p.2, a • p.1 + b • p.2)
  invFun q := (b • q.1 + a • q.2, -(a • q.1) + b • q.2)
  left_inv p := by
    ext1
    · simp only [smul_sub, smul_add, smul_smul]
      rw [show b * b = 1 - a * a by nlinarith]
      module
    · simp only [smul_sub, smul_add, smul_smul]
      rw [show b * b = 1 - a * a by nlinarith]
      module
  right_inv q := by
    ext1
    · simp only [smul_add, smul_smul, smul_neg]
      rw [show b * b = 1 - a * a by nlinarith]
      module
    · simp only [smul_add, smul_smul, smul_neg]
      rw [show b * b = 1 - a * a by nlinarith]
      module
  measurable_toFun := by
    show Measurable (fun p : Euc d × Euc d => (b • p.1 - a • p.2, a • p.1 + b • p.2)); fun_prop
  measurable_invFun := by
    show Measurable (fun q : Euc d × Euc d => (b • q.1 + a • q.2, -(a • q.1) + b • q.2)); fun_prop

theorem rotEquiv_apply (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (p : Euc d × Euc d) :
    rotEquiv a b hab p = (b • p.1 - a • p.2, a • p.1 + b • p.2) := rfl

theorem measurePreserving_rotEquiv {a b : ℝ} (ha : 0 ≤ a) (hab : a ^ 2 + b ^ 2 = 1) :
    MeasurePreserving (rotEquiv (d := d) a b hab) ((gam d).prod (gam d)) ((gam d).prod (gam d)) := by
  have hb1 : b ≤ 1 := by nlinarith
  have hb0 : -1 ≤ b := by nlinarith
  set θ := Real.arccos b
  have hcos : Real.cos θ = b := Real.cos_arccos hb0 hb1
  have hsin : Real.sin θ = a := by
    rw [Real.sin_arccos]
    rw [show 1 - b ^ 2 = a ^ 2 by linarith, Real.sqrt_sq ha]
  refine ⟨(rotEquiv a b hab).measurable, ?_⟩
  have h := BcoDim.Vendor.AdversarialBco.stdGaussian_prod_rotation d θ
  rw [hcos, hsin] at h
  exact h

/-- Integrals on `γ ⊗ γ` are invariant under the rotation. -/
theorem integral_rot {a b : ℝ} (ha : 0 ≤ a) (hab : a ^ 2 + b ^ 2 = 1) (F : Euc d × Euc d → ℝ) :
    ∫ p, F (b • p.1 - a • p.2, a • p.1 + b • p.2) ∂((gam d).prod (gam d)) =
      ∫ p, F p ∂((gam d).prod (gam d)) :=
  (measurePreserving_rotEquiv ha hab).integral_comp' F

/-- The pair `(g', g) ↦ (k, h)` with `h = a g + b g'`, `k = a g' - b g` (so `g = a h - b k`, `g' = b h + a k`). -/
theorem integral_prod_merge {a b : ℝ} (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (G : Euc d → ℝ)
    (Q : Euc d → Euc d → ℝ) :
    ∫ p, G (a • p.2 + b • p.1) * Q p.2 p.1 ∂((gam d).prod (gam d)) =
      ∫ p, G p.2 * Q (a • p.2 - b • p.1) (b • p.2 + a • p.1) ∂((gam d).prod (gam d)) := by
  rw [← integral_rot (a := b) (b := a) hb (by linarith)
    (fun q => G q.2 * Q (a • q.2 - b • q.1) (b • q.2 + a • q.1))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  have e1 : a • (b • p.1 + a • p.2) - b • (a • p.1 - b • p.2) = p.2 := by
    simp only [smul_add, smul_sub, smul_smul]
    rw [show a * a = 1 - b * b by nlinarith]
    module
  have e2 : b • (b • p.1 + a • p.2) + a • (a • p.1 - b • p.2) = p.1 := by
    simp only [smul_add, smul_sub, smul_smul]
    rw [show a * a = 1 - b * b by nlinarith]
    module
  dsimp only
  rw [e1, e2, add_comm (b • p.1) (a • p.2)]

theorem one_add_norm_comb_le {α β : ℝ} (hα : |α| ≤ 1) (hβ : |β| ≤ 1) (x y : Euc d) :
    1 + ‖α • x + β • y‖ ≤ (1 + ‖x‖) * (1 + ‖y‖) := by
  have h1 : ‖α • x + β • y‖ ≤ ‖x‖ + ‖y‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    gcongr
    · exact (mul_le_of_le_one_left (norm_nonneg _) hα)
    · exact (mul_le_of_le_one_left (norm_nonneg _) hβ)
  nlinarith [norm_nonneg x, norm_nonneg y, mul_nonneg (norm_nonneg x) (norm_nonneg y)]

theorem one_add_norm_sub_comb_le {α β : ℝ} (hα : |α| ≤ 1) (hβ : |β| ≤ 1) (x y : Euc d) :
    1 + ‖α • x - β • y‖ ≤ (1 + ‖x‖) * (1 + ‖y‖) := by
  rw [sub_eq_add_neg, ← neg_smul]
  exact one_add_norm_comb_le hα (by rwa [abs_neg]) x y

theorem one_add_pow_mono {t : ℝ} (ht : 0 ≤ t) {i j : ℕ} (hij : i ≤ j) : (1 + t) ^ i ≤ (1 + t) ^ j :=
  pow_le_pow_right₀ (by linarith) hij

/-- The integrands of the merge identities are integrable on `γ ⊗ γ`: a weight `G` of linear growth at a combination
of the pair, times a factor `Q` of growth `(1 + ‖g‖)² (1 + ‖g'‖)²`. -/
theorem integrable_merge_pair {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) {G : Euc d → ℝ} (hG : Continuous G)
    {B : ℝ} (hGb : ∀ x, |G x| ≤ B * (1 + ‖x‖)) {Q : Euc d → Euc d → ℝ}
    (hQ : Continuous fun p : Euc d × Euc d => Q p.1 p.2) {C : ℝ}
    (hQb : ∀ g g', |Q g g'| ≤ C * ((1 + ‖g‖) ^ 2 * (1 + ‖g'‖) ^ 2)) :
    Integrable (fun p : Euc d × Euc d => G (a • p.2 + b • p.1) * Q p.2 p.1) ((gam d).prod (gam d)) ∧
    Integrable (fun p : Euc d × Euc d => G p.2 * Q (a • p.2 - b • p.1) (b • p.2 + a • p.1))
      ((gam d).prod (gam d)) := by
  have hB : 0 ≤ B := by have := hGb 0; simp at this; linarith [abs_nonneg (G 0)]
  have hC : 0 ≤ C := by
    have := hQb 0 0; simp at this; linarith [abs_nonneg (Q 0 0)]
  constructor
  · refine integrable_prod_of_le ?_ (B * C) 5 fun p => ?_
    · exact ((hG.comp (by fun_prop : Continuous fun p : Euc d × Euc d => a • p.2 + b • p.1)).mul
        (hQ.comp (by fun_prop : Continuous fun p : Euc d × Euc d => (p.2, p.1)))).aestronglyMeasurable
    · have h1 := (hGb (a • p.2 + b • p.1)).trans
        (mul_le_mul_of_nonneg_left (one_add_norm_comb_le ha hb p.2 p.1) hB)
      have h2 := hQb p.2 p.1
      have n1 := norm_nonneg p.1
      have n2 := norm_nonneg p.2
      rw [abs_mul]
      calc |G (a • p.2 + b • p.1)| * |Q p.2 p.1|
          ≤ (B * ((1 + ‖p.2‖) * (1 + ‖p.1‖))) * (C * ((1 + ‖p.2‖) ^ 2 * (1 + ‖p.1‖) ^ 2)) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = B * C * ((1 + ‖p.1‖) ^ 3 * (1 + ‖p.2‖) ^ 3) := by ring
        _ ≤ B * C * ((1 + ‖p.1‖) ^ 5 * (1 + ‖p.2‖) ^ 5) := by
            have q1 := one_add_pow_mono n1 (show 3 ≤ 5 by norm_num)
            have q2 := one_add_pow_mono n2 (show 3 ≤ 5 by norm_num)
            exact mul_le_mul_of_nonneg_left (mul_le_mul q1 q2 (by positivity) (by positivity))
              (mul_nonneg hB hC)
  · refine integrable_prod_of_le ?_ (B * C) 5 fun p => ?_
    · exact ((hG.comp (by fun_prop : Continuous fun p : Euc d × Euc d => p.2)).mul
        (hQ.comp (by fun_prop : Continuous fun p : Euc d × Euc d =>
          (a • p.2 - b • p.1, b • p.2 + a • p.1)))).aestronglyMeasurable
    · have h1 := hGb p.2
      have h2 := hQb (a • p.2 - b • p.1) (b • p.2 + a • p.1)
      have e1 := one_add_norm_sub_comb_le ha hb p.2 p.1
      have e2 := one_add_norm_comb_le hb ha p.2 p.1
      have n1 := norm_nonneg p.1
      have n2 := norm_nonneg p.2
      have q1 : (1 + ‖a • p.2 - b • p.1‖) ^ 2 ≤ ((1 + ‖p.2‖) * (1 + ‖p.1‖)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) e1 2
      have q2 : (1 + ‖b • p.2 + a • p.1‖) ^ 2 ≤ ((1 + ‖p.2‖) * (1 + ‖p.1‖)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) e2 2
      rw [abs_mul]
      calc |G p.2| * |Q (a • p.2 - b • p.1) (b • p.2 + a • p.1)|
          ≤ (B * (1 + ‖p.2‖)) * (C * (((1 + ‖p.2‖) * (1 + ‖p.1‖)) ^ 2 * ((1 + ‖p.2‖) * (1 + ‖p.1‖)) ^ 2)) := by
            refine mul_le_mul h1 (h2.trans ?_) (abs_nonneg _) (by positivity)
            gcongr
        _ = B * C * ((1 + ‖p.1‖) ^ 4 * (1 + ‖p.2‖) ^ 5) := by ring
        _ ≤ B * C * ((1 + ‖p.1‖) ^ 5 * (1 + ‖p.2‖) ^ 5) := by
            have q1 := one_add_pow_mono n1 (show 4 ≤ 5 by norm_num)
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q1 (by positivity)) (mul_nonneg hB hC)

/-- The general merge: with `a² + b² = 1`, `0 ≤ b`, the iterated average over `g'` then `g` of
`G(a g + b g') Q(g, g')` is the average over `h` of `G(h)` times the average over `k` of `Q(a h - b k, b h + a k)`. -/
theorem integral_merge {a b : ℝ} (ha : |a| ≤ 1) (hb0 : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) {G : Euc d → ℝ}
    (hG : Continuous G) {B : ℝ} (hGb : ∀ x, |G x| ≤ B * (1 + ‖x‖)) {Q : Euc d → Euc d → ℝ}
    (hQ : Continuous fun p : Euc d × Euc d => Q p.1 p.2) {C : ℝ}
    (hQb : ∀ g g', |Q g g'| ≤ C * ((1 + ‖g‖) ^ 2 * (1 + ‖g'‖) ^ 2)) :
    ∫ g', ∫ g, G (a • g + b • g') * Q g g' ∂(gam d) ∂(gam d) =
      ∫ h, G h * ∫ k, Q (a • h - b • k) (b • h + a • k) ∂(gam d) ∂(gam d) := by
  have hb : |b| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  obtain ⟨h1, h2⟩ := integrable_merge_pair ha hb hG hGb hQ hQb
  rw [← integral_prod _ h1, integral_prod_merge hb0 hab, integral_prod_symm _ h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  exact integral_const_mul (G h) _

/-! ## The three merge identities -/

/-- Degree one: `E_{g'} E_g G(a g + b g') ⟪g, x⟫ = a E_h G(h) ⟪h, x⟫`. -/
theorem integral_merge_one {a b : ℝ} (ha : |a| ≤ 1) (hb0 : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) {G : Euc d → ℝ}
    (hG : Continuous G) {B : ℝ} (hGb : ∀ x, |G x| ≤ B * (1 + ‖x‖)) (x : Euc d) :
    ∫ g', ∫ g, G (a • g + b • g') * ⟪g, x⟫ ∂(gam d) ∂(gam d) = a * ∫ h, G h * ⟪h, x⟫ ∂(gam d) := by
  rw [integral_merge (Q := fun g _ => ⟪g, x⟫) ha hb0 hab hG hGb (by fun_prop) (C := ‖x‖) (fun g g' => ?_)]
  · rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    have e : ∀ k : Euc d, ⟪a • h - b • k, x⟫ = a * ⟪h, x⟫ + ⟪k, -b • x⟫ + 0 * (⟪k, x⟫ * ⟪k, x⟫) + 0 * ‖k‖ ^ 2 := by
      intro k
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right]
      ring
    simp only [e]
    rw [integral_quad_gam]
    ring
  · have n1 := norm_nonneg g
    have n2 := norm_nonneg g'
    calc |⟪g, x⟫| ≤ ‖g‖ * ‖x‖ := abs_real_inner_le_norm g x
      _ ≤ ‖x‖ * ((1 + ‖g‖) ^ 2 * (1 + ‖g'‖) ^ 2) := by
        rw [mul_comm]
        gcongr
        nlinarith [mul_nonneg n1 n2, mul_nonneg n1 (mul_nonneg n2 n2), mul_nonneg (mul_nonneg n1 n1) n2,
          mul_nonneg (mul_nonneg n1 n1) (mul_nonneg n2 n2)]

/-- Degree two: `E_{g'} E_g G(a g + b g') (⟪g, x⟫ ⟪g, y⟫ - ⟪x, y⟫) = a² E_h G(h) (⟪h, x⟫ ⟪h, y⟫ - ⟪x, y⟫)`. -/
theorem integral_merge_two {a b : ℝ} (ha : |a| ≤ 1) (hb0 : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) {G : Euc d → ℝ}
    (hG : Continuous G) {B : ℝ} (hGb : ∀ x, |G x| ≤ B * (1 + ‖x‖)) (x y : Euc d) :
    ∫ g', ∫ g, G (a • g + b • g') * (⟪g, x⟫ * ⟪g, y⟫ - ⟪x, y⟫) ∂(gam d) ∂(gam d) =
      a ^ 2 * ∫ h, G h * (⟪h, x⟫ * ⟪h, y⟫ - ⟪x, y⟫) ∂(gam d) := by
  rw [integral_merge (Q := fun g _ => ⟪g, x⟫ * ⟪g, y⟫ - ⟪x, y⟫) ha hb0 hab hG hGb (by fun_prop)
    (C := ‖x‖ * ‖y‖ + |⟪x, y⟫|) (fun g g' => ?_)]
  · rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    have e : ∀ k : Euc d, ⟪a • h - b • k, x⟫ * ⟪a • h - b • k, y⟫ - ⟪x, y⟫ =
        (a ^ 2 * (⟪h, x⟫ * ⟪h, y⟫) - ⟪x, y⟫) + ⟪k, -(a * b * ⟪h, y⟫) • x - (a * b * ⟪h, x⟫) • y⟫ +
          b ^ 2 * (⟪k, x⟫ * ⟪k, y⟫) + 0 * ‖k‖ ^ 2 := by
      intro k
      rw [inner_sub_left, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
      ring
    simp only [e]
    rw [integral_quad_gam]
    rw [show b ^ 2 = 1 - a ^ 2 by linarith]
    ring
  · have n1 := norm_nonneg g
    have n2 := norm_nonneg g'
    have hx := abs_real_inner_le_norm g x
    have hy := abs_real_inner_le_norm g y
    have hxy := abs_nonneg ⟪x, y⟫
    have hg2 : ‖g‖ ^ 2 ≤ (1 + ‖g‖) ^ 2 * (1 + ‖g'‖) ^ 2 := by
      have : ‖g‖ ^ 2 ≤ (1 + ‖g‖) ^ 2 := pow_le_pow_left₀ n1 (by linarith) 2
      nlinarith [sq_nonneg (1 + ‖g‖), pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
        (by linarith : (1 : ℝ) ≤ 1 + ‖g'‖) 2]
    have h1 : 1 ≤ (1 + ‖g‖) ^ 2 * (1 + ‖g'‖) ^ 2 := by
      have a1 : 1 ≤ (1 + ‖g‖) ^ 2 := one_le_pow₀ (by linarith)
      have a2 : 1 ≤ (1 + ‖g'‖) ^ 2 := one_le_pow₀ (by linarith)
      nlinarith
    calc |⟪g, x⟫ * ⟪g, y⟫ - ⟪x, y⟫| ≤ |⟪g, x⟫| * |⟪g, y⟫| + |⟪x, y⟫| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ (‖g‖ * ‖x‖) * (‖g‖ * ‖y‖) + |⟪x, y⟫| := by
          gcongr
      _ = ‖x‖ * ‖y‖ * ‖g‖ ^ 2 + |⟪x, y⟫| := by ring
      _ ≤ ‖x‖ * ‖y‖ * ((1 + ‖g‖) ^ 2 * (1 + ‖g'‖) ^ 2) + |⟪x, y⟫| * ((1 + ‖g‖) ^ 2 * (1 + ‖g'‖) ^ 2) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hg2 (by positivity)) (le_mul_of_one_le_right hxy h1)
      _ = (‖x‖ * ‖y‖ + |⟪x, y⟫|) * ((1 + ‖g‖) ^ 2 * (1 + ‖g'‖) ^ 2) := by ring

/-- The cross moment: `E_{g'} E_g G(a g + b g') ⟪g, g'⟫ = a b E_h G(h) (‖h‖² - d)`. -/
theorem integral_merge_cross {a b : ℝ} (ha : |a| ≤ 1) (hb0 : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1)
    {G : Euc d → ℝ} (hG : Continuous G) {B : ℝ} (hGb : ∀ x, |G x| ≤ B * (1 + ‖x‖)) :
    ∫ g', ∫ g, G (a • g + b • g') * ⟪g, g'⟫ ∂(gam d) ∂(gam d) =
      a * b * ∫ h, G h * (‖h‖ ^ 2 - d) ∂(gam d) := by
  rw [integral_merge (Q := fun g g' => ⟪g, g'⟫) ha hb0 hab hG hGb (by fun_prop) (C := 1) (fun g g' => ?_)]
  · rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    have e : ∀ k : Euc d, ⟪a • h - b • k, b • h + a • k⟫ =
        a * b * ‖h‖ ^ 2 + ⟪k, (a ^ 2 - b ^ 2) • h⟫ + 0 * (⟪k, h⟫ * ⟪k, h⟫) + (-(a * b)) * ‖k‖ ^ 2 := by
      intro k
      have hk : ⟪k, h⟫ = ⟪h, k⟫ := real_inner_comm h k
      simp only [inner_sub_left, inner_add_right, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, sub_smul, hk]
      ring
    simp only [e]
    rw [integral_quad_gam]
    ring
  · have n1 := norm_nonneg g
    have n2 := norm_nonneg g'
    calc |⟪g, g'⟫| ≤ ‖g‖ * ‖g'‖ := abs_real_inner_le_norm g g'
      _ ≤ 1 * ((1 + ‖g‖) ^ 2 * (1 + ‖g'‖) ^ 2) := by
        nlinarith [mul_nonneg n1 n2, mul_nonneg n1 (mul_nonneg n2 n2), mul_nonneg (mul_nonneg n1 n1) n2,
          mul_nonneg (mul_nonneg n1 n1) (mul_nonneg n2 n2)]

end BcoDim.Anchor
