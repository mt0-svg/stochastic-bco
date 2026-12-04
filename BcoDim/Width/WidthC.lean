/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.WidthCSmooth
public import BcoDim.Stage.Gauss.Compare

@[expose] public section

/-!
# Lemma C.7 of the paper for one cloud

`widthC_one`: the inequality of `widthC_smooth` for a convex Lipschitz `F` and the support function `h` of a closed
convex nonempty set `K` with `‖y‖ ≤ R` on `K`, under `F(a + Cᵀ y) ≤ ℓ` for `y ∈ K`.

Proof: `BcoDim.Vendor.AdversarialBco.Body.smooth_convex` gives convex `C²` functions `F_k`, `H_k` within `1/(k+1)` of `F` and `h`,
with the same Lipschitz constants and Lipschitz gradients. The gradient of `H_k` lies in `K`: by convexity and the
uniform bound, `t H_k'(z)(v) ≤ H_k(z + t v) - H_k(z) ≤ t h(v) + 2/(k+1)` for every `t > 0`, so `H_k'(z)(v) ≤ h(v)`,
and the separation theorem. So `F_k(a + Cᵀ ∇H_k(z)) ≤ ℓ + 1/(k+1)`, `widthC_smooth` applies, and every Stein form
of `F_k` and `H_k` tends to that of `F` and `h` (the polynomial weights are integrable under the Gaussian law).
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace NNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Width.Chaos

open BcoDim.Stage (supportFn_bddAbove le_supportFn supportFn_zero supportFn_lip supportFn_smul
  integrable_of_norm_le_poly)

variable {n : ℕ}

set_option hygiene false in
local notation "Eₙ" => EuclideanSpace ℝ (Fin (n + 1))

/-! ## The support function -/

section Support

variable {K : Set Eₙ} (hK : K.Nonempty) {R : ℝ} (hR : ∀ y ∈ K, ‖y‖ ≤ R)
include hK hR

theorem supportFn_add_le (u v : Eₙ) : supportFn K (u + v) ≤ supportFn K u + supportFn K v := by
  have : Nonempty K := hK.to_subtype
  refine ciSup_le fun x => ?_
  rw [inner_add_right]
  exact add_le_add (le_supportFn hR x.2 u) (le_supportFn hR x.2 v)

theorem convexOn_supportFn : ConvexOn ℝ Set.univ (supportFn K) := by
  refine ⟨convex_univ, fun u _ v _ α β hα hβ _ => ?_⟩
  have : Nonempty K := hK.to_subtype
  refine ciSup_le fun x => ?_
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_supportFn hR x.2 u) hα)
    (mul_le_mul_of_nonneg_left (le_supportFn hR x.2 v) hβ)

/-- A convex differentiable `H` within `ε` of the support function has `H'(z)(v) ≤ h(v)`. -/
theorem fderiv_le_supportFn {H : Eₙ → ℝ} (hHc : ConvexOn ℝ Set.univ H) (hHd : Differentiable ℝ H) {ε : ℝ}
    (hε : 0 < ε) (hHε : ∀ x, |H x - supportFn K x| ≤ ε) (z v : Eₙ) :
    fderiv ℝ H z v ≤ supportFn K v := by
  refine _root_.le_of_forall_pos_le_add fun δ hδ => ?_
  set t := 2 * ε / δ with ht
  have htpos : 0 < t := by positivity
  have h1 := convex_first_order hHc hHd z (z + t • v)
  rw [add_sub_cancel_left, map_smul, smul_eq_mul] at h1
  have h2 := hHε (z + t • v)
  have h3 := hHε z
  have h4 := supportFn_add_le hK hR z (t • v)
  have h5 : supportFn K (t • v) = t * supportFn K v := supportFn_smul K htpos.le v
  rw [abs_le] at h2 h3
  have h6 : t * fderiv ℝ H z v ≤ t * supportFn K v + 2 * ε := by linarith [h2.1, h2.2, h3.1, h3.2]
  have h7 : 2 * ε = t * δ := by rw [ht, div_mul_cancel₀ _ hδ.ne']
  rw [h7, ← mul_add] at h6
  exact le_of_mul_le_mul_left h6 htpos

/-- **The gradient lies in `K`.** -/
theorem gradient_mem {H : Eₙ → ℝ} (hHc : ConvexOn ℝ Set.univ H) (hHd : Differentiable ℝ H) (hKc : Convex ℝ K)
    (hKcl : IsClosed K) {ε : ℝ} (hε : 0 < ε) (hHε : ∀ x, |H x - supportFn K x| ≤ ε) (z : Eₙ) :
    gradient H z ∈ K := by
  by_contra hyK
  obtain ⟨f, u, hfK, hfy⟩ := geometric_hahn_banach_closed_point hKc hKcl hyK
  have hvf : ∀ x, ⟪(InnerProductSpace.toDual ℝ Eₙ).symm f, x⟫ = f x := fun x =>
    InnerProductSpace.toDual_symm_apply
  have : Nonempty K := hK.to_subtype
  have h1 : supportFn K ((InnerProductSpace.toDual ℝ Eₙ).symm f) ≤ u :=
    ciSup_le fun x => by rw [real_inner_comm, hvf]; exact (hfK x x.2).le
  have h2 : ⟪gradient H z, (InnerProductSpace.toDual ℝ Eₙ).symm f⟫ ≤
      supportFn K ((InnerProductSpace.toDual ℝ Eₙ).symm f) := by
    rw [show ⟪gradient H z, (InnerProductSpace.toDual ℝ Eₙ).symm f⟫ =
      fderiv ℝ H z ((InnerProductSpace.toDual ℝ Eₙ).symm f) from InnerProductSpace.toDual_symm_apply]
    exact fderiv_le_supportFn hK hR hHc hHd hε hHε z _
  rw [real_inner_comm, hvf] at h2
  linarith

end Support

theorem lipschitz_supportFn {K : Set Eₙ} (hK : K.Nonempty) {R : ℝ≥0} (hR : ∀ y ∈ K, ‖y‖ ≤ R) :
    LipschitzWith R (supportFn K) :=
  LipschitzWith.of_dist_le_mul fun u v => by
    rw [Real.dist_eq, dist_eq_norm]
    exact supportFn_lip hK hR u v

/-! ## Gaussian integrability and limits -/

theorem gM_bound (u v x : Eₙ) : |⟪x, u⟫ * ⟪x, v⟫ - ⟪u, v⟫| ≤ ‖u‖ * ‖v‖ * (1 + ‖x‖) ^ 2 := by
  calc |⟪x, u⟫ * ⟪x, v⟫ - ⟪u, v⟫| ≤ |⟪x, u⟫| * |⟪x, v⟫| + |⟪u, v⟫| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ (‖x‖ * ‖u‖) * (‖x‖ * ‖v‖) + ‖u‖ * ‖v‖ :=
        add_le_add (mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _) (abs_nonneg _)
          (by positivity)) (abs_real_inner_le_norm _ _)
    _ ≤ ‖u‖ * ‖v‖ * (1 + ‖x‖) ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v)) (norm_nonneg x),
          mul_nonneg (norm_nonneg u) (norm_nonneg v)]

theorem gV_bound (u x : Eₙ) : |⟪x, u⟫| ≤ ‖u‖ * (1 + ‖x‖) ^ 2 := by
  calc |⟪x, u⟫| ≤ ‖x‖ * ‖u‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * (1 + ‖x‖) ^ 2 := by
        nlinarith [mul_nonneg (norm_nonneg u) (norm_nonneg x), norm_nonneg u,
          mul_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg x)) (norm_nonneg x)]

theorem continuous_gM (u v : Eₙ) : Continuous (fun x : Eₙ => ⟪x, u⟫ * ⟪x, v⟫ - ⟪u, v⟫) :=
  ((continuous_id.inner continuous_const).mul (continuous_id.inner continuous_const)).sub continuous_const

theorem integrable_lip_mul {G : Eₙ → ℝ} {L : ℝ≥0} (hG : LipschitzWith L G) {g : Eₙ → ℝ} (hg : Continuous g)
    {c : ℝ} (hgb : ∀ x, |g x| ≤ c * (1 + ‖x‖) ^ 2) :
    Integrable (fun x => G x * g x) (stdGaussian Eₙ) := by
  refine integrable_of_norm_le_poly (hG.continuous.mul hg).aestronglyMeasurable ((|G 0| + L) * c) 3
    fun x => ?_
  have h1 : |G x - G 0| ≤ L * ‖x‖ := by
    have := hG.dist_le_mul x 0
    rwa [Real.dist_eq, dist_zero_right] at this
  have h2 : |G x| ≤ |G 0| + |G x - G 0| := by
    have := abs_add_le (G 0) (G x - G 0)
    rwa [add_sub_cancel] at this
  have hG1 : |G x| ≤ (|G 0| + L) * (1 + ‖x‖) := by
    nlinarith [mul_nonneg (abs_nonneg (G 0)) (norm_nonneg x), L.coe_nonneg]
  have hc : 0 ≤ c * (1 + ‖x‖) ^ 2 := (abs_nonneg _).trans (hgb x)
  rw [Real.norm_eq_abs, abs_mul]
  calc |G x| * |g x| ≤ ((|G 0| + L) * (1 + ‖x‖)) * (c * (1 + ‖x‖) ^ 2) :=
        mul_le_mul hG1 (hgb x) (abs_nonneg _) (by positivity)
    _ = (|G 0| + L) * c * (1 + ‖x‖) ^ 3 := by ring

theorem tendsto_integral_mul {G : ℕ → Eₙ → ℝ} {G0 : Eₙ → ℝ} {g : Eₙ → ℝ}
    (hg : Integrable g (stdGaussian Eₙ)) (hGg : ∀ k, Integrable (fun x => G k x * g x) (stdGaussian Eₙ))
    (hG0g : Integrable (fun x => G0 x * g x) (stdGaussian Eₙ))
    (hu : ∀ k x, |G k x - G0 x| ≤ 1 / ((k : ℝ) + 1)) :
    Tendsto (fun k => ∫ x, G k x * g x ∂(stdGaussian Eₙ)) atTop
      (𝓝 (∫ x, G0 x * g x ∂(stdGaussian Eₙ))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1) * ∫ x, |g x| ∂(stdGaussian Eₙ)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (∫ x, |g x| ∂(stdGaussian Eₙ))
    rwa [zero_mul] at this
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hlim
  rw [← integral_sub (hGg k) hG0g, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hg.abs.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hu k x) (abs_nonneg _)

section Limits

variable {G : ℕ → Eₙ → ℝ} {G0 : Eₙ → ℝ} {L : ℕ → ℝ≥0} {L0 : ℝ≥0} (hG : ∀ k, LipschitzWith (L k) (G k))
  (hG0 : LipschitzWith L0 G0) (hu : ∀ k x, |G k x - G0 x| ≤ 1 / ((k : ℝ) + 1))
include hG hG0 hu

theorem tendsto_sM (u v : Eₙ) : Tendsto (fun k => sM (G k) u v) atTop (𝓝 (sM G0 u v)) :=
  tendsto_integral_mul (g := fun x => ⟪x, u⟫ * ⟪x, v⟫ - ⟪u, v⟫)
    (integrable_of_norm_le_poly (continuous_gM u v).aestronglyMeasurable _ 2 (gM_bound u v))
    (fun k => integrable_lip_mul (hG k) (continuous_gM u v) (gM_bound u v))
    (integrable_lip_mul hG0 (continuous_gM u v) (gM_bound u v)) hu

theorem tendsto_sV (u : Eₙ) : Tendsto (fun k => sV (G k) u) atTop (𝓝 (sV G0 u)) :=
  tendsto_integral_mul (g := fun x => ⟪x, u⟫)
    (integrable_of_norm_le_poly (continuous_id.inner continuous_const).aestronglyMeasurable _ 2 (gV_bound u))
    (fun k => integrable_lip_mul (hG k) (continuous_id.inner continuous_const) (gV_bound u))
    (integrable_lip_mul hG0 (continuous_id.inner continuous_const) (gV_bound u)) hu

theorem tendsto_integral_unif : Tendsto (fun k => ∫ x, G k x ∂(stdGaussian Eₙ)) atTop
    (𝓝 (∫ x, G0 x ∂(stdGaussian Eₙ))) := by
  have hb : ∀ x : Eₙ, |(fun _ : Eₙ => (1 : ℝ)) x| ≤ 1 * (1 + ‖x‖) ^ 2 := fun x => by
    simp only [abs_one, one_mul]
    nlinarith [norm_nonneg x]
  have h := tendsto_integral_mul (g := fun _ => (1 : ℝ))
    (integrable_const _) (fun k => integrable_lip_mul (hG k) continuous_const hb)
    (integrable_lip_mul hG0 continuous_const hb) hu
  simpa only [mul_one] using h

end Limits

/-! ## Lemma C.7 of the paper for one cloud -/

/-- **Lemma C.7 of the paper for one cloud**, in Stein forms, for a convex Lipschitz `F` and the support function
of `K`. -/
theorem widthC_one {F : Eₙ → ℝ} {LF : ℝ≥0} (hFl : LipschitzWith LF F) (hFc : ConvexOn ℝ Set.univ F)
    (C : Eₙ →L[ℝ] Eₙ) (a : Eₙ) (ℓ : ℝ) {K : Set Eₙ} (hKne : K.Nonempty) (hKc : Convex ℝ K)
    (hKcl : IsClosed K) {R : ℝ≥0} (hKR : ∀ y ∈ K, ‖y‖ ≤ R)
    (hlev : ∀ y ∈ K, F (a + ContinuousLinearMap.adjoint C y) ≤ ℓ)
    (q p : OrthonormalBasis (Fin (n + 1)) ℝ Eₙ) (s : Fin (n + 1) → ℝ) (hs0 : ∀ i, 0 ≤ s i)
    (hs1 : ∀ i, s i ≤ ‖C‖) (hCp : ∀ i, ContinuousLinearMap.adjoint C (p i) = s i • q i)
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ m, ∑ j, s m * s j * sM F (q m) (q j) * sM (supportFn K) (p m) (p j) ≤
      2 * (N : ℝ) ^ 2 * ‖C‖ * (ℓ - ∫ x, F x ∂(stdGaussian Eₙ) +
        ∑ i, (sM F (q i) (q i) - ⟪q i, a⟫ * sV F (q i)) -
        ∑ j, s j * sV F (q j) * sV (supportFn K) (p j) +
        (1 / 2) ^ N * (((‖C‖ * LF) ^ 2 + R ^ 2) / 2)) := by
  have hhl : LipschitzWith R (supportFn K) := lipschitz_supportFn hKne hKR
  have hhc : ConvexOn ℝ Set.univ (supportFn K) := convexOn_supportFn hKne hKR
  have hε : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  choose Fk hFk2 hFkc hFkl hFkM hFkε using
    fun k : ℕ => BcoDim.Vendor.AdversarialBco.Body.smooth_convex F LF hFl hFc _ (hε k)
  choose Hk hHk2 hHkc hHkl hHkM hHkε using
    fun k : ℕ => BcoDim.Vendor.AdversarialBco.Body.smooth_convex (supportFn K) R hhl hhc _ (hε k)
  have hk : ∀ k : ℕ, ∑ m, ∑ j, s m * s j * sM (Fk k) (q m) (q j) * sM (Hk k) (p m) (p j) ≤
      2 * (N : ℝ) ^ 2 * ‖C‖ * ((ℓ + 1 / ((k : ℝ) + 1)) - ∫ x, Fk k x ∂(stdGaussian Eₙ) +
        ∑ i, (sM (Fk k) (q i) (q i) - ⟪q i, a⟫ * sV (Fk k) (q i)) -
        ∑ j, s j * sV (Fk k) (q j) * sV (Hk k) (p j) +
        (1 / 2) ^ N * (((‖C‖ * LF) ^ 2 + R ^ 2) / 2)) := by
    intro k
    obtain ⟨MF, hMF⟩ := hFkM k
    obtain ⟨MH, hMH⟩ := hHkM k
    have hHd : Differentiable ℝ (Hk k) := (hHk2 k).differentiable (by norm_num)
    refine widthC_smooth (hFk2 k) (hFkc k) (fun x => norm_fderiv_le_of_lipschitz ℝ (hFkl k))
      (fun x => norm_fderiv_le_of_lipschitz ℝ hMF) (hHk2 k) (hHkc k)
      (fun x => norm_fderiv_le_of_lipschitz ℝ (hHkl k)) (fun x => norm_fderiv_le_of_lipschitz ℝ hMH)
      C a (ℓ + 1 / ((k : ℝ) + 1)) (fun z => ?_) q p s hs0 hs1 hCp hN
    have hg := gradient_mem hKne hKR (hHkc k) hHd hKc hKcl (hε k) (hHkε k) z
    have h1 := hFkε k (a + ContinuousLinearMap.adjoint C (gradient (Hk k) z))
    have h2 := hlev _ hg
    rw [abs_le] at h1
    linarith [h1.2]
  have tMF := tendsto_sM hFkl hFl hFkε
  have tVF := tendsto_sV hFkl hFl hFkε
  have tEF := tendsto_integral_unif hFkl hFl hFkε
  have tMH := tendsto_sM hHkl hhl hHkε
  have tVH := tendsto_sV hHkl hhl hHkε
  have tl := (tendsto_const_nhds (x := ℓ)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at tl
  have hLt := tendsto_finsetSum (Finset.univ : Finset (Fin (n + 1))) fun m _ =>
    tendsto_finsetSum (Finset.univ : Finset (Fin (n + 1))) fun j _ =>
      ((tendsto_const_nhds (x := s m * s j)).mul (tMF (q m) (q j))).mul (tMH (p m) (p j))
  have hRt := (tendsto_const_nhds (x := 2 * (N : ℝ) ^ 2 * ‖C‖)).mul
    ((((tl.sub tEF).add (tendsto_finsetSum (Finset.univ : Finset (Fin (n + 1))) fun i _ =>
      (tMF (q i) (q i)).sub ((tendsto_const_nhds (x := ⟪q i, a⟫)).mul (tVF (q i))))).sub
      (tendsto_finsetSum (Finset.univ : Finset (Fin (n + 1))) fun j _ =>
        ((tendsto_const_nhds (x := s j)).mul (tVF (q j))).mul (tVH (p j)))).add
      (tendsto_const_nhds (x := (1 / 2 : ℝ) ^ N * (((‖C‖ * LF) ^ 2 + R ^ 2) / 2))))
  exact le_of_tendsto_of_tendsto' hLt hRt hk

end BcoDim.Width.Chaos
