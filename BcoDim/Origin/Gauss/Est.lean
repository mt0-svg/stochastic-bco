/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Origin.Spec.Gauss
public import BcoDim.Stage.AntiConc.Lemma
public import BcoDim.Lib.Bandit.N3.Class

/-!
# The two-read estimate: its mean and its directional second moments

`memLp_estVal_and_integral_eq : EstMeanSpec` and `integral_inner_estVal_sub_sq_le : EstDirSpec` (Spec/Gauss.lean).
Under `estLaw E ν₀ ν₁` the directions `W₁`, `W₂` and the noises `z₀`, `z₁` are independent, so every integral of the
estimate splits along the product `((γ.prod γ).prod ρ)`, with `γ` the standard Gaussian and `ρ = ν₀.prod ν₁`
(`integral_prod_mul`, `integral_prod_smul`, `integral_fun_fst`, `integral_fun_snd`).
The directional bound writes `⟪u, estVal⟫ = s⁻¹ (a₁ - a₂ + d) t` with the centred reads `a` of `φ(x + s ·)`, the noise
difference `d` and `t = ⟪u, W₁⟫`, expands the square into products of independent factors, and bounds `E a₁² t²` by the
weighted arithmetic mean of `E a⁴ ≤ 3 e² K⁴` and `E t⁴ = 3 ‖u‖⁴`, `E a² ≤ K²` by the sub-Gaussian second moment of the
Lipschitz read, and `E d² ≤ 2`. Here `K = L |s|`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace BcoDim.Origin

open BcoDim.Count BcoDim.Stage

set_option linter.unusedSectionVars false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## Products of independent factors -/

/-- The integral of a product of functions of `W₁`, `W₂` and of the noises. -/
private lemma integral_triple {γ : Measure E} [IsFiniteMeasure γ] {ρ : Measure (ℝ × ℝ)} [IsFiniteMeasure ρ]
    (F G : E → ℝ) (H : ℝ × ℝ → ℝ) :
    ∫ p, F p.1.1 * G p.1.2 * H p.2 ∂((γ.prod γ).prod ρ) =
      (∫ w, F w ∂γ) * (∫ w, G w ∂γ) * ∫ y, H y ∂ρ := by
  have h1 : ∫ q : E × E, F q.1 * G q.2 ∂(γ.prod γ) = (∫ w, F w ∂γ) * ∫ w, G w ∂γ :=
    integral_prod_mul F G
  have h := integral_prod_mul (μ := γ.prod γ) (ν := ρ) (fun q : E × E => F q.1 * G q.2) H
  beta_reduce at h
  rw [h1] at h
  exact h

private lemma integrable_triple {γ : Measure E} [IsFiniteMeasure γ] {ρ : Measure (ℝ × ℝ)} [IsFiniteMeasure ρ]
    {F G : E → ℝ} {H : ℝ × ℝ → ℝ} (hF : Integrable F γ) (hG : Integrable G γ) (hH : Integrable H ρ) :
    Integrable (fun p : (E × E) × (ℝ × ℝ) => F p.1.1 * G p.1.2 * H p.2) ((γ.prod γ).prod ρ) :=
  (hF.mul_prod hG).mul_prod hH

private lemma integrable_fst_fst {K : Type} [NormedAddCommGroup K] {γ : Measure E} [IsFiniteMeasure γ]
    {ρ : Measure (ℝ × ℝ)} [IsFiniteMeasure ρ] {G : E → K} (hG : Integrable G γ) :
    Integrable (fun p : (E × E) × (ℝ × ℝ) => G p.1.1) ((γ.prod γ).prod ρ) :=
  (hG.comp_fst γ).comp_fst ρ

private lemma integral_fst_fst {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] (γ : Measure E)
    [IsProbabilityMeasure γ] (ρ : Measure (ℝ × ℝ)) [IsProbabilityMeasure ρ] (G : E → K) :
    ∫ p, G p.1.1 ∂((γ.prod γ).prod ρ) = ∫ w, G w ∂γ := by
  rw [integral_fun_fst (fun q : E × E => G q.1), integral_fun_fst G]
  simp

private lemma integral_fst_pair {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] (γ : Measure E)
    [IsProbabilityMeasure γ] (ρ : Measure (ℝ × ℝ)) [IsProbabilityMeasure ρ] (G : E × E → K) :
    ∫ p, G p.1 ∂((γ.prod γ).prod ρ) = ∫ q, G q ∂(γ.prod γ) := by
  rw [integral_fun_fst G]
  simp

private lemma integral_smul_snd {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    [SFinite μ] (ν : Measure β) [SFinite ν] (g : β → ℝ) (h : α → E) :
    ∫ z, g z.2 • h z.1 ∂(μ.prod ν) = (∫ y, g y ∂ν) • ∫ x, h x ∂μ := by
  rw [← integral_prod_smul g h]
  exact (integral_prod_swap (μ := μ) (ν := ν) (fun z : α × β => g z.2 • h z.1)).symm

private lemma integrable_smul_snd {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} [SFinite μ] [SFinite ν] {g : β → ℝ} {h : α → E} (hg : Integrable g ν)
    (hh : Integrable h μ) : Integrable (fun z : α × β => g z.2 • h z.1) (μ.prod ν) := by
  have hg' : AEStronglyMeasurable (fun z : α × β => g z.2) (μ.prod ν) := hg.1.comp_snd
  have hh' : AEStronglyMeasurable (fun z : α × β => h z.1) (μ.prod ν) := hh.1.comp_fst
  refine (hh.norm.mul_prod hg.norm).mono' (hg'.smul hh')
    (Filter.Eventually.of_forall fun z => ?_)
  simp only [norm_smul]
  exact le_of_eq (mul_comm _ _)

private lemma integrable_id_of_sq {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h : Integrable (fun z : ℝ => z ^ 2) ν) : Integrable (fun z : ℝ => z) ν := by
  have h2 : Integrable (fun z : ℝ => 1 + z ^ 2) ν := (integrable_const (1 : ℝ)).add h
  refine h2.mono' aestronglyMeasurable_id (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs z, abs_nonneg z, sq_nonneg (|z| - 1 / 2)]

private lemma integrable_diff_sq {ν₀ ν₁ : Measure ℝ} [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hz0 : Integrable (fun z : ℝ => z ^ 2) ν₀) (hz1 : Integrable (fun z : ℝ => z ^ 2) ν₁) :
    Integrable (fun y : ℝ × ℝ => (y.1 - y.2) ^ 2) (ν₀.prod ν₁) := by
  have h0 := integrable_id_of_sq hz0
  have h1 := integrable_id_of_sq hz1
  have e : (fun y : ℝ × ℝ => (y.1 - y.2) ^ 2) = fun y => (y.1 ^ 2 + y.2 ^ 2) - 2 * (y.1 * y.2) := by
    funext y; ring
  rw [e]
  exact ((hz0.comp_fst ν₁).add (hz1.comp_snd ν₀)).sub ((h0.mul_prod h1).const_mul 2)

private lemma integral_diff_sq_le {ν₀ ν₁ : Measure ℝ} [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hz0 : Integrable (fun z : ℝ => z ^ 2) ν₀) (hz1 : Integrable (fun z : ℝ => z ^ 2) ν₁)
    (m0 : ∫ z, z ∂ν₀ = 0) (m1 : ∫ z, z ∂ν₁ = 0) (v0 : ∫ z, z ^ 2 ∂ν₀ ≤ 1) (v1 : ∫ z, z ^ 2 ∂ν₁ ≤ 1) :
    ∫ y : ℝ × ℝ, (y.1 - y.2) ^ 2 ∂(ν₀.prod ν₁) ≤ 2 := by
  have h0 := integrable_id_of_sq hz0
  have h1 := integrable_id_of_sq hz1
  have e1 : ∫ y : ℝ × ℝ, y.1 ^ 2 ∂(ν₀.prod ν₁) = ∫ z, z ^ 2 ∂ν₀ := by
    rw [integral_fun_fst (fun z : ℝ => z ^ 2)]
    simp
  have e2 : ∫ y : ℝ × ℝ, y.2 ^ 2 ∂(ν₀.prod ν₁) = ∫ z, z ^ 2 ∂ν₁ := by
    rw [integral_fun_snd (fun z : ℝ => z ^ 2)]
    simp
  have e3 : ∫ y : ℝ × ℝ, y.1 * y.2 ∂(ν₀.prod ν₁) = 0 := by
    have := integral_prod_mul (μ := ν₀) (ν := ν₁) (fun z : ℝ => z) (fun z : ℝ => z)
    simp only [m0, m1, mul_zero] at this
    exact this
  have e : ∫ y : ℝ × ℝ, (y.1 - y.2) ^ 2 ∂(ν₀.prod ν₁) =
      ∫ y : ℝ × ℝ, (y.1 ^ 2 + y.2 ^ 2 - 2 * (y.1 * y.2)) ∂(ν₀.prod ν₁) := by
    congr 1; funext y; ring
  have hsum : Integrable (fun y : ℝ × ℝ => y.1 ^ 2 + y.2 ^ 2) (ν₀.prod ν₁) :=
    (hz0.comp_fst ν₁).add (hz1.comp_snd ν₀)
  have hprod : Integrable (fun y : ℝ × ℝ => 2 * (y.1 * y.2)) (ν₀.prod ν₁) :=
    (h0.mul_prod h1).const_mul 2
  rw [e, integral_sub hsum hprod, integral_add (hz0.comp_fst ν₁) (hz1.comp_snd ν₀), integral_const_mul, e1, e2,
    e3]
  linarith

/-! ## Gaussian facts -/

private lemma integrable_lip_pow_mul {G W : E → ℝ} {K C : ℝ} {i j : ℕ} (hK : 0 ≤ K)
    (hG : ∀ x y, |G x - G y| ≤ K * ‖x - y‖) (hW : Continuous W) (hWb : ∀ w, |W w| ≤ C * (1 + ‖w‖) ^ i) :
    Integrable (fun w => G w ^ j * W w) (stdGaussian E) := by
  refine integrable_of_norm_le_poly (((continuous_of_lip hG).pow j).mul hW).aestronglyMeasurable
    ((|G 0| + K) ^ j * C) (i + j) fun w => ?_
  have h1 : |G w| ≤ (|G 0| + K) * (1 + ‖w‖) := abs_le_of_lip hK hG w
  have h2 : |G w| ^ j ≤ ((|G 0| + K) * (1 + ‖w‖)) ^ j := pow_le_pow_left₀ (abs_nonneg _) h1 j
  have h3 : 0 ≤ ((|G 0| + K) * (1 + ‖w‖)) ^ j :=
    pow_nonneg (mul_nonneg (add_nonneg (abs_nonneg _) hK) (by linarith [norm_nonneg w])) j
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |G w| ^ j * |W w| ≤ ((|G 0| + K) * (1 + ‖w‖)) ^ j * (C * (1 + ‖w‖) ^ i) :=
        mul_le_mul h2 (hWb w) (abs_nonneg _) h3
    _ = (|G 0| + K) ^ j * C * (1 + ‖w‖) ^ (i + j) := by rw [mul_pow, pow_add]; ring

private lemma integrable_lip_pow {G : E → ℝ} {K : ℝ} {j : ℕ} (hK : 0 ≤ K)
    (hG : ∀ x y, |G x - G y| ≤ K * ‖x - y‖) : Integrable (fun w => G w ^ j) (stdGaussian E) := by
  simpa using integrable_lip_pow_mul (G := G) (W := fun _ => (1 : ℝ)) (i := 0) (C := 1) (j := j) hK hG
    continuous_const (fun w => by simp)

private lemma integrable_lip_inner {G : E → ℝ} {K : ℝ} (u : E) {i j : ℕ} (hK : 0 ≤ K)
    (hG : ∀ x y, |G x - G y| ≤ K * ‖x - y‖) : Integrable (fun w => G w ^ j * ⟪u, w⟫ ^ i) (stdGaussian E) := by
  refine integrable_lip_pow_mul (G := G) (W := fun w => ⟪u, w⟫ ^ i) (C := ‖u‖ ^ i) (i := i) (j := j) hK hG
    (by fun_prop) fun w => ?_
  rw [abs_pow]
  calc |⟪u, w⟫| ^ i ≤ (‖u‖ * (1 + ‖w‖)) ^ i :=
        pow_le_pow_left₀ (abs_nonneg _)
          (by nlinarith [abs_real_inner_le_norm u w, norm_nonneg w, norm_nonneg u]) i
    _ = ‖u‖ ^ i * (1 + ‖w‖) ^ i := mul_pow _ _ _

private lemma integrable_inner_pow (u : E) (i : ℕ) : Integrable (fun w : E => ⟪u, w⟫ ^ i) (stdGaussian E) := by
  refine integrable_of_norm_le_poly (by fun_prop : Continuous fun w : E => ⟪u, w⟫ ^ i).aestronglyMeasurable
    (‖u‖ ^ i) i fun w => ?_
  rw [Real.norm_eq_abs, abs_pow]
  calc |⟪u, w⟫| ^ i ≤ (‖u‖ * (1 + ‖w‖)) ^ i :=
        pow_le_pow_left₀ (abs_nonneg _)
          (by nlinarith [abs_real_inner_le_norm u w, norm_nonneg w, norm_nonneg u]) i
    _ = ‖u‖ ^ i * (1 + ‖w‖) ^ i := mul_pow _ _ _

private lemma integrable_lip_smul_id {G : E → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hG : ∀ x y, |G x - G y| ≤ K * ‖x - y‖) : Integrable (fun w : E => G w • w) (stdGaussian E) := by
  refine integrable_of_norm_le_poly ((continuous_of_lip hG).smul continuous_id).aestronglyMeasurable
    (|G 0| + K) 2 fun w => ?_
  rw [norm_smul, Real.norm_eq_abs]
  have h1 : |G w| ≤ (|G 0| + K) * (1 + ‖w‖) := abs_le_of_lip hK hG w
  have h2 : ‖w‖ ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
  calc |G w| * ‖w‖ ≤ ((|G 0| + K) * (1 + ‖w‖)) * (1 + ‖w‖) :=
        mul_le_mul h1 h2 (norm_nonneg _)
          (mul_nonneg (add_nonneg (abs_nonneg _) hK) (by linarith [norm_nonneg w]))
    _ = (|G 0| + K) * (1 + ‖w‖) ^ 2 := by ring

private lemma integral_inner_sq_std (u : E) : ∫ w, ⟪u, w⟫ ^ 2 ∂(stdGaussian E) = ‖u‖ ^ 2 := by
  set L : StrongDual ℝ E := innerSL ℝ u with hL
  have hmean : ∫ w, L w ∂(stdGaussian E) = 0 := integral_strongDual_stdGaussian L
  have hvar := variance_eq_integral (μ := stdGaussian E) L.continuous.measurable.aemeasurable
  rw [variance_dual_stdGaussian, innerSL_apply_norm, hmean] at hvar
  have e : ∫ w, ⟪u, w⟫ ^ 2 ∂(stdGaussian E) = ∫ w, (L w - 0) ^ 2 ∂(stdGaussian E) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp [hL, innerSL_apply_apply]
  rw [e, ← hvar]

private lemma integral_inner_pow_four_std (u : E) : ∫ w, ⟪u, w⟫ ^ 4 ∂(stdGaussian E) = 3 * ‖u‖ ^ 4 := by
  set Lu : StrongDual ℝ E := innerSL ℝ u with hLu
  have hmap : (stdGaussian E).map Lu = gaussianReal 0 (‖u‖₊ ^ 2) := by
    rw [IsGaussian.map_eq_gaussianReal Lu, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
      innerSL_apply_norm]
    congr 1
    ext
    simp [Real.coe_toNNReal _ (sq_nonneg _)]
  have hmap2 : (gaussianReal 0 1).map (‖u‖ * ·) = gaussianReal 0 (‖u‖₊ ^ 2) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext; simp
  have e1 : ∫ w, ⟪u, w⟫ ^ 4 ∂(stdGaussian E) = ∫ w, (Lu w) ^ 4 ∂(stdGaussian E) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [Lu, innerSL_apply_apply]
  have e2 : ∫ w, (Lu w) ^ 4 ∂(stdGaussian E) = ∫ x, x ^ 4 ∂((stdGaussian E).map Lu) :=
    (integral_map Lu.continuous.aemeasurable (continuous_pow 4).aestronglyMeasurable).symm
  have e3 : ∫ x, x ^ 4 ∂((gaussianReal 0 1).map (‖u‖ * ·)) = ∫ y, (‖u‖ * y) ^ 4 ∂(gaussianReal 0 1) :=
    integral_map (by fun_prop) (continuous_pow 4).aestronglyMeasurable
  have e4 : ∫ y, (‖u‖ * y) ^ 4 ∂(gaussianReal 0 1) = ‖u‖ ^ 4 * 3 := by
    have hm := BcoDim.Vendor.AdversarialBco.Poly.gauss_moment_even 2
    norm_num [Nat.doubleFactorial] at hm
    rw [← hm, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    ring
  rw [e1, e2, hmap, ← hmap2, e3, e4]
  ring

private lemma integral_pow_four_le' {F : E → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ x y, |F x - F y| ≤ K * ‖x - y‖) (h0 : ∫ x, F x ∂(stdGaussian E) = 0) :
    ∫ x, F x ^ 4 ∂(stdGaussian E) ≤ 3 * Real.exp 2 * K ^ 4 := by
  rcases hK.eq_or_lt with hK0 | hK0
  · subst hK0
    have hconst : ∀ x, F x = F 0 := fun x => by
      have h := hF x 0
      rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at h
      exact h
    have hF0 : F 0 = 0 := by
      have e : F = fun _ => F 0 := funext hconst
      rw [e] at h0
      simpa using h0
    have hz : ∫ x, F x ^ 4 ∂(stdGaussian E) = 0 := by
      have e : (fun x => F x ^ 4) = fun _ => (0 : ℝ) := funext fun x => by rw [hconst x, hF0]; norm_num
      rw [e]; simp
    rw [hz]
    positivity
  · exact integral_pow_four_le_of_lip hK0 hF h0

private lemma integral_sq_le_of_lip {F : E → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ x y, |F x - F y| ≤ K * ‖x - y‖) :
    ∫ x, (F x - ∫ y, F y ∂(stdGaussian E)) ^ 2 ∂(stdGaussian E) ≤ K ^ 2 := by
  set T := coordIso E
  set Ft : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := fun z => F (T.symm z) with hFt
  have hlipt : ∀ a b, |Ft a - Ft b| ≤ K * ‖a - b‖ := fun a b => by
    have := hF (T.symm a) (T.symm b)
    rwa [← map_sub, LinearIsometryEquiv.norm_map] at this
  have hLip : LipschitzWith ⟨K, hK⟩ Ft := lipschitzWith_of_lip hK hlipt
  have hcomp : ∀ x, Ft (T x) = F x := fun x => by simp [hFt]
  have hint : ∫ z, Ft z ∂(stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) = ∫ x, F x ∂(stdGaussian E) := by
    rw [← integral_isom T Ft]
    simp only [hcomp]
  have hsub := BcoDim.Vendor.AdversarialBco.Poly.GConc.hasSubgaussianMGF_sub_integral_of_lipschitz_sharp hLip
  have hsq := BcoDim.Lib.Bandit.subG_integral_sq_le hsub
  have hE : ∫ x, (F x - ∫ y, F y ∂(stdGaussian E)) ^ 2 ∂(stdGaussian E) =
      ∫ z, (Ft z - ∫ y, Ft y ∂(stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))) ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) := by
    rw [← integral_isom T (fun z => (Ft z - ∫ y, Ft y ∂(stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))) ^ 2)]
    simp only [hcomp, hint]
  rw [hE]
  refine hsq.trans_eq ?_
  rfl

/-! ## Directional moments: the Cauchy-Schwarz step and the expansion of the square -/

private lemma am_gm_pair {lam X Y : ℝ} (hlam : 0 < lam) : X * Y ≤ (lam * X ^ 2 + lam⁻¹ * Y ^ 2) / 2 := by
  have hne : lam ≠ 0 := hlam.ne'
  have h : lam⁻¹ * (lam * X - Y) ^ 2 = lam * X ^ 2 + lam⁻¹ * Y ^ 2 - 2 * (X * Y) := by
    field_simp
    ring
  have h0 : 0 ≤ lam⁻¹ * (lam * X - Y) ^ 2 := mul_nonneg (inv_nonneg.2 hlam.le) (sq_nonneg _)
  linarith

/-- The fourth-moment bound: `E F² t² ≤ 3 e K² ‖u‖²` for a centred `K`-Lipschitz `F` and `t = ⟪u, ·⟫`. -/
private lemma integral_sq_mul_inner_sq_le {F : E → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ x y, |F x - F y| ≤ K * ‖x - y‖) (h0 : ∫ x, F x ∂(stdGaussian E) = 0) (u : E) :
    ∫ w, F w ^ 2 * ⟪u, w⟫ ^ 2 ∂(stdGaussian E) ≤ 3 * Real.exp 1 * K ^ 2 * ‖u‖ ^ 2 := by
  rcases hK.eq_or_lt with hK0 | hK0
  · subst hK0
    have hconst : ∀ x, F x = F 0 := fun x => by
      have h := hF x 0
      rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at h
      exact h
    have hF0 : F 0 = 0 := by
      have e : F = fun _ => F 0 := funext hconst
      rw [e] at h0
      simpa using h0
    have hz : ∀ x, F x = 0 := fun x => by rw [hconst x, hF0]
    simp [hz]
  rcases eq_or_ne u 0 with hu | hu
  · subst hu
    simp
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hlam : 0 < ‖u‖ ^ 2 / (Real.exp 1 * K ^ 2) :=
    div_pos (pow_pos hu' 2) (mul_pos (Real.exp_pos 1) (pow_pos hK0 2))
  set lam : ℝ := ‖u‖ ^ 2 / (Real.exp 1 * K ^ 2) with hlam_def
  have hpt : ∀ w, F w ^ 2 * ⟪u, w⟫ ^ 2 ≤ (lam * F w ^ 4 + lam⁻¹ * ⟪u, w⟫ ^ 4) / 2 := by
    intro w
    calc F w ^ 2 * ⟪u, w⟫ ^ 2 ≤ (lam * (F w ^ 2) ^ 2 + lam⁻¹ * (⟪u, w⟫ ^ 2) ^ 2) / 2 :=
          am_gm_pair hlam
      _ = (lam * F w ^ 4 + lam⁻¹ * ⟪u, w⟫ ^ 4) / 2 := by ring
  have hi1 : Integrable (fun w => F w ^ 2 * ⟪u, w⟫ ^ 2) (stdGaussian E) :=
    integrable_lip_inner (G := F) u (i := 2) (j := 2) hK hF
  have hi4 : Integrable (fun w => F w ^ 4) (stdGaussian E) := integrable_lip_pow (j := 4) hK hF
  have hi4' : Integrable (fun w : E => ⟪u, w⟫ ^ 4) (stdGaussian E) := integrable_inner_pow u 4
  have hl1 : Integrable (fun w => lam * F w ^ 4) (stdGaussian E) := hi4.const_mul lam
  have hl2 : Integrable (fun w : E => lam⁻¹ * ⟪u, w⟫ ^ 4) (stdGaussian E) := hi4'.const_mul lam⁻¹
  have hR : Integrable (fun w => (lam * F w ^ 4 + lam⁻¹ * ⟪u, w⟫ ^ 4) / 2) (stdGaussian E) :=
    (hl1.add hl2).div_const 2
  calc ∫ w, F w ^ 2 * ⟪u, w⟫ ^ 2 ∂(stdGaussian E)
      ≤ ∫ w, (lam * F w ^ 4 + lam⁻¹ * ⟪u, w⟫ ^ 4) / 2 ∂(stdGaussian E) := integral_mono hi1 hR hpt
    _ = (lam * ∫ w, F w ^ 4 ∂(stdGaussian E) + lam⁻¹ * ∫ w, ⟪u, w⟫ ^ 4 ∂(stdGaussian E)) / 2 := by
        rw [integral_div, integral_add hl1 hl2, integral_const_mul, integral_const_mul]
    _ ≤ (lam * (3 * Real.exp 2 * K ^ 4) + lam⁻¹ * (3 * ‖u‖ ^ 4)) / 2 := by
        rw [integral_inner_pow_four_std u]
        have h4 := integral_pow_four_le' hK hF h0
        have h5 := mul_le_mul_of_nonneg_left h4 hlam.le
        linarith
    _ = 3 * Real.exp 1 * K ^ 2 * ‖u‖ ^ 2 := by
        have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have hne : Real.exp 1 * K ^ 2 ≠ 0 := (mul_pos (Real.exp_pos 1) (pow_pos hK0 2)).ne'
        have hu2 : ‖u‖ ^ 2 ≠ 0 := (pow_pos hu' 2).ne'
        rw [he2, hlam_def]
        field_simp
        ring

/-- The expansion of the squared directional read, with `a` the centred read at `W₁` and `W₂`, `t = ⟪u, W₁⟫` and
`d` the noise difference: the cross terms vanish by the centring, the others factor. -/
private lemma integral_sq_expand (γ : Measure E) [IsProbabilityMeasure γ] (ρ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure ρ] (a t : E → ℝ) (d : ℝ × ℝ → ℝ)
    (ha : Integrable a γ) (ht2 : Integrable (fun w => t w ^ 2) γ) (ha2 : Integrable (fun w => a w ^ 2) γ)
    (hat2 : Integrable (fun w => a w * t w ^ 2) γ) (ha2t2 : Integrable (fun w => a w ^ 2 * t w ^ 2) γ)
    (hd : Integrable d ρ) (hd2 : Integrable (fun y => d y ^ 2) ρ)
    (ha0 : ∫ w, a w ∂γ = 0) (hd0 : ∫ y, d y ∂ρ = 0) :
    ∫ p, ((a p.1.1 - a p.1.2 + d p.2) * t p.1.1) ^ 2 ∂((γ.prod γ).prod ρ) =
      (∫ w, a w ^ 2 * t w ^ 2 ∂γ) + (∫ w, t w ^ 2 ∂γ) * (∫ w, a w ^ 2 ∂γ) +
        (∫ w, t w ^ 2 ∂γ) * ∫ y, d y ^ 2 ∂ρ := by
  have c1 : Integrable (fun _ : E => (1 : ℝ)) γ := integrable_const 1
  have c2 : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) ρ := integrable_const 1
  have i1 := integrable_triple (γ := γ) (ρ := ρ) ha2t2 c1 c2
  have i2 := integrable_triple (γ := γ) (ρ := ρ) ht2 ha2 c2
  have i3 := integrable_triple (γ := γ) (ρ := ρ) ht2 c1 hd2
  have i4 := integrable_triple (γ := γ) (ρ := ρ) hat2 ha c2
  have i5 := integrable_triple (γ := γ) (ρ := ρ) hat2 c1 hd
  have i6 := integrable_triple (γ := γ) (ρ := ρ) ht2 ha hd
  have hexp : ∫ p, ((a p.1.1 - a p.1.2 + d p.2) * t p.1.1) ^ 2 ∂((γ.prod γ).prod ρ) =
      ∫ p, (a p.1.1 ^ 2 * t p.1.1 ^ 2 * 1 * 1 + t p.1.1 ^ 2 * a p.1.2 ^ 2 * 1 + t p.1.1 ^ 2 * 1 * d p.2 ^ 2
        - 2 * (a p.1.1 * t p.1.1 ^ 2 * a p.1.2 * 1) + 2 * (a p.1.1 * t p.1.1 ^ 2 * 1 * d p.2)
        - 2 * (t p.1.1 ^ 2 * a p.1.2 * d p.2)) ∂((γ.prod γ).prod ρ) := by
    congr 1
    funext p
    ring
  have k12 : Integrable (fun p : (E × E) × (ℝ × ℝ) => a p.1.1 ^ 2 * t p.1.1 ^ 2 * 1 * 1 +
      t p.1.1 ^ 2 * a p.1.2 ^ 2 * 1) ((γ.prod γ).prod ρ) := i1.add i2
  have j1 : Integrable (fun p : (E × E) × (ℝ × ℝ) => a p.1.1 ^ 2 * t p.1.1 ^ 2 * 1 * 1 +
      t p.1.1 ^ 2 * a p.1.2 ^ 2 * 1 + t p.1.1 ^ 2 * 1 * d p.2 ^ 2) ((γ.prod γ).prod ρ) := k12.add i3
  have j2 : Integrable (fun p : (E × E) × (ℝ × ℝ) => a p.1.1 ^ 2 * t p.1.1 ^ 2 * 1 * 1 +
      t p.1.1 ^ 2 * a p.1.2 ^ 2 * 1 + t p.1.1 ^ 2 * 1 * d p.2 ^ 2 - 2 * (a p.1.1 * t p.1.1 ^ 2 * a p.1.2 * 1))
      ((γ.prod γ).prod ρ) := j1.sub (i4.const_mul 2)
  have j3 : Integrable (fun p : (E × E) × (ℝ × ℝ) => a p.1.1 ^ 2 * t p.1.1 ^ 2 * 1 * 1 +
      t p.1.1 ^ 2 * a p.1.2 ^ 2 * 1 + t p.1.1 ^ 2 * 1 * d p.2 ^ 2 - 2 * (a p.1.1 * t p.1.1 ^ 2 * a p.1.2 * 1) +
      2 * (a p.1.1 * t p.1.1 ^ 2 * 1 * d p.2)) ((γ.prod γ).prod ρ) := j2.add (i5.const_mul 2)
  rw [hexp, integral_sub j3 (i6.const_mul 2), integral_add j2 (i5.const_mul 2), integral_sub j1 (i4.const_mul 2),
    integral_add k12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul]
  have e1 : ∫ p, a p.1.1 ^ 2 * t p.1.1 ^ 2 * 1 * 1 ∂((γ.prod γ).prod ρ) = ∫ w, a w ^ 2 * t w ^ 2 ∂γ := by
    rw [integral_triple (γ := γ) (ρ := ρ) (fun w => a w ^ 2 * t w ^ 2) (fun _ => 1) (fun _ => 1)]
    simp
  have e2 : ∫ p, t p.1.1 ^ 2 * a p.1.2 ^ 2 * 1 ∂((γ.prod γ).prod ρ) = (∫ w, t w ^ 2 ∂γ) * ∫ w, a w ^ 2 ∂γ := by
    rw [integral_triple (γ := γ) (ρ := ρ) (fun w => t w ^ 2) (fun w => a w ^ 2) (fun _ => 1)]
    simp
  have e3 : ∫ p, t p.1.1 ^ 2 * 1 * d p.2 ^ 2 ∂((γ.prod γ).prod ρ) = (∫ w, t w ^ 2 ∂γ) * ∫ y, d y ^ 2 ∂ρ := by
    rw [integral_triple (γ := γ) (ρ := ρ) (fun w => t w ^ 2) (fun _ => 1) (fun y => d y ^ 2)]
    simp
  have e4 : ∫ p, a p.1.1 * t p.1.1 ^ 2 * a p.1.2 * 1 ∂((γ.prod γ).prod ρ) = 0 := by
    rw [integral_triple (γ := γ) (ρ := ρ) (fun w => a w * t w ^ 2) a (fun _ => 1)]
    simp [ha0]
  have e5 : ∫ p, a p.1.1 * t p.1.1 ^ 2 * 1 * d p.2 ∂((γ.prod γ).prod ρ) = 0 := by
    rw [integral_triple (γ := γ) (ρ := ρ) (fun w => a w * t w ^ 2) (fun _ => 1) d]
    simp [hd0]
  have e6 : ∫ p, t p.1.1 ^ 2 * a p.1.2 * d p.2 ∂((γ.prod γ).prod ρ) = 0 := by
    rw [integral_triple (γ := γ) (ρ := ρ) (fun w => t w ^ 2) a d]
    simp [ha0, hd0]
  rw [e1, e2, e3, e4, e5, e6]
  ring

/-! ## The mean -/

/-- The estimate's first read is Lipschitz in the direction, with constant `L |s|`. -/
private lemma lip_affine {φ : E → ℝ} {L : ℝ} (hφ : ∀ x y : E, |φ x - φ y| ≤ L * ‖x - y‖) (x : E) (s : ℝ) (w w' : E) :
    |φ (x + s • w) - φ (x + s • w')| ≤ L * |s| * ‖w - w'‖ := by
  have h := hφ (x + s • w) (x + s • w')
  have e : ‖x + s • w - (x + s • w')‖ = |s| * ‖w - w'‖ := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs]
  rw [e] at h
  calc |φ (x + s • w) - φ (x + s • w')| ≤ L * (|s| * ‖w - w'‖) := h
    _ = L * |s| * ‖w - w'‖ := by ring

/-- The square of a sum of four reals against four times the sum of their squares. -/
private lemma sq_sum_four (a b c d : ℝ) : (a + b - (c + d)) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (c - d), sq_nonneg (a + b + c + d)]

private lemma estVal_memLp_and_integral (φ : E → ℝ) (L s : ℝ) (ν₀ ν₁ : Measure ℝ)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] (x : E) (hL : 0 ≤ L)
    (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (hz0 : Integrable (fun z : ℝ => z ^ 2) ν₀)
    (hz1 : Integrable (fun z : ℝ => z ^ 2) ν₁) :
    MemLp (estVal φ s x) 2 (estLaw E ν₀ ν₁) ∧
      ∫ p, estVal φ s x p ∂(estLaw E ν₀ ν₁) = steinGrad φ s x := by
  unfold estLaw
  have hK : 0 ≤ L * |s| := mul_nonneg hL (abs_nonneg s)
  have hφc : Continuous φ := continuous_of_lip hφ
  have hFi : Integrable (fun w : E => φ (x + s • w)) (stdGaussian E) := integrable_comp_affine hL hφ x s
  have hid : Integrable (fun w : E => w) (stdGaussian E) := IsGaussian.integrable_id
  have hKF : Integrable (fun w : E => φ (x + s • w) • w) (stdGaussian E) :=
    integrable_lip_smul_id (G := fun w : E => φ (x + s • w)) hK (lip_affine hφ x s)
  have hz0i : Integrable (fun z : ℝ => z) ν₀ := integrable_id_of_sq hz0
  have hz1i : Integrable (fun z : ℝ => z) ν₁ := integrable_id_of_sq hz1
  have hA : Integrable (fun p : (E × E) × (ℝ × ℝ) => φ (x + s • p.1.1) • p.1.1)
      (((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁)) := integrable_fst_fst hKF
  have hB : Integrable (fun p : (E × E) × (ℝ × ℝ) => p.2.1 • p.1.1)
      (((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁)) :=
    integrable_smul_snd (g := fun y : ℝ × ℝ => y.1) (h := fun q : E × E => q.1)
      (hz0i.comp_fst ν₁) (hid.comp_fst (stdGaussian E))
  have hC : Integrable (fun p : (E × E) × (ℝ × ℝ) => φ (x + s • p.1.2) • p.1.1)
      (((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁)) :=
    (integrable_smul_snd (g := fun w : E => φ (x + s • w)) (h := fun w : E => w) hFi hid).comp_fst
      (ν₀.prod ν₁)
  have hD : Integrable (fun p : (E × E) × (ℝ × ℝ) => p.2.2 • p.1.1)
      (((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁)) :=
    integrable_smul_snd (g := fun y : ℝ × ℝ => y.2) (h := fun q : E × E => q.1)
      (hz1i.comp_snd ν₀) (hid.comp_fst (stdGaussian E))
  have hdec : ∀ p : (E × E) × (ℝ × ℝ), estVal φ s x p =
      s⁻¹ • (φ (x + s • p.1.1) • p.1.1) + s⁻¹ • (p.2.1 • p.1.1) - s⁻¹ • (φ (x + s • p.1.2) • p.1.1)
        - s⁻¹ • (p.2.2 • p.1.1) := by
    intro p
    unfold estVal
    module
  have hm0 : ∫ q : E × E, q.1 ∂((stdGaussian E).prod (stdGaussian E)) = 0 := by
    rw [integral_fun_fst (fun w : E => w)]
    simp [integral_id_stdGaussian]
  have hJ1 : ∫ p : (E × E) × (ℝ × ℝ), φ (x + s • p.1.1) • p.1.1
      ∂(((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁)) =
      ∫ w, φ (x + s • w) • w ∂(stdGaussian E) :=
    integral_fst_fst (stdGaussian E) (ν₀.prod ν₁) (fun w : E => φ (x + s • w) • w)
  have hJ2 : ∫ p : (E × E) × (ℝ × ℝ), p.2.1 • p.1.1
      ∂(((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁)) = 0 := by
    rw [integral_smul_snd ((stdGaussian E).prod (stdGaussian E)) (ν₀.prod ν₁) (fun y : ℝ × ℝ => y.1)
      (fun q : E × E => q.1), hm0, smul_zero]
  have hJ4 : ∫ p : (E × E) × (ℝ × ℝ), p.2.2 • p.1.1
      ∂(((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁)) = 0 := by
    rw [integral_smul_snd ((stdGaussian E).prod (stdGaussian E)) (ν₀.prod ν₁) (fun y : ℝ × ℝ => y.2)
      (fun q : E × E => q.1), hm0, smul_zero]
  have hJ3 : ∫ p : (E × E) × (ℝ × ℝ), φ (x + s • p.1.2) • p.1.1
      ∂(((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁)) = 0 := by
    rw [integral_fst_pair (stdGaussian E) (ν₀.prod ν₁) (fun q : E × E => φ (x + s • q.2) • q.1),
      integral_smul_snd (stdGaussian E) (stdGaussian E) (fun w : E => φ (x + s • w)) (fun w : E => w)]
    simp [integral_id_stdGaussian]
  -- square integrability of the estimate
  have hcont : Continuous (estVal φ s x) := by
    unfold estVal
    fun_prop
  have hN2 : Integrable (fun w : E => ‖w‖ ^ 2) (stdGaussian E) := integrable_norm_pow_std 2
  have hT1 : Integrable (fun p : (E × E) × (ℝ × ℝ) => φ (x + s • p.1.1) ^ 2 * ‖p.1.1‖ ^ 2)
      (((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁)) :=
    integrable_fst_fst (integrable_lip_pow_mul (G := fun w : E => φ (x + s • w)) (W := fun w : E => ‖w‖ ^ 2)
      (i := 2) (j := 2) (C := 1) hK (lip_affine hφ x s) (continuous_norm.pow 2) (fun w => by
        show |‖w‖ ^ 2| ≤ 1 * (1 + ‖w‖) ^ 2
        rw [abs_of_nonneg (sq_nonneg _), one_mul]
        exact pow_le_pow_left₀ (norm_nonneg w) (by linarith [norm_nonneg w]) 2))
  have hT2 : Integrable (fun p : (E × E) × (ℝ × ℝ) => ‖p.1.1‖ ^ 2 * p.2.1 ^ 2)
      (((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁)) :=
    (hN2.comp_fst (stdGaussian E)).mul_prod (hz0.comp_fst ν₁)
  have hT3 : Integrable (fun p : (E × E) × (ℝ × ℝ) => ‖p.1.1‖ ^ 2 * φ (x + s • p.1.2) ^ 2 * 1)
      (((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁)) :=
    integrable_triple (F := fun w : E => ‖w‖ ^ 2) (G := fun w : E => φ (x + s • w) ^ 2)
      (H := fun _ : ℝ × ℝ => (1 : ℝ)) hN2
      (integrable_lip_pow (G := fun w : E => φ (x + s • w)) (j := 2) hK (lip_affine hφ x s))
      (integrable_const 1)
  have hT4 : Integrable (fun p : (E × E) × (ℝ × ℝ) => ‖p.1.1‖ ^ 2 * p.2.2 ^ 2)
      (((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁)) :=
    (hN2.comp_fst (stdGaussian E)).mul_prod (hz1.comp_snd ν₀)
  have hdom : Integrable (fun p : (E × E) × (ℝ × ℝ) =>
      (φ (x + s • p.1.1) ^ 2 * ‖p.1.1‖ ^ 2 + ‖p.1.1‖ ^ 2 * p.2.1 ^ 2) +
        (‖p.1.1‖ ^ 2 * φ (x + s • p.1.2) ^ 2 * 1 + ‖p.1.1‖ ^ 2 * p.2.2 ^ 2))
      (((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁)) := (hT1.add hT2).add (hT3.add hT4)
  have hsq : Integrable (fun p => ‖estVal φ s x p‖ ^ 2)
      (((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁)) := by
    refine Integrable.mono' (hdom.const_mul (4 * s⁻¹ ^ 2)) (hcont.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hn : ‖estVal φ s x p‖ ^ 2 =
        s⁻¹ ^ 2 * (φ (x + s • p.1.1) + p.2.1 - (φ (x + s • p.1.2) + p.2.2)) ^ 2 * ‖p.1.1‖ ^ 2 := by
      unfold estVal
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow]
    have hA2 := sq_sum_four (φ (x + s • p.1.1)) (p.2.1) (φ (x + s • p.1.2)) (p.2.2)
    calc ‖estVal φ s x p‖ ^ 2
        = s⁻¹ ^ 2 * (φ (x + s • p.1.1) + p.2.1 - (φ (x + s • p.1.2) + p.2.2)) ^ 2 * ‖p.1.1‖ ^ 2 := hn
      _ ≤ s⁻¹ ^ 2 * (4 * (φ (x + s • p.1.1) ^ 2 + p.2.1 ^ 2 + φ (x + s • p.1.2) ^ 2 + p.2.2 ^ 2)) * ‖p.1.1‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA2 (sq_nonneg _)) (sq_nonneg _)
      _ = 4 * s⁻¹ ^ 2 * ((φ (x + s • p.1.1) ^ 2 * ‖p.1.1‖ ^ 2 + ‖p.1.1‖ ^ 2 * p.2.1 ^ 2) +
          (‖p.1.1‖ ^ 2 * φ (x + s • p.1.2) ^ 2 * 1 + ‖p.1.1‖ ^ 2 * p.2.2 ^ 2)) := by ring
  refine ⟨(memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2 hsq, ?_⟩
  have hA' : Integrable (fun p : (E × E) × (ℝ × ℝ) => s⁻¹ • (φ (x + s • p.1.1) • p.1.1))
      (((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁)) := hA.smul s⁻¹
  have hB' : Integrable (fun p : (E × E) × (ℝ × ℝ) => s⁻¹ • (p.2.1 • p.1.1))
      (((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁)) := hB.smul s⁻¹
  have hC' : Integrable (fun p : (E × E) × (ℝ × ℝ) => s⁻¹ • (φ (x + s • p.1.2) • p.1.1))
      (((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁)) := hC.smul s⁻¹
  have hD' : Integrable (fun p : (E × E) × (ℝ × ℝ) => s⁻¹ • (p.2.2 • p.1.1))
      (((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁)) := hD.smul s⁻¹
  have i1 : Integrable (fun p : (E × E) × (ℝ × ℝ) => s⁻¹ • (φ (x + s • p.1.1) • p.1.1) + s⁻¹ • (p.2.1 • p.1.1))
      (((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁)) := hA'.add hB'
  have i2 : Integrable (fun p : (E × E) × (ℝ × ℝ) => s⁻¹ • (φ (x + s • p.1.1) • p.1.1) + s⁻¹ • (p.2.1 • p.1.1)
      - s⁻¹ • (φ (x + s • p.1.2) • p.1.1))
      (((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁)) := i1.sub hC'
  have hint_eq : ∫ p, estVal φ s x p ∂(((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁)) =
      ∫ p, (s⁻¹ • (φ (x + s • p.1.1) • p.1.1) + s⁻¹ • (p.2.1 • p.1.1) - s⁻¹ • (φ (x + s • p.1.2) • p.1.1)
        - s⁻¹ • (p.2.2 • p.1.1)) ∂(((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁)) :=
    integral_congr_ae (Filter.Eventually.of_forall hdec)
  rw [hint_eq, integral_sub i2 hD', integral_sub i1 hC', integral_add hA' hB',
    integral_smul, integral_smul, integral_smul, integral_smul, hJ1, hJ2, hJ3, hJ4]
  simp only [smul_zero, add_zero, sub_zero]
  rfl

/-- EST, the mean: the two-read estimate is square integrable and unbiased for the gradient of the smoothing. -/
theorem memLp_estVal_and_integral_eq : EstMeanSpec := by
  intro E _ _ _ _ _ φ L s ν₀ ν₁ _ _ x hL _ hφ hz0 hz1
  exact estVal_memLp_and_integral φ L s ν₀ ν₁ x hL hφ hz0 hz1

/-- EST, the directional second moments: with centred noises of second moment at most one, every direction `u` has
`E ⟪u, g - ∇F_s x⟫² ≤ (2 + 10 s² L²)/s² ‖u‖²`. -/
theorem integral_inner_estVal_sub_sq_le : EstDirSpec := by
  intro E _ _ _ _ _ φ L s ν₀ ν₁ _ _ x hL hs hφ hz0 hz1 hm0 hm1 hv0 hv1 u
  obtain ⟨hmem, hmean⟩ := estVal_memLp_and_integral φ L s ν₀ ν₁ x hL hφ hz0 hz1
  unfold estLaw at hmem hmean ⊢
  set μ : Measure ((E × E) × (ℝ × ℝ)) := ((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁) with hμ
  have hK : 0 ≤ L * |s| := mul_nonneg hL (abs_nonneg s)
  have hFi : Integrable (fun w : E => φ (x + s • w)) (stdGaussian E) := integrable_comp_affine hL hφ x s
  have hz0i : Integrable (fun z : ℝ => z) ν₀ := integrable_id_of_sq hz0
  have hz1i : Integrable (fun z : ℝ => z) ν₁ := integrable_id_of_sq hz1
  obtain ⟨a, ha⟩ : ∃ a : E → ℝ, ∀ w, a w = φ (x + s • w) - ∫ y, φ (x + s • y) ∂(stdGaussian E) :=
    ⟨fun w => φ (x + s • w) - ∫ y, φ (x + s • y) ∂(stdGaussian E), fun w => rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : E → ℝ, ∀ w, t w = ⟪u, w⟫ := ⟨fun w => ⟪u, w⟫, fun w => rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ × ℝ → ℝ, ∀ y, d y = y.1 - y.2 := ⟨fun y => y.1 - y.2, fun y => rfl⟩
  have hal : ∀ w w', |a w - a w'| ≤ L * |s| * ‖w - w'‖ := by
    intro w w'
    rw [ha, ha, sub_sub_sub_cancel_right]
    exact lip_affine hφ x s w w'
  have hai : Integrable a (stdGaussian E) := by
    have e : a = fun w => φ (x + s • w) - ∫ y, φ (x + s • y) ∂(stdGaussian E) := funext ha
    rw [e]
    exact hFi.sub (integrable_const _)
  have ha0 : ∫ w, a w ∂(stdGaussian E) = 0 := by
    simp only [ha]
    rw [integral_sub hFi (integrable_const _), integral_const]
    simp
  have hsqa : ∫ w, a w ^ 2 ∂(stdGaussian E) ≤ (L * |s|) ^ 2 := by
    have h := integral_sq_le_of_lip hK hal
    rw [ha0] at h
    simpa using h
  have hAT : ∫ w, a w ^ 2 * t w ^ 2 ∂(stdGaussian E) ≤ 3 * Real.exp 1 * (L * |s|) ^ 2 * ‖u‖ ^ 2 := by
    simp only [ht]
    exact integral_sq_mul_inner_sq_le hK hal ha0 u
  have ht2 : ∫ w, t w ^ 2 ∂(stdGaussian E) = ‖u‖ ^ 2 := by
    simp only [ht]
    exact integral_inner_sq_std u
  have htI : Integrable (fun w => t w ^ 2) (stdGaussian E) := by
    simp only [ht]
    exact integrable_inner_pow u 2
  have ha2I : Integrable (fun w => a w ^ 2) (stdGaussian E) := integrable_lip_pow (j := 2) hK hal
  have hat2I : Integrable (fun w => a w * t w ^ 2) (stdGaussian E) := by
    have h := integrable_lip_inner (G := a) u (i := 2) (j := 1) hK hal
    simp only [ht, pow_one] at h ⊢
    exact h
  have ha2t2I : Integrable (fun w => a w ^ 2 * t w ^ 2) (stdGaussian E) := by
    have h := integrable_lip_inner (G := a) u (i := 2) (j := 2) hK hal
    simp only [ht] at h ⊢
    exact h
  have hdI : Integrable d (ν₀.prod ν₁) := by
    have e : d = fun y : ℝ × ℝ => y.1 - y.2 := funext hd
    rw [e]
    exact (hz0i.comp_fst ν₁).sub (hz1i.comp_snd ν₀)
  have hd2I : Integrable (fun y => d y ^ 2) (ν₀.prod ν₁) := by
    have e : (fun y => d y ^ 2) = fun y : ℝ × ℝ => (y.1 - y.2) ^ 2 := funext fun y => by rw [hd]
    rw [e]
    exact integrable_diff_sq hz0 hz1
  have hd0 : ∫ y, d y ∂(ν₀.prod ν₁) = 0 := by
    simp only [hd]
    rw [integral_sub (hz0i.comp_fst ν₁) (hz1i.comp_snd ν₀), integral_fun_fst (fun z : ℝ => z),
      integral_fun_snd (fun z : ℝ => z), hm0, hm1]
    simp
  have hd_bound : ∫ y, d y ^ 2 ∂(ν₀.prod ν₁) ≤ 2 := by
    simp only [hd]
    exact integral_diff_sq_le hz0 hz1 hm0 hm1 hv0 hv1
  have hkey := integral_sq_expand (stdGaussian E) (ν₀.prod ν₁) a t d hai htI ha2I hat2I ha2t2I hdI hd2I ha0 hd0
  have hpt : ∀ p : (E × E) × (ℝ × ℝ), ⟪u, estVal φ s x p⟫ = s⁻¹ * ((a p.1.1 - a p.1.2 + d p.2) * t p.1.1) := by
    intro p
    unfold estVal
    rw [real_inner_smul_right]
    simp only [ha, hd, ht]
    ring
  have hS : ∫ p, ((a p.1.1 - a p.1.2 + d p.2) * t p.1.1) ^ 2 ∂μ ≤ (10 * (L * |s|) ^ 2 + 2) * ‖u‖ ^ 2 := by
    rw [hμ, hkey, ht2]
    have he : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
    have hK2 : 0 ≤ (L * |s|) ^ 2 * ‖u‖ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right he hK2, hAT, mul_le_mul_of_nonneg_left hsqa (sq_nonneg ‖u‖),
      mul_le_mul_of_nonneg_left hd_bound (sq_nonneg ‖u‖)]
  have hgI' : Integrable (estVal φ s x) μ := hmem.integrable (by norm_num)
  have hgI : Integrable (fun p => ⟪u, estVal φ s x p⟫) μ := hgI'.const_inner u
  have hXmean : ∫ p, ⟪u, estVal φ s x p⟫ ∂μ = ⟪u, steinGrad φ s x⟫ := by
    rw [integral_inner hgI' u, hmean]
  have hcong : ∫ p, ⟪u, estVal φ s x p - steinGrad φ s x⟫ ^ 2 ∂μ =
      ∫ p, (⟪u, estVal φ s x p⟫ - ∫ q, ⟪u, estVal φ s x q⟫ ∂μ) ^ 2 ∂μ := by
    simp only [inner_sub_right, hXmean]
  have hle : ∫ p, (⟪u, estVal φ s x p⟫ - ∫ q, ⟪u, estVal φ s x q⟫ ∂μ) ^ 2 ∂μ ≤
      ∫ p, ⟪u, estVal φ s x p⟫ ^ 2 ∂μ :=
    (variance_eq_integral hgI.1.aemeasurable).symm.le.trans (variance_le_expectation_sq hgI.1)
  have hX2 : ∫ p, ⟪u, estVal φ s x p⟫ ^ 2 ∂μ = s⁻¹ ^ 2 * ∫ p, ((a p.1.1 - a p.1.2 + d p.2) * t p.1.1) ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [hpt p]
    ring
  calc ∫ p, ⟪u, estVal φ s x p - steinGrad φ s x⟫ ^ 2 ∂μ
      = ∫ p, (⟪u, estVal φ s x p⟫ - ∫ q, ⟪u, estVal φ s x q⟫ ∂μ) ^ 2 ∂μ := hcong
    _ ≤ ∫ p, ⟪u, estVal φ s x p⟫ ^ 2 ∂μ := hle
    _ = s⁻¹ ^ 2 * ∫ p, ((a p.1.1 - a p.1.2 + d p.2) * t p.1.1) ^ 2 ∂μ := hX2
    _ ≤ s⁻¹ ^ 2 * ((10 * (L * |s|) ^ 2 + 2) * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hS (sq_nonneg _)
    _ = (2 + 10 * s ^ 2 * L ^ 2) / s ^ 2 * ‖u‖ ^ 2 := by
        have hsL : (L * |s|) ^ 2 = L ^ 2 * s ^ 2 := by rw [mul_pow, sq_abs]
        have hs0 : s ≠ 0 := hs.ne'
        rw [hsL]
        field_simp
        ring

end BcoDim.Origin
