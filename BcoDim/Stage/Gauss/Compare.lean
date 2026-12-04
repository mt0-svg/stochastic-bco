/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.Width

@[expose] public section

/-!
# The Gaussian comparison for a support function

For a nonempty bounded `T ⊆ F`, the support function `q = supportFn T` is a supremum of linear functionals, so it
passes under every integral (`supportFn_integral_le`: Jensen's inequality, with no convexity argument), and it is
positively homogeneous (`supportFn_smul`).

For a linear map `A : V → F` with `‖A‖ ≤ L`: `E q(A W) ≤ L E q(G)` for `W`, `G` standard Gaussian in `V`, `F`
(`integral_supportFn_clm_le`). Proof: with `b` an orthonormal basis of eigenvectors of `L² I - A A*` (eigenvalues
`λ_i ≥ 0`) and `B c = Σ_i √λ_i c_i b_i`, `A W + B G'` has the law of `L G` (characteristic functions,
`conv_map_std_eq`, `map_add_std_eq`), and `E[B G'] = 0` gives `q(A w) ≤ E q(A w + B G')`.

This is step (e) of Lemma D.5 of the paper. It is the covariance comparison of
Maiti2026Power (RemyDegenne/Maiti2026Power at commit e1d921f, `gaussianWidth_le_gaussianWidth_conv` and
`gaussianWidth_multivariateGaussian_le`, which go through the convolution of Gaussian measures), written here for the
image law of a linear map in place of a covariance matrix, on any finite-dimensional space and for a bounded set that
need not be closed.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage

open BcoDim

section SupportFn

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem abs_supportFn_le {T : Set F} (hT : T.Nonempty) {ρ : ℝ} (hM : ∀ p ∈ T, ‖p‖ ≤ ρ) (ξ : F) :
    |supportFn T ξ| ≤ ρ * ‖ξ‖ := by
  have h := supportFn_lip hT hM ξ 0
  rwa [supportFn_zero hT, sub_zero, sub_zero] at h

theorem supportFn_smul (T : Set F) {c : ℝ} (hc : 0 ≤ c) (ξ : F) :
    supportFn T (c • ξ) = c * supportFn T ξ := by
  unfold supportFn
  simp_rw [inner_smul_right]
  exact (Real.mul_iSup_of_nonneg hc _).symm

/-- Jensen's inequality for a support function, under any measure: `q(∫ f) ≤ ∫ q ∘ f`. -/
theorem supportFn_integral_le [CompleteSpace F] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Set F}
    (hT : T.Nonempty) {ρ : ℝ} (hM : ∀ p ∈ T, ‖p‖ ≤ ρ) {f : Ω → F} (hf : Integrable f μ)
    (hq : Integrable (fun ω => supportFn T (f ω)) μ) :
    supportFn T (∫ ω, f ω ∂μ) ≤ ∫ ω, supportFn T (f ω) ∂μ := by
  have : Nonempty T := hT.to_subtype
  refine ciSup_le fun p => ?_
  rw [← integral_inner hf]
  exact integral_mono (hf.const_inner _) hq fun ω => le_supportFn hM p.2 _

end SupportFn

variable {V F : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F]

theorem continuous_supportFn {T : Set F} (hT : T.Nonempty) {ρ : ℝ} (hM : ∀ p ∈ T, ‖p‖ ≤ ρ) :
    Continuous (supportFn T) :=
  continuous_of_lip (supportFn_lip hT hM)

omit [BorelSpace V] [FiniteDimensional ℝ F] in
/-- The characteristic function of the image of `N(0, I)` under a map with a transpose. -/
theorem charFun_map_std {M : V → F} (hM : Measurable M) {M' : F → V} (hMM : ∀ x t, ⟪M x, t⟫ = ⟪x, M' t⟫)
    (t : F) : charFun ((stdGaussian V).map M) t = charFun (stdGaussian V) (M' t) := by
  rw [charFun_apply, integral_map hM.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  simp_rw [hMM]
  rfl

/-- Two independent Gaussian images whose covariances add up to `L² I` sum to `L G`. -/
theorem conv_map_std_eq {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] {M₁ : V → F} {M₂ : G → F} (h₁ : Measurable M₁) (h₂ : Measurable M₂)
    {M₁' : F → V} {M₂' : F → G} (hM₁ : ∀ x t, ⟪M₁ x, t⟫ = ⟪x, M₁' t⟫) (hM₂ : ∀ x t, ⟪M₂ x, t⟫ = ⟪x, M₂' t⟫)
    {L : ℝ} (hL : ∀ t, ‖M₁' t‖ ^ 2 + ‖M₂' t‖ ^ 2 = L ^ 2 * ‖t‖ ^ 2) :
    ((stdGaussian V).map M₁) ∗ ((stdGaussian G).map M₂) = (stdGaussian F).map (fun x => L • x) := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_conv, charFun_map_std h₁ hM₁, charFun_map_std h₂ hM₂, charFun_map_smul, charFun_stdGaussian,
    charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  have h : ‖M₁' t‖ ^ 2 + ‖M₂' t‖ ^ 2 = ‖L • t‖ ^ 2 := by
    rw [hL, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h' : (‖M₁' t‖ : ℂ) ^ 2 + (‖M₂' t‖ : ℂ) ^ 2 = (‖L • t‖ : ℂ) ^ 2 := by exact_mod_cast h
  linear_combination (-1 / 2 : ℂ) * h'

/-- The same law on the product: `(W, G') ↦ M₁ W + M₂ G'` has the law of `L G`. -/
theorem map_add_std_eq {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] {M₁ : V → F} {M₂ : G → F} (h₁ : Measurable M₁) (h₂ : Measurable M₂)
    {M₁' : F → V} {M₂' : F → G} (hM₁ : ∀ x t, ⟪M₁ x, t⟫ = ⟪x, M₁' t⟫) (hM₂ : ∀ x t, ⟪M₂ x, t⟫ = ⟪x, M₂' t⟫)
    {L : ℝ} (hL : ∀ t, ‖M₁' t‖ ^ 2 + ‖M₂' t‖ ^ 2 = L ^ 2 * ‖t‖ ^ 2) :
    ((stdGaussian V).prod (stdGaussian G)).map (fun p => M₁ p.1 + M₂ p.2) =
      (stdGaussian F).map (fun x => L • x) := by
  rw [← conv_map_std_eq h₁ h₂ hM₁ hM₂ hL, Measure.conv, Measure.map_prod_map _ _ h₁ h₂,
    Measure.map_map (by fun_prop) (h₁.prodMap h₂)]
  rfl

omit [MeasurableSpace V] [BorelSpace V] [MeasurableSpace F] [BorelSpace F] in
/-- For `‖A‖ ≤ L`, a map `B` with a transpose `B'` and `‖A* t‖² + ‖B' t‖² = L² ‖t‖²`: `B c = Σ_i √λ_i c_i b_i`
for an orthonormal basis `b` of eigenvectors of `L² I - A A*`. -/
theorem exists_complement (A : V →L[ℝ] F) {L : ℝ} (hA : ‖A‖ ≤ L) :
    ∃ (B : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) →L[ℝ] F)
      (B' : F → EuclideanSpace ℝ (Fin (Module.finrank ℝ F))),
      (∀ c t, ⟪B c, t⟫ = ⟪c, B' t⟫) ∧
        ∀ t, ‖ContinuousLinearMap.adjoint A t‖ ^ 2 + ‖B' t‖ ^ 2 = L ^ 2 * ‖t‖ ^ 2 := by
  set n := Module.finrank ℝ F with hn_def
  set T : F →L[ℝ] F := L ^ 2 • ContinuousLinearMap.id ℝ F - A ∘L ContinuousLinearMap.adjoint A with hTdef
  have hAA : ∀ x y : F, ⟪A (ContinuousLinearMap.adjoint A x), y⟫ =
      ⟪ContinuousLinearMap.adjoint A x, ContinuousLinearMap.adjoint A y⟫ := fun x y =>
    (ContinuousLinearMap.adjoint_inner_right A _ _).symm
  have hTt : ∀ t, ⟪T t, t⟫ = L ^ 2 * ‖t‖ ^ 2 - ‖ContinuousLinearMap.adjoint A t‖ ^ 2 := fun t => by
    simp only [hTdef, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hAA]
  have hsym : (T : F →ₗ[ℝ] F).IsSymmetric := fun x y => by
    simp only [ContinuousLinearMap.coe_coe, hTdef, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hAA]
    rw [← ContinuousLinearMap.adjoint_inner_left A (ContinuousLinearMap.adjoint A y) x]
  have hn : Module.finrank ℝ F = n := rfl
  set b := hsym.eigenvectorBasis hn with hb_def
  set lam := hsym.eigenvalues hn with hlam_def
  have hb : ∀ i, T (b i) = lam i • b i := fun i => by
    have h := hsym.apply_eigenvectorBasis hn i
    rw [ContinuousLinearMap.coe_coe] at h
    rw [h, RCLike.ofReal_real_eq_id, id]
  have hlam : ∀ i, 0 ≤ lam i := fun i => by
    have h1 : ⟪T (b i), b i⟫ = lam i := by
      rw [hb, real_inner_smul_left, real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, mul_one]
    have h2 := hTt (b i)
    have h3 : ‖ContinuousLinearMap.adjoint A (b i)‖ ≤ L := by
      calc ‖ContinuousLinearMap.adjoint A (b i)‖ ≤ ‖ContinuousLinearMap.adjoint A‖ * ‖b i‖ :=
            (ContinuousLinearMap.adjoint A).le_opNorm _
        _ = ‖A‖ := by rw [b.norm_eq_one, mul_one, LinearIsometryEquiv.norm_map]
        _ ≤ L := hA
    rw [b.norm_eq_one, h1] at h2
    nlinarith [norm_nonneg (ContinuousLinearMap.adjoint A (b i))]
  have hTsum : ∀ t, ⟪T t, t⟫ = ∑ i, lam i * ⟪b i, t⟫ ^ 2 := fun t => by
    have ht : T t = ∑ i, ⟪b i, t⟫ • (lam i • b i) := by
      conv_lhs => rw [← b.sum_repr' t]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hb]
    rw [ht, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, real_inner_smul_left]
    ring
  refine ⟨∑ i, Real.sqrt (lam i) • (EuclideanSpace.proj i).smulRight (b i),
    fun t => WithLp.toLp 2 (fun i => Real.sqrt (lam i) * ⟪b i, t⟫), fun c t => ?_, fun t => ?_⟩
  · simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, sum_inner, real_inner_smul_left, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [EuclideanSpace.proj, PiLp.proj_apply]
    ring
  · rw [EuclideanSpace.real_norm_sq_eq]
    simp only [mul_pow, Real.sq_sqrt (hlam _)]
    rw [← hTsum, hTt]
    ring

/-- The Gaussian comparison: `E q(A W) ≤ L E q(G)` for `‖A‖ ≤ L`. -/
theorem integral_supportFn_clm_le {T : Set F} (hT : T.Nonempty) {ρ : ℝ} (hM : ∀ p ∈ T, ‖p‖ ≤ ρ)
    (A : V →L[ℝ] F) {L : ℝ} (hL : 0 ≤ L) (hA : ‖A‖ ≤ L) :
    ∫ w, supportFn T (A w) ∂stdGaussian V ≤ L * ∫ x, supportFn T x ∂stdGaussian F := by
  obtain ⟨B, B', hBB, hsum⟩ := exists_complement A hA
  set G := EuclideanSpace ℝ (Fin (Module.finrank ℝ F))
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans (hM _ hT.some_mem)
  have hqc := continuous_supportFn hT hM
  have hqa := abs_supportFn_le hT hM
  have hlaw := map_add_std_eq (G := G) A.continuous.measurable B.continuous.measurable
    (fun x t => (ContinuousLinearMap.adjoint_inner_right A x t).symm) hBB hsum
  have hnV : Integrable (fun w : V => ‖w‖) (stdGaussian V) := by simpa using integrable_norm_pow_std (E := V) 1
  have hnG : Integrable (fun g : G => ‖g‖) (stdGaussian G) := by simpa using integrable_norm_pow_std (E := G) 1
  -- integrability on the product
  have hP : Integrable (fun p : V × G => supportFn T (A p.1 + B p.2)) ((stdGaussian V).prod (stdGaussian G)) := by
    refine (((hnV.mul_prod (integrable_const (1 : ℝ))).const_mul (ρ * ‖A‖)).add
      (((integrable_const (1 : ℝ)).mul_prod hnG).const_mul (ρ * ‖B‖))).mono'
      (hqc.comp (by fun_prop)).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    refine (hqa _).trans ?_
    have h1 := A.le_opNorm p.1
    have h2 := B.le_opNorm p.2
    calc ρ * ‖A p.1 + B p.2‖ ≤ ρ * (‖A‖ * ‖p.1‖ + ‖B‖ * ‖p.2‖) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2)) hρ
      _ = ρ * ‖A‖ * (‖p.1‖ * 1) + ρ * ‖B‖ * (1 * ‖p.2‖) := by ring
  have hqA : Integrable (fun w : V => supportFn T (A w)) (stdGaussian V) := by
    refine (hnV.const_mul (ρ * ‖A‖)).mono' (hqc.comp A.continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs]
    refine (hqa _).trans ?_
    calc ρ * ‖A w‖ ≤ ρ * (‖A‖ * ‖w‖) := mul_le_mul_of_nonneg_left (A.le_opNorm w) hρ
      _ = ρ * ‖A‖ * ‖w‖ := by ring
  -- Jensen in `G'`: `q(A w) ≤ E q(A w + B G')`
  have hBi : Integrable (fun g : G => B g) (stdGaussian G) := B.integrable_comp IsGaussian.integrable_id
  have hmean : ∫ g, B g ∂stdGaussian G = 0 := by
    rw [B.integral_comp_id_comm IsGaussian.integrable_id, integral_id_stdGaussian, map_zero]
  have hJ : ∀ w, supportFn T (A w) ≤ ∫ g, supportFn T (A w + B g) ∂stdGaussian G := fun w => by
    have hf : Integrable (fun g : G => A w + B g) (stdGaussian G) :=
      (integrable_const _).add hBi
    have hq : Integrable (fun g : G => supportFn T (A w + B g)) (stdGaussian G) := by
      refine ((integrable_const (ρ * ‖A w‖)).add (hnG.const_mul (ρ * ‖B‖))).mono'
        (hqc.comp (by fun_prop)).aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)
      rw [Real.norm_eq_abs]
      refine (hqa _).trans ?_
      calc ρ * ‖A w + B g‖ ≤ ρ * (‖A w‖ + ‖B‖ * ‖g‖) :=
            mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl (B.le_opNorm g))) hρ
        _ = ρ * ‖A w‖ + ρ * ‖B‖ * ‖g‖ := by ring
    have h := supportFn_integral_le hT hM hf hq
    rwa [integral_add (integrable_const _) hBi, hmean, add_zero,
      integral_const, probReal_univ, one_smul] at h
  calc ∫ w, supportFn T (A w) ∂stdGaussian V
      ≤ ∫ w, ∫ g, supportFn T (A w + B g) ∂stdGaussian G ∂stdGaussian V :=
        integral_mono hqA hP.integral_prod_left hJ
    _ = ∫ p, supportFn T (A p.1 + B p.2) ∂((stdGaussian V).prod (stdGaussian G)) := (integral_prod _ hP).symm
    _ = ∫ x, supportFn T x ∂((stdGaussian F).map (fun x => L • x)) := by
        rw [← hlaw, integral_map (by fun_prop) hqc.aestronglyMeasurable]
    _ = ∫ x, supportFn T (L • x) ∂stdGaussian F :=
        integral_map (by fun_prop) hqc.aestronglyMeasurable
    _ = L * ∫ x, supportFn T x ∂stdGaussian F := by
        simp_rw [supportFn_smul T hL]
        exact integral_const_mul _ _

end BcoDim.Stage
