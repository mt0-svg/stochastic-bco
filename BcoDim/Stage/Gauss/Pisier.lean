/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.Gauss.Compare
public import BcoDim.Stage.BatchUla.Contract
public import BcoDim.Vendor.AdversarialBco.Poly.GaussConcProof

@[expose] public section

/-!
# Lemma D.5 of the paper: the Maurey and Pisier interpolation for a support function

Let `Ψ : V → F` be `L`-Lipschitz, `W` standard Gaussian in `V`, `T ⊆ F` nonempty with `‖p‖ ≤ ρ` on `T`, and
`q = supportFn T`. Then (items 1 and 2):

* `E q(Ψ(W) - E Ψ(W)) ≤ (π/2) L E q(G)` with `G` standard Gaussian in `F` (`integral_supportFn_sub_le`);
* `P(q(Ψ(W) - E Ψ(W)) ≥ (π/2) L E q(G) + t) ≤ exp(-t²/(2 ρ² L²))` for `t ≥ 0` (`measureReal_supportFn_ge_le`).

For the symmetric hull `K ∪ -K` of a bounded `K ∋ 0`: `|⟪p, ξ⟫| ≤ supportFn (K ∪ -K) ξ` on `K` and
`E supportFn (K ∪ -K) G ≤ 2 w(K)` (`abs_inner_le_supportFn_symm`, `integral_supportFn_symm_le`).

Proof of the mean bound. For `Ψ` with a continuous derivative `D` of norm at most `L`
(`integral_supportFn_sub_le_of_fderiv`): (a) symmetrisation, `q(Ψ(w) - E Ψ) ≤ E' q(Ψ(w) - Ψ(W'))`
(`supportFn_integral_le`); (b) `Ψ(w) - Ψ(w') = ∫₀^{π/2} D(w_θ) w'_θ dθ` on the quarter circle
`w_θ = sin θ w + cos θ w'`, `w'_θ = cos θ w - sin θ w'` (`sub_eq_integral_quarterCircle_vec`); (c) `q` passes under
the `dθ` integral; (d) Fubini and the rotation invariance of `N(0, I) ⊗ N(0, I)` (`integral_rotation_std`) give
`(π/2) E q(D(W) W')`; (e) `E' q(D(w) W') ≤ L E q(G)` (Gauss/Compare.lean). For a Lipschitz `Ψ`: the Gaussian
smoothing `Ψ_s(y) = E Ψ(y + s W)` has the derivative `Σ_i ⟪∇ f̂_i(y), ·⟫ b_i` with `f̂_i` the smoothing of the
coordinate `⟪b_i, Ψ⟫` (AntiConc/Gradient.lean), continuous, of norm at most `L` since `Ψ_s` is `L`-Lipschitz, and
`‖Ψ_s - Ψ‖ ≤ L s √(dim V)`; let `s → 0`. The tail is the sharp Gaussian concentration of a `ρ L`-Lipschitz function
(BcoDim.Vendor.AdversarialBco, `hasSubgaussianMGF_sub_integral_of_lipschitz_sharp`, through `coordIso`).

Credit: the interpolation is due to Maurey and Pisier (G. Pisier, Probabilistic methods in the geometry of Banach
spaces, Lecture Notes in Math. 1206, Springer 1986, Theorem 2.2). The steps (a) to (d) follow the scalar Lean proof of
RemyDegenne/Maiti2026Power at commit e1d921f (`Maiti2026Power/ForLMLExplore/Probability/MaureyPisier.lean`,
`hasSubgaussianMGF_sub_integral_stdGaussian`; `Analysis/Calculus/QuarterCircle.lean`); the rotation lemma
`integral_rotation_std` is its `integral_comp_rotation_swap_prod`, specialised to the standard Gaussian.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace NNReal Pointwise

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage

open BcoDim BcoDim.Count

variable {V F : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F]

section Helpers

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] in
theorem lipschitzWith_of_norm {f : V → F} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x y, ‖f x - f y‖ ≤ C * ‖x - y‖) :
    LipschitzWith ⟨C, hC⟩ f :=
  LipschitzWith.of_dist_le_mul fun x y => by rw [dist_eq_norm, dist_eq_norm]; exact h x y

omit [MeasurableSpace F] [BorelSpace F] in
/-- A Lipschitz map is integrable under the standard Gaussian law, after an affine change of variable. -/
theorem integrable_lip_affine {Ψ : V → F} {L : ℝ} (hL : 0 ≤ L) (hΨ : ∀ x y, ‖Ψ x - Ψ y‖ ≤ L * ‖x - y‖) (y : V)
    (s : ℝ) : Integrable (fun z => Ψ (y + s • z)) (stdGaussian V) := by
  have hc := (lipschitzWith_of_norm hL hΨ).continuous
  refine integrable_of_norm_le_poly (hc.comp (by fun_prop)).aestronglyMeasurable
    (‖Ψ 0‖ + L * ‖y‖ + L * |s|) 1 fun z => ?_
  have h1 := hΨ (y + s • z) 0
  rw [sub_zero] at h1
  have h2 : ‖y + s • z‖ ≤ ‖y‖ + |s| * ‖z‖ := by
    calc ‖y + s • z‖ ≤ ‖y‖ + ‖s • z‖ := norm_add_le _ _
      _ = ‖y‖ + |s| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]
  have h3 : ‖Ψ (y + s • z)‖ ≤ ‖Ψ 0‖ + L * (‖y‖ + |s| * ‖z‖) := by
    have := norm_sub_norm_le (Ψ (y + s • z)) (Ψ 0)
    nlinarith
  rw [pow_one]
  nlinarith [norm_nonneg (Ψ 0), norm_nonneg y, norm_nonneg z, abs_nonneg s, mul_nonneg hL (norm_nonneg y),
    mul_nonneg hL (abs_nonneg s), mul_nonneg (mul_nonneg hL (abs_nonneg s)) (norm_nonneg z),
    mul_nonneg (mul_nonneg hL (norm_nonneg y)) (norm_nonneg z), mul_nonneg (norm_nonneg (Ψ 0)) (norm_nonneg z)]

omit [MeasurableSpace F] [BorelSpace F] in
theorem integrable_lip {Ψ : V → F} {L : ℝ} (hL : 0 ≤ L) (hΨ : ∀ x y, ‖Ψ x - Ψ y‖ ≤ L * ‖x - y‖) :
    Integrable Ψ (stdGaussian V) := by
  simpa using integrable_lip_affine hL hΨ 0 1

/-- `w ↦ q(Ψ w - c)` is integrable for a Lipschitz `Ψ`. -/
theorem integrable_supportFn_lip {T : Set F} (hT : T.Nonempty) {ρ : ℝ} (hM : ∀ p ∈ T, ‖p‖ ≤ ρ) {Ψ : V → F}
    {L : ℝ} (hL : 0 ≤ L) (hΨ : ∀ x y, ‖Ψ x - Ψ y‖ ≤ L * ‖x - y‖) (c : F) :
    Integrable (fun w => supportFn T (Ψ w - c)) (stdGaussian V) := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans (hM _ hT.some_mem)
  have hc := (lipschitzWith_of_norm hL hΨ).continuous
  refine integrable_of_norm_le_poly ((continuous_supportFn hT hM).comp (hc.sub continuous_const)).aestronglyMeasurable
    (ρ * (‖Ψ 0‖ + ‖c‖ + L)) 1 fun z => ?_
  rw [Real.norm_eq_abs, pow_one]
  refine (abs_supportFn_le hT hM _).trans ?_
  have h1 := hΨ z 0
  rw [sub_zero] at h1
  have h2 : ‖Ψ z - c‖ ≤ ‖Ψ 0‖ + ‖c‖ + L * ‖z‖ := by
    have := norm_sub_norm_le (Ψ z) (Ψ 0)
    have := norm_sub_le (Ψ z) c
    linarith
  calc ρ * ‖Ψ z - c‖ ≤ ρ * (‖Ψ 0‖ + ‖c‖ + L * ‖z‖) := mul_le_mul_of_nonneg_left h2 hρ
    _ ≤ ρ * ((‖Ψ 0‖ + ‖c‖ + L) * (1 + ‖z‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ hρ
        nlinarith [norm_nonneg (Ψ 0), norm_nonneg c, norm_nonneg z, mul_nonneg hL (norm_nonneg z),
          mul_nonneg (norm_nonneg (Ψ 0)) (norm_nonneg z), mul_nonneg (norm_nonneg c) (norm_nonneg z)]
    _ = ρ * (‖Ψ 0‖ + ‖c‖ + L) * (1 + ‖z‖) := by ring

end Helpers

section QuarterCircle

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace F] [BorelSpace F] in
/-- Interpolation along a quarter circle for a map with a continuous derivative:
`Ψ u - Ψ v = ∫₀^{π/2} D(sin θ u + cos θ v)(cos θ u - sin θ v) dθ` (Maiti2026Power, `sub_eq_integral_quarterCircle`,
for maps into `F`). -/
theorem sub_eq_integral_quarterCircle_vec {Ψ : V → F} {D : V → V →L[ℝ] F} (hΨ : ∀ y, HasFDerivAt Ψ (D y) y)
    (hD : Continuous D) (u v : V) :
    Ψ u - Ψ v = ∫ θ in (0 : ℝ)..(π / 2), D (sin θ • u + cos θ • v) (cos θ • u - sin θ • v) := by
  have hd : ∀ θ, HasDerivAt (fun θ => Ψ (sin θ • u + cos θ • v))
      (D (sin θ • u + cos θ • v) (cos θ • u - sin θ • v)) θ := fun θ => by
    have hγ : HasDerivAt (fun θ => sin θ • u + cos θ • v) (cos θ • u + (-sin θ) • v) θ :=
      ((hasDerivAt_sin θ).smul_const u).add ((hasDerivAt_cos θ).smul_const v)
    have h := (hΨ (sin θ • u + cos θ • v)).comp_hasDerivAt θ hγ
    rw [neg_smul, ← sub_eq_add_neg] at h
    exact h
  have hc : Continuous fun θ : ℝ => D (sin θ • u + cos θ • v) (cos θ • u - sin θ • v) :=
    (hD.comp (by fun_prop)).clm_apply (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ) (hc.intervalIntegrable _ _)]
  simp

omit [FiniteDimensional ℝ V] in
/-- The law of `(sin θ w + cos θ w', cos θ w - sin θ w')` under `N(0, I) ⊗ N(0, I)` is `N(0, I) ⊗ N(0, I)`
(Maiti2026Power, `integral_comp_rotation_swap_prod`). -/
theorem integral_rotation_std [FiniteDimensional ℝ V] {Φ : V × V → ℝ} (hΦ : Continuous Φ) (θ : ℝ) :
    ∫ p, Φ (sin θ • p.1 + cos θ • p.2, cos θ • p.1 - sin θ • p.2) ∂((stdGaussian V).prod (stdGaussian V)) =
      ∫ p, Φ p ∂((stdGaussian V).prod (stdGaussian V)) := by
  set μ := stdGaussian V
  have h1 : (μ.prod μ).map Prod.swap = μ.prod μ := Measure.prod_swap
  have h2 := IsGaussian.map_rotation_eq_self_of_forall_strongDual_eq_zero (μ := μ)
    integral_strongDual_stdGaussian θ
  have e : (fun p : V × V => Φ (sin θ • p.1 + cos θ • p.2, cos θ • p.1 - sin θ • p.2)) =
      fun p => Φ (ContinuousLinearMap.rotation θ p.swap) := funext fun p => by
    rw [ContinuousLinearMap.rotation_apply]
    congr 1
    simp only [Prod.fst_swap, Prod.snd_swap, Prod.mk.injEq]
    exact ⟨add_comm _ _, by rw [neg_smul, sub_eq_add_neg, add_comm]⟩
  rw [e]
  calc ∫ p, Φ (ContinuousLinearMap.rotation θ p.swap) ∂(μ.prod μ)
      = ∫ q, Φ (ContinuousLinearMap.rotation θ q) ∂((μ.prod μ).map Prod.swap) :=
        (integral_map measurable_swap.aemeasurable
          (hΦ.comp (ContinuousLinearMap.rotation θ).continuous).aestronglyMeasurable).symm
    _ = ∫ q, Φ (ContinuousLinearMap.rotation θ q) ∂(μ.prod μ) := by rw [h1]
    _ = ∫ r, Φ r ∂((μ.prod μ).map (ContinuousLinearMap.rotation θ)) :=
        (integral_map (ContinuousLinearMap.rotation θ).continuous.measurable.aemeasurable
          hΦ.aestronglyMeasurable).symm
    _ = ∫ r, Φ r ∂(μ.prod μ) := by rw [h2]

end QuarterCircle

section Smooth

/-- Lemma D.5 of the paper, mean bound, for a map with a continuous derivative of norm at most `L`. -/
theorem integral_supportFn_sub_le_of_fderiv {Ψ : V → F} {D : V → V →L[ℝ] F} {L : ℝ}
    (hΨ : ∀ y, HasFDerivAt Ψ (D y) y) (hD : Continuous D) (hDL : ∀ y, ‖D y‖ ≤ L)
    {T : Set F} (hT : T.Nonempty) {ρ : ℝ} (hM : ∀ p ∈ T, ‖p‖ ≤ ρ) :
    ∫ w, supportFn T (Ψ w - ∫ w', Ψ w' ∂stdGaussian V) ∂stdGaussian V ≤
      π / 2 * (L * ∫ x, supportFn T x ∂stdGaussian F) := by
  set μ := stdGaussian V with hμ
  set q := supportFn T with hq_def
  set m := ∫ w', Ψ w' ∂μ with hm
  have hL : 0 ≤ L := (norm_nonneg _).trans (hDL 0)
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans (hM _ hT.some_mem)
  have hqc : Continuous q := continuous_supportFn hT hM
  have hqa : ∀ x, |q x| ≤ ρ * ‖x‖ := abs_supportFn_le hT hM
  have hπ : (0 : ℝ) < π / 2 := by positivity
  have hlip : ∀ x y, ‖Ψ x - Ψ y‖ ≤ L * ‖x - y‖ := fun x y =>
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun z _ => (hΨ z).hasFDerivWithinAt)
      (fun z _ => hDL z) convex_univ (mem_univ y) (mem_univ x)
  have hΨc : Continuous Ψ := (lipschitzWith_of_norm hL hlip).continuous
  have hnV : Integrable (fun w : V => ‖w‖) μ := by simpa using integrable_norm_pow_std (E := V) 1
  have hΨi : Integrable Ψ μ := integrable_lip hL hlip
  have hsum : Integrable (fun p : V × V => ‖p.1‖ + ‖p.2‖) (μ.prod μ) := by
    have := (hnV.mul_prod (integrable_const (1 : ℝ))).add ((integrable_const (1 : ℝ)).mul_prod hnV)
    exact this.congr (Filter.Eventually.of_forall fun p => by simp)
  -- step (a): symmetrisation
  have hP1 : Integrable (fun p : V × V => q (Ψ p.1 - Ψ p.2)) (μ.prod μ) := by
    refine (hsum.const_mul (ρ * L)).mono'
      (hqc.comp ((hΨc.comp continuous_fst).sub (hΨc.comp continuous_snd))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    refine (hqa _).trans ?_
    calc ρ * ‖Ψ p.1 - Ψ p.2‖ ≤ ρ * (L * ‖p.1 - p.2‖) := mul_le_mul_of_nonneg_left (hlip _ _) hρ
      _ ≤ ρ * (L * (‖p.1‖ + ‖p.2‖)) := by gcongr; exact norm_sub_le _ _
      _ = ρ * L * (‖p.1‖ + ‖p.2‖) := by ring
  have step1 : ∫ w, q (Ψ w - m) ∂μ ≤ ∫ p, q (Ψ p.1 - Ψ p.2) ∂(μ.prod μ) := by
    rw [integral_prod _ hP1]
    refine integral_mono (integrable_supportFn_lip hT hM hL hlip m) hP1.integral_prod_left fun w => ?_
    have hf : Integrable (fun w' => Ψ w - Ψ w') μ := (integrable_const _).sub hΨi
    have hqf : Integrable (fun w' => q (Ψ w - Ψ w')) μ := by
      refine ((integrable_const (ρ * L * ‖w‖)).add (hnV.const_mul (ρ * L))).mono'
        (hqc.comp (continuous_const.sub hΨc)).aestronglyMeasurable (Filter.Eventually.of_forall fun w' => ?_)
      rw [Real.norm_eq_abs]
      refine (hqa _).trans ?_
      calc ρ * ‖Ψ w - Ψ w'‖ ≤ ρ * (L * ‖w - w'‖) := mul_le_mul_of_nonneg_left (hlip _ _) hρ
        _ ≤ ρ * (L * (‖w‖ + ‖w'‖)) := by gcongr; exact norm_sub_le _ _
        _ = ρ * L * ‖w‖ + ρ * L * ‖w'‖ := by ring
    have h := supportFn_integral_le hT hM hf hqf
    rwa [integral_sub (integrable_const _) hΨi, integral_const, probReal_univ, one_smul] at h
  -- steps (b) and (c): the quarter circle
  set ν : Measure ℝ := volume.restrict (Ioc 0 (π / 2)) with hν
  set K : V × V → ℝ → ℝ := fun p θ => q (D (sin θ • p.1 + cos θ • p.2) (cos θ • p.1 - sin θ • p.2)) with hK
  have hK_cont : Continuous (Function.uncurry K) :=
    hqc.comp ((hD.comp (by fun_prop)).clm_apply (by fun_prop))
  have hKb : ∀ (p : V × V) θ, |K p θ| ≤ ρ * L * (‖p.1‖ + ‖p.2‖) := fun p θ => by
    refine (hqa _).trans ?_
    have h2 : ‖cos θ • p.1 - sin θ • p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := by
      calc ‖cos θ • p.1 - sin θ • p.2‖ ≤ ‖cos θ • p.1‖ + ‖sin θ • p.2‖ := norm_sub_le _ _
        _ = |cos θ| * ‖p.1‖ + |sin θ| * ‖p.2‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 1 * ‖p.1‖ + 1 * ‖p.2‖ := by
            gcongr
            exacts [abs_cos_le_one _, abs_sin_le_one _]
        _ = ‖p.1‖ + ‖p.2‖ := by ring
    calc ρ * ‖D (sin θ • p.1 + cos θ • p.2) (cos θ • p.1 - sin θ • p.2)‖
        ≤ ρ * (L * (‖p.1‖ + ‖p.2‖)) :=
          mul_le_mul_of_nonneg_left (((D _).le_opNorm _).trans (mul_le_mul (hDL _) h2 (norm_nonneg _) hL)) hρ
      _ = ρ * L * (‖p.1‖ + ‖p.2‖) := by ring
  have hK_int : Integrable (Function.uncurry K) ((μ.prod μ).prod ν) := by
    refine ((hsum.const_mul (ρ * L)).mul_prod (integrable_const (1 : ℝ))).mono' hK_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, mul_one]
    exact hKb z.1 z.2
  have step2 : ∀ p : V × V, q (Ψ p.1 - Ψ p.2) ≤ ∫ θ, K p θ ∂ν := fun p => by
    have hc : Continuous fun θ : ℝ => D (sin θ • p.1 + cos θ • p.2) (cos θ • p.1 - sin θ • p.2) :=
      (hD.comp (by fun_prop)).clm_apply (by fun_prop)
    rw [sub_eq_integral_quarterCircle_vec hΨ hD p.1 p.2, intervalIntegral.integral_of_le hπ.le]
    exact supportFn_integral_le hT hM (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((hqc.comp hc).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  -- step (d): Fubini and the rotation
  have step3 : ∫ p, q (Ψ p.1 - Ψ p.2) ∂(μ.prod μ) ≤ ∫ θ, ∫ p, K p θ ∂(μ.prod μ) ∂ν := by
    rw [← integral_integral_swap hK_int]
    exact integral_mono hP1 hK_int.integral_prod_left step2
  have hΦ : Continuous fun p : V × V => q (D p.1 p.2) :=
    hqc.comp ((hD.comp continuous_fst).clm_apply continuous_snd)
  have step4 : ∀ θ, ∫ p, K p θ ∂(μ.prod μ) = ∫ p, q (D p.1 p.2) ∂(μ.prod μ) := fun θ =>
    integral_rotation_std hΦ θ
  -- step (e): the Gaussian comparison
  have hD2 : Integrable (fun p : V × V => q (D p.1 p.2)) (μ.prod μ) := by
    refine (hsum.const_mul (ρ * L)).mono' hΦ.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    refine (hqa _).trans ?_
    calc ρ * ‖D p.1 p.2‖ ≤ ρ * (L * (‖p.1‖ + ‖p.2‖)) :=
          mul_le_mul_of_nonneg_left (((D _).le_opNorm _).trans
            (mul_le_mul (hDL _) (by linarith [norm_nonneg p.1]) (norm_nonneg _) hL)) hρ
      _ = ρ * L * (‖p.1‖ + ‖p.2‖) := by ring
  have step5 : ∫ p, q (D p.1 p.2) ∂(μ.prod μ) ≤ L * ∫ x, q x ∂stdGaussian F := by
    rw [integral_prod _ hD2]
    calc ∫ w, ∫ w', q (D w w') ∂μ ∂μ ≤ ∫ _w, L * ∫ x, q x ∂stdGaussian F ∂μ :=
          integral_mono hD2.integral_prod_left (integrable_const _) fun w =>
            integral_supportFn_clm_le hT hM (D w) hL (hDL w)
      _ = L * ∫ x, q x ∂stdGaussian F := by rw [integral_const, probReal_univ, one_smul]
  have hν_univ : ν.real univ = π / 2 := by
    rw [hν, measureReal_restrict_apply_univ, measureReal_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hπ.le]
  calc ∫ w, q (Ψ w - m) ∂μ ≤ ∫ p, q (Ψ p.1 - Ψ p.2) ∂(μ.prod μ) := step1
    _ ≤ ∫ θ, ∫ p, K p θ ∂(μ.prod μ) ∂ν := step3
    _ = ∫ _θ, ∫ p, q (D p.1 p.2) ∂(μ.prod μ) ∂ν := integral_congr_ae (Filter.Eventually.of_forall step4)
    _ = π / 2 * ∫ p, q (D p.1 p.2) ∂(μ.prod μ) := by rw [integral_const, hν_univ, smul_eq_mul]
    _ ≤ π / 2 * (L * ∫ x, q x ∂stdGaussian F) := mul_le_mul_of_nonneg_left step5 hπ.le

end Smooth

section Smoothing

/-- The Gaussian smoothing of a map into `F`: `Ψ_s(y) = E Ψ(y + s W)`. -/
noncomputable def smoothMap (Ψ : V → F) (s : ℝ) (y : V) : F := ∫ z, Ψ (y + s • z) ∂stdGaussian V

/-- The coordinate `x ↦ ⟪u, Ψ x⟫` of a map into `F`. -/
def coordFn (Ψ : V → F) (u : F) (x : V) : ℝ := ⟪u, Ψ x⟫

/-- The derivative of `smoothMap Ψ s` at `y`: `v ↦ Σ_i ⟪∇ f̂_i(y), v⟫ b_i` with `f̂_i` the smoothing of the
coordinate along the vector `b_i` of the standard orthonormal basis of `F`. -/
noncomputable def smoothDeriv (Ψ : V → F) (s : ℝ) (y : V) : V →L[ℝ] F :=
  ∑ i, (InnerProductSpace.toDual ℝ V (steinGrad (coordFn Ψ (stdOrthonormalBasis ℝ F i)) s y)).smulRight
    (stdOrthonormalBasis ℝ F i)

variable {Ψ : V → F} {L : ℝ}

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] in
theorem coordFn_lip (hΨ : ∀ x y, ‖Ψ x - Ψ y‖ ≤ L * ‖x - y‖) (u : F) (x y : V) :
    |coordFn Ψ u x - coordFn Ψ u y| ≤ L * ‖u‖ * ‖x - y‖ := by
  unfold coordFn
  rw [← inner_sub_right]
  calc |⟪u, Ψ x - Ψ y⟫| ≤ ‖u‖ * ‖Ψ x - Ψ y‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * (L * ‖x - y‖) := mul_le_mul_of_nonneg_left (hΨ x y) (norm_nonneg u)
    _ = L * ‖u‖ * ‖x - y‖ := by ring

omit [MeasurableSpace F] [BorelSpace F] in
theorem inner_smoothMap (hL : 0 ≤ L) (hΨ : ∀ x y, ‖Ψ x - Ψ y‖ ≤ L * ‖x - y‖) (s : ℝ) (u : F) (y : V) :
    ⟪u, smoothMap Ψ s y⟫ = smoothed (coordFn Ψ u) s y := by
  unfold smoothMap smoothed coordFn
  exact (integral_inner (integrable_lip_affine hL hΨ y s) u).symm

omit [MeasurableSpace F] [BorelSpace F] in
theorem smoothMap_eq_sum (hL : 0 ≤ L) (hΨ : ∀ x y, ‖Ψ x - Ψ y‖ ≤ L * ‖x - y‖) (s : ℝ) :
    smoothMap Ψ s = fun y => ∑ i, smoothed (coordFn Ψ (stdOrthonormalBasis ℝ F i)) s y • stdOrthonormalBasis ℝ F i :=
  funext fun y => by
    conv_lhs => rw [← (stdOrthonormalBasis ℝ F).sum_repr' (smoothMap Ψ s y)]
    simp only [inner_smoothMap hL hΨ]

omit [MeasurableSpace F] [BorelSpace F] in
theorem hasFDerivAt_smoothMap (hL : 0 ≤ L) (hΨ : ∀ x y, ‖Ψ x - Ψ y‖ ≤ L * ‖x - y‖) {s : ℝ} (hs : 0 < s)
    (y : V) : HasFDerivAt (smoothMap Ψ s) (smoothDeriv Ψ s y) y := by
  rw [smoothMap_eq_sum hL hΨ s]
  unfold smoothDeriv
  refine HasFDerivAt.fun_sum fun i _ => ?_
  have hg := hasGradientAt_smoothed (mul_nonneg hL (norm_nonneg (stdOrthonormalBasis ℝ F i)))
    (coordFn_lip hΨ (stdOrthonormalBasis ℝ F i)) hs y
  exact (hasGradientAt_iff_hasFDerivAt.1 hg).smul_const _

omit [MeasurableSpace F] [BorelSpace F] in
theorem norm_smoothMap_sub_le (hL : 0 ≤ L) (hΨ : ∀ x y, ‖Ψ x - Ψ y‖ ≤ L * ‖x - y‖) (s : ℝ) (x y : V) :
    ‖smoothMap Ψ s x - smoothMap Ψ s y‖ ≤ L * ‖x - y‖ := by
  unfold smoothMap
  rw [← integral_sub (integrable_lip_affine hL hΨ x s) (integrable_lip_affine hL hΨ y s)]
  refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun z => ?_)).trans_eq
    (by rw [probReal_univ, mul_one])
  have := hΨ (x + s • z) (y + s • z)
  rwa [add_sub_add_right_eq_sub] at this

omit [MeasurableSpace F] [BorelSpace F] in
theorem norm_smoothDeriv_le (hL : 0 ≤ L) (hΨ : ∀ x y, ‖Ψ x - Ψ y‖ ≤ L * ‖x - y‖) {s : ℝ} (hs : 0 < s) (y : V) :
    ‖smoothDeriv Ψ s y‖ ≤ L :=
  (hasFDerivAt_smoothMap hL hΨ hs y).le_of_lipschitz (lipschitzWith_of_norm hL (norm_smoothMap_sub_le hL hΨ s))

omit [MeasurableSpace F] [BorelSpace F] in
theorem continuous_smoothDeriv (hL : 0 ≤ L) (hΨ : ∀ x y, ‖Ψ x - Ψ y‖ ≤ L * ‖x - y‖) {s : ℝ} (hs : 0 < s) :
    Continuous (smoothDeriv Ψ s) := by
  unfold smoothDeriv
  refine continuous_finsetSum _ fun i _ => ?_
  have hlip := steinGrad_lip (mul_nonneg hL (norm_nonneg (stdOrthonormalBasis ℝ F i)))
    (coordFn_lip hΨ (stdOrthonormalBasis ℝ F i)) hs
  have hC : 0 ≤ √(2 / π) * (L * ‖stdOrthonormalBasis ℝ F i‖) / s := by positivity
  have hg := (lipschitzWith_of_norm hC hlip).continuous
  exact isBoundedBilinearMap_smulRight.continuous.comp
    (((InnerProductSpace.toDual ℝ V).continuous.comp hg).prodMk continuous_const)

omit [MeasurableSpace F] [BorelSpace F] in
theorem norm_smoothMap_sub_self_le (hL : 0 ≤ L) (hΨ : ∀ x y, ‖Ψ x - Ψ y‖ ≤ L * ‖x - y‖) {s : ℝ} (hs : 0 ≤ s)
    (y : V) : ‖smoothMap Ψ s y - Ψ y‖ ≤ L * s * √(Module.finrank ℝ V) := by
  have hnV : Integrable (fun w : V => ‖w‖) (stdGaussian V) := by simpa using integrable_norm_pow_std (E := V) 1
  have e : smoothMap Ψ s y - Ψ y = ∫ z, (Ψ (y + s • z) - Ψ y) ∂stdGaussian V := by
    rw [integral_sub (integrable_lip_affine hL hΨ y s) (integrable_const _), integral_const, probReal_univ,
      one_smul]
    rfl
  rw [e]
  calc ‖∫ z, (Ψ (y + s • z) - Ψ y) ∂stdGaussian V‖ ≤ ∫ z, L * s * ‖z‖ ∂stdGaussian V := by
        refine norm_integral_le_of_norm_le (hnV.const_mul _) (Filter.Eventually.of_forall fun z => ?_)
        have := hΨ (y + s • z) y
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs] at this
        linarith
    _ = L * s * ∫ z, ‖z‖ ∂stdGaussian V := integral_const_mul _ _
    _ ≤ L * s * √(Module.finrank ℝ V) := mul_le_mul_of_nonneg_left integral_norm_le_sqrt (by positivity)

end Smoothing

section Lip

/-- Lemma D.5 of the paper, item 1, first part: `E q(Ψ(W) - E Ψ(W)) ≤ (π/2) L E q(G)` for an `L`-Lipschitz `Ψ`. -/
theorem integral_supportFn_sub_le {Ψ : V → F} {L : ℝ} (hL : 0 ≤ L) (hΨ : ∀ x y, ‖Ψ x - Ψ y‖ ≤ L * ‖x - y‖)
    {T : Set F} (hT : T.Nonempty) {ρ : ℝ} (hM : ∀ p ∈ T, ‖p‖ ≤ ρ) :
    ∫ w, supportFn T (Ψ w - ∫ w', Ψ w' ∂stdGaussian V) ∂stdGaussian V ≤
      π / 2 * (L * ∫ x, supportFn T x ∂stdGaussian F) := by
  set μ := stdGaussian V
  set m := ∫ w', Ψ w' ∂μ
  set R := π / 2 * (L * ∫ x, supportFn T x ∂stdGaussian F)
  set c := 2 * ρ * (L * √(Module.finrank ℝ V))
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans (hM _ hT.some_mem)
  have hc : 0 ≤ c := by positivity
  have key : ∀ s, 0 < s → ∫ w, supportFn T (Ψ w - m) ∂μ ≤ R + s * c := fun s hs => by
    set ms := ∫ w', smoothMap Ψ s w' ∂μ
    have hlips := norm_smoothMap_sub_le hL hΨ s
    have hMP : ∫ w, supportFn T (smoothMap Ψ s w - ms) ∂μ ≤ R := integral_supportFn_sub_le_of_fderiv (hasFDerivAt_smoothMap hL hΨ hs)
      (continuous_smoothDeriv hL hΨ hs) (norm_smoothDeriv_le hL hΨ hs) hT hM
    have happ := norm_smoothMap_sub_self_le hL hΨ hs.le
    have hmean : ‖ms - m‖ ≤ L * s * √(Module.finrank ℝ V) := by
      rw [← integral_sub (integrable_lip hL hlips) (integrable_lip hL hΨ)]
      exact (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall happ)).trans_eq
        (by rw [probReal_univ, mul_one])
    have hpt : ∀ w, supportFn T (Ψ w - m) ≤ supportFn T (smoothMap Ψ s w - ms) + s * c := fun w => by
      have h1 := supportFn_lip hT hM (Ψ w - m) (smoothMap Ψ s w - ms)
      have h2 : ‖(Ψ w - m) - (smoothMap Ψ s w - ms)‖ ≤ 2 * (L * s * √(Module.finrank ℝ V)) := by
        rw [show (Ψ w - m) - (smoothMap Ψ s w - ms) = (ms - m) - (smoothMap Ψ s w - Ψ w) by abel]
        refine (norm_sub_le _ _).trans ?_
        linarith [happ w]
      have h3 : ρ * ‖(Ψ w - m) - (smoothMap Ψ s w - ms)‖ ≤ s * c := by
        calc ρ * ‖(Ψ w - m) - (smoothMap Ψ s w - ms)‖ ≤ ρ * (2 * (L * s * √(Module.finrank ℝ V))) :=
              mul_le_mul_of_nonneg_left h2 hρ
          _ = s * c := by ring
      linarith [(abs_le.1 h1).2]
    have hI1 := integrable_supportFn_lip hT hM hL hΨ m
    have hI2 := integrable_supportFn_lip hT hM hL hlips ms
    calc ∫ w, supportFn T (Ψ w - m) ∂μ ≤ ∫ w, (supportFn T (smoothMap Ψ s w - ms) + s * c) ∂μ :=
          integral_mono hI1 (hI2.add (integrable_const _)) hpt
      _ = ∫ w, supportFn T (smoothMap Ψ s w - ms) ∂μ + s * c := by
          rw [integral_add hI2 (integrable_const _), integral_const, probReal_univ, one_smul]
      _ ≤ R + s * c := by linarith [hMP]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := key (ε / (c + 1)) (by positivity)
  have h3 : ε / (c + 1) * c ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Gaussian concentration for a Lipschitz function on a finite-dimensional space (the sharp constant of
BcoDim.Vendor.AdversarialBco, transported through `coordIso`). -/
theorem measureReal_ge_le_of_lip {f : V → ℝ} {K : ℝ} (hK : 0 ≤ K) (hf : ∀ x y, |f x - f y| ≤ K * ‖x - y‖)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (stdGaussian V).real {w | ε ≤ f w - ∫ w', f w' ∂stdGaussian V} ≤ Real.exp (-ε ^ 2 / (2 * K ^ 2)) := by
  set Tr := coordIso (E := V)
  set Ft : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) → ℝ := fun z => f (Tr.symm z) with hFt
  have hlipt : ∀ x y, |Ft x - Ft y| ≤ K * ‖x - y‖ := fun x y => by
    have := hf (Tr.symm x) (Tr.symm y)
    rwa [← map_sub, LinearIsometryEquiv.norm_map] at this
  have hLip : LipschitzWith ⟨K, hK⟩ Ft := lipschitzWith_of_lip hK hlipt
  have hcomp : ∀ x, Ft (Tr x) = f x := fun x => by simp [hFt]
  have hint : ∫ z, Ft z ∂stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) = ∫ x, f x ∂stdGaussian V := by
    rw [← integral_isom Tr Ft]; simp only [hcomp]
  have hsub := BcoDim.Vendor.AdversarialBco.Poly.GConc.hasSubgaussianMGF_sub_integral_of_lipschitz_sharp hLip
  have htail := hsub.measure_ge_le hε
  have hS : MeasurableSet {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) |
      ε ≤ Ft z - ∫ y, Ft y ∂stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))} :=
    measurableSet_le measurable_const (hLip.continuous.measurable.sub measurable_const)
  have hpre : {w | ε ≤ f w - ∫ w', f w' ∂stdGaussian V} = Tr ⁻¹' {z | ε ≤ Ft z -
      ∫ y, Ft y ∂stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))} := by
    ext w
    simp only [Set.mem_ofPred_eq, mem_preimage, hcomp, hint]
  rw [hpre, (measurePreserving_isom Tr).measureReal_preimage hS.nullMeasurableSet]
  refine htail.trans_eq ?_
  congr 2

/-- Lemma D.5 of the paper, item 1, second part: the tail of `q(Ψ(W) - E Ψ(W))` above `(π/2) L E q(G)`. -/
theorem measureReal_supportFn_ge_le {Ψ : V → F} {L : ℝ} (hL : 0 ≤ L) (hΨ : ∀ x y, ‖Ψ x - Ψ y‖ ≤ L * ‖x - y‖)
    {T : Set F} (hT : T.Nonempty) {ρ : ℝ} (hM : ∀ p ∈ T, ‖p‖ ≤ ρ) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian V).real {w | π / 2 * (L * ∫ x, supportFn T x ∂stdGaussian F) + t ≤
      supportFn T (Ψ w - ∫ w', Ψ w' ∂stdGaussian V)} ≤ Real.exp (-t ^ 2 / (2 * (ρ * L) ^ 2)) := by
  set μ := stdGaussian V
  set m := ∫ w', Ψ w' ∂μ
  set R := π / 2 * (L * ∫ x, supportFn T x ∂stdGaussian F)
  set f : V → ℝ := fun w => supportFn T (Ψ w - m) with hf
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans (hM _ hT.some_mem)
  have hflip : ∀ x y, |f x - f y| ≤ ρ * L * ‖x - y‖ := fun x y => by
    refine (supportFn_lip hT hM _ _).trans ?_
    rw [sub_sub_sub_cancel_right, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hΨ x y) hρ
  have hmean : ∫ w, f w ∂μ ≤ R := integral_supportFn_sub_le hL hΨ hT hM
  set ε := R + t - ∫ w, f w ∂μ
  have hεt : t ≤ ε := by linarith
  have hsub : {w | R + t ≤ f w} ⊆ {w | ε ≤ f w - ∫ w', f w' ∂μ} := fun w hw => by
    simp only [Set.mem_ofPred_eq] at hw ⊢
    linarith
  calc μ.real {w | R + t ≤ f w} ≤ μ.real {w | ε ≤ f w - ∫ w', f w' ∂μ} := measureReal_mono hsub
    _ ≤ Real.exp (-ε ^ 2 / (2 * (ρ * L) ^ 2)) :=
        measureReal_ge_le_of_lip (mul_nonneg hρ hL) hflip (ht.trans hεt)
    _ ≤ Real.exp (-t ^ 2 / (2 * (ρ * L) ^ 2)) := by
        refine Real.exp_le_exp.2 ?_
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ht hεt 2) (by positivity)

end Lip

section Symm

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem norm_le_of_mem_symm {K : Set F} {ρ : ℝ} (hM : ∀ p ∈ K, ‖p‖ ≤ ρ) : ∀ p ∈ K ∪ -K, ‖p‖ ≤ ρ := by
  rintro p (hp | hp)
  · exact hM p hp
  · rw [← norm_neg]; exact hM _ (Set.mem_neg.1 hp)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- On `K`, `|⟪p, ξ⟫|` is at most the support function of the symmetric hull `K ∪ -K`. -/
theorem abs_inner_le_supportFn_symm {K : Set F} {ρ : ℝ} (hM : ∀ p ∈ K, ‖p‖ ≤ ρ) {p : F} (hp : p ∈ K) (ξ : F) :
    |⟪p, ξ⟫| ≤ supportFn (K ∪ -K) ξ := by
  have hM' := norm_le_of_mem_symm hM
  rw [abs_le]
  constructor
  · have h := le_supportFn hM' (Or.inr (Set.mem_neg.2 (by rwa [neg_neg])) : -p ∈ K ∪ -K) ξ
    rw [inner_neg_left] at h
    linarith
  · exact le_supportFn hM' (Or.inl hp) ξ

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem supportFn_symm_le {K : Set F} (hK0 : (0 : F) ∈ K) {ρ : ℝ} (hM : ∀ p ∈ K, ‖p‖ ≤ ρ) (ξ : F) :
    supportFn (K ∪ -K) ξ ≤ supportFn K ξ + supportFn K (-ξ) := by
  have h0 : ∀ ζ, 0 ≤ supportFn K ζ := fun ζ => by
    have := le_supportFn hM hK0 ζ
    rwa [inner_zero_left] at this
  have : Nonempty (K ∪ -K : Set F) := ⟨⟨0, Or.inl hK0⟩⟩
  refine ciSup_le fun p => ?_
  rcases p.2 with hp | hp
  · linarith [le_supportFn hM hp ξ, h0 (-ξ)]
  · have h := le_supportFn hM (Set.mem_neg.1 hp) (-ξ)
    rw [inner_neg_left, inner_neg_right, neg_neg] at h
    linarith [h0 ξ]

/-- `E supportFn (K ∪ -K) G ≤ 2 w(K)` for a bounded `K ∋ 0`. -/
theorem integral_supportFn_symm_le {K : Set F} (hK0 : (0 : F) ∈ K) {ρ : ℝ} (hM : ∀ p ∈ K, ‖p‖ ≤ ρ) :
    ∫ ξ, supportFn (K ∪ -K) ξ ∂stdGaussian F ≤ 2 * gaussianWidth K (stdGaussian F) := by
  have hK : K.Nonempty := ⟨0, hK0⟩
  have hKs : (K ∪ -K).Nonempty := ⟨0, Or.inl hK0⟩
  have hM' := norm_le_of_mem_symm hM
  have hnF : Integrable (fun ξ : F => ‖ξ‖) (stdGaussian F) := by simpa using integrable_norm_pow_std (E := F) 1
  have hI : ∀ {S : Set F}, S.Nonempty → (∀ p ∈ S, ‖p‖ ≤ ρ) → ∀ g : F → F, Continuous g → (∀ ξ, ‖g ξ‖ = ‖ξ‖) →
      Integrable (fun ξ => supportFn S (g ξ)) (stdGaussian F) := fun hS hMS g hg hgn =>
    (hnF.const_mul ρ).mono' ((continuous_supportFn hS hMS).comp hg).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs, ← hgn ξ]; exact abs_supportFn_le hS hMS _)
  have h1 : Integrable (fun ξ => supportFn (K ∪ -K) ξ) (stdGaussian F) := hI hKs hM' id continuous_id fun _ => rfl
  have h2 : Integrable (fun ξ => supportFn K ξ) (stdGaussian F) := hI hK hM id continuous_id fun _ => rfl
  have h3 : Integrable (fun ξ => supportFn K (-ξ)) (stdGaussian F) :=
    hI hK hM (fun ξ => -ξ) continuous_neg fun ξ => norm_neg ξ
  calc ∫ ξ, supportFn (K ∪ -K) ξ ∂stdGaussian F
      ≤ ∫ ξ, (supportFn K ξ + supportFn K (-ξ)) ∂stdGaussian F :=
        integral_mono h1 (h2.add h3) (supportFn_symm_le hK0 hM)
    _ = 2 * gaussianWidth K (stdGaussian F) := by
        rw [integral_add h2 h3, integral_neg_eq (supportFn K), gaussianWidth]
        ring

end Symm

end BcoDim.Stage
