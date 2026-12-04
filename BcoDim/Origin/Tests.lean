/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Origin.PairEst
public import BcoDim.Lib.Probability.Median.MeanPi
public import BcoDim.Lib.Probability.Median.ProductPi
public import BcoDim.Lib.Probability.Median.Median
public import BcoDim.Origin.Est

/-!
# The value test and the gradient test of the origin as schedules of Gaussian pairs

At an input `p` the tests read the loss in the frame `fr (ix p)` around the candidate `cx p`.

* The value test (`valTest`): `J N_v` pairs at `cx p + W/2` and `W'/2`, numbered `(g, k)` by
  `finProdFinEquiv`; its statistic is the median of the `J` group means of the differences (`valStat`). Off
  `e^{-J/8}` it is within `2 (v/N_v)^{1/2}` of `M(cx p) - M(0)`, `M = F_{1/2}`, for `v ≥ 2 + Λ²/2`
  (`MedianOfMeansPiSpec` with the moments of `valDiff_moments`; `olawN_valTest_dev_le`).
* The gradient test (`gradTest`, the product test): `2 J N_g` pairs at `cx p + W/2` and `cx p + W'/2`, numbered
  `(g, a, k)`; its statistic is the median of the `J` inner products of the two means of `N_g` estimates of the
  two-point estimate (`gradStat`). Off `e^{-J/8}` it is within `2 (2 (c/N_g) ‖∇M‖² + (c/N_g)(n c/N_g))^{1/2}` of
  `‖∇M(cx p)‖²` (`ProductTestPiSpec`; `olawN_gradTest_dev_le`).

Their bills are those of their pairs (`ecostN_valTest_le`, `ecostN_gradTest_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count BcoDim.Stage

namespace BcoDim.Origin

variable {X κ ι E : Type} [MeasurableSpace X] [Inhabited X] [MeasurableSpace κ] [MeasurableSpace ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem measurable_valDiff {ψ : E → ℝ} (hψ : Measurable ψ) (o : E) : Measurable (valDiff ψ o) := by
  unfold valDiff
  exact ((hψ.comp (measurable_const.add ((measurable_fst.comp measurable_fst).const_smul _))).add
    (measurable_fst.comp measurable_snd)).sub ((hψ.comp ((measurable_snd.comp measurable_fst).const_smul _)).add
    (measurable_snd.comp measurable_snd))

/-- A lower bound of a Lipschitz function bounds its smoothing. -/
theorem le_smoothed_of_le {ψ : E → ℝ} {L a : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y, |ψ x - ψ y| ≤ L * ‖x - y‖)
    (hlow : ∀ y, a ≤ ψ y) (s : ℝ) (x : E) : a ≤ smoothed ψ s x := by
  have h := integral_mono (integrable_const a) (integrable_comp_affine hL hlip x s) fun w => hlow (x + s • w)
  rwa [integral_const, probReal_univ, one_smul] at h

/-! ### The value test -/

/-- The value test's statistic: the median of the `J` group means of the differences of the pairs. -/
noncomputable def valStat (J Nv : ℕ) (u : Fin (J * Nv) → (E × E) × (ℝ × ℝ)) : ℝ :=
  med fun g : Fin J => (∑ k : Fin Nv, diffObs (u (finProdFinEquiv (g, k)))) / Nv

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_valStat (J Nv : ℕ) : Measurable (valStat (E := E) J Nv) :=
  (measurable_med J).comp (measurable_pi_iff.2 fun _ =>
    (Finset.measurable_sum _ fun _ _ => measurable_diffObs.comp (measurable_pi_apply _)).div_const _)

/-- The value test: `J N_v` pairs at `cx p + W/2` and `W'/2` in the frame `fr (ix p)`, output `valStat`. -/
noncomputable def valTest (J Nv : ℕ) {fr : ι → E → X} (hfr : Measurable fun p : ι × E => fr p.1 p.2)
    {ix : κ → ι} (hix : Measurable ix) {cx : κ → E} (hcx : Measurable cx) : Machine X κ ℝ :=
  pairRead (fun _ : Fin (J * Nv) => (stdGaussian E).prod (stdGaussian E))
    (measurable_gaussQ (x₁ := fun _ : κ => (0 : E)) hfr hix hcx measurable_const (1 / 2))
    (G := fun _ u => valStat J Nv u)
    ((measurable_valStat J Nv).comp measurable_snd)

theorem valTest_bound (J Nv : ℕ) {fr : ι → E → X} (hfr : Measurable fun p : ι × E => fr p.1 p.2)
    {ix : κ → ι} (hix : Measurable ix) {cx : κ → E} (hcx : Measurable cx) :
    (valTest J Nv hfr hix hcx).bound = 2 * (J * Nv) := by
  rw [valTest, pairRead_bound]

/-- The value test's deviation: off `e^{-J/8}`, the statistic is within `2 (v/N_v)^{1/2}` of `M(cx p) - M(0)`. -/
theorem olawN_valTest_dev_le (J Nv : ℕ) (hNv : 0 < Nv) {fr : ι → E → X}
    (hfr : Measurable fun p : ι × E => fr p.1 p.2) {ix : κ → ι} (hix : Measurable ix) {cx : κ → E}
    (hcx : Measurable cx) {L v : ℝ} (hL : 0 ≤ L) (hv : 2 + L ^ 2 / 2 ≤ v) {φ : X → ℝ} (hφ : Measurable φ)
    {N : NoiseSeq} (hN : N ∈ noiseN3) (p : κ) (hlip : ∀ x y, |φ (fr (ix p) x) - φ (fr (ix p) y)| ≤ L * ‖x - y‖) :
    (valTest J Nv hfr hix hcx).olawN N φ p {s | 2 * Real.sqrt (v / Nv) <
        |s - (smoothed (fun y => φ (fr (ix p) y)) (1 / 2) (cx p) - smoothed (fun y => φ (fr (ix p) y)) (1 / 2) 0)|} ≤
      ENNReal.ofReal (Real.exp (-(J : ℝ) / 8)) := by
  set ψ : E → ℝ := fun y => φ (fr (ix p) y) with hψ_def
  have hψm : Measurable ψ := hφ.comp (hfr.comp (measurable_const.prodMk measurable_id))
  set Ξ := (E × E) × (ℝ × ℝ)
  set μ : Fin (J * Nv) → Measure Ξ := fun k =>
    ((stdGaussian E).prod (stdGaussian E)).prod ((N (2 * k) : Measure ℝ).prod (N (2 * k + 1) : Measure ℝ))
    with hμ_def
  set e : Fin J × Fin Nv ≃ Fin (J * Nv) := finProdFinEquiv
  have hσ : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin (J * Nv) => Ξ) e).symm (Measure.pi μ)
      (Measure.pi fun q => μ (e q)) :=
    (measurePreserving_piCongrLeft μ e).symm _
  set f : Ξ → ℝ := valDiff ψ (cx p)
  have hfm : Measurable f := measurable_valDiff hψm _
  set Ψ : (Fin J × Fin Nv → Ξ) → ℝ := fun ω => med fun g => (∑ k, f (ω (g, k))) / Nv
  have hΨ : Measurable Ψ :=
    (measurable_med J).comp (measurable_pi_iff.2 fun _ =>
      (Finset.measurable_sum _ fun _ _ => hfm.comp (measurable_pi_apply _)).div_const _)
  have hlaw : (valTest J Nv hfr hix hcx).olawN N φ p = (Measure.pi fun q => μ (e q)).map Ψ := by
    rw [valTest, olawN_pairRead _ _ _ N hφ p, ← hσ.map_eq, Measure.map_map hΨ (MeasurableEquiv.measurable _)]
    congr 1
    funext u
    simp only [Function.comp, Ψ, f, ψ, valStat, diffObs_pairNoisy]
    rfl
  set a := smoothed ψ (1 / 2) (cx p) - smoothed ψ (1 / 2) 0
  set S := {s : ℝ | 2 * Real.sqrt (v / Nv) < |s - a|}
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))).measurableSet
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hmom : ∀ q : Fin J × Fin Nv, MemLp f 2 (μ (e q)) ∧ ∫ x, f x ∂(μ (e q)) = a ∧
      variance f (μ (e q)) ≤ v := fun q => by
    obtain ⟨h1, h2, h3⟩ := valDiff_moments_N3 hL hlip (hN (2 * e q)) (hN (2 * e q + 1)) (cx p)
    exact ⟨h1, h2, h3.trans hv⟩
  have hC := measureReal_med_mean_pi_dev_gt_le_exp Ξ J Nv (fun q => μ (e q)) f a v hNv hv0 hfm
    (fun q => (hmom q).1) (fun q => (hmom q).2.1) (fun q => (hmom q).2.2)
  rw [hlaw, Measure.map_apply hΨ hS, ← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hC

/-- The value test's mean bill: `J N_v` pairs, a play at the candidate's level and one at the origin's. -/
theorem ecostN_valTest_le (J Nv : ℕ) {fr : ι → E → X} (hfr : Measurable fun p : ι × E => fr p.1 p.2)
    {ix : κ → ι} (hix : Measurable ix) {cx : κ → E} (hcx : Measurable cx) {L G fstar : ℝ} (hL : 0 ≤ L)
    (hG : 0 ≤ G) (N : NoiseSeq) (φ : X → ℝ) {b : X → ℝ≥0∞} (hb : Measurable b) (p : κ)
    (hlip : ∀ x y, |φ (fr (ix p) x) - φ (fr (ix p) y)| ≤ L * ‖x - y‖) (hlow : ∀ y, fstar ≤ φ (fr (ix p) y))
    (hbill : ∀ y, b (fr (ix p) y) ≤ ENNReal.ofReal (G * (φ (fr (ix p) y) - fstar))) :
    (valTest J Nv hfr hix hcx).ecostN N φ b p ≤
      ENNReal.ofReal (J * Nv * (G * (smoothed (fun y => φ (fr (ix p) y)) (1 / 2) (cx p) - fstar))) +
        ENNReal.ofReal (J * Nv * (G * (smoothed (fun y => φ (fr (ix p) y)) (1 / 2) 0 - fstar))) := by
  set A₀ := ENNReal.ofReal (G * (smoothed (fun y => φ (fr (ix p) y)) (1 / 2) (cx p) - fstar))
  set A₁ := ENNReal.ofReal (G * (smoothed (fun y => φ (fr (ix p) y)) (1 / 2) 0 - fstar))
  have h := lintegral_bill_pair_le (s := 1 / 2) (x₀ := cx) (x₁ := fun _ => 0) hL hG hb hfr p hlip hlow hbill
  rw [valTest, ecostN_pairRead _ _ _ N φ hb p]
  calc ∑ _k : Fin (J * Nv), ∫⁻ ξ, (b (gaussQ fr ix cx (fun _ => 0) (1 / 2) 0 (p, ξ)) +
          b (gaussQ fr ix cx (fun _ => 0) (1 / 2) 1 (p, ξ))) ∂((stdGaussian E).prod (stdGaussian E))
      ≤ ∑ _k : Fin (J * Nv), (A₀ + A₁) := Finset.sum_le_sum fun _ _ => h
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
      congr 1 <;> rw [ENNReal.ofReal_mul (by positivity),
        show (J : ℝ) * Nv = ((J * Nv : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]

/-! ### The gradient test -/

/-- The numbering `(g, a, k) ↦ g (2 N_g) + a N_g + k` of the gradient test's pairs. -/
def gradIdx (J Ng : ℕ) : Fin J × Fin 2 × Fin Ng ≃ Fin (J * (2 * Ng)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

/-- The gradient test's statistic: the median of the `J` inner products of the two means of `N_g` estimates. -/
noncomputable def gradStat (J Ng : ℕ) (u : Fin (J * (2 * Ng)) → (E × E) × (ℝ × ℝ)) : ℝ :=
  med fun g : Fin J => ⟪(Ng : ℝ)⁻¹ • ∑ k : Fin Ng, estObs (1 / 2) (u (gradIdx J Ng (g, 0, k))),
    (Ng : ℝ)⁻¹ • ∑ k : Fin Ng, estObs (1 / 2) (u (gradIdx J Ng (g, 1, k)))⟫

theorem measurable_gradStat (J Ng : ℕ) : Measurable (gradStat (E := E) J Ng) := by
  refine (measurable_med J).comp (measurable_pi_iff.2 fun g => ?_)
  exact Measurable.inner ((Finset.measurable_sum _ fun _ _ =>
      (measurable_estObs _).comp (measurable_pi_apply _)).const_smul _)
    ((Finset.measurable_sum _ fun _ _ => (measurable_estObs _).comp (measurable_pi_apply _)).const_smul _)

/-- The gradient test: `2 J N_g` pairs at `cx p + W/2` and `cx p + W'/2` in the frame `fr (ix p)`, output
`gradStat`. -/
noncomputable def gradTest (J Ng : ℕ) {fr : ι → E → X} (hfr : Measurable fun p : ι × E => fr p.1 p.2)
    {ix : κ → ι} (hix : Measurable ix) {cx : κ → E} (hcx : Measurable cx) : Machine X κ ℝ :=
  pairRead (fun _ : Fin (J * (2 * Ng)) => (stdGaussian E).prod (stdGaussian E))
    (measurable_gaussQ hfr hix hcx hcx (1 / 2)) (G := fun _ u => gradStat J Ng u)
    ((measurable_gradStat J Ng).comp measurable_snd)

theorem gradTest_bound (J Ng : ℕ) {fr : ι → E → X} (hfr : Measurable fun p : ι × E => fr p.1 p.2)
    {ix : κ → ι} (hix : Measurable ix) {cx : κ → E} (hcx : Measurable cx) :
    (gradTest J Ng hfr hix hcx).bound = 2 * (J * (2 * Ng)) := by
  rw [gradTest, pairRead_bound]

/-- The gradient test's deviation: off `e^{-J/8}`, the statistic is within
`2 (2 (c/N_g) ‖∇M‖² + (c/N_g)(n c/N_g))^{1/2}` of `‖∇M(cx p)‖²`. -/
theorem olawN_gradTest_dev_le (J Ng n : ℕ) (hNg : 0 < Ng) (hn : Module.finrank ℝ E = n) (hn1 : 1 ≤ n)
    {fr : ι → E → X} (hfr : Measurable fun p : ι × E => fr p.1 p.2) {ix : κ → ι} (hix : Measurable ix)
    {cx : κ → E} (hcx : Measurable cx) {L c : ℝ} (hL : 0 ≤ L)
    (hc : (2 + 10 * (1 / 2 : ℝ) ^ 2 * L ^ 2) / (1 / 2) ^ 2 ≤ c) {φ : X → ℝ} (hφ : Measurable φ)
    {N : NoiseSeq} (hN : N ∈ noiseN3) (p : κ) (hlip : ∀ x y, |φ (fr (ix p) x) - φ (fr (ix p) y)| ≤ L * ‖x - y‖) :
    (gradTest J Ng hfr hix hcx).olawN N φ p {s | 2 * Real.sqrt (2 * (c / Ng) *
          ‖steinGrad (fun y => φ (fr (ix p) y)) (1 / 2) (cx p)‖ ^ 2 + c / Ng * (n * c / Ng)) <
        |s - ‖steinGrad (fun y => φ (fr (ix p) y)) (1 / 2) (cx p)‖ ^ 2|} ≤
      ENNReal.ofReal (Real.exp (-(J : ℝ) / 8)) := by
  set ψ : E → ℝ := fun y => φ (fr (ix p) y) with hψ_def
  have hψm : Measurable ψ := hφ.comp (hfr.comp (measurable_const.prodMk measurable_id))
  set Ξ := (E × E) × (ℝ × ℝ)
  set μ : Fin (J * (2 * Ng)) → Measure Ξ := fun k =>
    ((stdGaussian E).prod (stdGaussian E)).prod ((N (2 * k) : Measure ℝ).prod (N (2 * k + 1) : Measure ℝ))
    with hμ_def
  set e := gradIdx J Ng
  have hσ : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin (J * (2 * Ng)) => Ξ) e).symm
      (Measure.pi μ) (Measure.pi fun q => μ (e q)) :=
    (measurePreserving_piCongrLeft μ e).symm _
  set f : Ξ → E := estVal ψ (1 / 2) (cx p)
  have hfm : Measurable f := measurable_estVal hψm _ _
  set g := steinGrad ψ (1 / 2) (cx p)
  set Ψ : (Fin J × Fin 2 × Fin Ng → Ξ) → ℝ := fun ω =>
    med fun j => ⟪(Ng : ℝ)⁻¹ • ∑ k, f (ω (j, 0, k)), (Ng : ℝ)⁻¹ • ∑ k, f (ω (j, 1, k))⟫
  have hΨ : Measurable Ψ := by
    refine (measurable_med J).comp (measurable_pi_iff.2 fun j => ?_)
    exact Measurable.inner ((Finset.measurable_sum _ fun _ _ => hfm.comp (measurable_pi_apply _)).const_smul _)
      ((Finset.measurable_sum _ fun _ _ => hfm.comp (measurable_pi_apply _)).const_smul _)
  have hlaw : (gradTest J Ng hfr hix hcx).olawN N φ p = (Measure.pi fun q => μ (e q)).map Ψ := by
    rw [gradTest, olawN_pairRead _ _ _ N hφ p, ← hσ.map_eq, Measure.map_map hΨ (MeasurableEquiv.measurable _)]
    congr 1
  set S := {s : ℝ | 2 * Real.sqrt (2 * (c / Ng) * ‖g‖ ^ 2 + c / Ng * (n * c / Ng)) < |s - ‖g‖ ^ 2|}
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))).measurableSet
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hmom : ∀ q : Fin J × Fin 2 × Fin Ng, MemLp f 2 (μ (e q)) ∧ ∫ x, f x ∂(μ (e q)) = g ∧
      ∀ u : E, ∫ x, ⟪u, f x - g⟫ ^ 2 ∂(μ (e q)) ≤ c * ‖u‖ ^ 2 := fun q => by
    obtain ⟨h1, h2, h3⟩ := estVal_moments hL (by norm_num : (0 : ℝ) < 1 / 2) hlip (hN (2 * e q))
      (hN (2 * e q + 1)) (cx p)
    exact ⟨h1, h2, fun u => (h3 u).trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))⟩
  have hC := measureReal_med_inner_mean_pi_dev_gt_le_exp Ξ E J Ng n (fun q => μ (e q)) f g c hNg hc0 hn hn1 hfm
    (fun q => (hmom q).1) (fun q => (hmom q).2.1) (fun q => (hmom q).2.2)
  rw [hlaw, Measure.map_apply hΨ hS, ← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hC

/-- The gradient test's mean bill: `2 J N_g` pairs, two plays each at the candidate's level. -/
theorem ecostN_gradTest_le (J Ng : ℕ) {fr : ι → E → X} (hfr : Measurable fun p : ι × E => fr p.1 p.2)
    {ix : κ → ι} (hix : Measurable ix) {cx : κ → E} (hcx : Measurable cx) {L G fstar : ℝ} (hL : 0 ≤ L)
    (hG : 0 ≤ G) (N : NoiseSeq) (φ : X → ℝ) {b : X → ℝ≥0∞} (hb : Measurable b) (p : κ)
    (hlip : ∀ x y, |φ (fr (ix p) x) - φ (fr (ix p) y)| ≤ L * ‖x - y‖) (hlow : ∀ y, fstar ≤ φ (fr (ix p) y))
    (hbill : ∀ y, b (fr (ix p) y) ≤ ENNReal.ofReal (G * (φ (fr (ix p) y) - fstar))) :
    (gradTest J Ng hfr hix hcx).ecostN N φ b p ≤
      ENNReal.ofReal (4 * J * Ng * (G * (smoothed (fun y => φ (fr (ix p) y)) (1 / 2) (cx p) - fstar))) := by
  set A := ENNReal.ofReal (G * (smoothed (fun y => φ (fr (ix p) y)) (1 / 2) (cx p) - fstar))
  have h := lintegral_bill_pair_le (s := 1 / 2) (x₀ := cx) (x₁ := cx) hL hG hb hfr p hlip hlow hbill
  rw [gradTest, ecostN_pairRead _ _ _ N φ hb p]
  calc ∑ _k : Fin (J * (2 * Ng)), ∫⁻ ξ, (b (gaussQ fr ix cx cx (1 / 2) 0 (p, ξ)) +
          b (gaussQ fr ix cx cx (1 / 2) 1 (p, ξ))) ∂((stdGaussian E).prod (stdGaussian E))
      ≤ ∑ _k : Fin (J * (2 * Ng)), (A + A) := Finset.sum_le_sum fun _ _ => h
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        show (4 : ℝ) * J * Ng = ((4 * J * Ng : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
      push_cast
      ring

end BcoDim.Origin
