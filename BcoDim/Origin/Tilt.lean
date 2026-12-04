/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Origin.PairEst
public import BcoDim.Origin.Spec.Tilt
public import BcoDim.Lib.Probability.Median.MeanPi
public import BcoDim.Lib.Probability.Median.Median
public import BcoDim.Origin.Est

/-!
# The tilt of a stage (Lemma F.11 of the paper): proof of `TiltSpecN`

The tilt is a schedule of `J_t N_t` Gaussian pairs at the origin `oo i` and the scale `1/2` (`tilt`): pair `(g, k)`
(group `g`, estimate `k`, numbered by `finProdFinEquiv`) gives an estimate `γ_{g,k}` of Lemma F.2 of the paper, and the
output is `∑_j med_g (N_t⁻¹ ∑_k ⟪v j, γ_{g,k}⟫) v j` (`tiltOut`). Under a noise of class N3 the pairs are independent
with the laws `estLaw E (N (2k)) (N (2k + 1))` (`olawN_pairRead`), so after the reindexing by `Fin J_t × Fin N_t` the
output is the vector of coordinate medians of `CoordMedianPiSpec` (`measureReal_coord_med_pi_dev_gt_le`), with the
directional moments `(2 + 10 s² Λ²)/s² = 8 + 10 Λ² ≤ c₀` of Lemma F.2 of the paper at `s = 1/2` (`olawN_tilt_dev_le`).
Each pair plays two points of mean bill `G (M(oo i) - f⋆)` (`ecostN_tilt_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count BcoDim.Stage

namespace BcoDim.Origin

variable {X ι E : Type} [MeasurableSpace X] [Inhabited X] [MeasurableSpace ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The tilt's output from its `J_t N_t` pairs `u (g, k)`: along each direction `v j`, the median of the `J_t` group
means of `⟪v j, γ⟫` over the estimates `γ` of Lemma F.2 of the paper. -/
noncomputable def tiltOut (Jt Nt : ℕ) {m : ℕ} (v : Fin m → E) (u : Fin (Jt * Nt) → (E × E) × (ℝ × ℝ)) : E :=
  ∑ j, med (fun g : Fin Jt => (∑ k : Fin Nt, ⟪v j, estObs (1 / 2) (u (finProdFinEquiv (g, k)))⟫) / Nt) • v j

theorem measurable_tiltOut (Jt Nt : ℕ) {m : ℕ} {v : ι → Fin m → E} (hv : Measurable v) :
    Measurable fun p : ι × (Fin (Jt * Nt) → (E × E) × (ℝ × ℝ)) => tiltOut Jt Nt (v p.1) p.2 := by
  unfold tiltOut
  refine Finset.measurable_sum _ fun j _ => ?_
  have hvj : Measurable fun p : ι × (Fin (Jt * Nt) → (E × E) × (ℝ × ℝ)) => v p.1 j :=
    (measurable_pi_apply j).comp (hv.comp measurable_fst)
  refine Measurable.smul ((measurable_med Jt).comp (measurable_pi_iff.2 fun g => ?_)) hvj
  exact (Finset.measurable_sum _ fun k _ => hvj.inner ((measurable_estObs _).comp
    ((measurable_pi_apply _).comp measurable_snd))).div_const _

/-- The tilt: `J_t N_t` pairs of plays at `oo i + W/2` and `oo i + W'/2`, output `tiltOut`. -/
noncomputable def tilt (Jt Nt : ℕ) {m : ℕ} {fr : ι → E → X} (hfr : Measurable fun p : ι × E => fr p.1 p.2)
    {oo : ι → E} (hoo : Measurable oo) {v : ι → Fin m → E} (hv : Measurable v) : Machine X ι E :=
  pairRead (fun _ : Fin (Jt * Nt) => (stdGaussian E).prod (stdGaussian E))
    (measurable_gaussQ hfr measurable_id hoo hoo (1 / 2)) (G := fun i u => tiltOut Jt Nt (v i) u)
    (measurable_tiltOut Jt Nt hv)

theorem tilt_bound (Jt Nt : ℕ) {m : ℕ} {fr : ι → E → X} (hfr : Measurable fun p : ι × E => fr p.1 p.2)
    {oo : ι → E} (hoo : Measurable oo) {v : ι → Fin m → E} (hv : Measurable v) :
    (tilt Jt Nt hfr hoo hv).bound = 2 * Jt * Nt := by
  rw [tilt, pairRead_bound, mul_assoc]

/-- The tilt's deviation: off probability `m e^{-J_t/8}`, the output is within `2 (m c/N_t)^{1/2}` of
`∑_j ⟪v j, ∇M(oo i)⟫ v j`, for `c` above the directional moments of Lemma F.2 of the paper at the scale `1/2`. -/
theorem olawN_tilt_dev_le (Jt Nt : ℕ) (hNt : 0 < Nt) {m : ℕ} {fr : ι → E → X}
    (hfr : Measurable fun p : ι × E => fr p.1 p.2) {oo : ι → E} (hoo : Measurable oo) {v : ι → Fin m → E}
    (hv : Measurable v) {L c : ℝ} (hL : 0 ≤ L) (hc : (2 + 10 * (1 / 2 : ℝ) ^ 2 * L ^ 2) / (1 / 2) ^ 2 ≤ c)
    {φ : X → ℝ} (hφ : Measurable φ) {N : NoiseSeq} (hN : N ∈ noiseN3) (i : ι)
    (hlip : ∀ x y, |φ (fr i x) - φ (fr i y)| ≤ L * ‖x - y‖) (horth : Pairwise fun j k => ⟪v i j, v i k⟫ = 0)
    (hnorm : ∀ j, ‖v i j‖ ≤ 1) :
    (tilt Jt Nt hfr hoo hv).olawN N φ i
        {c' | 2 * Real.sqrt (m * c / Nt) < ‖c' - tiltTarget (fun x => φ (fr i x)) (oo i) (v i)‖} ≤
      ENNReal.ofReal (m * Real.exp (-(Jt : ℝ) / 8)) := by
  set ψ : E → ℝ := fun y => φ (fr i y) with hψ_def
  have hψm : Measurable ψ := hφ.comp (hfr.comp (measurable_const.prodMk measurable_id))
  set Ξ := (E × E) × (ℝ × ℝ)
  set μ : Fin (Jt * Nt) → Measure Ξ := fun k =>
    ((stdGaussian E).prod (stdGaussian E)).prod ((N (2 * k) : Measure ℝ).prod (N (2 * k + 1) : Measure ℝ))
    with hμ_def
  set e : Fin Jt × Fin Nt ≃ Fin (Jt * Nt) := finProdFinEquiv
  have hσ : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin (Jt * Nt) => Ξ) e).symm (Measure.pi μ)
      (Measure.pi fun p => μ (e p)) :=
    (measurePreserving_piCongrLeft μ e).symm _
  set f : Ξ → E := estVal ψ (1 / 2) (oo i)
  have hfm : Measurable f := measurable_estVal hψm _ _
  set Ψ : (Fin Jt × Fin Nt → Ξ) → E := fun ω =>
    ∑ j, med (fun g => (∑ k, ⟪v i j, f (ω (g, k))⟫) / Nt) • v i j
  have hΨ : Measurable Ψ := by
    refine Finset.measurable_sum _ fun j _ => Measurable.smul ((measurable_med Jt).comp
      (measurable_pi_iff.2 fun g => ?_)) measurable_const
    exact (Finset.measurable_sum _ fun k _ => measurable_const.inner (hfm.comp (measurable_pi_apply _))).div_const _
  have hlaw : (tilt Jt Nt hfr hoo hv).olawN N φ i = (Measure.pi fun p => μ (e p)).map Ψ := by
    rw [tilt, olawN_pairRead _ _ _ N hφ i, ← hσ.map_eq, Measure.map_map hΨ (MeasurableEquiv.measurable _)]
    congr 1
  set S := {c' : E | 2 * Real.sqrt (m * c / Nt) < ‖c' - tiltTarget ψ (oo i) (v i)‖}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const ((measurable_id.sub measurable_const).norm)
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hmom : ∀ p : Fin Jt × Fin Nt, MemLp f 2 (μ (e p)) ∧ ∫ x, f x ∂(μ (e p)) = steinGrad ψ (1 / 2) (oo i) ∧
      ∀ u : E, ∫ x, ⟪u, f x - steinGrad ψ (1 / 2) (oo i)⟫ ^ 2 ∂(μ (e p)) ≤ c * ‖u‖ ^ 2 := fun p => by
    obtain ⟨h1, h2, h3⟩ := estVal_moments hL (by norm_num : (0 : ℝ) < 1 / 2) hlip (hN (2 * e p)) (hN (2 * e p + 1))
      (oo i)
    exact ⟨h1, h2, fun u => (h3 u).trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))⟩
  have hC := measureReal_coord_med_pi_dev_gt_le Ξ E Jt Nt m (fun p => μ (e p)) f (steinGrad ψ (1 / 2) (oo i)) c
    (v i) hNt hc0 hfm (fun p => (hmom p).1) (fun p => (hmom p).2.1) (fun p => (hmom p).2.2) horth hnorm
  rw [hlaw, Measure.map_apply hΨ hS, ← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hC

/-- The tilt's mean bill: `J_t N_t` pairs, each of two plays at the level `G (M(oo i) - f⋆)` in mean. -/
theorem ecostN_tilt_le (Jt Nt : ℕ) {m : ℕ} {fr : ι → E → X} (hfr : Measurable fun p : ι × E => fr p.1 p.2)
    {oo : ι → E} (hoo : Measurable oo) {v : ι → Fin m → E} (hv : Measurable v) {L G fstar : ℝ} (hL : 0 ≤ L)
    (hG : 0 ≤ G) (N : NoiseSeq) (φ : X → ℝ) {b : X → ℝ≥0∞} (hb : Measurable b) (i : ι)
    (hlip : ∀ x y, |φ (fr i x) - φ (fr i y)| ≤ L * ‖x - y‖) (hlow : ∀ y, fstar ≤ φ (fr i y))
    (hbill : ∀ y, b (fr i y) ≤ ENNReal.ofReal (G * (φ (fr i y) - fstar))) :
    (tilt Jt Nt hfr hoo hv).ecostN N φ b i ≤
      ENNReal.ofReal (2 * Jt * Nt * (G * (smoothed (fun x => φ (fr i x)) (1 / 2) (oo i) - fstar))) := by
  set A := ENNReal.ofReal (G * (smoothed (fun x => φ (fr i x)) (1 / 2) (oo i) - fstar))
  have h := lintegral_bill_pair_le (s := 1 / 2) (ix := id) (x₀ := oo) (x₁ := oo) hL hG hb hfr i hlip hlow hbill
  rw [tilt, ecostN_pairRead _ _ _ N φ hb i]
  calc ∑ _k : Fin (Jt * Nt), ∫⁻ ξ, (b (gaussQ fr id oo oo (1 / 2) 0 (i, ξ)) + b (gaussQ fr id oo oo (1 / 2) 1 (i, ξ)))
        ∂((stdGaussian E).prod (stdGaussian E))
      ≤ ∑ _k : Fin (Jt * Nt), (A + A) := Finset.sum_le_sum fun _ _ => h
    _ = ENNReal.ofReal (2 * Jt * Nt * (G * (smoothed (fun x => φ (fr i x)) (1 / 2) (oo i) - fstar))) := by
      rw [ENNReal.ofReal_mul (by positivity), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        show (2 : ℝ) * Jt * Nt = ((2 * Jt * Nt : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
      push_cast
      ring

/-- Lemma F.11 of the paper as a machine. -/
theorem exists_tilt_machine : TiltSpecN := by
  intro X ι E _ _ _ _ _ _ _ _ T O m fr oo v hfr hoo hv hT hO hc0 hm
  refine ⟨tilt T.Jt T.Nt hfr hoo hv, (tilt_bound T.Jt T.Nt hfr hoo hv).le, ?_⟩
  intro φ b adm fstar hφ hb hlip hlow hbill horth hnorm N hN i hi
  have hc : (2 + 10 * (1 / 2 : ℝ) ^ 2 * O.Λ ^ 2) / (1 / 2) ^ 2 ≤ O.c0 := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith [hO.v2_ge, hO.c0_ge]
  have hNt : 0 < T.Nt := hT.Nt_pos
  refine ⟨?_, ecostN_tilt_le T.Jt T.Nt hfr hoo hv hO.Λ_nonneg hO.pos_G.le N φ hb i (hlip i hi) (hlow i hi)
    (hbill i hi)⟩
  have hrad : 2 * Real.sqrt (m * O.c0 / T.Nt) ≤ T.δt := by
    refine le_trans ?_ hT.Nt_ok
    rw [hc0]
    gcongr
    · exact hT.c0_nonneg.trans_eq hc0
  have hsub : {c' : E | T.δt < ‖c' - tiltTarget (fun x => φ (fr i x)) (oo i) (v i)‖} ⊆
      {c' : E | 2 * Real.sqrt (m * O.c0 / T.Nt) < ‖c' - tiltTarget (fun x => φ (fr i x)) (oo i) (v i)‖} :=
    fun c' hc' => lt_of_le_of_lt hrad hc'
  calc (tilt T.Jt T.Nt hfr hoo hv).olawN N φ i
        {c' | T.δt < ‖c' - tiltTarget (fun x => φ (fr i x)) (oo i) (v i)‖}
      ≤ (tilt T.Jt T.Nt hfr hoo hv).olawN N φ i
        {c' | 2 * Real.sqrt (m * O.c0 / T.Nt) < ‖c' - tiltTarget (fun x => φ (fr i x)) (oo i) (v i)‖} :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal (m * Real.exp (-(T.Jt : ℝ) / 8)) :=
        olawN_tilt_dev_le T.Jt T.Nt hNt hfr hoo hv hO.Λ_nonneg hc hφ hN i (hlip i hi) (horth i hi) (hnorm i hi)
    _ ≤ ENNReal.ofReal (T.r * Real.exp (-(T.Jt : ℝ) / 8)) := by
        gcongr

end BcoDim.Origin
