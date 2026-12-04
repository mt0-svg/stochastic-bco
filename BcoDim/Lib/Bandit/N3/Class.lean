/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.N3.Noise
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# The class N3: the Gaussian, the completion, the first two moments

The laws of `subG1Laws` (N3/Noise.lean) are those with `𝔼 e^{λ ξ} ≤ e^{λ²/2}` for every real `λ`.

* `gaussPM_mem`: `N(0, 1)` is in the class, so i.i.d. `N(0, 1)` noise is in N3.
* `complPM r σ ν`: the law of `r ξ + σ ξ'` with `ξ ~ ν` and `ξ' ~ N(0, 1)` independent, the read of a frame that
  rescales a physical read by `r` and completes it with its own Gaussian (`complSeq` round by round). With
  `r² + σ² ≤ 1` it stays in the class (`complPM_mem`, `complSeq_mem_noiseN3`): the moment generating functions
  multiply.
* The moments of a `c`-subgaussian variable under a probability measure: mean `0` (`subG_integral_eq_zero`, by the
  derivative of the moment generating function at `0`, as in TauCeti, TauCeti/Probability/Moments/SubGaussian/
  Basic.lean, `integral_eq_zero`) and second moment at most `c` (`subG_integral_sq_le`, from
  `1 + t² x² / 2 ≤ cosh (t x)` and `𝔼 cosh (t X) ≤ e^{c t² / 2}`, letting `t → 0`).
-/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal Topology

namespace BcoDim.Lib.Bandit

/-! ### The proxy, the Gaussian -/

lemma hasSubgaussianMGF_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {c c' : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) (hc : c ≤ c') : HasSubgaussianMGF X c' μ :=
  ⟨h.integrable_exp_mul, fun t => (h.mgf_le t).trans (exp_le_exp.2 (by gcongr))⟩

lemma gaussPM_mem : gaussPM ∈ subG1Laws := by
  show HasSubgaussianMGF id 1 (gaussianReal 0 1)
  refine ⟨fun t => by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t, fun t => ?_⟩
  rw [mgf_id_gaussianReal]
  simp

/-! ### The completion -/

/-- The law of `r ξ + σ ξ'`, `ξ ~ ν` and `ξ' ~ N(0, 1)` independent (`ξ'` is the first coordinate). -/
noncomputable def complPM (r σ : ℝ) (ν : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ⟨((gaussianReal 0 1).prod (ν : Measure ℝ)).map (fun p => r * p.2 + σ * p.1),
    inferInstance⟩

lemma coe_complPM (r σ : ℝ) (ν : ProbabilityMeasure ℝ) :
    (complPM r σ ν : Measure ℝ) = ((gaussianReal 0 1).prod (ν : Measure ℝ)).map (fun p => r * p.2 + σ * p.1) :=
  rfl

/-- The completion, round by round. -/
noncomputable def complSeq (r σ : ℝ) (N : NoiseSeq) : NoiseSeq := fun t => complPM r σ (N t)

@[simp] lemma complSeq_apply (r σ : ℝ) (N : NoiseSeq) (t : ℕ) : complSeq r σ N t = complPM r σ (N t) := rfl

lemma shiftN_complSeq (r σ : ℝ) (N : NoiseSeq) : shiftN (complSeq r σ N) = complSeq r σ (shiftN N) := rfl

lemma lintegral_complPM (r σ : ℝ) (ν : ProbabilityMeasure ℝ) {H : ℝ → ENNReal} (hH : Measurable H) :
    ∫⁻ u, H u ∂(complPM r σ ν : Measure ℝ) =
      ∫⁻ x, ∫⁻ y, H (r * y + σ * x) ∂(ν : Measure ℝ) ∂(gaussianReal 0 1) := by
  have hm : Measurable fun p : ℝ × ℝ => r * p.2 + σ * p.1 := by fun_prop
  rw [coe_complPM, lintegral_map hH hm,
    lintegral_prod (fun p : ℝ × ℝ => H (r * p.2 + σ * p.1)) (hH.comp hm).aemeasurable]

/-- The completion keeps the class when `r² + σ² ≤ 1`. -/
lemma complPM_mem {r σ : ℝ} {ν : ProbabilityMeasure ℝ} (hν : ν ∈ subG1Laws) (hmix : r ^ 2 + σ ^ 2 ≤ 1) :
    complPM r σ ν ∈ subG1Laws := by
  show HasSubgaussianMGF id 1 (((gaussianReal 0 1).prod (ν : Measure ℝ)).map fun p => r * p.2 + σ * p.1)
  rw [HasSubgaussianMGF.id_map_iff (by fun_prop)]
  set P := (gaussianReal 0 1).prod (ν : Measure ℝ) with hP
  have h1 : HasSubgaussianMGF (fun p : ℝ × ℝ => p.2) 1 P := by
    have h : HasSubgaussianMGF id 1 (P.map Prod.snd) := by
      rw [hP, Measure.map_snd_prod, measure_univ, one_smul]
      exact hν
    exact HasSubgaussianMGF.of_map (X := id) measurable_snd.aemeasurable h
  have h2 : HasSubgaussianMGF (fun p : ℝ × ℝ => p.1) 1 P := by
    have h : HasSubgaussianMGF id 1 (P.map Prod.fst) := by
      rw [hP, Measure.map_fst_prod, measure_univ, one_smul]
      exact gaussPM_mem
    exact HasSubgaussianMGF.of_map (X := id) measurable_fst.aemeasurable h
  have hind : IndepFun (fun p : ℝ × ℝ => r * p.2) (fun p : ℝ × ℝ => σ * p.1) P := by
    have h := (indepFun_prod (μ := gaussianReal 0 1) (ν := (ν : Measure ℝ)) (X := fun x : ℝ => σ * x)
      (Y := fun y : ℝ => r * y) (by fun_prop) (by fun_prop)).symm
    exact h
  have h3 := (h1.const_mul r).add_of_indepFun (h2.const_mul σ) hind
  refine hasSubgaussianMGF_mono h3 ?_
  refine NNReal.coe_le_coe.1 ?_
  change r ^ 2 * 1 + σ ^ 2 * 1 ≤ (1 : ℝ)
  linarith

lemma complSeq_mem_noiseN3 {r σ : ℝ} {N : NoiseSeq} (hN : N ∈ noiseN3) (hmix : r ^ 2 + σ ^ 2 ≤ 1) :
    complSeq r σ N ∈ noiseN3 :=
  fun t => complPM_mem (hN t) hmix

/-! ### The first two moments of a subgaussian variable -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}

/-- A subgaussian variable is centred. -/
theorem subG_integral_eq_zero (hX : HasSubgaussianMGF X c μ) : ∫ ω, X ω ∂μ = 0 := by
  have hm : (0 : ℝ) ∈ interior (integrableExpSet X μ) := by simp [hX.integrableExpSet_eq_univ]
  let g : ℝ → ℝ := fun t => exp ((c : ℝ) * t ^ 2 / 2) - mgf X μ t
  have hmin : IsLocalMin g 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    have h0 : g 0 = 0 := by simp [g]
    rw [h0]
    exact sub_nonneg.2 (hX.mgf_le t)
  have he : HasDerivAt (fun t : ℝ => exp ((c : ℝ) * t ^ 2 / 2)) 0 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (c : ℝ)).div_const 2 |>.exp using 1 <;> simp
  have hx : HasDerivAt (mgf X μ) (∫ ω, X ω ∂μ) 0 := by
    simpa using hasDerivAt_mgf hm
  have hd := hmin.hasDerivAt_eq_zero (he.sub hx)
  linarith

lemma one_add_sq_div_two_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ cosh x := by
  have h := sum_le_hasSum (Finset.range 2)
    (fun n _ => div_nonneg (by rw [pow_mul]; positivity) (by positivity)) (Real.hasSum_cosh x)
  simpa [Finset.sum_range_succ] using h

/-- The second moment of a `c`-subgaussian variable is at most `c`. -/
theorem subG_integral_sq_le (hX : HasSubgaussianMGF X c μ) : ∫ ω, X ω ^ 2 ∂μ ≤ c := by
  have hX2 : Integrable (fun ω => X ω ^ 2) μ := (hX.memLp 2).integrable_sq
  have key : ∀ t : ℝ, 0 < t → ∫ ω, X ω ^ 2 ∂μ ≤ c * exp (c * t ^ 2 / 2) := by
    intro t ht
    have hp : Integrable (fun ω => exp (t * X ω)) μ := hX.integrable_exp_mul t
    have hn : Integrable (fun ω => exp (-(t * X ω))) μ := by
      simpa only [neg_mul] using hX.integrable_exp_mul (-t)
    have hcosh : ∫ ω, cosh (t * X ω) ∂μ ≤ exp (c * t ^ 2 / 2) := by
      simp_rw [cosh_eq]
      rw [integral_div, integral_add hp hn]
      have h1 := hX.mgf_le t
      have h2 := hX.mgf_le (-t)
      simp only [mgf, neg_mul] at h1 h2
      rw [neg_sq] at h2
      linarith
    have hint : Integrable (fun ω => (t * X ω) ^ 2 / 2) μ := by
      simp_rw [mul_pow]
      exact (hX2.const_mul (t ^ 2)).div_const 2
    have hlow : ∫ ω, (1 + (t * X ω) ^ 2 / 2) ∂μ ≤ ∫ ω, cosh (t * X ω) ∂μ := by
      have hc : Integrable (fun ω => cosh (t * X ω)) μ := by
        simp_rw [cosh_eq]
        exact (hp.add hn).div_const 2
      exact integral_mono ((integrable_const 1).add hint) hc fun ω => one_add_sq_div_two_le_cosh _
    have heq : ∫ ω, (1 + (t * X ω) ^ 2 / 2) ∂μ = 1 + t ^ 2 / 2 * ∫ ω, X ω ^ 2 ∂μ := by
      rw [integral_add (integrable_const 1) hint, integral_const, probReal_univ, one_smul, integral_div]
      simp_rw [mul_pow]
      rw [integral_const_mul]
      ring
    have hv : exp (c * t ^ 2 / 2) - 1 ≤ c * t ^ 2 / 2 * exp (c * t ^ 2 / 2) := by
      have h := add_one_le_exp (-(c * t ^ 2 / 2))
      rw [exp_neg] at h
      have hpos := exp_pos (c * t ^ 2 / 2)
      have h' : (1 - c * t ^ 2 / 2) * exp (c * t ^ 2 / 2) ≤ 1 := by
        calc (1 - c * t ^ 2 / 2) * exp (c * t ^ 2 / 2)
            ≤ (exp (c * t ^ 2 / 2))⁻¹ * exp (c * t ^ 2 / 2) :=
              mul_le_mul_of_nonneg_right (by linarith) hpos.le
          _ = 1 := inv_mul_cancel₀ hpos.ne'
      nlinarith
    have ht2 : 0 < t ^ 2 / 2 := by positivity
    have hfin : t ^ 2 / 2 * ∫ ω, X ω ^ 2 ∂μ ≤ t ^ 2 / 2 * (c * exp (c * t ^ 2 / 2)) := by
      nlinarith
    exact le_of_mul_le_mul_left hfin ht2
  have hlim : Filter.Tendsto (fun t : ℝ => (c : ℝ) * exp (c * t ^ 2 / 2)) (𝓝[>] 0) (𝓝 c) := by
    have hcont : Continuous fun t : ℝ => (c : ℝ) * exp (c * t ^ 2 / 2) := by fun_prop
    have h := hcont.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div, exp_zero,
      mul_one] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => key t ht)

end Moments

lemma integral_id_of_mem {ν : ProbabilityMeasure ℝ} (hν : ν ∈ subG1Laws) : ∫ x, x ∂(ν : Measure ℝ) = 0 :=
  subG_integral_eq_zero (X := id) hν

lemma integral_sq_le_one_of_mem {ν : ProbabilityMeasure ℝ} (hν : ν ∈ subG1Laws) :
    ∫ x, x ^ 2 ∂(ν : Measure ℝ) ≤ 1 := by
  have h := subG_integral_sq_le (X := id) hν
  simpa using h

end BcoDim.Lib.Bandit
