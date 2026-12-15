/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.Saddle.SpecRun
public import BcoDim.Lib.StochApprox.IChain

/-!
# One stopped run: measurability, signs, and the potential bound along a path

* `sadNormSq_nonneg`, `sadDualSq_nonneg`, `continuous_sadNormSq`: the metric and its dual are nonnegative for
  `ρ, σ ≥ 0`, and the metric is continuous.
* `measurable_sadG`, `measurable_sadStep`, `measurable_sadNext`, `measurable_sadLive`, `measurable_sadOut`: the
  transition of a run is jointly measurable in the state and the step's input when the projection, the reads, `P`
  and `P'` are.
* `lintegral_iChain_pot_path`: the potential bound of `IChainPotSpec` from a one-step bound asked only at the states
  of the chain, every path and step.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Lib

section Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (U : Submodule ℝ E) [U.HasOrthogonalProjection]

theorem sadNormSq_nonneg {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (x : E × ℝ × ℝ) : 0 ≤ sadNormSq U ρ σ x := by
  unfold sadNormSq
  have := mul_nonneg hρ (sq_nonneg ‖U.starProjection x.1‖)
  have := mul_nonneg hσ (sq_nonneg x.2.2)
  positivity

theorem sadDualSq_nonneg {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (g : E × ℝ × ℝ) : 0 ≤ sadDualSq U ρ σ g := by
  unfold sadDualSq
  have := div_nonneg (sq_nonneg ‖U.starProjection g.1‖) hρ
  have := div_nonneg (sq_nonneg g.2.2) hσ
  positivity

theorem continuous_sadNormSq (ρ σ : ℝ) : Continuous (sadNormSq U ρ σ) := by
  unfold sadNormSq
  fun_prop

theorem continuous_sadDualSq (ρ σ : ℝ) : Continuous (sadDualSq U ρ σ) := by
  unfold sadDualSq
  fun_prop

end Metric

section Meas

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace Ξ] (U : Submodule ℝ E) [U.HasOrthogonalProjection]

theorem measurable_sadG {P dP : ℝ → ℝ} (hP : Measurable P) (hdP : Measurable dP) (B b ρ ω : ℝ) (a : E) :
    Measurable fun p : (E × ℝ × ℝ) × (ℝ × E) => sadG U P dP B b ρ ω a p.1 p.2 := by
  unfold sadG
  have hinv : Measurable fun p : (E × ℝ × ℝ) × (ℝ × E) => p.1.2.1⁻¹ := measurable_inv.comp (by fun_prop)
  have hPq : Measurable fun p : (E × ℝ × ℝ) × (ℝ × E) => P p.1.2.2 := hP.comp (by fun_prop)
  have hdPq : Measurable fun p : (E × ℝ × ℝ) × (ℝ × E) => dP p.1.2.2 := hdP.comp (by fun_prop)
  have hsm : Measurable fun p : (E × ℝ × ℝ) × (ℝ × E) => p.1.2.1⁻¹ • p.1.1 := hinv.smul (by fun_prop)
  have hin : Measurable fun p : (E × ℝ × ℝ) × (ℝ × E) => ⟪p.2.2, p.1.2.1⁻¹ • p.1.1⟫ :=
    continuous_inner.measurable.comp ((by fun_prop : Measurable fun p : (E × ℝ × ℝ) × (ℝ × E) => p.2.2).prodMk hsm)
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · have h1 : Measurable fun p : (E × ℝ × ℝ) × (ℝ × E) => Uᗮ.starProjection (p.1.1 - a) :=
      (Uᗮ.starProjection.continuous.measurable).comp (by fun_prop)
    have h2 : Measurable fun p : (E × ℝ × ℝ) × (ℝ × E) => ρ • U.starProjection p.1.1 :=
      ((U.starProjection.continuous.measurable).comp (by fun_prop)).const_smul ρ
    exact (h1.add h2).add ((by fun_prop : Measurable fun p : (E × ℝ × ℝ) × (ℝ × E) => p.1.2.2).smul
      (by fun_prop))
  · exact ((by fun_prop : Measurable fun p : (E × ℝ × ℝ) × (ℝ × E) => ω * p.1.2.1 + b).add
      ((by fun_prop : Measurable fun p : (E × ℝ × ℝ) × (ℝ × E) => p.1.2.2).mul
        (((by fun_prop : Measurable fun p : (E × ℝ × ℝ) × (ℝ × E) => p.2.1 - B)).sub hin))).sub hPq
  · exact ((by fun_prop : Measurable fun p : (E × ℝ × ℝ) × (ℝ × E) => p.1.2.1).mul
      ((by fun_prop : Measurable fun p : (E × ℝ × ℝ) × (ℝ × E) => p.2.1 - B).sub hdPq)).neg

theorem measurable_sadStep {proj : E × ℝ → E × ℝ} (hproj : Measurable proj) (ρ σ η : ℝ) :
    Measurable fun p : (E × ℝ × ℝ) × (E × ℝ × ℝ) => sadStep U proj ρ σ η p.1 p.2 := by
  have hpre : Measurable fun p : (E × ℝ × ℝ) × (E × ℝ × ℝ) => sadPre U ρ σ η p.1 p.2 := by
    unfold sadPre
    have h1 : Measurable fun p : (E × ℝ × ℝ) × (E × ℝ × ℝ) => Uᗮ.starProjection p.2.1 :=
      (Uᗮ.starProjection.continuous.measurable).comp (by fun_prop)
    have h2 : Measurable fun p : (E × ℝ × ℝ) × (E × ℝ × ℝ) => U.starProjection p.2.1 :=
      (U.starProjection.continuous.measurable).comp (by fun_prop)
    exact Measurable.prodMk ((by fun_prop : Measurable fun p : (E × ℝ × ℝ) × (E × ℝ × ℝ) => p.1.1).sub
      ((h1.add (h2.const_smul ρ⁻¹)).const_smul η)) (by fun_prop)
  have hpz : Measurable fun p : (E × ℝ × ℝ) × (E × ℝ × ℝ) =>
      proj ((sadPre U ρ σ η p.1 p.2).1, (sadPre U ρ σ η p.1 p.2).2.1) :=
    hproj.comp ((measurable_fst.comp hpre).prodMk (measurable_fst.comp (measurable_snd.comp hpre)))
  unfold sadStep
  exact (measurable_fst.comp hpz).prodMk ((measurable_snd.comp hpz).prodMk
    (measurable_const.max (measurable_snd.comp (measurable_snd.comp hpre))))

omit [FiniteDimensional ℝ E] in
theorem measurableSet_sadAlive (ρ σ lam Δ0 : ℝ) :
    MeasurableSet {x : E × ℝ × ℝ | sadNormSq U ρ σ (x - sadStart lam) ≤ (3 * Δ0) ^ 2} :=
  measurableSet_le ((continuous_sadNormSq U ρ σ).measurable.comp (measurable_id.sub_const _)) measurable_const

theorem measurable_sadNext {proj : E × ℝ → E × ℝ} (hproj : Measurable proj) {est : E × ℝ × ℝ → Ξ → ℝ × E}
    (hest : Measurable fun p : (E × ℝ × ℝ) × Ξ => est p.1 p.2) {P dP : ℝ → ℝ} (hP : Measurable P)
    (hdP : Measurable dP) (B b ρ ω lam σ η Δ0 : ℝ) (a : E) :
    Measurable fun p : (E × ℝ × ℝ) × Ξ => sadNext U proj est P dP B b ρ ω lam σ η Δ0 a p.1 p.2 := by
  classical
  have hf : Measurable fun p : (E × ℝ × ℝ) × Ξ => (p.1, est p.1 p.2) := measurable_fst.prodMk hest
  have hg0 := (measurable_sadG U hP hdP B b ρ ω a).comp hf
  have hg : Measurable fun p : (E × ℝ × ℝ) × Ξ => sadG U P dP B b ρ ω a p.1 (est p.1 p.2) := hg0
  have hf2 : Measurable fun p : (E × ℝ × ℝ) × Ξ => (p.1, sadG U P dP B b ρ ω a p.1 (est p.1 p.2)) :=
    measurable_fst.prodMk hg
  have hs0 := (measurable_sadStep U hproj ρ σ η).comp hf2
  have hs : Measurable fun p : (E × ℝ × ℝ) × Ξ =>
      sadStep U proj ρ σ η p.1 (sadG U P dP B b ρ ω a p.1 (est p.1 p.2)) := hs0
  have hA : MeasurableSet {p : (E × ℝ × ℝ) × Ξ | sadNormSq U ρ σ (p.1 - sadStart lam) ≤ (3 * Δ0) ^ 2} :=
    (measurableSet_sadAlive U ρ σ lam Δ0).preimage measurable_fst
  unfold sadNext
  exact Measurable.ite hA hs measurable_fst

omit [FiniteDimensional ℝ E] in
theorem measurable_sadLive (ρ lam σ Δ0 : ℝ) : Measurable (sadLive U ρ lam σ Δ0 : E × ℝ × ℝ → ℝ) := by
  classical
  unfold sadLive
  exact Measurable.ite (measurableSet_sadAlive U ρ σ lam Δ0) measurable_const measurable_const

theorem measurable_sadOut (ρ lam σ Δ0 : ℝ) (a : E) : Measurable (sadOut U ρ lam σ Δ0 a : E × ℝ × ℝ → E) := by
  classical
  unfold sadOut
  exact Measurable.ite (measurableSet_sadAlive U ρ σ lam Δ0)
    (((Uᗮ.starProjection.continuous.measurable).comp measurable_fst).add measurable_const) measurable_const

end Meas

section Pot

variable {S Ξ : Type} [MeasurableSpace S] [MeasurableSpace Ξ]

/-- The potential bound from a one-step bound at the states of the chain only. -/
theorem lintegral_iChain_pot_path (G : S → Ξ → S) (Q : ℕ → ProbabilityMeasure Ξ) (Φ : S → ℝ≥0∞) (α c : ℝ≥0∞)
    (hG : Measurable fun p : S × Ξ => G p.1 p.2) (hΦ : Measurable Φ) (x : S)
    (hstep : ∀ n ξ, ∫⁻ a, Φ (G (iChain G x ξ n) a) ∂(Q n : Measure Ξ) ≤ α * Φ (iChain G x ξ n) + c) (n : ℕ) :
    ∫⁻ ξ, Φ (iChain G x ξ n) ∂iLaw Q ≤ α ^ n * Φ x + c * ∑ k ∈ Finset.range n, α ^ k := by
  induction n with
  | zero => simp [iChain]
  | succ n ih =>
    have h1 := lintegral_iChain_step S Ξ G Q (fun y => Φ (G y.1 y.2)) hG (hΦ.comp hG) x n
    have hm := iChain_measurable S Ξ G hG n
    have hΦn : Measurable fun ξ : ℕ → Ξ => Φ (iChain G x ξ n) :=
      hΦ.comp (hm.comp (measurable_const.prodMk measurable_id))
    calc ∫⁻ ξ, Φ (iChain G x ξ (n + 1)) ∂iLaw Q
        = ∫⁻ ξ, ∫⁻ a, Φ (G (iChain G x ξ n) a) ∂(Q n : Measure Ξ) ∂iLaw Q := h1
      _ ≤ ∫⁻ ξ, (α * Φ (iChain G x ξ n) + c) ∂iLaw Q := lintegral_mono fun ξ => hstep n ξ
      _ = α * ∫⁻ ξ, Φ (iChain G x ξ n) ∂iLaw Q + c := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hΦn, lintegral_const, measure_univ,
            mul_one]
      _ ≤ α * (α ^ n * Φ x + c * ∑ k ∈ Finset.range n, α ^ k) + c := by gcongr
      _ = α ^ (n + 1) * Φ x + c * ∑ k ∈ Finset.range (n + 1), α ^ k := by
          rw [Finset.sum_range_succ', pow_zero]
          simp_rw [pow_succ]
          rw [← Finset.sum_mul]
          ring

end Pot

end BcoDim.Lib
