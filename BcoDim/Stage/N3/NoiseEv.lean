/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Pot
public import BcoDim.Stage.BatchUla.Noise
public import BcoDim.Stage.N3.Cost
public import BcoDim.Stage.N3.Item34

@[expose] public section

/-!
# The noise event of the calibrated stage

The coins and noise `ζ` of the `2b` steps of a stage (`b = burnN P`) are independent of laws
`cnLaw B₀ (shiftN^[4B₀k] N)`, each noise sequence in `noiseN3`. On the event `NoiseGoodN`, `Σ_k X(ζ_k) ≤ (5/2) b` and
`Σ_k (X(ζ_k)^{1/2} - 1)² ≤ (39/5) b/B₀`, with `X = statX`. Chebyshev's inequality on the two sums of independent
terms (`pi_sum_ge_le`), with `E X ≤ 1 + D4/(32B₀)`, `E (X - 1)² ≤ 3 D4/(16 B₀)`, `D4 < 19.2` and `B₀ ≥ 4`, bounds its
failure by `180/(B₀ b) + 20 B₀/b` (`noiseN_not_good_le`), at most `(R/D)²/(128 K)` by `fail_noise`
(`noiseN_fail_le`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage.N3

open BcoDim BcoDim.Count BcoDim.Lib.Bandit.Machine BcoDim.Stage

noncomputable section

section Cheb

/-- Chebyshev's inequality for a sum of independent terms: if `Σ_k E_k f ≤ a` and `Σ_k Var_k f ≤ v`, the sum
`Σ_k f(ω_k)` under `Π_k μ_k` reaches `a + t` with probability at most `v/t²`. -/
theorem pi_sum_ge_le {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (μ : Fin m → Measure Ω)
    [∀ k, IsProbabilityMeasure (μ k)] {f : Ω → ℝ} (hf2 : ∀ k, MemLp f 2 (μ k)) {a v t : ℝ} (ht : 0 < t)
    (hmean : ∑ k, ∫ x, f x ∂μ k ≤ a) (hvar : ∑ k, variance f (μ k) ≤ v) :
    Measure.pi μ {ω | a + t ≤ ∑ k, f (ω k)} ≤ ENNReal.ofReal (v / t ^ 2) := by
  set S : (Fin m → Ω) → ℝ := ∑ k, fun ω => f (ω k) with hSdef
  have hSa : ∀ ω, S ω = ∑ k, f (ω k) := fun ω => by simp only [S, Finset.sum_apply]
  have hSm : MemLp S 2 (Measure.pi μ) :=
    memLp_finsetSum' _ fun k _ => (hf2 k).comp_measurePreserving (measurePreserving_eval μ k)
  have hE : ∫ ω, S ω ∂Measure.pi μ = ∑ k, ∫ x, f x ∂μ k := by
    simp_rw [hSa]
    have hi : ∀ k ∈ (Finset.univ : Finset (Fin m)), Integrable (fun ω : Fin m → Ω => f (ω k)) (Measure.pi μ) :=
      fun k _ => ((hf2 k).comp_measurePreserving (measurePreserving_eval μ k)).integrable one_le_two
    rw [integral_finsetSum _ hi]
    exact Finset.sum_congr rfl fun k _ => integral_comp_eval (hf2 k).aestronglyMeasurable
  have hV : variance S (Measure.pi μ) = ∑ k, variance f (μ k) :=
    variance_sum_pi (Ω := fun _ => Ω) (X := fun _ => f) fun k => hf2 k
  have hsub : {ω | a + t ≤ ∑ k, f (ω k)} ⊆ {ω | t ≤ |S ω - ∫ ω, S ω ∂Measure.pi μ|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hSa, hE]
    exact le_trans (by linarith) (le_abs_self _)
  calc Measure.pi μ {ω | a + t ≤ ∑ k, f (ω k)} ≤ Measure.pi μ {ω | t ≤ |S ω - ∫ ω, S ω ∂Measure.pi μ|} :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal (variance S (Measure.pi μ) / t ^ 2) := meas_ge_le_variance_div_sq hSm ht
    _ ≤ ENNReal.ofReal (v / t ^ 2) := ENNReal.ofReal_le_ofReal (by rw [hV]; gcongr)

end Cheb

section Moments

variable (B : ℕ) {N : NoiseSeq}

theorem memLp_statX_cn (hB : 0 < B) (hN : N ∈ noiseN3) :
    MemLp (fun p : (Fin B → Bool) × (ℕ → ℝ) => statX B p.1 p.2) 2 (cnLaw B N) := by
  have h := ((memLp_two_iff_integrable_sq ((measurable_statX_cn B).sub_const 1).aestronglyMeasurable).2
    (integrable_statX_sub_one_sq_cn B hB hN)).add (memLp_const (1 : ℝ))
  convert h using 1
  funext p
  simp

theorem variance_statX_cn_le (hB : 0 < B) (hN : N ∈ noiseN3) :
    variance (fun p : (Fin B → Bool) × (ℕ → ℝ) => statX B p.1 p.2) (cnLaw B N) ≤ 3 * D4 / (16 * B) := by
  rw [← variance_sub_const (measurable_statX_cn B).aestronglyMeasurable 1]
  refine (variance_le_expectation_sq ((measurable_statX_cn B).sub_const 1).aestronglyMeasurable).trans ?_
  exact le_of_eq_of_le rfl (integral_statX_sub_one_sq_le B hB hN)

/-- `(X^{1/2} - 1)²`, the term of the second sum. -/
def sqDev (p : (Fin B → Bool) × (ℕ → ℝ)) : ℝ := (√(statX B p.1 p.2) - 1) ^ 2

theorem measurable_sqDev : Measurable (sqDev B) :=
  ((measurable_statX_cn B).sqrt.sub_const 1).pow_const 2

theorem sqDev_le (p : (Fin B → Bool) × (ℕ → ℝ)) :
    sqDev B p ≤ (statX B p.1 p.2 - 1) ^ 2 ∧ sqDev B p ^ 2 ≤ (statX B p.1 p.2 - 1) ^ 2 :=
  sqrt_sub_one_sq_le (statX_nonneg B p.1 p.2)

theorem integrable_sqDev (hB : 0 < B) (hN : N ∈ noiseN3) : Integrable (sqDev B) (cnLaw B N) :=
  (integrable_statX_sub_one_sq_cn B hB hN).mono' (measurable_sqDev B).aestronglyMeasurable
    (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (sqDev_le B p).1)

theorem integrable_sqDev_sq (hB : 0 < B) (hN : N ∈ noiseN3) :
    Integrable (fun p => sqDev B p ^ 2) (cnLaw B N) :=
  (integrable_statX_sub_one_sq_cn B hB hN).mono' ((measurable_sqDev B).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (sqDev_le B p).2)

theorem memLp_sqDev (hB : 0 < B) (hN : N ∈ noiseN3) : MemLp (sqDev B) 2 (cnLaw B N) :=
  (memLp_two_iff_integrable_sq (measurable_sqDev B).aestronglyMeasurable).2 (integrable_sqDev_sq B hB hN)

theorem integral_sqDev_le (hB : 0 < B) (hN : N ∈ noiseN3) :
    ∫ p, sqDev B p ∂cnLaw B N ≤ 3 * D4 / (16 * B) :=
  (integral_mono (integrable_sqDev B hB hN) (integrable_statX_sub_one_sq_cn B hB hN)
    fun p => (sqDev_le B p).1).trans (integral_statX_sub_one_sq_le B hB hN)

theorem variance_sqDev_le (hB : 0 < B) (hN : N ∈ noiseN3) :
    variance (sqDev B) (cnLaw B N) ≤ 3 * D4 / (16 * B) := by
  refine (variance_le_expectation_sq (measurable_sqDev B).aestronglyMeasurable).trans ?_
  exact (integral_mono (integrable_sqDev_sq B hB hN) (integrable_statX_sub_one_sq_cn B hB hN)
    fun p => (sqDev_le B p).2).trans (integral_statX_sub_one_sq_le B hB hN)

end Moments

theorem iterate_shiftN_mem {N : NoiseSeq} (hN : N ∈ noiseN3) (j : ℕ) : shiftN^[j] N ∈ noiseN3 :=
  shiftOrbit_subset shiftClosed_noiseN3 hN ⟨j, rfl⟩

section Event

variable (P : OctParams)

/-- The laws of the coins and noise of the steps of a stage. -/
abbrev zetaLaw (N : NoiseSeq) : Measure (Fin (nstepsN P) → ZetaN P.B0) :=
  Measure.pi fun k : Fin (nstepsN P) => cnLaw P.B0 (shiftN^[4 * P.B0 * k] N)

/-- The noise event of a stage: `Σ_k X(ζ_k) ≤ (5/2) b` and `Σ_k (X(ζ_k)^{1/2} - 1)² ≤ (39/5) b/B₀`. -/
def NoiseGoodN (ζ : Fin (nstepsN P) → ZetaN P.B0) : Prop :=
  ∑ k, statX P.B0 (ζ k).1 (ζ k).2 ≤ 5 / 2 * (burnN P : ℝ) ∧ ∑ k, sqDev P.B0 (ζ k) ≤ 39 / 5 * (burnN P : ℝ) / P.B0

theorem measurableSet_noiseGoodN : MeasurableSet {ζ : Fin (nstepsN P) → ZetaN P.B0 | NoiseGoodN P ζ} := by
  have h1 : Measurable fun ζ : Fin (nstepsN P) → ZetaN P.B0 => ∑ k, statX P.B0 (ζ k).1 (ζ k).2 :=
    Finset.measurable_sum _ fun k _ => (measurable_statX_cn P.B0).comp (measurable_pi_apply k)
  have h2 : Measurable fun ζ : Fin (nstepsN P) → ZetaN P.B0 => ∑ k, sqDev P.B0 (ζ k) :=
    Finset.measurable_sum _ fun k _ => (measurable_sqDev P.B0).comp (measurable_pi_apply k)
  exact (measurableSet_le h1 measurable_const).inter (measurableSet_le h2 measurable_const)

/-- The noise event fails with probability at most `180/(B₀ b) + 20 B₀/b`. -/
theorem noiseN_not_good_le (hB : 4 ≤ P.B0) (hb : 0 < burnN P) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    zetaLaw P N {ζ | ¬ NoiseGoodN P ζ} ≤
      ENNReal.ofReal (180 / (P.B0 * burnN P) + 20 * P.B0 / burnN P) := by
  have hB0 : 0 < P.B0 := by omega
  have hB' : (4 : ℝ) ≤ P.B0 := by exact_mod_cast hB
  have hb' : (0 : ℝ) < burnN P := Nat.cast_pos.2 hb
  have hm : ((nstepsN P : ℕ) : ℝ) = 2 * burnN P := by unfold nstepsN; push_cast; ring
  have hD := D4_lt
  have hD0 := D4_pos
  have hNk : ∀ k : Fin (nstepsN P), shiftN^[4 * P.B0 * k] N ∈ noiseN3 := fun k => iterate_shiftN_mem hN _
  have hsumc : ∀ c : ℝ, ∑ _k : Fin (nstepsN P), c = 2 * burnN P * c := fun c => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm]
  -- the first sum
  have hA := pi_sum_ge_le (fun k : Fin (nstepsN P) => cnLaw P.B0 (shiftN^[4 * P.B0 * k] N))
    (f := fun p => statX P.B0 p.1 p.2) (fun k => memLp_statX_cn P.B0 hB0 (hNk k))
    (a := 2 * burnN P * (1 + D4 / (32 * P.B0))) (v := 2 * burnN P * (3 * D4 / (16 * P.B0)))
    (t := burnN P / 5) (by positivity)
    ((Finset.sum_le_sum fun k _ => integral_statX_le P.B0 hB0 (hNk k)).trans_eq (hsumc _))
    ((Finset.sum_le_sum fun k _ => variance_statX_cn_le P.B0 hB0 (hNk k)).trans_eq (hsumc _))
  -- the second sum
  have hB2 := pi_sum_ge_le (fun k : Fin (nstepsN P) => cnLaw P.B0 (shiftN^[4 * P.B0 * k] N))
    (f := sqDev P.B0) (fun k => memLp_sqDev P.B0 hB0 (hNk k))
    (a := 2 * burnN P * (3 * D4 / (16 * P.B0))) (v := 2 * burnN P * (3 * D4 / (16 * P.B0)))
    (t := 3 * burnN P / (5 * P.B0)) (by positivity)
    ((Finset.sum_le_sum fun k _ => integral_sqDev_le P.B0 hB0 (hNk k)).trans_eq (hsumc _))
    ((Finset.sum_le_sum fun k _ => variance_sqDev_le P.B0 hB0 (hNk k)).trans_eq (hsumc _))
  -- the inclusion
  have hsub : {ζ | ¬ NoiseGoodN P ζ} ⊆
      {ζ : Fin (nstepsN P) → ZetaN P.B0 | 2 * burnN P * (1 + D4 / (32 * P.B0)) + burnN P / 5 ≤
          ∑ k, statX P.B0 (ζ k).1 (ζ k).2} ∪
        {ζ | 2 * burnN P * (3 * D4 / (16 * P.B0)) + 3 * burnN P / (5 * P.B0) ≤ ∑ k, sqDev P.B0 (ζ k)} := by
    intro ζ hζ
    simp only [NoiseGoodN, not_and_or, not_le, Set.mem_ofPred_eq] at hζ
    rcases hζ with h | h
    · left
      refine le_trans ?_ h.le
      have e : 2 * (burnN P : ℝ) * (1 + D4 / (32 * P.B0)) + burnN P / 5 =
          5 / 2 * burnN P - burnN P * ((4.8 * P.B0 - D4) / (16 * P.B0)) := by
        field_simp
        ring
      rw [e]
      have : 0 ≤ (burnN P : ℝ) * ((4.8 * P.B0 - D4) / (16 * P.B0)) := by
        apply mul_nonneg hb'.le
        apply div_nonneg _ (by positivity)
        linarith
      linarith
    · right
      refine le_trans ?_ h.le
      have e : 2 * (burnN P : ℝ) * (3 * D4 / (16 * P.B0)) + 3 * burnN P / (5 * P.B0) =
          39 / 5 * burnN P / P.B0 - 3 / 8 * (19.2 - D4) * burnN P / P.B0 := by
        field_simp
        ring
      rw [e]
      have : 0 ≤ 3 / 8 * (19.2 - D4) * burnN P / P.B0 := by
        apply div_nonneg _ (by positivity)
        apply mul_nonneg _ hb'.le
        linarith
      linarith
  have hc1 : 2 * (burnN P : ℝ) * (3 * D4 / (16 * P.B0)) / (burnN P / 5) ^ 2 ≤ 180 / (P.B0 * burnN P) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e1 : 2 * (burnN P : ℝ) * (3 * D4 / (16 * P.B0)) * (P.B0 * burnN P) = 3 / 8 * D4 * burnN P ^ 2 := by
      field_simp
      ring
    have e2 : 180 * ((burnN P : ℝ) / 5) ^ 2 = 7.2 * burnN P ^ 2 := by ring
    rw [e1, e2]
    have : 0 < (burnN P : ℝ) ^ 2 := by positivity
    nlinarith
  have hc2 : 2 * (burnN P : ℝ) * (3 * D4 / (16 * P.B0)) / (3 * burnN P / (5 * P.B0)) ^ 2 ≤
      20 * P.B0 / burnN P := by
    rw [div_le_div_iff₀ (by positivity) hb']
    have e1 : 2 * (burnN P : ℝ) * (3 * D4 / (16 * P.B0)) * burnN P = 3 / 8 * D4 * burnN P ^ 2 / P.B0 := by
      field_simp
      ring
    have e2 : 20 * (P.B0 : ℝ) * (3 * burnN P / (5 * P.B0)) ^ 2 = 7.2 * burnN P ^ 2 / P.B0 := by
      field_simp
      ring
    rw [e1, e2]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : 0 < (burnN P : ℝ) ^ 2 := by positivity
    nlinarith
  calc zetaLaw P N {ζ | ¬ NoiseGoodN P ζ}
      ≤ ENNReal.ofReal (2 * burnN P * (3 * D4 / (16 * P.B0)) / (burnN P / 5) ^ 2) +
          ENNReal.ofReal (2 * burnN P * (3 * D4 / (16 * P.B0)) / (3 * burnN P / (5 * P.B0)) ^ 2) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hA hB2))
    _ ≤ ENNReal.ofReal (180 / (P.B0 * burnN P)) + ENNReal.ofReal (20 * P.B0 / burnN P) :=
        add_le_add (ENNReal.ofReal_le_ofReal hc1) (ENNReal.ofReal_le_ofReal hc2)
    _ = ENNReal.ofReal (180 / (P.B0 * burnN P) + 20 * P.B0 / burnN P) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm

/-- The constant of the noise event: `180/(B₀ b) + 20 B₀/b ≤ (R/D)²/(128K)` (`fail_noise`, with `B₀ b ≥ 2MT` and
`B₀ ≥ 4`). -/
theorem noiseN_const_le (hR : Regime P) :
    180 / (P.B0 * burnN P) + 20 * P.B0 / burnN P ≤ (P.R / P.D) ^ 2 / (128 * P.K) := by
  have hB : (4 : ℝ) ≤ P.B0 := by exact_mod_cast stageN_B0_ge hR
  have hγ := stage_γ_pos hR.core
  have hη := stage_η_pos hR.core
  have hM : (0 : ℝ) < P.M := Nat.cast_pos.2 (by have := stage_M_ge hR.core; omega)
  have hT : 0 < P.T := by unfold OctParams.T; positivity
  have hburn : P.M * (2 * P.T) / P.B0 ≤ burnN P := by
    show P.M * (2 * P.T) / P.B0 ≤ ((P.M * ⌈2 * P.T / P.B0⌉₊ : ℕ) : ℝ)
    push_cast
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) hM.le
  have hb : 0 < (burnN P : ℝ) := lt_of_lt_of_le (by positivity) hburn
  have h1 : 180 / ((P.B0 : ℝ) * burnN P) + 20 * P.B0 / burnN P ≤ 125 / 4 * P.B0 / burnN P := by
    have : 180 / ((P.B0 : ℝ) * burnN P) ≤ 45 / 4 * P.B0 / burnN P := by
      rw [div_le_div_iff₀ (by positivity) hb]
      have e : 45 / 4 * (P.B0 : ℝ) * (P.B0 * burnN P) = 45 / 4 * burnN P * (P.B0 * P.B0) := by ring
      rw [e]
      nlinarith [mul_le_mul hB hB (by norm_num) (by linarith)]
    have e : 45 / 4 * (P.B0 : ℝ) / burnN P + 20 * P.B0 / burnN P = 125 / 4 * P.B0 / burnN P := by ring
    linarith
  have h2 : 125 / 4 * (P.B0 : ℝ) / burnN P ≤ 125 / 8 * (P.B0 ^ 2 / (P.M * P.T)) := by
    rw [div_le_iff₀ hb]
    have hb' : 2 * (P.M * P.T) ≤ burnN P * P.B0 := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < P.B0)).1 hburn
      linarith
    have e : 125 / 8 * ((P.B0 : ℝ) ^ 2 / (P.M * P.T)) * burnN P =
        125 / 8 * P.B0 * (burnN P * P.B0) / (P.M * P.T) := by ring
    rw [e, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hb' (by positivity : (0 : ℝ) ≤ 125 / 8 * P.B0)
    nlinarith
  have h3 : 125 / 8 * ((P.B0 : ℝ) ^ 2 / (P.M * P.T)) * (P.K * P.r ^ 2) ≤ 1 / 128 := by
    have hf := hR.fail_noise
    rw [show 125 / 8 * ((P.B0 : ℝ) ^ 2 / (P.M * P.T)) * (P.K * P.r ^ 2) =
      125 / 8 * (P.K * P.r ^ 2 * P.B0 ^ 2) / (P.M * P.T) by ring, div_le_iff₀ (by positivity)]
    have hX : 0 ≤ P.K * P.r ^ 2 * (P.B0 : ℝ) ^ 2 := by
      have := stage_K_pos P hR
      positivity
    have e : 2200 * P.K * P.r ^ 2 * (P.B0 : ℝ) ^ 2 = 2200 * (P.K * P.r ^ 2 * P.B0 ^ 2) := by ring
    linarith
  have h4 := le_of_mul_K_r_sq P hR h3
  calc 180 / (P.B0 * burnN P) + 20 * P.B0 / burnN P ≤ 1 / 128 * (P.R / P.D) ^ 2 / P.K := h1.trans (h2.trans h4)
    _ = (P.R / P.D) ^ 2 / (128 * P.K) := by ring

/-- The noise event of a stage fails with probability at most `(R/D)²/(128K)`. -/
theorem noiseN_fail_le (hR : Regime P) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    zetaLaw P N {ζ | ¬ NoiseGoodN P ζ} ≤ ENNReal.ofReal ((P.R / P.D) ^ 2 / (128 * P.K)) :=
  (noiseN_not_good_le P (stageN_B0_ge hR) (stageN_burn_pos P hR) hN).trans
    (ENNReal.ofReal_le_ofReal (noiseN_const_le P hR))

end Event

end

end BcoDim.Stage.N3
