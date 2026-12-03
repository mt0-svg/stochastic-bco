/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Stage.Item5.Burnin
public import BcoDim.Oct30.Stage.Item5.Kernel
public import BcoDim.Oct30.Stage.Item5.Markov
public import BcoDim.Oct30.Stage.N3.Cost
public import BcoDim.Oct30.Stage.N3.Item34

@[expose] public section

/-!
# Item 5 of Algorithm 5.4 of the paper: the burn-in of the ULA chain at step `h/2`

The ULA chain of the calibrated stage (`ulaXN`, step `h' = h/2`, relaxation `a' = (2T_B)⁻¹ = h'/γ`) runs, on the
states of centre `y`, the kernel `kstep` of the potential at `y` with step `h'`. The proof of the burn-in bound
(Item5/Burnin.lean) carries over with `burnN`, `nstepsN` and `h'`: the family `burnVN` is space-time harmonic along the chain
(`burnVN_harm`) under the Lyapunov function `burnΨ` (`lintegral_burnΨN_le`), the output of the chain is integrable
(`integrable_ulaOutN`), and `‖ulaMeanN - m_μ‖ ≤ (1 - h'/γ)^b E_μ ‖x‖` for an invariant law `μ` of the kernel
(`ulaN_burnin`).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BcoDim.Oct30.Stage.N3

open BcoDim.Oct30 BcoDim.Oct30.Count BcoDim.Oct30.Machine BcoDim.Oct30.Stage

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

variable (P : OctParams) (φ : E → ℝ)

/-- The second-half mean of the ULA chain at step `h/2` from the centre `y`, started at `0`. -/
def ulaOutN (y : E) (ω : Fin (nstepsN P) → E) : E :=
  stageOutN P (pathMap (cStep (burnN P) (ulaXN P φ)) (nstepsN P) (stageInit y) ω)

/-- Its mean. -/
def ulaMeanN (y : E) : E :=
  ∫ ω, ulaOutN P φ y ω ∂(Measure.pi fun _ : Fin (nstepsN P) => stdGaussian E)

theorem measurable_ulaStepN {L : ℝ} (hS : StepHyp P φ L) :
    Measurable fun p : StState E × E => cStep (burnN P) (ulaXN P φ) p.1 p.2 :=
  measurable_cStep (burnN P) (ulaXN P φ) (measurable_ulaXN P φ (continuous_steinGrad_of_stepHyp P φ hS))

theorem measurable_ulaOutN {L : ℝ} (hS : StepHyp P φ L) (y : E) : Measurable (ulaOutN P φ y) :=
  (measurable_stageOutN P).comp ((measurable_pathMap _ (measurable_ulaStepN P φ hS) (nstepsN P)).comp
    (measurable_const.prodMk measurable_id))

open Classical in
/-- The space-time harmonic family of the burn-in. -/
def burnVN (Qg : ℕ → E → ℝ) (v y : E) (r : ℕ) (q : StState E) : ℝ :=
  if q.1 = y then ((burnN P : ℝ))⁻¹ * (⟪v, q.2.2.1⟫ +
    ∑ i ∈ Finset.range r, (if burnN P ≤ q.2.2.2 + i then (1 : ℝ) else 0) * Qg (i + 1) q.2.1) else 0

omit [BorelSpace E] in
theorem burnVN_harm {F : E → E → E} {y v : E} (hF : ∀ q Z, q.1 = y → ulaXN P φ q Z = F q.2.1 Z)
    {Qg : ℕ → E → ℝ} (hQ0 : ∀ x, Qg 0 x = ⟪v, x⟫)
    (hint : ∀ k x, Integrable (fun ξ => Qg k (F x ξ)) (stdGaussian E))
    (hQ : ∀ k x, ∫ ξ, Qg k (F x ξ) ∂stdGaussian E = Qg (k + 1) x) (r : ℕ) (q : StState E) :
    ∫ ξ, burnVN P Qg v y r (cStep (burnN P) (ulaXN P φ) q ξ) ∂stdGaussian E = burnVN P Qg v y (r + 1) q := by
  by_cases hq : q.1 = y
  · have hpt : ∀ ξ, burnVN P Qg v y r (cStep (burnN P) (ulaXN P φ) q ξ) = ((burnN P : ℝ))⁻¹ * (⟪v, q.2.2.1⟫ +
        ∑ i ∈ Finset.range (r + 1), (if burnN P ≤ q.2.2.2 + i then (1 : ℝ) else 0) * Qg i (F q.2.1 ξ)) :=
      fun ξ => by
        have e1 : (cStep (burnN P) (ulaXN P φ) q ξ).1 = y := hq
        rw [burnVN, ite_eq_left e1, Finset.sum_range_succ', hQ0]
        simp only [cStep, hF q ξ hq]
        have e2 : ⟪v, if burnN P ≤ q.2.2.2 then F q.2.1 ξ else 0⟫ =
            (if burnN P ≤ q.2.2.2 + 0 then (1 : ℝ) else 0) * ⟪v, F q.2.1 ξ⟫ := by
          simp only [add_zero]; split_ifs <;> simp
        have e3 : ∀ i ∈ Finset.range r, (if burnN P ≤ q.2.2.2 + 1 + i then (1 : ℝ) else 0) * Qg (i + 1) (F q.2.1 ξ) =
            (if burnN P ≤ q.2.2.2 + (i + 1) then (1 : ℝ) else 0) * Qg (i + 1) (F q.2.1 ξ) := fun i _ => by
          rw [add_assoc, add_comm 1 i]
        rw [inner_add_right, e2, Finset.sum_congr rfl e3]
        ring
    have hi : ∀ i ∈ Finset.range (r + 1), Integrable
        (fun ξ => (if burnN P ≤ q.2.2.2 + i then (1 : ℝ) else 0) * Qg i (F q.2.1 ξ)) (stdGaussian E) :=
      fun i _ => (hint i _).const_mul _
    rw [integral_congr_ae (Eventually.of_forall hpt), integral_const_mul,
      integral_add (integrable_const _) (integrable_finsetSum _ hi), integral_const, probReal_univ, one_smul,
      integral_finsetSum _ hi]
    simp only [integral_const_mul, hQ]
    rw [burnVN, ite_eq_left hq]
  · have h0 : ∀ ξ, burnVN P Qg v y r (cStep (burnN P) (ulaXN P φ) q ξ) = 0 := fun ξ => ite_eq_right hq
    simp only [h0, integral_zero]
    exact (ite_eq_right hq).symm

theorem measurable_burnVN {Qg : ℕ → E → ℝ} (hQc : ∀ k, Continuous (Qg k)) (v y : E) (r : ℕ) :
    Measurable (burnVN P Qg v y r) := by
  have hk : Measurable fun q : StState E => q.2.2.2 := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hx : Measurable fun q : StState E => q.2.1 := measurable_fst.comp measurable_snd
  have hS : Measurable fun q : StState E => q.2.2.1 := measurable_fst.comp (measurable_snd.comp measurable_snd)
  unfold burnVN
  refine Measurable.ite (measurable_fst (measurableSet_singleton y)) ?_ measurable_const
  refine Measurable.const_mul (Measurable.add (Measurable.inner (𝕜 := ℝ) measurable_const hS)
    (Finset.measurable_sum _ fun i _ => ?_)) _
  exact (Measurable.ite (hk (MeasurableSet.of_discrete (s := {k : ℕ | burnN P ≤ k + i}))) measurable_const
    measurable_const).mul ((hQc (i + 1)).measurable.comp hx)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem enorm_burnVN_le {Qg : ℕ → E → ℝ} {v : E} (hQb : ∀ k x, |Qg k x| ≤ |Qg k 0| + ‖v‖ * ‖x‖) (y : E) (r : ℕ)
    (q : StState E) :
    ‖burnVN P Qg v y r q‖ₑ ≤
      ENNReal.ofReal ((burnN P : ℝ)⁻¹ * (‖v‖ + ∑ i ∈ Finset.range r, (|Qg (i + 1) 0| + ‖v‖))) * burnΨ q := by
  have hb : 0 ≤ (burnN P : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hx := norm_nonneg q.2.1
  have hS := norm_nonneg q.2.2.1
  have hv := norm_nonneg v
  have hB0 : 0 ≤ ‖v‖ + ∑ i ∈ Finset.range r, (|Qg (i + 1) 0| + ‖v‖) :=
    add_nonneg hv (Finset.sum_nonneg fun i _ => add_nonneg (abs_nonneg _) hv)
  rw [Real.eNorm_eq_ofReal_abs, burnΨ, ← ENNReal.ofReal_mul (mul_nonneg hb hB0)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold burnVN
  split_ifs
  · rw [abs_mul, abs_of_nonneg hb, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hb
    have h1 : |⟪v, q.2.2.1⟫ + ∑ i ∈ Finset.range r,
        (if burnN P ≤ q.2.2.2 + i then (1 : ℝ) else 0) * Qg (i + 1) q.2.1| ≤
        ‖v‖ * ‖q.2.2.1‖ + ∑ i ∈ Finset.range r, (|Qg (i + 1) 0| + ‖v‖ * ‖q.2.1‖) := by
      refine (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      refine le_trans ?_ (hQb (i + 1) q.2.1)
      split_ifs <;> simp
    refine h1.trans ?_
    rw [add_mul, Finset.sum_mul]
    refine add_le_add (by nlinarith) (Finset.sum_le_sum fun i _ => ?_)
    nlinarith [abs_nonneg (Qg (i + 1) 0), mul_nonneg (abs_nonneg (Qg (i + 1) 0)) hx,
      mul_nonneg (abs_nonneg (Qg (i + 1) 0)) hS, mul_nonneg hv hS]
  · rw [abs_zero]; positivity

theorem lintegral_burnΨN_le {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hg : ∀ x, ‖steinGrad φ P.s x‖ ≤ ℓ) (ha0 : 0 ≤ (2 * P.TB)⁻¹)
    (ha1 : (2 * P.TB)⁻¹ ≤ 1) (hh : 0 ≤ P.h / 2) (q : StState E) :
    ∫⁻ ξ, burnΨ (cStep (burnN P) (ulaXN P φ) q ξ) ∂stdGaussian E ≤
      (∫⁻ ξ, ENNReal.ofReal (2 + 2 * (P.h / 2 * ℓ) + 2 * (√(2 * (P.h / 2) * P.ν) * ‖ξ‖)) ∂stdGaussian E) *
        burnΨ q := by
  have hmeas : Measurable fun ξ : E => ENNReal.ofReal (2 + 2 * (P.h / 2 * ℓ) + 2 * (√(2 * (P.h / 2) * P.ν) * ‖ξ‖)) :=
    (measurable_const.add ((measurable_norm.const_mul _).const_mul _)).ennreal_ofReal
  rw [← lintegral_mul_const _ hmeas]
  refine lintegral_mono fun ξ => ?_
  have hx := norm_nonneg q.2.1
  have hS := norm_nonneg q.2.2.1
  have hξ := norm_nonneg ξ
  have hsq := Real.sqrt_nonneg (2 * (P.h / 2) * P.ν)
  have hX : ‖ulaXN P φ q ξ‖ ≤ ‖q.2.1‖ + P.h / 2 * ℓ + √(2 * (P.h / 2) * P.ν) * ‖ξ‖ := by
    unfold ulaXN
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (le_of_eq ?_))
    · rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith
    · rw [norm_smul, Real.norm_of_nonneg hh]
      exact mul_le_mul_of_nonneg_left (hg _) hh
    · rw [norm_smul, Real.norm_of_nonneg hsq]
  have hY : ‖q.2.2.1 + (if burnN P ≤ q.2.2.2 then ulaXN P φ q ξ else 0)‖ ≤ ‖q.2.2.1‖ + ‖ulaXN P φ q ξ‖ := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    split_ifs <;> simp
  have hX0 := norm_nonneg (ulaXN P φ q ξ)
  rw [burnΨ, burnΨ, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  show 1 + ‖ulaXN P φ q ξ‖ + ‖q.2.2.1 + (if burnN P ≤ q.2.2.2 then ulaXN P φ q ξ else 0)‖ ≤ _
  nlinarith [mul_nonneg (mul_nonneg hh hℓ) hx, mul_nonneg (mul_nonneg hh hℓ) hS,
    mul_nonneg (mul_nonneg hsq hξ) hx, mul_nonneg (mul_nonneg hsq hξ) hS]

/-- The output of the ULA chain is integrable, for a gradient bounded by `ℓ`. -/
theorem integrable_ulaOutN {L : ℝ} (hS : StepHyp P φ L) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hg : ∀ x, ‖steinGrad φ P.s x‖ ≤ ℓ) (y : E) :
    Integrable (ulaOutN P φ y) (Measure.pi fun _ : Fin (nstepsN P) => stdGaussian E) := by
  have h0 := hS.h_pos
  have hTB : 0 < P.TB := inv_pos.1 hS.a_pos
  have ha0 : 0 ≤ (2 * P.TB)⁻¹ := by positivity
  have ha1 : (2 * P.TB)⁻¹ ≤ 1 := by
    rw [mul_inv]
    have := hS.a_le
    linarith
  have hb0 : 0 ≤ ((burnN P : ℝ))⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hn : Integrable (fun x : E => ‖x‖) (stdGaussian E) := integrable_norm_of_sq (integrable_norm_pow_std 2)
  obtain ⟨A, hA⟩ : ∃ A, A = ∫⁻ ξ, ENNReal.ofReal (2 + 2 * (P.h / 2 * ℓ) + 2 * (√(2 * (P.h / 2) * P.ν) * ‖ξ‖))
      ∂stdGaussian E := ⟨_, rfl⟩
  have hAtop : A ≠ ⊤ := by
    have hi : Integrable (fun ξ : E => 2 + 2 * (P.h / 2 * ℓ) + 2 * (√(2 * (P.h / 2) * P.ν) * ‖ξ‖))
        (stdGaussian E) := (integrable_const _).add ((hn.const_mul _).const_mul 2)
    rw [hA]; exact hi.lintegral_lt_top.ne
  have hAle : ∀ q, ∫⁻ ξ, burnΨ (cStep (burnN P) (ulaXN P φ) q ξ) ∂stdGaussian E ≤ A * burnΨ q := fun q => by
    rw [hA]
    exact lintegral_burnΨN_le P φ hℓ hg ha0 ha1 (by linarith) q
  have hpm : Measurable fun ω : Fin (nstepsN P) → E =>
      pathMap (cStep (burnN P) (ulaXN P φ)) (nstepsN P) (stageInit y) ω :=
    (measurable_pathMap _ (measurable_ulaStepN P φ hS) (nstepsN P)).comp (measurable_const.prodMk measurable_id)
  refine ⟨(measurable_ulaOutN P φ hS y).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  calc ∫⁻ ω, ‖ulaOutN P φ y ω‖ₑ ∂(Measure.pi fun _ : Fin (nstepsN P) => stdGaussian E)
      ≤ ∫⁻ ω, ENNReal.ofReal (burnN P : ℝ)⁻¹ *
          burnΨ (pathMap (cStep (burnN P) (ulaXN P φ)) (nstepsN P) (stageInit y) ω)
          ∂(Measure.pi fun _ : Fin (nstepsN P) => stdGaussian E) := lintegral_mono fun ω => by
        rw [← ofReal_norm, burnΨ, ← ENNReal.ofReal_mul hb0, ulaOutN, stageOutN, norm_smul,
          Real.norm_of_nonneg hb0]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hb0)
        linarith [norm_nonneg (pathMap (cStep (burnN P) (ulaXN P φ)) (nstepsN P) (stageInit y) ω).2.1]
    _ = ENNReal.ofReal (burnN P : ℝ)⁻¹ * ∫⁻ ω, burnΨ (pathMap (cStep (burnN P) (ulaXN P φ)) (nstepsN P)
          (stageInit y) ω) ∂(Measure.pi fun _ : Fin (nstepsN P) => stdGaussian E) :=
        lintegral_const_mul _ (measurable_burnΨ.comp hpm)
    _ ≤ ENNReal.ofReal (burnN P : ℝ)⁻¹ * (A ^ nstepsN P * burnΨ (stageInit y)) :=
        mul_le_mul_right (lintegral_pathMap_le (cStep (burnN P) (ulaXN P φ)) (stdGaussian E)
          (measurable_ulaStepN P φ hS) measurable_burnΨ hAle (nstepsN P) (stageInit y)) _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (ENNReal.pow_lt_top hAtop.lt_top) ENNReal.ofReal_lt_top)

/-- The burn-in at step `h/2`: `‖ulaMeanN - m_μ‖ ≤ (1 - h'/γ)^b E_μ ‖x‖` for an invariant law `μ` of the kernel at
the centre `y`. -/
theorem ulaN_burnin {L : ℝ} (hS : StepHyp P φ L) {y : E} {f : E → ℝ} {ℓ Lf Λf Λθf K : ℝ}
    (Pf : Pot f (fun x => steinGrad φ P.s (y + x)) ℓ Lf (1 / P.γ) Λf Λθf K)
    (hL : P.h / 2 * (Lf + 1 / P.γ) ≤ 1) (hm1 : P.h / 2 * (1 / P.γ) < 1) {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Invariant (kstep (fun x => steinGrad φ P.s (y + x)) (1 / P.γ) (P.h / 2) P.ν) (stdGaussian E) μ)
    (hm : Integrable (fun a => ‖a‖) μ) :
    ‖ulaMeanN P φ y - ∫ x, x ∂μ‖ ≤ (1 - P.h / 2 * (1 / P.γ)) ^ burnN P * ∫ x, ‖x‖ ∂μ := by
  have h0 : 0 < P.h / 2 := by have := hS.h_pos; linarith
  obtain ⟨F, hFd⟩ : ∃ F : E → E → E, F = kstep (fun x => steinGrad φ P.s (y + x)) (1 / P.γ) (P.h / 2) P.ν :=
    ⟨_, rfl⟩
  rw [← hFd] at hμ
  have hR : RContr F (1 - P.h / 2 * (1 / P.γ)) := by rw [hFd]; exact Pf.rcontr P.ν h0 hL hm1
  have h1 : Integrable (fun ξ => ‖F 0 ξ‖) (stdGaussian E) := by rw [hFd]; exact Pf.integrable_kstep0 (P.h / 2) P.ν
  have hρ0 := hR.ρ_pos
  have hρ1 := hR.ρ_lt
  have hTB : (2 * P.TB)⁻¹ = P.h / 2 * (1 / P.γ) := by rw [stageN_a_eq, mul_one_div]
  have hF : ∀ q Z, q.1 = y → ulaXN P φ q Z = F q.2.1 Z := fun q Z hq => by
    rw [hFd]
    simp only [ulaXN, kstep, drift, hTB, hq]
  have hg : ∀ x, ‖steinGrad φ P.s x‖ ≤ ℓ := fun x => by
    have := Pf.bdd (x - y)
    rwa [add_sub_cancel] at this
  have hbR : (0 : ℝ) < burnN P := by
    have hb := hS.burn_pos
    exact Nat.cast_pos.2 (Nat.mul_pos (Nat.pos_of_mul_pos_right hb) (Nat.ceil_pos.2 (by
      have hT : 0 < P.T / P.B0 := Nat.ceil_pos.1 (Nat.pos_of_mul_pos_left hb)
      have : 0 < 2 * P.T / P.B0 := by rw [mul_div_assoc]; positivity
      exact this)))
  have hb0 : 0 ≤ ((burnN P : ℝ))⁻¹ := inv_nonneg.2 hbR.le
  have hmi : Integrable (fun a : E => a) μ := (integrable_norm_iff aestronglyMeasurable_id).1 hm
  have hn : Integrable (fun x : E => ‖x‖) (stdGaussian E) := integrable_norm_of_sq (integrable_norm_pow_std 2)
  -- the Lyapunov bound
  obtain ⟨A, hA⟩ : ∃ A, A = ∫⁻ ξ, ENNReal.ofReal (2 + 2 * (P.h / 2 * ℓ) + 2 * (√(2 * (P.h / 2) * P.ν) * ‖ξ‖))
      ∂stdGaussian E := ⟨_, rfl⟩
  have hAtop : A ≠ ⊤ := by
    have hi : Integrable (fun ξ : E => 2 + 2 * (P.h / 2 * ℓ) + 2 * (√(2 * (P.h / 2) * P.ν) * ‖ξ‖))
        (stdGaussian E) := (integrable_const _).add ((hn.const_mul _).const_mul 2)
    rw [hA]; exact hi.lintegral_lt_top.ne
  have hAle : ∀ q, ∫⁻ ξ, burnΨ (cStep (burnN P) (ulaXN P φ) q ξ) ∂stdGaussian E ≤ A * burnΨ q := fun q => by
    rw [hA]
    exact lintegral_burnΨN_le P φ Pf.hℓ hg (inv_pos.2 (by have := inv_pos.1 hS.a_pos; linarith)).le
      (by rw [hTB]; linarith) h0.le q
  have hpath : ∀ ω : Fin (nstepsN P) → E, (pathMap (cStep (burnN P) (ulaXN P φ)) (nstepsN P) (stageInit y) ω).1 = y :=
    fun ω => pathMap_inv (cStep (burnN P) (ulaXN P φ)) (I := fun q => q.1 = y) (fun q ξ h => h) (nstepsN P)
      (stageInit y) ω rfl
  have hout := integrable_ulaOutN P φ hS Pf.hℓ hg y
  -- one direction `v`
  have key : ∀ v : E, |⟪v, ulaMeanN P φ y⟫ - ⟪v, ∫ x, x ∂μ⟫| ≤
      (1 - P.h / 2 * (1 / P.γ)) ^ burnN P * ‖v‖ * ∫ x, ‖x‖ ∂μ := fun v => by
    have hgv : LipR ‖v‖ fun x : E => ⟪v, x⟫ := fun a b => by
      rw [← inner_sub_right]; exact abs_real_inner_le_norm _ _
    obtain ⟨Qg, hQgd⟩ : ∃ Qg : ℕ → E → ℝ, Qg = fun k => (qopR F (stdGaussian E))^[k] fun x => ⟪v, x⟫ :=
      ⟨_, rfl⟩
    have hC : ∀ k, 0 ≤ (1 - P.h / 2 * (1 / P.γ)) ^ k * ‖v‖ := fun k =>
      mul_nonneg (pow_nonneg hρ0.le k) (norm_nonneg v)
    have hlip : ∀ k, LipR ((1 - P.h / 2 * (1 / P.γ)) ^ k * ‖v‖) (Qg k) := fun k => by
      rw [hQgd]; exact hR.iter_lip _ h1 (norm_nonneg v) hgv k
    have hQc : ∀ k, Continuous (Qg k) := fun k => (hlip k).continuous (hC k)
    have hint : ∀ k x, Integrable (fun ξ => Qg k (F x ξ)) (stdGaussian E) := fun k x =>
      hR.integrable_lipR_comp _ h1 (hC k) (hlip k) x
    have hQ : ∀ k x, ∫ ξ, Qg k (F x ξ) ∂stdGaussian E = Qg (k + 1) x := fun k x => by
      rw [hQgd]; simp only [Function.iterate_succ_apply', qopR]
    have hQ0 : ∀ x, Qg 0 x = ⟪v, x⟫ := fun x => by rw [hQgd]; rfl
    have hQb : ∀ k x, |Qg k x| ≤ |Qg k 0| + ‖v‖ * ‖x‖ := fun k x => by
      have h := (hlip k).abs_le x
      have hp : (1 - P.h / 2 * (1 / P.γ)) ^ k ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
      nlinarith [mul_nonneg (norm_nonneg v) (norm_nonneg x)]
    have hharm := integral_pathMap_harmonic (cStep (burnN P) (ulaXN P φ)) (stdGaussian E)
      (measurable_ulaStepN P φ hS) measurable_burnΨ (fun q => ENNReal.ofReal_ne_top) hAtop hAle
      (measurable_burnVN P hQc v y)
      (B := fun r => ENNReal.ofReal ((burnN P : ℝ)⁻¹ * (‖v‖ + ∑ i ∈ Finset.range r, (|Qg (i + 1) 0| + ‖v‖))))
      (fun r => ENNReal.ofReal_ne_top) (enorm_burnVN_le P hQb y) (burnVN_harm P φ hF hQ0 hint hQ) (nstepsN P) 0
      (stageInit y)
    have hV0 : ∀ ω, burnVN P Qg v y 0 (pathMap (cStep (burnN P) (ulaXN P φ)) (nstepsN P) (stageInit y) ω) =
        ⟪v, ulaOutN P φ y ω⟫ := fun ω => by
      rw [burnVN, ite_eq_left (hpath ω), Finset.sum_range_zero, add_zero, ulaOutN, stageOutN, real_inner_smul_right]
    simp_rw [hV0] at hharm
    have hmean : ⟪v, ulaMeanN P φ y⟫ =
        ∫ ω, ⟪v, ulaOutN P φ y ω⟫ ∂(Measure.pi fun _ : Fin (nstepsN P) => stdGaussian E) :=
      (integral_inner hout v).symm
    have hsum : burnVN P Qg v y (0 + nstepsN P) (stageInit y) =
        (burnN P : ℝ)⁻¹ * ∑ j ∈ Finset.range (burnN P), Qg (burnN P + j + 1) 0 := by
      rw [burnVN, ite_eq_left (show (stageInit y).1 = y from rfl), zero_add, nstepsN, two_mul, Finset.sum_range_add]
      simp only [stageInit, inner_zero_right, zero_add]
      have e1 : ∑ i ∈ Finset.range (burnN P), (if burnN P ≤ i then (1 : ℝ) else 0) * Qg (i + 1) 0 = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [ite_eq_right (by simp only [Finset.mem_range] at hi; omega), zero_mul]
      have e2 : ∀ j ∈ Finset.range (burnN P), (if burnN P ≤ burnN P + j then (1 : ℝ) else 0) *
          Qg (burnN P + j + 1) 0 = Qg (burnN P + j + 1) 0 := fun j _ => by
        rw [ite_eq_left (by omega), one_mul]
      rw [e1, zero_add, Finset.sum_congr rfl e2]
    have hcomp : ⟪v, ∫ x, x ∂μ⟫ = (burnN P : ℝ)⁻¹ * ∑ _j ∈ Finset.range (burnN P), ⟪v, ∫ x, x ∂μ⟫ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hbR.ne', one_mul]
    rw [hmean, hharm, hsum, hcomp, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hb0]
    have hM := integral_nonneg (f := fun x : E => ‖x‖) (fun x : E => norm_nonneg x) (μ := μ)
    have hterm : ∀ j ∈ Finset.range (burnN P), |Qg (burnN P + j + 1) 0 - ⟪v, ∫ x, x ∂μ⟫| ≤
        (1 - P.h / 2 * (1 / P.γ)) ^ burnN P * ‖v‖ * ∫ x, ‖x‖ ∂μ := fun j _ => by
      have h2 := hR.abs_iter_sub_integral_le _ h1 hμ hm (norm_nonneg v) hgv (burnN P + j + 1)
      rw [integral_inner hmi v] at h2
      have hp : (1 - P.h / 2 * (1 / P.γ)) ^ (burnN P + j + 1) ≤ (1 - P.h / 2 * (1 / P.γ)) ^ burnN P :=
        pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
      calc |Qg (burnN P + j + 1) 0 - ⟪v, ∫ x, x ∂μ⟫|
          = |(qopR F (stdGaussian E))^[burnN P + j + 1] (fun x => ⟪v, x⟫) 0 - ⟪v, ∫ x, x ∂μ⟫| := by rw [hQgd]
        _ ≤ (1 - P.h / 2 * (1 / P.γ)) ^ (burnN P + j + 1) * ‖v‖ * ∫ x, ‖x‖ ∂μ := h2
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (norm_nonneg v)) hM
    calc (burnN P : ℝ)⁻¹ * |∑ j ∈ Finset.range (burnN P), (Qg (burnN P + j + 1) 0 - ⟪v, ∫ x, x ∂μ⟫)|
        ≤ (burnN P : ℝ)⁻¹ * ∑ _j ∈ Finset.range (burnN P),
            (1 - P.h / 2 * (1 / P.γ)) ^ burnN P * ‖v‖ * ∫ x, ‖x‖ ∂μ :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)) hb0
      _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hbR.ne', one_mul]
  -- the direction of the difference
  obtain ⟨d, hd⟩ : ∃ d, d = ulaMeanN P φ y - ∫ x, x ∂μ := ⟨_, rfl⟩
  rw [← hd]
  have h := key d
  rw [← inner_sub_right, ← hd, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h
  have hZ : 0 ≤ (1 - P.h / 2 * (1 / P.γ)) ^ burnN P * ∫ x, ‖x‖ ∂μ :=
    mul_nonneg (pow_nonneg hρ0.le _) (integral_nonneg fun x => norm_nonneg x)
  by_contra hc
  replace hc := not_le.1 hc
  nlinarith [mul_lt_mul_of_pos_left hc (lt_of_le_of_lt hZ hc)]

end

end BcoDim.Oct30.Stage.N3
