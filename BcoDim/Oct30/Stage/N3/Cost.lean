/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Stage.N3.Step
public import BcoDim.Oct30.Model.N3.Calculus
public import BcoDim.Oct30.Stage.BatchUla.Bill

@[expose] public section

/-!
# The bill of the calibrated stage (class N3)

Item 1 of Algorithm 5.4 of the paper for `stageN`, the cost field of the stage hypothesis: under every noise `N ∈ noiseN3`,
the mean bill of a stage from `y` is at most `stagePlaysN P · (f̂(y + w) - ψ⋆ + (3/10)‖w‖²/γ + G/(3 C₀))` for every
`w` (`stageN_ecostN_le`).

A play of a stage pair at `c + x ± s W` is billed `f̂(c + x) - ψ⋆` on average over `W`; a play of a calibration
pair, at `c + x`, is billed `φ(c + x) - ψ⋆ ≤ f̂(c + x) - ψ⋆` (Jensen). So a step of `4 B₀` plays costs at most
`4 B₀ (f̂(c + x) - ψ⋆)` (`stageStepN_ecostN_le`). The potential `‖x - w‖²/(2h')` at the step `h' = h/2` then
runs as in the record's stage (Stage/BatchUla/Bill.lean), with the second moment of a step from Step.lean, the
relaxation `a' = 1/(2 T_B) = h'/γ`, and the measurement terms at `h'` bounded by `G/(3 C₀)` once
`D4/(32 B₀) ≤ 1/6`, which holds as `B₀ ≥ 4` in the regime (`stageN_B0_ge`, from `fail_n`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Oct30.Stage.N3

open BcoDim.Oct30 BcoDim.Oct30.Count BcoDim.Oct30.Machine BcoDim.Oct30.Stage

noncomputable section

/-! ### Constants -/

section Consts

variable {P : OctParams}

/-- `B₀ ≥ 4` in the regime: `n² ≥ 384 K r² ≥ 384` (`fail_n`), so `n > 9` and `n^{3/4} ≥ √n > 3`. -/
theorem stageN_B0_ge (hR : Regime P) : 4 ≤ P.B0 := by
  have hr : 1 ≤ P.r := by
    unfold OctParams.r
    rw [le_div_iff₀ hR.pos_R]
    linarith [hR.R_le_D]
  have hK : (1 : ℝ) ≤ P.K := by
    have hD : 0 < P.D := lt_of_lt_of_le hR.pos_R hR.R_le_D
    have hR0 := hR.pos_R
    have : 1 ≤ P.K := by
      unfold OctParams.K
      rw [Nat.one_le_ceil_iff]
      positivity
    exact_mod_cast this
  have h1 : 1 ≤ P.r ^ 2 := one_le_pow₀ hr
  have hn2 : (384 : ℝ) ≤ (P.n : ℝ) ^ 2 := by
    have := hR.fail_n
    nlinarith [mul_le_mul hK h1 zero_le_one (by linarith)]
  have hn1 : (1 : ℝ) ≤ P.n := by exact_mod_cast hR.pos_n
  have hsq : 3 < Real.sqrt P.n := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  have hpow : Real.sqrt P.n ≤ (P.n : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  rw [hR.B0_eq]
  have h3 : ((3 : ℕ) : ℝ) < (P.n : ℝ) ^ (3 / 4 : ℝ) := by
    push_cast
    linarith
  exact Nat.succ_le_of_lt (Nat.lt_ceil.2 h3)

/-- `D4/(32 B₀) ≤ 1/6` in the regime. -/
theorem stageN_delta_le (hR : Regime P) : D4 / (32 * P.B0) ≤ 1 / 6 := by
  have hB : (4 : ℝ) ≤ P.B0 := by exact_mod_cast stageN_B0_ge hR
  rw [div_le_iff₀ (by positivity)]
  linarith [D4_lt]

/-- The relaxation of a step at `h' = h/2`: `1/(2 T_B) = h'/γ`. -/
theorem stageN_a_eq (P : OctParams) : (2 * P.TB)⁻¹ = P.h / 2 / P.γ := by
  rw [mul_inv, stage_TB_inv]
  ring

/-- `h' N ≥ 2 M γ` for the `N = 2 M ⌈2T/B₀⌉` steps of a stage at `h' = h/2`. -/
theorem stageN_hN (hR : Regime P) : 2 * P.M * P.γ ≤ P.h / 2 * nstepsN P := by
  have hη := stage_η_pos hR
  have hB : (0 : ℝ) < P.B0 := Nat.cast_pos.2 (stage_B0_pos hR)
  have hc : 2 * P.T / P.B0 ≤ ⌈2 * P.T / P.B0⌉₊ := Nat.le_ceil _
  have e : P.h / 2 * (2 * (P.M * (2 * P.T / P.B0))) = 2 * P.M * P.γ := by
    unfold OctParams.h OctParams.T
    have := hη.ne'
    have := hB.ne'
    field_simp
  calc 2 * P.M * P.γ = P.h / 2 * (2 * (P.M * (2 * P.T / P.B0))) := e.symm
    _ ≤ P.h / 2 * (2 * (P.M * ⌈2 * P.T / P.B0⌉₊)) := by
        have := stage_h_pos hR
        gcongr
    _ = P.h / 2 * nstepsN P := by simp only [nstepsN, burnN, nbN, Nat.cast_mul, Nat.cast_ofNat]

/-- The measurement terms of a step at `h' = h/2`: `(3/2) h' L² + (h'²/B₀)(V + κ² n (1 + δ))/(2h') ≤ G/(3 C₀)`
for `δ ≤ 1/6`, from the record's bound at `h` (`stage_const_le`). -/
theorem stageN_const_le (hR : Regime P) (hCL : 432 * P.CL ^ 2 ≤ P.n) {V δ : ℝ}
    (hV : V ≤ 17 / 2 * P.n * (5 / 2 * P.CL / Real.sqrt P.n) ^ 2) (hδ : δ ≤ 1 / 6) :
    3 / 2 * (P.h / 2) * (5 / 2 * P.CL / Real.sqrt P.n) ^ 2 +
        (P.h / 2) ^ 2 / P.B0 * (V + P.κ ^ 2 * P.n * (1 + δ)) / (2 * (P.h / 2)) ≤ P.G / (3 * P.C0) := by
  have hold := stage_const_le hR hCL hV
  have hh := (stage_h_pos hR).ne'
  have hB : (P.B0 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (stage_B0_pos hR).ne'
  have hC0 := stage_C0_pos hR
  have hC0' := hC0.ne'
  have hn : (P.n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := hR.pos_n; omega)
  have hκ : P.κ ≠ 0 := by linarith [stage_κ_ge hR]
  have hc : P.h * P.κ ^ 2 * P.n / P.B0 = P.G / P.C0 := by
    unfold OctParams.h OctParams.η
    field_simp
  obtain ⟨L2, hL2⟩ : ∃ L2 : ℝ, L2 = (5 / 2 * P.CL / Real.sqrt P.n) ^ 2 := ⟨_, rfl⟩
  rw [← hL2] at hold ⊢
  have e1 : 3 / 2 * P.h * L2 + P.h ^ 2 / P.B0 * (V + P.κ ^ 2 * P.n / 2) / (2 * P.h) =
      3 / 2 * P.h * L2 + P.h / (2 * P.B0) * V + P.h * P.κ ^ 2 * P.n / P.B0 / 4 := by
    field_simp
    ring
  have e2 : 3 / 2 * (P.h / 2) * L2 + (P.h / 2) ^ 2 / P.B0 * (V + P.κ ^ 2 * P.n * (1 + δ)) / (2 * (P.h / 2)) =
      (3 / 2 * P.h * L2 + P.h / (2 * P.B0) * V) / 2 + P.h * P.κ ^ 2 * P.n / P.B0 * (1 + δ) / 4 := by
    field_simp
    ring
  have e3 : P.G / (3 * P.C0) = P.G / P.C0 / 3 := by
    field_simp
  rw [e1, hc, e3] at hold
  rw [e2, hc, e3]
  have hG : 0 < P.G / P.C0 := div_pos hR.pos_G hC0
  nlinarith [mul_le_mul_of_nonneg_left hδ hG.le]

end Consts

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-! ### The bill of a step -/

section Bill

/-- Jensen for the smoothed loss, `φ x ≤ f̂(x)` (the same proof as `Count.le_smoothed_of_convex`). -/
theorem self_le_smoothedN {φ : E → ℝ} (hc : ConvexOn ℝ Set.univ φ) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (s : ℝ) (x : E) : φ x ≤ smoothed φ s x := by
  have hid : Integrable (fun w : E => w) (stdGaussian E) := IsGaussian.integrable_id
  have hsm : Integrable (fun w : E => s • w) (stdGaussian E) := hid.smul s
  have hi : Integrable (fun w : E => x + s • w) (stdGaussian E) := (integrable_const x).add hsm
  have h := hc.map_integral_le (f := fun w : E => x + s • w) (μ := stdGaussian E)
    (continuous_of_lip hlip).continuousOn isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _) hi
    (integrable_comp_affine hL hlip x s)
  have e : ∫ w, (x + s • w) ∂stdGaussian E = x := by
    rw [integral_add (integrable_const x) hsm, integral_smul, integral_id_stdGaussian]
    simp
  rw [e] at h
  exact h

theorem playSgn_cases (b : Bool) (r : ℕ) : playSgn b r = 1 ∨ playSgn b r = -1 ∨ playSgn b r = 0 := by
  unfold playSgn
  split <;> simp

variable (P : OctParams)

/-- The mean bill of play `t < 4 B₀` of a step from `q`: at most `f̂(c + x) - ψ⋆`. -/
theorem lintegral_bill_stepPtN {φ : E → ℝ} {ψs L : ℝ} (hconv : ConvexOn ℝ Set.univ φ) (hL : 0 ≤ L)
    (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (hlow : ∀ y, ψs ≤ φ y) (q : StState E) {t : ℕ}
    (ht : t < 4 * P.B0) :
    ∫⁻ ω, octBill φ ψs (stepPtN P t (q, ω)) ∂seedLaw E P.B0 ≤
      ENNReal.ofReal (smoothed φ P.s (q.1 + q.2.1) - ψs) := by
  have hb : Measurable (octBill φ ψs) :=
    ENNReal.measurable_ofReal.comp ((continuous_of_lip hφ).measurable.sub_const ψs)
  have hj : t / 4 < P.B0 + 1 := by omega
  have hm : Measurable fun ω : SeedN E P.B0 => octBill φ ψs (stepPtN P t (q, ω)) :=
    hb.comp ((measurable_stepPtN P t).comp (measurable_const.prodMk measurable_id))
  have hc : ∀ c : Fin P.B0 → Bool, ∫⁻ V, octBill φ ψs (stepPtN P t (q, (c, V)))
      ∂(Measure.pi fun _ : Fin (P.B0 + 1) => stdGaussian E) ≤
        ENNReal.ofReal (smoothed φ P.s (q.1 + q.2.1) - ψs) := by
    intro c
    obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = playSgn (coinOf c (t / 4)) (t % 4) := ⟨_, rfl⟩
    have e : ∀ V : Fin (P.B0 + 1) → E, stepPtN P t (q, (c, V)) = q.1 + q.2.1 + (σ * P.s) • V ⟨t / 4, hj⟩ :=
      fun V => by simp only [stepPtN, dirOf, hj, ↓reduceDIte, hσ]
    simp_rw [e]
    rw [lintegral_comp_eval_pi (stdGaussian E) (F := fun v => octBill φ ψs (q.1 + q.2.1 + (σ * P.s) • v))
      (hb.comp (measurable_const.add (measurable_id.const_smul _))) ⟨t / 4, hj⟩]
    rcases playSgn_cases (coinOf c (t / 4)) (t % 4) with h | h | h
    · rw [← hσ] at h
      exact (lintegral_bill_play hL hφ hlow (Or.inl (by rw [h, one_mul])) _).le
    · rw [← hσ] at h
      exact (lintegral_bill_play hL hφ hlow (Or.inr (by rw [h, neg_one_mul])) _).le
    · rw [← hσ] at h
      simp only [h, zero_mul, zero_smul, add_zero]
      rw [lintegral_const, measure_univ, mul_one]
      unfold octBill
      exact ENNReal.ofReal_le_ofReal (by linarith [self_le_smoothedN hconv hL hφ P.s (q.1 + q.2.1)])
  rw [seedLaw, lintegral_prod _ hm.aemeasurable]
  refine (lintegral_mono fun c => hc c).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- The mean bill of a step: at most `4 B₀ (f̂(c + x) - ψ⋆)`, under every noise. -/
theorem stageStepN_ecostN_le {φ : E → ℝ} {ψs L : ℝ} (hconv : ConvexOn ℝ Set.univ φ) (hL : 0 ≤ L)
    (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (hlow : ∀ y, ψs ≤ φ y) {N : NoiseSeq} (q : StState E) :
    (stageStepN P).ecostN N φ (octBill φ ψs) q ≤
      ((4 * P.B0 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (smoothed φ P.s (q.1 + q.2.1) - ψs) := by
  have hb : Measurable (octBill φ ψs) :=
    ENNReal.measurable_ofReal.comp ((continuous_of_lip hφ).measurable.sub_const ψs)
  unfold stageStepN
  rw [fixedRead_ecostN (seedLaw E P.B0) (4 * P.B0) (measurable_stepPtN P) (measurable_stepNextN P) hb q,
    lintegral_finsetSum (f := fun t ω => octBill φ ψs (stepPtN P t (q, ω))) _
      fun t _ => hb.comp ((measurable_stepPtN P t).comp (measurable_const.prodMk measurable_id))]
  calc ∑ t ∈ Finset.range (4 * P.B0), ∫⁻ ω, octBill φ ψs (stepPtN P t (q, ω)) ∂seedLaw E P.B0
      ≤ ∑ _t ∈ Finset.range (4 * P.B0), ENNReal.ofReal (smoothed φ P.s (q.1 + q.2.1) - ψs) :=
        Finset.sum_le_sum fun t ht => lintegral_bill_stepPtN P hconv hL hφ hlow q (Finset.mem_range.1 ht)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Bill

/-! ### The bill of a stage -/

section Cost

variable {P : OctParams}

/-- One step in real numbers at `h' = h/2` and `a' = 1/(2 T_B)`:
`f̂(y + x) - ψ⋆ + E ‖x' - w‖²/(2h') ≤ ‖x - w‖²/(2h') + C⋆`, with
`C⋆ = f̂(y + w) - ψ⋆ + ‖w‖²/(γ(4 - 3a')) + G/(3 C₀)`. -/
theorem step_realN {φ : E → ℝ} {ψs : ℝ} {Kout : Set E} (hR : Regime P)
    (hF : StageFrame P φ ψs Kout) (y x w : E) :
    smoothed φ P.s (y + x) - ψs + (‖(1 - (2 * P.TB)⁻¹) • x - w - (P.h / 2) • steinGrad φ P.s (y + x)‖ ^ 2 +
        (P.h / 2) ^ 2 / P.B0 * (∫ W, ‖pairEst P φ (y + x) W - steinGrad φ P.s (y + x)‖ ^ 2 ∂stdGaussian E +
          P.κ ^ 2 * Module.finrank ℝ E * (1 + D4 / (32 * P.B0)))) / (2 * (P.h / 2)) ≤
      ‖x - w‖ ^ 2 / (2 * (P.h / 2)) +
        (smoothed φ P.s (y + w) - ψs + ‖w‖ ^ 2 / (P.γ * (4 - 3 * (2 * P.TB)⁻¹)) + P.G / (3 * P.C0)) := by
  have hCL := hR.CL_n
  have hTB := hR.TB_ge
  have hn0 : (0 : ℝ) < P.n := Nat.cast_pos.2 (by have := hR.pos_n; omega)
  have hL : 0 < 5 / 2 * P.CL / Real.sqrt P.n := by
    have := hR.CL_pos
    have := Real.sqrt_pos.2 hn0
    positivity
  have hφ := hF.lip
  have hs := hR.pos_s
  have hfin : 1 ≤ Module.finrank ℝ E := hF.dim ▸ hR.pos_n
  have hconv := smoothed_sub_le_inner hL.le hφ hF.convex hs (y + x) (y + w)
  rw [add_sub_add_left_eq_sub] at hconv
  have hg := norm_steinGrad_le hL.le hφ hs (y + x)
  have ha0 : 0 ≤ (2 * P.TB)⁻¹ := inv_nonneg.2 (by linarith)
  have ha1 : (2 * P.TB)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hV := (integral_norm_sub_pairEst_le P hL hφ hs hfin (y + x)).2
  rw [hF.dim] at hV ⊢
  have hd := step_descent_real (Q := (P.h / 2) ^ 2 / P.B0 *
      (∫ W, ‖pairEst P φ (y + x) W - steinGrad φ P.s (y + x)‖ ^ 2 ∂stdGaussian E +
        P.κ ^ 2 * P.n * (1 + D4 / (32 * P.B0))))
    ha0 ha1 (half_pos (stage_h_pos hR)) (stage_γ_pos hR) (stageN_a_eq P) hconv hg
  have hc := stageN_const_le hR hCL hV (stageN_delta_le hR)
  linarith

/-- Item 1 of Algorithm 5.4 of the paper, the cost field of the stage hypothesis: under every noise of the class N3, the
mean bill of a stage from `y` is at most `stagePlaysN P · (f̂(y + w) - ψ⋆ + (3/10)‖w‖²/γ + G/(3 C₀))` for every
`w`. -/
theorem stageN_ecostN_le {φ : E → ℝ} {ψs : ℝ} {Kout : Set E} (hR : Regime P)
    (hF : StageFrame P φ ψs Kout) {N : NoiseSeq} (hN : N ∈ noiseN3) (y w : E) :
    (stageN P).ecostN N φ (octBill φ ψs) y ≤ (stagePlaysN P : ℝ≥0∞) *
      ENNReal.ofReal (smoothed φ P.s (y + w) - ψs + 3 / 10 * ‖w‖ ^ 2 / P.γ + P.G / (3 * P.C0)) := by
  classical
  have hTB := hR.TB_ge
  have hn0 : (0 : ℝ) < P.n := Nat.cast_pos.2 (by have := hR.pos_n; omega)
  have hL : 0 < 5 / 2 * P.CL / Real.sqrt P.n := by
    have := hR.CL_pos
    have := Real.sqrt_pos.2 hn0
    positivity
  have hφ := hF.lip
  have hs := hR.pos_s
  have hfin : 1 ≤ Module.finrank ℝ E := hF.dim ▸ hR.pos_n
  have hφm : Measurable φ := (continuous_of_lip hφ).measurable
  have hb : Measurable (octBill φ ψs) := ENNReal.measurable_ofReal.comp (hφm.sub_const ψs)
  have hB := stage_B0_pos hR
  have hh := stage_h_pos hR
  have hh2 : 0 < P.h / 2 := half_pos hh
  have hγ := stage_γ_pos hR
  have hC0 := stage_C0_pos hR
  have h2h : 0 < 2 * (P.h / 2) := by linarith
  have ha : (2 * P.TB)⁻¹ ≤ 1 / 10 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 10) (by linarith : (10 : ℝ) ≤ 2 * P.TB)
    linarith
  have h43 : 0 < 4 - 3 * (2 * P.TB)⁻¹ := by linarith
  have hfw : 0 ≤ smoothed φ P.s (y + w) - ψs := sub_nonneg.2 (le_smoothed hL.le hφ hF.lower _ _)
  obtain ⟨Cs, hCs⟩ : ∃ Cs : ℝ,
      Cs = smoothed φ P.s (y + w) - ψs + ‖w‖ ^ 2 / (P.γ * (4 - 3 * (2 * P.TB)⁻¹)) + P.G / (3 * P.C0) :=
    ⟨_, rfl⟩
  have hCs0 : 0 ≤ Cs := by
    rw [hCs]
    exact add_nonneg (add_nonneg hfw (div_nonneg (sq_nonneg _) (mul_pos hγ h43).le))
      (div_nonneg hR.pos_G.le (by positivity))
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : StState E → ℝ≥0∞,
      Φ = fun q => ENNReal.ofReal (‖q.2.1 - w‖ ^ 2 / (2 * (P.h / 2))) + (if q.1 = y then 0 else ⊤) :=
    ⟨_, rfl⟩
  have hΦm : Measurable Φ := by
    rw [hΦ]
    refine (ENNReal.measurable_ofReal.comp
      ((((measurable_fst.comp measurable_snd).sub_const w).norm.pow_const 2).div_const _)).add ?_
    exact Measurable.ite (measurable_fst (measurableSet_singleton y)) measurable_const measurable_const
  have h0 : ((4 * P.B0 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have htop : ((4 * P.B0 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  -- one step
  have h1 : ∀ N' ∈ noiseN3, ∀ q : StState E,
      ((4 * P.B0 : ℕ) : ℝ≥0∞)⁻¹ * (stageStepN P).ecostN N' φ (octBill φ ψs) q +
        ∫⁻ q', Φ q' ∂((stageStepN P).olawN N' φ q) ≤ Φ q + ENNReal.ofReal Cs := by
    intro N' hN' q
    by_cases hq : q.1 = y
    · have hcost : ((4 * P.B0 : ℕ) : ℝ≥0∞)⁻¹ * (stageStepN P).ecostN N' φ (octBill φ ψs) q ≤
          ENNReal.ofReal (smoothed φ P.s (q.1 + q.2.1) - ψs) :=
        calc ((4 * P.B0 : ℕ) : ℝ≥0∞)⁻¹ * (stageStepN P).ecostN N' φ (octBill φ ψs) q
            ≤ ((4 * P.B0 : ℕ) : ℝ≥0∞)⁻¹ * (((4 * P.B0 : ℕ) : ℝ≥0∞) *
                ENNReal.ofReal (smoothed φ P.s (q.1 + q.2.1) - ψs)) :=
              mul_le_mul_right (stageStepN_ecostN_le P hF.convex hL.le hφ hF.lower q) _
          _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]
      have hΦstep : ∫⁻ q', Φ q' ∂((stageStepN P).olawN N' φ q) =
          ∫⁻ ω, ∫⁻ z, ENNReal.ofReal (‖stepXN P (q, ω) (fixedHist φ (stepPtN P) (4 * P.B0) (q, ω) z) - w‖ ^ 2 /
            (2 * (P.h / 2))) ∂noiseOf N' ∂seedLaw E P.B0 := by
        unfold stageStepN
        rw [lintegral_olawN_fixedRead (seedLaw E P.B0) (4 * P.B0) (measurable_stepPtN P)
          (measurable_stepNextN P) hφm q hΦm]
        refine lintegral_congr fun ω => lintegral_congr fun z => ?_
        rw [hΦ]
        show ENNReal.ofReal (‖stepXN P (q, ω) (fixedHist φ (stepPtN P) (4 * P.B0) (q, ω) z) - w‖ ^ 2 /
          (2 * (P.h / 2))) + (if q.1 = y then (0 : ℝ≥0∞) else ⊤) = _
        simp only [hq, ↓reduceIte, add_zero]
      have hΦq : Φ q = ENNReal.ofReal (‖q.2.1 - w‖ ^ 2 / (2 * (P.h / 2))) := by
        rw [hΦ]
        show ENNReal.ofReal (‖q.2.1 - w‖ ^ 2 / (2 * (P.h / 2))) + (if q.1 = y then (0 : ℝ≥0∞) else ⊤) = _
        simp only [hq, ↓reduceIte, add_zero]
      have hst := lintegral_stepXN_dist P hL hφ hs hfin hB hh hN' q w
      have hy : q.1 + q.2.1 = y + q.2.1 := by rw [hq]
      rw [hy] at hcost hst
      have hQ : 0 ≤ (‖(1 - (2 * P.TB)⁻¹) • q.2.1 - w - (P.h / 2) • steinGrad φ P.s (y + q.2.1)‖ ^ 2 +
            (P.h / 2) ^ 2 / P.B0 * (∫ W, ‖pairEst P φ (y + q.2.1) W - steinGrad φ P.s (y + q.2.1)‖ ^ 2
              ∂stdGaussian E + P.κ ^ 2 * Module.finrank ℝ E * (1 + D4 / (32 * P.B0)))) / (2 * (P.h / 2)) :=
        div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
          (add_nonneg (integral_nonneg fun _ => sq_nonneg _)
            (mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
              (add_nonneg zero_le_one (div_nonneg D4_pos.le (by positivity))))))) h2h.le
      rw [hΦstep, hΦq]
      calc ((4 * P.B0 : ℕ) : ℝ≥0∞)⁻¹ * (stageStepN P).ecostN N' φ (octBill φ ψs) q + _
          ≤ ENNReal.ofReal (smoothed φ P.s (y + q.2.1) - ψs) + _ := add_le_add hcost hst
        _ = _ := (ENNReal.ofReal_add (sub_nonneg.2 (le_smoothed hL.le hφ hF.lower _ _)) hQ).symm
        _ ≤ ENNReal.ofReal (‖q.2.1 - w‖ ^ 2 / (2 * (P.h / 2)) + Cs) :=
            ENNReal.ofReal_le_ofReal (by rw [hCs]; exact step_realN hR hF y q.2.1 w)
        _ = _ := ENNReal.ofReal_add (div_nonneg (sq_nonneg _) h2h.le) hCs0
    · have hΦq : Φ q = ⊤ := by
        rw [hΦ]
        show ENNReal.ofReal (‖q.2.1 - w‖ ^ 2 / (2 * (P.h / 2))) + (if q.1 = y then (0 : ℝ≥0∞) else ⊤) = ⊤
        simp only [hq, ↓reduceIte, add_top]
      rw [hΦq, top_add]
      exact le_top
  -- the stage
  have hpot := iter_potentialN (stageStepN P) shiftClosed_noiseN3 hφm hb hΦm (ENNReal.inv_ne_top.2 h0)
    (ENNReal.ofReal Cs) h1 (nstepsN P) N hN (stageInit y)
  have hΦ0 : Φ (stageInit y) = ENNReal.ofReal (‖w‖ ^ 2 / (2 * (P.h / 2))) := by
    rw [hΦ]
    show ENNReal.ofReal (‖(0 : E) - w‖ ^ 2 / (2 * (P.h / 2))) + (if y = y then (0 : ℝ≥0∞) else ⊤) = _
    simp only [↓reduceIte, add_zero, zero_sub, norm_neg]
  rw [hΦ0] at hpot
  have hE : (stageN P).ecostN N φ (octBill φ ψs) y =
      (iter (stageStepN P) (nstepsN P)).ecostN N φ (octBill φ ψs) (stageInit y) := by
    unfold stageN
    rw [ecostN_pure_andThen hφm hb measurable_stageInit _ y,
      ecostN_andThen_pure hφm hb _ (measurable_stageOutN P)]
  have hle : ((4 * P.B0 : ℕ) : ℝ≥0∞)⁻¹ * (stageN P).ecostN N φ (octBill φ ψs) y ≤
      ENNReal.ofReal (‖w‖ ^ 2 / (2 * (P.h / 2))) + (nstepsN P : ℝ≥0∞) * ENNReal.ofReal Cs := by
    rw [hE]
    exact le_trans le_self_add hpot
  have hE2 : (stageN P).ecostN N φ (octBill φ ψs) y =
      ((4 * P.B0 : ℕ) : ℝ≥0∞) * (((4 * P.B0 : ℕ) : ℝ≥0∞)⁻¹ * (stageN P).ecostN N φ (octBill φ ψs) y) := by
    rw [← mul_assoc, ENNReal.mul_inv_cancel h0 htop, one_mul]
  have hX : 0 ≤ ‖w‖ ^ 2 / (2 * (P.h / 2)) := div_nonneg (sq_nonneg _) h2h.le
  have hNC : 0 ≤ (nstepsN P : ℝ) * Cs := mul_nonneg (Nat.cast_nonneg _) hCs0
  have h4B : (0 : ℝ) ≤ ((4 * P.B0 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hC' : 0 ≤ smoothed φ P.s (y + w) - ψs + 3 / 10 * ‖w‖ ^ 2 / P.γ + P.G / (3 * P.C0) :=
    add_nonneg (add_nonneg hfw (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hγ.le))
      (div_nonneg hR.pos_G.le (by positivity))
  have hplays : (nstepsN P : ℝ) * ((4 * P.B0 : ℕ) : ℝ) ≤ stagePlaysN P := by
    have := stageN_bound_le (E := E) P
    rw [stageN_bound] at this
    exact_mod_cast this
  have hcoef := stage_coef_le (by exact_mod_cast stage_M_ge hR) ha hγ hh2 (Nat.cast_nonneg _) (stageN_hN hR)
    (sq_nonneg ‖w‖)
  have hreal : ((4 * P.B0 : ℕ) : ℝ) * (‖w‖ ^ 2 / (2 * (P.h / 2)) + nstepsN P * Cs) ≤
      stagePlaysN P * (smoothed φ P.s (y + w) - ψs + 3 / 10 * ‖w‖ ^ 2 / P.γ + P.G / (3 * P.C0)) :=
    calc ((4 * P.B0 : ℕ) : ℝ) * (‖w‖ ^ 2 / (2 * (P.h / 2)) + nstepsN P * Cs)
        ≤ ((4 * P.B0 : ℕ) : ℝ) * (nstepsN P * (smoothed φ P.s (y + w) - ψs + 3 / 10 * ‖w‖ ^ 2 / P.γ +
            P.G / (3 * P.C0))) := by
          refine mul_le_mul_of_nonneg_left ?_ h4B
          rw [hCs]
          linarith
      _ = (nstepsN P * ((4 * P.B0 : ℕ) : ℝ)) *
          (smoothed φ P.s (y + w) - ψs + 3 / 10 * ‖w‖ ^ 2 / P.γ + P.G / (3 * P.C0)) := by ring
      _ ≤ stagePlaysN P * (smoothed φ P.s (y + w) - ψs + 3 / 10 * ‖w‖ ^ 2 / P.γ + P.G / (3 * P.C0)) :=
          mul_le_mul_of_nonneg_right hplays hC'
  rw [hE2]
  calc ((4 * P.B0 : ℕ) : ℝ≥0∞) * (((4 * P.B0 : ℕ) : ℝ≥0∞)⁻¹ * (stageN P).ecostN N φ (octBill φ ψs) y)
      ≤ ((4 * P.B0 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (‖w‖ ^ 2 / (2 * (P.h / 2))) +
          (nstepsN P : ℝ≥0∞) * ENNReal.ofReal Cs) := mul_le_mul_right hle _
    _ = ENNReal.ofReal (((4 * P.B0 : ℕ) : ℝ) * (‖w‖ ^ 2 / (2 * (P.h / 2)) + nstepsN P * Cs)) := by
        rw [ENNReal.ofReal_mul h4B, ENNReal.ofReal_add hX hNC, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (stagePlaysN P *
          (smoothed φ P.s (y + w) - ψs + 3 / 10 * ‖w‖ ^ 2 / P.γ + P.G / (3 * P.C0))) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = (stagePlaysN P : ℝ≥0∞) *
          ENNReal.ofReal (smoothed φ P.s (y + w) - ψs + 3 / 10 * ‖w‖ ^ 2 / P.γ + P.G / (3 * P.C0)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end Cost

end

end BcoDim.Oct30.Stage.N3
