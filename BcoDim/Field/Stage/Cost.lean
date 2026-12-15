/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Stage.Step
public import BcoDim.Stage.N3.Cost
public import BcoDim.Lib.Bandit.Field.Calculus

@[expose] public section

/-!
# The bill of the field stage

The bill of the field stage (`stageF`), the cost field of `StageSpecAtF`: for every oracle of the field class, the
mean bill of a stage from `y` is at most `stagePlaysN P · (f̂(y + w) - ψ⋆ + (3/10)‖w‖²/γ + G/(3 C₀))` for every `w`
(`stageF_ecostF_le`), the bound of `stageN_ecostN_le`.

A play of a stage pair at `c + x ± s W` and a play of a calibration pair at `c + x + s W'` are both billed
`f̂(c + x) - ψ⋆` on average over the direction (`lintegral_bill_stepPtF`),
so a step of `4 B₀` plays costs at most `4 B₀ (f̂(c + x) - ψ⋆)` (`stageStepF_ecostF_le`), whatever the oracle. The
potential `‖x - w‖²/(2h')` then runs as for `stageN`, with the second moment of a field step (`lintegral_cXF_dist`,
measurement factor `1 + 1/6`) in place of the N3 one (`step_realF`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage.N3

open BcoDim BcoDim.Count BcoDim.Lib.Bandit.Machine BcoDim.Stage

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-! ### The bill of a step -/

section Bill

/-- The two signs of play `r < 4` of a block: a stage play (`±1`, `0`) or a calibration play (`0`, `1`). -/
theorem sgn_cases (b : Bool) {r : ℕ} (hr : r < 4) :
    (playSgn b r = 1 ∧ calSgn b r = 0) ∨ (playSgn b r = -1 ∧ calSgn b r = 0) ∨
      (playSgn b r = 0 ∧ calSgn b r = 1) := by
  interval_cases r <;> cases b <;> simp [playSgn, calSgn]

variable (P : OctParams)

/-- The mean bill of play `t < 4 B₀` of a field step from `q`: `f̂(c + x) - ψ⋆`, a stage play and a calibration play
alike. -/
theorem lintegral_bill_stepPtF {φ : E → ℝ} {ψs L : ℝ} (hL : 0 ≤ L) (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    (hlow : ∀ y, ψs ≤ φ y) (q : StState E) {t : ℕ} (ht : t < 4 * P.B0) :
    ∫⁻ ω, octBill φ ψs (stepPtF P t (q, ω)) ∂seedLawF E P.B0 = ENNReal.ofReal (smoothed φ P.s (q.1 + q.2.1) - ψs) := by
  have hb : Measurable (octBill φ ψs) :=
    ENNReal.measurable_ofReal.comp ((continuous_of_lip hφ).measurable.sub_const ψs)
  have hj : t / 4 < P.B0 := by omega
  have hj1 : t / 4 < P.B0 + 1 := by omega
  have hm : Measurable fun ω : SeedF E P.B0 => octBill φ ψs (stepPtF P t (q, ω)) :=
    hb.comp ((measurable_stepPtF P t).comp (measurable_const.prodMk measurable_id))
  set f := ENNReal.ofReal (smoothed φ P.s (q.1 + q.2.1) - ψs)
  have hc : ∀ c : Fin P.B0 → Bool, ∫⁻ V, ∫⁻ W', octBill φ ψs (stepPtF P t (q, ((c, V), W')))
      ∂(Measure.pi fun _ : Fin P.B0 => stdGaussian E) ∂(Measure.pi fun _ : Fin (P.B0 + 1) => stdGaussian E) = f := by
    intro c
    obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = playSgn (coinOf c (t / 4)) (t % 4) := ⟨_, rfl⟩
    obtain ⟨σ', hσ'⟩ : ∃ σ' : ℝ, σ' = calSgn (coinOf c (t / 4)) (t % 4) := ⟨_, rfl⟩
    have e : ∀ (V : Fin (P.B0 + 1) → E) (W' : Fin P.B0 → E), stepPtF P t (q, ((c, V), W')) =
        q.1 + q.2.1 + (σ * P.s) • V ⟨t / 4, hj1⟩ + (σ' * P.s) • W' ⟨t / 4, hj⟩ := fun V W' => by
      simp only [stepPtF, dirOf, hj, hj1, ↓reduceDIte, hσ, hσ']
    simp_rw [e]
    rcases sgn_cases (coinOf c (t / 4)) (Nat.mod_lt t (by norm_num : 4 > 0)) with h | h | h
    · rw [← hσ, ← hσ'] at h
      simp only [h.2, zero_mul, zero_smul, add_zero, lintegral_const, measure_univ, mul_one]
      rw [lintegral_comp_eval_pi (stdGaussian E) (F := fun v => octBill φ ψs (q.1 + q.2.1 + (σ * P.s) • v))
        (hb.comp (measurable_const.add (measurable_id.const_smul _))) ⟨t / 4, hj1⟩]
      exact lintegral_bill_play hL hφ hlow (Or.inl (by rw [h.1, one_mul])) _
    · rw [← hσ, ← hσ'] at h
      simp only [h.2, zero_mul, zero_smul, add_zero, lintegral_const, measure_univ, mul_one]
      rw [lintegral_comp_eval_pi (stdGaussian E) (F := fun v => octBill φ ψs (q.1 + q.2.1 + (σ * P.s) • v))
        (hb.comp (measurable_const.add (measurable_id.const_smul _))) ⟨t / 4, hj1⟩]
      exact lintegral_bill_play hL hφ hlow (Or.inr (by rw [h.1, neg_one_mul])) _
    · rw [← hσ, ← hσ'] at h
      simp only [h.1, h.2, zero_mul, zero_smul, add_zero, one_mul]
      have hin : ∀ V : Fin (P.B0 + 1) → E, ∫⁻ W', octBill φ ψs (q.1 + q.2.1 + P.s • W' ⟨t / 4, hj⟩)
          ∂(Measure.pi fun _ : Fin P.B0 => stdGaussian E) = f := fun V => by
        rw [lintegral_comp_eval_pi (stdGaussian E) (F := fun v => octBill φ ψs (q.1 + q.2.1 + P.s • v))
          (hb.comp (measurable_const.add (measurable_id.const_smul _))) ⟨t / 4, hj⟩]
        exact lintegral_bill_play hL hφ hlow (Or.inl rfl) _
      rw [lintegral_congr hin, lintegral_const, measure_univ, mul_one]
  have hm2 : Measurable fun cv : (Fin P.B0 → Bool) × (Fin (P.B0 + 1) → E) =>
      ∫⁻ W', octBill φ ψs (stepPtF P t (q, (cv, W'))) ∂(Measure.pi fun _ : Fin P.B0 => stdGaussian E) :=
    (hm.comp measurable_id).lintegral_prod_right'
  rw [seedLawF, lintegral_prod _ hm.aemeasurable, seedLaw, lintegral_prod _ hm2.aemeasurable]
  simp_rw [hc]
  rw [lintegral_const, measure_univ, mul_one]

/-- The mean bill of a field step: `4 B₀ (f̂(c + x) - ψ⋆)`, against every oracle. -/
theorem stageStepF_ecostF_le {φ : E → ℝ} {ψs L : ℝ} (hL : 0 ≤ L) (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    (hlow : ∀ y, ψs ≤ φ y) (O : ROracle E) (q : StState E) :
    (stageStepF P).ecostF O (octBill φ ψs) q ≤
      ((4 * P.B0 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (smoothed φ P.s (q.1 + q.2.1) - ψs) := by
  have hb : Measurable (octBill φ ψs) :=
    ENNReal.measurable_ofReal.comp ((continuous_of_lip hφ).measurable.sub_const ψs)
  unfold stageStepF
  rw [fixedRead_ecostF (seedLawF E P.B0) (4 * P.B0) (measurable_stepPtF P) (measurable_stepNextF P) hb q,
    lintegral_finsetSum (f := fun t ω => octBill φ ψs (stepPtF P t (q, ω))) _
      fun t _ => hb.comp ((measurable_stepPtF P t).comp (measurable_const.prodMk measurable_id))]
  rw [Finset.sum_congr rfl fun t ht => lintegral_bill_stepPtF P hL hφ hlow q (Finset.mem_range.1 ht),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Bill

/-! ### The bill of a stage -/

section Cost

variable {P : OctParams}

/-- One field step in real numbers at `h' = h/2` and `a' = 1/(2 T_B)`:
`f̂(y + x) - ψ⋆ + E ‖x' - w‖²/(2h') ≤ ‖x - w‖²/(2h') + C⋆`, with
`C⋆ = f̂(y + w) - ψ⋆ + ‖w‖²/(γ(4 - 3a')) + G/(3 C₀)` (`step_realN` with the measurement factor `1 + 1/6`). -/
theorem step_realF {φ : E → ℝ} {ψs : ℝ} {Kout : Set E} (hR : RegimeCore P)
    (hF : StageFrame P φ ψs Kout) (y x w : E) :
    smoothed φ P.s (y + x) - ψs + (‖(1 - (2 * P.TB)⁻¹) • x - w - (P.h / 2) • steinGrad φ P.s (y + x)‖ ^ 2 +
        (P.h / 2) ^ 2 / P.B0 * (∫ W, ‖pairEst P φ (y + x) W - steinGrad φ P.s (y + x)‖ ^ 2 ∂stdGaussian E +
          P.κ ^ 2 * Module.finrank ℝ E * (1 + 1 / 6))) / (2 * (P.h / 2)) ≤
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
        P.κ ^ 2 * P.n * (1 + 1 / 6)))
    ha0 ha1 (half_pos (stage_h_pos hR)) (stage_γ_pos hR) (stageN_a_eq P) hconv hg
  have hc := stageN_const_le hR hCL hV (le_refl (1 / 6 : ℝ))
  linarith

/-- **The bill of the field stage**, the cost field of `StageSpecAtF`: against every oracle of the field class, the
mean bill of a stage from `y` is at most `stagePlaysN P · (f̂(y + w) - ψ⋆ + (3/10)‖w‖²/γ + G/(3 C₀))` for every
`w`. -/
theorem stageF_ecostF_le {φ : E → ℝ} {ψs : ℝ} {Kout : Set E} (hR : RegimeCore P)
    (hF : StageFrame P φ ψs Kout) {O : ROracle E} {ℓ : ℝ} (hO : StageOracleF O φ ℓ) (y w : E) :
    (stageF P).ecostF O (octBill φ ψs) y ≤ (stagePlaysN P : ℝ≥0∞) *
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
  have h1 : ∀ q : StState E,
      ((4 * P.B0 : ℕ) : ℝ≥0∞)⁻¹ * (stageStepF P).ecostF O (octBill φ ψs) q +
        ∫⁻ q', Φ q' ∂((stageStepF P).olawF O q) ≤ Φ q + ENNReal.ofReal Cs := by
    intro q
    by_cases hq : q.1 = y
    · have hcost : ((4 * P.B0 : ℕ) : ℝ≥0∞)⁻¹ * (stageStepF P).ecostF O (octBill φ ψs) q ≤
          ENNReal.ofReal (smoothed φ P.s (q.1 + q.2.1) - ψs) :=
        calc ((4 * P.B0 : ℕ) : ℝ≥0∞)⁻¹ * (stageStepF P).ecostF O (octBill φ ψs) q
            ≤ ((4 * P.B0 : ℕ) : ℝ≥0∞)⁻¹ * (((4 * P.B0 : ℕ) : ℝ≥0∞) *
                ENNReal.ofReal (smoothed φ P.s (q.1 + q.2.1) - ψs)) :=
              mul_le_mul_right (stageStepF_ecostF_le P hL.le hφ hF.lower O q) _
          _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]
      have hΦstep : ∫⁻ q', Φ q' ∂((stageStepF P).olawF O q) =
          ∫⁻ ζ, ENNReal.ofReal (‖cXF P O q ζ - w‖ ^ 2 / (2 * (P.h / 2))) ∂cinLawF E O P.B0 := by
        rw [lintegral_olawF_stageStepF P O q hΦm]
        refine lintegral_congr fun ζ => ?_
        rw [hΦ]
        show ENNReal.ofReal (‖cXF P O q ζ - w‖ ^ 2 / (2 * (P.h / 2))) + (if q.1 = y then (0 : ℝ≥0∞) else ⊤) = _
        simp only [hq, ↓reduceIte, add_zero]
      have hΦq : Φ q = ENNReal.ofReal (‖q.2.1 - w‖ ^ 2 / (2 * (P.h / 2))) := by
        rw [hΦ]
        show ENNReal.ofReal (‖q.2.1 - w‖ ^ 2 / (2 * (P.h / 2))) + (if q.1 = y then (0 : ℝ≥0∞) else ⊤) = _
        simp only [hq, ↓reduceIte, add_zero]
      have hst := lintegral_cXF_dist P hO hL hφ hs hfin hB hh q w
      have hy : q.1 + q.2.1 = y + q.2.1 := by rw [hq]
      rw [hy] at hcost hst
      have hQ : 0 ≤ (‖(1 - (2 * P.TB)⁻¹) • q.2.1 - w - (P.h / 2) • steinGrad φ P.s (y + q.2.1)‖ ^ 2 +
            (P.h / 2) ^ 2 / P.B0 * (∫ W, ‖pairEst P φ (y + q.2.1) W - steinGrad φ P.s (y + q.2.1)‖ ^ 2
              ∂stdGaussian E + P.κ ^ 2 * Module.finrank ℝ E * (1 + 1 / 6))) / (2 * (P.h / 2)) :=
        div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
          (add_nonneg (integral_nonneg fun _ => sq_nonneg _)
            (mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (by norm_num))))) h2h.le
      rw [hΦstep, hΦq]
      calc ((4 * P.B0 : ℕ) : ℝ≥0∞)⁻¹ * (stageStepF P).ecostF O (octBill φ ψs) q + _
          ≤ ENNReal.ofReal (smoothed φ P.s (y + q.2.1) - ψs) + _ := add_le_add hcost hst
        _ = _ := (ENNReal.ofReal_add (sub_nonneg.2 (le_smoothed hL.le hφ hF.lower _ _)) hQ).symm
        _ ≤ ENNReal.ofReal (‖q.2.1 - w‖ ^ 2 / (2 * (P.h / 2)) + Cs) :=
            ENNReal.ofReal_le_ofReal (by rw [hCs]; exact step_realF hR hF y q.2.1 w)
        _ = _ := ENNReal.ofReal_add (div_nonneg (sq_nonneg _) h2h.le) hCs0
    · have hΦq : Φ q = ⊤ := by
        rw [hΦ]
        show ENNReal.ofReal (‖q.2.1 - w‖ ^ 2 / (2 * (P.h / 2))) + (if q.1 = y then (0 : ℝ≥0∞) else ⊤) = ⊤
        simp only [hq, ↓reduceIte, add_top]
      rw [hΦq, top_add]
      exact le_top
  -- the stage
  have hpot := iter_potentialF (stageStepF P) hb hΦm (ENNReal.inv_ne_top.2 h0) (ENNReal.ofReal Cs) h1
    (nstepsN P) (stageInit y)
  have hΦ0 : Φ (stageInit y) = ENNReal.ofReal (‖w‖ ^ 2 / (2 * (P.h / 2))) := by
    rw [hΦ]
    show ENNReal.ofReal (‖(0 : E) - w‖ ^ 2 / (2 * (P.h / 2))) + (if y = y then (0 : ℝ≥0∞) else ⊤) = _
    simp only [↓reduceIte, add_zero, zero_sub, norm_neg]
  rw [hΦ0] at hpot
  have hE : (stageF P).ecostF O (octBill φ ψs) y =
      (iter (stageStepF P) (nstepsN P)).ecostF O (octBill φ ψs) (stageInit y) := by
    unfold stageF
    rw [ecostF_pure_andThen hb measurable_stageInit _ y, ecostF_andThen_pure hb _ (measurable_stageOutN P)]
  have hle : ((4 * P.B0 : ℕ) : ℝ≥0∞)⁻¹ * (stageF P).ecostF O (octBill φ ψs) y ≤
      ENNReal.ofReal (‖w‖ ^ 2 / (2 * (P.h / 2))) + (nstepsN P : ℝ≥0∞) * ENNReal.ofReal Cs := by
    rw [hE]
    exact le_trans le_self_add hpot
  have hE2 : (stageF P).ecostF O (octBill φ ψs) y =
      ((4 * P.B0 : ℕ) : ℝ≥0∞) * (((4 * P.B0 : ℕ) : ℝ≥0∞)⁻¹ * (stageF P).ecostF O (octBill φ ψs) y) := by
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
  calc ((4 * P.B0 : ℕ) : ℝ≥0∞) * (((4 * P.B0 : ℕ) : ℝ≥0∞)⁻¹ * (stageF P).ecostF O (octBill φ ψs) y)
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

end BcoDim.Stage.N3
