/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Solve.Consts
public import BcoDim.Lib.Probability.Median.SpecVote
public import BcoDim.Lib.Probability.Median.VoteProb
public import BcoDim.Lib.Probability.Median.VoteMeas
public import BcoDim.Lib.Convex.ClipErr
public import BcoDim.Lib.Probability.Moments.Split
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The vote of the solve

The vote among `m` independent ends `ξ_j` with `E ‖ξ_j - Y‖² ≤ t₀`, projected on the ball of radius `ρ_v ≥ ‖Y‖`
(the solve proposition, items (b) and (c)): it stays within `2 ρ_v` of `Y`, it is within
`6 t₀^{1/2}` of `Y` off probability `e^{-m/8}` (`VoteProbSpec`), which is at most `n^{-5}/K` (when `t₀ ≤ 4 ρ_v²`; the
event is empty otherwise), and its mean square error is at most `36 t₀ + 4 ρ_v² e^{-m/8} ≤ 37 t₀ ≤ svA² t₀`.
-/

public section

open MeasureTheory ProbabilityTheory BcoDim.Lib

namespace BcoDim.Solve

variable {V : SolveParams} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The vote of the solve: measurable, within `2 ρ_v` of `Y`, of mean square error at most `svA² t₀`, and within
`6 t₀^{1/2}` of `Y` off probability `n^{-5}/K`. -/
theorem vote_facts (hV : V.Valid) (h37 : 37 ≤ V.svA ^ 2) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ξ : Fin V.msv → Ω → E) (Y : E) (hY : ‖Y‖ ≤ V.ρv) (hξ : ∀ j, Measurable (ξ j))
    (hind : iIndepFun ξ μ) (hint : ∀ j, Integrable (fun ω => ‖ξ j ω - Y‖ ^ 2) μ)
    (hsq : ∀ j, ∫ ω, ‖ξ j ω - Y‖ ^ 2 ∂μ ≤ V.t0) (v : Ω → E)
    (hv : ∀ ω, v ω = clipBall V.ρv (voteRule (4 * √V.t0) fun j => ξ j ω)) :
    Measurable v ∧ (∀ ω, ‖v ω - Y‖ ≤ 2 * V.ρv) ∧ ∫ ω, ‖v ω - Y‖ ^ 2 ∂μ ≤ V.svA ^ 2 * V.t0 ∧
      μ.real {ω | 6 * √V.t0 < ‖v ω - Y‖} ≤ 1 / (V.K * (V.n : ℝ) ^ 5) := by
  have hmeas : Measurable v := by
    have hfun : v = fun ω => clipBall V.ρv (voteRule (4 * √V.t0) fun j => ξ j ω) := funext hv
    have hg : Measurable (fun ω => fun j => ξ j ω) := measurable_pi_iff.2 hξ
    rw [hfun]
    exact (measurable_clipBall E V.ρv).comp ((measurable_voteRule E V.msv (4 * √V.t0)).comp hg)
  have hVP := measureReal_voteRule_dev_gt_le_exp Ω μ E V.msv ξ Y V.t0 V.ρv (t0_pos hV) hY hξ hind hint hsq
  have hbd : ∀ ω, ‖v ω - Y‖ ≤ 2 * V.ρv := by
    intro ω
    rw [hv ω]
    exact hVP.2 ω
  have hdev : μ.real {ω | 6 * √V.t0 < ‖v ω - Y‖} ≤ Real.exp (-(V.msv : ℝ) / 8) := by
    have hset : {ω | 6 * √V.t0 < ‖v ω - Y‖} =
        {ω | 6 * √V.t0 < ‖clipBall V.ρv (voteRule (4 * √V.t0) fun i => ξ i ω) - Y‖} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hv ω]
    rw [hset]
    exact hVP.1
  have hS : MeasurableSet {ω | 6 * √V.t0 < ‖v ω - Y‖} :=
    measurableSet_lt measurable_const ((hmeas.sub_const Y).norm)
  have hf : Measurable (fun ω => ‖v ω - Y‖ ^ 2) := ((hmeas.sub_const Y).norm).pow_const 2
  have hA : (0 : ℝ) ≤ 36 * V.t0 := mul_nonneg (by norm_num) (t0_pos hV).le
  have hint2 : ∫ ω, ‖v ω - Y‖ ^ 2 ∂μ ≤
      36 * V.t0 + (2 * V.ρv) ^ 2 * μ.real {ω | 6 * √V.t0 < ‖v ω - Y‖} :=
    integral_le_add_mul_measureReal Ω μ (fun ω => ‖v ω - Y‖ ^ 2) {ω | 6 * √V.t0 < ‖v ω - Y‖} (36 * V.t0)
      ((2 * V.ρv) ^ 2) hf hS hA (fun ω => sq_nonneg _) (fun ω => pow_le_pow_left₀ (norm_nonneg _) (hbd ω) 2)
      (fun ω hω => by
        have h1 : ‖v ω - Y‖ ≤ 6 * √V.t0 := by
          simp only [Set.mem_ofPred_eq, not_lt] at hω
          exact hω
        calc ‖v ω - Y‖ ^ 2 ≤ (6 * √V.t0) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = 36 * V.t0 := by rw [mul_pow, Real.sq_sqrt (t0_pos hV).le]; norm_num)
  have hmul : (2 * V.ρv) ^ 2 * μ.real {ω | 6 * √V.t0 < ‖v ω - Y‖} ≤
      (2 * V.ρv) ^ 2 * Real.exp (-(V.msv : ℝ) / 8) :=
    mul_le_mul_of_nonneg_left hdev (sq_nonneg _)
  have hsq4 : (2 * V.ρv) ^ 2 * Real.exp (-(V.msv : ℝ) / 8) = 4 * V.ρv ^ 2 * Real.exp (-(V.msv : ℝ) / 8) := by
    ring
  have hexp : 4 * V.ρv ^ 2 * Real.exp (-(V.msv : ℝ) / 8) ≤ V.t0 / (V.K * (V.n : ℝ) ^ 5) := vote_exp_le hV
  have hdivle : V.t0 / (V.K * (V.n : ℝ) ^ 5) ≤ V.t0 := div_le_self (t0_pos hV).le (one_le_Kn hV)
  have h37t : 37 * V.t0 ≤ V.svA ^ 2 * V.t0 := mul_le_mul_of_nonneg_right h37 (t0_pos hV).le
  refine ⟨hmeas, hbd, ?_, ?_⟩
  · linarith
  · by_cases hcase : V.t0 ≤ 4 * V.ρv ^ 2
    · exact le_trans hdev (exp_msv_le hV hcase)
    · have hcase' : 4 * V.ρv ^ 2 < V.t0 := not_le.mp hcase
      have hsq' : (2 * V.ρv) ^ 2 = 4 * V.ρv ^ 2 := by ring
      have hlt : 2 * V.ρv < √V.t0 := by
        rw [Real.lt_sqrt (by linarith [hV.ρv_pos])]
        linarith
      have hempty : {ω | 6 * √V.t0 < ‖v ω - Y‖} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 (fun ω hω => ?_)
        have h6 : 6 * √V.t0 < ‖v ω - Y‖ := hω
        have h0 := hbd ω
        linarith [Real.sqrt_nonneg V.t0]
      rw [hempty, measureReal_empty]
      positivity

end BcoDim.Solve
