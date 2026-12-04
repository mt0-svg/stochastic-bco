/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Probability.Median.SpecVote
public import BcoDim.Lib.Probability.Median.Vote
public import BcoDim.Lib.Probability.Median.Count
public import BcoDim.Lib.Convex.Clip

/-!
# The vote with its probability

Each point is within `2 t₀^{1/2}` of `Y` with probability at least `3/4` (Markov's inequality on
the square of the distance). Off an event of probability at most `exp (-m/8)`, fewer than half of
the points lie farther than `2 t₀^{1/2}` from `Y` (`MedianCountSpec`). On the complement the
deterministic vote (`VoteSpec`) and the radial clip (`ClipBallSpec`) keep the clipped vote within
`6 t₀^{1/2}` of `Y`. The clipped vote is within `2ρ` of `Y` for every outcome.
-/

public section

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib

namespace VoteProbAux

/-- Markov's inequality on the square: a point with `E ‖η - Y‖² ≤ t₀` is farther than `r` from
`Y` with probability at most `1/4` when `r² = 4 t₀`. -/
private lemma prob_far_le_quarter {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] {η : Ω → E} {Y : E} {r t₀ : ℝ} (hr : 0 < r)
    (hint : Integrable (fun ω => ‖η ω - Y‖ ^ 2) μ) (hmom : ∫ ω, ‖η ω - Y‖ ^ 2 ∂μ ≤ t₀)
    (hrt : r ^ 2 = 4 * t₀) (ht₀ : 0 < t₀) :
    μ.real {ω | r < ‖η ω - Y‖} ≤ 1 / 4 := by
  have hnn : 0 ≤ᵐ[μ] fun ω => ‖η ω - Y‖ ^ 2 := ae_of_all _ fun ω => sq_nonneg _
  have hM : r ^ 2 * μ.real {ω | r ^ 2 ≤ ‖η ω - Y‖ ^ 2} ≤ ∫ ω, ‖η ω - Y‖ ^ 2 ∂μ :=
    mul_meas_ge_le_integral_of_nonneg hnn hint (r ^ 2)
  have hsub : {ω | r < ‖η ω - Y‖} ⊆ {ω | r ^ 2 ≤ ‖η ω - Y‖ ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact pow_le_pow_left₀ hr.le hω.le 2
  have h1 : μ.real {ω | r < ‖η ω - Y‖} ≤ μ.real {ω | r ^ 2 ≤ ‖η ω - Y‖ ^ 2} :=
    measureReal_mono hsub
  have h2 : 4 * t₀ * μ.real {ω | r ^ 2 ≤ ‖η ω - Y‖ ^ 2} ≤ t₀ := by
    rw [← hrt]
    linarith
  have h3 : t₀ * (4 * μ.real {ω | r ^ 2 ≤ ‖η ω - Y‖ ^ 2}) ≤ t₀ * 1 := by
    calc t₀ * (4 * μ.real {ω | r ^ 2 ≤ ‖η ω - Y‖ ^ 2})
        = 4 * t₀ * μ.real {ω | r ^ 2 ≤ ‖η ω - Y‖ ^ 2} := by ring
      _ ≤ t₀ := h2
      _ = t₀ * 1 := by ring
  have h4 := le_of_mul_le_mul_left h3 ht₀
  linarith

/-- Preimages of a measurable set under independent variables are independent events. -/
private lemma iIndepSet_preimage {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {m : ℕ} {ξ : Fin m → Ω → E} (hind : iIndepFun ξ μ) {B : Set E}
    (hB : MeasurableSet B) :
    iIndepSet (fun i => ξ i ⁻¹' B) μ := by
  rw [iIndepSet_iff_iIndep]
  have h := (iIndepFun_iff_iIndep (fun _ : Fin m => (inferInstance : MeasurableSpace E)) ξ μ).1
    hind
  refine iIndep_of_iIndep_of_le h fun i => MeasurableSpace.generateFrom_le ?_
  intro t ht
  rw [Set.mem_singleton_iff] at ht
  rw [ht]
  exact MeasurableSpace.measurableSet_comap.2 ⟨B, hB, rfl⟩

open Classical in
/-- The vote's rule has a majority point when some point has more than half of the points
within `R` of it, and the point it returns is that majority point. -/
private lemma voteRule_majority {E : Type} [NormedAddCommGroup E] {m : ℕ} (R : ℝ)
    (ξ : Fin m → E)
    (h : (Finset.univ.filter (fun i => (m : ℝ) / 2 <
      ((Finset.univ.filter (fun j => ‖ξ j - ξ i‖ ≤ R)).card : ℝ))).Nonempty) :
    ∃ i, voteRule R ξ = ξ i ∧
      (m : ℝ) / 2 < ((Finset.univ.filter (fun j => ‖ξ j - ξ i‖ ≤ R)).card : ℝ) := by
  refine ⟨_, ?_, (Finset.mem_filter.1 (Finset.min'_mem _ h)).2⟩
  rw [voteRule, dite_eq_left]

/-- The deterministic vote: a majority of the points within `r` of `Y` makes the clipped vote
within `3 r` of `Y`, for the rule with radius `2 r`. -/
private lemma voteRule_clip_dist_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {R r ρ : ℝ} (Y : E) (ξ : Fin m → E) (hR : R = 2 * r) (hr : 0 ≤ r) (hρ : ‖Y‖ ≤ ρ)
    (hmaj : (m : ℝ) / 2 < ((Finset.univ.filter (fun j => ‖ξ j - Y‖ ≤ r)).card : ℝ)) :
    ‖clipBall ρ (voteRule R ξ) - Y‖ ≤ 3 * r := by
  subst hR
  have hρ0 : 0 ≤ ρ := (norm_nonneg Y).trans hρ
  obtain ⟨⟨i0, hi0⟩, hall⟩ := exists_majority_ball_and_norm_sub_le E m ξ Y r hr hmaj
  have hne : (Finset.univ.filter (fun i => (m : ℝ) / 2 <
      ((Finset.univ.filter (fun j => ‖ξ j - ξ i‖ ≤ 2 * r)).card : ℝ))).Nonempty :=
    ⟨i0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi0⟩⟩
  obtain ⟨i, hv, hmi⟩ := voteRule_majority (2 * r) ξ hne
  rw [hv]
  have h1 := hall i hmi
  have h2 := (norm_clipBall_le_and_norm_sub_le E ρ (ξ i) Y hρ0 hρ).2
  linarith

end VoteProbAux

open VoteProbAux

open Classical in
/-- The vote with its probability: off `exp (-m/8)` the clipped vote is within `6 t₀^{1/2}` of
`Y`, and it is always within `2ρ` of `Y`. -/
theorem measureReal_voteRule_dev_gt_le_exp : VoteProbSpec := by
  intro Ω _ μ _ E _ _ _ _ m ξ Y t₀ ρ ht₀ hYρ hξ hind hint hmom
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = 2 * Real.sqrt t₀ := ⟨_, rfl⟩
  have hs : 0 < Real.sqrt t₀ := Real.sqrt_pos.2 ht₀
  have hr0 : 0 < r := by
    rw [hr_def]
    linarith
  have hrsq : r ^ 2 = 4 * t₀ := by
    rw [hr_def, mul_pow, Real.sq_sqrt ht₀.le]
    norm_num
  have hR : 4 * Real.sqrt t₀ = 2 * r := by
    rw [hr_def]
    ring
  have h6 : 6 * Real.sqrt t₀ = 3 * r := by
    rw [hr_def]
    ring
  refine ⟨?_, ?_⟩
  · have hcont : Continuous fun x : E => ‖x - Y‖ := by fun_prop
    have hB : MeasurableSet {x : E | r < ‖x - Y‖} :=
      measurableSet_lt measurable_const hcont.measurable
    have hA : iIndepSet (fun i => ξ i ⁻¹' {x : E | r < ‖x - Y‖}) μ :=
      iIndepSet_preimage hind hB
    have hp : ∀ i, μ.real (ξ i ⁻¹' {x : E | r < ‖x - Y‖}) ≤ 1 / 4 :=
      fun i => prob_far_le_quarter hr0 (hint i) (hmom i) hrsq ht₀
    have hcount := measureReal_half_le_card_le_exp Ω μ m (fun i => ξ i ⁻¹' {x : E | r < ‖x - Y‖})
      (fun i => hξ i hB) hA hp
    have hsub : {ω | 6 * Real.sqrt t₀ <
        ‖clipBall ρ (voteRule (4 * Real.sqrt t₀) (fun i => ξ i ω)) - Y‖} ⊆
        {ω | (m : ℝ) / 2 ≤
          ((Finset.univ.filter (fun i => ω ∈ ξ i ⁻¹' {x : E | r < ‖x - Y‖})).card : ℝ)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      by_contra hcon
      rw [not_le] at hcon
      have hsplit : (Finset.univ.filter (fun i => ω ∈ ξ i ⁻¹' {x : E | r < ‖x - Y‖})).card +
          (Finset.univ.filter (fun i => ¬ (ω ∈ ξ i ⁻¹' {x : E | r < ‖x - Y‖}))).card = m := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
      have hsplitR : ((Finset.univ.filter (fun i => ω ∈ ξ i ⁻¹' {x : E | r < ‖x - Y‖})).card : ℝ) +
          ((Finset.univ.filter (fun i => ¬ (ω ∈ ξ i ⁻¹' {x : E | r < ‖x - Y‖}))).card : ℝ) =
            (m : ℝ) := by
        exact_mod_cast hsplit
      have hsub2 : Finset.univ.filter (fun i => ¬ (ω ∈ ξ i ⁻¹' {x : E | r < ‖x - Y‖})) ⊆
          Finset.univ.filter (fun i => ‖ξ i ω - Y‖ ≤ r) := by
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        obtain ⟨-, hi⟩ := hi
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_lt] at hi
        exact ⟨Finset.mem_univ _, hi⟩
      have hcardR : ((Finset.univ.filter (fun i => ¬ (ω ∈ ξ i ⁻¹' {x : E | r < ‖x - Y‖}))).card :
          ℝ) ≤ ((Finset.univ.filter (fun i => ‖ξ i ω - Y‖ ≤ r)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub2
      have hmaj : (m : ℝ) / 2 < ((Finset.univ.filter (fun i => ‖ξ i ω - Y‖ ≤ r)).card : ℝ) := by
        linarith
      have hdet := voteRule_clip_dist_le (R := 4 * Real.sqrt t₀) (r := r) (ρ := ρ) Y
        (fun i => ξ i ω) hR hr0.le hYρ hmaj
      linarith
    exact (measureReal_mono hsub).trans hcount
  · intro ω
    have hρ0 : 0 ≤ ρ := (norm_nonneg Y).trans hYρ
    have h1 := (norm_clipBall_le_and_norm_sub_le E ρ (voteRule (4 * Real.sqrt t₀) (fun i => ξ i ω))
      Y hρ0 hYρ).1
    have h2 := norm_sub_le (clipBall ρ (voteRule (4 * Real.sqrt t₀) (fun i => ξ i ω))) Y
    linarith

end BcoDim.Lib
