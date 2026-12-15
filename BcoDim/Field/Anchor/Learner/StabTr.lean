/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Learner.StabTr
public import BcoDim.Field.Anchor.Learner.StabNet

@[expose] public section

/-!
# Theorem 3.3 of the paper, stability, under a field noise: the trace

The stopped trace process of `BcoDim/Anchor/Learner/StabTr.lean` on a setting under a field noise (`trYF`, `trFzF`),
its one-round bound in expectation through `LGSettingF.lintegral_freezeF` (the mean of the step under the noise law
of the round, `integral_trInc_leF`), and Markov's inequality (`Blk.measure_badTrace_leF`). The increments `trInc` and
the numbers of the Markov step are those of the N3 file.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace ENNReal NNReal

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Probability

namespace BcoDim.Anchor

open BcoDim.Width

variable {d : ℕ}

/-- The gate is decided at time `T`. -/
theorem measurableSet_gateRF (hRM : RunMeasF) (k : LGConst) (n : ℕ) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ)
    {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω) (T : ℕ) :
    MeasurableSet[G.F T] {ω | gateR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) T} := by
  have e : {ω | gateR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) T} = ⋂ r ∈ range (T + 1),
      ({ω | (anchorPar k d n).StabAB ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r)} ∩
        {ω | 1 ≤ r → (anchorPar k d n).StabC φ ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r)}) := by
    ext ω
    simp only [gateR, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, mem_range, Nat.lt_succ_iff]
  rw [e]
  refine Finset.measurableSet_biInter _ fun r hr => ?_
  have hrT : r ≤ T := Nat.lt_succ_iff.1 (mem_range.1 hr)
  have hm := (hRM k d n φ hφ σ Ω G r).mono (G.F.mono hrT) le_rfl
  refine (hm (measurableSet_stabAB _)).inter ?_
  by_cases h1 : 1 ≤ r
  · have e1 : {ω | 1 ≤ r → (anchorPar k d n).StabC φ ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r)} =
        {ω | (anchorPar k d n).StabC φ ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r)} := by
      ext ω
      simp [h1]
    rw [e1]
    exact hm (measurableSet_stabC _ hφ)
  · have e1 : {ω | 1 ≤ r → (anchorPar k d n).StabC φ ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r)} =
        Set.univ := by
      ext ω
      simp [h1]
    rw [e1]
    exact MeasurableSet.univ

/-! ## The stopped trace -/

section Process

variable (k : LGConst) (n : ℕ) (φ : Euc d → ℝ) (σ : ℝ) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω)

open Classical in
/-- The trace of the precision stopped at the first failure of the gate. -/
noncomputable def trYF (r : ℕ) (ω : Ω) : ℝ :=
  precTrace (anchorPar k d n).init.S + ∑ r' ∈ range r,
    (if gateR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) r' then
      trInc (anchorPar k d n) φ σ r' ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r') (G.U r' ω)
    else 0)

open Classical in
/-- The frozen form of the stopped trace one round later. -/
noncomputable def trFzF (r : ℕ) (x : Ω × (Euc d × ℝ)) : ℝ :=
  trYF k n φ σ G r x.1 +
    if gateR (anchorPar k d n) φ σ (G.wseq x.1) (G.zseq x.1) r then
      trInc (anchorPar k d n) φ σ r ((anchorPar k d n).run φ σ (G.wseq x.1) (G.zseq x.1) r) x.2
    else 0

theorem trY_succF (r : ℕ) (ω : Ω) : trYF k n φ σ G (r + 1) ω = trFzF k n φ σ G r (ω, G.U r ω) := by
  simp only [trYF, trFzF, sum_range_succ, add_assoc]

theorem trY_succ_of_not_gateF {r : ℕ} {ω : Ω} (h : ¬ gateR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) r) :
    trYF k n φ σ G (r + 1) ω = trYF k n φ σ G r ω := by
  rw [trY_succF]
  simp only [trFzF, h, ↓reduceIte, add_zero]

open Classical in
theorem measurable_trTermF (hRM : RunMeasF) {φ : Euc d → ℝ} (hφ : Continuous φ) (r : ℕ) :
    Measurable[G.F (r + 1)] (fun ω => if gateR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) r then
      trInc (anchorPar k d n) φ σ r ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r) (G.U r ω)
    else 0) := by
  have hpair : Measurable[G.F (r + 1)] (fun ω =>
      (LGState.tup ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r), G.U r ω)) :=
    ((hRM k d n φ hφ σ Ω G r).mono (G.F.mono (Nat.le_succ r)) le_rfl).prodMk (G.measurable_U r)
  have hf := (measurable_trInc_tup (anchorPar k d n) hφ σ r).comp hpair
  simp only [Function.comp_def, ofTup_tup] at hf
  have hset : MeasurableSet[G.F (r + 1)] {ω | gateR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) r} :=
    G.F.mono (Nat.le_succ r) _ (measurableSet_gateRF hRM k n hφ σ G r)
  exact Measurable.ite hset hf measurable_const

open Classical in
theorem measurable_trYF (hRM : RunMeasF) {φ : Euc d → ℝ} (hφ : Continuous φ) (r : ℕ) :
    Measurable[G.F r] (trYF k n φ σ G r) := by
  have h : Measurable[G.F r] (fun ω => precTrace (anchorPar k d n).init.S + ∑ r' ∈ range r,
      (if gateR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) r' then
        trInc (anchorPar k d n) φ σ r' ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r') (G.U r' ω)
      else 0)) :=
    measurable_const.add (Finset.measurable_sum _ fun r' hr' =>
      (measurable_trTermF k n σ G hRM hφ r').mono (G.F.mono (mem_range.1 hr')) le_rfl)
  exact h

theorem measurable_trFzF (hRM : RunMeasF) {φ : Euc d → ℝ} (hφ : Continuous φ) (r : ℕ) :
    Measurable[(G.F r).prod inferInstance] (trFzF k n φ σ G r) := by
  have hfst : @Measurable (Ω × (Euc d × ℝ)) Ω ((G.F r).prod inferInstance) (G.F r) (fun x => x.1) :=
    @measurable_fst Ω (Euc d × ℝ) (G.F r) _
  have hsnd : Measurable[(G.F r).prod inferInstance] (fun x : Ω × (Euc d × ℝ) => x.2) :=
    @measurable_snd Ω (Euc d × ℝ) (G.F r) _
  have h1 := (measurable_trYF k n σ G hRM hφ r).comp hfst
  simp only [Function.comp_def] at h1
  have hpair : Measurable[(G.F r).prod inferInstance] (fun x : Ω × (Euc d × ℝ) =>
      (LGState.tup ((anchorPar k d n).run φ σ (G.wseq x.1) (G.zseq x.1) r), x.2)) :=
    ((hRM k d n φ hφ σ Ω G r).comp hfst).prodMk hsnd
  have h2 := (measurable_trInc_tup (anchorPar k d n) hφ σ r).comp hpair
  simp only [Function.comp_def, ofTup_tup] at h2
  have hset : MeasurableSet[(G.F r).prod inferInstance]
      {x : Ω × (Euc d × ℝ) | gateR (anchorPar k d n) φ σ (G.wseq x.1) (G.zseq x.1) r} :=
    hfst (measurableSet_gateRF hRM k n hφ σ G r)
  unfold trFzF
  exact h1.add (Measurable.ite hset h2 measurable_const)

end Process

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

theorem integrable_yIncF {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (κ : NoiseLaw (Euc d)) (r : ℕ)
    (s : LGState d) (x : Euc d) :
    Integrable (fun q : Euc d × ℝ => yInc (anchorPar k d n) φ σ r s x q.1 q.2) (nuF d κ) := by
  have hm := (measurable_yInc_tup (anchorPar k d n) hφ σ r x).comp
    ((measurable_const (a := LGState.tup s)).prodMk (measurable_id (α := Euc d × ℝ)))
  simp only [Function.comp_def, ofTup_tup, id_eq] at hm
  refine Integrable.of_bound hm.aestronglyMeasurable (anchorPar k d n).ybar (ae_of_all _ fun q => ?_)
  rw [Real.norm_eq_abs]
  exact hb.abs_yInc_le_ybar φ σ r s x q.1 q.2

theorem integrable_trIncF {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (κ : NoiseLaw (Euc d)) (r : ℕ)
    (s : LGState d) :
    Integrable (fun q => trInc (anchorPar k d n) φ σ r s q) (nuF d κ) := by
  unfold trInc
  exact integrable_finsetSum _ fun i _ => (integrable_yIncF hb hφ σ κ r s _).const_mul _

/-- **The mean increment of the trace** on a stable cloud of round `r ≥ 1`. -/
theorem integral_trInc_leF (hCF : CloudFacts) (hBB : BiasBF) {φ : Euc d → ℝ} (hφc : ConvexOn ℝ Set.univ φ)
    (hφL : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (κ : NoiseLaw (Euc d))
    {r : ℕ} (hr : 1 ≤ r) {s : LGState d}
    (hSA : ∀ x, s.S (s.A x) = x) (hAB : (anchorPar k d n).StabAB s) (hC : (anchorPar k d n).StabC φ s) :
    ∫ q, trInc (anchorPar k d n) φ σ r s q ∂(nuF d κ) ≤
      kap (anchorPar k d n) * ((anchorPar k d n).lam * d * √(anchorPar k d n).SigInvMax + 1 / n) := by
  have hφ : Continuous φ := hφL.continuous
  have hAS := A_S_of_S_A hSA
  have hen : ∀ i : Fin d, ‖(EuclideanSpace.single i (1 : ℝ) : Euc d)‖ = 1 := fun i => by simp
  have hne : ∀ i : Fin d, s.S (EuclideanSpace.single i 1) ≠ 0 := fun i h => by
    have h1 := hAS (EuclideanSpace.single i 1)
    rw [h, map_zero] at h1
    have h2 := hen i
    rw [← h1, norm_zero] at h2
    norm_num at h2
  have hκ : 0 < kap (anchorPar k d n) := hb.kap_pos
  have hlam : 0 < (anchorPar k d n).lam := hb.lam_pos
  have hSIM : 1 ≤ (anchorPar k d n).SigInvMax := hb.one_le_SigInvMax
  have hn : (0 : ℝ) < n := hb.n_pos
  have hF : 0 < (anchorPar k d n).Fmax := hb.Fmax_pos
  have hdpos : (0 : ℝ) < d := hb.d_pos
  have hrate0 : 0 ≤ biasHRate (anchorPar k d n) := by
    unfold biasHRate
    refine le_min (by positivity) (le_min (by positivity) (by positivity))
  have hrate1 : biasHRate (anchorPar k d n) ≤ 1 / (n * (anchorPar k d n).SigInvMax) := by
    unfold biasHRate
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hS : ‖s.S‖ ≤ √(anchorPar k d n).SigInvMax :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v =>
      Real.le_sqrt_mul_of_sq_le_mul (norm_nonneg _)
        ((norm_sq_le_precTrace _ v).trans (mul_le_mul_of_nonneg_right hAB.2 (sq_nonneg _)))
  have hterm : ∀ i : Fin d, ∫ q, ‖s.S (EuclideanSpace.single i 1)‖ ^ 2 *
      yInc (anchorPar k d n) φ σ r s (EuclideanSpace.single i 1) q.1 q.2 ∂(nuF d κ) ≤
      kap (anchorPar k d n) * (anchorPar k d n).lam * √(anchorPar k d n).SigInvMax +
        kap (anchorPar k d n) * (‖s.S (EuclideanSpace.single i 1)‖ ^ 2 * biasHRate (anchorPar k d n)) := by
    intro i
    rw [integral_const_mul, hb.norm_sq_mul_integral_yIncF hφ σ κ r s _ (hne i), Width.Blk.wRead_eq]
    have hH := (hCF d φ hφc hφL s hSA).2.1 (EuclideanSpace.single i 1)
    rw [hen i, one_pow, mul_one] at hH
    have hB := hBB k hb.valid d n hb.one_le_d hb.two_le_n hb.size φ hφc hφL σ hσ0 hσ1 κ r hr s hSA hAB hC
      (EuclideanSpace.single i 1)
    have hpi := sqrt_two_div_pi_le_one
    have hH' : ⟪EuclideanSpace.single i (1 : ℝ), cloudHess φ s (EuclideanSpace.single i 1)⟫ ≤
        √(anchorPar k d n).SigInvMax := by
      calc _ ≤ √(2 / π) * ‖s.S‖ := hH
        _ ≤ 1 * √(anchorPar k d n).SigInvMax := mul_le_mul hpi hS (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hB' : -⟪EuclideanSpace.single i (1 : ℝ),
        biasHF (anchorPar k d n) φ σ κ r s (EuclideanSpace.single i 1)⟫ ≤
        ‖s.S (EuclideanSpace.single i 1)‖ ^ 2 * biasHRate (anchorPar k d n) := (neg_le_abs _).trans hB
    have hkl : 0 ≤ kap (anchorPar k d n) * (anchorPar k d n).lam := by positivity
    have h1 := mul_le_mul_of_nonneg_left hH' hkl
    have h2 := mul_le_mul_of_nonneg_left hB' hκ.le
    linarith
  have hsplit : ∫ q, trInc (anchorPar k d n) φ σ r s q ∂(nuF d κ) =
      ∑ i, ∫ q, ‖s.S (EuclideanSpace.single i 1)‖ ^ 2 *
        yInc (anchorPar k d n) φ σ r s (EuclideanSpace.single i 1) q.1 q.2 ∂(nuF d κ) := by
    unfold trInc
    exact integral_finsetSum _ fun i _ => (integrable_yIncF hb hφ σ κ r s _).const_mul _
  have htr0 : 0 ≤ precTrace s.S := precTrace_nonneg' _
  have hsum : ∑ i : Fin d, (kap (anchorPar k d n) * (anchorPar k d n).lam * √(anchorPar k d n).SigInvMax +
      kap (anchorPar k d n) * (‖s.S (EuclideanSpace.single i 1)‖ ^ 2 * biasHRate (anchorPar k d n))) =
      d * (kap (anchorPar k d n) * (anchorPar k d n).lam * √(anchorPar k d n).SigInvMax) +
        kap (anchorPar k d n) * (biasHRate (anchorPar k d n) * precTrace s.S) := by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← sum_mul, precTrace]
    ring
  have hrt : biasHRate (anchorPar k d n) * precTrace s.S ≤ 1 / n := by
    calc biasHRate (anchorPar k d n) * precTrace s.S ≤ 1 / (n * (anchorPar k d n).SigInvMax) *
          (anchorPar k d n).SigInvMax := mul_le_mul hrate1 hAB.2 htr0 (by positivity)
      _ = 1 / n := by field_simp
  rw [hsplit]
  refine (sum_le_sum fun i _ => hterm i).trans ?_
  rw [hsum]
  have := mul_le_mul_of_nonneg_left hrt hκ.le
  nlinarith

/-! ## The stopped trace along the run -/

variable (φ : Euc d → ℝ) (σ : ℝ) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω)

theorem trY_eq_of_gateF (r : ℕ) (ω : Ω) (hg : gateR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) r) :
    trYF k n φ σ G r ω = precTrace ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r).S := by
  induction r with
  | zero => simp [trYF, run_zero]
  | succ r ih =>
    have hg' := gateR_mono (Nat.le_succ r) hg
    rw [trY_succF]
    simp only [trFzF, hg', ↓reduceIte]
    rw [ih hg', precTrace_run_succ hb]
    rfl


/-- **One round of the stopped trace in expectation.** -/
theorem lintegral_trY_succ_leF (hCF : CloudFacts) (hBB : BiasBF) (hRM : RunMeasF) {φ : Euc d → ℝ}
    (hφc : ConvexOn ℝ Set.univ φ) (hφL : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (G : LGSettingF d Ω) (r : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (trYF k n φ σ G (r + 1) ω) ∂G.P ≤ ∫⁻ ω, ENNReal.ofReal (trYF k n φ σ G r ω) ∂G.P +
      ENNReal.ofReal (kap (anchorPar k d n) * ((anchorPar k d n).lam * d * √(anchorPar k d n).SigInvMax + 1 / n)) := by
  have := G.isProb
  have hφ : Continuous φ := hφL.continuous
  obtain ⟨c, hc⟩ : ∃ c : ℝ,
      c = kap (anchorPar k d n) * ((anchorPar k d n).lam * d * √(anchorPar k d n).SigInvMax + 1 / n) := ⟨_, rfl⟩
  rw [← hc]
  have hc0 : 0 ≤ c := by
    rw [hc]
    have := hb.kap_pos
    have := hb.lam_pos
    have := hb.n_pos
    positivity
  have hinner : ∀ ω, ∫⁻ u, ENNReal.ofReal (trFzF k n φ σ G r (ω, u)) ∂(nuF d (G.lawAt r ω)) ≤
      ENNReal.ofReal (trYF k n φ σ G r ω) + ENNReal.ofReal c := by
    intro ω
    by_cases hg : gateR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) r
    · have hY := trY_eq_of_gateF hb φ σ G r ω hg
      have e : ∀ u, trFzF k n φ σ G r (ω, u) = precTrace ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r).S +
          trInc (anchorPar k d n) φ σ r ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r) u := fun u => by
        simp only [trFzF, hg, ↓reduceIte, hY]
      simp_rw [e]
      have hI := integrable_trIncF hb hφ σ (G.lawAt r ω) r ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r)
      have hI2 : Integrable (fun u => precTrace ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r).S +
          trInc (anchorPar k d n) φ σ r ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r) u) (nuF d (G.lawAt r ω)) :=
        (integrable_const _).add hI
      rw [← ofReal_integral_eq_lintegral_ofReal hI2
        (ae_of_all _ fun u => precTrace_add_trInc_nonneg hb φ σ r _ u), integral_add (integrable_const _) hI]
      have hconst : ∫ _u : Euc d × ℝ, precTrace ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r).S ∂(nuF d (G.lawAt r ω)) =
          precTrace ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r).S := by simp
      rw [hconst, ← hY]
      have hle : ∫ u, trInc (anchorPar k d n) φ σ r ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r) u
          ∂(nuF d (G.lawAt r ω)) ≤ c := by
        rcases Nat.eq_zero_or_pos r with rfl | hr1
        · simp only [trInc_round_zero, integral_zero]
          exact hc0
        · obtain ⟨hAB, hC⟩ := hg r le_rfl
          rw [hc]
          exact integral_trInc_leF hb hCF hBB hφc hφL hσ0 hσ1 (G.lawAt r ω) hr1 (hb.run_SA φ σ _ _ r) hAB
            (hC hr1)
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
    · simp only [trFzF, hg, ↓reduceIte, add_zero, lintegral_const, measure_univ, mul_one]
      exact le_self_add
  have hF : Measurable[(G.F r).prod inferInstance] (fun x => ENNReal.ofReal (trFzF k n φ σ G r x)) :=
    ENNReal.measurable_ofReal.comp (measurable_trFzF k n σ G hRM hφ r)
  have hfr := G.lintegral_freezeF r hF
  calc ∫⁻ ω, ENNReal.ofReal (trYF k n φ σ G (r + 1) ω) ∂G.P
      = ∫⁻ ω, ENNReal.ofReal (trFzF k n φ σ G r (ω, G.U r ω)) ∂G.P :=
        lintegral_congr fun ω => by rw [trY_succF]
    _ = ∫⁻ ω, ∫⁻ u, ENNReal.ofReal (trFzF k n φ σ G r (ω, u)) ∂(nuF d (G.lawAt r ω)) ∂G.P := hfr
    _ ≤ ∫⁻ ω, (ENNReal.ofReal (trYF k n φ σ G r ω) + ENNReal.ofReal c) ∂G.P := lintegral_mono hinner
    _ = ∫⁻ ω, ENNReal.ofReal (trYF k n φ σ G r ω) ∂G.P + ENNReal.ofReal c := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

theorem lintegral_trY_leF (hCF : CloudFacts) (hBB : BiasBF) (hRM : RunMeasF) {φ : Euc d → ℝ}
    (hφc : ConvexOn ℝ Set.univ φ) (hφL : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (G : LGSettingF d Ω) (r : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (trYF k n φ σ G r ω) ∂G.P ≤ ENNReal.ofReal ((d : ℝ) ^ 2) +
      r * ENNReal.ofReal (kap (anchorPar k d n) * ((anchorPar k d n).lam * d * √(anchorPar k d n).SigInvMax + 1 / n)) := by
  have := G.isProb
  induction r with
  | zero =>
    have e : ∀ ω, trYF k n φ σ G 0 ω = (d : ℝ) ^ 2 := fun ω => by
      simp only [trYF, range_zero, sum_empty, add_zero]
      exact precTrace_init hb
    simp only [e, lintegral_const, measure_univ, mul_one, Nat.cast_zero, zero_mul, add_zero, le_refl]
  | succ r ih =>
    refine (lintegral_trY_succ_leF hb hCF hBB hRM hφc hφL hσ0 hσ1 G r).trans ?_
    calc _ ≤ ENNReal.ofReal ((d : ℝ) ^ 2) +
          r * ENNReal.ofReal (kap (anchorPar k d n) * ((anchorPar k d n).lam * d * √(anchorPar k d n).SigInvMax +
            1 / n)) +
          ENNReal.ofReal (kap (anchorPar k d n) * ((anchorPar k d n).lam * d * √(anchorPar k d n).SigInvMax +
            1 / n)) := add_le_add ih le_rfl
      _ = _ := by push_cast; ring



/-- **Step 3, the event**: the probability that for some `T < n` the gate holds at `T` and
`tr P_{T+1} > Σ_max⁻¹` is at most `1/n`. -/
theorem measure_badTrace_leF (hCF : CloudFacts) (hBB : BiasBF) (hRM : RunMeasF) {φ : Euc d → ℝ}
    (hφc : ConvexOn ℝ Set.univ φ) (hφL : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (G : LGSettingF d Ω) :
    G.P {ω | ∃ T < n, gateR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) T ∧
      (anchorPar k d n).SigInvMax < precTrace ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) (T + 1)).S} ≤
      ENNReal.ofReal (1 / n) := by
  have := G.isProb
  have hφ : Continuous φ := hφL.continuous
  have hSIM : (0 : ℝ) < (anchorPar k d n).SigInvMax := by have := hb.one_le_SigInvMax; linarith
  have hsub : {ω | ∃ T < n, gateR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) T ∧
      (anchorPar k d n).SigInvMax < precTrace ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) (T + 1)).S} ⊆
      {ω | ENNReal.ofReal (anchorPar k d n).SigInvMax ≤ ENNReal.ofReal (trYF k n φ σ G n ω)} := by
    rintro ω ⟨T, hT, hg, htr⟩
    have h1 : trYF k n φ σ G (T + 1) ω =
        precTrace ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) (T + 1)).S := by
      rw [trY_succF]
      simp only [trFzF, hg, ↓reduceIte]
      rw [trY_eq_of_gateF hb φ σ G T ω hg, precTrace_run_succ hb]
      rfl
    have hconst : ∀ j, trYF k n φ σ G (T + 1 + j) ω = trYF k n φ σ G (T + 1) ω := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        have hng : ¬ gateR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) (T + 1 + j) := fun hg' => by
          have := (hg' (T + 1) (by omega)).1.2
          linarith
        rw [← add_assoc, trY_succ_of_not_gateF k n φ σ G hng, ih]
    have hn := hconst (n - (T + 1))
    rw [show T + 1 + (n - (T + 1)) = n by omega] at hn
    show ENNReal.ofReal (anchorPar k d n).SigInvMax ≤ ENNReal.ofReal (trYF k n φ σ G n ω)
    rw [hn, h1]
    exact ENNReal.ofReal_le_ofReal htr.le
  have hmeas : AEMeasurable (fun ω => ENNReal.ofReal (trYF k n φ σ G n ω)) G.P :=
    (ENNReal.measurable_ofReal.comp ((measurable_trYF k n σ G hRM hφ n).mono (G.F.le n) le_rfl)).aemeasurable
  have hc0 : 0 ≤ kap (anchorPar k d n) * ((anchorPar k d n).lam * d * √(anchorPar k d n).SigInvMax + 1 / n) := by
    have := hb.kap_pos
    have := hb.lam_pos
    have := hb.n_pos
    positivity
  calc G.P _ ≤ G.P {ω | ENNReal.ofReal (anchorPar k d n).SigInvMax ≤ ENNReal.ofReal (trYF k n φ σ G n ω)} :=
        measure_mono hsub
    _ ≤ (∫⁻ ω, ENNReal.ofReal (trYF k n φ σ G n ω) ∂G.P) / ENNReal.ofReal (anchorPar k d n).SigInvMax :=
        meas_ge_le_lintegral_div hmeas (ENNReal.ofReal_pos.2 hSIM).ne' ENNReal.ofReal_ne_top
    _ ≤ (ENNReal.ofReal ((d : ℝ) ^ 2) + n * ENNReal.ofReal (kap (anchorPar k d n) *
          ((anchorPar k d n).lam * d * √(anchorPar k d n).SigInvMax + 1 / n))) /
          ENNReal.ofReal (anchorPar k d n).SigInvMax :=
        ENNReal.div_le_div_right (lintegral_trY_leF hb hCF hBB hRM hφc hφL hσ0 hσ1 G n) _
    _ = ENNReal.ofReal (((d : ℝ) ^ 2 + n * (kap (anchorPar k d n) *
          ((anchorPar k d n).lam * d * √(anchorPar k d n).SigInvMax + 1 / n))) / (anchorPar k d n).SigInvMax) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hc0), ENNReal.ofReal_div_of_pos hSIM]
    _ ≤ ENNReal.ofReal (1 / n) := ENNReal.ofReal_le_ofReal (trace_markov_arith hb)

end Blk

end BcoDim.Anchor
