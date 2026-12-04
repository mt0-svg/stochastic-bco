/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Learner.StabNet
public import BcoDim.Anchor.Learner.StabC
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Sheaves.Presheaf

@[expose] public section

/-!
# Theorem 4.2 of the paper, stability: the trace of the precision

One round moves the trace of the precision by `tr P' - tr P = Σ_i ‖S e_i‖² y(e_i)` (`trInc`, from
`Width.Blk.norm_run_succ_S_sq_eq_mul`). On a stable cloud of round `r ≥ 1` its mean is at most
`κ (λ d (Σ_max⁻¹)^{1/2} + 1/n)` (`Blk.integral_trInc_le`): `‖S e‖² E y(e) = κ λ ⟨e, H̄ e⟩ - κ ⟨e, E₂ e⟩`
(`Width.Blk.norm_sq_mul_integral_yInc`), `⟨e, H̄ e⟩ ≤ (2/π)^{1/2} ‖S‖ ≤ (Σ_max⁻¹)^{1/2}` (`CloudFacts`) and
`|⟨e, E₂ e⟩| ≤ ‖S e‖² /(n Σ_max⁻¹)`.

The trace stopped at the first failure of the gate, `trY r = tr P_0 + Σ_{r' < r} 1{gate r'} (tr P_{r'+1} - tr P_{r'})`,
is nonnegative, equals `tr P_r` while the gate holds and is constant after its first failure. By the freezing lemma
(`Conc.lintegral_freeze`) its expectation grows by at most the bound above per round, and Markov's inequality at
`Σ_max⁻¹` bounds the probability that the gate holds at some `T < n` while `tr P_{T+1} > Σ_max⁻¹` by
`(d² + n κ (λ d (Σ_max⁻¹)^{1/2} + 1/n))/Σ_max⁻¹ ≤ 1/n` (`Blk.measure_badTrace_le`).
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace ENNReal NNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Anchor

open BcoDim.Width

variable {d : ℕ}

/-- The increment of the trace of the precision in round `r`, at the state `s` and the draw `q`. -/
noncomputable def trInc (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (r : ℕ) (s : LGState d) (q : Euc d × ℝ) : ℝ :=
  ∑ i, ‖s.S (EuclideanSpace.single i 1)‖ ^ 2 * yInc p φ σ r s (EuclideanSpace.single i 1) q.1 q.2

theorem precTrace_nonneg' (S : L d) : 0 ≤ precTrace S := sum_nonneg fun _ _ => sq_nonneg _

theorem trInc_round_zero (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (s : LGState d) (q : Euc d × ℝ) :
    trInc p φ σ 0 s q = 0 := by
  simp [trInc, yInc_round_zero]

theorem measurable_trInc_tup (p : LGPar d) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (r : ℕ) :
    Measurable (fun a : Tup d × (Euc d × ℝ) => trInc p φ σ r (ofTup a.1) a.2) := by
  unfold trInc
  refine Finset.measurable_sum _ fun i _ => ?_
  have hc : Continuous (fun a : Tup d × (Euc d × ℝ) => ‖(ofTup a.1).S (EuclideanSpace.single i 1)‖ ^ 2) := by
    simp only [ofTup]; fun_prop
  exact hc.measurable.mul (measurable_yInc_tup p hφ σ r _)

theorem measurableSet_stabC (p : LGPar d) {φ : Euc d → ℝ} (hφ : Continuous φ) :
    MeasurableSet {a : Tup d | p.StabC φ (ofTup a)} := by
  have hy : Continuous (fun a : Tup d => (ofTup a).yprev) := by simp only [ofTup]; fun_prop
  have h : Measurable (fun a : Tup d => |cloudMean φ (ofTup a) - (ofTup a).yprev|) :=
    ((measurable_cloudMean_tup hφ).sub hy.measurable).abs
  exact measurableSet_le h measurable_const

/-- The gate is decided at time `T`. -/
theorem measurableSet_gateR (hRM : RunMeasN) (k : LGConst) (n : ℕ) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ)
    {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω) (T : ℕ) :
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

variable (k : LGConst) (n : ℕ) (φ : Euc d → ℝ) (σ : ℝ) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω)

open Classical in
/-- The trace of the precision stopped at the first failure of the gate. -/
noncomputable def trY (r : ℕ) (ω : Ω) : ℝ :=
  precTrace (anchorPar k d n).init.S + ∑ r' ∈ range r,
    (if gateR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) r' then
      trInc (anchorPar k d n) φ σ r' ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r') (LGSettingWN.U G r' ω)
    else 0)

open Classical in
/-- The frozen form of the stopped trace one round later. -/
noncomputable def trFz (r : ℕ) (x : Ω × (Euc d × ℝ)) : ℝ :=
  trY k n φ σ G r x.1 +
    if gateR (anchorPar k d n) φ σ (G.wseq x.1) (G.zseq x.1) r then
      trInc (anchorPar k d n) φ σ r ((anchorPar k d n).run φ σ (G.wseq x.1) (G.zseq x.1) r) x.2
    else 0

theorem trY_succ (r : ℕ) (ω : Ω) : trY k n φ σ G (r + 1) ω = trFz k n φ σ G r (ω, LGSettingWN.U G r ω) := by
  simp only [trY, trFz, sum_range_succ, add_assoc]

theorem trY_succ_of_not_gate {r : ℕ} {ω : Ω} (h : ¬ gateR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) r) :
    trY k n φ σ G (r + 1) ω = trY k n φ σ G r ω := by
  rw [trY_succ]
  simp only [trFz, h, ↓reduceIte, add_zero]

open Classical in
theorem measurable_trTerm (hRM : RunMeasN) {φ : Euc d → ℝ} (hφ : Continuous φ) (r : ℕ) :
    Measurable[G.F (r + 1)] (fun ω => if gateR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) r then
      trInc (anchorPar k d n) φ σ r ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r) (LGSettingWN.U G r ω)
    else 0) := by
  have hpair : Measurable[G.F (r + 1)] (fun ω =>
      (LGState.tup ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r), LGSettingWN.U G r ω)) :=
    ((hRM k d n φ hφ σ Ω G r).mono (G.F.mono (Nat.le_succ r)) le_rfl).prodMk (LGSettingWN.measurable_U G r)
  have hf := (measurable_trInc_tup (anchorPar k d n) hφ σ r).comp hpair
  simp only [Function.comp_def, ofTup_tup] at hf
  have hset : MeasurableSet[G.F (r + 1)] {ω | gateR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) r} :=
    G.F.mono (Nat.le_succ r) _ (measurableSet_gateR hRM k n hφ σ G r)
  exact Measurable.ite hset hf measurable_const

open Classical in
theorem measurable_trY (hRM : RunMeasN) {φ : Euc d → ℝ} (hφ : Continuous φ) (r : ℕ) :
    Measurable[G.F r] (trY k n φ σ G r) := by
  have h : Measurable[G.F r] (fun ω => precTrace (anchorPar k d n).init.S + ∑ r' ∈ range r,
      (if gateR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) r' then
        trInc (anchorPar k d n) φ σ r' ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r') (LGSettingWN.U G r' ω)
      else 0)) :=
    measurable_const.add (Finset.measurable_sum _ fun r' hr' =>
      (measurable_trTerm k n σ G hRM hφ r').mono (G.F.mono (mem_range.1 hr')) le_rfl)
  exact h

theorem measurable_trFz (hRM : RunMeasN) {φ : Euc d → ℝ} (hφ : Continuous φ) (r : ℕ) :
    Measurable[(G.F r).prod inferInstance] (trFz k n φ σ G r) := by
  have hfst : @Measurable (Ω × (Euc d × ℝ)) Ω ((G.F r).prod inferInstance) (G.F r) (fun x => x.1) :=
    @measurable_fst Ω (Euc d × ℝ) (G.F r) _
  have hsnd : Measurable[(G.F r).prod inferInstance] (fun x : Ω × (Euc d × ℝ) => x.2) :=
    @measurable_snd Ω (Euc d × ℝ) (G.F r) _
  have h1 := (measurable_trY k n σ G hRM hφ r).comp hfst
  simp only [Function.comp_def] at h1
  have hpair : Measurable[(G.F r).prod inferInstance] (fun x : Ω × (Euc d × ℝ) =>
      (LGState.tup ((anchorPar k d n).run φ σ (G.wseq x.1) (G.zseq x.1) r), x.2)) :=
    ((hRM k d n φ hφ σ Ω G r).comp hfst).prodMk hsnd
  have h2 := (measurable_trInc_tup (anchorPar k d n) hφ σ r).comp hpair
  simp only [Function.comp_def, ofTup_tup] at h2
  have hset : MeasurableSet[(G.F r).prod inferInstance]
      {x : Ω × (Euc d × ℝ) | gateR (anchorPar k d n) φ σ (G.wseq x.1) (G.zseq x.1) r} :=
    hfst (measurableSet_gateR hRM k n hφ σ G r)
  unfold trFz
  exact h1.add (Measurable.ite hset h2 measurable_const)

end Process

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

/-! ## One round of the trace -/

theorem precTrace_run_succ (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) (r : ℕ) :
    precTrace ((anchorPar k d n).run φ σ w z (r + 1)).S = precTrace ((anchorPar k d n).run φ σ w z r).S +
      trInc (anchorPar k d n) φ σ r ((anchorPar k d n).run φ σ w z r) (w r, z r) := by
  simp only [precTrace, trInc, hb.norm_run_succ_S_sq_eq_mul, mul_add, mul_one, sum_add_distrib]

theorem precTrace_add_trInc_nonneg (φ : Euc d → ℝ) (σ : ℝ) (r : ℕ) (s : LGState d) (q : Euc d × ℝ) :
    0 ≤ precTrace s.S + trInc (anchorPar k d n) φ σ r s q := by
  have e : precTrace s.S + trInc (anchorPar k d n) φ σ r s q = ∑ i, ‖s.S (EuclideanSpace.single i 1)‖ ^ 2 *
      (1 + yInc (anchorPar k d n) φ σ r s (EuclideanSpace.single i 1) q.1 q.2) := by
    simp only [precTrace, trInc, mul_add, mul_one, sum_add_distrib]
  rw [e]
  refine sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) ?_
  have h1 := hb.abs_yInc_le_ybar φ σ r s (EuclideanSpace.single i 1) q.1 q.2
  have h2 := hb.ybar_le_quarter
  have h3 := neg_abs_le (yInc (anchorPar k d n) φ σ r s (EuclideanSpace.single i 1) q.1 q.2)
  linarith

theorem integrable_yInc {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (ν₀ : ProbabilityMeasure ℝ) (r : ℕ)
    (s : LGState d) (x : Euc d) :
    Integrable (fun q : Euc d × ℝ => yInc (anchorPar k d n) φ σ r s x q.1 q.2) (nuN d ν₀) := by
  have hm := (measurable_yInc_tup (anchorPar k d n) hφ σ r x).comp
    ((measurable_const (a := LGState.tup s)).prodMk (measurable_id (α := Euc d × ℝ)))
  simp only [Function.comp_def, ofTup_tup, id_eq] at hm
  refine Integrable.of_bound hm.aestronglyMeasurable (anchorPar k d n).ybar (ae_of_all _ fun q => ?_)
  rw [Real.norm_eq_abs]
  exact hb.abs_yInc_le_ybar φ σ r s x q.1 q.2

theorem integrable_trInc {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (ν₀ : ProbabilityMeasure ℝ) (r : ℕ)
    (s : LGState d) :
    Integrable (fun q => trInc (anchorPar k d n) φ σ r s q) (nuN d ν₀) := by
  unfold trInc
  exact integrable_finsetSum _ fun i _ => (integrable_yInc hb hφ σ ν₀ r s _).const_mul _

/-- **The mean increment of the trace** on a stable cloud of round `r ≥ 1`. -/
theorem integral_trInc_le (hCF : CloudFacts) (hBB : BiasBN) {φ : Euc d → ℝ} (hφc : ConvexOn ℝ Set.univ φ)
    (hφL : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {ν₀ : ProbabilityMeasure ℝ} (hν : ν₀ ∈ subG1Laws)
    {r : ℕ} (hr : 1 ≤ r) {s : LGState d}
    (hSA : ∀ x, s.S (s.A x) = x) (hAB : (anchorPar k d n).StabAB s) (hC : (anchorPar k d n).StabC φ s) :
    ∫ q, trInc (anchorPar k d n) φ σ r s q ∂(nuN d ν₀) ≤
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
      yInc (anchorPar k d n) φ σ r s (EuclideanSpace.single i 1) q.1 q.2 ∂(nuN d ν₀) ≤
      kap (anchorPar k d n) * (anchorPar k d n).lam * √(anchorPar k d n).SigInvMax +
        kap (anchorPar k d n) * (‖s.S (EuclideanSpace.single i 1)‖ ^ 2 * biasHRate (anchorPar k d n)) := by
    intro i
    rw [integral_const_mul, hb.norm_sq_mul_integral_yInc hφ σ ν₀ r s _ (hne i), Width.Blk.wRead_eq]
    have hH := (hCF d φ hφc hφL s hSA).2.1 (EuclideanSpace.single i 1)
    rw [hen i, one_pow, mul_one] at hH
    have hB := hBB k hb.valid d n hb.one_le_d hb.two_le_n hb.size φ hφc hφL σ hσ0 hσ1 ν₀ hν r hr s hSA hAB hC
      (EuclideanSpace.single i 1)
    have hpi := sqrt_two_div_pi_le_one
    have hH' : ⟪EuclideanSpace.single i (1 : ℝ), cloudHess φ s (EuclideanSpace.single i 1)⟫ ≤
        √(anchorPar k d n).SigInvMax := by
      calc _ ≤ √(2 / π) * ‖s.S‖ := hH
        _ ≤ 1 * √(anchorPar k d n).SigInvMax := mul_le_mul hpi hS (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hB' : -⟪EuclideanSpace.single i (1 : ℝ),
        biasHN (anchorPar k d n) φ σ ν₀ r s (EuclideanSpace.single i 1)⟫ ≤
        ‖s.S (EuclideanSpace.single i 1)‖ ^ 2 * biasHRate (anchorPar k d n) := (neg_le_abs _).trans hB
    have hkl : 0 ≤ kap (anchorPar k d n) * (anchorPar k d n).lam := by positivity
    have h1 := mul_le_mul_of_nonneg_left hH' hkl
    have h2 := mul_le_mul_of_nonneg_left hB' hκ.le
    linarith
  have hsplit : ∫ q, trInc (anchorPar k d n) φ σ r s q ∂(nuN d ν₀) =
      ∑ i, ∫ q, ‖s.S (EuclideanSpace.single i 1)‖ ^ 2 *
        yInc (anchorPar k d n) φ σ r s (EuclideanSpace.single i 1) q.1 q.2 ∂(nuN d ν₀) := by
    unfold trInc
    exact integral_finsetSum _ fun i _ => (integrable_yInc hb hφ σ ν₀ r s _).const_mul _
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

variable (φ : Euc d → ℝ) (σ : ℝ) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω)

theorem trY_eq_of_gate (r : ℕ) (ω : Ω) (hg : gateR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) r) :
    trY k n φ σ G r ω = precTrace ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r).S := by
  induction r with
  | zero => simp [trY, run_zero]
  | succ r ih =>
    have hg' := gateR_mono (Nat.le_succ r) hg
    rw [trY_succ]
    simp only [trFz, hg', ↓reduceIte]
    rw [ih hg', precTrace_run_succ hb]
    rfl

theorem precTrace_init : precTrace (anchorPar k d n).init.S = (d : ℝ) ^ 2 := by
  have h : ∀ i : Fin d, ‖(anchorPar k d n).init.S (EuclideanSpace.single i 1)‖ ^ 2 = d := fun i => by
    have h1 : ‖(EuclideanSpace.single i (1 : ℝ) : Euc d)‖ = 1 := by simp
    rw [hb.init_S_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), h1, mul_one,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [precTrace, h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **One round of the stopped trace in expectation.** -/
theorem lintegral_trY_succ_le (hCF : CloudFacts) (hBB : BiasBN) (hRM : RunMeasN) {φ : Euc d → ℝ}
    (hφc : ConvexOn ℝ Set.univ φ) (hφL : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (G : LGSettingN d Ω) (r : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (trY k n φ σ G (r + 1) ω) ∂G.P ≤ ∫⁻ ω, ENNReal.ofReal (trY k n φ σ G r ω) ∂G.P +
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
  have hinner : ∀ ω, ∫⁻ u, ENNReal.ofReal (trFz k n φ σ G r (ω, u)) ∂(nuN d (G.N r)) ≤
      ENNReal.ofReal (trY k n φ σ G r ω) + ENNReal.ofReal c := by
    intro ω
    by_cases hg : gateR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) r
    · have hY := trY_eq_of_gate hb φ σ G r ω hg
      have e : ∀ u, trFz k n φ σ G r (ω, u) = precTrace ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r).S +
          trInc (anchorPar k d n) φ σ r ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r) u := fun u => by
        simp only [trFz, hg, ↓reduceIte, hY]
      simp_rw [e]
      have hI := integrable_trInc hb hφ σ (G.N r) r ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r)
      have hI2 : Integrable (fun u => precTrace ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r).S +
          trInc (anchorPar k d n) φ σ r ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r) u) (nuN d (G.N r)) :=
        (integrable_const _).add hI
      rw [← ofReal_integral_eq_lintegral_ofReal hI2
        (ae_of_all _ fun u => precTrace_add_trInc_nonneg hb φ σ r _ u), integral_add (integrable_const _) hI]
      have hconst : ∫ _u : Euc d × ℝ, precTrace ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r).S ∂(nuN d (G.N r)) =
          precTrace ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r).S := by simp
      rw [hconst, ← hY]
      have hle : ∫ u, trInc (anchorPar k d n) φ σ r ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r) u
          ∂(nuN d (G.N r)) ≤ c := by
        rcases Nat.eq_zero_or_pos r with rfl | hr1
        · simp only [trInc_round_zero, integral_zero]
          exact hc0
        · obtain ⟨hAB, hC⟩ := hg r le_rfl
          rw [hc]
          exact integral_trInc_le hb hCF hBB hφc hφL hσ0 hσ1 (LGSettingWN.law_mem G r) hr1 (hb.run_SA φ σ _ _ r) hAB
            (hC hr1)
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
    · simp only [trFz, hg, ↓reduceIte, add_zero, lintegral_const, measure_univ, mul_one]
      exact le_self_add
  have hF : Measurable[(G.F r).prod inferInstance] (fun x => ENNReal.ofReal (trFz k n φ σ G r x)) :=
    ENNReal.measurable_ofReal.comp (measurable_trFz k n σ G hRM hφ r)
  have hfr := Conc.lintegral_freeze (G.F.le r) ((LGSettingWN.measurable_U G r).mono (G.F.le (r + 1)) le_rfl)
    (LGSettingWN.indep_U G r) hF
  rw [LGSettingWN.map_U G r] at hfr
  calc ∫⁻ ω, ENNReal.ofReal (trY k n φ σ G (r + 1) ω) ∂G.P
      = ∫⁻ ω, ENNReal.ofReal (trFz k n φ σ G r (ω, LGSettingWN.U G r ω)) ∂G.P :=
        lintegral_congr fun ω => by rw [trY_succ]
    _ = ∫⁻ ω, ∫⁻ u, ENNReal.ofReal (trFz k n φ σ G r (ω, u)) ∂(nuN d (G.N r)) ∂G.P := hfr
    _ ≤ ∫⁻ ω, (ENNReal.ofReal (trY k n φ σ G r ω) + ENNReal.ofReal c) ∂G.P := lintegral_mono hinner
    _ = ∫⁻ ω, ENNReal.ofReal (trY k n φ σ G r ω) ∂G.P + ENNReal.ofReal c := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

theorem lintegral_trY_le (hCF : CloudFacts) (hBB : BiasBN) (hRM : RunMeasN) {φ : Euc d → ℝ}
    (hφc : ConvexOn ℝ Set.univ φ) (hφL : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (G : LGSettingN d Ω) (r : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (trY k n φ σ G r ω) ∂G.P ≤ ENNReal.ofReal ((d : ℝ) ^ 2) +
      r * ENNReal.ofReal (kap (anchorPar k d n) * ((anchorPar k d n).lam * d * √(anchorPar k d n).SigInvMax + 1 / n)) := by
  have := G.isProb
  induction r with
  | zero =>
    have e : ∀ ω, trY k n φ σ G 0 ω = (d : ℝ) ^ 2 := fun ω => by
      simp only [trY, range_zero, sum_empty, add_zero]
      exact precTrace_init hb
    simp only [e, lintegral_const, measure_univ, mul_one, Nat.cast_zero, zero_mul, add_zero, le_refl]
  | succ r ih =>
    refine (lintegral_trY_succ_le hb hCF hBB hRM hφc hφL hσ0 hσ1 G r).trans ?_
    calc _ ≤ ENNReal.ofReal ((d : ℝ) ^ 2) +
          r * ENNReal.ofReal (kap (anchorPar k d n) * ((anchorPar k d n).lam * d * √(anchorPar k d n).SigInvMax +
            1 / n)) +
          ENNReal.ofReal (kap (anchorPar k d n) * ((anchorPar k d n).lam * d * √(anchorPar k d n).SigInvMax +
            1 / n)) := add_le_add ih le_rfl
      _ = _ := by push_cast; ring

/-- The numbers of the Markov step: `(d² + n κ (λ d (Σ_max⁻¹)^{1/2} + 1/n))/Σ_max⁻¹ ≤ 1/n`. -/
theorem trace_markov_arith :
    ((d : ℝ) ^ 2 + n * (kap (anchorPar k d n) * ((anchorPar k d n).lam * d * √(anchorPar k d n).SigInvMax +
      1 / n))) / (anchorPar k d n).SigInvMax ≤ 1 / n := by
  have hd := hb.one_le_d_real
  have hn2 := hb.two_le_n_real
  have hn : (0 : ℝ) < n := hb.n_pos
  have hSIM : 1 ≤ (anchorPar k d n).SigInvMax := hb.one_le_SigInvMax
  have hQ := hb.sqrt_SigInvMax_eq
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = √(anchorPar k d n).SigInvMax := ⟨_, rfl⟩
  have hQ2 : (anchorPar k d n).SigInvMax = Q ^ 2 := by rw [hQdef, Real.sq_sqrt (by linarith)]
  rw [← hQdef] at hQ
  rw [← hQdef, hQ2]
  -- κ ≤ 1/32 and λ ≤ 1/100
  have hE := (anchorPar k d n).eta_mul_le hb.ceta_pos hb.Dmax_pos (by have := hb.LP_pos; positivity)
  have hD := hb.one_le_Dmax
  have hs : 1 ≤ √(anchorPar k d n).LP := Real.one_le_sqrt.2 hb.one_le_LP
  have hK : (anchorPar k d n).k.ceta ≤ 1 / 4 := hb.valid.K1.1
  have heta := hb.eta_pos
  have h1 : 1 ≤ (anchorPar k d n).Dmax * ((d : ℝ) * √(anchorPar k d n).LP) := by
    have : 1 ≤ (d : ℝ) * √(anchorPar k d n).LP := by nlinarith
    nlinarith
  have heta1 : (anchorPar k d n).eta ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left h1 heta.le
    linarith
  have hκ : kap (anchorPar k d n) ≤ 1 / 32 := by rw [Width.Blk.kap_eq]; linarith
  have hκ0 : 0 < kap (anchorPar k d n) := hb.kap_pos
  have hlam : (anchorPar k d n).lam ≤ 1 / 100 :=
    (anchorPar k d n).lam_le hb.clam_pos hb.valid.R6.2 hb.valid.pos.2.2 hb.one_le_d hb.m_ge
  have hlam0 : 0 < (anchorPar k d n).lam := hb.lam_pos
  have hkl : kap (anchorPar k d n) * (anchorPar k d n).lam ≤ 1 / 16 := by nlinarith
  have hQpos : 0 < Q := by rw [hQ]; positivity
  rw [div_le_div_iff₀ (by positivity) hn]
  -- n d² + n² κ λ d Q + n κ ≤ Q²
  have hQ1 : (3 / 2) * n * d ≤ Q := by rw [hQ]; nlinarith
  have hQ3 : (n : ℝ) ^ 2 * d ≤ 4 * Q := by rw [hQ]; nlinarith
  have hQn : (n : ℝ) ≤ Q := by rw [hQ]; nlinarith
  have hA : (n : ℝ) * d ^ 2 ≤ 2 / 9 * Q ^ 2 := by
    have : (9 / 4) * ((n : ℝ) * d) ^ 2 ≤ Q ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hQ1 2
      nlinarith
    nlinarith
  have hB : (n : ℝ) ^ 2 * (kap (anchorPar k d n) * (anchorPar k d n).lam) * d * Q ≤ 1 / 4 * Q ^ 2 := by
    have h0 : 0 ≤ kap (anchorPar k d n) * (anchorPar k d n).lam := by positivity
    have : (n : ℝ) ^ 2 * d * (kap (anchorPar k d n) * (anchorPar k d n).lam) ≤ 4 * Q * (1 / 16) :=
      mul_le_mul hQ3 hkl h0 (by positivity)
    nlinarith
  have hC : (n : ℝ) * kap (anchorPar k d n) ≤ 1 / 4 * Q ^ 2 := by
    have hQ1' : 1 ≤ Q := by linarith
    nlinarith
  have e : ((d : ℝ) ^ 2 + n * (kap (anchorPar k d n) * ((anchorPar k d n).lam * d * Q + 1 / n))) * n =
      (n : ℝ) * d ^ 2 + (n : ℝ) ^ 2 * (kap (anchorPar k d n) * (anchorPar k d n).lam) * d * Q +
        (n : ℝ) * kap (anchorPar k d n) := by
    field_simp
    ring
  rw [e]
  linarith

/-- **Step 3, the event**: the probability that for some `T < n` the gate holds at `T` and
`tr P_{T+1} > Σ_max⁻¹` is at most `1/n`. -/
theorem measure_badTrace_le (hCF : CloudFacts) (hBB : BiasBN) (hRM : RunMeasN) {φ : Euc d → ℝ}
    (hφc : ConvexOn ℝ Set.univ φ) (hφL : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (G : LGSettingN d Ω) :
    G.P {ω | ∃ T < n, gateR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) T ∧
      (anchorPar k d n).SigInvMax < precTrace ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) (T + 1)).S} ≤
      ENNReal.ofReal (1 / n) := by
  have := G.isProb
  have hφ : Continuous φ := hφL.continuous
  have hSIM : (0 : ℝ) < (anchorPar k d n).SigInvMax := by have := hb.one_le_SigInvMax; linarith
  have hsub : {ω | ∃ T < n, gateR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) T ∧
      (anchorPar k d n).SigInvMax < precTrace ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) (T + 1)).S} ⊆
      {ω | ENNReal.ofReal (anchorPar k d n).SigInvMax ≤ ENNReal.ofReal (trY k n φ σ G n ω)} := by
    rintro ω ⟨T, hT, hg, htr⟩
    have h1 : trY k n φ σ G (T + 1) ω =
        precTrace ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) (T + 1)).S := by
      rw [trY_succ]
      simp only [trFz, hg, ↓reduceIte]
      rw [trY_eq_of_gate hb φ σ G T ω hg, precTrace_run_succ hb]
      rfl
    have hconst : ∀ j, trY k n φ σ G (T + 1 + j) ω = trY k n φ σ G (T + 1) ω := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        have hng : ¬ gateR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) (T + 1 + j) := fun hg' => by
          have := (hg' (T + 1) (by omega)).1.2
          linarith
        rw [← add_assoc, trY_succ_of_not_gate k n φ σ G hng, ih]
    have hn := hconst (n - (T + 1))
    rw [show T + 1 + (n - (T + 1)) = n by omega] at hn
    show ENNReal.ofReal (anchorPar k d n).SigInvMax ≤ ENNReal.ofReal (trY k n φ σ G n ω)
    rw [hn, h1]
    exact ENNReal.ofReal_le_ofReal htr.le
  have hmeas : AEMeasurable (fun ω => ENNReal.ofReal (trY k n φ σ G n ω)) G.P :=
    (ENNReal.measurable_ofReal.comp ((measurable_trY k n σ G hRM hφ n).mono (G.F.le n) le_rfl)).aemeasurable
  have hc0 : 0 ≤ kap (anchorPar k d n) * ((anchorPar k d n).lam * d * √(anchorPar k d n).SigInvMax + 1 / n) := by
    have := hb.kap_pos
    have := hb.lam_pos
    have := hb.n_pos
    positivity
  calc G.P _ ≤ G.P {ω | ENNReal.ofReal (anchorPar k d n).SigInvMax ≤ ENNReal.ofReal (trY k n φ σ G n ω)} :=
        measure_mono hsub
    _ ≤ (∫⁻ ω, ENNReal.ofReal (trY k n φ σ G n ω) ∂G.P) / ENNReal.ofReal (anchorPar k d n).SigInvMax :=
        meas_ge_le_lintegral_div hmeas (ENNReal.ofReal_pos.2 hSIM).ne' ENNReal.ofReal_ne_top
    _ ≤ (ENNReal.ofReal ((d : ℝ) ^ 2) + n * ENNReal.ofReal (kap (anchorPar k d n) *
          ((anchorPar k d n).lam * d * √(anchorPar k d n).SigInvMax + 1 / n))) /
          ENNReal.ofReal (anchorPar k d n).SigInvMax :=
        ENNReal.div_le_div_right (lintegral_trY_le hb hCF hBB hRM hφc hφL hσ0 hσ1 G n) _
    _ = ENNReal.ofReal (((d : ℝ) ^ 2 + n * (kap (anchorPar k d n) *
          ((anchorPar k d n).lam * d * √(anchorPar k d n).SigInvMax + 1 / n))) / (anchorPar k d n).SigInvMax) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hc0), ENNReal.ofReal_div_of_pos hSIM]
    _ ≤ ENNReal.ofReal (1 / n) := ENNReal.ofReal_le_ofReal (trace_markov_arith hb)

end Blk

end BcoDim.Anchor
