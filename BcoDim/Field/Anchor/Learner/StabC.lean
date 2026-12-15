/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Learner.StabC
public import BcoDim.Field.Anchor.Learner.Bias

@[expose] public section

/-!
# Theorem 3.3 of the paper, stability, under a field noise: the bad reads

`read_tail_le` and `Blk.measure_badRead_le` of `BcoDim/Anchor/Learner/StabC.lean` for a noise law of the round and a
setting under a field noise: `Y - F` is subgaussian with proxy `2/d + σ² ≤ 3` given the past (`subG_readF`), and the
union over the rounds is taken through the freezing lemma `LGSettingF.frozen_leF`. The deterministic step
(`Blk.stabC_step`) is that of the N3 file.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace ENNReal NNReal

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Probability

namespace BcoDim.Anchor

open BcoDim.Width

variable {d : ℕ}

/-- **The read tail at a cloud**: if `‖A y‖ ≤ c ‖y‖`, then `Y - F` with `Y = φ(μ + A W) + σ Z` exceeds `u` in absolute
value with probability at most `2 exp(-u²/(2(c² + 1)))`. -/
theorem read_tail_leF {φ : Euc d → ℝ} (hφ : LipschitzWith 1 φ) (s : LGState d) {c : ℝ} (hc : 0 < c)
    (hA : ∀ y, ‖s.A y‖ ≤ c * ‖y‖) {σ : ℝ} (hσ1 : σ ^ 2 ≤ 1) {u : ℝ} (hu : 0 ≤ u) (κ : NoiseLaw (Euc d)) :
    nuF d κ {q | u ≤ |φ (s.play q.1) + σ * q.2 - cloudMean φ s|} ≤
      ENNReal.ofReal (2 * exp (-u ^ 2 / (2 * (c ^ 2 + 1)))) := by
  set f : Euc d → ℝ := fun w => φ (s.mu + s.A w) with hf_def
  have hf : LipschitzWith c.toNNReal f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 := hφ.dist_le_mul (s.mu + s.A x) (s.mu + s.A y)
    rw [NNReal.coe_one, one_mul] at h1
    refine h1.trans ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hc.le]
    have e : s.mu + s.A x - (s.mu + s.A y) = s.A (x - y) := by rw [map_sub]; abel
    rw [e]
    exact hA _
  have hX := subG_readF hf σ κ
  have htail := subG_abs_tail hX hu
  have hset : {q : Euc d × ℝ | u ≤ |φ (s.play q.1) + σ * q.2 - cloudMean φ s|} =
      {q | u ≤ |f q.1 + σ * q.2 - ∫ w, f w ∂(gam d)|} := rfl
  rw [hset, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (htail.trans ?_)
  have hP : ((c.toNNReal ^ 2 + (σ ^ 2).toNNReal : ℝ≥0) : ℝ) = c ^ 2 + σ ^ 2 := by
    rw [NNReal.coe_add, NNReal.coe_pow, Real.coe_toNNReal _ hc.le, Real.coe_toNNReal _ (sq_nonneg σ)]
  rw [hP]
  have hpos : 0 < c ^ 2 + σ ^ 2 := by positivity
  have h1 : u ^ 2 / (2 * (c ^ 2 + 1)) ≤ u ^ 2 / (2 * (c ^ 2 + σ ^ 2)) :=
    div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by linarith)
  have h2 : -u ^ 2 / (2 * (c ^ 2 + σ ^ 2)) ≤ -u ^ 2 / (2 * (c ^ 2 + 1)) := by
    rw [neg_div, neg_div]; exact neg_le_neg h1
  linarith [exp_le_exp.mpr h2]


namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

/-- **Step 2, the event**: the probability that some round `r < n` reads, at a state with `Σ ⪯ 2 Σ₁`, an observation
at least `(6 L_P)^{1/2}` from the level of its cloud is at most `1/n`. -/
theorem measure_badRead_leF (hRM : RunMeasF) {φ : Euc d → ℝ} (hφ : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω) :
    G.P {ω | ∃ r < n, (anchorPar k d n).StabAB ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r) ∧
      √(6 * (anchorPar k d n).LP) ≤
        |φ (((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r).play (G.W r ω)) + σ * G.Z r ω -
          cloudMean φ ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r)|} ≤ ENNReal.ofReal (1 / n) := by
  set p := anchorPar k d n
  have hφc : Continuous φ := hφ.continuous
  set u := √(6 * p.LP) with hu
  set C : Set (Tup d × (Euc d × ℝ)) := {x | p.StabAB (ofTup x.1) ∧
    u ≤ |φ ((ofTup x.1).play x.2.1) + σ * x.2.2 - cloudMean φ (ofTup x.1)|} with hC
  have hCm : MeasurableSet C := by
    have h1 : MeasurableSet {x : Tup d × (Euc d × ℝ) | p.StabAB (ofTup x.1)} :=
      measurable_fst (measurableSet_stabAB p)
    have h2 : Measurable (fun x : Tup d × (Euc d × ℝ) =>
        |φ ((ofTup x.1).play x.2.1) + σ * x.2.2 - cloudMean φ (ofTup x.1)|) :=
      ((continuous_obs_tup hφc σ).measurable.sub ((measurable_cloudMean_tup hφc).comp measurable_fst)).abs
    exact h1.inter (measurableSet_le measurable_const h2)
  have hn := hb.n_pos
  have hround : ∀ r, G.P {ω | (ω, G.U r ω) ∈
      {x : Ω × (Euc d × ℝ) | (LGState.tup (p.run φ σ (G.wseq x.1) (G.zseq x.1) r), x.2) ∈ C}} ≤
      ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
    intro r
    refine G.frozen_leF r (measurableSet_frozen_state (st := fun ω => p.run φ σ (G.wseq ω) (G.zseq ω) r)
      (hRM k d n φ hφc σ Ω G r) hCm) fun ω => ?_
    set s := p.run φ σ (G.wseq ω) (G.zseq ω) r
    by_cases hAB : p.StabAB s
    · have hsub : {q : Euc d × ℝ | (ω, q) ∈
          {x : Ω × (Euc d × ℝ) | (LGState.tup (p.run φ σ (G.wseq x.1) (G.zseq x.1) r), x.2) ∈ C}} ⊆
          {q | u ≤ |φ (s.play q.1) + σ * q.2 - cloudMean φ s|} := fun q hq => hq.2
      refine (measure_mono hsub).trans ((read_tail_leF hφ s
        (mul_pos (Real.sqrt_pos.mpr two_pos) hb.sig1_pos)
        (norm_A_le hb hAB) (by nlinarith) (Real.sqrt_nonneg _) (G.lawAt r ω)).trans ?_)
      apply ENNReal.ofReal_le_ofReal
      have hc2 : (√2 * p.sig1) ^ 2 + 1 ≤ 3 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), hb.sig1_sq]
        have hd := hb.one_le_d_real
        have : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hd
        linarith
      have hu2 : u ^ 2 = 6 * p.LP := Real.sq_sqrt (by have := hb.LP_pos; linarith)
      have hL := hb.LP_pos
      have hexp : -u ^ 2 / (2 * ((√2 * p.sig1) ^ 2 + 1)) ≤ -p.LP := by
        rw [hu2, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
        nlinarith
      have hcp := (p.exp_LP_le hb.two_le_n hb.m_ge).1
      calc 2 * exp (-u ^ 2 / (2 * ((√2 * p.sig1) ^ 2 + 1))) ≤ 2 * exp (-p.LP) := by
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)
        _ ≤ 2 * (1 / (2 * (n : ℝ) ^ 2)) := by
            have : exp (-p.LP) ≤ 1 / (2 * (n : ℝ) ^ 2) := hcp
            linarith
        _ = 1 / (n : ℝ) ^ 2 := by field_simp
    · have hemp : {q : Euc d × ℝ | (ω, q) ∈
          {x : Ω × (Euc d × ℝ) | (LGState.tup (p.run φ σ (G.wseq x.1) (G.zseq x.1) r), x.2) ∈ C}} = ∅ := by
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hAB h.1
      rw [hemp, measure_empty]
      exact bot_le
  have hsub : {ω | ∃ r < n, p.StabAB (p.run φ σ (G.wseq ω) (G.zseq ω) r) ∧
      u ≤ |φ ((p.run φ σ (G.wseq ω) (G.zseq ω) r).play (G.W r ω)) + σ * G.Z r ω -
        cloudMean φ (p.run φ σ (G.wseq ω) (G.zseq ω) r)|} ⊆
      ⋃ r ∈ range n, {ω | (ω, G.U r ω) ∈
        {x : Ω × (Euc d × ℝ) | (LGState.tup (p.run φ σ (G.wseq x.1) (G.zseq x.1) r), x.2) ∈ C}} := by
    intro ω hω
    obtain ⟨r, hr, h⟩ := hω
    simp only [Set.mem_iUnion]
    exact ⟨r, mem_range.2 hr, h⟩
  calc _ ≤ _ := measure_mono hsub
    _ ≤ ∑ r ∈ range n, G.P {ω | (ω, G.U r ω) ∈
          {x : Ω × (Euc d × ℝ) | (LGState.tup (p.run φ σ (G.wseq x.1) (G.zseq x.1) r), x.2) ∈ C}} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _r ∈ range n, ENNReal.ofReal (1 / (n : ℝ) ^ 2) := sum_le_sum fun r _ => hround r
    _ = ENNReal.ofReal (1 / n) := by
        rw [sum_const, card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

end Blk

end BcoDim.Anchor
