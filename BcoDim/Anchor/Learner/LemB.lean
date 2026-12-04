/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Learner.StabC
public import BcoDim.Width.CSEvents

@[expose] public section

/-!
# The quadratic part of Theorem 4.2 of the paper at a general comparator and the event `E_W`

* The gate of the events at `v` (`gateV`): `StabAB` and `‖S(μ - v)‖² ≤ 2 (1 + 9.9) F_max`, the depth that the
  potential gives at a comparator with `ρ_v ≤ 9.9`; it reads the state only, so it is measurable for the past.
* (B-cond) at that depth (`Blk.bCond_gen`): on `‖W‖² ≤ 4 d L_P` and `⟪x, W⟫² ≤ 4 L_P ‖x‖²` the three terms of
  `B_t(v)` are at most `(2 + 5/8 + 1/2) η² D_max² d L_P` (`quadB_terms_le'`, with `λ|⟪x, W⟫| ≤ 1` since
  `(λ |⟪x, W⟫|)² ≤ 4 · 21.8 c_λ²`), below `31 d η² D_max² L_P`; each bad event has probability at most `n⁻²/2`.
* The quadratic-part bound (`Blk.measure_GBV_le`): `P(∃ t < n, 1 ≤ t, gate at t, 31 d η² D_max² L_P ≤ B_t(v)) ≤ 1/n`, by freezing
  (`frozen_le`) and a union over `t`.
* `E_W` (`Blk.measure_EW_le`): `P(∃ t < n, 4 d L_P < ‖W_t‖²) ≤ 1/(2n)`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace ENNReal NNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Anchor

open BcoDim.Width

variable {d : ℕ}

/-! ## The gate -/

/-- The gate of the events of Theorem 4.2 of the paper at `v`. -/
def gateV (p : LGPar d) (v : Euc d) (s : LGState d) : Prop :=
  p.StabAB s ∧ ‖s.S (s.mu - v)‖ ^ 2 ≤ 2 * (1 + 9.9) * p.Fmax

theorem measurableSet_gateV (p : LGPar d) (v : Euc d) : MeasurableSet {a : Tup d | gateV p v (ofTup a)} := by
  have h2 : MeasurableSet {a : Tup d | ‖alV (ofTup a) v‖ ^ 2 ≤ 2 * (1 + 9.9) * p.Fmax} :=
    measurableSet_le ((continuous_alV_tup v).norm.measurable.pow_const 2) measurable_const
  exact (measurableSet_stabAB p).inter h2

/-! ## (B-cond) at the depth of the potential -/

theorem quadB_terms_le' {η lam Dm D N y dL : ℝ} (he : 0 < η) (hl : 0 < lam) (hDa : |D| ≤ Dm)
    (hN0 : 0 ≤ N) (hN : N ≤ 4 * dL) (hdL : 1 ≤ dL) (hly : lam * |y| ≤ 1)
    (hstep : η * lam * |D| * (N + 1) ≤ 2) :
    η ^ 2 / 2 * (D ^ 2 * N) - η / 8 * η * (lam * D ^ 2 * (N - 1) * y) +
        η / 8 * η ^ 2 / 2 * (lam * D ^ 3 * (N - 1) * N) ≤ (2 + 5 / 8 + 1 / 2) * (η ^ 2 * Dm ^ 2 * dL) := by
  have hD2 : D ^ 2 ≤ Dm ^ 2 := by
    rw [← sq_abs D]
    exact pow_le_pow_left₀ (abs_nonneg _) hDa 2
  have hN1 : |N - 1| ≤ 5 * dL := by
    rw [abs_le]
    constructor <;> linarith
  have hDN : D ^ 2 * N ≤ Dm ^ 2 * (4 * dL) := mul_le_mul hD2 hN hN0 (sq_nonneg _)
  have t1 : η ^ 2 / 2 * (D ^ 2 * N) ≤ 2 * (η ^ 2 * Dm ^ 2 * dL) := by
    have := mul_le_mul_of_nonneg_left hDN (by positivity : (0 : ℝ) ≤ η ^ 2 / 2)
    linarith
  have t2 : -(η / 8 * η * (lam * D ^ 2 * (N - 1) * y)) ≤ 5 / 8 * (η ^ 2 * Dm ^ 2 * dL) := by
    have h3 : 0 ≤ η / 8 * η := by positivity
    have e : |lam * D ^ 2 * (N - 1) * y| = D ^ 2 * |N - 1| * (lam * |y|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hl, abs_of_nonneg (sq_nonneg D)]
      ring
    have h1 : |lam * D ^ 2 * (N - 1) * y| ≤ Dm ^ 2 * (5 * dL) * 1 := by
      rw [e]
      exact mul_le_mul (mul_le_mul hD2 hN1 (abs_nonneg _) (sq_nonneg _)) hly
        (mul_nonneg hl.le (abs_nonneg _)) (mul_nonneg (sq_nonneg _) (by linarith))
    have hneg : -(lam * D ^ 2 * (N - 1) * y) ≤ |lam * D ^ 2 * (N - 1) * y| :=
      (le_abs_self _).trans (abs_neg _).le
    have h4 := mul_le_mul_of_nonneg_left (hneg.trans h1) h3
    linarith
  have t3 : η / 8 * η ^ 2 / 2 * (lam * D ^ 3 * (N - 1) * N) ≤ 1 / 2 * (η ^ 2 * Dm ^ 2 * dL) := by
    have e : η / 8 * η ^ 2 / 2 * (lam * D ^ 3 * (N - 1) * N) =
        η ^ 2 / 16 * (D ^ 2 * N) * (η * lam * (D * (N - 1))) := by ring
    have a2 : |N - 1| ≤ N + 1 := by
      rw [abs_le]
      constructor <;> linarith
    have a1 : D * (N - 1) ≤ |D| * (N + 1) :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left a2 (abs_nonneg _))
    have h1 : η * lam * (D * (N - 1)) ≤ 2 := by
      have := mul_le_mul_of_nonneg_left a1 (mul_nonneg he.le hl.le)
      linarith
    have h3 : 0 ≤ η ^ 2 / 16 * (D ^ 2 * N) := mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) hN0)
    have h5 := mul_le_mul_of_nonneg_left h1 h3
    have h6 := mul_le_mul_of_nonneg_left hDN (by positivity : (0 : ℝ) ≤ η ^ 2 / 16)
    rw [e]
    linarith
  linarith

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

/-- **(B-cond) at depth `2 (1 + 9.9) F_max`**: `P(31 d η² D_max² L_P ≤ B_t(v)) ≤ n⁻²`. -/
theorem bCond_gen (φ : Euc d → ℝ) (σ : ℝ) (ν₀ : ProbabilityMeasure ℝ) (t : ℕ) {s : LGState d}
    (hSA : ∀ x, s.S (s.A x) = x) (v : Euc d) (hv : ‖s.S (s.mu - v)‖ ^ 2 ≤ 2 * (1 + 9.9) * (anchorPar k d n).Fmax) :
    nuN d ν₀ {q | thrB (anchorPar k d n) ≤ quadB (anchorPar k d n) φ σ t s v q.1 q.2} ≤
      ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
  set p := anchorPar k d n with hp
  have hk := hb.valid
  have hm : 6 ≤ p.k.m := hk.R3
  have hD2 : 2 ≤ p.Dmax := p.two_le_Dmax hk.R2 (Real.sqrt_nonneg _) hm
  have hL : 4 ≤ p.LP := hb.four_le_LP
  have hd' : (1 : ℝ) ≤ d := hb.one_le_d_real
  have hl0 : 0 < p.lam := hb.lam_pos
  have he : 0 < p.eta := hb.eta_pos
  have hF : 0 < p.Fmax := hb.Fmax_pos
  have hkap : kap p = p.eta / 8 := Width.Blk.kap_eq
  have hstep : 1 / 4 * p.eta * p.lam * p.Dmax * (1 + p.Wmax ^ 2) ≤ 1 / (2 * d) := hb.step
  have hdL : 1 ≤ (d : ℝ) * p.LP := one_le_mul_of_one_le_of_one_le hd' (by linarith)
  have hWN : 4 * ((d : ℝ) * p.LP) ≤ p.Wmax ^ 2 := by
    rw [p.Wmax_sq hm]
    have hCW : 3 ≤ p.k.CW := hk.R1
    have h9 : (4 : ℝ) ≤ p.k.CW ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right h9 (by linarith)
  have hd2 : 1 / (2 * (d : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hel : 0 ≤ p.eta * p.lam := mul_nonneg he.le hl0.le
  set x := s.S (s.mu - v) with hx
  -- `λ |⟪x, W⟫| ≤ 1` on the good event of the direction
  have hly : ∀ y : ℝ, y ^ 2 ≤ 4 * p.LP * ‖x‖ ^ 2 → p.lam * |y| ≤ 1 := by
    intro y hy
    have hls := p.lam_sq_mul_Fmax hk.pos.2.2 hb.one_le_d hm
    have hc2 : p.k.clam ^ 2 ≤ (1 / 10) ^ 2 := pow_le_pow_left₀ hk.pos.2.1.le hk.R5 2
    have h1 : (p.lam * |y|) ^ 2 ≤ 1 := by
      rw [mul_pow, sq_abs]
      calc p.lam ^ 2 * y ^ 2 ≤ p.lam ^ 2 * (4 * p.LP * (2 * (1 + 9.9) * p.Fmax)) :=
            mul_le_mul_of_nonneg_left (hy.trans (mul_le_mul_of_nonneg_left hv (by linarith))) (sq_nonneg _)
        _ = 4 * (2 * (1 + 9.9)) * p.LP * (p.lam ^ 2 * p.Fmax) := by ring
        _ = 4 * (2 * (1 + 9.9)) * p.k.clam ^ 2 := by
          have hLne : p.LP ≠ 0 := by linarith
          rw [hls]; field_simp [hLne]
        _ ≤ 1 := by nlinarith
    have h0 : 0 ≤ p.lam * |y| := by positivity
    nlinarith
  have hgood : ∀ q : Euc d × ℝ, ‖q.1‖ ^ 2 ≤ 4 * ((d : ℝ) * p.LP) → ⟪x, q.1⟫ ^ 2 ≤ 4 * p.LP * ‖x‖ ^ 2 →
      quadB p φ σ t s v q.1 q.2 ≤ (2 + 5 / 8 + 1 / 2) * (p.eta ^ 2 * p.Dmax ^ 2 * ((d : ℝ) * p.LP)) := by
    intro q hN hy
    have hDa := Width.abs_rdD_le p (by linarith) φ σ t s q.1 q.2
    have hstep' : p.eta * p.lam * |rdD p φ σ t s q.1 q.2| * (‖q.1‖ ^ 2 + 1) ≤ 2 := by
      have hmono := mul_le_mul (mul_le_mul_of_nonneg_left hDa hel)
        (show ‖q.1‖ ^ 2 + 1 ≤ 1 + p.Wmax ^ 2 by linarith) (by positivity) (mul_nonneg hel (by linarith))
      linarith
    rw [Anchor.quadB_eq p φ σ t s hSA v q.1 q.2, hkap, ← hx]
    exact quadB_terms_le' he hl0 hDa (sq_nonneg _) hN hdL (hly _ hy) hstep'
  have hE0 : 0 < p.eta ^ 2 * p.Dmax ^ 2 * ((d : ℝ) * p.LP) :=
    mul_pos (mul_pos (pow_pos he 2) (pow_pos (by linarith) 2)) (by linarith)
  have hsubq : {q : Euc d × ℝ | thrB p ≤ quadB p φ σ t s v q.1 q.2} ⊆
      ({w : Euc d | 4 * ((d : ℝ) * p.LP) < ‖w‖ ^ 2} ∪ {w | 4 * p.LP * ‖x‖ ^ 2 < ⟪x, w⟫ ^ 2}) ×ˢ
        (Set.univ : Set ℝ) := by
    intro q hq
    have hq' : 31 * (d : ℝ) * p.eta ^ 2 * p.Dmax ^ 2 * p.LP ≤ quadB p φ σ t s v q.1 q.2 := hq
    refine Set.mem_prod.mpr ⟨?_, Set.mem_univ _⟩
    by_contra hc'
    rw [Set.mem_union, not_or] at hc'
    have h1 : ‖q.1‖ ^ 2 ≤ 4 * ((d : ℝ) * p.LP) := by
      by_contra h
      exact hc'.1 (not_le.mp h)
    have h2 : ⟪x, q.1⟫ ^ 2 ≤ 4 * p.LP * ‖x‖ ^ 2 := by
      by_contra h
      exact hc'.2 (not_le.mp h)
    have := hgood q h1 h2
    nlinarith
  have hcp : exp (-p.LP) ≤ 1 / (2 * (n : ℝ) ^ 2) ∧ 2 * exp (-(2 * p.LP)) ≤ 1 / (2 * (n : ℝ) ^ 2) :=
    p.exp_LP_le hb.two_le_n hm
  have hb1 := (gam_norm_sq_tail hL hb.one_le_d).trans hcp.1
  have hb2 := (gam_inner_sq_tail x (by linarith : (0 : ℝ) ≤ p.LP)).trans hcp.2
  have hbu := measureReal_union_le (μ := gam d) {w : Euc d | 4 * ((d : ℝ) * p.LP) < ‖w‖ ^ 2}
    {w | 4 * p.LP * ‖x‖ ^ 2 < ⟪x, w⟫ ^ 2}
  have hhalf : 1 / (2 * (n : ℝ) ^ 2) + 1 / (2 * (n : ℝ) ^ 2) = 1 / (n : ℝ) ^ 2 := by ring
  calc _ ≤ nuN d ν₀ (({w : Euc d | 4 * ((d : ℝ) * p.LP) < ‖w‖ ^ 2} ∪ {w | 4 * p.LP * ‖x‖ ^ 2 < ⟪x, w⟫ ^ 2}) ×ˢ
          (Set.univ : Set ℝ)) := measure_mono hsubq
    _ = gam d ({w : Euc d | 4 * ((d : ℝ) * p.LP) < ‖w‖ ^ 2} ∪ {w | 4 * p.LP * ‖x‖ ^ 2 < ⟪x, w⟫ ^ 2}) := by
        rw [nuN, Measure.prod_prod, measure_univ, mul_one]
    _ = ENNReal.ofReal ((gam d).real ({w : Euc d | 4 * ((d : ℝ) * p.LP) < ‖w‖ ^ 2} ∪
          {w | 4 * p.LP * ‖x‖ ^ 2 < ⟪x, w⟫ ^ 2})) := (ofReal_measureReal (μ := gam d)).symm
    _ ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) := ENNReal.ofReal_le_ofReal (by linarith)

/-- **The quadratic part, one round**: `P(1 ≤ t, gate at t, 31 d η² D_max² L_P ≤ B_t(v)) ≤ n⁻²`. -/
theorem measure_BV_round_le (hRM : RunMeasN) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (v : Euc d)
    {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω) (t : ℕ) :
    G.P {ω | 1 ≤ t ∧ gateV (anchorPar k d n) v (stR (anchorPar k d n) φ σ G t ω) ∧
        thrB (anchorPar k d n) ≤ quadB (anchorPar k d n) φ σ t (stR (anchorPar k d n) φ σ G t ω) v (G.W t ω)
          (G.Z t ω)} ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
  have hst := hRM k d n φ hφ σ Ω G t
  set C : Set (Tup d × (Euc d × ℝ)) := {a | 1 ≤ t ∧ gateV (anchorPar k d n) v (ofTup a.1) ∧
    thrB (anchorPar k d n) ≤ quadBc (anchorPar k d n) φ σ t (ofTup a.1) v a.2.1 a.2.2} with hCdef
  have hC : MeasurableSet C := by
    have h1 : MeasurableSet {a : Tup d × (Euc d × ℝ) | gateV (anchorPar k d n) v (ofTup a.1)} :=
      measurable_fst (measurableSet_gateV _ v)
    have h2 : MeasurableSet {a : Tup d × (Euc d × ℝ) |
        thrB (anchorPar k d n) ≤ quadBc (anchorPar k d n) φ σ t (ofTup a.1) v a.2.1 a.2.2} :=
      measurableSet_le measurable_const (measurable_quadBc_tup _ hφ σ t v)
    by_cases ht : 1 ≤ t
    · have e : C = {a : Tup d × (Euc d × ℝ) | gateV (anchorPar k d n) v (ofTup a.1)} ∩
          {a | thrB (anchorPar k d n) ≤ quadBc (anchorPar k d n) φ σ t (ofTup a.1) v a.2.1 a.2.2} := by
        ext a
        simp only [hCdef, Set.mem_ofPred_eq, Set.mem_inter_iff, ht, true_and]
      rw [e]
      exact h1.inter h2
    · have e : C = ∅ := by
        ext a
        simp only [hCdef, Set.mem_ofPred_eq, ht, false_and, Set.mem_empty_iff_false]
      rw [e]
      exact MeasurableSet.empty
  have hB := measurableSet_frozen_state hst hC
  have hsub : {ω | 1 ≤ t ∧ gateV (anchorPar k d n) v (stR (anchorPar k d n) φ σ G t ω) ∧
      thrB (anchorPar k d n) ≤ quadB (anchorPar k d n) φ σ t (stR (anchorPar k d n) φ σ G t ω) v (G.W t ω)
        (G.Z t ω)} ⊆
      {ω | (ω, LGSettingWN.U G t ω) ∈ {x : Ω × (Euc d × ℝ) |
        (LGState.tup ((anchorPar k d n).run φ σ (G.wseq x.1) (G.zseq x.1) t), x.2) ∈ C}} := by
    rintro ω ⟨ht, hg, hq⟩
    have hSA : ∀ x, (stR (anchorPar k d n) φ σ G t ω).S ((stR (anchorPar k d n) φ σ G t ω).A x) = x :=
      hb.run_SA φ σ (G.wseq ω) (G.zseq ω) t
    have hq' : thrB (anchorPar k d n) ≤
        quadBc (anchorPar k d n) φ σ t (stR (anchorPar k d n) φ σ G t ω) v (G.W t ω) (G.Z t ω) := by
      rw [← quadB_eq_quadBc _ φ σ t hSA]
      exact hq
    exact ⟨ht, hg, hq'⟩
  refine (measure_mono hsub).trans (frozen_le G t hB fun ω => ?_)
  by_cases hg : 1 ≤ t ∧ gateV (anchorPar k d n) v (stR (anchorPar k d n) φ σ G t ω)
  · have hSA : ∀ x, (stR (anchorPar k d n) φ σ G t ω).S ((stR (anchorPar k d n) φ σ G t ω).A x) = x :=
      hb.run_SA φ σ (G.wseq ω) (G.zseq ω) t
    have e : {q : Euc d × ℝ | (ω, q) ∈ {x : Ω × (Euc d × ℝ) |
        (LGState.tup ((anchorPar k d n).run φ σ (G.wseq x.1) (G.zseq x.1) t), x.2) ∈ C}} ⊆
        {q | thrB (anchorPar k d n) ≤
          quadB (anchorPar k d n) φ σ t (stR (anchorPar k d n) φ σ G t ω) v q.1 q.2} := by
      rintro q ⟨-, -, hq⟩
      show thrB (anchorPar k d n) ≤ quadB (anchorPar k d n) φ σ t (stR (anchorPar k d n) φ σ G t ω) v q.1 q.2
      rw [quadB_eq_quadBc _ φ σ t hSA]
      exact hq
    exact (measure_mono e).trans (bCond_gen hb φ σ (G.N t) t hSA v hg.2.2)
  · have e : {q : Euc d × ℝ | (ω, q) ∈ {x : Ω × (Euc d × ℝ) |
        (LGState.tup ((anchorPar k d n).run φ σ (G.wseq x.1) (G.zseq x.1) t), x.2) ∈ C}} = ∅ := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨ht, hg', -⟩
      exact hg ⟨ht, hg'⟩
    rw [e, measure_empty]
    exact zero_le

/-- **The quadratic part** at `v`: `P(∃ t < n, 1 ≤ t, gate at t, 31 d η² D_max² L_P ≤ B_t(v)) ≤ 1/n`. -/
theorem measure_GBV_le (hRM : RunMeasN) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (v : Euc d)
    {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω) :
    G.P {ω | ∃ t < n, 1 ≤ t ∧ gateV (anchorPar k d n) v (stR (anchorPar k d n) φ σ G t ω) ∧
        thrB (anchorPar k d n) ≤ quadB (anchorPar k d n) φ σ t (stR (anchorPar k d n) φ σ G t ω) v (G.W t ω)
          (G.Z t ω)} ≤ ENNReal.ofReal (1 / n) := by
  have hn : (0 : ℝ) < n := hb.n_pos
  have hset : {ω | ∃ t < n, 1 ≤ t ∧ gateV (anchorPar k d n) v (stR (anchorPar k d n) φ σ G t ω) ∧
        thrB (anchorPar k d n) ≤ quadB (anchorPar k d n) φ σ t (stR (anchorPar k d n) φ σ G t ω) v (G.W t ω)
          (G.Z t ω)} =
      ⋃ t ∈ range n, {ω | 1 ≤ t ∧ gateV (anchorPar k d n) v (stR (anchorPar k d n) φ σ G t ω) ∧
        thrB (anchorPar k d n) ≤ quadB (anchorPar k d n) φ σ t (stR (anchorPar k d n) φ σ G t ω) v (G.W t ω)
          (G.Z t ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_range, exists_prop]
  rw [hset]
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (sum_le_sum fun t _ => measure_BV_round_le hb hRM hφ σ v G t).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp

/-- **The event `E_W`**: `P(∃ t < n, 4 d L_P < ‖W_t‖²) ≤ 1/(2n)`. -/
theorem measure_EW_le {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω) :
    G.P {ω | ∃ t < n, 4 * ((d : ℝ) * (anchorPar k d n).LP) < ‖G.W t ω‖ ^ 2} ≤ ENNReal.ofReal (1 / (2 * n)) := by
  have := G.isProb
  have hn : (0 : ℝ) < n := hb.n_pos
  set B : Set (Euc d × ℝ) := {w : Euc d | 4 * ((d : ℝ) * (anchorPar k d n).LP) < ‖w‖ ^ 2} ×ˢ Set.univ with hBdef
  have hBm : MeasurableSet B :=
    (measurableSet_lt measurable_const (continuous_norm.measurable.pow_const 2)).prod MeasurableSet.univ
  have hround : ∀ t, G.P {ω | 4 * ((d : ℝ) * (anchorPar k d n).LP) < ‖G.W t ω‖ ^ 2} ≤
      ENNReal.ofReal (1 / (2 * (n : ℝ) ^ 2)) := by
    intro t
    have hU : Measurable (LGSettingWN.U G t) := (LGSettingWN.measurable_U G t).mono (G.F.le (t + 1)) le_rfl
    have e : {ω | 4 * ((d : ℝ) * (anchorPar k d n).LP) < ‖G.W t ω‖ ^ 2} = LGSettingWN.U G t ⁻¹' B := by
      ext ω
      simp [hBdef, LGSettingWN.U]
    rw [e, ← Measure.map_apply hU hBm, LGSettingWN.map_U, hBdef, nuN, Measure.prod_prod, measure_univ, mul_one,
      ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal ((gam_norm_sq_tail hb.four_le_LP hb.one_le_d).trans
      ((anchorPar k d n).exp_LP_le hb.two_le_n hb.m_ge).1)
  have hset : {ω | ∃ t < n, 4 * ((d : ℝ) * (anchorPar k d n).LP) < ‖G.W t ω‖ ^ 2} =
      ⋃ t ∈ range n, {ω | 4 * ((d : ℝ) * (anchorPar k d n).LP) < ‖G.W t ω‖ ^ 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_range, exists_prop]
  rw [hset]
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (sum_le_sum fun t _ => hround t).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp

end Blk

end BcoDim.Anchor
