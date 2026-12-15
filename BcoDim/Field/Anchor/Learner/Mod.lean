/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Learner.Mod
public import BcoDim.Field.Anchor.Learner.LemA
public import BcoDim.Field.Anchor.Learner.LemB
public import BcoDim.Field.Anchor.Learner.Stab

@[expose] public section

/-!
# Theorem 3.3 of the paper at a general comparator under a field noise

`theoremMODN` of `BcoDim/Anchor/Learner/Mod.lean` on a setting under a field noise (`LGSettingF`): the family of
potential increments (`incXF`, read at the state of the run with the realised noise), the event `G_X` by the Bernstein
bound with the noise laws of the rounds at the sample point (`Blk.measure_GX_leF`), the deterministic core with one noise
law per round (`Blk.pot_detF`, the proof of `Blk.pot_det` with `integral_xiA_leF`), and the event
`¬ ModGood ⊆ ¬S ∪ E_W ∪ G_X ∪ G_B` of probability at most `6/n` (`Blk.measure_not_modGood_leF`), hence
`theoremMODF : TheoremMODF` and `p1F : Width.P1F`. The deterministic lemmas (`cX`, `Blk.gate_of_pot`,
`Blk.trace_sum_le`, `Blk.mod_arith`) are those of the N3 file.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace ENNReal NNReal

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Probability

namespace BcoDim.Anchor

open BcoDim.Width

variable {d : ℕ}

section Family

variable (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (v : Euc d) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω)


/-- The increments of `G_X`: `1{1 ≤ t < T, gate at t} ξ_t(v)` at the state of round `t`. -/
noncomputable def incXF (T t : ℕ) (pr : Ω × (Euc d × ℝ)) : ℝ :=
  cX p v T t (stRF p φ σ G t pr.1) * xiA p φ σ t (stRF p φ σ G t pr.1) v pr.2.1 pr.2.2

end Family

theorem measurable_incXF (hRM : RunMeasF) (k : LGConst) (n : ℕ) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ)
    (v : Euc d) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω) (T t : ℕ) :
    Measurable[(G.F t).prod inferInstance] (incXF (anchorPar k d n) φ σ v G T t) := by
  have hst := hRM k d n φ hφ σ Ω G t
  have hΦ : Measurable (fun a : Tup d × (Euc d × ℝ) =>
      cX (anchorPar k d n) v T t (ofTup a.1) * xiA (anchorPar k d n) φ σ t (ofTup a.1) v a.2.1 a.2.2) :=
    ((measurable_cX_tup _ v T t).comp measurable_fst).mul (measurable_xiA_tup _ hφ σ t v)
  exact measurable_frozen_state hst hΦ

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

/-- `E exp(|incXF|/α_ξ) ≤ 2`, the gate closed or open. -/
theorem psi_incXF {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (v : Euc d) {Ω : Type} [MeasurableSpace Ω]
    (G : LGSettingF d Ω) (T t : ℕ) (ω : Ω) :
    ∫⁻ u, ENNReal.ofReal (exp (|incXF (anchorPar k d n) φ σ v G T t (ω, u)| / alX (anchorPar k d n))) ∂(nuF d (G.lawAt t ω)) ≤
      2 := by
  set s := stRF (anchorPar k d n) φ σ G t ω with hs
  by_cases h : 1 ≤ t ∧ t < T ∧ gateV (anchorPar k d n) v s
  · have hc : cX (anchorPar k d n) v T t s = 1 := by
      unfold cX
      rw [ite_eq_left h]
    have e : ∀ u : Euc d × ℝ, incXF (anchorPar k d n) φ σ v G T t (ω, u) =
        xiA (anchorPar k d n) φ σ t s v u.1 u.2 := by
      intro u
      simp only [incXF, ← hs, hc, one_mul]
    simp only [e]
    exact psi_xiAF hb hφ σ (G.lawAt t ω) t s v h.2.2.2
  · have hc : cX (anchorPar k d n) v T t s = 0 := by
      unfold cX
      rw [ite_eq_right h]
    have e : ∀ u : Euc d × ℝ, incXF (anchorPar k d n) φ σ v G T t (ω, u) = 0 := by
      intro u
      simp only [incXF, ← hs, hc, zero_mul]
    simp only [e, abs_zero, zero_div, exp_zero, ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one]
    norm_num

/-- **`G_X`**: `P(∃ T ≤ n, N̄_X ≤ Σ_{t<n}(incX_T - E incX_T)) ≤ 1/n`. -/
theorem measure_GX_leF (hRM : RunMeasF) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (v : Euc d)
    {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω) :
    G.P {ω | ∃ T ∈ range (n + 1), nX (anchorPar k d n) ≤
        ∑ t ∈ range n, (incXF (anchorPar k d n) φ σ v G T t (ω, G.U t ω) -
          ∫ u, incXF (anchorPar k d n) φ σ v G T t (ω, u) ∂(nuF d (G.lawAt t ω)))} ≤ ENNReal.ofReal (1 / n) := by
  have := G.isProb
  have hn2 := hb.two_le_n
  have hn : (0 : ℝ) < n := hb.n_pos
  have hprod : (1 : ℝ) ≤ n * (n + 1) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    nlinarith
  have hL0 : 0 ≤ log ((n : ℝ) * (n + 1)) := log_nonneg hprod
  have hLN : log ((n : ℝ) * (n + 1)) ≤ n := by
    rw [log_le_iff_le_exp (by linarith)]
    exact mul_succ_le_exp hn2
  have h := G.bernstein_unionF (range (n + 1))
    (g := fun T t => incXF (anchorPar k d n) φ σ v G T t) (fun T t => measurable_incXF hRM k n hφ σ v G T t)
    (α := fun _ => alX (anchorPar k d n)) (fun _ => alX_pos hb)
    (fun T t ω => psi_incXF hb hφ σ v G T t ω) n hL0 hLN
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · rfl
  · congr 1
    rw [card_range, exp_neg, exp_log (by linarith)]
    push_cast
    field_simp

/-! ## The deterministic core -/

/-- **The deterministic core of Theorem 3.3 of the paper**: on `S`, off `E_W`, off `G_B` and off `G_X`, the
potential bound `½|μ_T - v|²_{P_T} + η Σ_{r<T} (F_r - φ(v)) < F_max` holds at every `T ≤ n`. -/
theorem pot_detF (hBA : BiasAF) (hBB : BiasBF) (hFY : FocusY) (hCF : CloudFacts) {φ : Euc d → ℝ}
    (hφc : ConvexOn ℝ Set.univ φ) (hφL : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {v : Euc d}
    (hv : ‖v‖ ≤ √(d : ℝ))
    (hρ : ∀ x, (anchorPar k d n).eta * n * (φ v - φ x) ≤ 9.9 * (anchorPar k d n).Fmax)
    (w : ℕ → Euc d) (z : ℕ → ℝ) (Ls : ℕ → NoiseLaw (Euc d)) (hS : StabRun (anchorPar k d n) φ σ w z)
    (hW : ∀ t < n, ‖w t‖ ^ 2 ≤ 4 * ((d : ℝ) * (anchorPar k d n).LP))
    (hQ : ∀ t < n, 1 ≤ t → gateV (anchorPar k d n) v ((anchorPar k d n).run φ σ w z t) →
      quadB (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) v (w t) (z t) < thrB (anchorPar k d n))
    (hX : ∀ T ≤ n, (∀ t, 1 ≤ t → t < T → gateV (anchorPar k d n) v ((anchorPar k d n).run φ σ w z t)) →
      ∑ t ∈ Ico 1 T, (xiA (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) v (w t) (z t) -
        ∫ q, xiA (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) v q.1 q.2 ∂(nuF d (Ls t))) <
          nX (anchorPar k d n)) :
    ∀ T ≤ n, pot ((anchorPar k d n).run φ σ w z T) v + (anchorPar k d n).eta *
      ∑ r ∈ range T, (cloudMean φ ((anchorPar k d n).run φ σ w z r) - φ v) < (anchorPar k d n).Fmax := by
  set p := anchorPar k d n with hp
  have he : 0 < p.eta := hb.eta_pos
  have hn : (0 : ℝ) < n := hb.n_pos
  have hF : 0 < p.Fmax := hb.Fmax_pos
  have hd : (1 : ℝ) ≤ d := hb.one_le_d_real
  have hv2 : ‖v‖ ^ 2 ≤ d := by
    have := pow_le_pow_left₀ (norm_nonneg _) hv 2
    rwa [sq_sqrt (by linarith)] at this
  have harith := mod_arith hb
  rw [← hp] at harith
  have hthr : 0 ≤ thrB p := by
    have := hb.Dmax_pos
    have := hb.LP_pos
    unfold thrB
    positivity
  intro T
  induction T using Nat.strong_induction_on with
  | _ T ih =>
  intro hT
  have hgate : ∀ t, 1 ≤ t → t < T → gateV p v (p.run φ σ w z t) := fun t _ htT =>
    gate_of_pot hb hφc hφL hρ (by omega) (hS.1 t (by omega : t ≤ n)) (ih t htT (by omega))
  have hpot0 : pot (p.run φ σ w z 0) v ≤ (d : ℝ) / 2 * d := by
    show pot p.init v ≤ _
    rw [hb.pot_init]
    exact mul_le_mul_of_nonneg_left hv2 (by positivity)
  rcases Nat.eq_zero_or_pos T with h0 | hpos
  · subst h0
    simp only [range_zero, sum_empty, mul_zero, add_zero]
    have : (d : ℝ) / 2 * d ≤ p.Fmax / 2 := by
      have h1 : 0 ≤ nX p := by
        unfold nX
        have := alX_pos hb
        positivity
      have h2 : 0 ≤ 16 / p.lam * ((d : ℝ) * p.LP + n * ((p.eta * p.lam * p.Dmax / 8) ^ 2 *
          (17 * ((d : ℝ) * p.LP) ^ 2))) := by
        have := hb.lam_pos
        have := hb.LP_pos
        positivity
      have h3 : 0 ≤ p.eta * (√(d : ℝ) + 1) := by positivity
      have h4 : 0 ≤ (n : ℝ) * thrB p := by positivity
      linarith
    linarith
  -- the expansion of the potential
  set R := fun t => p.run φ σ w z t with hR
  set xi : ℕ → ℝ := fun t => xiA p φ σ t (R t) v (w t) (z t) with hxi
  set m : ℕ → ℝ := fun t => ∫ q, xiA p φ σ t (R t) v q.1 q.2 ∂(nuF d (Ls t)) with hm
  set tr : ℕ → ℝ := fun t => 2 * p.eta * rdD p φ σ t (R t) (w t) (z t) * (‖w t‖ ^ 2 - d) with htr
  set qd : ℕ → ℝ := fun t => quadB p φ σ t (R t) v (w t) (z t) with hqd
  set Fv : ℕ → ℝ := fun t => cloudMean φ (R t) - φ v with hFv
  have hpot := hb.pot_run_eq φ σ w z T v
  have hlin : ∀ t, linA p φ σ t (R t) v (w t) (z t) = xi t + tr t := by
    intro t
    simp only [hxi, htr, xiA]
    ring
  have hsplit : ∑ t ∈ range T, (linA p φ σ t (R t) v (w t) (z t) + quadB p φ σ t (R t) v (w t) (z t)) =
      ∑ t ∈ Ico 1 T, xi t + ∑ t ∈ range T, tr t + ∑ t ∈ range T, qd t := by
    rw [← sum_range_eq_Ico_one_of_zero xi (xiA_round_zero p φ σ _ v _ _) T, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [hlin t]
  have hpotT : pot (R T) v = pot (R 0) v + (∑ t ∈ Ico 1 T, xi t + ∑ t ∈ range T, tr t + ∑ t ∈ range T, qd t) := by
    rw [← hsplit]
    exact hpot
  -- Bernstein
  have hXT := hX T hT hgate
  rw [sum_sub_distrib] at hXT
  have hmean : ∑ t ∈ Ico 1 T, m t ≤ -p.eta * ∑ t ∈ Ico 1 T, Fv t + 6 * p.eta := by
    have h1 : ∀ t ∈ Ico 1 T, m t ≤ -p.eta * Fv t + 6 * p.eta / n := by
      intro t ht
      obtain ⟨ht1, htT⟩ := mem_Ico.1 ht
      have hg := hgate t ht1 htT
      exact integral_xiA_leF hb hBA hBB hFY hCF hφc hφL hσ0 hσ1 (Ls t) ht1 (hb.run_SA φ σ w z t) hg.1
        (hS.2 t ht1 (by omega : t ≤ n)) hg.2
    have h2 : ∑ t ∈ Ico 1 T, (6 * p.eta / n) ≤ 6 * p.eta := by
      calc ∑ t ∈ Ico 1 T, (6 * p.eta / n) ≤ ∑ t ∈ range n, (6 * p.eta / n) := by
            refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
            intro t ht
            rw [mem_range]
            have := (mem_Ico.1 ht).2
            omega
        _ = 6 * p.eta := by
            rw [sum_const, card_range, nsmul_eq_mul]
            field_simp
    calc ∑ t ∈ Ico 1 T, m t ≤ ∑ t ∈ Ico 1 T, (-p.eta * Fv t + 6 * p.eta / n) := sum_le_sum h1
      _ = -p.eta * ∑ t ∈ Ico 1 T, Fv t + ∑ t ∈ Ico 1 T, (6 * p.eta / n) := by
          rw [sum_add_distrib, mul_sum]
      _ ≤ -p.eta * ∑ t ∈ Ico 1 T, Fv t + 6 * p.eta := by linarith
  -- the trace part
  have htrace : ∑ t ∈ range T, tr t ≤ 16 / p.lam * ((d : ℝ) * p.LP + n * ((p.eta * p.lam * p.Dmax / 8) ^ 2 *
      (17 * ((d : ℝ) * p.LP) ^ 2))) :=
    trace_sum_le hb φ σ w z hT (hS.1 T hT) hW
  -- the quadratic part
  have hquad : ∑ t ∈ range T, qd t ≤ n * thrB p := by
    calc ∑ t ∈ range T, qd t ≤ ∑ _t ∈ range T, thrB p := by
          refine sum_le_sum fun t ht => ?_
          have htT := mem_range.1 ht
          rcases Nat.eq_zero_or_pos t with h0 | h1
          · subst h0
            simp only [hqd, quadB_round_zero]
            exact hthr
          · exact (hQ t (by omega) h1 (hgate t h1 htT)).le
      _ = T * thrB p := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ n * thrB p := by
          have : (T : ℝ) ≤ n := by exact_mod_cast hT
          exact mul_le_mul_of_nonneg_right this hthr
  -- the first cloud
  have hF0 : p.eta * Fv 0 ≤ p.eta * (√(d : ℝ) + 1) := by
    have h := cloudMean_init_sub_le hb hφL v (k := k) (n := n)
    have h' : Fv 0 ≤ √(d : ℝ) + 1 := by
      show cloudMean φ p.init - φ v ≤ _
      linarith
    exact mul_le_mul_of_nonneg_left h' he.le
  have hsumF : p.eta * ∑ r ∈ range T, Fv r = p.eta * Fv 0 + p.eta * ∑ t ∈ Ico 1 T, Fv t := by
    rw [sum_range_eq_add_Ico_one Fv hpos]
    ring
  show pot (R T) v + p.eta * ∑ r ∈ range T, Fv r < p.Fmax
  rw [hsumF, hpotT]
  have hpot0' : pot (R 0) v ≤ (d : ℝ) / 2 * d := hpot0
  linarith

/-! ## The event -/

/-- **Theorem 3.3 of the paper** at `v`, from the facts of (P1) it uses. -/
theorem measure_not_modGood_leF (hBA : BiasAF) (hBB : BiasBF) (hFY : FocusY) (hCF : CloudFacts) (hRM : RunMeasF)
    {φ : Euc d → ℝ} (hφc : ConvexOn ℝ Set.univ φ) (hφL : LipschitzWith 1 φ) {v : Euc d} (hv : ‖v‖ ≤ √(d : ℝ))
    (hρ : ∀ x, (anchorPar k d n).eta * n * (φ v - φ x) ≤ 9.9 * (anchorPar k d n).Fmax)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω) :
    G.P {ω | ¬ ModGood (anchorPar k d n) φ σ v (G.wseq ω) (G.zseq ω)} ≤ ENNReal.ofReal (6 / n) := by
  set p := anchorPar k d n with hp
  have hφ : Continuous φ := hφL.continuous
  have hn : (0 : ℝ) < n := hb.n_pos
  set B1 := {ω | ¬ StabRun p φ σ (G.wseq ω) (G.zseq ω)} with hB1
  set B2 := {ω | ∃ t < n, 4 * ((d : ℝ) * p.LP) < ‖G.W t ω‖ ^ 2} with hB2
  set B3 := {ω | ∃ T ∈ range (n + 1), nX p ≤
        ∑ t ∈ range n, (incXF p φ σ v G T t (ω, G.U t ω) - ∫ u, incXF p φ σ v G T t (ω, u) ∂(nuF d (G.lawAt t ω)))}
    with hB3
  set B4 := {ω | ∃ t < n, 1 ≤ t ∧ gateV p v (stRF p φ σ G t ω) ∧
        thrB p ≤ quadB p φ σ t (stRF p φ σ G t ω) v (G.W t ω) (G.Z t ω)} with hB4
  have hsub : {ω | ¬ ModGood p φ σ v (G.wseq ω) (G.zseq ω)} ⊆ B1 ∪ B2 ∪ B3 ∪ B4 := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, not_or] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    apply hω
    have hS : StabRun p φ σ (G.wseq ω) (G.zseq ω) := by
      by_contra h
      exact h1 h
    have hW : ∀ t < n, ‖G.wseq ω t‖ ^ 2 ≤ 4 * ((d : ℝ) * p.LP) := by
      intro t ht
      by_contra h
      exact h2 ⟨t, ht, lt_of_not_ge h⟩
    have hQ : ∀ t < n, 1 ≤ t → gateV p v (p.run φ σ (G.wseq ω) (G.zseq ω) t) →
        quadB p φ σ t (p.run φ σ (G.wseq ω) (G.zseq ω) t) v (G.wseq ω t) (G.zseq ω t) < thrB p := by
      intro t ht ht1 hg
      by_contra h
      exact h4 ⟨t, ht, ht1, hg, le_of_not_gt h⟩
    have hX : ∀ T ≤ n, (∀ t, 1 ≤ t → t < T → gateV p v (p.run φ σ (G.wseq ω) (G.zseq ω) t)) →
        ∑ t ∈ Ico 1 T, (xiA p φ σ t (p.run φ σ (G.wseq ω) (G.zseq ω) t) v (G.wseq ω t) (G.zseq ω t) -
          ∫ q, xiA p φ σ t (p.run φ σ (G.wseq ω) (G.zseq ω) t) v q.1 q.2 ∂(nuF d (G.lawAt t ω))) < nX p := by
      intro T hT hgates
      have hT3 : ¬ (nX p ≤ ∑ t ∈ range n, (incXF p φ σ v G T t (ω, G.U t ω) -
          ∫ u, incXF p φ σ v G T t (ω, u) ∂(nuF d (G.lawAt t ω)))) := fun h => h3 ⟨T, mem_range.2 (by omega), h⟩
      push Not at hT3
      have e : ∀ t, incXF p φ σ v G T t (ω, G.U t ω) - ∫ u, incXF p φ σ v G T t (ω, u) ∂(nuF d (G.lawAt t ω)) =
          if 1 ≤ t ∧ t < T then (xiA p φ σ t (p.run φ σ (G.wseq ω) (G.zseq ω) t) v (G.wseq ω t) (G.zseq ω t) -
            ∫ q, xiA p φ σ t (p.run φ σ (G.wseq ω) (G.zseq ω) t) v q.1 q.2 ∂(nuF d (G.lawAt t ω))) else 0 := by
        intro t
        by_cases h : 1 ≤ t ∧ t < T
        · have hc : cX p v T t (stRF p φ σ G t ω) = 1 := by
            unfold cX
            rw [ite_eq_left ⟨h.1, h.2, hgates t h.1 h.2⟩]
          simp only [incXF, hc, one_mul, ite_eq_left h]
          rfl
        · have hc : cX p v T t (stRF p φ σ G t ω) = 0 := by
            unfold cX
            rw [ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩)]
          simp only [incXF, hc, zero_mul, integral_zero, sub_zero, ite_eq_right h]
      rw [sum_congr rfl fun t _ => e t, ← sum_filter] at hT3
      have hfil : (range n).filter (fun t => 1 ≤ t ∧ t < T) = Ico 1 T := by
        ext t
        simp only [mem_filter, mem_range, mem_Ico]
        omega
      rw [hfil] at hT3
      exact hT3
    exact ⟨hS.1, hS.2, pot_detF hb hBA hBB hFY hCF hφc hφL hσ0 hσ1 hv hρ _ _ (fun r => G.lawAt r ω) hS hW hQ hX⟩
  have h1 := measure_not_stabRun_leF hb hCF hBB hRM hφc hφL hσ0 hσ1 G
  have h2 := measure_EW_leF hb G
  have h3 := measure_GX_leF hb hRM hφ σ v G
  have h4 := measure_GBV_leF hb hRM hφ σ v G
  calc G.P {ω | ¬ ModGood p φ σ v (G.wseq ω) (G.zseq ω)} ≤ G.P (B1 ∪ B2 ∪ B3 ∪ B4) := measure_mono hsub
    _ ≤ G.P (B1 ∪ B2 ∪ B3) + G.P B4 := measure_union_le _ _
    _ ≤ G.P (B1 ∪ B2) + G.P B3 + G.P B4 := add_le_add (measure_union_le _ _) le_rfl
    _ ≤ G.P B1 + G.P B2 + G.P B3 + G.P B4 := add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
    _ ≤ ENNReal.ofReal (3 / n) + ENNReal.ofReal (1 / (2 * n)) + ENNReal.ofReal (1 / n) +
          ENNReal.ofReal (1 / n) := add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ = ENNReal.ofReal (3 / n + 1 / (2 * n) + 1 / n + 1 / n) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (6 / n) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : (3 : ℝ) / n + 1 / (2 * n) + 1 / n + 1 / n = 11 / 2 * (1 / n) := by ring
        have e2 : (6 : ℝ) / n = 6 * (1 / n) := by ring
        rw [e1, e2]
        have : 0 < 1 / (n : ℝ) := by positivity
        linarith

end Blk

/-! ## Theorem 3.3 of the paper and (P1) -/
/-- **Theorem 3.3 of the paper** under a field noise, items 1 and 2 at a general comparator. -/
theorem theoremMODF : TheoremMODF := by
  intro k hk d n hd hn hs φ hφc hφL v hv hρ σ hσ0 hσ1 Ω _ G
  have hb : Blk k d n := blk_of_p1Step p1Step hk hd hn hs
  exact Blk.measure_not_modGood_leF hb biasAF biasBF focusY cloudFacts runMeasF hφc hφL hv hρ hσ0 hσ1 G

/-- **(P1)** under a field noise, the interface `BcoDim/Field/Anchor/Spec/P1.lean`, proved. -/
theorem p1F : Width.P1F :=
  ⟨theoremMODF, p1Step, cloudFacts, biasAF, biasBF, psiAF, bCondF, focusY, runMeasF⟩

end BcoDim.Anchor
