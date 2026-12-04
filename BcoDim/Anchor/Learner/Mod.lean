/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Learner.LemB
public import BcoDim.Anchor.Learner.LemA
public import BcoDim.Anchor.Learner.LogDet
public import BcoDim.Anchor.Learner.RunMeas
public import BcoDim.Anchor.Learner.Stab

@[expose] public section

/-!
# Theorem 4.2 of the paper at a general comparator

The comparator `v` is fixed before the run, `‖v‖ ≤ d^{1/2}` and `η n (φ(v) - φ(x)) ≤ 9.9 F_max` for every `x`.

* The family of potential increments (`cX`, `incX`): round `t` of horizon `T` contributes `1{1 ≤ t < T, gate at t} ξ_t(v)`, with
  `ξ_t(v) = A_t(v) - 2 η D_t (‖W_t‖² - d)` of `Learner/LemA.lean` and the gate `gateV` of `Learner/LemB.lean`;
  `bernstein_unionN` over `T ≤ n` bounds the event `G_X` by `1/n` (`Blk.measure_GX_le`).
* The deterministic core (`Blk.pot_det`), by strong induction on `T ≤ n`: the potential bound at every earlier state
  gives the gate there (`Blk.gate_of_pot`, with `ρ_v ≤ 9.9`); the potential telescopes (`pot_run_eq`) into the
  increments `ξ_t` (Bernstein, mean at most `-η(F_t - φ(v)) + 6η/n` by `integral_xiA_le`), the trace part
  `2 η D_t (‖W_t‖² - d) = (16/λ) c_t (‖W_t‖² - d)` (the trace inequality through `sum_trace_le`, `Blk.trace_sum_le`) and the
  quadratic part `B_t(v) < 31 d η² D_max² L_P` (`Learner/LemB.lean`); the constants close by `R7` of
  `LGConst.Valid` (`Blk.mod_arith`).
* The event: `¬ ModGood ⊆ ¬S ∪ E_W ∪ G_X ∪ G_B`, of probability at most `3/n + 1/(2n) + 1/n + 1/n ≤ 6/n`
  (`Blk.measure_not_modGood_le`), hence `theoremMODN : TheoremMODN` and `p1N : Width.P1N`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace ENNReal NNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Anchor

open BcoDim.Width

variable {d : ℕ}

/-! ## The family of potential increments -/

/-- The level of `G_X`, `66 α_ξ (n log(n(n + 1)))^{1/2}`. -/
noncomputable def nX (p : LGPar d) : ℝ := 66 * alX p * √(p.n * log (p.n * (p.n + 1)))

section Family

variable (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (v : Euc d) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω)

open Classical in
/-- The coefficient of round `t` in the family of horizon `T`: `1{1 ≤ t < T, gate at t}`. -/
noncomputable def cX (T t : ℕ) (s : LGState d) : ℝ := if 1 ≤ t ∧ t < T ∧ gateV p v s then 1 else 0

/-- The increments of `G_X`: `1{1 ≤ t < T, gate at t} ξ_t(v)` at the state of round `t`. -/
noncomputable def incX (T t : ℕ) (pr : Ω × (Euc d × ℝ)) : ℝ :=
  cX p v T t (stR p φ σ G t pr.1) * xiA p φ σ t (stR p φ σ G t pr.1) v pr.2.1 pr.2.2

theorem measurable_cX_tup (T t : ℕ) : Measurable (fun a : Tup d => cX p v T t (ofTup a)) := by
  have hs : MeasurableSet {a : Tup d | 1 ≤ t ∧ t < T ∧ gateV p v (ofTup a)} := by
    have e : {a : Tup d | 1 ≤ t ∧ t < T ∧ gateV p v (ofTup a)} =
        {_a : Tup d | 1 ≤ t ∧ t < T} ∩ {a | gateV p v (ofTup a)} := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, and_assoc]
    rw [e]
    exact (MeasurableSet.const _).inter (measurableSet_gateV p v)
  exact Measurable.ite hs measurable_const measurable_const

end Family

theorem measurable_incX (hRM : RunMeasN) (k : LGConst) (n : ℕ) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ)
    (v : Euc d) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω) (T t : ℕ) :
    Measurable[(G.F t).prod inferInstance] (incX (anchorPar k d n) φ σ v G T t) := by
  have hst := hRM k d n φ hφ σ Ω G t
  have hΦ : Measurable (fun a : Tup d × (Euc d × ℝ) =>
      cX (anchorPar k d n) v T t (ofTup a.1) * xiA (anchorPar k d n) φ σ t (ofTup a.1) v a.2.1 a.2.2) :=
    ((measurable_cX_tup _ v T t).comp measurable_fst).mul (measurable_xiA_tup _ hφ σ t v)
  exact measurable_frozen_state hst hΦ

/-- `Σ_{t ∈ range T} f t = Σ_{t ∈ Ico 1 T} f t` when `f 0 = 0`. -/
theorem sum_range_eq_Ico_one_of_zero (f : ℕ → ℝ) (h0 : f 0 = 0) (T : ℕ) :
    ∑ t ∈ range T, f t = ∑ t ∈ Ico 1 T, f t := by
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT
    simp
  · rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hT, h0, zero_add]

/-- `Σ_{t ∈ range T} f t = f 0 + Σ_{t ∈ Ico 1 T} f t` for `T ≥ 1`. -/
theorem sum_range_eq_add_Ico_one (f : ℕ → ℝ) {T : ℕ} (hT : 0 < T) :
    ∑ t ∈ range T, f t = f 0 + ∑ t ∈ Ico 1 T, f t := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hT]

/-- The reads of round `0` vanish. -/
theorem rdD_round_zero (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (s : LGState d) (w : Euc d) (z : ℝ) :
    rdD p φ σ 0 s w z = 0 :=
  dtrunc_zero p _ _ _

theorem xiA_round_zero (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (s : LGState d) (v w : Euc d) (z : ℝ) :
    xiA p φ σ 0 s v w z = 0 := by
  simp [xiA, linA, rdG, rdH, rdD_round_zero]

theorem quadB_round_zero (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (s : LGState d) (v w : Euc d) (z : ℝ) :
    quadB p φ σ 0 s v w z = 0 := by
  simp [quadB, rdG, rdH, rdD_round_zero]

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

theorem alX_pos : 0 < alX (anchorPar k d n) := by
  have h1 := hb.eta_pos
  have h2 := hb.Dmax_pos
  have h3 := sqrt_pos.2 hb.Fmax_pos
  have h4 := hb.d_pos
  unfold alX
  positivity

/-- `E exp(|incX|/α_ξ) ≤ 2`, the gate closed or open. -/
theorem psi_incX {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (v : Euc d) {Ω : Type} [MeasurableSpace Ω]
    (G : LGSettingN d Ω) (T t : ℕ) (ω : Ω) :
    ∫⁻ u, ENNReal.ofReal (exp (|incX (anchorPar k d n) φ σ v G T t (ω, u)| / alX (anchorPar k d n))) ∂(nuN d (G.N t)) ≤
      2 := by
  set s := stR (anchorPar k d n) φ σ G t ω with hs
  by_cases h : 1 ≤ t ∧ t < T ∧ gateV (anchorPar k d n) v s
  · have hc : cX (anchorPar k d n) v T t s = 1 := by
      unfold cX
      rw [ite_eq_left h]
    have e : ∀ u : Euc d × ℝ, incX (anchorPar k d n) φ σ v G T t (ω, u) =
        xiA (anchorPar k d n) φ σ t s v u.1 u.2 := by
      intro u
      simp only [incX, ← hs, hc, one_mul]
    simp only [e]
    exact psi_xiA hb hφ σ (G.N t) t s v h.2.2.2
  · have hc : cX (anchorPar k d n) v T t s = 0 := by
      unfold cX
      rw [ite_eq_right h]
    have e : ∀ u : Euc d × ℝ, incX (anchorPar k d n) φ σ v G T t (ω, u) = 0 := by
      intro u
      simp only [incX, ← hs, hc, zero_mul]
    simp only [e, abs_zero, zero_div, exp_zero, ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one]
    norm_num

/-- **`G_X`**: `P(∃ T ≤ n, N̄_X ≤ Σ_{t<n}(incX_T - E incX_T)) ≤ 1/n`. -/
theorem measure_GX_le (hRM : RunMeasN) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (v : Euc d)
    {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω) :
    G.P {ω | ∃ T ∈ range (n + 1), nX (anchorPar k d n) ≤
        ∑ t ∈ range n, (incX (anchorPar k d n) φ σ v G T t (ω, LGSettingWN.U G t ω) -
          ∫ u, incX (anchorPar k d n) φ σ v G T t (ω, u) ∂(nuN d (G.N t)))} ≤ ENNReal.ofReal (1 / n) := by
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
  have h := bernstein_unionN (range (n + 1)) (LGSettingWN.measurable_U G) (LGSettingWN.indep_U G) (LGSettingWN.map_U G)
    (g := fun T t => incX (anchorPar k d n) φ σ v G T t) (fun T t => measurable_incX hRM k n hφ σ v G T t)
    (α := fun _ => alX (anchorPar k d n)) (fun _ => alX_pos hb)
    (fun T t ω => psi_incX hb hφ σ v G T t ω) n hL0 hLN
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · rfl
  · congr 1
    rw [card_range, exp_neg, exp_log (by linarith)]
    push_cast
    field_simp

/-! ## The deterministic core -/

/-- The potential bound at a state gives the gate there: with `η n (φ(v) - φ(x)) ≤ 9.9 F_max`,
`‖S(μ_r - v)‖² < 2 (1 + 9.9) F_max`. -/
theorem gate_of_pot {φ : Euc d → ℝ} (hφc : ConvexOn ℝ Set.univ φ) (hφL : LipschitzWith 1 φ) {σ : ℝ} {v : Euc d}
    (hρ : ∀ x, (anchorPar k d n).eta * n * (φ v - φ x) ≤ 9.9 * (anchorPar k d n).Fmax)
    {w : ℕ → Euc d} {z : ℕ → ℝ} {r : ℕ} (hr : r ≤ n)
    (hAB : (anchorPar k d n).StabAB ((anchorPar k d n).run φ σ w z r))
    (hpot : pot ((anchorPar k d n).run φ σ w z r) v + (anchorPar k d n).eta *
      ∑ r' ∈ range r, (cloudMean φ ((anchorPar k d n).run φ σ w z r') - φ v) < (anchorPar k d n).Fmax) :
    gateV (anchorPar k d n) v ((anchorPar k d n).run φ σ w z r) := by
  set p := anchorPar k d n with hp
  refine ⟨hAB, ?_⟩
  have he : 0 < p.eta := hb.eta_pos
  have hn : (0 : ℝ) < n := hb.n_pos
  have hF : 0 < p.Fmax := hb.Fmax_pos
  have hterm : ∀ r', p.eta * (φ v - cloudMean φ (p.run φ σ w z r')) * n ≤ 9.9 * p.Fmax := by
    intro r'
    have h1 := hρ (p.run φ σ w z r').mu
    have h2 := le_cloudMean hφc hφL (p.run φ σ w z r')
    have h3 : 0 ≤ p.eta * n := by positivity
    have h4 := mul_le_mul_of_nonneg_left (sub_le_sub_left h2 (φ v)) h3
    linarith
  have hsum : -(p.eta * ∑ r' ∈ range r, (cloudMean φ (p.run φ σ w z r') - φ v)) * n ≤ n * (9.9 * p.Fmax) := by
    have e : -(p.eta * ∑ r' ∈ range r, (cloudMean φ (p.run φ σ w z r') - φ v)) * n =
        ∑ r' ∈ range r, p.eta * (φ v - cloudMean φ (p.run φ σ w z r')) * n := by
      rw [mul_sum, ← sum_neg_distrib, sum_mul]
      refine sum_congr rfl fun _ _ => ?_
      ring
    rw [e]
    calc ∑ r' ∈ range r, p.eta * (φ v - cloudMean φ (p.run φ σ w z r')) * n ≤
        ∑ _r' ∈ range r, 9.9 * p.Fmax := sum_le_sum fun r' _ => hterm r'
      _ = r * (9.9 * p.Fmax) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ n * (9.9 * p.Fmax) := by
        have : (r : ℝ) ≤ n := by exact_mod_cast hr
        exact mul_le_mul_of_nonneg_right this (by positivity)
  have hneg : -(p.eta * ∑ r' ∈ range r, (cloudMean φ (p.run φ σ w z r') - φ v)) ≤ 9.9 * p.Fmax := by
    have h' : -(p.eta * ∑ r' ∈ range r, (cloudMean φ (p.run φ σ w z r') - φ v)) * n ≤ 9.9 * p.Fmax * n := by
      linarith
    exact le_of_mul_le_mul_right h' hn
  have hpot' : ‖(p.run φ σ w z r).S ((p.run φ σ w z r).mu - v)‖ ^ 2 = 2 * pot (p.run φ σ w z r) v := by
    rw [pot]
    ring
  rw [hpot']
  linarith

/-- **The trace part** with the trace inequality: on `‖W_t‖² ≤ 4 d L_P` for `t < n` and `tr P_T ≤ Σ_max⁻¹`,
`Σ_{t<T} 2 η D_t (‖W_t‖² - d) ≤ (16/λ)(d L_P + n (η λ D_max/8)² 17 (d L_P)²)`. -/
theorem trace_sum_le (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) {T : ℕ} (hT : T ≤ n)
    (hAB : (anchorPar k d n).StabAB ((anchorPar k d n).run φ σ w z T))
    (hW : ∀ t < n, ‖w t‖ ^ 2 ≤ 4 * ((d : ℝ) * (anchorPar k d n).LP)) :
    ∑ t ∈ range T, 2 * (anchorPar k d n).eta *
        rdD (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) (w t) (z t) * (‖w t‖ ^ 2 - d) ≤
      16 / (anchorPar k d n).lam * ((d : ℝ) * (anchorPar k d n).LP + n * (((anchorPar k d n).eta *
        (anchorPar k d n).lam * (anchorPar k d n).Dmax / 8) ^ 2 * (17 * ((d : ℝ) * (anchorPar k d n).LP) ^ 2))) := by
  set p := anchorPar k d n with hp
  have hl : 0 < p.lam := hb.lam_pos
  have he : 0 < p.eta := hb.eta_pos
  have hD : 0 < p.Dmax := hb.Dmax_pos
  have hL : 4 ≤ p.LP := hb.four_le_LP
  have hd : (1 : ℝ) ≤ d := hb.one_le_d_real
  have hn : (0 : ℝ) < n := hb.n_pos
  have hkap : kap p = p.eta / 8 := Width.Blk.kap_eq
  set R := fun t => p.run φ σ w z t with hR
  set c : ℕ → ℝ := fun t => p.precCoef (rdD p φ σ t (R t) (w t) (z t)) with hcdef
  have hc : ∀ t, c t = p.eta / 8 * p.lam * rdD p φ σ t (R t) (w t) (z t) := by
    intro t
    simp only [hcdef]
    rw [precCoef_eq, hkap]
  have h1 : ∑ t ∈ range T, c t * (‖w t‖ ^ 2 - d) ≤
      d * log (precTrace (R T).S / d) - d * log d +
        ∑ t ∈ range T, c t ^ 2 * ((‖w t‖ ^ 2 - 1) ^ 2 + ((d : ℝ) - 1)) :=
    sum_trace_le hb φ σ w z T
  -- the log det part
  have h2 : (d : ℝ) * log (precTrace (R T).S / d) - d * log d ≤ d * p.LP := by
    have htr0 : 0 ≤ precTrace (R T).S := by
      unfold precTrace
      exact sum_nonneg fun i _ => sq_nonneg _
    have hSIM : 0 ≤ p.SigInvMax := by
      unfold LGPar.SigInvMax
      positivity
    have hK := hb.size.K2c
    have htrP : precTrace (R T).S ≤ p.cP := by
      have h10 : p.SigInvMax ≤ 10 ^ 4 * p.n * p.SigInvMax := by
        have : (1 : ℝ) ≤ 10 ^ 4 * p.n := by
          have : (1 : ℝ) ≤ p.n := by
            show (1 : ℝ) ≤ n
            linarith [hb.two_le_n_real]
          nlinarith
        nlinarith
      exact hAB.2.trans (h10.trans hK)
    have hlog : log (precTrace (R T).S / d) ≤ p.LP := by
      rcases htr0.lt_or_eq with hpos | hzero
      · have hcP : 0 < p.cP := lt_of_lt_of_le hpos htrP
        calc log (precTrace (R T).S / d) ≤ log p.cP :=
              log_le_log (by positivity) ((div_le_self htr0 hd).trans htrP)
          _ = p.LP := rfl
      · rw [← hzero, zero_div, log_zero]
        linarith
    have hld : 0 ≤ log (d : ℝ) := log_nonneg hd
    have h3 := mul_le_mul_of_nonneg_left hlog (by linarith : (0 : ℝ) ≤ d)
    nlinarith
  -- the quadratic remainder
  have h3 : ∑ t ∈ range T, c t ^ 2 * ((‖w t‖ ^ 2 - 1) ^ 2 + ((d : ℝ) - 1)) ≤
      n * ((p.eta * p.lam * p.Dmax / 8) ^ 2 * (17 * ((d : ℝ) * p.LP) ^ 2)) := by
    have hterm : ∀ t ∈ range T, c t ^ 2 * ((‖w t‖ ^ 2 - 1) ^ 2 + ((d : ℝ) - 1)) ≤
        (p.eta * p.lam * p.Dmax / 8) ^ 2 * (17 * ((d : ℝ) * p.LP) ^ 2) := by
      intro t ht
      have htn : t < n := lt_of_lt_of_le (mem_range.1 ht) hT
      have hw := hW t htn
      have hdL : 1 ≤ (d : ℝ) * p.LP := one_le_mul_of_one_le_of_one_le hd (by linarith)
      have hc2 : c t ^ 2 ≤ (p.eta * p.lam * p.Dmax / 8) ^ 2 := by
        rw [hc t, ← sq_abs]
        have hDa := Width.abs_rdD_le p hD.le φ σ t (R t) (w t) (z t)
        have habs : |p.eta / 8 * p.lam * rdD p φ σ t (R t) (w t) (z t)| ≤ p.eta * p.lam * p.Dmax / 8 := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < p.eta / 8 * p.lam)]
          have := mul_le_mul_of_nonneg_left hDa (by positivity : 0 ≤ p.eta / 8 * p.lam)
          linarith
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hQ : (‖w t‖ ^ 2 - 1) ^ 2 + ((d : ℝ) - 1) ≤ 17 * ((d : ℝ) * p.LP) ^ 2 := by
        have hw0 : 0 ≤ ‖w t‖ ^ 2 := sq_nonneg _
        have ha : |‖w t‖ ^ 2 - 1| ≤ 4 * ((d : ℝ) * p.LP) := by
          rw [abs_le]
          constructor <;> linarith
        have hsq : (‖w t‖ ^ 2 - 1) ^ 2 ≤ (4 * ((d : ℝ) * p.LP)) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ha 2
        have hd1 : (d : ℝ) - 1 ≤ ((d : ℝ) * p.LP) ^ 2 := by
          have : (d : ℝ) ≤ d * p.LP := le_mul_of_one_le_right (by linarith) (by linarith)
          nlinarith
        nlinarith
      have hQ0 : 0 ≤ (‖w t‖ ^ 2 - 1) ^ 2 + ((d : ℝ) - 1) := by
        have := sq_nonneg (‖w t‖ ^ 2 - 1)
        linarith
      exact mul_le_mul hc2 hQ hQ0 (sq_nonneg _)
    calc ∑ t ∈ range T, c t ^ 2 * ((‖w t‖ ^ 2 - 1) ^ 2 + ((d : ℝ) - 1)) ≤
        ∑ _t ∈ range T, (p.eta * p.lam * p.Dmax / 8) ^ 2 * (17 * ((d : ℝ) * p.LP) ^ 2) := sum_le_sum hterm
      _ = T * ((p.eta * p.lam * p.Dmax / 8) ^ 2 * (17 * ((d : ℝ) * p.LP) ^ 2)) := by
          rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ n * ((p.eta * p.lam * p.Dmax / 8) ^ 2 * (17 * ((d : ℝ) * p.LP) ^ 2)) := by
          have : (T : ℝ) ≤ n := by exact_mod_cast hT
          exact mul_le_mul_of_nonneg_right this (by positivity)
  -- assemble
  have e : ∑ t ∈ range T, 2 * p.eta * rdD p φ σ t (R t) (w t) (z t) * (‖w t‖ ^ 2 - d) =
      16 / p.lam * ∑ t ∈ range T, c t * (‖w t‖ ^ 2 - d) := by
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [hc t]
    field_simp
    ring
  have h16 : 0 ≤ 16 / p.lam := by positivity
  calc ∑ t ∈ range T, 2 * p.eta * rdD p φ σ t (R t) (w t) (z t) * (‖w t‖ ^ 2 - d)
      = 16 / p.lam * ∑ t ∈ range T, c t * (‖w t‖ ^ 2 - d) := e
    _ ≤ 16 / p.lam * ((d : ℝ) * p.LP + n * ((p.eta * p.lam * p.Dmax / 8) ^ 2 * (17 * ((d : ℝ) * p.LP) ^ 2))) :=
        mul_le_mul_of_nonneg_left (by linarith) h16

/-! ### The constants, on real variables -/

omit hb in
/-- The quantity of `R7` (in `LGConst.Valid`) times `F_max = s² P`. -/
theorem modArith_R7 {s P a c : ℝ} (hs1 : 1 ≤ s) (hP : 0 ≤ P) (ha : 0 < a)
    (hR7 : (16 / a + 1100 * (1 + 9.9) * c) / s + (31 * (1 + 9.9) * c ^ 2 + 1) / s ^ 2 +
      10 * (1 / 2) ^ 2 * c ^ 2 * a / (s ^ 2 * s) ≤ 1 / 2) :
    16 / a * s * P + 1100 * (1 + 9.9) * c * s * P + 31 * (1 + 9.9) * c ^ 2 * P + P +
      10 * (1 / 2) ^ 2 * c ^ 2 * a * P / s ≤ s ^ 2 * P / 2 := by
  have hs0 : s ≠ 0 := by linarith
  have ha0 : a ≠ 0 := ha.ne'
  have h := mul_le_mul_of_nonneg_left hR7 (by positivity : 0 ≤ s ^ 2 * P)
  have e : s ^ 2 * P * ((16 / a + 1100 * (1 + 9.9) * c) / s + (31 * (1 + 9.9) * c ^ 2 + 1) / s ^ 2 +
      10 * (1 / 2) ^ 2 * c ^ 2 * a / (s ^ 2 * s)) =
      16 / a * s * P + 1100 * (1 + 9.9) * c * s * P + 31 * (1 + 9.9) * c ^ 2 * P + P +
        10 * (1 / 2) ^ 2 * c ^ 2 * a * P / s := by
    field_simp <;> ring
  rw [e] at h
  linarith

omit hb in
theorem sixtyfour_le_cube {L : ℝ} (hL : 4 ≤ L) : (64 : ℝ) ≤ L ^ 3 :=
  calc (64 : ℝ) = 4 ^ 3 := by norm_num
    _ ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3

omit hb in
/-- The trace part: `(16/λ)(d L + n (η λ D/8)² 17 (d L)²) ≤ (16/a) s P + 10 (1/2)² c² a P/s`. -/
theorem modArith_tr {d n L s a c η Dm lam : ℝ} (hd : 1 ≤ d) (hn : 0 < n) (hL : 4 ≤ L) (hs1 : 1 ≤ s)
    (ha : 0 < a) (hc : 0 < c) (hlam : lam = a / (s * d * L ^ 2)) (hu2 : (η * Dm) ^ 2 * n ≤ c ^ 2 * d) :
    16 / lam * (d * L + n * ((η * lam * Dm / 8) ^ 2 * (17 * (d * L) ^ 2))) ≤
      16 / a * s * (d ^ 2 * L ^ 3) + 10 * (1 / 2) ^ 2 * c ^ 2 * a * (d ^ 2 * L ^ 3) / s := by
  have hs0 : 0 < s := by linarith
  have hd0 : 0 < d := by linarith
  have hL0 : 0 < L := by linarith
  have hl : 0 < lam := by rw [hlam]; positivity
  have hl0 : lam ≠ 0 := hl.ne'
  have ha0 : a ≠ 0 := ha.ne'
  have hs0' : s ≠ 0 := hs0.ne'
  have hd0' : d ≠ 0 := hd0.ne'
  have hL0' : L ≠ 0 := hL0.ne'
  have e1 : 16 / lam * (d * L) = 16 / a * s * (d ^ 2 * L ^ 3) := by
    rw [hlam]
    field_simp <;> ring
  have e2 : 16 / lam * (n * ((η * lam * Dm / 8) ^ 2 * (17 * (d * L) ^ 2))) =
      17 / 4 * ((η * Dm) ^ 2 * n) * (lam * d ^ 2 * L ^ 2) := by
    field_simp <;> ring
  have e3 : lam * d ^ 2 * L ^ 2 = a * d / s := by
    rw [hlam]
    field_simp <;> ring
  have h4 : 17 / 4 * ((η * Dm) ^ 2 * n) * (a * d / s) ≤ 17 / 4 * (c ^ 2 * d) * (a * d / s) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu2 (by norm_num)) (by positivity)
  have hL3 := sixtyfour_le_cube hL
  have h5 : 17 / 4 * (c ^ 2 * d) * (a * d / s) ≤ 10 * (1 / 2) ^ 2 * c ^ 2 * a * (d ^ 2 * L ^ 3) / s := by
    have e5 : 17 / 4 * (c ^ 2 * d) * (a * d / s) = c ^ 2 * a * d ^ 2 / s * (17 / 4) := by ring
    have e6 : 10 * (1 / 2) ^ 2 * c ^ 2 * a * (d ^ 2 * L ^ 3) / s = c ^ 2 * a * d ^ 2 / s * (10 * (1 / 2) ^ 2 * L ^ 3) := by
      ring
    rw [e5, e6]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    norm_num
    linarith
  rw [mul_add, e1, e2, e3]
  linarith

omit hb in
/-- The quadratic part: `n · 31 d η² D² L ≤ 31 (1 + 9.9) c² d² L³`. -/
theorem modArith_thr {d n L c η Dm : ℝ} (hd : 1 ≤ d) (hL : 4 ≤ L) (hu2 : (η * Dm) ^ 2 * n ≤ c ^ 2 * d) :
    n * (31 * d * η ^ 2 * Dm ^ 2 * L) ≤ 31 * (1 + 9.9) * c ^ 2 * (d ^ 2 * L ^ 3) := by
  have hd0 : 0 < d := by linarith
  have hL0 : 0 < L := by linarith
  have e : n * (31 * d * η ^ 2 * Dm ^ 2 * L) = 31 * d * L * ((η * Dm) ^ 2 * n) := by ring
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left hu2 (by positivity : (0 : ℝ) ≤ 31 * d * L)
  have hLL : L ≤ L ^ 3 := by
    have h1 : 1 ≤ L ^ 2 := by nlinarith
    calc L = L * 1 := by ring
      _ ≤ L * L ^ 2 := mul_le_mul_of_nonneg_left h1 hL0.le
      _ = L ^ 3 := by ring
  have h3 : 31 * c ^ 2 * d ^ 2 * L ≤ 31 * c ^ 2 * d ^ 2 * L ^ 3 :=
    mul_le_mul_of_nonneg_left hLL (by positivity)
  have h4 : 0 ≤ c ^ 2 * (d ^ 2 * L ^ 3) := by positivity
  have h5 : (31 : ℝ) * (c ^ 2 * (d ^ 2 * L ^ 3)) ≤ 31 * (1 + 9.9) * (c ^ 2 * (d ^ 2 * L ^ 3)) :=
    mul_le_mul_of_nonneg_right (by norm_num) h4
  calc 31 * d * L * ((η * Dm) ^ 2 * n) ≤ 31 * d * L * (c ^ 2 * d) := h1
    _ = 31 * c ^ 2 * d ^ 2 * L := by ring
    _ ≤ 31 * c ^ 2 * d ^ 2 * L ^ 3 := h3
    _ = 31 * (c ^ 2 * (d ^ 2 * L ^ 3)) := by ring
    _ ≤ 31 * (1 + 9.9) * (c ^ 2 * (d ^ 2 * L ^ 3)) := h5
    _ = 31 * (1 + 9.9) * c ^ 2 * (d ^ 2 * L ^ 3) := by ring

omit hb in
/-- The small terms: `d²/2 + 6η + η(d^{1/2} + 1) ≤ d² L³` when `η ≤ d^{1/2}/8`. -/
theorem modArith_small {d L η : ℝ} (hd : 1 ≤ d) (hL : 4 ≤ L) (heta : 0 ≤ η) (heta8 : η ≤ √d / 8) :
    d / 2 * d + 6 * η + η * (√d + 1) ≤ d ^ 2 * L ^ 3 := by
  have hsd : √d ≤ d := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hsd0 : 0 ≤ √d := Real.sqrt_nonneg _
  have hsq : √d ^ 2 = d := Real.sq_sqrt (by linarith)
  have h1 : η * (7 + √d) ≤ √d / 8 * (7 + √d) := mul_le_mul_of_nonneg_right heta8 (by positivity)
  have h2 : √d / 8 * (7 + √d) ≤ d :=
    calc √d / 8 * (7 + √d) = 7 / 8 * √d + √d ^ 2 / 8 := by ring
      _ = 7 / 8 * √d + d / 8 := by rw [hsq]
      _ ≤ 7 / 8 * d + d / 8 := by linarith
      _ = d := by ring
  have hL3 := sixtyfour_le_cube hL
  have hdd : d ≤ d ^ 2 := by nlinarith
  have h3 : 64 * d ^ 2 ≤ d ^ 2 * L ^ 3 := by
    have := mul_le_mul_of_nonneg_left hL3 (sq_nonneg d)
    linarith
  have e : d / 2 * d + 6 * η + η * (√d + 1) = d ^ 2 / 2 + η * (7 + √d) := by ring
  rw [e]
  linarith

omit hb in
/-- The level `N̄_X`: `66 (6 (1 + 9.9) u s d L L^{1/2} + 16 u d)(n L)^{1/2} ≤ 1100 (1 + 9.9) c s d² L³` when
`u n^{1/2} ≤ c d^{1/2}`. -/
theorem modArith_nX {d L s c u rn rL : ℝ} (hd : 1 ≤ d) (hL : 4 ≤ L) (hs1 : 1 ≤ s) (hc : 0 < c) (hu0 : 0 ≤ u)
    (hrn0 : 0 ≤ rn) (hrL : rL ^ 2 = L) (hrL0 : 0 ≤ rL) (hun : u * rn ≤ c * √d) :
    66 * (6 * (1 + 9.9) * u * (s * d * L * rL) + 16 * u * d) * (rn * rL) ≤
      1100 * (1 + 9.9) * c * s * (d ^ 2 * L ^ 3) := by
  have hd0 : 0 < d := by linarith
  have hL0 : 0 < L := by linarith
  have hs0 : 0 < s := by linarith
  have hsd : √d ≤ d := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hsd0 : 0 ≤ √d := Real.sqrt_nonneg _
  have hrL2 : 2 ≤ rL := by nlinarith
  have hrLL : rL ≤ L := by nlinarith
  have hL3 := sixtyfour_le_cube hL
  have hLL : L * L ≤ L ^ 3 := by
    have : L * L * 1 ≤ L * L * L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hLL3 : L ≤ L ^ 3 := by
    have : L * 1 ≤ L * L := mul_le_mul_of_nonneg_left (by linarith) hL0.le
    linarith
  have hdd : √d * d ≤ d ^ 2 := by
    have := mul_le_mul_of_nonneg_right hsd hd0.le
    linarith
  have e : 66 * (6 * (1 + 9.9) * u * (s * d * L * rL) + 16 * u * d) * (rn * rL) =
      66 * 6 * (1 + 9.9) * ((u * rn) * (s * d * L * rL ^ 2)) + 66 * 16 * ((u * rn) * (d * rL)) := by ring
  rw [e, hrL]
  have h1 : (u * rn) * (s * d * L * L) ≤ (c * √d) * (s * d * L * L) :=
    mul_le_mul_of_nonneg_right hun (by positivity)
  have h2 : (u * rn) * (d * rL) ≤ (c * √d) * (d * rL) := mul_le_mul_of_nonneg_right hun (by positivity)
  have h3 : (c * √d) * (s * d * L * L) ≤ c * s * (d ^ 2 * L ^ 3) := by
    calc (c * √d) * (s * d * L * L) = c * s * ((√d * d) * (L * L)) := by ring
      _ ≤ c * s * (d ^ 2 * L ^ 3) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hdd hLL (by positivity) (by positivity)) (by positivity)
  have h4 : (c * √d) * (d * rL) ≤ c * s * (d ^ 2 * L ^ 3) := by
    have hrL3 : rL ≤ L ^ 3 := hrLL.trans hLL3
    calc (c * √d) * (d * rL) = c * ((√d * d) * rL) := by ring
      _ ≤ c * (d ^ 2 * L ^ 3) := mul_le_mul_of_nonneg_left (mul_le_mul hdd hrL3 hrL0 (by positivity)) hc.le
      _ = c * (d ^ 2 * L ^ 3) * 1 := by ring
      _ ≤ c * (d ^ 2 * L ^ 3) * s := mul_le_mul_of_nonneg_left hs1 (by positivity)
      _ = c * s * (d ^ 2 * L ^ 3) := by ring
  have hP : 0 ≤ c * s * (d ^ 2 * L ^ 3) := by positivity
  calc 66 * 6 * (1 + 9.9) * ((u * rn) * (s * d * L * L)) + 66 * 16 * ((u * rn) * (d * rL)) ≤
      66 * 6 * (1 + 9.9) * (c * s * (d ^ 2 * L ^ 3)) + 66 * 16 * (c * s * (d ^ 2 * L ^ 3)) :=
        add_le_add (mul_le_mul_of_nonneg_left (h1.trans h3) (by norm_num))
          (mul_le_mul_of_nonneg_left (h2.trans h4) (by norm_num))
    _ = (66 * 6 * (1 + 9.9) + 66 * 16) * (c * s * (d ^ 2 * L ^ 3)) := by ring
    _ ≤ 1100 * (1 + 9.9) * (c * s * (d ^ 2 * L ^ 3)) := mul_le_mul_of_nonneg_right (by norm_num) hP
    _ = 1100 * (1 + 9.9) * c * s * (d ^ 2 * L ^ 3) := by ring

/-! ### The constants of the anchor -/

/-- `η D_max n^{1/2} ≤ c_η d^{1/2}` and `(η D_max)² n ≤ c_η² d`. -/
theorem etaD_bounds :
    (anchorPar k d n).eta * (anchorPar k d n).Dmax * √(n : ℝ) ≤ k.ceta * √(d : ℝ) ∧
      ((anchorPar k d n).eta * (anchorPar k d n).Dmax) ^ 2 * n ≤ k.ceta ^ 2 * d := by
  have hn0 : (0 : ℝ) < n := hb.n_pos
  have hu0 : 0 ≤ (anchorPar k d n).eta * (anchorPar k d n).Dmax :=
    mul_nonneg hb.eta_pos.le hb.Dmax_pos.le
  have hu1 : (anchorPar k d n).eta * (anchorPar k d n).Dmax ≤ k.ceta * √((d : ℝ) / n) := hb.eta_mul_Dmax_le
  constructor
  · have e : √((d : ℝ) / n) * √(n : ℝ) = √(d : ℝ) := by
      rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hn0.ne']
    calc (anchorPar k d n).eta * (anchorPar k d n).Dmax * √(n : ℝ) ≤ k.ceta * √((d : ℝ) / n) * √(n : ℝ) :=
          mul_le_mul_of_nonneg_right hu1 (Real.sqrt_nonneg _)
      _ = k.ceta * √(d : ℝ) := by rw [mul_assoc, e]
  · have h0 := pow_le_pow_left₀ hu0 hu1 2
    rw [mul_pow k.ceta, sq_sqrt (by positivity)] at h0
    calc ((anchorPar k d n).eta * (anchorPar k d n).Dmax) ^ 2 * n ≤ k.ceta ^ 2 * ((d : ℝ) / n) * n :=
          mul_le_mul_of_nonneg_right h0 hn0.le
      _ = k.ceta ^ 2 * d := by field_simp

/-- `N̄_X ≤ 1100 (1 + 9.9) c_η C_F^{1/2} d² L_P³`. -/
theorem nX_le :
    nX (anchorPar k d n) ≤ 1100 * (1 + 9.9) * k.ceta * √k.CF * ((d : ℝ) ^ 2 * (anchorPar k d n).LP ^ 3) := by
  have hk := hb.valid
  have hd := hb.one_le_d_real
  have hn0 : (0 : ℝ) < n := hb.n_pos
  have hL : 4 ≤ (anchorPar k d n).LP := hb.four_le_LP
  have hCF : 1 ≤ k.CF := hk.pos.2.2
  have hs1 : 1 ≤ √k.CF := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hCF
  have hlog : log ((n : ℝ) * (n + 1)) ≤ (anchorPar k d n).LP := by
    have hK : 2 * (n : ℝ) ^ 3 ≤ (anchorPar k d n).cP := hb.size.K2b
    have hn2 := hb.two_le_n_real
    have h3 : (n : ℝ) * 1 ≤ n * n := mul_le_mul_of_nonneg_left (by linarith) hn0.le
    have h4 : (n : ℝ) ^ 2 * 1 ≤ n ^ 2 * n := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have h1 : (n : ℝ) * (n + 1) ≤ (anchorPar k d n).cP := by nlinarith
    exact log_le_log (by positivity) h1
  have hsq1 : √((n : ℝ) * log ((n : ℝ) * (n + 1))) ≤ √(n : ℝ) * √(anchorPar k d n).LP := by
    rw [← Real.sqrt_mul hn0.le]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog hn0.le)
  have hF : (anchorPar k d n).Fmax = (√k.CF * d * (anchorPar k d n).LP) ^ 2 * (anchorPar k d n).LP := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
    simp only [LGPar.Fmax, anchorPar_k]
    ring
  have hsF : √(anchorPar k d n).Fmax =
      √k.CF * d * (anchorPar k d n).LP * √(anchorPar k d n).LP := by
    rw [hF, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hA : alX (anchorPar k d n) = 6 * (1 + 9.9) * ((anchorPar k d n).eta * (anchorPar k d n).Dmax) *
      (√k.CF * d * (anchorPar k d n).LP * √(anchorPar k d n).LP) +
        16 * ((anchorPar k d n).eta * (anchorPar k d n).Dmax) * d := by
    unfold alX
    rw [hsF]
    ring
  have hnX : nX (anchorPar k d n) = 66 * alX (anchorPar k d n) * √((n : ℝ) * log ((n : ℝ) * (n + 1))) := rfl
  have hA0 : 0 ≤ alX (anchorPar k d n) := (alX_pos hb).le
  have hstep : nX (anchorPar k d n) ≤ 66 * alX (anchorPar k d n) * (√(n : ℝ) * √(anchorPar k d n).LP) := by
    rw [hnX]
    exact mul_le_mul_of_nonneg_left hsq1 (by positivity)
  rw [hA] at hstep
  have hu0 : 0 ≤ (anchorPar k d n).eta * (anchorPar k d n).Dmax := mul_nonneg hb.eta_pos.le hb.Dmax_pos.le
  have h := modArith_nX hd hL hs1 hk.pos.1 hu0 (Real.sqrt_nonneg (n : ℝ))
    (Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (anchorPar k d n).LP)) (Real.sqrt_nonneg _) (etaD_bounds hb).1
  exact hstep.trans h

/-- **The constants of Theorem 4.2 of the paper** close by `R7` of `LGConst.Valid`. -/
theorem mod_arith :
    (d : ℝ) / 2 * d + nX (anchorPar k d n) + 6 * (anchorPar k d n).eta +
        (anchorPar k d n).eta * (√(d : ℝ) + 1) +
        16 / (anchorPar k d n).lam * ((d : ℝ) * (anchorPar k d n).LP + n * (((anchorPar k d n).eta *
          (anchorPar k d n).lam * (anchorPar k d n).Dmax / 8) ^ 2 * (17 * ((d : ℝ) * (anchorPar k d n).LP) ^ 2))) +
        n * thrB (anchorPar k d n) ≤ (anchorPar k d n).Fmax / 2 := by
  have hk := hb.valid
  have hd := hb.one_le_d_real
  have hn0 : (0 : ℝ) < n := hb.n_pos
  have hL : 4 ≤ (anchorPar k d n).LP := hb.four_le_LP
  have hCF : 1 ≤ k.CF := hk.pos.2.2
  have hs1 : 1 ≤ √k.CF := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hCF
  have hss : √k.CF ^ 2 = k.CF := Real.sq_sqrt (by linarith)
  have hP0 : 0 ≤ (d : ℝ) ^ 2 * (anchorPar k d n).LP ^ 3 := by positivity
  have hF : (anchorPar k d n).Fmax = √k.CF ^ 2 * ((d : ℝ) ^ 2 * (anchorPar k d n).LP ^ 3) := by
    rw [hss]
    simp only [LGPar.Fmax, anchorPar_k]
    ring
  have hlam : (anchorPar k d n).lam = k.clam / (√k.CF * d * (anchorPar k d n).LP ^ 2) := by
    have h1 : (anchorPar k d n).Fmax * (anchorPar k d n).LP = (√k.CF * d * (anchorPar k d n).LP ^ 2) ^ 2 := by
      rw [hF]
      ring
    simp only [LGPar.lam, anchorPar_k]
    rw [h1, Real.sqrt_sq (by positivity)]
  have hu2 := (etaD_bounds hb).2
  have hDm : 2 ≤ (anchorPar k d n).Dmax := (anchorPar k d n).two_le_Dmax hk.R2 (Real.sqrt_nonneg _) hb.m_ge
  have heta8 : (anchorPar k d n).eta ≤ √(d : ℝ) / 8 := by
    have hu1 : (anchorPar k d n).eta * (anchorPar k d n).Dmax ≤ k.ceta * √((d : ℝ) / n) := hb.eta_mul_Dmax_le
    have h1 : √((d : ℝ) / n) ≤ √(d : ℝ) :=
      Real.sqrt_le_sqrt (div_le_self (by positivity) (by linarith [hb.two_le_n_real]))
    have h2 : k.ceta * √((d : ℝ) / n) ≤ 1 / 4 * √(d : ℝ) :=
      mul_le_mul hk.K1.1 h1 (Real.sqrt_nonneg _) (by norm_num)
    have h3 : (anchorPar k d n).eta * 2 ≤ (anchorPar k d n).eta * (anchorPar k d n).Dmax :=
      mul_le_mul_of_nonneg_left hDm hb.eta_pos.le
    linarith
  have hR7 := modArith_R7 (s := √k.CF) (P := (d : ℝ) ^ 2 * (anchorPar k d n).LP ^ 3) hs1 hP0 hk.pos.2.1
    (c := k.ceta) (by rw [hss]; exact hk.R7)
  have hX := modArith_tr hd hn0 hL hs1 hk.pos.2.1 hk.pos.1 hlam hu2
  have hT := modArith_thr hd hL hu2
  have hS := modArith_small hd hL hb.eta_pos.le heta8
  have hN := nX_le hb
  have hthr : (n : ℝ) * thrB (anchorPar k d n) = n * (31 * d * (anchorPar k d n).eta ^ 2 *
      (anchorPar k d n).Dmax ^ 2 * (anchorPar k d n).LP) := rfl
  rw [hthr, hF]
  linarith

/-- The level of the first cloud: `F_0 - φ(v) ≤ ‖v‖ + σ₁ d^{1/2} = ‖v‖ + 1`. -/
theorem cloudMean_init_sub_le {φ : Euc d → ℝ} (hφL : LipschitzWith 1 φ) (v : Euc d) :
    cloudMean φ (anchorPar k d n).init - φ v ≤ ‖v‖ + 1 := by
  set p := anchorPar k d n with hp
  set s0 : LGState d := ⟨v, 0, 0, 0⟩ with hs0
  have hm : cloudMean φ s0 = φ v := by
    simp [cloudMean, LGState.play, hs0]
  have h := abs_cloudMean_sub_le hφL s0 p.init
  rw [hm] at h
  have hA : ‖p.init.A - s0.A‖ ≤ p.sig1 := by
    have e : p.init.A - s0.A = p.sig1 • ContinuousLinearMap.id ℝ (Euc d) := by
      simp [LGPar.init, hs0]
    rw [e]
    calc ‖p.sig1 • ContinuousLinearMap.id ℝ (Euc d)‖ ≤ ‖p.sig1‖ * ‖ContinuousLinearMap.id ℝ (Euc d)‖ :=
          ContinuousLinearMap.opNorm_smul_le _ _
      _ ≤ p.sig1 * 1 := by
          rw [Real.norm_eq_abs, abs_of_pos hb.sig1_pos]
          exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le hb.sig1_pos.le
      _ = p.sig1 := mul_one _
  have hmu : ‖p.init.mu - s0.mu‖ = ‖v‖ := by
    simp [LGPar.init, hs0, hp]
  have hsig : p.sig1 * √(d : ℝ) = 1 := by
    have h1 : p.sig1⁻¹ = √(d : ℝ) := hb.sig1_inv
    rw [← h1]
    exact mul_inv_cancel₀ hb.sig1_pos.ne'
  have h2 : ‖p.init.A - s0.A‖ * √(d : ℝ) ≤ 1 := by
    rw [← hsig]
    exact mul_le_mul_of_nonneg_right hA (sqrt_nonneg _)
  have h3 := (le_abs_self _).trans h
  rw [hmu] at h3
  linarith

/-- **The deterministic core of Theorem 4.2 of the paper**: on `S`, off `E_W`, off `G_B` and off `G_X`, the
potential bound `½|μ_T - v|²_{P_T} + η Σ_{r<T} (F_r - φ(v)) < F_max` holds at every `T ≤ n`. -/
theorem pot_det (hBA : BiasAN) (hBB : BiasBN) (hFY : FocusY) (hCF : CloudFacts) {φ : Euc d → ℝ}
    (hφc : ConvexOn ℝ Set.univ φ) (hφL : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {v : Euc d}
    (hv : ‖v‖ ≤ √(d : ℝ))
    (hρ : ∀ x, (anchorPar k d n).eta * n * (φ v - φ x) ≤ 9.9 * (anchorPar k d n).Fmax)
    (w : ℕ → Euc d) (z : ℕ → ℝ) {N : NoiseSeq} (hN : N ∈ noiseN3) (hS : StabRun (anchorPar k d n) φ σ w z)
    (hW : ∀ t < n, ‖w t‖ ^ 2 ≤ 4 * ((d : ℝ) * (anchorPar k d n).LP))
    (hQ : ∀ t < n, 1 ≤ t → gateV (anchorPar k d n) v ((anchorPar k d n).run φ σ w z t) →
      quadB (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) v (w t) (z t) < thrB (anchorPar k d n))
    (hX : ∀ T ≤ n, (∀ t, 1 ≤ t → t < T → gateV (anchorPar k d n) v ((anchorPar k d n).run φ σ w z t)) →
      ∑ t ∈ Ico 1 T, (xiA (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) v (w t) (z t) -
        ∫ q, xiA (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) v q.1 q.2 ∂(nuN d (N t))) <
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
  set m : ℕ → ℝ := fun t => ∫ q, xiA p φ σ t (R t) v q.1 q.2 ∂(nuN d (N t)) with hm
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
      exact integral_xiA_le hb hBA hBB hFY hCF hφc hφL hσ0 hσ1 (hN t) ht1 (hb.run_SA φ σ w z t) hg.1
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

/-- **Theorem 4.2 of the paper** at `v`, from the facts of (P1) it uses. -/
theorem measure_not_modGood_le (hBA : BiasAN) (hBB : BiasBN) (hFY : FocusY) (hCF : CloudFacts) (hRM : RunMeasN)
    {φ : Euc d → ℝ} (hφc : ConvexOn ℝ Set.univ φ) (hφL : LipschitzWith 1 φ) {v : Euc d} (hv : ‖v‖ ≤ √(d : ℝ))
    (hρ : ∀ x, (anchorPar k d n).eta * n * (φ v - φ x) ≤ 9.9 * (anchorPar k d n).Fmax)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω) :
    G.P {ω | ¬ ModGood (anchorPar k d n) φ σ v (G.wseq ω) (G.zseq ω)} ≤ ENNReal.ofReal (6 / n) := by
  set p := anchorPar k d n with hp
  have hφ : Continuous φ := hφL.continuous
  have hn : (0 : ℝ) < n := hb.n_pos
  set B1 := {ω | ¬ StabRun p φ σ (G.wseq ω) (G.zseq ω)} with hB1
  set B2 := {ω | ∃ t < n, 4 * ((d : ℝ) * p.LP) < ‖G.W t ω‖ ^ 2} with hB2
  set B3 := {ω | ∃ T ∈ range (n + 1), nX p ≤
        ∑ t ∈ range n, (incX p φ σ v G T t (ω, LGSettingWN.U G t ω) - ∫ u, incX p φ σ v G T t (ω, u) ∂(nuN d (G.N t)))}
    with hB3
  set B4 := {ω | ∃ t < n, 1 ≤ t ∧ gateV p v (stR p φ σ G t ω) ∧
        thrB p ≤ quadB p φ σ t (stR p φ σ G t ω) v (G.W t ω) (G.Z t ω)} with hB4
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
          ∫ q, xiA p φ σ t (p.run φ σ (G.wseq ω) (G.zseq ω) t) v q.1 q.2 ∂(nuN d (G.N t))) < nX p := by
      intro T hT hgates
      have hT3 : ¬ (nX p ≤ ∑ t ∈ range n, (incX p φ σ v G T t (ω, LGSettingWN.U G t ω) -
          ∫ u, incX p φ σ v G T t (ω, u) ∂(nuN d (G.N t)))) := fun h => h3 ⟨T, mem_range.2 (by omega), h⟩
      push Not at hT3
      have e : ∀ t, incX p φ σ v G T t (ω, LGSettingWN.U G t ω) - ∫ u, incX p φ σ v G T t (ω, u) ∂(nuN d (G.N t)) =
          if 1 ≤ t ∧ t < T then (xiA p φ σ t (p.run φ σ (G.wseq ω) (G.zseq ω) t) v (G.wseq ω t) (G.zseq ω t) -
            ∫ q, xiA p φ σ t (p.run φ σ (G.wseq ω) (G.zseq ω) t) v q.1 q.2 ∂(nuN d (G.N t))) else 0 := by
        intro t
        by_cases h : 1 ≤ t ∧ t < T
        · have hc : cX p v T t (stR p φ σ G t ω) = 1 := by
            unfold cX
            rw [ite_eq_left ⟨h.1, h.2, hgates t h.1 h.2⟩]
          simp only [incX, hc, one_mul, ite_eq_left h]
          rfl
        · have hc : cX p v T t (stR p φ σ G t ω) = 0 := by
            unfold cX
            rw [ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩)]
          simp only [incX, hc, zero_mul, integral_zero, sub_zero, ite_eq_right h]
      rw [sum_congr rfl fun t _ => e t, ← sum_filter] at hT3
      have hfil : (range n).filter (fun t => 1 ≤ t ∧ t < T) = Ico 1 T := by
        ext t
        simp only [mem_filter, mem_range, mem_Ico]
        omega
      rw [hfil] at hT3
      exact hT3
    exact ⟨hS.1, hS.2, pot_det hb hBA hBB hFY hCF hφc hφL hσ0 hσ1 hv hρ _ _ G.hN hS hW hQ hX⟩
  have h1 := measure_not_stabRun_le hb hCF hBB hRM hφc hφL hσ0 hσ1 G
  have h2 := measure_EW_le hb G
  have h3 := measure_GX_le hb hRM hφ σ v G
  have h4 := measure_GBV_le hb hRM hφ σ v G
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

/-! ## Theorem 4.2 of the paper and (P1) -/
/-- **Theorem 4.2 of the paper** under the noise class N3, items 1 and 2 at a general comparator. -/
theorem theoremMODN : TheoremMODN := by
  intro k hk d n hd hn hs φ hφc hφL v hv hρ σ hσ0 hσ1 Ω _ G
  have hb : Blk k d n := blk_of_p1Step p1Step hk hd hn hs
  exact Blk.measure_not_modGood_le hb biasAN biasBN focusY cloudFacts runMeasN hφc hφL hv hρ hσ0 hσ1 G

/-- **(P1)** under the noise class N3, the interface `BcoDim/Anchor/Spec/P1.lean`, proved. -/
theorem p1N : Width.P1N :=
  ⟨theoremMODN, p1Step, cloudFacts, biasAN, biasBN, psiAN, bCondN, focusY, runMeasN⟩

end BcoDim.Anchor
