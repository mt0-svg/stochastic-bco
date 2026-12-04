/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.Sandwich
public import BcoDim.Anchor.Learner.PsiB

@[expose] public section

/-!
# Theorem 4.2 of the paper, stability: `Σ ⪯ 2 Σ₁` for the next state

The gate of the stability induction is `gateR T`: every state up to `T` has `Σ ⪯ 2 Σ₁`, `tr P ≤ Σ_max⁻¹` and the
states of rounds `1, …, T` have `|F - Y_prev| ≤ D_max/2`. Under the gate at `T` and `tr P_{T+1} ≤ Σ_max⁻¹`, the next
precision is at least `(d/2) I`, hence `Σ_{T+1} ⪯ (2/d) I = 2 Σ₁`, except on an event of probability at most `1/n`
(`Blk.measure_badNet_le`). Two regimes:

* `n ≤ 3 d L_P`: deterministic. Every relative step of `|x|²_P` is at most `ȳ` and `n ȳ ≤ 1/5`
  (`Blk.n_mul_ybar_le`, from `R6` and `K1` of `LGConst.Valid`), so `|x|²_{P_0} ≤ e^{1/4} |x|²_{P_T}` for every `x` and `T ≤ n`.
* `n ≥ 3 d L_P`: the Bernstein bounds of the width block's families `-1{r < T} y_r(x)` and `|y_r(x)|` over a
  `1/c_P`-net of the ball (`Width.bernstein_unionN`, `Width.incPair`, `Width.incAbs`), one union of
  `|C| (n + 2)` events, with the per-round means of the gated rounds (`Width.Blk.integral_yInc_ge`), give
  `|x|²_{P_0} ≤ e^{ε₂} |x|²_{P_T}` at the net points (`Width.le_exp_mul_of_rec`), `ε₂ ≤ 1/5` by (K3).

From the net to the sphere (`lower_of_net`): `‖S y‖ ≥ (4/5) d^{1/2} (15/16) - (Σ_max⁻¹)^{1/2}/c_P` for a unit `y`,
so `d ‖y‖² ≤ 2 ‖S y‖²`; then `‖Aᵀ x‖² ≤ (2/d) ‖x‖²` from `S A = I` (`norm_adjoint_sq_le_of_lower`).
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace ENNReal NNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Anchor

open BcoDim.Width

variable {d : ℕ}

/-- The gate of the stability induction at `T`: the states `0, …, T` satisfy (a) and (b) of `E`, the states
`1, …, T` satisfy (c). -/
def gateR (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) (T : ℕ) : Prop :=
  ∀ r ≤ T, p.StabAB (p.run φ σ w z r) ∧ (1 ≤ r → p.StabC φ (p.run φ σ w z r))

theorem gateR_mono {p : LGPar d} {φ : Euc d → ℝ} {σ : ℝ} {w : ℕ → Euc d} {z : ℕ → ℝ} {T T' : ℕ} (h : T' ≤ T)
    (hg : gateR p φ σ w z T) : gateR p φ σ w z T' := fun r hr => hg r (hr.trans h)

theorem exp_quarter_le : exp (1 / 4) ≤ 4 / 3 := by
  have h1 := add_one_le_exp (-(1 / 4 : ℝ))
  have h2 : exp (1 / 4) * exp (-(1 / 4)) = 1 := by rw [← exp_add]; norm_num
  have h3 := exp_pos (1 / 4 : ℝ)
  nlinarith

/-- **The covariance from a lower bound on the precision**: if `S A = I` and `c ‖y‖² ≤ 2 ‖S y‖²` for all `y`, then
`‖Aᵀ x‖² ≤ (2/c) ‖x‖²`. -/
theorem norm_adjoint_sq_le_of_lower {A S : L d} (hSA : ∀ x, S (A x) = x) {c : ℝ} (hc : 0 < c)
    (h : ∀ y, c * ‖y‖ ^ 2 ≤ 2 * ‖S y‖ ^ 2) (x : Euc d) :
    ‖ContinuousLinearMap.adjoint A x‖ ^ 2 ≤ 2 / c * ‖x‖ ^ 2 := by
  obtain ⟨y, hy⟩ : ∃ y, y = ContinuousLinearMap.adjoint A x := ⟨_, rfl⟩
  rw [← hy]
  have h1 : ‖y‖ ^ 2 = ⟪x, A y⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 1 [hy]
    rw [ContinuousLinearMap.adjoint_inner_left]
  have h2 : c * ‖A y‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 := by
    have := h (A y)
    rwa [hSA] at this
  have h4 : ‖y‖ ^ 2 ≤ ‖x‖ * ‖A y‖ := h1 ▸ real_inner_le_norm _ _
  have h5 : (‖y‖ ^ 2) ^ 2 ≤ ‖x‖ ^ 2 * ‖A y‖ ^ 2 := by
    have := pow_le_pow_left₀ (sq_nonneg _) h4 2
    rwa [mul_pow] at this
  rcases eq_or_lt_of_le (sq_nonneg ‖y‖) with h0 | hpos
  · rw [← h0]; positivity
  · have h6 : c * (‖y‖ ^ 2) ^ 2 ≤ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
      calc c * (‖y‖ ^ 2) ^ 2 ≤ c * (‖x‖ ^ 2 * ‖A y‖ ^ 2) := mul_le_mul_of_nonneg_left h5 hc.le
        _ = ‖x‖ ^ 2 * (c * ‖A y‖ ^ 2) := by ring
        _ ≤ ‖x‖ ^ 2 * (2 * ‖y‖ ^ 2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by ring
    have h7 : c * ‖y‖ ^ 2 * ‖y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by nlinarith
    have h8 := le_of_mul_le_mul_right h7 hpos
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith

/-- **From a net to the sphere**: if `‖S v‖ ≤ M ‖v‖`, `M/c ≤ 1/20000`, `c ≥ 16` and `(16/25) d ‖x‖² ≤ ‖S x‖²` at
the nonzero points of a `1/c`-net of the unit ball, then `d ‖y‖² ≤ 2 ‖S y‖²` for every `y`. -/
theorem lower_of_net {S : L d} {M c : ℝ} (hd : (1 : ℝ) ≤ d) (hS : ∀ v, ‖S v‖ ≤ M * ‖v‖) (hc : 16 ≤ c)
    (hMc : M / c ≤ 1 / 20000) {C : Finset (Euc d)} (hCnet : ∀ u : Euc d, ‖u‖ ≤ 1 → ∃ x ∈ C, ‖u - x‖ ≤ 1 / c)
    (hC : ∀ x ∈ C, x ≠ 0 → 16 / 25 * ((d : ℝ) * ‖x‖ ^ 2) ≤ ‖S x‖ ^ 2) (y : Euc d) :
    (d : ℝ) * ‖y‖ ^ 2 ≤ 2 * ‖S y‖ ^ 2 := by
  have hc0 : 0 < c := by linarith
  have hs : 1 ≤ √(d : ℝ) := by rw [Real.one_le_sqrt]; exact hd
  have hunit : ∀ u : Euc d, ‖u‖ = 1 → 3 / 4 * √(d : ℝ) - 1 / 20000 ≤ ‖S u‖ := by
    intro u hu
    obtain ⟨x, hx, hux⟩ := hCnet u hu.le
    have hc16 : 1 / c ≤ 1 / 16 := by rw [div_le_div_iff₀ hc0 (by norm_num)]; linarith
    have hx1 : 15 / 16 ≤ ‖x‖ := by
      have := norm_sub_norm_le u x
      linarith
    have hx0 : x ≠ 0 := by
      intro h
      rw [h, norm_zero] at hx1
      norm_num at hx1
    have hSx : 4 / 5 * √(d : ℝ) * ‖x‖ ≤ ‖S x‖ := by
      have h := hC x hx hx0
      have e : (4 / 5 * √(d : ℝ) * ‖x‖) ^ 2 = 16 / 25 * ((d : ℝ) * ‖x‖ ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
      exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 (e ▸ h)
    have hM : 0 ≤ M := by
      have := hS u
      rw [hu, mul_one] at this
      exact (norm_nonneg _).trans this
    have hdiff : ‖S (x - u)‖ ≤ M / c := by
      calc ‖S (x - u)‖ ≤ M * ‖x - u‖ := hS _
        _ ≤ M * (1 / c) := mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hux) hM
        _ = M / c := by ring
    have htri : ‖S x‖ ≤ ‖S u‖ + ‖S (x - u)‖ := by
      have e : S x = S u + S (x - u) := by rw [map_sub]; abel
      rw [e]
      exact norm_add_le _ _
    have h15 : 4 / 5 * √(d : ℝ) * (15 / 16) ≤ 4 / 5 * √(d : ℝ) * ‖x‖ :=
      mul_le_mul_of_nonneg_left hx1 (by positivity)
    linarith
  by_cases hy : y = 0
  · simp [hy]
  · have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    have hu : ‖‖y‖⁻¹ • y‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have hSy : ‖S y‖ = ‖y‖ * ‖S (‖y‖⁻¹ • y)‖ := by
      rw [map_smul, norm_smul, norm_inv, norm_norm, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    have h1 := hunit _ hu
    have h2 : 74 / 100 * √(d : ℝ) ≤ ‖S (‖y‖⁻¹ • y)‖ := by linarith
    have h3 : (d : ℝ) ≤ 2 * ‖S (‖y‖⁻¹ • y)‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h2 2
      rw [mul_pow, Real.sq_sqrt (by linarith)] at this
      nlinarith
    rw [hSy, mul_pow]
    have := mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖y‖)
    linarith

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

/-- **The short horizon**: for `n ≤ 3 d L_P`, `n ȳ ≤ 1/5`, by `R6` and `K1` of `LGConst.Valid`. -/
theorem n_mul_ybar_le (hL : (n : ℝ) ≤ 3 * d * (anchorPar k d n).LP) :
    (n : ℝ) * (anchorPar k d n).ybar ≤ 1 / 5 := by
  set p := anchorPar k d n
  have hd : (1 : ℝ) ≤ d := hb.one_le_d_real
  have hL4 : 4 ≤ p.LP := hb.four_le_LP
  have hD : 0 < p.Dmax := hb.Dmax_pos
  have heta : 0 < p.eta := hb.eta_pos
  have hlam : 0 < p.lam := hb.lam_pos
  have hs : 2 ≤ √p.LP := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hCF1 : 1 ≤ k.CF := hb.valid.pos.2.2
  have hF : 1 ≤ √k.CF := by rw [Real.one_le_sqrt]; exact hCF1
  have hE : p.eta * (p.Dmax * ((d : ℝ) * √p.LP)) ≤ k.ceta := p.eta_mul_le hb.ceta_pos hD (by positivity)
  have hΛ : p.lam * (√k.CF * ((d : ℝ) * p.LP ^ 2)) = k.clam := p.lam_mul_eq hCF1 hb.one_le_d hb.m_ge
  have hW : p.Wmax ^ 2 = k.CW ^ 2 * ((d : ℝ) * p.LP) := p.Wmax_sq hb.m_ge
  have hybar : p.ybar = p.eta / 8 * p.lam * p.Dmax * (p.Wmax ^ 2 + 1) := by
    have hk : kap p = p.eta / 8 := Width.Blk.kap_eq
    simp only [LGPar.ybar, ← kap_eq_LGPar_kap, hk]
  have hR6 : k.ceta * k.clam * k.CW ^ 2 ≤ √k.CF := hb.valid.R6.1
  have hK1 := hb.valid.K1
  have hce : 0 < k.ceta := hb.ceta_pos
  have hcl : 0 < k.clam := hb.valid.pos.2.1
  have hy0 : 0 ≤ p.ybar := by rw [hybar]; positivity
  set X := 3 * d * p.LP * p.ybar with hX
  have hkey : X * (8 * √p.LP * √k.CF * d * p.LP) =
      3 * (p.eta * (p.Dmax * ((d : ℝ) * √p.LP))) * (p.lam * (√k.CF * ((d : ℝ) * p.LP ^ 2))) *
        (k.CW ^ 2 * ((d : ℝ) * p.LP) + 1) := by
    rw [hX, hybar, hW]
    ring
  have hdL : 0 ≤ k.CW ^ 2 * ((d : ℝ) * p.LP) + 1 := by positivity
  have hup : X * (8 * √p.LP * √k.CF * d * p.LP) ≤ 3 * k.ceta * k.clam * (k.CW ^ 2 * ((d : ℝ) * p.LP) + 1) := by
    rw [hkey, hΛ]
    have h0 : 0 ≤ p.eta * (p.Dmax * ((d : ℝ) * √p.LP)) := by positivity
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by norm_num : (0 : ℝ) ≤ 3))
      (mul_nonneg hcl.le hdL)
    nlinarith
  have hcc : k.ceta * k.clam ≤ 1 / 30 := by nlinarith [hK1.1, hK1.2]
  have hdLP : 4 ≤ (d : ℝ) * p.LP := by nlinarith
  have hrhs : 3 * k.ceta * k.clam * (k.CW ^ 2 * ((d : ℝ) * p.LP) + 1) ≤
      1 / 5 * (8 * √p.LP * √k.CF * d * p.LP) := by
    have e1 : 3 * k.ceta * k.clam * (k.CW ^ 2 * ((d : ℝ) * p.LP) + 1) =
        3 * (k.ceta * k.clam * k.CW ^ 2) * ((d : ℝ) * p.LP) + 3 * (k.ceta * k.clam) := by ring
    have e2 : 1 / 5 * (8 * √p.LP * √k.CF * d * p.LP) = 8 / 5 * √p.LP * (√k.CF * ((d : ℝ) * p.LP)) := by ring
    rw [e1, e2]
    have hA : 3 * (k.ceta * k.clam * k.CW ^ 2) * ((d : ℝ) * p.LP) ≤ 3 * (√k.CF * ((d : ℝ) * p.LP)) := by
      have := mul_le_mul_of_nonneg_right hR6 (by positivity : (0 : ℝ) ≤ (d : ℝ) * p.LP)
      linarith
    have hB : 16 / 5 * (√k.CF * ((d : ℝ) * p.LP)) ≤ 8 / 5 * √p.LP * (√k.CF * ((d : ℝ) * p.LP)) := by
      have h0 : 0 ≤ √k.CF * ((d : ℝ) * p.LP) := by positivity
      nlinarith
    have hC : 3 * (k.ceta * k.clam) ≤ 1 / 5 * (√k.CF * ((d : ℝ) * p.LP)) := by nlinarith
    linarith
  have hpos : 0 < 8 * √p.LP * √k.CF * d * p.LP := by positivity
  have hX15 : X ≤ 1 / 5 := by
    by_contra hcon
    push Not at hcon
    have := mul_lt_mul_of_pos_right hcon hpos
    linarith
  calc (n : ℝ) * p.ybar ≤ 3 * d * p.LP * p.ybar := mul_le_mul_of_nonneg_right hL hy0
    _ ≤ 1 / 5 := hX15

/-- **Step 4, the short horizon**: for `n ≤ 3 d L_P`, `|x|²_{P_0} ≤ e^{1/4} |x|²_{P_T}` on every path, `T ≤ n`. -/
theorem rho_zero_le_short (hL : (n : ℝ) ≤ 3 * d * (anchorPar k d n).LP) (φ : Euc d → ℝ) (σ : ℝ)
    (w : ℕ → Euc d) (z : ℕ → ℝ) {T : ℕ} (hT : T ≤ n) (x : Euc d) :
    rhoR (anchorPar k d n) φ σ w z x 0 ≤ exp (1 / 4) * rhoR (anchorPar k d n) φ σ w z x T := by
  set p := anchorPar k d n
  have hy := hb.abs_yR_le φ σ w z x
  have hy0 : 0 ≤ p.ybar := (abs_nonneg _).trans (hy 0)
  have hyq : p.ybar ≤ 1 / 4 := hb.ybar_le_quarter
  have hn := n_mul_ybar_le hb hL
  have h2 : ∑ r ∈ range n, |yR p φ σ w z x r| ≤ n * p.ybar := by
    have := sum_le_sum fun r (_ : r ∈ range n) => hy r
    rwa [sum_const, card_range, nsmul_eq_mul] at this
  have h := le_exp_mul_of_rec (rhoR p φ σ w z x) (yR p φ σ w z x) (Width.Blk.rhoR_nonneg φ σ w z x)
    (hb.rhoR_succ φ σ w z x) hy hyq (yR p φ σ w z x) (a := p.ybar) (εB := 0) (b := n * p.ybar) hy0
    (Nat.zero_le T) hT
    (fun r _ => (abs_le.1 (hy r)).1) (by simp) h2
  refine h.trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (Width.Blk.rhoR_nonneg φ σ w z x T))
  have : p.ybar * (n * p.ybar) ≤ 1 / 4 * (1 / 5) :=
    mul_le_mul hyq hn (by positivity) (by norm_num)
  linarith

/-- **Step 4 at a net point, the long horizon**: under the gate up to `T - 1` and the two Bernstein bounds of
the width block's families at `x`, `|x|²_{P_0} ≤ e^{1/4} |x|²_{P_T}`. -/
theorem rho_zero_le_bern (hCF : CloudFacts) (hBB : BiasBN) {φ : Euc d → ℝ} (hφc : ConvexOn ℝ Set.univ φ)
    (hφL : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (w : ℕ → Euc d) (z : ℕ → ℝ) (N : NoiseSeq)
    (hN : N ∈ noiseN3) {T : ℕ}
    (hT : T ≤ n)
    (hgate : ∀ r, 1 ≤ r → r < T → (anchorPar k d n).StabAB ((anchorPar k d n).run φ σ w z r) ∧
      (anchorPar k d n).StabC φ ((anchorPar k d n).run φ σ w z r))
    {x : Euc d} (hx : x ≠ 0)
    (h1 : ∑ r ∈ range n,
      ((if 0 ≤ r ∧ r < T then (-1 : ℝ) else 0) * yR (anchorPar k d n) φ σ w z x r -
        (if 0 ≤ r ∧ r < T then (-1 : ℝ) else 0) * eR (anchorPar k d n) φ σ w z N x r) < (anchorPar k d n).epsB)
    (h2 : ∑ r ∈ range n, (|yR (anchorPar k d n) φ σ w z x r| - aR (anchorPar k d n) φ σ w z N x r) <
      (anchorPar k d n).epsB) :
    rhoR (anchorPar k d n) φ σ w z x 0 ≤ exp (1 / 4) * rhoR (anchorPar k d n) φ σ w z x T := by
  set p := anchorPar k d n
  have ha : 0 ≤ kap p * p.lam / (d * n) := by
    have := hb.kap_pos
    have := hb.lam_pos
    have := hb.d_pos
    have := hb.n_pos
    positivity
  have he : ∀ r ∈ Ico 0 T, -(kap p * p.lam / (d * n)) ≤ eR p φ σ w z N x r := by
    intro r hr
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · rw [Width.Blk.eR_zero]
      linarith
    · obtain ⟨hAB, hC⟩ := hgate r hr1 (mem_Ico.1 hr).2
      exact hb.integral_yInc_ge hCF hBB hφc hφL hσ0 hσ1 (hN r) hr1 (hb.run_SA φ σ w z r) hAB hC x
        (hb.S_ne_zero φ σ w z r hx)
  have h1' : -p.epsB ≤ ∑ r ∈ Ico 0 T, (yR p φ σ w z x r - eR p φ σ w z N x r) := by
    have heq : ∑ r ∈ range n, ((if 0 ≤ r ∧ r < T then (-1 : ℝ) else 0) * yR p φ σ w z x r -
        (if 0 ≤ r ∧ r < T then (-1 : ℝ) else 0) * eR p φ σ w z N x r) =
        -∑ r ∈ Ico 0 T, (yR p φ σ w z x r - eR p φ σ w z N x r) := by
      rw [← sum_range_ind_neg_mul hT]
      refine sum_congr rfl fun r _ => ?_
      ring
    rw [heq] at h1
    linarith
  have h2' : ∑ r ∈ range n, |yR p φ σ w z x r| ≤ 0.97 * n * (kap p * p.lam * p.Dmax) + p.epsB := by
    have hA : ∑ r ∈ range n, aR p φ σ w z N x r ≤ ∑ _r ∈ range n, 0.97 * (kap p * p.lam * p.Dmax) :=
      sum_le_sum fun r _ => hb.aR_le φ σ w z N r hx
    rw [sum_const, card_range, nsmul_eq_mul] at hA
    rw [sum_sub_distrib] at h2
    linarith
  have h := le_exp_mul_of_rec (rhoR p φ σ w z x) (yR p φ σ w z x) (Width.Blk.rhoR_nonneg φ σ w z x)
    (hb.rhoR_succ φ σ w z x) (hb.abs_yR_le φ σ w z x) hb.ybar_le_quarter
    (eR p φ σ w z N x) ha (Nat.zero_le T) hT he
    h1' h2'
  rw [← hb.epsTwo_eq] at h
  refine h.trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (Width.Blk.rhoR_nonneg φ σ w z x T))
  have := hb.size.K3
  linarith

/-- From `|x|²_{P_0} ≤ e^{1/4} |x|²_{P_T}` to `(16/25) d ‖x‖² ≤ ‖S_T x‖²`. -/
theorem sixteen_le_of_rho (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) {T : ℕ} (x : Euc d)
    (h : rhoR (anchorPar k d n) φ σ w z x 0 ≤ exp (1 / 4) * rhoR (anchorPar k d n) φ σ w z x T) :
    16 / 25 * ((d : ℝ) * ‖x‖ ^ 2) ≤ ‖((anchorPar k d n).run φ σ w z T).S x‖ ^ 2 := by
  rw [hb.rhoR_zero φ σ w z x] at h
  have hρ : 0 ≤ rhoR (anchorPar k d n) φ σ w z x T := Width.Blk.rhoR_nonneg φ σ w z x T
  have he := exp_quarter_le
  have h1 : exp (1 / 4) * rhoR (anchorPar k d n) φ σ w z x T ≤ 4 / 3 * rhoR (anchorPar k d n) φ σ w z x T :=
    mul_le_mul_of_nonneg_right he hρ
  have h0 : 0 ≤ (d : ℝ) * ‖x‖ ^ 2 := by positivity
  show 16 / 25 * ((d : ℝ) * ‖x‖ ^ 2) ≤ rhoR (anchorPar k d n) φ σ w z x T
  linarith

/-- **Step 4, the event**: the probability that for some `T < n` the gate holds at `T`, `tr P_{T+1} ≤ Σ_max⁻¹`, and
`Σ_{T+1} ⪯ 2 Σ₁` fails, is at most `1/n`. -/
theorem measure_badNet_le (hCF : CloudFacts) (hBB : BiasBN) (hRM : RunMeasN) {φ : Euc d → ℝ}
    (hφc : ConvexOn ℝ Set.univ φ) (hφL : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω) :
    G.P {ω | ∃ T < n, gateR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) T ∧
      precTrace ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) (T + 1)).S ≤ (anchorPar k d n).SigInvMax ∧
      ¬ ∀ x : Euc d, ‖ContinuousLinearMap.adjoint ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) (T + 1)).A x‖ ^ 2 ≤
        2 * (anchorPar k d n).sig1 ^ 2 * ‖x‖ ^ 2} ≤ ENNReal.ofReal (1 / n) := by
  classical
  set p := anchorPar k d n
  have := G.isProb
  have hφ : Continuous φ := hφL.continuous
  have hd := hb.one_le_d_real
  have hdpos := hb.d_pos
  -- the adjoint bound from the lower bound on the precision
  have hadj : ∀ (w : ℕ → Euc d) (z : ℕ → ℝ) (T : ℕ),
      (∀ y : Euc d, (d : ℝ) * ‖y‖ ^ 2 ≤ 2 * ‖(p.run φ σ w z T).S y‖ ^ 2) →
      ∀ x : Euc d, ‖ContinuousLinearMap.adjoint (p.run φ σ w z T).A x‖ ^ 2 ≤ 2 * p.sig1 ^ 2 * ‖x‖ ^ 2 := by
    intro w z T h x
    have h1 := norm_adjoint_sq_le_of_lower (hb.run_SA φ σ w z T) hdpos h x
    have hs : 2 * p.sig1 ^ 2 = 2 / d := by rw [hb.sig1_sq]; ring
    rw [hs]
    exact h1
  rcases le_total (n : ℝ) (3 * d * p.LP) with hL | hL
  · -- the short horizon: the event is empty
    have hemp : {ω | ∃ T < n, gateR p φ σ (G.wseq ω) (G.zseq ω) T ∧
        precTrace (p.run φ σ (G.wseq ω) (G.zseq ω) (T + 1)).S ≤ p.SigInvMax ∧
        ¬ ∀ x : Euc d, ‖ContinuousLinearMap.adjoint (p.run φ σ (G.wseq ω) (G.zseq ω) (T + 1)).A x‖ ^ 2 ≤
          2 * p.sig1 ^ 2 * ‖x‖ ^ 2} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨T, hT, -, -, hno⟩
      refine hno (hadj _ _ _ fun y => ?_)
      have h := sixteen_le_of_rho hb φ σ (G.wseq ω) (G.zseq ω) y
        (rho_zero_le_short hb hL φ σ (G.wseq ω) (G.zseq ω) (show T + 1 ≤ n by omega) y)
      have h0 : 0 ≤ (d : ℝ) * ‖y‖ ^ 2 := by positivity
      linarith
    rw [hemp, measure_empty]
    exact bot_le
  · -- the long horizon: the net and the Bernstein bounds
    have hcP := hb.cP_pos
    obtain ⟨C, hCball, -, hCnet, hCcard⟩ :=
      BcoDim.Vendor.AdversarialBco.Poly.existsNet d 1 (1 / p.cP) zero_le_one (by positivity)
    have hCnet' : ∀ u : Euc d, ‖u‖ ≤ 1 → ∃ x ∈ C, ‖u - x‖ ≤ 1 / p.cP := fun u hu => by
      obtain ⟨x, hx, hdist⟩ := hCnet u (by rwa [Metric.mem_closedBall, dist_zero_right])
      exact ⟨x, hx, by rwa [dist_eq_norm] at hdist⟩
    obtain ⟨C', hC'⟩ : ∃ C' : Finset (Euc d), C' = C.filter (fun x => x ≠ 0) := ⟨_, rfl⟩
    have hmem : ∀ x ∈ C, x ≠ 0 → x ∈ C' := fun x hx hx0 => by rw [hC']; exact mem_filter.2 ⟨hx, hx0⟩
    have hC'card : (C'.card : ℝ) ≤ (3 * p.cP) ^ d := by
      have h1 : (C'.card : ℝ) ≤ C.card := by rw [hC']; exact_mod_cast card_filter_le _ _
      have h2 : (1 + 2 * 1 / (1 / p.cP)) ≤ 3 * p.cP := by
        rw [mul_one, div_div_eq_mul_div, div_one]
        linarith [hb.two_le_cP]
      exact h1.trans (hCcard.trans (pow_le_pow_left₀ (by positivity) h2 d))
    obtain ⟨α0, hα0⟩ : ∃ α0 : ℝ, α0 = 5 * (kap p * p.lam * p.Dmax) := ⟨_, rfl⟩
    have hα0pos : 0 < α0 := by
      rw [hα0]
      have := hb.kap_pos
      have := hb.lam_pos
      have := hb.Dmax_pos
      positivity
    obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = 3 * d * p.LP := ⟨_, rfl⟩
    have hL0 : 0 ≤ L := by rw [hLdef]; have := hb.LP_pos; positivity
    have hLn : L ≤ n := by rw [hLdef]; exact hL
    have hεB : p.epsB = 66 * α0 * √(n * L) := by rw [hα0, hLdef]; exact Width.Blk.epsB_eq
    obtain ⟨I1, hI1⟩ : ∃ I1 : Finset (Euc d × ℕ × ℕ), I1 = C' ×ˢ (range 1 ×ˢ range (n + 1)) := ⟨_, rfl⟩
    have hB1 := bernstein_unionN I1 (LGSettingWN.measurable_U G) (LGSettingWN.indep_U G) (LGSettingWN.map_U G)
      (measurable_incPair hRM k n hφ σ G) (fun _ => hα0pos) (by rw [hα0]; exact hb.psi_incPair φ σ G) n hL0 hLn
    have hB2 := bernstein_unionN C' (LGSettingWN.measurable_U G) (LGSettingWN.indep_U G) (LGSettingWN.map_U G)
      (measurable_incAbs hRM k n hφ σ G) (fun _ => hα0pos) (by rw [hα0]; exact hb.psi_incAbs φ σ G) n hL0 hLn
    have hsub : {ω | ∃ T < n, gateR p φ σ (G.wseq ω) (G.zseq ω) T ∧
        precTrace (p.run φ σ (G.wseq ω) (G.zseq ω) (T + 1)).S ≤ p.SigInvMax ∧
        ¬ ∀ x : Euc d, ‖ContinuousLinearMap.adjoint (p.run φ σ (G.wseq ω) (G.zseq ω) (T + 1)).A x‖ ^ 2 ≤
          2 * p.sig1 ^ 2 * ‖x‖ ^ 2} ⊆
        {ω | ∃ i ∈ I1, 66 * α0 * √(n * L) ≤
          ∑ t ∈ range n, (incPair p φ σ G i t (ω, LGSettingWN.U G t ω) -
            ∫ u, incPair p φ σ G i t (ω, u) ∂(nuN d (G.N t)))} ∪
        {ω | ∃ x ∈ C', 66 * α0 * √(n * L) ≤
          ∑ t ∈ range n, (incAbs p φ σ G x t (ω, LGSettingWN.U G t ω) -
            ∫ u, incAbs p φ σ G x t (ω, u) ∂(nuN d (G.N t)))} := by
      intro ω hω
      obtain ⟨T, hT, hg, htr, hno⟩ := hω
      by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hcon
      obtain ⟨h1, h2⟩ := hcon
      refine hno (hadj _ _ _ fun y => ?_)
      have hS : ∀ v, ‖(p.run φ σ (G.wseq ω) (G.zseq ω) (T + 1)).S v‖ ≤ √p.SigInvMax * ‖v‖ := fun v =>
        Real.le_sqrt_mul_of_sq_le_mul (norm_nonneg _)
          ((norm_sq_le_precTrace _ v).trans (mul_le_mul_of_nonneg_right htr (sq_nonneg _)))
      have hc16 : 16 ≤ p.cP := by
        have hK2 := hb.size.K2b
        have hn3 := hb.eight_le_n_cube
        simp only [anchorPar_n] at hK2
        linarith
      refine lower_of_net hd hS hc16 hb.sqrt_SigInvMax_div_cP_le hCnet' (fun x hx hx0 => ?_) y
      refine sixteen_le_of_rho hb φ σ (G.wseq ω) (G.zseq ω) x ?_
      refine rho_zero_le_bern hb hCF hBB hφc hφL hσ0 hσ1 (G.wseq ω) (G.zseq ω) G.N G.hN (show T + 1 ≤ n by omega)
        (fun r hr1 hrT => ⟨(hg r (by omega)).1, (hg r (by omega)).2 hr1⟩) hx0 ?_ ?_
      · rw [← sum_incPair_eq, hεB]
        exact h1 (x, 0, T + 1) (by rw [hI1]; exact mem_product.2 ⟨hmem x hx hx0, mem_product.2
          ⟨mem_range.2 (show 0 < 1 by norm_num), mem_range.2 (show T + 1 < n + 1 by omega)⟩⟩)
      · rw [← sum_incAbs_eq, hεB]
        exact h2 x (hmem x hx hx0)
    have hcount : (I1.card : ℝ) * exp (-L) + (C'.card : ℝ) * exp (-L) ≤ 1 / n := by
      have hcard : (I1.card : ℝ) = C'.card * ((n : ℝ) + 1) := by
        rw [hI1, card_product, card_product, card_range, card_range]
        push_cast
        ring
      have e : (I1.card : ℝ) * exp (-L) + (C'.card : ℝ) * exp (-L) =
          (C'.card : ℝ) * ((n : ℝ) + 2) * exp (-(3 * d * p.LP)) := by
        rw [hcard, hLdef]
        ring
      rw [e]
      refine hb.count_le (by positivity) hC'card (by positivity) ?_
      have h0 := hb.twelve_n_cube_le
      have hn2 := hb.two_le_n_real
      have h3 : 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hn2 (sq_nonneg _)
      have h1 : 3 * (((n : ℝ) + 2) * n) ≤ 12 * (n : ℝ) ^ 3 := by nlinarith
      linarith
    calc G.P _ ≤ G.P _ := measure_mono hsub
      _ ≤ G.P _ + G.P _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (I1.card * exp (-L)) + ENNReal.ofReal (C'.card * exp (-L)) := add_le_add hB1 hB2
      _ = ENNReal.ofReal (I1.card * exp (-L) + C'.card * exp (-L)) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal (1 / n) := ENNReal.ofReal_le_ofReal hcount

end Blk

end BcoDim.Anchor
