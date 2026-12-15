/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.SandPath
public import BcoDim.Field.Width.SandStep

@[expose] public section

/-!
# The sandwich on a path under a field noise

The objects of `BcoDim/Width/SandPath.lean` that read the law of the randomness of a round, `E_r y_r` and `E_r |y_r|`
(`eRF`, `aRF`), for a sequence `Ls` of noise laws, one per round (on a setting under a field noise, the law of round `r`
at the sample point `ω`, `G.lawAt r ω`), and the lemmas that read them (`eR_geF`, `rho_le_exp_mulF`,
`abs_rho_sub_qR_leF`). The rest of the sandwich on a path (`StabRun`, `Sandwich`, `rhoR`, `yR`, `qR`, the unit
sandwich and the net) is that of the N3 file. The proofs are those of the N3 file.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Probability

namespace BcoDim.Width

open BcoDim.Anchor

variable {d : ℕ}

section Defs

variable (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ)

/-- `E_r y_r`, the mean of the step over the randomness of round `r`. -/
noncomputable def eRF (Ls : ℕ → NoiseLaw (Euc d)) (x : Euc d) (r : ℕ) : ℝ :=
  ∫ q, yInc p φ σ r (p.run φ σ w z r) x q.1 q.2 ∂(nuF d (Ls r))

/-- `E_r |y_r|`. -/
noncomputable def aRF (Ls : ℕ → NoiseLaw (Euc d)) (x : Euc d) (r : ℕ) : ℝ :=
  ∫ q, |yInc p φ σ r (p.run φ σ w z r) x q.1 q.2| ∂(nuF d (Ls r))

end Defs

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

variable (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) (Ls : ℕ → NoiseLaw (Euc d))

omit hb in
theorem eR_zeroF (x : Euc d) : eRF (anchorPar k d n) φ σ w z Ls x 0 = 0 := by
  simp [eRF, yInc_round_zero]

theorem aR_leF (r : ℕ) {x : Euc d} (hx : x ≠ 0) :
    aRF (anchorPar k d n) φ σ w z Ls x r ≤
      0.97 * (kap (anchorPar k d n) * (anchorPar k d n).lam * (anchorPar k d n).Dmax) :=
  hb.integral_abs_yInc_leF φ σ (Ls r) r _ x (hb.S_ne_zero φ σ w z r hx)

variable {φ σ w z Ls}

theorem eR_geF (hCF : CloudFacts) (hBB : BiasBF)
    (hφc : ConvexOn ℝ Set.univ φ) (hφL : LipschitzWith 1 φ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hst : StabRun (anchorPar k d n) φ σ w z) {r : ℕ} (hr : r ≤ n) {x : Euc d}
    (hx : x ≠ 0) :
    -(kap (anchorPar k d n) * (anchorPar k d n).lam / (d * n)) ≤ eRF (anchorPar k d n) φ σ w z Ls x r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · rw [eR_zeroF]
    have := hb.kap_pos
    have := hb.lam_pos
    have := hb.d_pos
    have := hb.n_pos
    have : 0 ≤ kap (anchorPar k d n) * (anchorPar k d n).lam / (d * n) := by positivity
    linarith
  · exact hb.integral_yInc_geF hCF hBB hφc hφL hσ0 hσ1 (Ls r) hr1 (hb.run_SA φ σ w z r) (hst.1 r hr)
      (hst.2 r hr1 hr) x (hb.S_ne_zero φ σ w z r hx)


theorem rho_le_exp_mulF (hCF : CloudFacts) (hBB : BiasBF)
    (hφc : ConvexOn ℝ Set.univ φ) (hφL : LipschitzWith 1 φ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hst : StabRun (anchorPar k d n) φ σ w z) {x : Euc d} (hx : x ≠ 0)
    (h1 : ∀ t ≤ n, ∀ T ≤ n, ∑ r ∈ range n,
      ((if t ≤ r ∧ r < T then (-1 : ℝ) else 0) * yR (anchorPar k d n) φ σ w z x r -
        (if t ≤ r ∧ r < T then (-1 : ℝ) else 0) * eRF (anchorPar k d n) φ σ w z Ls x r) < (anchorPar k d n).epsB)
    (h2 : ∑ r ∈ range n, (|yR (anchorPar k d n) φ σ w z x r| - aRF (anchorPar k d n) φ σ w z Ls x r) <
      (anchorPar k d n).epsB)
    {t T : ℕ} (htT : t ≤ T) (hTn : T ≤ n) :
    rhoR (anchorPar k d n) φ σ w z x t ≤ exp (anchorPar k d n).epsTwo * rhoR (anchorPar k d n) φ σ w z x T := by
  set p := anchorPar k d n
  have ha : 0 ≤ kap p * p.lam / (d * n) := by
    have := hb.kap_pos
    have := hb.lam_pos
    have := hb.d_pos
    have := hb.n_pos
    positivity
  have he : ∀ r ∈ Ico t T, -(kap p * p.lam / (d * n)) ≤ eRF p φ σ w z Ls x r := fun r hr =>
    hb.eR_geF hCF hBB hφc hφL hσ0 hσ1 hst (by have := (mem_Ico.1 hr).2; omega) hx
  have h1' : -p.epsB ≤ ∑ r ∈ Ico t T, (yR p φ σ w z x r - eRF p φ σ w z Ls x r) := by
    have h := h1 t (htT.trans hTn) T hTn
    have heq : ∑ r ∈ range n, ((if t ≤ r ∧ r < T then (-1 : ℝ) else 0) * yR p φ σ w z x r -
        (if t ≤ r ∧ r < T then (-1 : ℝ) else 0) * eRF p φ σ w z Ls x r) =
        -∑ r ∈ Ico t T, (yR p φ σ w z x r - eRF p φ σ w z Ls x r) := by
      rw [← sum_range_ind_neg_mul hTn]
      refine sum_congr rfl fun r _ => ?_
      ring
    rw [heq] at h
    linarith
  have h2' : ∑ r ∈ range n, |yR p φ σ w z x r| ≤
      0.97 * n * (kap p * p.lam * p.Dmax) + p.epsB := by
    have hA : ∑ r ∈ range n, aRF p φ σ w z Ls x r ≤ ∑ _r ∈ range n, 0.97 * (kap p * p.lam * p.Dmax) :=
      sum_le_sum fun r _ => hb.aR_leF φ σ w z Ls r hx
    rw [sum_const, card_range, nsmul_eq_mul] at hA
    rw [sum_sub_distrib] at h2
    linarith
  have h := le_exp_mul_of_rec (rhoR p φ σ w z x) (yR p φ σ w z x) (rhoR_nonneg φ σ w z x)
    (hb.rhoR_succ φ σ w z x) (hb.abs_yR_le φ σ w z x) hb.ybar_le_quarter (eRF p φ σ w z Ls x) ha htT hTn he h1' h2'
  rwa [← hb.epsTwo_eq] at h

/-! ## Step 4 at a net point -/

/-- The mean identity on the path: `Σ_{r<T} ρ_r E y_r = W Σ_{1 ≤ r < T} ⟨x, H̄_r x⟩ - κ Σ_{1 ≤ r < T} ⟨x, E₂_r x⟩`. -/
theorem sum_rho_mul_eRF (hφ : Continuous φ) {x : Euc d} (hx : x ≠ 0) (T : ℕ) :
    ∑ r ∈ range T, rhoR (anchorPar k d n) φ σ w z x r * eRF (anchorPar k d n) φ σ w z Ls x r =
      (anchorPar k d n).wRead * ∑ r ∈ Ico 1 T, ⟪x, cloudHess φ ((anchorPar k d n).run φ σ w z r) x⟫ -
        kap (anchorPar k d n) *
          ∑ r ∈ Ico 1 T, ⟪x, biasHF (anchorPar k d n) φ σ (Ls r) r ((anchorPar k d n).run φ σ w z r) x⟫ := by
  rw [sum_range_eq_sum_Ico_one (by rw [eR_zeroF, mul_zero]), mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  exact hb.norm_sq_mul_integral_yIncF hφ σ (Ls r) r _ x (hb.S_ne_zero φ σ w z r hx)

/-- **Step 4 at a net point**: from the two-sided Bernstein bounds of the peeled sums,
`|ρ_T - q_R(T, x)| ≤ ε₁ ρ_T` for `T ≤ n`. -/
theorem abs_rho_sub_qR_leF (hBB : BiasBF) (hφc : ConvexOn ℝ Set.univ φ) (hφL : LipschitzWith 1 φ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hst : StabRun (anchorPar k d n) φ σ w z) {x : Euc d} (hx : x ≠ 0)
    (hS2 : ∀ t T, t ≤ T → T ≤ n →
      rhoR (anchorPar k d n) φ σ w z x t ≤ exp (anchorPar k d n).epsTwo * rhoR (anchorPar k d n) φ σ w z x T)
    (h3 : ∀ j ≤ ⌈(anchorPar k d n).SigInvMax⌉₊, ∀ T ≤ n, |∑ r ∈ range n,
      ((if r < T ∧ rhoR (anchorPar k d n) φ σ w z x r ≤ rhoR (anchorPar k d n) φ σ w z x 0 * 2 ^ j then
          rhoR (anchorPar k d n) φ σ w z x r else 0) * yR (anchorPar k d n) φ σ w z x r -
        (if r < T ∧ rhoR (anchorPar k d n) φ σ w z x r ≤ rhoR (anchorPar k d n) φ σ w z x 0 * 2 ^ j then
          rhoR (anchorPar k d n) φ σ w z x r else 0) * eRF (anchorPar k d n) φ σ w z Ls x r)| <
        rhoR (anchorPar k d n) φ σ w z x 0 * 2 ^ j * (anchorPar k d n).epsB)
    {T : ℕ} (hTn : T ≤ n) :
    |rhoR (anchorPar k d n) φ σ w z x T - qR (anchorPar k d n) φ σ w z T x| ≤
      (anchorPar k d n).epsOne * rhoR (anchorPar k d n) φ σ w z x T := by
  set p := anchorPar k d n
  set K := ⌈p.SigInvMax⌉₊
  set E0 := exp p.epsTwo
  set ρ := rhoR p φ σ w z x
  have hφ : Continuous φ := hφL.continuous
  have hE0 : 0 ≤ E0 := (exp_pos _).le
  have hρT : 0 ≤ ρ T := rhoR_nonneg φ σ w z x T
  -- the top level is above every weight of the run
  have hK : ∀ r < T, ρ r ≤ ρ 0 * 2 ^ K := by
    intro r hr
    have h1 := rhoR_le_trace hst (show r ≤ n by omega) x
    have h2 : p.SigInvMax ≤ (2 : ℝ) ^ K := by
      have hc : p.SigInvMax ≤ (K : ℝ) := Nat.le_ceil _
      have hK2 : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self
      linarith
    have h0 : ρ 0 = d * ‖x‖ ^ 2 := hb.rhoR_zero φ σ w z x
    have hd := hb.one_le_d_real
    rw [h0]
    have hx2 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
    have h2pos : 0 ≤ (2 : ℝ) ^ K := by positivity
    calc ρ r ≤ p.SigInvMax * ‖x‖ ^ 2 := h1
      _ ≤ 2 ^ K * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right h2 hx2
      _ = 1 * ‖x‖ ^ 2 * 2 ^ K := by ring
      _ ≤ d * ‖x‖ ^ 2 * 2 ^ K := by gcongr
  have hpeel := abs_sub_sum_le_of_peel ρ (yR p φ σ w z x) (eRF p φ σ w z Ls x) (rhoR_nonneg φ σ w z x)
    (hb.rhoR_succ φ σ w z x) hTn hb.epsB_nonneg hE0 hK (fun j hj => (h3 j hj T hTn).le)
    (fun r hr => hS2 r T hr hTn)
  -- the bias part
  have hbias : |kap p * ∑ r ∈ Ico 1 T, ⟪x, biasHF p φ σ (Ls r) r (p.run φ σ w z r) x⟫| ≤
      E0 * (kap p * p.lam / d) * ρ T := by
    have hk := hb.kap_pos
    have hl := hb.lam_pos
    have hd := hb.d_pos
    have hn := hb.n_pos
    have hterm : ∀ r ∈ Ico 1 T, |⟪x, biasHF p φ σ (Ls r) r (p.run φ σ w z r) x⟫| ≤ p.lam / (d * n) * (E0 * ρ T) := by
      intro r hr
      have hr1 := (mem_Ico.1 hr).1
      have hrT := (mem_Ico.1 hr).2
      have hB := hBB k hb.valid d n hb.one_le_d hb.two_le_n hb.size φ hφc hφL σ hσ0 hσ1 (Ls r) r hr1 _
        (hb.run_SA φ σ w z r) (stabAB_run hst (show r ≤ n by omega)) (stabC_run hst hr1 (show r ≤ n by omega)) x
      have hρr : ρ r ≤ E0 * ρ T := hS2 r T hrT.le hTn
      have hq : 0 ≤ p.lam / (d * n) := by positivity
      calc |⟪x, biasHF p φ σ (Ls r) r (p.run φ σ w z r) x⟫| ≤ ρ r * biasHRate p := hB
        _ ≤ ρ r * (p.lam / (d * n)) :=
            mul_le_mul_of_nonneg_left biasHRate_le (rhoR_nonneg φ σ w z x r)
        _ ≤ (E0 * ρ T) * (p.lam / (d * n)) := mul_le_mul_of_nonneg_right hρr hq
        _ = _ := mul_comm _ _
    have hsum : |∑ r ∈ Ico 1 T, ⟪x, biasHF p φ σ (Ls r) r (p.run φ σ w z r) x⟫| ≤
        n * (p.lam / (d * n) * (E0 * ρ T)) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans ?_)
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hc : ((T - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.sub_le T 1).trans hTn
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    rw [abs_mul, abs_of_pos hk]
    calc kap p * |∑ r ∈ Ico 1 T, ⟪x, biasHF p φ σ (Ls r) r (p.run φ σ w z r) x⟫| ≤
        kap p * (n * (p.lam / (d * n) * (E0 * ρ T))) := mul_le_mul_of_nonneg_left hsum hk.le
      _ = E0 * (kap p * p.lam / d) * ρ T := by field_simp
  have hid := hb.sum_rho_mul_eRF hφ (σ := σ) (w := w) (z := z) (Ls := Ls) hx T
  have hsplit : ρ T - qR p φ σ w z T x = (ρ T - ρ 0 - ∑ r ∈ range T, ρ r * eRF p φ σ w z Ls x r) -
      kap p * ∑ r ∈ Ico 1 T, ⟪x, biasHF p φ σ (Ls r) r (p.run φ σ w z r) x⟫ := by
    rw [hid]
    simp only [qR, ρ, rhoR]
    ring
  rw [hsplit]
  have hε1 : p.epsOne = E0 * (2 * p.epsB + kap p * p.lam / d) := rfl
  rw [hε1]
  calc |(ρ T - ρ 0 - ∑ r ∈ range T, ρ r * eRF p φ σ w z Ls x r) -
        kap p * ∑ r ∈ Ico 1 T, ⟪x, biasHF p φ σ (Ls r) r (p.run φ σ w z r) x⟫| ≤
      |ρ T - ρ 0 - ∑ r ∈ range T, ρ r * eRF p φ σ w z Ls x r| +
        |kap p * ∑ r ∈ Ico 1 T, ⟪x, biasHF p φ σ (Ls r) r (p.run φ σ w z r) x⟫| := abs_sub _ _
    _ ≤ 2 * E0 * ρ T * p.epsB + E0 * (kap p * p.lam / d) * ρ T := add_le_add hpeel hbias
    _ = E0 * (2 * p.epsB + kap p * p.lam / d) * ρ T := by ring

end Blk

end BcoDim.Width
