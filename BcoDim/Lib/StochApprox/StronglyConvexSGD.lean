/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.Spec
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Tactic.Lemma

/-!
# Strongly convex stochastic gradient descent on real sequences: rate and regret

The one-step bound `r (t+1) ≤ (1 - 2/(t+ts)) r t + G²/(t+ts)²` gives the rate `Q/(t+ts)` by
induction on `t`, the coefficient `1 - 2/(t+ts)` being nonnegative from `t + ts ≥ 2`. Summing the
one-step regret bounds telescopes the weights `(t+ts)/2` and leaves the harmonic sum
`G²/2 ∑ 1/t`, at most `G²/2 (1 + log N)` (Hazan, Agarwal and Kale 2007; Rakhlin, Shamir and
Sridharan 2012).
-/

public section

namespace BcoDim.Lib

/-- The induction step of the rate: `(1 - 2/K) R + G/K² ≤ Q/K` when `2 ≤ K`, `R ≤ Q/(K-1)`,
`0 ≤ G ≤ Q`. -/
private lemma sgd_key (K R G Q : ℝ) (hK : 2 ≤ K) (hR : R ≤ Q / (K - 1)) (hG : 0 ≤ G)
    (hGQ : G ≤ Q) : (1 - 2 / K) * R + G / K ^ 2 ≤ Q / K := by
  have hK0 : 0 < K := by linarith
  have hK1 : 0 < K - 1 := by linarith
  have hK0' : K ≠ 0 := hK0.ne'
  have hK1' : K - 1 ≠ 0 := hK1.ne'
  have hQ0 : 0 ≤ Q := le_trans hG hGQ
  have hc : 0 ≤ 1 - 2 / K := by
    rw [sub_nonneg, div_le_one hK0]
    linarith
  have h1 : (1 - 2 / K) * R ≤ (1 - 2 / K) * (Q / (K - 1)) :=
    mul_le_mul_of_nonneg_left hR hc
  have h2 : G / K ^ 2 ≤ Q / K ^ 2 := div_le_div_of_nonneg_right hGQ (by positivity)
  have h3 : Q / K - ((1 - 2 / K) * (Q / (K - 1)) + Q / K ^ 2) = Q / (K ^ 2 * (K - 1)) := by
    field_simp
    ring
  have h4 : 0 ≤ Q / (K ^ 2 * (K - 1)) := div_nonneg hQ0 (mul_nonneg (sq_nonneg K) hK1.le)
  linarith

/-- The rate of strongly convex stochastic gradient descent on real sequences: the recursion
`r (t+1) ≤ (1 - 2/(t + ts)) r t + G²/(t + ts)²` gives `r (t+1) ≤ Q/(t + ts)`. -/
theorem le_div_of_sgd_recursion : SgdRateSpec := by
  intro r G2sq Q ts hG hGQ hr0 h1 hrec t ht
  induction t, ht using Nat.le_induction with
  | base =>
    rcases Nat.eq_zero_or_pos ts with rfl | hpos
    · have h := hrec 1 le_rfl
      norm_num at h ⊢
      linarith [hr0 1]
    · have hK2 : (2 : ℝ) ≤ ((1 + ts : ℕ) : ℝ) := by
        have : 2 ≤ 1 + ts := by omega
        exact_mod_cast this
      have hKm : ((1 + ts : ℕ) : ℝ) - 1 = (ts : ℝ) := by
        push_cast
        ring
      have hpos' : (0 : ℝ) < (ts : ℝ) := by exact_mod_cast hpos
      have hR : r 1 ≤ Q / (((1 + ts : ℕ) : ℝ) - 1) := by
        rw [hKm, le_div_iff₀ hpos']
        linarith
      exact le_trans (hrec 1 le_rfl) (sgd_key _ _ G2sq Q hK2 hR hG hGQ)
  | succ t ht ih =>
    have hK2 : (2 : ℝ) ≤ ((t + 1 + ts : ℕ) : ℝ) := by
      have : 2 ≤ t + 1 + ts := by omega
      exact_mod_cast this
    have hKm : ((t + 1 + ts : ℕ) : ℝ) - 1 = ((t + ts : ℕ) : ℝ) := by
      push_cast
      ring
    have hR : r (t + 1) ≤ Q / (((t + 1 + ts : ℕ) : ℝ) - 1) := by
      rw [hKm]
      exact ih
    exact le_trans (hrec (t + 1) (by omega)) (sgd_key _ _ G2sq Q hK2 hR hG hGQ)

/-- The telescoping of the one-step regret weights: `∑_{t=1}^{N} ((t+ts-1)/2 ρ_t - (t+ts)/2 ρ_{t+1})
= ts/2 ρ_1 - (N+ts)/2 ρ_{N+1}`. -/
private lemma sgd_telescope (ρ : ℕ → ℝ) (ts N : ℕ) :
    ∑ t ∈ Finset.Icc 1 N, (((((t + ts : ℕ) : ℝ)) - 1) / 2 * ρ t
        - ((t + ts : ℕ) : ℝ) / 2 * ρ (t + 1))
      = (ts : ℝ) / 2 * ρ 1 - ((N + ts : ℕ) : ℝ) / 2 * ρ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih]
    have hc : ((N + 1 + ts : ℕ) : ℝ) - 1 = ((N + ts : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hc]
    ring

/-- The harmonic sum: `∑_{t=1}^{N} 1/t ≤ 1 + log N`. -/
private lemma harmonic_sum_le (N : ℕ) :
    ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (t : ℝ) ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa only [one_div] using h

/-- The regret of strongly convex stochastic gradient descent on real sequences: the one-step
bounds telescope. -/
theorem sum_le_of_sgd_regret : SgdRegretSpec := by
  intro d ρ G2sq ts N hG hρ hd
  have htel := sgd_telescope ρ ts N
  have hsum_le : ∑ t ∈ Finset.Icc 1 N, d t
      ≤ ∑ t ∈ Finset.Icc 1 N, ((((((t + ts : ℕ) : ℝ)) - 1) / 2 * ρ t
        - ((t + ts : ℕ) : ℝ) / 2 * ρ (t + 1))
        + G2sq / (2 * ((t + ts : ℕ) : ℝ))) :=
    Finset.sum_le_sum (fun t ht => hd t (Finset.mem_Icc.mp ht).1)
  rw [Finset.sum_add_distrib, htel] at hsum_le
  have hG_le : ∑ t ∈ Finset.Icc 1 N, G2sq / (2 * ((t + ts : ℕ) : ℝ))
      ≤ G2sq / 2 * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (t : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
    have hle : (t : ℝ) ≤ ((t + ts : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right t ts
    calc G2sq / (2 * ((t + ts : ℕ) : ℝ)) ≤ G2sq / (2 * (t : ℝ)) :=
          div_le_div_of_nonneg_left hG (by linarith) (by linarith)
      _ = G2sq / 2 * ((1 : ℝ) / (t : ℝ)) := by ring
  have hR : 0 ≤ ((N + ts : ℕ) : ℝ) / 2 * ρ (N + 1) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (hρ _)
  have hH : G2sq / 2 * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (t : ℝ)
      ≤ G2sq / 2 * (1 + Real.log N) :=
    mul_le_mul_of_nonneg_left (harmonic_sum_le N) (div_nonneg hG (by norm_num))
  linarith

end BcoDim.Lib
