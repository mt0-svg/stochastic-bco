/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.Sign
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.Lemma

/-!
# Lemma 7.8 of the paper: the negative parts of the sign terms summed over a run

At the stages `j ≤ k` of a run, the sign term `Z j` is bounded below by the second display of Lemma 7.7 of the
paper, so its negative part is at most the noise, the gradient and the error terms. Summing over the stages, with the
energy `Σ_{j<k} ξ_j² ≤ X` (Cauchy and Schwarz) and the last stage bounded pathwise, gives `SignSumsSpec`.
-/

public section

open Finset

namespace BcoDim.Count

/-- Cauchy and Schwarz on a run: `Σ_{j<k} ξ_j ≤ (K X)^{1/2}` from `Σ_{j<k} ξ_j² ≤ X` and `k + 1 ≤ K`. -/
private lemma signSums_sum_le_sqrt (k K : ℕ) (ξ : ℕ → ℝ) (X : ℝ) (hkK : k + 1 ≤ K)
    (hX : ∑ j ∈ range k, ξ j ^ 2 ≤ X) : ∑ j ∈ range k, ξ j ≤ Real.sqrt (K * X) := by
  have hS2 : 0 ≤ ∑ j ∈ range k, ξ j ^ 2 := sum_nonneg fun j _ => sq_nonneg (ξ j)
  have hcs : (∑ j ∈ range k, ξ j) ^ 2 ≤ (k : ℝ) * ∑ j ∈ range k, ξ j ^ 2 := by
    have h := _root_.sq_sum_le_card_mul_sum_sq (s := range k) (f := ξ)
    rwa [card_range] at h
  have hkK' : (k : ℝ) ≤ K := by
    have : k ≤ K := le_trans (Nat.le_succ k) hkK
    exact_mod_cast this
  have hsq : (∑ j ∈ range k, ξ j) ^ 2 ≤ K * X :=
    calc (∑ j ∈ range k, ξ j) ^ 2 ≤ (k : ℝ) * ∑ j ∈ range k, ξ j ^ 2 := hcs
      _ ≤ (K : ℝ) * X := mul_le_mul hkK' hX hS2 (by positivity)
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt hsq)

/-- The acceleration term: `0 ≤ a ≤ A + B` gives `a²/(2ε) ≤ (A² + B²)/ε`. -/
private lemma signSums_sq_div_le {a A B ε : ℝ} (h0 : 0 ≤ a) (hab : a ≤ A + B) (hε : 0 < ε) :
    a ^ 2 / (2 * ε) ≤ (A ^ 2 + B ^ 2) / ε := by
  have hsq : a ^ 2 ≤ 2 * (A ^ 2 + B ^ 2) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hab) (by linarith : (0 : ℝ) ≤ A + B + a), sq_nonneg (A - B)]
  calc a ^ 2 / (2 * ε) ≤ 2 * (A ^ 2 + B ^ 2) / (2 * ε) :=
        div_le_div_of_nonneg_right hsq (by linarith)
    _ = (A ^ 2 + B ^ 2) / ε := mul_div_mul_left _ _ two_ne_zero

/-- Lemma 7.8 of the paper on reals: the sum of the negative parts over the stages `0, ..., k`. -/
theorem sum_negPart_sign_le : SignSumsSpec := by
  intro k K Z N gs a ξ γa lam ε ρ β Nmax g A B amax t₀ X hγa hlam hε hρ hβ hA hB hkK hξ hZ hN hg ha hX hξk
  have hNmax0 : 0 ≤ Nmax := le_trans (hN 0 (Nat.zero_le k)).1 (hN 0 (Nat.zero_le k)).2
  have hg0 : 0 ≤ g := le_trans (hg 0 (Nat.zero_le k)).1 (hg 0 (Nat.zero_le k)).2
  have hρ1 : 0 ≤ 1 + ρ := by linarith
  have hC : 0 ≤ (1 + ρ) * (β * g) := mul_nonneg hρ1 (mul_nonneg hβ hg0)
  have hD : 0 ≤ (A ^ 2 + B ^ 2) / ε := div_nonneg (by positivity) hε.le
  have hNl : 0 ≤ Nmax / lam := div_nonneg hNmax0 hlam.le
  -- the stage bound on the negative part, from the second display of Lemma 7.7 of the paper
  have hterm : ∀ j ∈ range (k + 1),
      max (-Z j) 0 ≤ Nmax / lam + (1 + ρ) * (β * g) * ξ j + (A ^ 2 + B ^ 2) / ε := by
    intro j hj
    have hjk : j ≤ k := by have := mem_range.mp hj; omega
    obtain ⟨_, hNm⟩ := hN j hjk
    obtain ⟨_, hgg⟩ := hg j hjk
    obtain ⟨ha0, haAB⟩ := ha j hjk
    have hξj : 0 ≤ ξ j := hξ j hjk
    have h1 : N j / lam ≤ Nmax / lam := div_le_div_of_nonneg_right hNm hlam.le
    have hw : 0 ≤ (1 + ρ) * β * ξ j := mul_nonneg (mul_nonneg hρ1 hβ) hξj
    have h2 : (1 + ρ) * β * gs j * ξ j ≤ (1 + ρ) * (β * g) * ξ j := by
      have h := mul_le_mul_of_nonneg_left hgg hw
      calc (1 + ρ) * β * gs j * ξ j = (1 + ρ) * β * ξ j * gs j := by ring
        _ ≤ (1 + ρ) * β * ξ j * g := h
        _ = (1 + ρ) * (β * g) * ξ j := by ring
    have h3 : a j ^ 2 / (2 * ε) ≤ (A ^ 2 + B ^ 2) / ε := signSums_sq_div_le ha0 haAB hε
    have hZj := hZ j hjk
    have hpos : 0 ≤ Nmax / lam + (1 + ρ) * (β * g) * ξ j + (A ^ 2 + B ^ 2) / ε := by
      have h4 : 0 ≤ (1 + ρ) * (β * g) * ξ j := mul_nonneg hC hξj
      linarith
    exact max_le (by linarith) hpos
  -- summing over the stages `0, ..., k`
  have hsum1 : ∑ j ∈ range (k + 1), max (-Z j) 0
      ≤ ∑ j ∈ range (k + 1), (Nmax / lam + (1 + ρ) * (β * g) * ξ j + (A ^ 2 + B ^ 2) / ε) :=
    sum_le_sum hterm
  have hsum2 : ∑ j ∈ range (k + 1), (Nmax / lam + (1 + ρ) * (β * g) * ξ j + (A ^ 2 + B ^ 2) / ε)
      = ((k : ℝ) + 1) * (Nmax / lam) + (1 + ρ) * (β * g) * ∑ j ∈ range (k + 1), ξ j
        + ((k : ℝ) + 1) * ((A ^ 2 + B ^ 2) / ε) := by
    simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
    push_cast
    ring
  -- the energy before the last stage and the last stage
  have hξsum : ∑ j ∈ range (k + 1), ξ j ≤ Real.sqrt (K * X) + amax + t₀ := by
    rw [sum_range_succ]
    have h := signSums_sum_le_sqrt k K ξ X hkK hX
    linarith [hξk]
  have hK : (k : ℝ) + 1 ≤ K := by exact_mod_cast hkK
  have hfin : ∑ j ∈ range (k + 1), max (-Z j) 0
      ≤ K * (Nmax / lam) + (1 + ρ) * (β * g) * (Real.sqrt (K * X) + amax + t₀)
        + K * ((A ^ 2 + B ^ 2) / ε) := by
    have e1 : ((k : ℝ) + 1) * (Nmax / lam) ≤ K * (Nmax / lam) :=
      mul_le_mul_of_nonneg_right hK hNl
    have e2 : (1 + ρ) * (β * g) * ∑ j ∈ range (k + 1), ξ j
        ≤ (1 + ρ) * (β * g) * (Real.sqrt (K * X) + amax + t₀) :=
      mul_le_mul_of_nonneg_left hξsum hC
    have e3 : ((k : ℝ) + 1) * ((A ^ 2 + B ^ 2) / ε) ≤ K * ((A ^ 2 + B ^ 2) / ε) :=
      mul_le_mul_of_nonneg_right hK hD
    linarith [hsum1, hsum2, e1, e2, e3]
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left hfin hγa.le) (by ring)

end BcoDim.Count
