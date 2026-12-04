/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.Path
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.Ring.RingNF

/-! # The energy along a path, on reals

The energy lemma on reals, `EnergyPathSpec`. Step A telescopes the energy step over the
stages `0, ..., j`. Step B bounds the energy at each state `j ≤ k` by induction on the state, the sign sums and the
ledgers of the stages before entering through their hypotheses. Step C gives the bound on the partial sums of `Zex`
from Step A and the ledgers.
-/

public section

open Finset

namespace BcoDim.Count

/-- Step A: the energy step telescoped over the stages `0, ..., j - 1`. -/
private lemma energyPath_telescope (k : ℕ) (en gn Z : ℕ → ℝ) (γa G Emax spn : ℝ)
    (hstep : ∀ j < k, en j ≤ Emax * G → en (j + 1) + γa / 4 * gn j ≤ en j - γa * Z j + spn * G) :
    ∀ j ≤ k, (∀ i < j, en i ≤ Emax * G) →
      en j + γa / 4 * ∑ i ∈ range j, gn i ≤ en 0 - γa * ∑ i ∈ range j, Z i + j * spn * G := by
  intro j
  induction j with
  | zero => intro _ _; simp
  | succ j ih =>
    intro hjk hen
    have h1 := ih (by omega) (fun i hi => hen i (by omega))
    have h2 := hstep j (by omega) (hen j (by omega))
    rw [sum_range_succ, sum_range_succ]
    push_cast
    linarith

/-- The partial sums of `Z` on `0, ..., m - 1` split through `Z = Zex + Xs - Q` on the stages below `k`. -/
private lemma energyPath_sumZ (k : ℕ) (Z Zex Xs Q : ℕ → ℝ)
    (hZ : ∀ j < k, Z j = Zex j + Xs j - Q j) (m : ℕ) (hm : m ≤ k) :
    ∑ i ∈ range m, Z i = ∑ i ∈ range m, Zex i + ∑ i ∈ range m, Xs i - ∑ i ∈ range m, Q i := by
  have h : ∑ i ∈ range m, Z i = ∑ i ∈ range m, (Zex i + Xs i - Q i) :=
    Finset.sum_congr rfl fun i hi => hZ i (by have := Finset.mem_range.mp hi; omega)
  rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib]

theorem energy_path_le : EnergyPathSpec := by
  intro k en gn Z Zex Xs Q γa G Emax E0 spn cs mς bq hγ hG hspn hcs hmς hbq hen0 hen_nn hgn_nn hstep hZ hsign hX hQ
    hbud
  have hγ4 : 0 ≤ γa / 4 := div_nonneg hγ.le (by norm_num)
  have hkspn : 0 ≤ (k : ℝ) * spn := mul_nonneg (Nat.cast_nonneg k) hspn
  have hE0 : E0 * G ≤ Emax * G := mul_le_mul_of_nonneg_right (by linarith) hG.le
  have hS_nn : ∀ j, 0 ≤ γa / 4 * ∑ i ∈ range j, gn i :=
    fun j => mul_nonneg hγ4 (Finset.sum_nonneg fun i _ => hgn_nn i)
  -- Step B: the energy stays below `Emax * G` at every state up to `n ≤ k`, by induction on `n`
  have hmain : ∀ n, n ≤ k → ∀ i ≤ n, en i + γa / 4 * ∑ l ∈ range i, gn l ≤ Emax * G := by
    intro n
    induction n with
    | zero =>
      intro _ i hi
      obtain rfl : i = 0 := by omega
      rw [Finset.sum_range_zero, mul_zero, add_zero]
      exact le_trans hen0 hE0
    | succ n ih =>
      intro hn i hi
      rcases Nat.lt_or_ge i (n + 1) with hlt | hge
      · exact ih (by omega) i (by omega)
      · obtain rfl : i = n + 1 := by omega
        have hle : ∀ l < n + 1, en l ≤ Emax * G := by
          intro l hl
          have h1 := ih (by omega) l (by omega)
          linarith [hS_nn l]
        have hA := energyPath_telescope k en gn Z γa G Emax spn hstep (n + 1) hn hle
        have hsg := hsign n (by omega) (fun l hl => ih (by omega) l hl)
        have hxl := hX n (by omega)
        have hql := hQ n (by omega)
        have hZs := energyPath_sumZ k Z Zex Xs Q hZ (n + 1) hn
        have hmx : ∑ i ∈ range (n + 1), -Zex i ≤ ∑ i ∈ range (n + 1), max (-Zex i) 0 :=
          Finset.sum_le_sum fun i _ => le_max_left _ _
        rw [Finset.sum_neg_distrib] at hmx
        have hZex : -(γa * ∑ i ∈ range (n + 1), Zex i) ≤ cs * G := by
          have := mul_le_mul_of_nonneg_left hmx hγ.le
          linarith
        have hZγ : γa * ∑ i ∈ range (n + 1), Z i
            = γa * ∑ i ∈ range (n + 1), Zex i + γa * ∑ i ∈ range (n + 1), Xs i
              - γa * ∑ i ∈ range (n + 1), Q i := by
          rw [hZs]; ring
        have hkn : ((n + 1 : ℕ) : ℝ) * spn * G ≤ (k : ℝ) * spn * G :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hspn) hG.le
        have hbudG : (E0 + k * spn + cs + mς + bq) * G ≤ Emax * G :=
          mul_le_mul_of_nonneg_right hbud hG.le
        linarith
  have hEle : ∀ i ≤ k, en i ≤ Emax * G := fun i hi => by
    linarith [hmain i hi i le_rfl, hS_nn i]
  -- Step C: the two conclusions at the state `j ≤ k`
  intro j hj
  refine ⟨hmain j hj j le_rfl, ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · rw [Finset.sum_range_zero, mul_zero]
    have hE0G : 0 ≤ E0 * G := le_trans (hen_nn 0) hen0
    have h1 : 0 ≤ mς * G := mul_nonneg hmς hG.le
    have h2 : 0 ≤ bq * G := mul_nonneg hbq hG.le
    have h3 : 0 ≤ (k : ℝ) * spn * G := mul_nonneg hkspn hG.le
    linarith
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hA := energyPath_telescope k en gn Z γa G Emax spn hstep (j' + 1) hj
      (fun i hi => hEle i (by omega))
    have hkn : ((j' + 1 : ℕ) : ℝ) * spn * G ≤ (k : ℝ) * spn * G :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hspn) hG.le
    have hZs := energyPath_sumZ k Z Zex Xs Q hZ (j' + 1) hj
    have hZγ : γa * ∑ i ∈ range (j' + 1), Z i
        = γa * ∑ i ∈ range (j' + 1), Zex i + γa * ∑ i ∈ range (j' + 1), Xs i
          - γa * ∑ i ∈ range (j' + 1), Q i := by
      rw [hZs]; ring
    have hxl := hX j' (by omega)
    have hql := hQ j' (by omega)
    linarith [hen_nn (j' + 1), hS_nn (j' + 1)]

end BcoDim.Count
