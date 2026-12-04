/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.Path
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.Ring.RingNF

/-! # The potential along a path, on reals

The potential lemma (`PotPathSpec`): the potential at every state `j ≤ k` is at most its initial value plus the closing
budget. The stage inequality telescopes while the potential stays under `Pbar * D ^ 2` (`potPath_telescope`). The stage
sums are then bounded term by term against the sign sums, the weighted ledger, the ledger of the `q` term, the lead sum
and the ledger of the `u` term (`potPath_sum_le`). The closing bound follows by strong induction on the state.
-/

public section

open Finset

namespace BcoDim.Count

/-- Step A: while the potential stays under `Pbar * D ^ 2`, it is at most its initial value plus the stage sums. -/
private lemma potPath_telescope (k : ℕ) (po Aw aw ℓ Zex Xs Q Xu : ℕ → ℝ) (γa G D Pbar sps dr lam : ℝ)
    (hstep : ∀ j < k, po j ≤ Pbar * D ^ 2 →
      po (j + 1) ≤ po j + Aw j * (sps * G - γa * (Zex j + Xs j - Q j)) + aw j * (lam * ℓ j - Xu j + dr * G)) :
    ∀ j ≤ k, (∀ i < j, po i ≤ Pbar * D ^ 2) →
      po j ≤ po 0 + ∑ i ∈ range j,
        (Aw i * (sps * G - γa * (Zex i + Xs i - Q i)) + aw i * (lam * ℓ i - Xu i + dr * G)) := by
  intro j
  induction j with
  | zero => intro _ _; simp
  | succ j ih =>
    intro hjk hpo
    have h1 := ih (by omega) (fun i hi => hpo i (by omega))
    have h2 := hstep j (by omega) (hpo j (by omega))
    rw [Finset.sum_range_succ]
    linarith

/-- The `sps` term of the stage sums is at most `k` times its value at the full weight. -/
private lemma potPath_sum_sps (k j : ℕ) (hjk : j ≤ k) (Aw : ℕ → ℝ) (AK sps G : ℝ) (hAK : 0 ≤ AK)
    (hsps : 0 ≤ sps) (hG : 0 ≤ G) (hAw : ∀ i < j, Aw i ≤ AK) :
    ∑ i ∈ range j, Aw i * (sps * G) ≤ k * (AK * (sps * G)) := by
  have hc : 0 ≤ sps * G := mul_nonneg hsps hG
  have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
  calc ∑ i ∈ range j, Aw i * (sps * G)
      ≤ ∑ i ∈ range j, AK * (sps * G) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hAw i (Finset.mem_range.mp hi)) hc
    _ = j * (AK * (sps * G)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ k * (AK * (sps * G)) := mul_le_mul_of_nonneg_right hjk' (mul_nonneg hAK hc)

/-- The `Zex` term of the stage sums is bounded by the sign sum at `j`. -/
private lemma potPath_sum_zex (j : ℕ) (Aw Zex : ℕ → ℝ) (AK γa cs G : ℝ) (hγ : 0 < γa) (hAK : 0 ≤ AK)
    (hAw : ∀ i < j, 0 ≤ Aw i ∧ Aw i ≤ AK)
    (hsign : γa * ∑ i ∈ range j, max (-Zex i) 0 ≤ cs * G) :
    ∑ i ∈ range j, Aw i * (-(γa * Zex i)) ≤ AK * (cs * G) := by
  have hpt : ∀ i ∈ range j, Aw i * (-(γa * Zex i)) ≤ AK * (γa * max (-Zex i) 0) := by
    intro i hi
    obtain ⟨h0, h1⟩ := hAw i (Finset.mem_range.mp hi)
    have hm : -Zex i ≤ max (-Zex i) 0 := le_max_left _ _
    have hm0 : 0 ≤ max (-Zex i) 0 := le_max_right _ _
    have h2 : -(γa * Zex i) ≤ γa * max (-Zex i) 0 := by
      linarith [mul_le_mul_of_nonneg_left hm hγ.le]
    calc Aw i * (-(γa * Zex i)) ≤ Aw i * (γa * max (-Zex i) 0) :=
          mul_le_mul_of_nonneg_left h2 h0
      _ ≤ AK * (γa * max (-Zex i) 0) := mul_le_mul_of_nonneg_right h1 (mul_nonneg hγ.le hm0)
  calc ∑ i ∈ range j, Aw i * (-(γa * Zex i))
      ≤ ∑ i ∈ range j, AK * (γa * max (-Zex i) 0) := Finset.sum_le_sum hpt
    _ = AK * (γa * ∑ i ∈ range j, max (-Zex i) 0) := by rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ AK * (cs * G) := mul_le_mul_of_nonneg_left hsign hAK

/-- The `Xs` term of the stage sums is the weighted ledger at `j`. -/
private lemma potPath_sum_xs (j : ℕ) (Aw Xs : ℕ → ℝ) (AK γa mς G : ℝ)
    (hX : -(γa * ∑ i ∈ range j, Aw i * Xs i) ≤ AK * mς * G) :
    ∑ i ∈ range j, Aw i * (-(γa * Xs i)) ≤ AK * mς * G := by
  have e : ∑ i ∈ range j, Aw i * (-(γa * Xs i)) = -(γa * ∑ i ∈ range j, Aw i * Xs i) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  exact hX

/-- The `Q` term of the stage sums is bounded by the ledger of `Q` at `j`. -/
private lemma potPath_sum_q (j : ℕ) (Aw Q : ℕ → ℝ) (AK γa bq G : ℝ) (hγ : 0 < γa) (hAK : 0 ≤ AK)
    (hAw : ∀ i < j, Aw i ≤ AK) (hQ : ∀ i < j, 0 ≤ Q i)
    (hQs : γa * ∑ i ∈ range j, Q i ≤ bq * G) :
    ∑ i ∈ range j, Aw i * (γa * Q i) ≤ AK * (bq * G) := by
  calc ∑ i ∈ range j, Aw i * (γa * Q i)
      ≤ ∑ i ∈ range j, AK * (γa * Q i) :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_right (hAw i (Finset.mem_range.mp hi))
            (mul_nonneg hγ.le (hQ i (Finset.mem_range.mp hi)))
    _ = AK * (γa * ∑ i ∈ range j, Q i) := by rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ AK * (bq * G) := mul_le_mul_of_nonneg_left hQs hAK

/-- The lead term of the stage sums is bounded by the lead sum at `j`. -/
private lemma potPath_sum_lead (j : ℕ) (aw ℓ : ℕ → ℝ) (aK lam Lt : ℝ) (hlam : 0 < lam) (haK : 0 ≤ aK)
    (haw : ∀ i < j, aw i ≤ aK) (hℓ : ∀ i < j, 0 ≤ ℓ i)
    (hL : lam * ∑ i ∈ range j, ℓ i ≤ Lt) :
    ∑ i ∈ range j, aw i * (lam * ℓ i) ≤ aK * Lt := by
  calc ∑ i ∈ range j, aw i * (lam * ℓ i)
      ≤ ∑ i ∈ range j, aK * (lam * ℓ i) :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_right (haw i (Finset.mem_range.mp hi))
            (mul_nonneg hlam.le (hℓ i (Finset.mem_range.mp hi)))
    _ = aK * (lam * ∑ i ∈ range j, ℓ i) := by rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ aK * Lt := mul_le_mul_of_nonneg_left hL haK

/-- The `Xu` term of the stage sums is bounded by the ledger of the `u` term at `j`, with `Σ aw ≤ AK`. -/
private lemma potPath_sum_xu (j : ℕ) (aw Xu : ℕ → ℝ) (AK bu G μ D : ℝ) (hG : 0 < G) (hbu : 0 ≤ bu)
    (hawS : ∑ i ∈ range j, aw i ≤ AK)
    (hY : -∑ i ∈ range j, aw i * Xu i ≤ (∑ i ∈ range j, aw i) * bu * G + μ * D ^ 2) :
    ∑ i ∈ range j, aw i * (-Xu i) ≤ AK * bu * G + μ * D ^ 2 := by
  have e : ∑ i ∈ range j, aw i * (-Xu i) = -∑ i ∈ range j, aw i * Xu i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h1 : (∑ i ∈ range j, aw i) * bu * G ≤ AK * bu * G :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hawS hbu) hG.le
  rw [e]
  linarith

/-- The `dr` term of the stage sums is bounded by `AK * (dr * G)`, from `Σ aw ≤ AK`. -/
private lemma potPath_sum_dr (j : ℕ) (aw : ℕ → ℝ) (AK dr G : ℝ) (hdr : 0 ≤ dr) (hG : 0 ≤ G)
    (hawS : ∑ i ∈ range j, aw i ≤ AK) :
    ∑ i ∈ range j, aw i * (dr * G) ≤ AK * (dr * G) := by
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hawS (mul_nonneg hdr hG)

/-- Step B: the stage sums up to the state `j ≤ k` are bounded by the closing budget. -/
private lemma potPath_sum_le (k j : ℕ) (hjk : j ≤ k) (Aw aw ℓ Zex Xs Q Xu : ℕ → ℝ)
    (γa G D sps dr cs mς bq bu μ Lt AK aK lam : ℝ)
    (hγ : 0 < γa) (hG : 0 < G) (hlam : 0 < lam) (hAK : 0 ≤ AK) (haK : 0 ≤ aK)
    (hsps : 0 ≤ sps) (hdr : 0 ≤ dr) (hbu : 0 ≤ bu)
    (hAw : ∀ i < j, 0 ≤ Aw i ∧ Aw i ≤ AK) (haw : ∀ i < j, 0 ≤ aw i ∧ aw i ≤ aK)
    (hawS : ∑ i ∈ range j, aw i ≤ AK)
    (hℓ : ∀ i < j, 0 ≤ ℓ i) (hQ : ∀ i < j, 0 ≤ Q i)
    (hsign : γa * ∑ i ∈ range j, max (-Zex i) 0 ≤ cs * G)
    (hX : -(γa * ∑ i ∈ range j, Aw i * Xs i) ≤ AK * mς * G)
    (hQs : γa * ∑ i ∈ range j, Q i ≤ bq * G)
    (hY : -∑ i ∈ range j, aw i * Xu i ≤ (∑ i ∈ range j, aw i) * bu * G + μ * D ^ 2)
    (hL : lam * ∑ i ∈ range j, ℓ i ≤ Lt) :
    ∑ i ∈ range j, (Aw i * (sps * G - γa * (Zex i + Xs i - Q i)) + aw i * (lam * ℓ i - Xu i + dr * G))
      ≤ AK * (k * sps + cs + mς + bq + dr + bu) * G + aK * Lt + μ * D ^ 2 := by
  have hsplit : ∑ i ∈ range j, (Aw i * (sps * G - γa * (Zex i + Xs i - Q i))
        + aw i * (lam * ℓ i - Xu i + dr * G))
      = ∑ i ∈ range j, Aw i * (sps * G) + ∑ i ∈ range j, Aw i * (-(γa * Zex i))
        + ∑ i ∈ range j, Aw i * (-(γa * Xs i)) + ∑ i ∈ range j, Aw i * (γa * Q i)
        + ∑ i ∈ range j, aw i * (lam * ℓ i) + ∑ i ∈ range j, aw i * (-Xu i)
        + ∑ i ∈ range j, aw i * (dr * G) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit]
  have h1 := potPath_sum_sps k j hjk Aw AK sps G hAK hsps hG.le (fun i hi => (hAw i hi).2)
  have h2 := potPath_sum_zex j Aw Zex AK γa cs G hγ hAK hAw hsign
  have h3 := potPath_sum_xs j Aw Xs AK γa mς G hX
  have h4 := potPath_sum_q j Aw Q AK γa bq G hγ hAK (fun i hi => (hAw i hi).2) hQ hQs
  have h5 := potPath_sum_lead j aw ℓ aK lam Lt hlam haK (fun i hi => (haw i hi).2) hℓ hL
  have h6 := potPath_sum_xu j aw Xu AK bu G μ D hG hbu hawS hY
  have h7 := potPath_sum_dr j aw AK dr G hdr hG.le hawS
  linarith

/-- The potential lemma on reals (`PotPathSpec`): the potential at every state `j ≤ k` is at most its initial value plus
the closing budget. -/
theorem pot_path_le : PotPathSpec := by
  intro k po Aw aw ℓ Zex Xs Q Xu γa G D Pbar sps dr cs mς bq bu μ Lt AK aK lam hγ hG hlam hAK haK
    hsps hdr hcs hmς hbq hbu hμ hLt hAw haw hawS hℓ hQ hstep hsign hX hQs hY hL hclose
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hR : 0 ≤ AK * (k * sps + cs + mς + bq + dr + bu) * G + aK * Lt + μ * D ^ 2 := by
    have hsum : 0 ≤ (k : ℝ) * sps + cs + mς + bq + dr + bu := by
      linarith [mul_nonneg hk0 hsps]
    linarith [mul_nonneg (mul_nonneg hAK hsum) hG.le, mul_nonneg haK hLt, mul_nonneg hμ (sq_nonneg D)]
  have hC : ∀ j, j ≤ k →
      po j ≤ po 0 + AK * (k * sps + cs + mς + bq + dr + bu) * G + aK * Lt + μ * D ^ 2 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hjk
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        linarith
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have hpo : ∀ i < j' + 1, po i ≤ Pbar * D ^ 2 := fun i hi => by
          have := ih i hi (by omega)
          linarith
        have hA := potPath_telescope k po Aw aw ℓ Zex Xs Q Xu γa G D Pbar sps dr lam hstep (j' + 1) hjk hpo
        have hS := potPath_sum_le k (j' + 1) hjk Aw aw ℓ Zex Xs Q Xu γa G D sps dr cs mς bq bu μ Lt AK aK lam
          hγ hG hlam hAK haK hsps hdr hbu
          (fun i hi => hAw i (by omega)) (fun i hi => haw i (by omega)) (hawS j' (by omega))
          (fun i hi => hℓ i (by omega)) (fun i hi => hQ i (by omega))
          (hsign j' (by omega)) (hX j' (by omega)) (hQs j' (by omega)) (hY j' (by omega))
          (hL j' (by omega))
        linarith
  exact hC

end BcoDim.Count
