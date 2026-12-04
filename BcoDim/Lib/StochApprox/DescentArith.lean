/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.SpecDescent
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Positivity.Finset

/-!
# Arithmetic of Theorem F.5 of the paper on reals: proofs

Proves `DescentRateSpec` (claims (C1) and (C2) from the per-round bounds in expectation and the distances of the
starts) and `DescentItemsSpec` (items 1 to 4 of Theorem F.5 of the paper on reals), the statements of
`BcoDim.Lib.StochApprox.SpecDescent`. Throughout, `K = Δ / (72 S²)` and `η² = 8 λ Δ`.
-/

public section

namespace BcoDim.Lib

private lemma geo_half (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ k = 1 - (1 / 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
    ring

private lemma geo_half_le (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ k ≤ 1 := by
  rw [geo_half]
  have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
  linarith

private lemma two_le_pow_of_one_le (k : ℕ) (hk : 1 ≤ k) : (2 : ℝ) ≤ 2 ^ k :=
  calc (2 : ℝ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk

private lemma noise_bound (σ2 L lam p K T : ℝ) (hσ : 0 ≤ σ2) (hL : 0 ≤ L) (hlam : 0 < lam)
    (hp : 2 ≤ p) (hn : σ2 * L ≤ lam * K * T / 4) :
    0 ≤ σ2 / (lam * (p - 1)) * L ∧ σ2 / (lam * (p - 1)) * L * (p - 1) ≤ K * T / 4 ∧
      p * (σ2 / (lam * (p - 1)) * L) ≤ K * T / 2 := by
  have hp1 : 0 < p - 1 := by linarith
  have hX : lam * (p - 1) ≠ 0 := (mul_pos hlam hp1).ne'
  have hN0 : 0 ≤ σ2 / (lam * (p - 1)) * L :=
    mul_nonneg (div_nonneg hσ (mul_pos hlam hp1).le) hL
  have hNe : σ2 / (lam * (p - 1)) * L * (lam * (p - 1)) = σ2 * L := by
    rw [show σ2 / (lam * (p - 1)) * L * (lam * (p - 1))
        = σ2 / (lam * (p - 1)) * (lam * (p - 1)) * L by ring, div_mul_cancel₀ _ hX]
  have hA : σ2 / (lam * (p - 1)) * L * (p - 1) ≤ K * T / 4 := by
    have h1 : lam * (σ2 / (lam * (p - 1)) * L * (p - 1)) ≤ lam * (K * T / 4) := by
      have e : lam * (σ2 / (lam * (p - 1)) * L * (p - 1))
          = σ2 / (lam * (p - 1)) * L * (lam * (p - 1)) := by ring
      rw [e, hNe]
      linarith
    exact le_of_mul_le_mul_left h1 hlam
  refine ⟨hN0, hA, ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.2 hp) hN0]

/-- Claim (C1) at `t = 1`: `2 E e_1 ≤ K`. -/
private lemma step_one (p T Er DS β lam K s N : ℝ) (hp : p = 2) (hT : 2560 ≤ T) (hlam : 0 < lam)
    (hlamβ : lam ≤ β) (hβT : 2896 * s ^ 2 * β ≤ T * lam) (hK : 0 ≤ K)
    (hDS : lam * DS ≤ 144 * s ^ 2 * K) (hround : T * Er ≤ (2 * β + 3 * (lam * (p - 1))) * DS + N)
    (hNp : p * N ≤ K * T / 2) : p * Er ≤ K := by
  subst hp
  have hβ0 : 0 ≤ β := by linarith
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  have hA0 : 0 ≤ 2 * β + 3 * (lam * (2 - 1)) := by nlinarith
  have hA8 : 576 * s ^ 2 * (2 * β + 3 * (lam * (2 - 1))) ≤ lam * T := by
    nlinarith [mul_nonneg hs2 (sub_nonneg.2 hlamβ), mul_nonneg hs2 hβ0]
  have h1 : lam * (T * Er) ≤ lam * ((2 * β + 3 * (lam * (2 - 1))) * DS + N) :=
    mul_le_mul_of_nonneg_left hround hlam.le
  have h2 : (2 * β + 3 * (lam * (2 - 1))) * (lam * DS)
      ≤ (2 * β + 3 * (lam * (2 - 1))) * (144 * s ^ 2 * K) :=
    mul_le_mul_of_nonneg_left hDS hA0
  have h3 : lam * (2 * N) ≤ lam * (K * T / 2) := mul_le_mul_of_nonneg_left hNp hlam.le
  have h4 : 576 * s ^ 2 * (2 * β + 3 * (lam * (2 - 1))) * K ≤ lam * T * K :=
    mul_le_mul_of_nonneg_right hA8 hK
  have key : lam * T * (2 * Er) ≤ lam * T * K := by
    nlinarith [h1, h2, h3, h4]
  exact le_of_mul_le_mul_left key (mul_pos hlam (by linarith))

/-- Claim (C1) at `t ≥ 2`, from the bound at `t - 1` (`q = 2^(t-1)`, `p = 2 q`). -/
private lemma step_two (p q T Er Er' DS β lam K s N : ℝ) (hp : p = 2 * q) (hq : 2 ≤ q) (hT : 2560 ≤ T)
    (hlam : 0 < lam) (hlamβ : lam ≤ β) (hs : 1 ≤ s) (hβT : 2896 * s ^ 2 * β ≤ T * lam) (hK : 0 ≤ K)
    (hround : T * Er ≤ (2 * β + 3 * (lam * (p - 1))) * DS + N)
    (hDS : DS * (lam * (q - 1)) ≤ 2 * Er') (hC : q * Er' ≤ K) (hNp : p * N ≤ K * T / 2) :
    p * Er ≤ K := by
  subst hp
  have hβ0 : 0 ≤ β := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hM : 0 < lam * (q - 1) := mul_pos hlam hq1
  have hT0 : 0 < T := by linarith
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  have h2896 : 2896 * β ≤ T * lam := by nlinarith [mul_le_mul_of_nonneg_right hs2 hβ0]
  have h8 : 8 * (2 * β + 3 * (lam * (2 * q - 1))) ≤ T * (lam * (q - 1)) := by
    nlinarith [mul_le_mul_of_nonneg_right h2896 hq1.le,
      mul_le_mul_of_nonneg_right hT (mul_pos hlam hq1).le,
      mul_nonneg hβ0 (sub_nonneg.2 hq), mul_nonneg hlam.le (sub_nonneg.2 hq)]
  have hA0 : 0 ≤ 2 * β + 3 * (lam * (2 * q - 1)) := by nlinarith
  have hW : 0 ≤ 2 * q := by linarith
  have c1 : (lam * (q - 1)) * (2 * q) * (T * Er)
      ≤ (lam * (q - 1)) * (2 * q) * ((2 * β + 3 * (lam * (2 * q - 1))) * DS + N) :=
    mul_le_mul_of_nonneg_left hround (mul_nonneg hM.le hW)
  have hDS' : lam * (q - 1) * DS ≤ 2 * Er' := by linarith [hDS]
  have c2 : (2 * q * (2 * β + 3 * (lam * (2 * q - 1)))) * (lam * (q - 1) * DS)
      ≤ (2 * q * (2 * β + 3 * (lam * (2 * q - 1)))) * (2 * Er') :=
    mul_le_mul_of_nonneg_left hDS' (mul_nonneg hW hA0)
  have c3 : (4 * (2 * β + 3 * (lam * (2 * q - 1)))) * (q * Er')
      ≤ (4 * (2 * β + 3 * (lam * (2 * q - 1)))) * K :=
    mul_le_mul_of_nonneg_left hC (by linarith)
  have c4 : (lam * (q - 1)) * (2 * q * N) ≤ (lam * (q - 1)) * (K * T / 2) :=
    mul_le_mul_of_nonneg_left hNp hM.le
  have c5 : 4 * (2 * β + 3 * (lam * (2 * q - 1))) * K ≤ T * (lam * (q - 1)) / 2 * K :=
    mul_le_mul_of_nonneg_right (by linarith) hK
  have fin : (T * (lam * (q - 1))) * (2 * q * Er) ≤ (T * (lam * (q - 1))) * K := by
    nlinarith [c1, c2, c3, c4, c5]
  exact le_of_mul_le_mul_left fin (mul_pos hT0 hM)

/-- Claim (C2): `(β + Λ_S) E e_{S+1} ≤ (9/8) λ K`, from (C1) at `S` and the distance of the last start. -/
private lemma final_rate (p q T Er DS Ers β lam K N : ℝ) (hp : p = 2 * q) (hq : 2 ≤ q) (hT : 2560 ≤ T)
    (hlam : 0 < lam) (hlamβ : lam ≤ β) (hβq : β ≤ lam * q) (hK : 0 ≤ K)
    (hround : T * Er ≤ (2 * β + 3 * (lam * (p - 1))) * DS + N)
    (hDS : DS * (lam * (q - 1)) ≤ 2 * Ers) (hC : q * Ers ≤ K) (hN0 : 0 ≤ N)
    (hNA : N * (p - 1) ≤ K * T / 4) :
    (β + lam * (p - 1)) * Er ≤ 9 / 8 * lam * K := by
  subst hp
  have hβ0 : 0 ≤ β := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hM : 0 < lam * (q - 1) := mul_pos hlam hq1
  have hW : 0 < lam * (q - 1) * q := mul_pos hM (by linarith)
  have hT0 : 0 < T := by linarith
  have hc0 : 0 ≤ β + lam * (2 * q - 1) := by nlinarith
  have hA0 : 0 ≤ 2 * β + 3 * (lam * (2 * q - 1)) := by nlinarith
  have hc3 : β + lam * (2 * q - 1) ≤ 3 * lam * q := by nlinarith
  have hA8 : 2 * β + 3 * (lam * (2 * q - 1)) ≤ 8 * lam * q := by nlinarith
  have hcA0 : 0 ≤ (β + lam * (2 * q - 1)) * (2 * β + 3 * (lam * (2 * q - 1))) :=
    mul_nonneg hc0 hA0
  have hcA : (β + lam * (2 * q - 1)) * (2 * β + 3 * (lam * (2 * q - 1)))
      ≤ 3 * lam * q * (8 * lam * q) :=
    mul_le_mul hc3 hA8 hA0 (by positivity)
  have h384 : 384 * q ≤ 5 * T * (q - 1) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hT) hq1.le]
  have hbig : 16 * ((β + lam * (2 * q - 1)) * (2 * β + 3 * (lam * (2 * q - 1))))
      ≤ 5 * lam ^ 2 * T * ((q - 1) * q) := by
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg lam) hq0) (sub_nonneg.2 h384)]
  have hc2 : β + lam * (2 * q - 1) ≤ 2 * (lam * (2 * q - 1)) := by
    nlinarith [mul_nonneg hlam.le (sub_nonneg.2 hq)]
  have hcN : (β + lam * (2 * q - 1)) * N ≤ lam * K * T / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hc2 hN0, mul_le_mul_of_nonneg_left hNA hlam.le]
  have hWD : lam * (q - 1) * q * DS ≤ 2 * K := by
    have h1 : q * (lam * (q - 1) * DS) ≤ q * (2 * Ers) :=
      mul_le_mul_of_nonneg_left (by linarith [hDS]) hq0
    nlinarith [h1, hC]
  have c1 : (β + lam * (2 * q - 1)) * (lam * (q - 1) * q) * (T * Er)
      ≤ (β + lam * (2 * q - 1)) * (lam * (q - 1) * q)
        * ((2 * β + 3 * (lam * (2 * q - 1))) * DS + N) :=
    mul_le_mul_of_nonneg_left hround (mul_nonneg hc0 hW.le)
  have c2 : (β + lam * (2 * q - 1)) * (2 * β + 3 * (lam * (2 * q - 1))) * (lam * (q - 1) * q * DS)
      ≤ (β + lam * (2 * q - 1)) * (2 * β + 3 * (lam * (2 * q - 1))) * (2 * K) :=
    mul_le_mul_of_nonneg_left hWD hcA0
  have c3 : (β + lam * (2 * q - 1)) * N * (lam * (q - 1) * q)
      ≤ lam * K * T / 2 * (lam * (q - 1) * q) :=
    mul_le_mul_of_nonneg_right hcN hW.le
  have c4 : 16 * ((β + lam * (2 * q - 1)) * (2 * β + 3 * (lam * (2 * q - 1)))) * K
      ≤ 5 * lam ^ 2 * T * ((q - 1) * q) * K :=
    mul_le_mul_of_nonneg_right hbig hK
  have fin : (T * (lam * (q - 1) * q)) * ((β + lam * (2 * q - 1)) * Er)
      ≤ (T * (lam * (q - 1) * q)) * (9 / 8 * lam * K) := by
    nlinarith [c1, c2, c3, c4]
  exact le_of_mul_le_mul_left fin (mul_pos hT0 hW)

theorem descent_rate_of_rounds : DescentRateSpec := by
  intro η Δ lam β σ2 S Tst Er DS hη hΔ hlam hlamβ hβS hS1 hσ hT hround hDS1 hDS
  set T : ℝ := (Tst : ℝ) with hTdef
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg Tst
  have hL0 : 0 ≤ Real.log (1 + T) := Real.log_nonneg (by linarith)
  set L : ℝ := Real.log (1 + T) with hLdef
  have hs1 : (1 : ℝ) ≤ S := by exact_mod_cast hS1
  have hSpos : (0 : ℝ) < S := by linarith
  have hSne : (S : ℝ) ≠ 0 := hSpos.ne'
  have hη2pos : 0 < η ^ 2 := pow_pos hη 2
  have hlam0 : 0 < lam := by rw [hlam]; exact div_pos hη2pos (by linarith)
  have hη2 : η ^ 2 = 8 * lam * Δ := by rw [hlam]; field_simp
  have hη2ne : η ^ 2 ≠ 0 := hη2pos.ne'
  have hβ0 : 0 ≤ β := by linarith
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = Δ / (72 * (S : ℝ) ^ 2) := ⟨_, rfl⟩
  have hS2 : 1 ≤ (S : ℝ) ^ 2 := by nlinarith
  have hK0 : 0 ≤ K := by rw [hKdef]; exact div_nonneg hΔ.le (by positivity)
  have hΔK : Δ = 72 * (S : ℝ) ^ 2 * K := by rw [hKdef]; field_simp
  have hΔK72 : 72 * K ≤ Δ := by
    rw [hΔK]
    nlinarith [mul_nonneg hK0 (sub_nonneg.2 hS2)]
  -- the horizon condition in product form
  have hX0 : 0 ≤ 2304 * (S : ℝ) ^ 2 * (σ2 / η ^ 2) * L :=
    mul_nonneg (mul_nonneg (by positivity) (div_nonneg hσ hη2pos.le)) hL0
  have hY0 : 0 ≤ 23168 * (S : ℝ) ^ 2 * (β * Δ / η ^ 2) :=
    mul_nonneg (by positivity) (div_nonneg (mul_nonneg hβ0 hΔ.le) hη2pos.le)
  have hT2560 : 2560 ≤ T := by linarith
  have hXle : 2304 * (S : ℝ) ^ 2 * (σ2 / η ^ 2) * L ≤ T := by linarith
  have e1 : σ2 / η ^ 2 * η ^ 2 = σ2 := div_mul_cancel₀ _ hη2ne
  have e2 : 2304 * (S : ℝ) ^ 2 * (σ2 / η ^ 2) * L * η ^ 2 = 2304 * (S : ℝ) ^ 2 * (σ2 * L) := by
    linear_combination (2304 * (S : ℝ) ^ 2 * L) * e1
  have hX2 : 2304 * (S : ℝ) ^ 2 * (σ2 * L) ≤ T * η ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hXle hη2pos.le
    rw [e2] at h
    exact h
  rw [hη2] at hX2
  have hnoiseK : σ2 * L ≤ lam * K * T / 4 := by
    have h1 : (S : ℝ) ^ 2 * (4 * (σ2 * L)) ≤ (S : ℝ) ^ 2 * (lam * K * T) := by
      rw [hΔK] at hX2
      nlinarith [hX2]
    have h2 := le_of_mul_le_mul_left h1 (pow_pos hSpos 2)
    linarith
  have hβT : 2896 * (S : ℝ) ^ 2 * β ≤ T * lam := by
    have e3 : 23168 * (S : ℝ) ^ 2 * (β * Δ / η ^ 2) * η ^ 2 = 23168 * (S : ℝ) ^ 2 * (β * Δ) := by
      linear_combination (23168 * (S : ℝ) ^ 2) * (div_mul_cancel₀ (β * Δ) hη2ne)
    have hY : 23168 * (S : ℝ) ^ 2 * (β * Δ) ≤ T * η ^ 2 := by
      have h := mul_le_mul_of_nonneg_right
        (show 23168 * (S : ℝ) ^ 2 * (β * Δ / η ^ 2) ≤ T by linarith) hη2pos.le
      rw [e3] at h
      exact h
    rw [hη2] at hY
    have h4 : (2896 * (S : ℝ) ^ 2 * β) * Δ ≤ (T * lam) * Δ := by nlinarith [hY]
    exact le_of_mul_le_mul_right h4 hΔ
  have hβq : β ≤ lam * 2 ^ S := by
    have h := (div_le_iff₀ hlam0).1 hβS
    linarith
  -- claim (C1) by induction on t
  have hC1 : ∀ t : ℕ, 1 ≤ t → t ≤ S → (2 : ℝ) ^ t * Er t ≤ K := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      have hr := hround 1 (Finset.mem_Icc.2 ⟨le_refl 1, by omega⟩)
      have hDS1' : lam * DS 1 ≤ 144 * (S : ℝ) ^ 2 * K := by
        have h := (le_div_iff₀ hlam0).1 hDS1
        rw [hΔK] at h
        linarith
      obtain ⟨_, _, hNp⟩ := noise_bound σ2 L lam ((2 : ℝ) ^ 1) K T hσ hL0 hlam0 (by norm_num) hnoiseK
      exact step_one ((2 : ℝ) ^ 1) T (Er 1) (DS 1) β lam K (S : ℝ) _ (by norm_num) hT2560 hlam0 hlamβ
        hβT hK0 hDS1' hr hNp
    | succ k hk ih =>
      intro hkS
      have ihk : (2 : ℝ) ^ k * Er k ≤ K := ih (by omega)
      have hq : (2 : ℝ) ≤ 2 ^ k := two_le_pow_of_one_le k hk
      have hr := hround (k + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      have hd := hDS (k + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      simp only [Nat.add_sub_cancel] at hd
      have hd' : DS (k + 1) * (lam * ((2 : ℝ) ^ k - 1)) ≤ 2 * Er k :=
        (le_div_iff₀ (mul_pos hlam0 (by linarith))).1 hd
      have hq2 : (2 : ℝ) ≤ 2 ^ (k + 1) := two_le_pow_of_one_le (k + 1) (by omega)
      obtain ⟨_, _, hNp⟩ := noise_bound σ2 L lam ((2 : ℝ) ^ (k + 1)) K T hσ hL0 hlam0 hq2 hnoiseK
      have hp : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
      exact step_two ((2 : ℝ) ^ (k + 1)) ((2 : ℝ) ^ k) T (Er (k + 1)) (Er k) (DS (k + 1)) β lam K
        (S : ℝ) _ hp hq hT2560 hlam0 hlamβ hs1 hβT hK0 hr hd' ihk hNp
  refine ⟨?_, ?_⟩
  · intro t ht
    rw [Finset.mem_Icc] at ht
    have hC := hC1 t ht.1 ht.2
    have hconv : η ^ 2 / (576 * (S : ℝ) ^ 2) = lam * K := by
      rw [hη2, hKdef]
      ring
    rw [hconv]
    calc lam * 2 ^ t * Er t = lam * (2 ^ t * Er t) := by ring
      _ ≤ lam * K := mul_le_mul_of_nonneg_left hC hlam0.le
  · have hd := hDS (S + 1) (Finset.mem_Icc.2 ⟨by omega, le_refl _⟩)
    simp only [Nat.add_sub_cancel] at hd
    have hd' : DS (S + 1) * (lam * ((2 : ℝ) ^ S - 1)) ≤ 2 * Er S :=
      (le_div_iff₀ (mul_pos hlam0 (by linarith [two_le_pow_of_one_le S (by omega)]))).1 hd
    have hC1S : (2 : ℝ) ^ S * Er S ≤ K := hC1 S (by omega) le_rfl
    have hr := hround (S + 1) (Finset.mem_Icc.2 ⟨by omega, le_refl _⟩)
    have hq2 : (2 : ℝ) ≤ 2 ^ (S + 1) := two_le_pow_of_one_le (S + 1) (by omega)
    obtain ⟨hN0, hNA, _⟩ := noise_bound σ2 L lam ((2 : ℝ) ^ (S + 1)) K T hσ hL0 hlam0 hq2 hnoiseK
    have hp : (2 : ℝ) ^ (S + 1) = 2 * 2 ^ S := by ring
    have hfin := final_rate ((2 : ℝ) ^ (S + 1)) ((2 : ℝ) ^ S) T (Er (S + 1)) (DS (S + 1)) (Er S) β lam K
      _ hp (two_le_pow_of_one_le S (by omega)) hT2560 hlam0 hlamβ hβq hK0 hr hd' hC1S hN0 hNA
    rw [hη2]
    nlinarith [mul_le_mul_of_nonneg_left hΔK72 hlam0.le]

private lemma half_pow_mul (t : ℕ) : (1 / 2 : ℝ) ^ t * 2 ^ t = 1 := by
  rw [← mul_pow]; norm_num

private lemma sqrt_le_of_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y ^ 2) : Real.sqrt x ≤ y :=
  (Real.sqrt_le_left hy).2 h

private lemma sum_Icc_const (n : ℕ) (c : ℝ) : ∑ _t ∈ Finset.Icc 1 n, c = n * c := by
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

/-- The square-root bound of claim (C1) summands: `√(2e/(λ(p-1))) ≤ η/(12 S λ) · u` when `u p = 1` and `e ≤ u K`. -/
private lemma sqrt_term_bound (η S lam K e u p : ℝ) (hη : 0 < η) (hS : 0 < S) (hlam : 0 < lam) (hK : 0 ≤ K)
    (hp : 2 ≤ p) (hu : u * p = 1) (hu0 : 0 ≤ u) (he : e ≤ u * K) (hη2K : η ^ 2 = 576 * lam * S ^ 2 * K) :
    Real.sqrt (2 * e / (lam * (p - 1))) ≤ η / (12 * S * lam) * u := by
  have hlamp : 0 < lam * (p - 1) := mul_pos hlam (by linarith)
  have hy0 : 0 ≤ η / (12 * S * lam) * u :=
    mul_nonneg (div_nonneg hη.le (mul_nonneg (mul_nonneg (by norm_num) hS.le) hlam.le)) hu0
  have hy2 : (η / (12 * S * lam) * u) ^ 2 = 4 * K * u ^ 2 / lam := by
    rw [show (η / (12 * S * lam) * u) ^ 2 = η ^ 2 * u ^ 2 / (144 * S ^ 2 * lam ^ 2) by ring, hη2K,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hS.ne'))
        (pow_ne_zero 2 hlam.ne')) hlam.ne']
    ring
  have hu2 : u ≤ 1 / 2 := by linarith [mul_le_mul_of_nonneg_left hp hu0]
  have key : 2 * e / (lam * (p - 1)) ≤ 4 * K * u ^ 2 / lam := by
    rw [div_le_div_iff₀ hlamp hlam]
    have hup : u ^ 2 * p * (4 * K * lam) = u * (4 * K * lam) := by
      linear_combination (u * (4 * K * lam)) * hu
    have hb : 0 ≤ u * K * lam * (1 - 2 * u) :=
      mul_nonneg (mul_nonneg (mul_nonneg hu0 hK) hlam.le) (by linarith)
    have ha := mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ 2 * lam)
    linarith [ha, hb, hup]
  exact sqrt_le_of_sq hy0 (by rw [hy2]; exact key)

/-- The distance part of claim (C1) at `t ≥ 2` (`q = 2^(t-1)`, `2^t = 2q`), in the normalized variables `β = ρ λ`. -/
private lemma term_two (ρ lam Δ K q DS Er0 : ℝ) (hq : 2 ≤ q) (hρ0 : 0 ≤ ρ) (hΔ : 0 < Δ)
    (hK72 : 72 * K ≤ Δ) (hd : DS * (lam * (q - 1)) ≤ 2 * Er0) (hC : q * Er0 ≤ K) :
    2 * q * ((2 * (ρ * lam) + 3 * (lam * (2 * q - 1))) * DS) ≤ (8 * ρ + 12) * Δ := by
  have hq0 : 0 ≤ q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have h0 : 0 ≤ 2 * ρ + 3 * (2 * q - 1) := by nlinarith
  have hW : DS * (lam * (q - 1)) * q ≤ 2 * K := by
    nlinarith [mul_le_mul_of_nonneg_left hd hq0]
  have hP1 : (2 * (ρ * lam) + 3 * (lam * (2 * q - 1))) * DS * ((q - 1) * q)
      ≤ 2 * (2 * ρ + 3 * (2 * q - 1)) * K := by
    nlinarith [mul_le_mul_of_nonneg_left hW h0]
  have hP2 : 4 * (2 * ρ + 3 * (2 * q - 1)) * K ≤ (8 * ρ + 12) * Δ * (q - 1) := by
    nlinarith [mul_le_mul_of_nonneg_left hK72 h0, mul_nonneg (mul_nonneg hρ0 hΔ.le) (sub_nonneg.2 hq),
      mul_nonneg hΔ.le (sub_nonneg.2 hq), mul_nonneg hρ0 hΔ.le]
  have hP3 : (2 * q * ((2 * (ρ * lam) + 3 * (lam * (2 * q - 1))) * DS)) * (q - 1)
      ≤ ((8 * ρ + 12) * Δ) * (q - 1) := by
    nlinarith [hP1, hP2]
  exact le_of_mul_le_mul_right hP3 hq1

theorem descent_items_of_rate : DescentItemsSpec := by
  intro η Δ lam β σ2 S Tst Er DS hη hΔ hlam hlamβ hβS hS1 hσ hT hDS1 hDS hC1 hC2
  set T : ℝ := (Tst : ℝ) with hTdef
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg Tst
  have hL0 : 0 ≤ Real.log (1 + T) := Real.log_nonneg (by linarith)
  set L : ℝ := Real.log (1 + T) with hLdef
  have hs1 : (1 : ℝ) ≤ S := by exact_mod_cast hS1
  have hSpos : (0 : ℝ) < S := by linarith
  have hSne : (S : ℝ) ≠ 0 := hSpos.ne'
  have hη2pos : 0 < η ^ 2 := pow_pos hη 2
  have hlam0 : 0 < lam := by rw [hlam]; exact div_pos hη2pos (by linarith)
  have hlamne : lam ≠ 0 := hlam0.ne'
  have hηne : η ≠ 0 := hη.ne'
  have hΔne : Δ ≠ 0 := hΔ.ne'
  have hη2 : η ^ 2 = 8 * lam * Δ := by rw [hlam]; field_simp
  have hη2ne : η ^ 2 ≠ 0 := hη2pos.ne'
  obtain ⟨ρ, rfl⟩ : ∃ ρ, β = ρ * lam := ⟨β / lam, (div_mul_cancel₀ β hlamne).symm⟩
  have hρ0 : 0 ≤ ρ := by nlinarith
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = Δ / (72 * (S : ℝ) ^ 2) := ⟨_, rfl⟩
  have hS2 : 1 ≤ (S : ℝ) ^ 2 := by nlinarith
  have hK0 : 0 ≤ K := by rw [hKdef]; exact div_nonneg hΔ.le (by positivity)
  have hΔK : Δ = 72 * (S : ℝ) ^ 2 * K := by rw [hKdef]; field_simp
  have hK72 : 72 * K ≤ Δ := by
    rw [hΔK]; linarith [mul_nonneg hK0 (sub_nonneg.2 hS2)]
  have hKΔ : K ≤ Δ / 72 := by linarith
  have hconv : η ^ 2 / (576 * (S : ℝ) ^ 2) = lam * K := by
    rw [hη2, hKdef]; ring
  have hη2K : η ^ 2 = 576 * lam * (S : ℝ) ^ 2 * K := by rw [hη2, hΔK]; ring
  have hX0 : 0 ≤ 2304 * (S : ℝ) ^ 2 * (σ2 / η ^ 2) * L :=
    mul_nonneg (mul_nonneg (by positivity) (div_nonneg hσ hη2pos.le)) hL0
  have hY0 : 0 ≤ 23168 * (S : ℝ) ^ 2 * (ρ * lam * Δ / η ^ 2) :=
    mul_nonneg (by positivity)
      (div_nonneg (mul_nonneg (mul_nonneg hρ0 hlam0.le) hΔ.le) hη2pos.le)
  have hT2560 : 2560 ≤ T := by linarith
  have hXle : 2304 * (S : ℝ) ^ 2 * (σ2 / η ^ 2) * L ≤ T := by linarith
  have e1 : σ2 / η ^ 2 * η ^ 2 = σ2 := div_mul_cancel₀ _ hη2ne
  have e2 : 2304 * (S : ℝ) ^ 2 * (σ2 / η ^ 2) * L * η ^ 2 = 2304 * (S : ℝ) ^ 2 * (σ2 * L) := by
    linear_combination (2304 * (S : ℝ) ^ 2 * L) * e1
  have hX2 : 2304 * (S : ℝ) ^ 2 * (σ2 * L) ≤ T * η ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hXle hη2pos.le
    rw [e2] at h
    exact h
  rw [hη2] at hX2
  have hnoiseK : σ2 * L ≤ lam * K * T / 4 := by
    have h1 : (S : ℝ) ^ 2 * (4 * (σ2 * L)) ≤ (S : ℝ) ^ 2 * (lam * K * T) := by
      rw [hΔK] at hX2
      linarith [hX2]
    have h2 := le_of_mul_le_mul_left h1 (pow_pos hSpos 2)
    linarith
  have hρT : 2896 * ρ ≤ T := by
    have e3 : 23168 * (S : ℝ) ^ 2 * (ρ * lam * Δ / η ^ 2) * η ^ 2
        = 23168 * (S : ℝ) ^ 2 * (ρ * lam * Δ) := by
      linear_combination (23168 * (S : ℝ) ^ 2) * (div_mul_cancel₀ (ρ * lam * Δ) hη2ne)
    have hY : 23168 * (S : ℝ) ^ 2 * (ρ * lam * Δ) ≤ T * η ^ 2 := by
      have h := mul_le_mul_of_nonneg_right
        (show 23168 * (S : ℝ) ^ 2 * (ρ * lam * Δ / η ^ 2) ≤ T by linarith) hη2pos.le
      rw [e3] at h
      exact h
    rw [hη2] at hY
    have h4 : (2896 * (S : ℝ) ^ 2 * ρ) * (8 * lam * Δ) ≤ T * (8 * lam * Δ) := by linarith [hY]
    have h5 : 2896 * (S : ℝ) ^ 2 * ρ ≤ T :=
      le_of_mul_le_mul_right h4 (mul_pos (mul_pos (by norm_num) hlam0) hΔ)
    have h6 := mul_le_mul_of_nonneg_right hS2 hρ0
    linarith
  have hC1' : ∀ t ∈ Finset.Icc 1 S, (2 : ℝ) ^ t * Er t ≤ K := by
    intro t ht
    have h := hC1 t ht
    rw [hconv] at h
    exact le_of_mul_le_mul_left (by linarith : lam * (2 ^ t * Er t) ≤ lam * K) hlam0
  have hErK : ∀ t ∈ Finset.Icc 1 S, Er t ≤ (1 / 2) ^ t * K := by
    intro t ht
    have h := hC1' t ht
    have hu := half_pow_mul t
    have hu0 : (0 : ℝ) ≤ (1 / 2) ^ t := by positivity
    calc Er t = (1 / 2) ^ t * (2 ^ t * Er t) := by
          linear_combination (-Er t) * hu
      _ ≤ (1 / 2) ^ t * K := mul_le_mul_of_nonneg_left h hu0
  have hEr : ∀ t ∈ Finset.Icc 1 S, Er t ≤ (1 / 2) ^ t * (Δ / 72) := by
    intro t ht
    have hu0 : (0 : ℝ) ≤ (1 / 2) ^ t := by positivity
    exact le_trans (hErK t ht) (mul_le_mul_of_nonneg_left hKΔ hu0)
  have hEsum : ∀ n : ℕ, n ≤ S → ∑ k ∈ Finset.Icc 1 n, Er k ≤ Δ / 72 := by
    intro n hn
    calc ∑ k ∈ Finset.Icc 1 n, Er k ≤ ∑ k ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ k * (Δ / 72) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Finset.mem_Icc] at hk
          exact hEr k (Finset.mem_Icc.2 ⟨hk.1, le_trans hk.2 hn⟩)
      _ = (∑ k ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ k) * (Δ / 72) := by rw [Finset.sum_mul]
      _ ≤ 1 * (Δ / 72) := mul_le_mul_of_nonneg_right (geo_half_le n) (by linarith)
      _ = Δ / 72 := one_mul _
  -- item 1
  have hI1a : Real.sqrt (2 * lam * Δ) = η / 2 := by
    have e : 2 * lam * Δ = (η / 2) ^ 2 := by linear_combination (-1 / 4 : ℝ) * hη2
    rw [e]
    exact Real.sqrt_sq (by linarith)
  have hI1b : ∀ t ∈ Finset.Icc 1 S, Real.sqrt (lam * 2 ^ t * Er t) ≤ η / (24 * S) := by
    intro t ht
    apply sqrt_le_of_sq (div_nonneg hη.le (by positivity))
    have e : (η / (24 * (S : ℝ))) ^ 2 = η ^ 2 / (576 * (S : ℝ) ^ 2) := by ring
    rw [e]
    exact hC1 t ht
  have hI1c : ∑ t ∈ Finset.Icc 1 S, Real.sqrt (lam * 2 ^ t * Er t) ≤ η / 24 := by
    calc ∑ t ∈ Finset.Icc 1 S, Real.sqrt (lam * 2 ^ t * Er t)
        ≤ ∑ t ∈ Finset.Icc 1 S, η / (24 * S) := Finset.sum_le_sum hI1b
      _ = η / 24 := by
        rw [sum_Icc_const]
        field_simp
  have hI1d : Real.sqrt (2 * (ρ * lam + lam * (2 ^ (S + 1) - 1)) * Er (S + 1)) ≤ η / 16 := by
    apply sqrt_le_of_sq (by linarith)
    have e : (η / 16) ^ 2 = η ^ 2 / 256 := by ring
    rw [e]
    linarith [hC2]
  have hItem1 : Real.sqrt (2 * lam * Δ) + 6 * ∑ t ∈ Finset.Icc 1 S, Real.sqrt (lam * 2 ^ t * Er t) +
      2 * Real.sqrt (2 * (ρ * lam + lam * (2 ^ (S + 1) - 1)) * Er (S + 1)) ≤ 7 / 8 * η := by
    linarith [hI1a, hI1c, hI1d]
  -- item 2
  have hErS1 : Er (S + 1) ≤ Δ / 64 := by
    rcases le_total 0 (Er (S + 1)) with hE | hE
    · have hq2 : (2 : ℝ) ≤ 2 ^ (S + 1) := two_le_pow_of_one_le (S + 1) (by omega)
      have hle : lam ≤ ρ * lam + lam * (2 ^ (S + 1) - 1) := by
        linarith [mul_le_mul_of_nonneg_left hq2 hlam0.le, mul_nonneg hρ0 hlam0.le]
      have h1 := mul_le_mul_of_nonneg_right hle hE
      have h2 : (ρ * lam + lam * (2 ^ (S + 1) - 1)) * Er (S + 1) ≤ 8 * lam * Δ / 512 := by
        rw [← hη2]
        exact hC2
      have h3 : lam * Er (S + 1) ≤ lam * (Δ / 64) := by linarith
      exact le_of_mul_le_mul_left h3 hlam0
    · linarith
  have hItem2 : Δ + ∑ t ∈ Finset.Icc 1 (S + 1), Er t ≤ 103 / 100 * Δ := by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ S + 1)]
    have hsumS := hEsum S le_rfl
    linarith
  -- item 3
  have hw0 : 0 ≤ Δ / η := div_nonneg hΔ.le hη.le
  have hI3a : Real.sqrt (2 * Δ / lam) = 4 * (Δ / η) := by
    have e : 2 * Δ / lam = (4 * (Δ / η)) ^ 2 := by
      rw [show (4 * (Δ / η)) ^ 2 = 16 * Δ ^ 2 / η ^ 2 by ring, div_eq_div_iff hlamne hη2ne, hη2]
      ring
    rw [e]
    exact Real.sqrt_sq (by linarith)
  have hI3b : ∀ t ∈ Finset.Icc 1 S, Real.sqrt (2 * Er t / (lam * (2 ^ t - 1)))
      ≤ η / (12 * S * lam) * (1 / 2) ^ t := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.1 ht).1
    exact sqrt_term_bound η S lam K (Er t) ((1 / 2) ^ t) (2 ^ t) hη hSpos hlam0 hK0
      (two_le_pow_of_one_le t ht1) (half_pow_mul t) (by positivity) (hErK t ht) hη2K
  have hI3c : ∑ t ∈ Finset.Icc 1 S, Real.sqrt (2 * Er t / (lam * (2 ^ t - 1)))
      ≤ η / (12 * S * lam) := by
    have hnn : 0 ≤ η / (12 * S * lam) :=
      div_nonneg hη.le (mul_nonneg (mul_nonneg (by norm_num) hSpos.le) hlam0.le)
    calc ∑ t ∈ Finset.Icc 1 S, Real.sqrt (2 * Er t / (lam * (2 ^ t - 1)))
        ≤ ∑ t ∈ Finset.Icc 1 S, η / (12 * S * lam) * (1 / 2) ^ t := Finset.sum_le_sum hI3b
      _ = η / (12 * S * lam) * ∑ t ∈ Finset.Icc 1 S, (1 / 2 : ℝ) ^ t := by rw [Finset.mul_sum]
      _ ≤ η / (12 * S * lam) * 1 := mul_le_mul_of_nonneg_left (geo_half_le S) hnn
      _ = η / (12 * S * lam) := mul_one _
  have hg : η / (12 * S * lam) ≤ 2 / 3 * (Δ / η) := by
    rw [show 2 / 3 * (Δ / η) = 2 * Δ / (3 * η) by ring,
      div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) hSpos) hlam0) (by linarith)]
    linarith [mul_nonneg (mul_nonneg hlam0.le hΔ.le) (sub_nonneg.2 hs1)]
  have hΛ2 : (2 : ℝ) ≤ 2 ^ (S + 1) := two_le_pow_of_one_le (S + 1) (by omega)
  have hlamΛ : lam ≤ lam * (2 ^ (S + 1) - 1) := by
    linarith [mul_le_mul_of_nonneg_left hΛ2 hlam0.le]
  have hI3d : Real.sqrt (2 * Er (S + 1) / (lam * (2 ^ (S + 1) - 1))) ≤ 1 / 2 * (Δ / η) := by
    have hΛpos : 0 < lam * (2 ^ (S + 1) - 1) := lt_of_lt_of_le hlam0 hlamΛ
    apply sqrt_le_of_sq (mul_nonneg (by norm_num) hw0)
    have e : (1 / 2 * (Δ / η)) ^ 2 = Δ ^ 2 / (4 * η ^ 2) := by ring
    rw [e, hη2, div_le_div_iff₀ hΛpos (by linarith [mul_pos hlam0 hΔ])]
    have hH1 := mul_le_mul_of_nonneg_left hErS1 (by linarith [mul_pos hlam0 hΔ] : (0 : ℝ) ≤ 64 * lam * Δ)
    have hH2 := mul_le_mul_of_nonneg_left hlamΛ (sq_nonneg Δ)
    linarith [hH1, hH2]
  have hItem3 : Real.sqrt (2 * Δ / lam) + 2 * ∑ t ∈ Finset.Icc 1 S, Real.sqrt (2 * Er t / (lam * (2 ^ t - 1)))
      + Real.sqrt (2 * Er (S + 1) / (lam * (2 ^ (S + 1) - 1))) ≤ 6 * Δ / η := by
    have e6 : 6 * Δ / η = 6 * (Δ / η) := by ring
    rw [e6, hI3a]
    linarith [hI3c, hg, hI3d]
  -- item 4
  have hA4 : ∀ t ∈ Finset.Icc 1 (S + 1), (2 * (ρ * lam) + 3 * (lam * (2 ^ t - 1))) * DS t
      ≤ (8 * ρ + 12) * Δ * (1 / 2) ^ t := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    rcases Nat.lt_or_ge t 2 with h2 | h2
    · obtain rfl : t = 1 := by omega
      have hd1 : lam * DS 1 ≤ 2 * Δ := by
        have h := (le_div_iff₀ hlam0).1 hDS1
        linarith
      have h3 := mul_le_mul_of_nonneg_left hd1 (by linarith : (0 : ℝ) ≤ 2 * ρ + 3)
      simp only [pow_one]
      linarith [h3]
    · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      have hk1 : 1 ≤ k := by omega
      have hkS : k ≤ S := by omega
      have hd := hDS (k + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      simp only [Nat.add_sub_cancel] at hd
      have hq := two_le_pow_of_one_le k hk1
      have hd' : DS (k + 1) * (lam * ((2 : ℝ) ^ k - 1)) ≤ 2 * Er k :=
        (le_div_iff₀ (mul_pos hlam0 (by linarith))).1 hd
      have hCk := hC1' k (Finset.mem_Icc.2 ⟨hk1, hkS⟩)
      have key := term_two ρ lam Δ K ((2 : ℝ) ^ k) (DS (k + 1)) (Er k) hq hρ0 hΔ hK72 hd' hCk
      have hpk : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
      have hu := half_pow_mul (k + 1)
      rw [hpk] at hu ⊢
      calc (2 * (ρ * lam) + 3 * (lam * (2 * 2 ^ k - 1))) * DS (k + 1)
          = (1 / 2) ^ (k + 1) * ((2 * 2 ^ k) * ((2 * (ρ * lam) + 3 * (lam * (2 * 2 ^ k - 1))) * DS (k + 1))) := by
            linear_combination (-((2 * (ρ * lam) + 3 * (lam * (2 * 2 ^ k - 1))) * DS (k + 1))) * hu
        _ ≤ (1 / 2) ^ (k + 1) * ((8 * ρ + 12) * Δ) :=
            mul_le_mul_of_nonneg_left key (by positivity)
        _ = (8 * ρ + 12) * Δ * (1 / 2) ^ (k + 1) := by ring
  have hB4 : ∀ t ∈ Finset.Icc 1 (S + 1), σ2 / (lam * (2 ^ t - 1)) * L ≤ K * T / 2 * (1 / 2) ^ t := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    have hp2 := two_le_pow_of_one_le t (by omega)
    obtain ⟨_, _, hNp⟩ := noise_bound σ2 L lam ((2 : ℝ) ^ t) K T hσ hL0 hlam0 hp2 hnoiseK
    have hu := half_pow_mul t
    have hu0 : (0 : ℝ) ≤ (1 / 2) ^ t := by positivity
    calc σ2 / (lam * (2 ^ t - 1)) * L
        = (1 / 2) ^ t * (2 ^ t * (σ2 / (lam * (2 ^ t - 1)) * L)) := by
          linear_combination (-(σ2 / (lam * (2 ^ t - 1)) * L)) * hu
      _ ≤ (1 / 2) ^ t * (K * T / 2) := mul_le_mul_of_nonneg_left hNp hu0
      _ = K * T / 2 * (1 / 2) ^ t := by ring
  have hC4 : ∀ t ∈ Finset.Icc 1 (S + 1), T * (Δ + ∑ k ∈ Finset.Icc 1 (t - 1), Er k)
      ≤ T * (Δ + Δ / 72) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    refine mul_le_mul_of_nonneg_left ?_ hT0
    have := hEsum (t - 1) (by omega)
    linarith
  have hSA : ∑ t ∈ Finset.Icc 1 (S + 1), (2 * (ρ * lam) + 3 * (lam * (2 ^ t - 1))) * DS t
      ≤ (8 * ρ + 12) * Δ := by
    calc ∑ t ∈ Finset.Icc 1 (S + 1), (2 * (ρ * lam) + 3 * (lam * (2 ^ t - 1))) * DS t
        ≤ ∑ t ∈ Finset.Icc 1 (S + 1), (8 * ρ + 12) * Δ * (1 / 2) ^ t := Finset.sum_le_sum hA4
      _ = (8 * ρ + 12) * Δ * ∑ t ∈ Finset.Icc 1 (S + 1), (1 / 2 : ℝ) ^ t := by rw [Finset.mul_sum]
      _ ≤ (8 * ρ + 12) * Δ * 1 :=
          mul_le_mul_of_nonneg_left (geo_half_le (S + 1)) (mul_nonneg (by linarith) hΔ.le)
      _ = (8 * ρ + 12) * Δ := mul_one _
  have hSB : ∑ t ∈ Finset.Icc 1 (S + 1), σ2 / (lam * (2 ^ t - 1)) * L ≤ K * T / 2 := by
    have hnn : 0 ≤ K * T / 2 := div_nonneg (mul_nonneg hK0 hT0) (by norm_num)
    calc ∑ t ∈ Finset.Icc 1 (S + 1), σ2 / (lam * (2 ^ t - 1)) * L
        ≤ ∑ t ∈ Finset.Icc 1 (S + 1), K * T / 2 * (1 / 2) ^ t := Finset.sum_le_sum hB4
      _ = K * T / 2 * ∑ t ∈ Finset.Icc 1 (S + 1), (1 / 2 : ℝ) ^ t := by rw [Finset.mul_sum]
      _ ≤ K * T / 2 * 1 := mul_le_mul_of_nonneg_left (geo_half_le (S + 1)) hnn
      _ = K * T / 2 := mul_one _
  have hSC : ∑ t ∈ Finset.Icc 1 (S + 1), T * (Δ + ∑ k ∈ Finset.Icc 1 (t - 1), Er k)
      ≤ ((S : ℝ) + 1) * (T * (Δ + Δ / 72)) := by
    calc ∑ t ∈ Finset.Icc 1 (S + 1), T * (Δ + ∑ k ∈ Finset.Icc 1 (t - 1), Er k)
        ≤ ∑ t ∈ Finset.Icc 1 (S + 1), T * (Δ + Δ / 72) := Finset.sum_le_sum hC4
      _ = ((S : ℝ) + 1) * (T * (Δ + Δ / 72)) := by
        rw [sum_Icc_const, Nat.cast_add, Nat.cast_one]
  have hItem4 : ∑ t ∈ Finset.Icc 1 (S + 1), ((2 * (ρ * lam) + 3 * (lam * (2 ^ t - 1))) * DS t
      + σ2 / (lam * (2 ^ t - 1)) * L + T * (Δ + ∑ k ∈ Finset.Icc 1 (t - 1), Er k))
      ≤ 103 / 100 * ((S : ℝ) + 1) * T * Δ := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have f1 : K * T / 2 ≤ Δ * T / 144 := by
      linarith [mul_le_mul_of_nonneg_right hKΔ hT0]
    have f2 : 2896 * ρ * Δ ≤ T * Δ := mul_le_mul_of_nonneg_right hρT hΔ.le
    have f3 : 2560 * Δ ≤ T * Δ := mul_le_mul_of_nonneg_right hT2560 hΔ.le
    have f4 : 2 * (T * Δ) ≤ ((S : ℝ) + 1) * (T * Δ) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hT0 hΔ.le)
    linarith [hSA, hSB, hSC, f1, f2, f3, f4]
  exact ⟨hItem1, hItem2, hItem3, hItem4⟩

end BcoDim.Lib
