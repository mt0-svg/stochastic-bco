/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Model.Top.AnchorAlone
public import BcoDim.Oct30.Interfaces.Model.Link1

@[expose] public section

/-!
# The regret bound at exponent 3/2 from the anchor alone

The anchor's stage `Alone.machine` run for `T` rounds from its fixed start, read through the unit input, is a learner
whose first `T` plays have expected physical regret at most `C D^{3/2} T^{1/2} log⁴(2DT)` on every loss of `LossB D`
(the statement `RegThreeHalvesN` of `Interfaces/Model/Link1.lean`), from the inputs of the
anchor alone (one valid choice of the constants and Lemma 4.3 of the paper). When `D³ ≤ T`, Lemma 4.3 of the paper
bounds the regret by `(5/2) F_max/η + 12`, with `F_max/η ≤ 2 C_F C_D/c_η (D^{3/2} T^{1/2} L_P^{7/2} + D³ L_P⁴)` and
`L_P ≤ m log(2DT)`; when `D³ > T`, the regret is at most `2T < 2 D^{3/2} T^{1/2}`.
-/

open MeasureTheory Real Finset
open scoped ENNReal

namespace BcoDim.Oct30

namespace Machine

variable {X ι : Type} [MeasurableSpace X] [MeasurableSpace ι] (M : Machine X ι X) {ℓ : X → ℝ} {b : X → ENNReal}

/-- Before the halt, the bill of the plays is the bill of the actions. -/
lemma playN_eq_costN {k : ℕ} {s : M.S} {z : ℕ → ℝ} (h : ∀ t < k, M.traj ℓ s z t ∉ M.halt) :
    M.playN ℓ b k s z = M.costN ℓ b k s z := by
  unfold playN costN
  refine Finset.sum_congr rfl fun t ht => ?_
  have h' := h t (Finset.mem_range.1 ht)
  rw [M.playPt_of_not_mem h', Set.indicator_of_mem (show _ ∈ M.haltᶜ from h')]

end Machine

open Anchor

namespace Alone

variable {D : ℕ}

/-- The anchor's stage does not halt before round `T`. -/
lemma traj_machine_not_mem (p : LGPar D) (T : ℕ) (f : Euc D → ℝ) (c : Euc D) (w : ℕ → Euc D) (z : ℕ → ℝ) {t : ℕ}
    (ht : t < T) : (machine p T).traj (physOracle f) ((machine p T).init c w) z t ∉ (machine p T).halt := by
  rw [traj_machine p T f c w z t ht.le]
  show ¬ T ≤ t
  omega

/-- `F_max/η` in the variables `a = D^{1/2}`, `b = T^{1/2}`, `q = L_P^{1/2}`, for `D_max ≤ 2 C_D q`. -/
lemma fmax_div_eta_aux {CF CD ceta a b q Dm : ℝ} (hCF : 0 < CF) (hCD : 0 < CD) (hce : 0 < ceta) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hq : 1 ≤ q) (hDm : 0 < Dm) (hDm' : Dm ≤ 2 * CD * q) :
    CF * (a ^ 2) ^ 2 * (q ^ 2) ^ 3 / (ceta / Dm * min (a / b) (1 / (a ^ 2 * q))) ≤
      2 * CF * CD / ceta * (a ^ 3 * b * q ^ 7 + a ^ 6 * q ^ 8) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hq0 : 0 < q := by linarith
  rcases min_cases (a / b) (1 / (a ^ 2 * q)) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · calc CF * (a ^ 2) ^ 2 * (q ^ 2) ^ 3 / (ceta / Dm * (a / b)) = CF * a ^ 3 * b * q ^ 6 / ceta * Dm := by
          field_simp
      _ ≤ CF * a ^ 3 * b * q ^ 6 / ceta * (2 * CD * q) := mul_le_mul_of_nonneg_left hDm' (by positivity)
      _ = 2 * CF * CD / ceta * (a ^ 3 * b * q ^ 7) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  · calc CF * (a ^ 2) ^ 2 * (q ^ 2) ^ 3 / (ceta / Dm * (1 / (a ^ 2 * q))) = CF * a ^ 6 * q ^ 7 / ceta * Dm := by
          field_simp
      _ ≤ CF * a ^ 6 * q ^ 7 / ceta * (2 * CD * q) := mul_le_mul_of_nonneg_left hDm' (by positivity)
      _ = 2 * CF * CD / ceta * (a ^ 6 * q ^ 8) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

variable {k : LGConst}

/-- `L_P = m log M` with `M = max (max 2 T) (max D D^{1/2})`. -/
lemma anchorPar_LP (k : LGConst) (D T : ℕ) :
    (anchorPar k D T).LP = k.m * log (max (max 2 (T : ℝ)) (max (D : ℝ) √(D : ℝ))) := by
  show log ((max (max 2 (T : ℝ)) (max (D : ℝ) √(D : ℝ))) ^ k.m) = _
  rw [Real.log_pow]

/-- For `D ≥ 1` and `T ≥ 2`: `1 ≤ L_P ≤ m log(2DT)`. -/
lemma anchorPar_LP_bounds (hk : k.Valid) {D T : ℕ} (hD : 1 ≤ D) (hT : 2 ≤ T) :
    1 ≤ (anchorPar k D T).LP ∧ (anchorPar k D T).LP ≤ k.m * log (2 * D * T) := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hsq : √(D : ℝ) ≤ D := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hDT : (D : ℝ) ≤ D * T := by nlinarith
  have hTD : (T : ℝ) ≤ D * T := by nlinarith
  rw [anchorPar_LP]
  set Mx := max (max 2 (T : ℝ)) (max (D : ℝ) √(D : ℝ)) with hMx
  have h2 : 2 ≤ Mx := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM : Mx ≤ 2 * D * T :=
    max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
  have hm : (6 : ℝ) ≤ k.m := by exact_mod_cast hk.R3
  have hl2 := Real.log_two_gt_d9
  have hlM : log 2 ≤ log Mx := Real.log_le_log (by norm_num) h2
  have hlM' : log Mx ≤ log (2 * D * T) := Real.log_le_log (by linarith) hM
  have hl0 : 0 < log Mx := by linarith
  refine ⟨?_, mul_le_mul_of_nonneg_left hlM' (by linarith)⟩
  nlinarith [mul_le_mul_of_nonneg_right hm hl0.le]

/-- `0 < D_max ≤ 2 C_D L_P^{1/2}` for `D ≥ 1` and `T ≥ 2`. -/
lemma anchorPar_Dmax_le (hk : k.Valid) {D T : ℕ} (hD : 1 ≤ D) (hT : 2 ≤ T) :
    0 < (anchorPar k D T).Dmax ∧ (anchorPar k D T).Dmax ≤ 2 * k.CD * √(anchorPar k D T).LP := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hsq : √(D : ℝ) ≤ D := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hr : √(D : ℝ) / D ≤ 1 := (div_le_one (by linarith)).2 hsq
  have hr0 : 0 ≤ √(D : ℝ) / D := by positivity
  have hq : 0 < √(anchorPar k D T).LP := Real.sqrt_pos.2 (by linarith [(anchorPar_LP_bounds hk hD hT).1])
  have hCD : 0 < k.CD := by linarith [hk.R2]
  show 0 < k.CD * (1 + √(D : ℝ) / D) * √(anchorPar k D T).LP ∧
    k.CD * (1 + √(D : ℝ) / D) * √(anchorPar k D T).LP ≤ 2 * k.CD * √(anchorPar k D T).LP
  refine ⟨by positivity, mul_le_mul_of_nonneg_right ?_ hq.le⟩
  nlinarith


/-- The arithmetic of the exponent-3/2 bound: a bill `E` of the first `T` plays that is at most the bound
`(5/2) F_max/η + 12` of Lemma 4.3 of the paper and at most two per round is at most `C D^{3/2} T^{1/2} log⁴(2DT)`. -/
lemma regAnchor_arith (hk : k.Valid) {D T : ℕ} (hD : 1 ≤ D) (hT : 2 ≤ T) {E : ℝ≥0∞}
    (hE1 : E ≤ ENNReal.ofReal ((5 / 2) * ((anchorPar k D T).Fmax / (anchorPar k D T).eta) + 12))
    (hE2 : E ≤ (T : ℝ≥0∞) * 2) :
    E ≤ ENNReal.ofReal ((5 * (2 * k.CF * k.CD / k.ceta) * (k.m : ℝ) ^ 4 + 14 / log 2 ^ 4) *
      (D : ℝ) ^ (3 / 2 : ℝ) * √(T : ℝ) * log (2 * D * T) ^ 4) := by
  have hl2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hl4 : 0 < log 2 ^ 4 := pow_pos hl2 4
  have hCF : 0 < k.CF := by linarith [hk.pos.2.2]
  have hCD : 0 < k.CD := by linarith [hk.R2]
  have hce : 0 < k.ceta := hk.pos.1
  have hK0 : 0 < 2 * k.CF * k.CD / k.ceta := by positivity
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨hLP1, hLPm⟩ := anchorPar_LP_bounds hk hD hT
  obtain ⟨hDm0, hDm⟩ := anchorPar_Dmax_le (T := T) hk hD hT
  have hFe : (anchorPar k D T).Fmax / (anchorPar k D T).eta =
      k.CF * ((√(D : ℝ)) ^ 2) ^ 2 * ((√(anchorPar k D T).LP) ^ 2) ^ 3 /
        (k.ceta / (anchorPar k D T).Dmax * min (√(D : ℝ) / √(T : ℝ))
          (1 / ((√(D : ℝ)) ^ 2 * √(anchorPar k D T).LP))) := by
    rw [Real.sq_sqrt (Nat.cast_nonneg D), Real.sq_sqrt (by linarith), ← Real.sqrt_div (Nat.cast_nonneg D)]
    rfl
  have h32 : (D : ℝ) ^ (3 / 2 : ℝ) = (√(D : ℝ)) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  rw [h32]
  have ha1 : 1 ≤ √(D : ℝ) := Real.one_le_sqrt.2 hD1
  have hb1 : 1 ≤ √(T : ℝ) := Real.one_le_sqrt.2 (by linarith)
  have hq1 : 1 ≤ √(anchorPar k D T).LP := Real.one_le_sqrt.2 hLP1
  have hb2 : √(T : ℝ) ^ 2 = T := Real.sq_sqrt (Nat.cast_nonneg _)
  have hq2 : √(anchorPar k D T).LP ^ 2 = (anchorPar k D T).LP := Real.sq_sqrt (by linarith)
  have hLg : log 2 ≤ log (2 * D * T) := Real.log_le_log (by norm_num) (by nlinarith)
  have hF := fmax_div_eta_aux hCF hCD hce ha1 hb1 hq1 hDm0 hDm
  rw [← hFe] at hF
  set a := √(D : ℝ) with ha
  set b := √(T : ℝ) with hb
  set q := √(anchorPar k D T).LP with hq
  set Lg := log (2 * (D : ℝ) * T) with hLgdef
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hLg0 : 0 ≤ Lg := by linarith
  have hX : 1 ≤ a ^ 3 * b := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha1) hb1
  have hX0 : 0 ≤ a ^ 3 * b * Lg ^ 4 := mul_nonneg (by linarith) (pow_nonneg hLg0 4)
  have hLl : 1 ≤ Lg ^ 4 / log 2 ^ 4 := (one_le_div hl4).2 (pow_le_pow_left₀ hl2.le hLg 4)
  have hc : ∀ c : ℝ, 0 ≤ c → c * (a ^ 3 * b) ≤ c / log 2 ^ 4 * (a ^ 3 * b * Lg ^ 4) := by
    intro c hc
    calc c * (a ^ 3 * b) = c * (a ^ 3 * b) * 1 := by ring
      _ ≤ c * (a ^ 3 * b) * (Lg ^ 4 / log 2 ^ 4) := mul_le_mul_of_nonneg_left hLl (by nlinarith)
      _ = c / log 2 ^ 4 * (a ^ 3 * b * Lg ^ 4) := by ring
  have hm0 : 0 ≤ (k.m : ℝ) ^ 4 := by positivity
  have hP1 : 0 ≤ 5 * (2 * k.CF * k.CD / k.ceta) * (k.m : ℝ) ^ 4 * (a ^ 3 * b * Lg ^ 4) := by positivity
  have hP2 : 0 ≤ 12 / log 2 ^ 4 * (a ^ 3 * b * Lg ^ 4) := by positivity
  rcases le_or_gt (a ^ 3) b with hab | hab
  · -- regret through Lemma 4.3 of the paper
    have hq78 : q ^ 7 ≤ q ^ 8 := pow_le_pow_right₀ hq1 (by norm_num)
    have hq8 : q ^ 8 ≤ (k.m : ℝ) ^ 4 * Lg ^ 4 := by
      rw [show q ^ 8 = (q ^ 2) ^ 4 by ring, hq2, ← mul_pow]
      exact pow_le_pow_left₀ (by linarith) hLPm 4
    have hsum : a ^ 3 * b * q ^ 7 + a ^ 6 * q ^ 8 ≤ 2 * (a ^ 3 * b) * q ^ 8 := by
      have h1 : a ^ 3 * b * q ^ 7 ≤ a ^ 3 * b * q ^ 8 := mul_le_mul_of_nonneg_left hq78 (by nlinarith)
      have h6 : a ^ 6 ≤ a ^ 3 * b := by
        rw [show a ^ 6 = a ^ 3 * a ^ 3 by ring]
        exact mul_le_mul_of_nonneg_left hab (by positivity)
      have h2 : a ^ 6 * q ^ 8 ≤ a ^ 3 * b * q ^ 8 := mul_le_mul_of_nonneg_right h6 (by positivity)
      linarith
    have hFE : (anchorPar k D T).Fmax / (anchorPar k D T).eta ≤
        2 * k.CF * k.CD / k.ceta * (2 * (a ^ 3 * b) * ((k.m : ℝ) ^ 4 * Lg ^ 4)) :=
      calc _ ≤ 2 * k.CF * k.CD / k.ceta * (a ^ 3 * b * q ^ 7 + a ^ 6 * q ^ 8) := hF
        _ ≤ 2 * k.CF * k.CD / k.ceta * (2 * (a ^ 3 * b) * q ^ 8) := mul_le_mul_of_nonneg_left hsum hK0.le
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq8 (by nlinarith)) hK0.le
    have h14 := hc 14 (by norm_num)
    calc E ≤ ENNReal.ofReal ((5 / 2) * ((anchorPar k D T).Fmax / (anchorPar k D T).eta) + 12) := hE1
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)
  · -- the bill is at most two per round
    have hTb : (T : ℝ) * 2 ≤ 2 * (a ^ 3 * b) := by
      rw [← hb2, sq]
      nlinarith
    have h14 := hc 14 (by norm_num)
    calc E ≤ (T : ℝ≥0∞) * 2 := hE2
      _ = ENNReal.ofReal ((T : ℝ) * 2) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

end Alone

namespace Machine

variable {X ι : Type} [MeasurableSpace X] [MeasurableSpace ι] (M : Machine X ι X) {ℓ : X → ℝ} {b : X → ENNReal}

/-- A machine that does not halt before its bound bills, over its first `bound` plays, the expected bill of its run,
under the noise laws `N`. -/
lemma elvalN_bound_eq_ecostN (hℓ : Measurable ℓ) (hb : Measurable b) {N : NoiseSeq} {i : ι}
    (h : ∀ ω z, ∀ t < M.bound, M.traj ℓ (M.init i ω) z t ∉ M.halt) :
    M.elvalN N ℓ b M.bound i = M.ecostN N ℓ b i := by
  rw [ecostN_eq_valN (M := M) hℓ hb i]
  unfold elvalN lvalN valN
  refine lintegral_congr fun ω => lintegral_congr fun z => ?_
  simp only [add_zero]
  exact M.playN_eq_costN (h ω z)

end Machine

namespace Alone

variable {D : ℕ}

/-- The first `T` plays of the anchor's stage bill its expected cost, under the noise laws `N`. -/
lemma elvalN_machine (p : LGPar D) (T : ℕ) {f : Euc D → ℝ} (hf : f ∈ LossB D) (N : NoiseSeq) (c : Euc D) :
    (machine p T).elvalN N (physOracle f) (physBill f) T c = (machine p T).ecostN N (physOracle f) (physBill f) c :=
  (machine p T).elvalN_bound_eq_ecostN (LossB.measurable_physOracle hf) (LossB.measurable_physBill hf)
    fun ω z _ ht => traj_machine_not_mem p T f c ω z ht

end Alone

open Alone in
/-- **The exponent-3/2 regret bound from the anchor alone** under the noise class N3: from one valid choice of the
anchor's constants and Lemma 4.3 of the paper on the settings of the class, the anchor run for `T` rounds from its
fixed start, built before the loss and the noise, has expected regret at most
`C D^{3/2} T^{1/2} log⁴(2DT)` on every loss of `LossB D` under every noise of the class. -/
theorem regThreeHalves_anchorN (hA : AnchorAloneInputsN) : ∃ C : ℝ, RegThreeHalvesN C 4 := by
  obtain ⟨⟨k, hk, hS, -⟩, hR⟩ := hA
  refine ⟨5 * (2 * k.CF * k.CD / k.ceta) * (k.m : ℝ) ^ 4 + 14 / log 2 ^ 4, fun D hD T hT => ?_⟩
  refine ⟨(machine (anchorPar k D T) T).comap (fun _ : Unit => (0 : Euc D)) measurable_const,
    fun f hf nz hnz => ?_⟩
  rw [Machine.elvalN_comap]
  refine regAnchor_arith hk hD hT ?_ (Machine.elvalN_le _ (LossB.physBill_le_two hf) T _)
  rw [elvalN_machine _ _ hf]
  exact ecostN_machine_le hR hk hD hT (hS D T hD hT) hf hnz _

end BcoDim.Oct30
