/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Model.Near.Stage
public import BcoDim.Oct30.Model.Equivalence

@[expose] public section

/-!
# The online near policy: regret `O((D² T³)^{1/4} log(2DT))`

The online policy of Case N of Lemma 7.7 of the paper: the near stage (Stage.lean) boosted
by Lemma 2.5 of the paper (`boostStage`, `M = ⌊log₂ T⌋ + 1` rounds, `m = ⌈4 log(100 T⁴)⌉` reads) at the
scales `G_j = (3/4)^j`, chained from the centre `0` for `j < J`, then the last centre played to the horizon
(`Machine.chain`). Octave `j`
costs at most `M (2·10⁷ D² (4/3)^{2j} + 1 + 3168 m)(4/3)^j ≤ A (4/3)^{3j}` with `A = M (2·10⁷ D² + 1 + 3168 m)`,
and the committed phase at most `T G_J`. With `J` the least such that `T ≤ A (4/3)^{4J}`, both are at most
`2 (A T³)^{1/4}` and `(A T³)^{1/4}` (`scale4_explore_le`, `scale4_exploit_le`), the failures at most `16`, so the
first `T` plays cost at most `1710 (D² T³)^{1/4} log(2DT)` against every loss of `LossB D` under every noise of the
class N3 (`exists_machine_nearN`).
-/

open MeasureTheory ProbabilityTheory Real

namespace BcoDim.Oct30

/-! ### Fourth roots -/

lemma sqrt_sqrt_pow_four {x : ℝ} (hx : 0 ≤ x) : (√(√x)) ^ 4 = x := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg x), Real.sq_sqrt hx]

lemma le_sqrt_sqrt {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (h : a ^ 4 ≤ x) : a ≤ √(√x) :=
  (pow_le_pow_iff_left₀ ha (Real.sqrt_nonneg _) (by norm_num : (4 : ℕ) ≠ 0)).1
    (by rw [sqrt_sqrt_pow_four hx]; exact h)

/-! ### The scales -/

section Scales4

lemma exists_scale4 (T A : ℝ) (hA : 0 < A) : ∃ j : ℕ, T ≤ A * ((4 / 3 : ℝ) ^ j) ^ 4 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T / A) (by norm_num : (1 : ℝ) < 256 / 81)
  refine ⟨n, ?_⟩
  have h : ((4 / 3 : ℝ) ^ n) ^ 4 = (256 / 81) ^ n := by
    rw [← pow_mul, mul_comm n 4, pow_mul]; norm_num
  rw [h]
  rw [div_lt_iff₀ hA] at hn
  linarith

lemma scale4_count_le {T : ℕ} {A : ℝ} (hA : 1 ≤ A) {J : ℕ}
    (hJle : ∀ j, (T : ℝ) ≤ A * ((4 / 3 : ℝ) ^ j) ^ 4 → J ≤ j) : J ≤ 4 * T := by
  apply hJle
  have h1 : ((4 / 3 : ℝ) ^ (4 * T)) ^ 4 = ((4 / 3 : ℝ) ^ 16) ^ T := by
    rw [← pow_mul, ← pow_mul, show 4 * T * 4 = 16 * T by ring]
  have h2 : (2 : ℝ) ^ T ≤ ((4 / 3 : ℝ) ^ 16) ^ T := pow_le_pow_left₀ (by norm_num) (by norm_num) T
  have h3 : (T : ℝ) ≤ 2 ^ T := by exact_mod_cast (Nat.lt_two_pow_self (n := T)).le
  have h4 : 0 ≤ ((4 / 3 : ℝ) ^ 16) ^ T := by positivity
  rw [h1]
  nlinarith

lemma geom_cube (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), ((4 / 3 : ℝ) ^ i) ^ 3 = 27 / 37 * (64 / 27 * ((4 / 3 : ℝ) ^ j) ^ 3 - 1) := by
  induction j with
  | zero => norm_num [Finset.sum_range_one]
  | succ j ih => rw [Finset.sum_range_succ, ih]; ring

/-- The octaves before the last scale cost at most `2 (A T³)^{1/4}`. -/
lemma scale4_explore_le {T : ℕ} {A : ℝ} (hA : 0 < A) {J : ℕ}
    (hJmin : ∀ j < J, A * ((4 / 3 : ℝ) ^ j) ^ 4 < T) :
    A * ∑ j ∈ Finset.range J, ((4 / 3 : ℝ) ^ j) ^ 3 ≤ 2 * √(√(A * (T : ℝ) ^ 3)) := by
  have hr0 : 0 ≤ √(√(A * (T : ℝ) ^ 3)) := Real.sqrt_nonneg _
  rcases J with _ | j
  · simp only [Finset.range_zero, Finset.sum_empty, mul_zero]; linarith
  · have h := hJmin j (Nat.lt_succ_self j)
    have hy0 : 0 ≤ (4 / 3 : ℝ) ^ j := by positivity
    have hq : A * ((4 / 3 : ℝ) ^ j) ^ 3 ≤ √(√(A * (T : ℝ) ^ 3)) := by
      refine le_sqrt_sqrt (by positivity) (by positivity) ?_
      have h3 : (A * ((4 / 3 : ℝ) ^ j) ^ 4) ^ 3 ≤ (T : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h.le 3
      calc (A * ((4 / 3 : ℝ) ^ j) ^ 3) ^ 4 = A * (A * ((4 / 3 : ℝ) ^ j) ^ 4) ^ 3 := by ring
        _ ≤ A * T ^ 3 := mul_le_mul_of_nonneg_left h3 hA.le
    rw [geom_cube j]
    nlinarith

/-- The committed phase costs at most `(A T³)^{1/4}`. -/
lemma scale4_exploit_le {T : ℕ} {A : ℝ} (hA : 0 < A) {J : ℕ}
    (hJ : (T : ℝ) ≤ A * ((4 / 3 : ℝ) ^ J) ^ 4) : T * ((4 / 3 : ℝ) ^ J)⁻¹ ≤ √(√(A * (T : ℝ) ^ 3)) := by
  have hx0 : 0 < (4 / 3 : ℝ) ^ J := by positivity
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  refine le_sqrt_sqrt (by positivity) (by positivity) ?_
  rw [mul_pow, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left hJ (pow_nonneg hT0 3)
  nlinarith [this]

end Scales4

/-- The online near policy at horizon `T` in dimension `D`: a machine whose first `T` plays cost at most
`1710 (D² T³)^{1/4} log(2DT)` against every loss of `LossB D` under every noise of the class N3. -/
theorem exists_machine_nearN {D : ℕ} (hD : 1 ≤ D) {T : ℕ} (hT : 2 ≤ T) :
    ∃ Mc : Machine (Euc D) Unit (Euc D), ∀ f ∈ LossB D, ∀ N ∈ noiseN3,
      Mc.elvalN N (physOracle f) (physBill f) T () ≤
        ENNReal.ofReal (1710 * √(√((D : ℝ) ^ 2 * (T : ℝ) ^ 3)) * log (2 * D * T)) := by
  classical
  have hTr : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  -- the logarithm of the horizon
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = log (2 * (D : ℝ) * T) := ⟨_, rfl⟩
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛ, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; nlinarith)
  have hlogT : log (T : ℝ) ≤ Λ := by rw [hΛ]; exact Real.log_le_log hT0 (by nlinarith)
  -- the rounds and reads of Lemma 2.5 of the paper
  obtain ⟨hM4, hMT, hMlog⟩ := nRounds_spec hT
  obtain ⟨M, hM⟩ : ∃ M, M = Nat.log 2 T + 1 := ⟨_, rfl⟩
  rw [← hM] at hM4 hMT hMlog
  have hM1 : 1 ≤ M := by omega
  have hMTr : (M : ℝ) ≤ T := by exact_mod_cast hMT
  have hM3 : (M : ℝ) ≤ 3 * Λ := by linarith
  obtain ⟨hme, hm1, hmlog⟩ := nReads_spec hT
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈4 * log (100 * (T : ℝ) ^ 4)⌉₊ := ⟨_, rfl⟩
  rw [← hm] at hme hm1 hmlog
  have hm413 : (m : ℝ) ≤ 413 * Λ := by linarith
  obtain ⟨e, he⟩ : ∃ e, e = exp (-(m : ℝ) / 4) := ⟨_, rfl⟩
  rw [← he] at hme
  have he0 : 0 ≤ e := he ▸ (exp_pos _).le
  have he' : e * (100 * (T : ℝ) ^ 4) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hme
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  obtain ⟨A, hA⟩ : ∃ A, A = (M : ℝ) * (20000000 * (D : ℝ) ^ 2 + 1 + 3168 * m) := ⟨_, rfl⟩
  have hD2 : (1 : ℝ) ≤ (D : ℝ) ^ 2 := one_le_pow₀ hDr
  have hA1 : 1 ≤ A := by
    have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    rw [hA]; exact one_le_mul_of_one_le_of_one_le hMr (by linarith)
  have hA0 : 0 < A := by linarith
  -- the number of scales
  have hex := exists_scale4 (T : ℝ) A hA0
  have hJ : (T : ℝ) ≤ A * ((4 / 3 : ℝ) ^ Nat.find hex) ^ 4 := Nat.find_spec hex
  have hJmin : ∀ j < Nat.find hex, A * ((4 / 3 : ℝ) ^ j) ^ 4 < T :=
    fun j hj => lt_of_not_ge (Nat.find_min hex hj)
  have hJle : ∀ j, (T : ℝ) ≤ A * ((4 / 3 : ℝ) ^ j) ^ 4 → Nat.find hex ≤ j :=
    fun j hj => Nat.find_min' hex hj
  obtain ⟨J, hJdef⟩ : ∃ J, J = Nat.find hex := ⟨_, rfl⟩
  rw [← hJdef] at hJ hJmin hJle
  have hJ4 : J ≤ 4 * T := scale4_count_le hA1 hJle
  have hHj : ∀ j < J, (4 / 3 : ℝ) ^ j ≤ T := fun j hj => by
    have h := hJmin j hj
    have hy1 : 1 ≤ (4 / 3 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have h4 : ((4 / 3 : ℝ) ^ j) ^ 4 ≤ A * ((4 / 3 : ℝ) ^ j) ^ 4 := le_mul_of_one_le_left (by positivity) hA1
    linarith [le_self_pow₀ hy1 (by norm_num : (4 : ℕ) ≠ 0)]
  -- the scales
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ, G = fun j => ((4 / 3 : ℝ) ^ j)⁻¹ := ⟨_, rfl⟩
  have hGj : ∀ j, G j = ((4 / 3 : ℝ) ^ j)⁻¹ := fun j => by rw [hG]
  have hGpos : ∀ j, 0 < G j := fun j => by rw [hGj]; positivity
  have hG1 : ∀ j, G j ≤ 1 := fun j => by rw [hGj]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hGsucc : ∀ j, G (j + 1) = 3 / 4 * G j := fun j => by
    rw [hGj, hGj, pow_succ, mul_inv]; ring
  -- the near stage at each scale
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℝ, X = fun j => 20000000 * (D : ℝ) ^ 2 / G j ^ 2 := ⟨_, rfl⟩
  have hXj : ∀ j, X j = 20000000 * (D : ℝ) ^ 2 / G j ^ 2 := fun j => by rw [hX]
  have hX0 : ∀ j, 0 ≤ X j := fun j => by rw [hXj]; have := hGpos j; positivity
  have hXH : ∀ j, X j = 20000000 * (D : ℝ) ^ 2 * ((4 / 3 : ℝ) ^ j) ^ 2 := fun j => by
    rw [hXj, hGj, inv_pow, div_inv_eq_mul]
  have hstage : ∀ j, ∃ S : Stage D, OctaveSucceedsN D (G j) S ∧ ∀ f ∈ LossB D, ∀ Q ∈ noiseN3, ∀ c : Euc D,
      excess f c ≤ G j → S.ecostN Q (physOracle f) (physBill f) c ≤ ENNReal.ofReal ((X j + 1) / G j) := fun j =>
    exists_stage_of_octavePrice_le (hGpos j) (hX0 j)
      (by rw [hXj]; exact octavePriceN_le_near hD (hGpos j) (hG1 j))
  choose stg hsucc hcost using hstage
  refine ⟨(Machine.chain J fun j => boostStage (stg j) (G j) m M).comap (fun _ : Unit => (0 : Euc D))
    measurable_const, fun f hf Nz hNz => ?_⟩
  rw [Machine.elvalN_comap]
  have hℓ := LossB.measurable_physOracle hf
  have hbm := LossB.measurable_physBill hf
  have hexc : Measurable (excess f) := hℓ.sub_const _
  have key := Machine.elvalN_chain_le shiftClosed_noiseN3 hℓ hbm (LossB.physBill_le_two hf) T
    (ENNReal.ofReal (2 / (T : ℝ) ^ 2)) (ENNReal.ofReal (T * G J)) J (fun j => boostStage (stg j) (G j) m M)
    (fun j => {x | excess f x ≤ G j}) (fun j => ENNReal.ofReal (A * ((4 / 3 : ℝ) ^ j) ^ 3))
    (fun j => measurableSet_le hexc measurable_const) ?_ ?_ Nz hNz 0 ?_
  · refine key.trans ?_
    have hsum : ∑ j ∈ Finset.range J, ENNReal.ofReal (A * ((4 / 3 : ℝ) ^ j) ^ 3) =
        ENNReal.ofReal (A * ∑ j ∈ Finset.range J, ((4 / 3 : ℝ) ^ j) ^ 3) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
    have hfail : (J : ENNReal) * (2 * T * ENNReal.ofReal (2 / (T : ℝ) ^ 2)) =
        ENNReal.ofReal (J * (2 * T * (2 / (T : ℝ) ^ 2))) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    have hs0 : 0 ≤ A * ∑ j ∈ Finset.range J, ((4 / 3 : ℝ) ^ j) ^ 3 :=
      mul_nonneg hA0.le (Finset.sum_nonneg fun j _ => by positivity)
    have hf0 : (0 : ℝ) ≤ J * (2 * T * (2 / (T : ℝ) ^ 2)) := by positivity
    have hGJ0 : (0 : ℝ) ≤ T * G J := mul_nonneg hT0.le (hGpos J).le
    rw [hsum, hfail, ← ENNReal.ofReal_add hs0 hf0, ← ENNReal.ofReal_add (add_nonneg hs0 hf0) hGJ0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp := scale4_explore_le hA0 hJmin
    have hexl := scale4_exploit_le hA0 hJ
    have hfl : (J : ℝ) * (2 * T * (2 / (T : ℝ) ^ 2)) ≤ 16 := by
      have hJr : (J : ℝ) ≤ 4 * T := by exact_mod_cast hJ4
      have e : (J : ℝ) * (2 * T * (2 / (T : ℝ) ^ 2)) = 4 * J / T := by field_simp; ring
      rw [e, div_le_iff₀ hT0]; linarith
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = √(√(A * (T : ℝ) ^ 3)) := ⟨_, rfl⟩
    rw [← hQ] at hexp hexl
    have hAT : 0 ≤ A * (T : ℝ) ^ 3 := mul_nonneg hA0.le (by positivity)
    have hQ1 : 1 ≤ Q := by
      rw [hQ]; refine le_sqrt_sqrt zero_le_one hAT ?_
      have : (1 : ℝ) ≤ (T : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      calc (1 : ℝ) ^ 4 = 1 * 1 := by norm_num
        _ ≤ A * (T : ℝ) ^ 3 := mul_le_mul hA1 this zero_le_one hA0.le
    have hAb : A ≤ 90 ^ 4 * (D : ℝ) ^ 2 * Λ ^ 4 := by
      have hΛ2 : Λ ^ 2 ≤ Λ ^ 4 := pow_le_pow_right₀ hΛ1 (by norm_num)
      have h1 : 20000000 * (D : ℝ) ^ 2 + 1 + 3168 * m ≤ 21308385 * (D : ℝ) ^ 2 * Λ := by
        linarith [mul_le_mul hD2 hΛ1 zero_le_one (by positivity : (0 : ℝ) ≤ (D : ℝ) ^ 2),
          mul_le_mul_of_nonneg_left hΛ1 (by positivity : (0 : ℝ) ≤ (D : ℝ) ^ 2),
          mul_le_mul_of_nonneg_right hD2 (by linarith : (0 : ℝ) ≤ Λ)]
      have h2 : A ≤ 3 * Λ * (21308385 * (D : ℝ) ^ 2 * Λ) := by
        rw [hA]; exact mul_le_mul hM3 h1 (by positivity) (by linarith)
      linarith [mul_le_mul_of_nonneg_left hΛ2 (by positivity : (0 : ℝ) ≤ (D : ℝ) ^ 2),
        (by positivity : (0 : ℝ) ≤ (D : ℝ) ^ 2 * Λ ^ 4)]
    have hR0 : 0 ≤ √(√((D : ℝ) ^ 2 * (T : ℝ) ^ 3)) := Real.sqrt_nonneg _
    have hQb : Q ≤ 90 * √(√((D : ℝ) ^ 2 * (T : ℝ) ^ 3)) * Λ := by
      rw [hQ]
      refine (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) hR0) (by linarith)) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
      rw [sqrt_sqrt_pow_four hAT, mul_pow, mul_pow,
        sqrt_sqrt_pow_four (x := (D : ℝ) ^ 2 * (T : ℝ) ^ 3) (by positivity)]
      have := mul_le_mul_of_nonneg_right hAb (pow_nonneg hT0.le 3)
      linarith [this]
    rw [hGj, ← hΛ]
    calc _ ≤ 2 * Q + 16 + Q := by linarith
      _ ≤ 19 * Q := by linarith
      _ ≤ 19 * (90 * √(√((D : ℝ) ^ 2 * (T : ℝ) ^ 3)) * Λ) := by linarith
      _ = _ := by ring
  · -- each octave
    intro j hj Nz' hNz' c hc
    have hc' : excess f c ≤ G j := hc
    have hy := hHj j hj
    have hy0 : (0 : ℝ) < (4 / 3 : ℝ) ^ j := by positivity
    have hδ : 36 / G j * exp (-(m : ℝ) / 4) ≤ G j := by
      rw [← he, hGj]; exact stage_delta_le hT hy0 hy he0 he'
    obtain ⟨h1, h2⟩ := boostStage_spec (hGpos j) (hG1 j) (hsucc j) (hcost j) (hX0 j) hm1 hδ M hf hNz' hc'
    refine ⟨h1.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
    · rw [hGj, div_inv_eq_mul, hXH, hA]
      have hy1 : 1 ≤ (4 / 3 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hyy : (4 / 3 : ℝ) ^ j ≤ ((4 / 3 : ℝ) ^ j) ^ 3 := le_self_pow₀ hy1 (by norm_num)
      have k : (M : ℝ) * ((1 + 3168 * m) * (4 / 3 : ℝ) ^ j) ≤ M * ((1 + 3168 * m) * ((4 / 3 : ℝ) ^ j) ^ 3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyy (by positivity)) hM0
      linarith [k]
    · have hset : {x | excess f x ≤ G (j + 1)} = {y | excess f y ≤ 3 / 4 * G j} := by rw [hGsucc]
      show (boostStage (stg j) (G j) m M).olawN Nz' (physOracle f) c {x | excess f x ≤ G (j + 1)}ᶜ ≤ _
      rw [hset]
      refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← he, hGj]
      exact stage_fail_le hT hy0 hy he0 he' hMTr hM4
  · -- the committed phase
    intro c hc
    have hc' : excess f c ≤ G J := hc
    unfold physBill
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg _))
  · -- the start
    show excess f 0 ≤ G 0
    rw [hGj, pow_zero, inv_one]
    exact LossB.excess_zero_le_one hf

end BcoDim.Oct30
