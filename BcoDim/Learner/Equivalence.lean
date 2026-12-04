/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Boost
public import BcoDim.Learner.Compile
public import BcoDim.Theorem
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# From the octave price to the regret: the online policy of the equivalence

The direction "octave bound to regret bound" of Proposition 2.6 of the paper, with the accounting of
`elvalN_chain_le` (N3/Calculus.lean). At horizon `T ≥ 2` in dimension `D ≥ 1`,
from an octave bound `Q_D(G) ≤ C D^{2b} log^s(2D/G)` (`OctaveBoundN b C s`, Octave.lean), every bound uniform over
the noise sequences of the class N3:

* scales `G_j = (3/4)^j = 1 / H_j`, `H_j = (4/3)^j`, from the centre `0`, of excess at most `1`
  (`LossB.excess_zero_le_one`);
* at scale `j`, the boosted stage of Boost.lean with `M = 7 (⌊log₂ T⌋ + 1)` rounds (`nRounds`, `nRounds_spec`:
  `(4/5)^M ≤ 4^{-(⌊log₂ T⌋ + 1)} ≤ T^{-2}` since `(4/5)^7 < 1/4`) and screens of `m = ⌈4 log(700 T⁴)⌉` pairs per
  unit (`nReads_spec`): bill at most `A H_j` with `A = M (X̄ + 1 + 3168 m)`, `X̄ = max C 0 · D^{2b} Λ^s`,
  `Λ = log(2DT)`, failure at most `M (36/G_j) e^{-m/4} + (4/5)^M ≤ 2/T²` (`M ≤ 7T`, `G_j ≥ 1/T`);
* `J` scales, the least with `T ≤ 3A H_J²`; then the last centre is played to the horizon.

The bill of the first `T` plays is at most `A Σ_{j<J} H_j + 16 + T G_J ≤ 19 √(3AT) ≤ 152 √K D^b √T Λ^{s+2}` with
`K = max C 0 + 142561`, from `M ≤ 21 Λ` and `m ≤ 45 Λ` (`exists_machine_of_octaveBound`; the scale count in
`scale_explore_le`, `scale_exploit_le`, `scale_le_T`, `scale_count_le`). `learner_of_machine` (Compile.lean) turns the machine into a
learner of the frozen game: `regretBound_of_octaveBound`. `RegretBoundWith b C s` is the body of the frozen
`RegretBound b` (`regretBound_iff`).
-/

open MeasureTheory ProbabilityTheory Real

open BcoDim.Lib.Bandit

namespace BcoDim

/-- The conclusion of the frozen `RegretBound b` (BcoDim/Theorem.lean) at the constant `C` and the log power `s`. -/
def RegretBoundWith (b C : ℝ) (s : ℕ) : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∀ n : ℕ, 2 ≤ n →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (pol : (t : ℕ) → Ω → (Fin t → ℝ) → (Fin D → ℝ)), IsLearner pol ∧
      ∀ f ∈ Flip D, ∀ ν : ℕ → ProbabilityMeasure ℝ, (∀ t, SubG1 (ν t)) →
        Integrable (fun p : Ω × (Fin n → ℝ) => regret f (fun t => pol t p.1) (padNoise p.2) n)
          (μ.prod (Measure.pi fun t : Fin n => (ν t : Measure ℝ))) ∧
        expRegN μ pol f n ν ≤ C * (D : ℝ) ^ b * √(n : ℝ) * log (2 * (D : ℝ) * n) ^ s

/-- The statement's bound at exponent `b` is `RegretBoundWith b C s` for some `C` and `s`. -/
lemma regretBound_iff (b : ℝ) : RegretBound b ↔ ∃ (C : ℝ) (s : ℕ), RegretBoundWith b C s := Iff.rfl

/-- The centre `0` has excess at most `1`. -/
lemma LossB.excess_zero_le_one {D : ℕ} {f : Euc D → ℝ} (hf : f ∈ LossB D) : excess f 0 ≤ 1 := by
  have h0 : retr (0 : Euc D) = 0 := by simp [retr]
  have hmem : (0 : Euc D) ∈ Metric.closedBall (0 : Euc D) 1 := Metric.mem_closedBall_self zero_le_one
  have : f 0 - 1 ≤ minB f :=
    le_csInf ⟨f 0, 0, hmem, rfl⟩ (by
      rintro _ ⟨y, hy, rfl⟩
      have h1 := hf.2.dist_le_mul 0 hmem y hy
      rw [Real.dist_eq, NNReal.coe_one, one_mul] at h1
      have h2 : dist (0 : Euc D) y ≤ 1 := by rw [dist_comm]; exact Metric.mem_closedBall.1 hy
      have h3 := le_abs_self (f 0 - f y)
      linarith)
  unfold excess
  rw [h0]
  linarith

section Scales

/-- Some scale `j` has `T ≤ W H_j²`. -/
lemma exists_scale (T W : ℝ) (hW : 0 < W) : ∃ j : ℕ, T ≤ W * ((4 / 3 : ℝ) ^ j) ^ 2 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T / W) (by norm_num : (1 : ℝ) < 16 / 9)
  refine ⟨n, ?_⟩
  have h : ((4 / 3 : ℝ) ^ n) ^ 2 = (16 / 9) ^ n := by
    rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
  rw [h]
  rw [div_lt_iff₀ hW] at hn
  linarith

/-- The last scale `G_J = 1 / H_J` is at least `1/T`. -/
lemma scale_le_T {T : ℕ} (hT : 2 ≤ T) {W : ℝ} (hW : 1 ≤ W) {J : ℕ}
    (hJmin : ∀ j < J, W * ((4 / 3 : ℝ) ^ j) ^ 2 < T) : (4 / 3 : ℝ) ^ J ≤ T := by
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  rcases J with _ | j
  · simp only [pow_zero]; linarith
  · have h := hJmin j (Nat.lt_succ_self j)
    have hp : 0 ≤ (4 / 3 : ℝ) ^ j := by positivity
    have h1 : ((4 / 3 : ℝ) ^ j) ^ 2 < T := by nlinarith
    rw [pow_succ]
    refine not_lt.1 fun hc => ?_
    have h2 := mul_lt_mul'' hc hc (by linarith) (by linarith)
    nlinarith

/-- At most `4T` scales. -/
lemma scale_count_le {T : ℕ} {W : ℝ} (hW : 1 ≤ W) {J : ℕ}
    (hJle : ∀ j, (T : ℝ) ≤ W * ((4 / 3 : ℝ) ^ j) ^ 2 → J ≤ j) : J ≤ 4 * T := by
  apply hJle
  have h1 : ((4 / 3 : ℝ) ^ (4 * T)) ^ 2 = ((4 / 3 : ℝ) ^ 8) ^ T := by
    rw [← pow_mul, ← pow_mul, show 4 * T * 2 = 8 * T by ring]
  have h2 : (2 : ℝ) ^ T ≤ ((4 / 3 : ℝ) ^ 8) ^ T := pow_le_pow_left₀ (by norm_num) (by norm_num) T
  have h3 : (T : ℝ) ≤ 2 ^ T := by exact_mod_cast (Nat.lt_two_pow_self (n := T)).le
  have h4 : 0 ≤ ((4 / 3 : ℝ) ^ 8) ^ T := by positivity
  rw [h1]
  nlinarith

/-- The exploration bill: `A Σ_{j<J} H_j ≤ 2 √(3AT)`. -/
lemma scale_explore_le {T : ℕ} {A : ℝ} (hA : 0 < A) {J : ℕ}
    (hJmin : ∀ j < J, 3 * A * ((4 / 3 : ℝ) ^ j) ^ 2 < T) :
    A * ∑ j ∈ Finset.range J, (4 / 3 : ℝ) ^ j ≤ 2 * √(3 * A * T) := by
  have hr0 : 0 ≤ √(3 * A * T) := Real.sqrt_nonneg _
  rcases J with _ | j
  · simp only [Finset.range_zero, Finset.sum_empty, mul_zero]; linarith
  · have h := hJmin j (Nat.lt_succ_self j)
    have hy0 : 0 ≤ (4 / 3 : ℝ) ^ j := by positivity
    have e : ∑ i ∈ Finset.range (j + 1), (4 / 3 : ℝ) ^ i = 4 * (4 / 3 : ℝ) ^ j - 3 := by
      rw [geom_sum_eq (by norm_num), pow_succ]; ring
    have h2 : 2 * A * (4 / 3 : ℝ) ^ j ≤ √(3 * A * T) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * A * (4 / 3 : ℝ) ^ j)]
      apply Real.sqrt_le_sqrt
      nlinarith [mul_pos hA (sub_pos.2 h)]
    rw [e]
    nlinarith

/-- The exploitation bill: `T G_J ≤ √(3AT)`. -/
lemma scale_exploit_le {T : ℕ} {A : ℝ} {J : ℕ}
    (hJ : (T : ℝ) ≤ 3 * A * ((4 / 3 : ℝ) ^ J) ^ 2) : T * ((4 / 3 : ℝ) ^ J)⁻¹ ≤ √(3 * A * T) := by
  have hx0 : 0 < (4 / 3 : ℝ) ^ J := by positivity
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ T * ((4 / 3 : ℝ) ^ J)⁻¹)]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hJ hT0]

/-- The number of rounds of `pickBest` at horizon `T`: `7 (⌊log₂ T⌋ + 1)`. -/
def nRounds (T : ℕ) : ℕ := 7 * (Nat.log 2 T + 1)

/-- `M = nRounds T` has `(4/5)^M ≤ 4^{-(⌊log₂ T⌋ + 1)} ≤ T^{-2}` (from `(4/5)^7 < 1/4`), `M ≤ 7T`,
`M ≤ 14 log T + 7`. -/
lemma nRounds_spec {T : ℕ} (hT : 2 ≤ T) :
    (4 / 5 : ℝ) ^ nRounds T ≤ 1 / (T : ℝ) ^ 2 ∧ nRounds T ≤ 7 * T ∧
      (nRounds T : ℝ) ≤ 14 * log T + 7 := by
  have hT0 : T ≠ 0 := by omega
  have hTr : (0 : ℝ) < T := by exact_mod_cast Nat.pos_of_ne_zero hT0
  unfold nRounds
  refine ⟨?_, ?_, ?_⟩
  · have h : T < 2 ^ (Nat.log 2 T + 1) := Nat.lt_pow_succ_log_self (by norm_num) T
    have hr : (T : ℝ) ≤ 2 ^ (Nat.log 2 T + 1) := by exact_mod_cast h.le
    have h4 : (4 : ℝ) ^ (Nat.log 2 T + 1) = ((2 : ℝ) ^ (Nat.log 2 T + 1)) ^ 2 := by
      rw [← pow_mul, mul_comm (Nat.log 2 T + 1) 2, pow_mul]; norm_num
    have hq : (1 / 4 : ℝ) ^ (Nat.log 2 T + 1) ≤ 1 / (T : ℝ) ^ 2 := by
      rw [one_div_pow, h4]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hTr.le hr 2)
    rw [pow_mul]
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (4 / 5 : ℝ) ^ 7 ≤ 1 / 4) _).trans hq
  · have h1 := Nat.pow_log_le_self 2 hT0
    have h2 : Nat.log 2 T < 2 ^ Nat.log 2 T := Nat.lt_two_pow_self
    omega
  · have h1 : ((2 ^ Nat.log 2 T : ℕ) : ℝ) ≤ T := by exact_mod_cast Nat.pow_log_le_self 2 hT0
    have h2 := Real.log_le_log (by positivity) h1
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h2
    have h3 := Real.log_two_gt_d9
    have h4 : (0 : ℝ) ≤ Nat.log 2 T := Nat.cast_nonneg _
    have h5 := mul_le_mul_of_nonneg_left h3.le h4
    push_cast
    linarith

/-- The reads of a screen at horizon `T`: `m = ⌈4 log(700 T⁴)⌉` has `e^{-m/4} ≤ 1/(700 T⁴)`, `1 ≤ m`,
`m ≤ 29 + 16 log T` (from `log 700 < 7`). -/
lemma nReads_spec {T : ℕ} (hT : 2 ≤ T) :
    exp (-(⌈4 * log (700 * (T : ℝ) ^ 4)⌉₊ : ℝ) / 4) ≤ 1 / (700 * (T : ℝ) ^ 4) ∧
      1 ≤ ⌈4 * log (700 * (T : ℝ) ^ 4)⌉₊ ∧
      (⌈4 * log (700 * (T : ℝ) ^ 4)⌉₊ : ℝ) ≤ 29 + 16 * log T := by
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hTr : (0 : ℝ) < T := by linarith
  have hpos : (0 : ℝ) < 700 * (T : ℝ) ^ 4 := by positivity
  have hlog : log (700 * (T : ℝ) ^ 4) = log 700 + 4 * log T := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have hlogT : 0 ≤ log (T : ℝ) := Real.log_nonneg hT1
  have hl700 : 0 < log (700 : ℝ) := Real.log_pos (by norm_num)
  have hl700' : log (700 : ℝ) < 7 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num), show (7 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
    have he := Real.exp_one_gt_d9
    calc (700 : ℝ) < 2.7182818283 ^ 7 := by norm_num
      _ < exp 1 ^ 7 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have hc := Nat.le_ceil (4 * log (700 * (T : ℝ) ^ 4))
    calc exp (-(⌈4 * log (700 * (T : ℝ) ^ 4)⌉₊ : ℝ) / 4) ≤ exp (-log (700 * (T : ℝ) ^ 4)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = 1 / (700 * (T : ℝ) ^ 4) := by rw [Real.exp_neg, Real.exp_log hpos, one_div]
  · exact Nat.ceil_pos.2 (by rw [hlog]; positivity)
  · have hc := Nat.ceil_lt_add_one (show 0 ≤ 4 * log (700 * (T : ℝ) ^ 4) by rw [hlog]; positivity)
    linarith [hlog, hc]


/-- The bill of the scales, the failures and the exploitation: at most `19 √(3AT)`. -/
lemma bill_total_le {T : ℕ} (hT : 2 ≤ T) {A : ℝ} (hA1 : 1 ≤ A) {J : ℕ}
    (hJ : (T : ℝ) ≤ 3 * A * ((4 / 3 : ℝ) ^ J) ^ 2) (hJmin : ∀ j < J, 3 * A * ((4 / 3 : ℝ) ^ j) ^ 2 < T)
    (hJ4 : J ≤ 4 * T) :
    A * ∑ j ∈ Finset.range J, (4 / 3 : ℝ) ^ j + J * (2 * T * (2 / (T : ℝ) ^ 2)) + T * ((4 / 3 : ℝ) ^ J)⁻¹ ≤
      19 * √(3 * A * T) := by
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hTne : (T : ℝ) ≠ 0 := hT0.ne'
  have hexpl := scale_explore_le (by linarith) hJmin
  have hexpt := scale_exploit_le hJ
  have hfr : (J : ℝ) * (2 * T * (2 / (T : ℝ) ^ 2)) ≤ 16 := by
    have hJr : (J : ℝ) ≤ 4 * T := by exact_mod_cast hJ4
    have e : 2 * (T : ℝ) * (2 / (T : ℝ) ^ 2) = 4 / T := by field_simp; ring
    rw [e, ← mul_div_assoc, div_le_iff₀ hT0]
    linarith
  have hAT : 2 ≤ A * T := by nlinarith
  have hr1 : 1 ≤ √(3 * A * T) := Real.one_le_sqrt.2 (by linarith)
  linarith

/-- The root of the bill in the final form. -/
lemma bill_root_le {T : ℕ} {Cp Λ Db : ℝ} {M m : ℕ} (s : ℕ) (hCp0 : 0 ≤ Cp) (hΛ1 : 1 ≤ Λ)
    (hDb : 1 ≤ Db) (hM21 : (M : ℝ) ≤ 21 * Λ) (hm45 : (m : ℝ) ≤ 45 * Λ) :
    √(3 * ((M : ℝ) * (Cp * Db ^ 2 * Λ ^ s + 1 + 3168 * m)) * T) ≤
      8 * √(Cp + 142561) * Db * Λ ^ (s + 2) * √(T : ℝ) := by
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hK0 : 0 ≤ Cp + 142561 := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  have hQ : Λ ^ s ≤ Λ ^ (s + 1) := pow_le_pow_right₀ hΛ1 (Nat.le_succ s)
  have hQ1 : Λ ≤ Λ ^ (s + 1) := by
    calc Λ = Λ ^ 1 := (pow_one Λ).symm
      _ ≤ Λ ^ (s + 1) := pow_le_pow_right₀ hΛ1 (by omega)
  have hQ0 : 1 ≤ Λ ^ (s + 1) := one_le_pow₀ hΛ1
  have hP1 : 1 ≤ Db ^ 2 := one_le_pow₀ hDb
  have hin : Cp * Db ^ 2 * Λ ^ s + 1 + 3168 * m ≤ (Cp + 142561) * Db ^ 2 * Λ ^ (s + 1) := by
    have k1 := mul_le_mul_of_nonneg_left hQ (mul_nonneg hCp0 (sq_nonneg Db))
    have k2 := mul_le_mul_of_nonneg_right hP1 (by linarith : (0 : ℝ) ≤ Λ ^ (s + 1))
    linarith
  have hAle : (M : ℝ) * (Cp * Db ^ 2 * Λ ^ s + 1 + 3168 * m) ≤
      21 * (Cp + 142561) * Db ^ 2 * Λ ^ (s + 2) := by
    have h0 : 0 ≤ Cp * Db ^ 2 * Λ ^ s + 1 + 3168 * m := by
      have := mul_nonneg (mul_nonneg hCp0 (sq_nonneg Db)) (pow_nonneg hΛ0 s)
      have := Nat.cast_nonneg (α := ℝ) m
      linarith
    have := mul_le_mul hM21 hin h0 (by linarith)
    rw [pow_succ Λ (s + 1)]
    linarith
  have hΛ2 : Λ ^ (s + 2) ≤ (Λ ^ (s + 2)) ^ 2 := by
    have h := one_le_pow₀ (n := s + 2) hΛ1
    calc Λ ^ (s + 2) = Λ ^ (s + 2) * 1 := (mul_one _).symm
      _ ≤ Λ ^ (s + 2) * Λ ^ (s + 2) := mul_le_mul_of_nonneg_left h (pow_nonneg hΛ0 _)
      _ = (Λ ^ (s + 2)) ^ 2 := (sq _).symm
  have hR0 : 0 ≤ 8 * √(Cp + 142561) * Db * Λ ^ (s + 2) * √(T : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith))
      (pow_nonneg hΛ0 _)) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hR0]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hK0, Real.sq_sqrt hT0]
  have hc0 : (0 : ℝ) ≤ 64 * (Cp + 142561) * Db ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hK0) (sq_nonneg Db)
  have k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ2 hc0) hT0
  have k' := mul_le_mul_of_nonneg_right hAle (by linarith : (0 : ℝ) ≤ 3 * T)
  have hnn : 0 ≤ (Cp + 142561) * Db ^ 2 * Λ ^ (s + 2) * T :=
    mul_nonneg (mul_nonneg (mul_nonneg hK0 (sq_nonneg Db)) (pow_nonneg hΛ0 _)) hT0
  linarith

/-- The confidence of a screen at a scale `G = 1 / y` with `y ≤ T`. -/
lemma stage_delta_le {T : ℕ} (hT : 2 ≤ T) {y e : ℝ} (hy0 : 0 < y) (hy : y ≤ T) (he0 : 0 ≤ e)
    (he : e * (700 * (T : ℝ) ^ 4) ≤ 1) : 36 / y⁻¹ * e ≤ y⁻¹ := by
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  rw [div_inv_eq_mul, ← one_div, le_div_iff₀ hy0]
  have hyy : y * y ≤ T * T := mul_le_mul hy hy hy0.le hT0.le
  have k := mul_le_mul_of_nonneg_right hyy (by positivity : (0 : ℝ) ≤ 36 * e)
  have hT4 : (4 : ℝ) ≤ T * T := by nlinarith
  have k2 := mul_le_mul_of_nonneg_left hT4 (by positivity : (0 : ℝ) ≤ e * (T * T))
  nlinarith

/-- The failure of a boosted stage at a scale `G = 1 / y` with `y ≤ T`. -/
lemma stage_fail_le {T M : ℕ} (hT : 2 ≤ T) {y e : ℝ} (hy0 : 0 < y) (hy : y ≤ T) (he0 : 0 ≤ e)
    (he : e * (700 * (T : ℝ) ^ 4) ≤ 1) (hMT : (M : ℝ) ≤ 7 * T) (hM4 : (4 / 5 : ℝ) ^ M ≤ 1 / (T : ℝ) ^ 2) :
    M * (36 / y⁻¹ * e) + (4 / 5) ^ M ≤ 2 / (T : ℝ) ^ 2 := by
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hMy : (M : ℝ) * y ≤ 7 * T * T := mul_le_mul hMT hy hy0.le (by positivity)
  have k := mul_le_mul_of_nonneg_right hMy (by positivity : (0 : ℝ) ≤ 36 * e)
  have he2 : 36 * (7 * T * T) * e ≤ 1 / (T : ℝ) ^ 2 := by
    have hT4 : 0 ≤ e * (T : ℝ) ^ 4 := by positivity
    rw [le_div_iff₀ (by positivity)]; nlinarith
  rw [div_inv_eq_mul, show (2 : ℝ) / (T : ℝ) ^ 2 = 1 / (T : ℝ) ^ 2 + 1 / (T : ℝ) ^ 2 by ring]
  nlinarith

end Scales

/-- The online policy at horizon `T` in dimension `D`, from an octave bound: a machine whose first `T` plays cost at
most `152 √(max C 0 + 142561) D^b √T log^{s+2}(2DT)` against every loss of `LossB D` under every noise of the
class N3. -/
theorem exists_machine_of_octaveBound {b C : ℝ} {s : ℕ} (hb : 0 ≤ b) (hO : OctaveBoundN b C s) {D : ℕ}
    (hD : 1 ≤ D) {T : ℕ} (hT : 2 ≤ T) :
    ∃ Mc : Machine (Euc D) Unit (Euc D), ∀ f ∈ LossB D, ∀ N ∈ noiseN3, Mc.elvalN N (physOracle f) (physBill f) T () ≤
      ENNReal.ofReal (152 * √(max C 0 + 142561) * (D : ℝ) ^ b * √(T : ℝ) * log (2 * D * T) ^ (s + 2)) := by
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
  -- the constants
  obtain ⟨Cp, hCp⟩ : ∃ Cp, Cp = max C 0 := ⟨_, rfl⟩
  have hCp0 : 0 ≤ Cp := hCp ▸ le_max_right _ _
  have hCCp : C ≤ Cp := hCp ▸ le_max_left _ _
  obtain ⟨hM4, hMT, hMlog⟩ := nRounds_spec hT
  obtain ⟨M, hM⟩ : ∃ M, M = nRounds T := ⟨_, rfl⟩
  rw [← hM] at hM4 hMT hMlog
  have hM1 : 1 ≤ M := by rw [hM]; unfold nRounds; omega
  have hMTr : (M : ℝ) ≤ 7 * T := by exact_mod_cast hMT
  have hM21 : (M : ℝ) ≤ 21 * Λ := by linarith
  obtain ⟨hme, hm1, hmlog⟩ := nReads_spec hT
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈4 * log (700 * (T : ℝ) ^ 4)⌉₊ := ⟨_, rfl⟩
  rw [← hm] at hme hm1 hmlog
  have hm45 : (m : ℝ) ≤ 45 * Λ := by linarith
  obtain ⟨e, he⟩ : ∃ e, e = exp (-(m : ℝ) / 4) := ⟨_, rfl⟩
  rw [← he] at hme
  have he0 : 0 ≤ e := he ▸ (exp_pos _).le
  have he' : e * (700 * (T : ℝ) ^ 4) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hme
  have hDb : 1 ≤ (D : ℝ) ^ b := Real.one_le_rpow hDr hb
  have h2b : (D : ℝ) ^ (2 * b) = ((D : ℝ) ^ b) ^ 2 := by
    rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_two]
  obtain ⟨A, hA⟩ : ∃ A, A = (M : ℝ) * (Cp * ((D : ℝ) ^ b) ^ 2 * Λ ^ s + 1 + 3168 * m) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    have h0 : 0 ≤ Cp * ((D : ℝ) ^ b) ^ 2 * Λ ^ s := by positivity
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    rw [hA]
    nlinarith
  -- the number of scales
  have hex := exists_scale (T : ℝ) (3 * A) (by positivity)
  have hJ : (T : ℝ) ≤ 3 * A * ((4 / 3 : ℝ) ^ Nat.find hex) ^ 2 := Nat.find_spec hex
  have hJmin : ∀ j < Nat.find hex, 3 * A * ((4 / 3 : ℝ) ^ j) ^ 2 < T :=
    fun j hj => lt_of_not_ge (Nat.find_min hex hj)
  have hJle : ∀ j, (T : ℝ) ≤ 3 * A * ((4 / 3 : ℝ) ^ j) ^ 2 → Nat.find hex ≤ j :=
    fun j hj => Nat.find_min' hex hj
  obtain ⟨J, hJdef⟩ : ∃ J, J = Nat.find hex := ⟨_, rfl⟩
  rw [← hJdef] at hJ hJmin hJle
  have hHJ : (4 / 3 : ℝ) ^ J ≤ T := scale_le_T hT (by linarith) hJmin
  have hJ4 : J ≤ 4 * T := scale_count_le (by linarith) hJle
  have hHj : ∀ j ≤ J, (4 / 3 : ℝ) ^ j ≤ T := fun j hj =>
    (pow_le_pow_right₀ (by norm_num) hj).trans hHJ
  -- the scales
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ, G = fun j => ((4 / 3 : ℝ) ^ j)⁻¹ := ⟨_, rfl⟩
  have hGj : ∀ j, G j = ((4 / 3 : ℝ) ^ j)⁻¹ := fun j => by rw [hG]
  have hGpos : ∀ j, 0 < G j := fun j => by rw [hGj]; positivity
  have hG1 : ∀ j, G j ≤ 1 := fun j => by rw [hGj]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hGsucc : ∀ j, G (j + 1) = 3 / 4 * G j := fun j => by
    rw [hGj, hGj, pow_succ, mul_inv]; ring
  have h2DG : ∀ j, 2 * (D : ℝ) / G j = 2 * D * (4 / 3 : ℝ) ^ j := fun j => by
    rw [hGj, div_inv_eq_mul]
  -- the octave price at each scale
  have hlog0 : ∀ j, 0 ≤ log (2 * (D : ℝ) / G j) := fun j => by
    rw [h2DG]
    have := one_le_pow₀ (n := j) (by norm_num : (1 : ℝ) ≤ 4 / 3)
    exact Real.log_nonneg (by nlinarith)
  have hlogle : ∀ j ≤ J, log (2 * (D : ℝ) / G j) ≤ Λ := fun j hj => by
    rw [h2DG, hΛ]
    have := hHj j hj
    exact Real.log_le_log (by positivity) (by nlinarith)
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℝ, X = fun j => Cp * (D : ℝ) ^ (2 * b) * log (2 * (D : ℝ) / G j) ^ s := ⟨_, rfl⟩
  have hXj : ∀ j, X j = Cp * (D : ℝ) ^ (2 * b) * log (2 * (D : ℝ) / G j) ^ s := fun j => by rw [hX]
  have hX0 : ∀ j, 0 ≤ X j := fun j => by
    rw [hXj]; exact mul_nonneg (mul_nonneg hCp0 (by positivity)) (pow_nonneg (hlog0 j) s)
  have hXle : ∀ j ≤ J, X j ≤ Cp * ((D : ℝ) ^ b) ^ 2 * Λ ^ s := fun j hj => by
    rw [hXj, h2b]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hlog0 j) (hlogle j hj) s) (by positivity)
  have hstage : ∀ j, ∃ S : Stage D, OctaveSucceedsN D (G j) S ∧ ∀ f ∈ LossB D, ∀ Q ∈ noiseN3, ∀ c : Euc D,
      excess f c ≤ G j → S.ecostN Q (physOracle f) (physBill f) c ≤ ENNReal.ofReal ((X j + 1) / G j) := fun j =>
    exists_stage_of_octavePrice_le (hGpos j) (hX0 j) ((hO D hD (G j) (hGpos j) (hG1 j)).trans
      (ENNReal.ofReal_le_ofReal (by
        rw [hXj]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCCp (by positivity))
          (pow_nonneg (hlog0 j) s))))
  choose stg hsucc hcost using hstage
  refine ⟨(Machine.chain J fun j => boostStage (stg j) (G j) m M).comap (fun _ : Unit => (0 : Euc D))
    measurable_const, fun f hf Q hQ => ?_⟩
  rw [Machine.elvalN_comap]
  have hℓ := LossB.measurable_physOracle hf
  have hbm := LossB.measurable_physBill hf
  have hexc : Measurable (excess f) := hℓ.sub_const _
  have key := Machine.elvalN_chain_le shiftClosed_noiseN3 hℓ hbm (LossB.physBill_le_two hf) T
    (ENNReal.ofReal (2 / (T : ℝ) ^ 2)) (ENNReal.ofReal (T * G J)) J (fun j => boostStage (stg j) (G j) m M)
    (fun j => {x | excess f x ≤ G j}) (fun j => ENNReal.ofReal (A * (4 / 3 : ℝ) ^ j))
    (fun j => measurableSet_le hexc measurable_const) ?_ ?_ Q hQ 0 ?_
  · refine key.trans ?_
    have hsum : ∑ j ∈ Finset.range J, ENNReal.ofReal (A * (4 / 3 : ℝ) ^ j) =
        ENNReal.ofReal (A * ∑ j ∈ Finset.range J, (4 / 3 : ℝ) ^ j) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
    have hfail : (J : ENNReal) * (2 * T * ENNReal.ofReal (2 / (T : ℝ) ^ 2)) =
        ENNReal.ofReal (J * (2 * T * (2 / (T : ℝ) ^ 2))) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    have hs0 : 0 ≤ A * ∑ j ∈ Finset.range J, (4 / 3 : ℝ) ^ j :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun j _ => by positivity)
    have hf0 : (0 : ℝ) ≤ J * (2 * T * (2 / (T : ℝ) ^ 2)) := by positivity
    have hGJ0 : (0 : ℝ) ≤ T * G J := mul_nonneg hT0.le (hGpos J).le
    rw [hsum, hfail, ← ENNReal.ofReal_add hs0 hf0, ← ENNReal.ofReal_add (add_nonneg hs0 hf0) hGJ0]
    refine ENNReal.ofReal_le_ofReal ?_
    have htot := bill_total_le hT hA1 hJ hJmin hJ4
    have hroot := bill_root_le (T := T) s hCp0 hΛ1 hDb hM21 hm45
    rw [← hA] at hroot
    rw [hGj, ← hCp, ← hΛ]
    calc _ ≤ 19 * √(3 * A * T) := htot
      _ ≤ 19 * (8 * √(Cp + 142561) * (D : ℝ) ^ b * Λ ^ (s + 2) * √(T : ℝ)) := by linarith
      _ = _ := by ring
  · -- each stage
    intro j hj Q' hQ' c hc
    have hc' : excess f c ≤ G j := hc
    have hjJ : j ≤ J := hj.le
    have hy := hHj j hjJ
    have hy0 : (0 : ℝ) < (4 / 3 : ℝ) ^ j := by positivity
    have hδ : 36 / G j * exp (-(m : ℝ) / 4) ≤ G j := by
      rw [← he, hGj]; exact stage_delta_le hT hy0 hy he0 he'
    obtain ⟨h1, h2⟩ := boostStage_spec (hGpos j) (hG1 j) (hsucc j) (hcost j) (hX0 j) hm1 hδ M hf hQ' hc'
    refine ⟨h1.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
    · rw [hGj, div_inv_eq_mul, hA]
      have := mul_le_mul_of_nonneg_left (hXle j hjJ) (mul_nonneg (Nat.cast_nonneg M) hy0.le)
      linarith
    · have hset : {x | excess f x ≤ G (j + 1)} = {y | excess f y ≤ 3 / 4 * G j} := by rw [hGsucc]
      show (boostStage (stg j) (G j) m M).olawN Q' (physOracle f) c {x | excess f x ≤ G (j + 1)}ᶜ ≤ _
      rw [hset]
      refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← he, hGj]
      exact stage_fail_le hT hy0 hy he0 he' hMTr hM4
  · -- the exploitation of the last centre
    intro c hc
    have hc' : excess f c ≤ G J := hc
    unfold physBill
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg _))
  · -- the start
    show excess f 0 ≤ G 0
    rw [hGj, pow_zero, inv_one]
    exact LossB.excess_zero_le_one hf

/-- The equivalence, direction octave to regret: an octave bound with exponent `b ≥ 0` gives the regret bound of the
frozen theorem with exponent `b`. -/
theorem regretBound_of_octaveBound {b C : ℝ} {s : ℕ} (hb : 0 ≤ b) (hO : OctaveBoundN b C s) :
    RegretBoundWith b (152 * √(max C 0 + 142561)) (s + 2) := by
  intro D hD n hn
  obtain ⟨Mc, hMc⟩ := exists_machine_of_octaveBound hb hO hD hn
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact learner_of_machine Mc n hMc (mul_nonneg (by positivity)
    (pow_nonneg (Real.log_nonneg (by nlinarith)) _))

end BcoDim
