/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Learner.Equivalence
public import BcoDim.Field.Learner.Compile
public import BcoDim.TheoremField
public import BcoDim.Lib.Bandit.Field.Boost
public import BcoDim.Lib.Bandit.Field.Calculus
public import BcoDim.Lib.Bandit.Field.Model
public import BcoDim.Lib.Bandit.Field.Octave
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# From the octave price to the regret, for random losses

The field form of Learner/Equivalence.lean: the direction "octave bound to regret bound" of Proposition 2.6 of the
paper, for losses drawn at random (BcoDim/TheoremField.lean). The scales, the screens, the counts and the bills of
the noise-free file are reused by name. Only the semantics of the stages change: a random loss `R : RandLoss D`
takes the place of the pair (loss `f`, noise sequence `N`), its oracle `R.oracle` observes the rounds and its mean
`R.mean` is the loss against which the excess is measured.

* `exists_machine_of_octaveBoundF`: from an octave bound `Q^F_D(G) ≤ C D^{2b} log^s(2D/G)` (`OctaveBoundF`), at horizon
  `T ≥ 2`, a machine whose first `T` plays cost at most `152 √(max C 0 + 142561) D^b √T log^{s+2}(2DT)` against every
  random loss.
* `regretBoundField_of_octaveBoundF`: for `b ≥ 1/2`, an octave bound gives `RegretBoundField b`, through
  `learner_of_machineF` (Field/Learner/Compile.lean) and the gap `4 √(D n log(2Dn)) ≤ 4 D^b √n log^{s+2}(2Dn)`
  (`gap_le_field`).
-/

open MeasureTheory ProbabilityTheory Real

open BcoDim.Lib.Bandit

namespace BcoDim

/-- The gap of the expected regret in `learner_of_machineF` against the root of the regret: for `D ≥ 1`, `b ≥ 1/2`
and `Λ ≥ 1`, `4 √(D n Λ) ≤ 4 D^b √n Λ^{s+2}`. -/
lemma gap_le_field {D n Λ b : ℝ} (s : ℕ) (hD : 1 ≤ D) (hn : 0 ≤ n) (hΛ : 1 ≤ Λ) (hb : 1 / 2 ≤ b) :
    4 * √(D * n * Λ) ≤ 4 * (D ^ b * √n * Λ ^ (s + 2)) := by
  have hD0 : 0 ≤ D := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  have hsD : √D ≤ D ^ b := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hD hb
  have hsΛ : √Λ ≤ Λ ^ (s + 2) := by
    have h1 : √Λ ≤ Λ := by
      calc √Λ ≤ √(Λ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = Λ := Real.sqrt_sq hΛ0
    have h2 : Λ ≤ Λ ^ (s + 2) := by
      calc Λ = Λ ^ 1 := (pow_one Λ).symm
        _ ≤ Λ ^ (s + 2) := pow_le_pow_right₀ hΛ (by omega)
    exact h1.trans h2
  rw [Real.sqrt_mul (mul_nonneg hD0 hn), Real.sqrt_mul hD0]
  have k := mul_le_mul (mul_le_mul_of_nonneg_right hsD (Real.sqrt_nonneg n)) hsΛ (Real.sqrt_nonneg Λ)
    (mul_nonneg (Real.rpow_nonneg hD0 b) (Real.sqrt_nonneg n))
  linarith

/-- The online policy at horizon `T` in dimension `D`, from an octave bound, for random losses: a machine whose first
`T` plays cost at most `152 √(max C 0 + 142561) D^b √T log^{s+2}(2DT)` against every random loss. -/
theorem exists_machine_of_octaveBoundF {b C : ℝ} {s : ℕ} (hb : 0 ≤ b) (hO : OctaveBoundF b C s) {D : ℕ}
    (hD : 1 ≤ D) {T : ℕ} (hT : 2 ≤ T) :
    ∃ Mc : Machine (Euc D) Unit (Euc D), ∀ R : RandLoss D, Mc.elvalF R.oracle (physBill R.mean) T () ≤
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
  have hstage : ∀ j, ∃ S : Stage D, OctaveSucceedsF D (G j) S ∧ ∀ R : RandLoss D, ∀ c : Euc D,
      excess R.mean c ≤ G j → S.ecostF R.oracle (physBill R.mean) c ≤ ENNReal.ofReal ((X j + 1) / G j) := fun j =>
    exists_stage_of_octavePrice_leF (hGpos j) (hX0 j) ((hO D hD (G j) (hGpos j) (hG1 j)).trans
      (ENNReal.ofReal_le_ofReal (by
        rw [hXj]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCCp (by positivity))
          (pow_nonneg (hlog0 j) s))))
  choose stg hsucc hcost using hstage
  refine ⟨(Machine.chain J fun j => boostStage (stg j) (G j) m M).comap (fun _ : Unit => (0 : Euc D))
    measurable_const, fun R => ?_⟩
  rw [Machine.elvalF_comap]
  have hexc : Measurable (excess R.mean) := measurable_excess R.mean_mem
  have hbm := LossB.measurable_physBill R.mean_mem
  have key := Machine.elvalF_chain_le (O := R.oracle) hbm (LossB.physBill_le_two R.mean_mem) T
    (ENNReal.ofReal (2 / (T : ℝ) ^ 2)) (ENNReal.ofReal (T * G J)) J (fun j => boostStage (stg j) (G j) m M)
    (fun j => {x | excess R.mean x ≤ G j}) (fun j => ENNReal.ofReal (A * (4 / 3 : ℝ) ^ j))
    (fun j => measurableSet_le hexc measurable_const) ?_ ?_ 0 ?_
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
    intro j hj c hc
    have hc' : excess R.mean c ≤ G j := hc
    have hjJ : j ≤ J := hj.le
    have hy := hHj j hjJ
    have hy0 : (0 : ℝ) < (4 / 3 : ℝ) ^ j := by positivity
    have hδ : 36 / G j * exp (-(m : ℝ) / 4) ≤ G j := by
      rw [← he, hGj]; exact stage_delta_le hT hy0 hy he0 he'
    obtain ⟨h1, h2⟩ := boostStage_specF (hGpos j) (hG1 j) (hsucc j) (hcost j) (hX0 j) hm1 hδ M R hc'
    refine ⟨h1.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
    · rw [hGj, div_inv_eq_mul, hA]
      have := mul_le_mul_of_nonneg_left (hXle j hjJ) (mul_nonneg (Nat.cast_nonneg M) hy0.le)
      linarith
    · have hset : {x | excess R.mean x ≤ G (j + 1)} = {y | excess R.mean y ≤ 3 / 4 * G j} := by rw [hGsucc]
      show (boostStage (stg j) (G j) m M).olawF R.oracle c {x | excess R.mean x ≤ G (j + 1)}ᶜ ≤ _
      rw [hset]
      refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← he, hGj]
      exact stage_fail_le hT hy0 hy he0 he' hMTr hM4
  · -- the exploitation of the last centre
    intro c hc
    have hc' : excess R.mean c ≤ G J := hc
    unfold physBill
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg _))
  · -- the start
    show excess R.mean 0 ≤ G 0
    rw [hGj, pow_zero, inv_one]
    exact LossB.excess_zero_le_one R.mean_mem

/-- The equivalence, direction octave to regret, for random losses: an octave bound with exponent `b ≥ 1/2` gives the
regret bound `RegretBoundField b` of the frozen random-loss theorem, with constant `152 √(max C 0 + 142561) + 4` and
log power `s + 2`. -/
theorem regretBoundField_of_octaveBoundF {b C : ℝ} {s : ℕ} (hb : 1 / 2 ≤ b) (hO : OctaveBoundF b C s) :
    RegretBoundField b := by
  unfold RegretBoundField
  refine ⟨152 * √(max C 0 + 142561) + 4, s + 2, fun D hD n hn => ?_⟩
  have hb0 : 0 ≤ b := by linarith
  obtain ⟨Mc, hMc⟩ := exists_machine_of_octaveBoundF hb0 hO hD hn
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hΛ1 : 1 ≤ log (2 * (D : ℝ) * n) := by
    have h := Real.log_le_log (Real.exp_pos 1)
      (show Real.exp 1 ≤ 2 * (D : ℝ) * n by have := Real.exp_one_lt_d9; nlinarith)
    rwa [Real.log_exp] at h
  have hΛ0 : 0 ≤ log (2 * (D : ℝ) * n) := by linarith
  have hgap := gap_le_field s hD1 (Nat.cast_nonneg n) hΛ1 hb
  have hB0 : 0 ≤ 152 * √(max C 0 + 142561) * (D : ℝ) ^ b * √(n : ℝ) * log (2 * (D : ℝ) * n) ^ (s + 2) :=
    mul_nonneg (by positivity) (pow_nonneg hΛ0 _)
  obtain ⟨Ω, hΩ, μ, hμ, pol, hl, h⟩ := learner_of_machineF (B := 152 * √(max C 0 + 142561) * (D : ℝ) ^ b *
    √(n : ℝ) * log (2 * (D : ℝ) * n) ^ (s + 2)) Mc hD (by omega) hMc hB0
  refine ⟨Ω, hΩ, μ, hμ, pol, hl, fun Θ hΘ P L hL => ?_⟩
  obtain ⟨hI, hR⟩ := h Θ hΘ P L hL
  refine ⟨hI, hR.trans ?_⟩
  have e : (152 * √(max C 0 + 142561) + 4) * (D : ℝ) ^ b * √(n : ℝ) * log (2 * (D : ℝ) * n) ^ (s + 2) =
      152 * √(max C 0 + 142561) * (D : ℝ) ^ b * √(n : ℝ) * log (2 * (D : ℝ) * n) ^ (s + 2) +
        4 * ((D : ℝ) ^ b * √(n : ℝ) * log (2 * (D : ℝ) * n) ^ (s + 2)) := by ring
  linarith [hgap, e]

end BcoDim
