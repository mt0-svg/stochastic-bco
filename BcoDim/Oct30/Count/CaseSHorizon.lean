/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-!
# Lemma 7.7 of the paper, Case S: the horizon of Lemma 7.6 of the paper

The horizon `T_L` of Lemma 7.6 of the paper, at which the mean regret of the
black box is at most a given `ε` (there `ε = κ₃ G'/(80 c_φ)`), for a black box of regret
`C D^{3/2} T^{1/2} log^s(2DT)` over its first `T` plays (`RegThreeHalvesN`).

* `hT D C ε Λ s = max(2, ⌈(C D^{3/2} Λ^s/ε)²⌉)`; `hT_ok`: the regret is at most `ε T` once `log(2DT) ≤ Λ`;
  `mul_hT_le`: `ε T ≤ (C D^{3/2} Λ^s)²/ε + 2 ε`, the bill of one repetition.
* `hLam s Y = 16 (s + 1)² (log Y + 1)`; `log_hT_le`: `log(2DT) ≤ Λ` at `Λ = hLam s Y` for every `Y` with `D ≤ Y`,
  `C ≤ Y` and `1 ≤ ε Y`.
-/

open Real

namespace BcoDim.Oct30.Count

/-- The horizon of Lemma 7.6 of the paper, `max(2, ⌈(C D^{3/2} Λ^s/ε)²⌉)`. -/
noncomputable def hT (D : ℕ) (C ε Λ : ℝ) (s : ℕ) : ℕ :=
  max 2 ⌈(C * (D : ℝ) ^ (3 / 2 : ℝ) * Λ ^ s / ε) ^ 2⌉₊

variable {D : ℕ} {C ε Λ : ℝ} {s : ℕ}

lemma two_le_hT : 2 ≤ hT D C ε Λ s := le_max_left _ _

lemma hT_ge : (C * (D : ℝ) ^ (3 / 2 : ℝ) * Λ ^ s / ε) ^ 2 ≤ hT D C ε Λ s := by
  have h : ⌈(C * (D : ℝ) ^ (3 / 2 : ℝ) * Λ ^ s / ε) ^ 2⌉₊ ≤ hT D C ε Λ s := le_max_right _ _
  exact (Nat.le_ceil _).trans (by exact_mod_cast h)

lemma hT_le : (hT D C ε Λ s : ℝ) ≤ (C * (D : ℝ) ^ (3 / 2 : ℝ) * Λ ^ s / ε) ^ 2 + 2 := by
  unfold hT
  rw [Nat.cast_max]
  refine max_le (by push_cast; nlinarith [sq_nonneg (C * (D : ℝ) ^ (3 / 2 : ℝ) * Λ ^ s / ε)]) ?_
  have := Nat.ceil_lt_add_one (sq_nonneg (C * (D : ℝ) ^ (3 / 2 : ℝ) * Λ ^ s / ε))
  linarith

/-- The bill of the horizon: `ε T ≤ (C D^{3/2} Λ^s)²/ε + 2 ε`. -/
lemma mul_hT_le (hε : 0 < ε) :
    ε * hT D C ε Λ s ≤ (C * (D : ℝ) ^ (3 / 2 : ℝ) * Λ ^ s) ^ 2 / ε + 2 * ε := by
  have h := mul_le_mul_of_nonneg_left (hT_le (D := D) (C := C) (ε := ε) (Λ := Λ) (s := s)) hε.le
  calc ε * hT D C ε Λ s ≤ ε * ((C * (D : ℝ) ^ (3 / 2 : ℝ) * Λ ^ s / ε) ^ 2 + 2) := h
    _ = (C * (D : ℝ) ^ (3 / 2 : ℝ) * Λ ^ s) ^ 2 / ε + 2 * ε := by field_simp
    _ ≤ _ := le_rfl

/-- At the horizon the regret `C D^{3/2} T^{1/2} log^s(2DT)` is at most `ε T`, once `log(2DT) ≤ Λ`. -/
lemma hT_ok (hD : 1 ≤ D) (hC : 0 ≤ C) (hε : 0 < ε) (hlog : log (2 * D * hT D C ε Λ s) ≤ Λ) :
    C * (D : ℝ) ^ (3 / 2 : ℝ) * √(hT D C ε Λ s : ℝ) * log (2 * D * hT D C ε Λ s) ^ s ≤
      ε * hT D C ε Λ s := by
  set T : ℝ := (hT D C ε Λ s : ℝ) with hTdef
  have hT2 : (2 : ℝ) ≤ T := by rw [hTdef]; exact_mod_cast two_le_hT
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hL0 : 0 ≤ log (2 * D * T) := Real.log_nonneg (by nlinarith)
  have hΛ0 : 0 ≤ Λ := hL0.trans hlog
  have hP0 : 0 ≤ C * (D : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have hsq : √T * √T = T := Real.mul_self_sqrt (by linarith)
  have hroot : C * (D : ℝ) ^ (3 / 2 : ℝ) * Λ ^ s / ε ≤ √T := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ C * (D : ℝ) ^ (3 / 2 : ℝ) * Λ ^ s / ε)]
    exact Real.sqrt_le_sqrt hT_ge
  have hroot' : C * (D : ℝ) ^ (3 / 2 : ℝ) * Λ ^ s ≤ ε * √T := by
    rw [div_le_iff₀ hε] at hroot
    linarith
  calc C * (D : ℝ) ^ (3 / 2 : ℝ) * √T * log (2 * D * T) ^ s
      ≤ C * (D : ℝ) ^ (3 / 2 : ℝ) * √T * Λ ^ s := by
        gcongr
    _ = (C * (D : ℝ) ^ (3 / 2 : ℝ) * Λ ^ s) * √T := by ring
    _ ≤ (ε * √T) * √T := mul_le_mul_of_nonneg_right hroot' (Real.sqrt_nonneg _)
    _ = ε * T := by rw [mul_assoc, hsq]

/-- `hT_ok` in `ℝ≥0∞`, the form `RegThreeHalvesN` gives. -/
lemma hT_ok' (hD : 1 ≤ D) (hC : 0 ≤ C) (hε : 0 < ε) (hlog : log (2 * D * hT D C ε Λ s) ≤ Λ) :
    ENNReal.ofReal (C * (D : ℝ) ^ (3 / 2 : ℝ) * √(hT D C ε Λ s : ℝ) * log (2 * D * hT D C ε Λ s) ^ s) ≤
      ENNReal.ofReal (ε * hT D C ε Λ s) :=
  ENNReal.ofReal_le_ofReal (hT_ok hD hC hε hlog)

/-- The level of the logarithm, `Λ = 16 (s + 1)² (log Y + 1)`. -/
noncomputable def hLam (s : ℕ) (Y : ℝ) : ℝ := 16 * ((s : ℝ) + 1) ^ 2 * (log Y + 1)

/-- `log(2DT) ≤ Λ` at the horizon, for `Λ = hLam s Y` and every `Y` with `D ≤ Y`, `C ≤ Y` and `1 ≤ ε Y`. -/
lemma log_hT_le (hD : 1 ≤ D) (hC : 0 ≤ C) (hε : 0 < ε) {Y : ℝ} (hDY : (D : ℝ) ≤ Y) (hCY : C ≤ Y)
    (hεY : 1 ≤ ε * Y) : log (2 * D * hT D C ε (hLam s Y) s) ≤ hLam s Y := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 16 * ((s : ℝ) + 1) ^ 2 := ⟨_, rfl⟩
  set Λ' := hLam s Y with hΛ'
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hY1 : 1 ≤ Y := hD1.trans hDY
  have hY0 : 0 < Y := by linarith
  have hlY : 0 ≤ log Y := Real.log_nonneg hY1
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hm1 : 1 ≤ m := by rw [hm]; nlinarith
  have hΛm : Λ' = m * (log Y + 1) := by rw [hΛ', hm]; rfl
  have hΛ0 : 0 ≤ Λ' := by rw [hΛm]; positivity
  have hΛY : Λ' ≤ m * Y := by
    rw [hΛm]
    have := Real.log_le_sub_one_of_pos hY0
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hiε : 1 / ε ≤ Y := by rw [div_le_iff₀ hε]; linarith
  -- the horizon is at most `3 m^{2s} Y^{7 + 2s}`
  have hD3 : ((D : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ Y ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    exact pow_le_pow_left₀ (by positivity) hDY 3
  have hbase : (C * (D : ℝ) ^ (3 / 2 : ℝ) * Λ' ^ s / ε) ^ 2 ≤ m ^ (2 * s) * Y ^ (7 + 2 * s) := by
    have e1 : (C * (D : ℝ) ^ (3 / 2 : ℝ) * Λ' ^ s / ε) ^ 2 =
        C ^ 2 * ((D : ℝ) ^ (3 / 2 : ℝ)) ^ 2 * (Λ' ^ 2) ^ s * (1 / ε) ^ 2 := by
      rw [← pow_mul, mul_comm 2 s, pow_mul]; field_simp
    have e2 : m ^ (2 * s) * Y ^ (7 + 2 * s) = Y ^ 2 * Y ^ 3 * ((m * Y) ^ 2) ^ s * Y ^ 2 := by
      rw [← pow_mul, mul_pow, pow_add]; ring
    rw [e1, e2]
    have hC2 : C ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hC hCY 2
    have hΛ2 : (Λ' ^ 2) ^ s ≤ ((m * Y) ^ 2) ^ s :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hΛ0 hΛY 2) s
    have hε2 : (1 / ε) ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ (by positivity) hiε 2
    gcongr
  have hone : 1 ≤ m ^ (2 * s) * Y ^ (7 + 2 * s) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) (one_le_pow₀ hY1)
  have hT3 : (hT D C ε Λ' s : ℝ) ≤ 3 * (m ^ (2 * s) * Y ^ (7 + 2 * s)) := by
    have := hT_le (D := D) (C := C) (ε := ε) (Λ := Λ') (s := s)
    linarith
  have hpos : 0 < 2 * (D : ℝ) * hT D C ε Λ' s := by
    have : (0 : ℝ) < hT D C ε Λ' s := by exact_mod_cast (lt_of_lt_of_le (by norm_num) (two_le_hT (D := D)))
    positivity
  have hbound : 2 * (D : ℝ) * hT D C ε Λ' s ≤ 6 * m ^ (2 * s) * Y ^ (8 + 2 * s) := by
    calc 2 * (D : ℝ) * hT D C ε Λ' s ≤ 2 * Y * (3 * (m ^ (2 * s) * Y ^ (7 + 2 * s))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hDY (by norm_num)) hT3 (Nat.cast_nonneg _) (by positivity)
      _ = 6 * m ^ (2 * s) * Y ^ (8 + 2 * s) := by ring
  -- the logarithm of the bound
  have hlogm : log m ≤ 8 * s + 6 := by
    have e : m = (4 * ((s : ℝ) + 1)) ^ 2 := by rw [hm]; ring
    rw [e, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 4 * ((s : ℝ) + 1))
    push_cast
    linarith
  have hlog6 : log 6 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
    linarith
  have hlogB : log (6 * m ^ (2 * s) * Y ^ (8 + 2 * s)) =
      log 6 + ((2 * s : ℕ) : ℝ) * log m + ((8 + 2 * s : ℕ) : ℝ) * log Y := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow]
  calc log (2 * D * hT D C ε Λ' s) ≤ log (6 * m ^ (2 * s) * Y ^ (8 + 2 * s)) := Real.log_le_log hpos hbound
    _ = log 6 + ((2 * s : ℕ) : ℝ) * log m + ((8 + 2 * s : ℕ) : ℝ) * log Y := hlogB
    _ ≤ 5 + 2 * s * (8 * s + 6) + (8 + 2 * s) * log Y := by
        push_cast
        have := mul_le_mul_of_nonneg_left hlogm (by positivity : (0 : ℝ) ≤ 2 * s)
        linarith
    _ ≤ m * (log Y + 1) := by
        rw [hm]
        have h1 : (8 + 2 * (s : ℝ)) * log Y ≤ 16 * ((s : ℝ) + 1) ^ 2 * log Y :=
          mul_le_mul_of_nonneg_right (by nlinarith) hlY
        nlinarith
    _ = Λ' := hΛm.symm

end BcoDim.Oct30.Count
