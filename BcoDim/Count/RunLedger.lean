/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.LedgerParts
public import LMLExplore.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# The run's ledgers by frozen exponentials

A ledger with increments `Y i = X i - c i` (the increment less its mean) and deviation level `ℓ` is followed by its
frozen sum `frz ℓ Y n` (the partial sum, frozen once it exceeds `ℓ`) and by the exponential
`ledE = exp(t F_n + (K - n) B - t ℓ)`. Once a partial sum has exceeded `ℓ` the exponential is at least `1`
(`one_le_ledE`); a step whose increment has `∫ exp(tX) ≤ exp(tc + B)` does not raise its mean (`ledger_step`); and at
Chernoff's parameter `t` (`chT`, the inversion of the sub-gamma bound) its start is at most `δ/2` (`ledPot_zero_le`).

`ledPot C b v X c h n`: the exponential of the ledger of increments `X (h i) i`, means `c i`, range `b` and variance `v`
after the records `h 0, ..., h (n - 1)`, at the level `ℓ = (2 K v λ_δ)^{1/2} + bλ_δ/3`.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace ENNReal
open BcoDim.Lib

namespace BcoDim.Count

/-- One step of a ledger's exponential (`LedgerStepSpec`). -/
theorem ledger_step : LedgerStepSpec := by
  intro α _ μ X t B ℓ F c a hμ ht hB hX
  by_cases hF : ℓ < F
  · simp only [hF, ite_true]
    rw [lintegral_const]
    calc ENNReal.ofReal (Real.exp (t * F + a - t * ℓ)) * μ Set.univ
        ≤ ENNReal.ofReal (Real.exp (t * F + a - t * ℓ)) * 1 := by gcongr
      _ ≤ _ := by
        rw [mul_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
  · simp only [hF, ite_false]
    have heq : ∀ w, ENNReal.ofReal (Real.exp (t * (F + (X w - c)) + a - t * ℓ)) =
        ENNReal.ofReal (Real.exp (t * F - t * c + a - t * ℓ)) * ENNReal.ofReal (Real.exp (t * X w)) := by
      intro w
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    simp_rw [heq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ ENNReal.ofReal (Real.exp (t * F - t * c + a - t * ℓ)) * ENNReal.ofReal (Real.exp (t * c + B)) := by
          gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        ring

/-- The frozen sum of the increments `Y` at the level `ℓ`: it adds `Y n` while it is at most `ℓ` and stays put once
it exceeds `ℓ`. -/
noncomputable def frz (ℓ : ℝ) (Y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => if ℓ < frz ℓ Y n then frz ℓ Y n else frz ℓ Y n + Y n

lemma frz_congr {ℓ : ℝ} {Y Y' : ℕ → ℝ} : ∀ {n : ℕ}, (∀ i < n, Y' i = Y i) → frz ℓ Y' n = frz ℓ Y n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [frz, frz_congr (n := n) (fun i hi => h i (by omega)), h n (by omega)]

/-- The frozen sum is above its level, or it is the partial sum and every partial sum so far is at most the level. -/
lemma frz_cases (ℓ : ℝ) (Y : ℕ → ℝ) : ∀ n : ℕ, ℓ < frz ℓ Y n ∨
    (frz ℓ Y n = ∑ i ∈ range n, Y i ∧ ∀ j < n, ∑ i ∈ range (j + 1), Y i ≤ ℓ)
  | 0 => Or.inr ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | n + 1 => by
    by_cases hl0 : ℓ < frz ℓ Y n
    · left
      show ℓ < (if ℓ < frz ℓ Y n then frz ℓ Y n else frz ℓ Y n + Y n)
      rw [ite_eq_left hl0]; exact hl0
    · rcases frz_cases ℓ Y n with h | ⟨hs, hle⟩
      · exact absurd h hl0
      have hstep : frz ℓ Y (n + 1) = ∑ i ∈ range (n + 1), Y i := by
        show (if ℓ < frz ℓ Y n then frz ℓ Y n else frz ℓ Y n + Y n) = _
        rw [ite_eq_right hl0, hs, sum_range_succ]
      by_cases hl : ℓ < ∑ i ∈ range (n + 1), Y i
      · left; rw [hstep]; exact hl
      · right
        refine ⟨hstep, fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact hle j hj
        · exact not_lt.1 hl

/-- A partial sum above the level before `n` leaves the frozen sum above the level at `n`. -/
lemma lt_frz_of_lt_sum {ℓ : ℝ} {Y : ℕ → ℝ} {n j : ℕ} (hj : j < n) (hl : ℓ < ∑ i ∈ range (j + 1), Y i) :
    ℓ < frz ℓ Y n := by
  rcases frz_cases ℓ Y n with h | ⟨-, hle⟩
  · exact h
  · exact absurd (hle j hj) (not_le.2 hl)

/-- The exponential of a ledger after `n` records. -/
noncomputable def ledE (t B ℓ : ℝ) (K : ℕ) (Y : ℕ → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (t * frz ℓ Y n + ((K : ℝ) - n) * B - t * ℓ))

lemma ledE_congr {t B ℓ : ℝ} {K : ℕ} {Y Y' : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, Y' i = Y i) :
    ledE t B ℓ K Y' n = ledE t B ℓ K Y n := by
  simp only [ledE, frz_congr h]

lemma one_le_ledE {t B ℓ : ℝ} {K : ℕ} {Y : ℕ → ℝ} {n : ℕ} (ht : 0 ≤ t) (hB : 0 ≤ B) (hn : n ≤ K)
    (hl : ℓ < frz ℓ Y n) : 1 ≤ ledE t B ℓ K Y n := by
  rw [ledE, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.2
  have hK : (n : ℝ) ≤ K := by exact_mod_cast hn
  nlinarith [mul_nonneg (sub_nonneg.2 hK) hB, mul_le_mul_of_nonneg_left hl.le ht]

/-- The exponential after a record, from the frozen sum before it. -/
lemma ledE_succ {t B ℓ : ℝ} {K : ℕ} {Y Y' : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, Y' i = Y i) :
    ledE t B ℓ K Y' (n + 1) = ENNReal.ofReal (Real.exp (t * (if ℓ < frz ℓ Y n then frz ℓ Y n
      else frz ℓ Y n + Y' n) + ((K : ℝ) - (n + 1 : ℕ)) * B - t * ℓ)) := by
  simp only [ledE, frz, frz_congr h]

/-- A record with a nonpositive increment does not raise the exponential. -/
lemma ledE_succ_le {t B ℓ : ℝ} {K : ℕ} {Y Y' : ℕ → ℝ} {n : ℕ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    (h : ∀ i < n, Y' i = Y i) (hY : Y' n ≤ 0) : ledE t B ℓ K Y' (n + 1) ≤ ledE t B ℓ K Y n := by
  rw [ledE_succ h, ledE]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.2
  push_cast
  split_ifs
  · nlinarith
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos ht hY]

/-- A record drawn from `μ` (of mass at most `1`) whose increment `X - c` has `∫ exp(tX) ≤ exp(tc + B)` does not
raise the exponential's mean. -/
lemma ledE_step {α : Type} [MeasurableSpace α] (μ : Measure α) (hμ : μ Set.univ ≤ 1) {t B ℓ c : ℝ} {K : ℕ}
    {Y : ℕ → ℝ} {Yw : α → ℕ → ℝ} {Xw : α → ℝ} {n : ℕ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    (h : ∀ w, ∀ i < n, Yw w i = Y i) (hY : ∀ w, Yw w n = Xw w - c)
    (hX : ∫⁻ w, ENNReal.ofReal (Real.exp (t * Xw w)) ∂μ ≤ ENNReal.ofReal (Real.exp (t * c + B))) :
    ∫⁻ w, ledE t B ℓ K (Yw w) (n + 1) ∂μ ≤ ledE t B ℓ K Y n := by
  simp_rw [fun w => ledE_succ (t := t) (B := B) (ℓ := ℓ) (K := K) (h w), hY]
  have := ledger_step α μ Xw t B ℓ (frz ℓ Y n) c (((K : ℝ) - (n + 1 : ℕ)) * B) hμ ht hB hX
  refine this.trans (le_of_eq ?_)
  rw [ledE]
  congr 3
  push_cast
  ring

/-- The exponential after a record drawn from `μ` is measurable when the increment is. -/
lemma measurable_ledE_succ {α : Type} [MeasurableSpace α] {t B ℓ : ℝ} {K : ℕ} {Y : ℕ → ℝ}
    {Yw : α → ℕ → ℝ} {n : ℕ} (h : ∀ w, ∀ i < n, Yw w i = Y i) (hm : Measurable fun w => Yw w n) :
    Measurable fun w => ledE t B ℓ K (Yw w) (n + 1) := by
  simp_rw [fun w => ledE_succ (t := t) (B := B) (ℓ := ℓ) (K := K) (h w)]
  split_ifs
  · exact measurable_const
  · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((measurable_const.add hm).const_mul t).add_const _ |>.sub_const _))

/-- Chernoff's parameter at range `b`, variance `V` and level `L` (the inversion of the sub-gamma bound). -/
noncomputable def chT (b V L : ℝ) : ℝ :=
  if h : 0 < b ∧ 0 < V ∧ 0 < L then
    Classical.choose (Real.exists_pos_le_mul_sqrt_add_sub_mul_exp_sub_one_sub h.1 h.2.1 h.2.2)
  else 0

lemma chT_spec {b V L : ℝ} (hb : 0 < b) (hV : 0 < V) (hL : 0 < L) :
    0 < chT b V L ∧ L ≤ chT b V L * (√(2 * V * L) + b * L / 3) - V * bennettPsi b (chT b V L) := by
  have h : 0 < b ∧ 0 < V ∧ 0 < L := ⟨hb, hV, hL⟩
  simp only [chT, h, and_self, dite_true]
  exact Classical.choose_spec (Real.exists_pos_le_mul_sqrt_add_sub_mul_exp_sub_one_sub h.1 h.2.1 h.2.2)

lemma chT_nonneg (b V L : ℝ) : 0 ≤ chT b V L := by
  by_cases h : 0 < b ∧ 0 < V ∧ 0 < L
  · exact (chT_spec h.1 h.2.1 h.2.2).1.le
  · simp only [chT, h, dite_false, le_refl]

lemma bennettPsi_nonneg' (b t : ℝ) : 0 ≤ bennettPsi b t := by
  unfold bennettPsi
  apply div_nonneg
  · linarith [Real.add_one_le_exp (t * b)]
  · positivity

/-- A ledger's parameter, per-step exponent and deviation level at range `b` and variance `v` a stage. -/
noncomputable def ledT (C : CountParams) (b v : ℝ) : ℝ := chT b (C.K * v) C.lamδ

/-- The per-step exponent `B = ψ_b(t) v`. -/
noncomputable def ledB (C : CountParams) (b v : ℝ) : ℝ := bennettPsi b (ledT C b v) * v

/-- The deviation level `ℓ = (2 K v λ_δ)^{1/2} + bλ_δ/3`. -/
noncomputable def ledL (C : CountParams) (b v : ℝ) : ℝ := √(2 * (C.K * v) * C.lamδ) + b * C.lamδ / 3

lemma lamδ_pos {C : CountParams} (hC : C.Valid) : 0 < C.lamδ := by
  unfold CountParams.lamδ
  apply Real.log_pos
  rw [lt_div_iff₀ hC.δc_pos]
  linarith [hC.δc_le]

/-- The ledger's exponential at the start is at most `δ/2`. -/
lemma ledE_zero_le {C : CountParams} (hP : C.toPeelParams.Valid) (hC : C.Valid) {b v : ℝ} (hb : 0 < b)
    (hv : 0 < v) (Y : ℕ → ℝ) :
    ledE (ledT C b v) (ledB C b v) (ledL C b v) C.K Y 0 ≤ ENNReal.ofReal (C.δc / 2) := by
  have hK : (0 : ℝ) < C.K := by exact_mod_cast hP.K_pos
  have hs := chT_spec hb (mul_pos hK hv) (lamδ_pos hC)
  rw [ledE]
  apply ENNReal.ofReal_le_ofReal
  have hδ : C.δc / 2 = Real.exp (-C.lamδ) := by
    rw [Real.exp_neg, CountParams.lamδ, Real.exp_log (div_pos two_pos hC.δc_pos), inv_div]
  rw [hδ]
  apply Real.exp_le_exp.2
  simp only [frz, mul_zero, zero_add, Nat.cast_zero, sub_zero, ledB, ledL, ledT] at hs ⊢
  nlinarith [hs.2]

namespace Run

variable {E : Type}

/-- The exponential of the ledger of increments `X (h i) i`, means `c i`, range `b` and variance `v` a stage, after
the records `h 0, ..., h (n - 1)`. -/
noncomputable def ledPot (C : CountParams) (b v : ℝ) (X : Rec E → ℕ → ℝ) (c : ℕ → ℝ) (h : ℕ → Rec E) (n : ℕ) :
    ℝ≥0∞ :=
  ledE (ledT C b v) (ledB C b v) (ledL C b v) C.K (fun i => X (h i) i - c i) n

variable {C : CountParams} {b v : ℝ} {X : Rec E → ℕ → ℝ} {c : ℕ → ℝ}

lemma ledPot_congr {h h' : ℕ → Rec E} {n : ℕ} (hh : ∀ i < n, h' i = h i) :
    ledPot C b v X c h' n = ledPot C b v X c h n :=
  ledE_congr fun i hi => by simp only [hh i hi]

lemma ledPot_zero_le (hP : C.toPeelParams.Valid) (hC : C.Valid) (hb : 0 < b) (hv : 0 < v) (h : ℕ → Rec E) :
    ledPot C b v X c h 0 ≤ ENNReal.ofReal (C.δc / 2) :=
  ledE_zero_le hP hC hb hv _

/-- A ledger above its level `L` after the record `j < n ≤ K`, where `L` holds the means and the deviation level,
leaves the exponential at least `1`. -/
lemma one_le_ledPot (hv : 0 ≤ v) {h : ℕ → Rec E} {n j : ℕ} (hj : j < n) (hn : n ≤ C.K) {L : ℝ}
    (hL : ∑ i ∈ range (j + 1), c i + ledL C b v ≤ L) (hX : ¬ ∑ i ∈ range (j + 1), X (h i) i ≤ L) :
    1 ≤ ledPot C b v X c h n := by
  apply one_le_ledE (chT_nonneg _ _ _) (mul_nonneg (bennettPsi_nonneg' _ _) hv) hn
  apply lt_frz_of_lt_sum hj
  rw [sum_sub_distrib]
  linarith [not_le.1 hX]

/-- A record whose increment is at most its mean does not raise the exponential. -/
lemma ledPot_succ_le (hv : 0 ≤ v) {h h' : ℕ → Rec E} {n : ℕ} (hh : ∀ i < n, h' i = h i)
    (hX : X (h' n) n ≤ c n) : ledPot C b v X c h' (n + 1) ≤ ledPot C b v X c h n :=
  ledE_succ_le (chT_nonneg _ _ _) (mul_nonneg (bennettPsi_nonneg' _ _) hv)
    (fun i hi => by simp only [hh i hi]) (by simpa using hX)

/-- A record drawn from `μ` whose increment has `∫ exp(tX) ≤ exp(t c_n + B)` at the ledger's parameter does not
raise the exponential's mean. -/
lemma ledPot_step {α : Type} [MeasurableSpace α] (μ : Measure α) (hμ : μ Set.univ ≤ 1) (hv : 0 ≤ v)
    {h : ℕ → Rec E} {H : α → ℕ → Rec E} {n : ℕ} (hH : ∀ w, ∀ i < n, H w i = h i)
    (hX : ∫⁻ w, ENNReal.ofReal (Real.exp (ledT C b v * X (H w n) n)) ∂μ ≤
      ENNReal.ofReal (Real.exp (ledT C b v * c n + ledB C b v))) :
    ∫⁻ w, ledPot C b v X c (H w) (n + 1) ∂μ ≤ ledPot C b v X c h n :=
  ledE_step μ hμ (chT_nonneg _ _ _) (mul_nonneg (bennettPsi_nonneg' _ _) hv)
    (fun w i hi => by simp only [hH w i hi]) (fun w => rfl) hX

lemma measurable_ledPot_succ {α : Type} [MeasurableSpace α] {h : ℕ → Rec E} {H : α → ℕ → Rec E} {n : ℕ}
    (hH : ∀ w, ∀ i < n, H w i = h i) (hm : Measurable fun w => X (H w n) n) :
    Measurable fun w => ledPot C b v X c (H w) (n + 1) :=
  measurable_ledE_succ (Y := fun i => X (h i) i - c i) (fun w i hi => by simp only [hH w i hi])
    (hm.sub_const _)

end Run

end BcoDim.Count
