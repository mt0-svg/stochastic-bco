/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic

/-!
# The collection step of Lemma "Item 4 for random losses"

`item4_arith`: the real inequality that collects the bounds of Lemma "Item 4 for random losses" on the gap `U` between `x̃` and `x̂`
over the second half of a stage. With `ρ = 1 - a` the contraction of a step, `1 - ρ² ≥ a` and `ρ² ≤ 1`: the
pathwise bound `(1 - ρ²) U ≤ 2 S + Q`, the cross term `S ≤ (1 - ρ²) U/4 + 2 c (1 - a)² L/(1 - ρ²)` and the bounds on
`Q`, `C`, `Y` give `U/b ≤ (hν/a) (12 n μ + (3/16) n L/b) + 8 c L/(a b) + 8 c L/(a² b)`. In the stage, `hν = 2h'ν`,
`c = 2h'ν τ²`, `a = (2T_B)⁻¹`, and the right side is `ratio₄² · 8γνn/B₀` (BcoDim/Field/Stage/Spec.lean).
-/

@[expose] public section

namespace BcoDim.Stage.N3

/-- **The collection step of Lemma "Item 4 for random losses".** -/
theorem item4_arith {a U S Q C Y L n hnu b cb2 μ : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hcb : 0 < cb2) (hU : 0 ≤ U)
    (hL : 0 ≤ L) (hn : 0 ≤ n) (hhnu : 0 ≤ hnu) (hb : 0 < b)
    (h1 : (1 - (1 - a) ^ 2) * U ≤ 2 * S + Q)
    (h2 : S ≤ (1 - (1 - a) ^ 2) * U / 4 + 2 * cb2 * (1 - a) ^ 2 * L / (1 - (1 - a) ^ 2))
    (h3 : Q ≤ 3 / 2 * n * C + 4 * cb2 * L) (h4 : C ≤ hnu * Y) (h5 : Y ≤ 4 * b * μ + L / 16) :
    U / b ≤ hnu / a * (12 * n * μ + 3 / 16 * n * L / b) + 8 * cb2 * L / (a * b) + 8 * cb2 * L / (a ^ 2 * b) := by
  set r := 1 - (1 - a) ^ 2 with hrdef
  have hr : a ≤ r := by rw [hrdef]; nlinarith
  have hrpos : 0 < r := lt_of_lt_of_le ha0 hr
  have hq : (1 - a) ^ 2 ≤ 1 := by nlinarith
  have hS' : 2 * cb2 * (1 - a) ^ 2 * L / r ≤ 2 * cb2 * L / a := by
    rw [div_le_div_iff₀ hrpos ha0]
    have h0 : 0 ≤ 2 * cb2 * L := by positivity
    have : (1 - a) ^ 2 * a ≤ r := le_trans (by nlinarith) hr
    nlinarith
  set B := 4 * cb2 * L / a + (3 / 2 * n * (hnu * (4 * b * μ + L / 16)) + 4 * cb2 * L) with hB
  have hC' : C ≤ hnu * (4 * b * μ + L / 16) := h4.trans (mul_le_mul_of_nonneg_left h5 hhnu)
  have hQ' : Q ≤ 3 / 2 * n * (hnu * (4 * b * μ + L / 16)) + 4 * cb2 * L := by
    have : 3 / 2 * n * C ≤ 3 / 2 * n * (hnu * (4 * b * μ + L / 16)) :=
      mul_le_mul_of_nonneg_left hC' (by positivity)
    linarith
  have key : r * U / 2 ≤ B := by
    have e : 4 * cb2 * L / a = 2 * (2 * cb2 * L / a) := by ring
    rw [hB, e]
    linarith
  have hB0 : 0 ≤ B := le_trans (by positivity) key
  have hU' : U ≤ 2 / a * B := by
    calc U = 2 / r * (r * U / 2) := by field_simp
      _ ≤ 2 / r * B := mul_le_mul_of_nonneg_left key (by positivity)
      _ ≤ 2 / a * B := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) ha0 hr) hB0
  rw [div_le_iff₀ hb]
  calc U ≤ 2 / a * B := hU'
    _ = (hnu / a * (12 * n * μ + 3 / 16 * n * L / b) + 8 * cb2 * L / (a * b) + 8 * cb2 * L / (a ^ 2 * b)) * b := by
      rw [hB]
      field_simp
      ring

end BcoDim.Stage.N3
