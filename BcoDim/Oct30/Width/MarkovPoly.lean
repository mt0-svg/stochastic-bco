/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Tactic.ComputeDegree

@[expose] public section

/-!
# Markov's inequality at an endpoint

A real polynomial `p` of degree at most `N` with `a ≤ p ≤ b` on `[0, 1/2]` has `p'(0) ≤ 2 N² (b - a)`
(`deriv_zero_le_of_bounds`): Markov's inequality at the endpoint `1` of `[-1, 1]`
(Mathlib `Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one`, `k = 1`) after the
affine change `x = (1 - u)/4`.
-/

open Polynomial

namespace BcoDim.Oct30.Width.Markov

theorem deriv_zero_le_of_bounds_of_lt {p : ℝ[X]} {N : ℕ} (hdeg : p.natDegree ≤ N) {a b : ℝ}
    (hab : a < b) (hb : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), a ≤ p.eval x ∧ p.eval x ≤ b) :
    (derivative p).eval 0 ≤ 2 * (N : ℝ) ^ 2 * (b - a) := by
  have hba : 0 < b - a := sub_pos.2 hab
  set q : ℝ[X] := C (1 / 4 : ℝ) - C (1 / 4) * X with hq
  set P : ℝ[X] := C (2 / (b - a)) * (C ((a + b) / 2) - p.comp q) with hP
  have hqdeg : q.natDegree ≤ 1 := by rw [hq]; compute_degree
  have hpq : (p.comp q).natDegree ≤ N :=
    calc (p.comp q).natDegree ≤ p.natDegree * q.natDegree := natDegree_comp_le
      _ ≤ N * 1 := Nat.mul_le_mul hdeg hqdeg
      _ = N := mul_one N
  have hPdeg : P.degree ≤ N := by
    refine degree_le_of_natDegree_le ?_
    refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le ?_ hpq))
    simp
  have hPbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |P.eval u| ≤ 1 := by
    intro u hu
    have hx : (1 / 4 - 1 / 4 * u : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := by
      constructor <;> linarith [hu.1, hu.2]
    obtain ⟨h1, h2⟩ := hb _ hx
    have e : P.eval u = 2 / (b - a) * ((a + b) / 2 - p.eval (1 / 4 - 1 / 4 * u)) := by
      simp [hP, hq, eval_comp]
    rw [e, abs_le]
    constructor
    · rw [div_mul_eq_mul_div, le_div_iff₀ hba]; linarith
    · rw [div_mul_eq_mul_div, div_le_iff₀ hba]; linarith
  have hM := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 1) (x := 1) le_rfl hPdeg hPbnd
  change (derivative P).eval 1 ≤ (derivative (Chebyshev.T ℝ (N : ℤ))).eval 1 at hM
  rw [Chebyshev.derivative_T_eval_one] at hM
  have e : (derivative P).eval 1 = (derivative p).eval 0 / (2 * (b - a)) := by
    simp only [hP, hq, derivative_mul, derivative_C, derivative_sub, derivative_comp, derivative_X,
      eval_mul, eval_sub, eval_C, eval_comp, eval_X, eval_neg, zero_mul, zero_add,
      zero_sub, mul_one, sub_self]
    field_simp
    ring
  rw [e, div_le_iff₀ (by positivity)] at hM
  push_cast at hM
  linarith

/-- **Markov at the endpoint.** `a ≤ p ≤ b` on `[0, 1/2]` and `deg p ≤ N` give `p'(0) ≤ 2 N² (b - a)`. -/
theorem deriv_zero_le_of_bounds {p : ℝ[X]} {N : ℕ} (hdeg : p.natDegree ≤ N) {a b : ℝ}
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), a ≤ p.eval x ∧ p.eval x ≤ b) :
    (derivative p).eval 0 ≤ 2 * (N : ℝ) ^ 2 * (b - a) := by
  have hab : a ≤ b := by
    obtain ⟨h1, h2⟩ := hb 0 ⟨le_rfl, by norm_num⟩
    linarith
  have hK : (0 : ℝ) < 2 * (N : ℝ) ^ 2 + 1 := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / (2 * (N : ℝ) ^ 2 + 1) := div_pos hε hK
  have h := deriv_zero_le_of_bounds_of_lt hdeg (b := b + ε / (2 * (N : ℝ) ^ 2 + 1)) (by linarith)
    fun x hx => ⟨(hb x hx).1, by linarith [(hb x hx).2]⟩
  have h2 : 2 * (N : ℝ) ^ 2 * (ε / (2 * (N : ℝ) ^ 2 + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hK]
    nlinarith
  nlinarith

end BcoDim.Oct30.Width.Markov
