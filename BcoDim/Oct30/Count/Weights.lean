/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-!
# The weights of the accelerated method

For a step `γa > 0`: `A 0 = 0`, `a (k + 1) = (γa + √(γa² + 4 γa A k)) / 2`, `A (k + 1) = A k + a (k + 1)`
(`a 0 = 0` is a convention, never used). Then `a k ^ 2 = γa A k`, `γa k² / 4 ≤ A k ≤ γa k²`, `a k ≤ γa k`,
`γa ≤ a k ≤ a (k + 1)` for `k ≥ 1`, and the momentum coefficient `β (k + 1) = (a k - γa) / a (k + 1)` lies in
`[-1, 1)`, in `[0, 1)` for `k ≥ 1` (`β 1 = -1` multiplies a zero vector in every use).
-/

namespace BcoDim.Oct30.Count

open Real

/-- The cumulative weights `A k`. -/
noncomputable def wA (γa : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => wA γa k + (γa + √(γa ^ 2 + 4 * γa * wA γa k)) / 2

/-- The weights `a k` (`a 0 = 0`). -/
noncomputable def wa (γa : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (γa + √(γa ^ 2 + 4 * γa * wA γa k)) / 2

/-- The momentum coefficient `β (k + 1) = (a k - γa) / a (k + 1)` (`β 0 = 0`). -/
noncomputable def wβ (γa : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (wa γa k - γa) / wa γa (k + 1)

variable {γa : ℝ}

@[simp] lemma wA_zero : wA γa 0 = 0 := rfl
@[simp] lemma wa_zero : wa γa 0 = 0 := rfl

lemma wA_succ (k : ℕ) : wA γa (k + 1) = wA γa k + wa γa (k + 1) := rfl

lemma wA_nonneg (hγ : 0 < γa) : ∀ k, 0 ≤ wA γa k
  | 0 => le_rfl
  | k + 1 => by
    have := wA_nonneg hγ k
    simp only [wA]
    have : 0 ≤ √(γa ^ 2 + 4 * γa * wA γa k) := Real.sqrt_nonneg _
    linarith

lemma sqrt_ge_γa (hγ : 0 < γa) (k : ℕ) : γa ≤ √(γa ^ 2 + 4 * γa * wA γa k) := by
  have h0 := wA_nonneg hγ k
  rw [show γa = √(γa ^ 2) from (Real.sqrt_sq hγ.le).symm]
  conv_rhs => rw [Real.sqrt_sq hγ.le]
  exact Real.sqrt_le_sqrt (by nlinarith)

lemma wa_succ_ge (hγ : 0 < γa) (k : ℕ) : γa ≤ wa γa (k + 1) := by
  have := sqrt_ge_γa hγ k
  simp only [wa]
  linarith

lemma wa_succ_pos (hγ : 0 < γa) (k : ℕ) : 0 < wa γa (k + 1) :=
  lt_of_lt_of_le hγ (wa_succ_ge hγ k)

lemma wa_nonneg (hγ : 0 < γa) : ∀ k, 0 ≤ wa γa k
  | 0 => le_rfl
  | k + 1 => (wa_succ_pos hγ k).le

/-- `a (k + 1) ^ 2 = γa A (k + 1)`. -/
lemma wa_sq (hγ : 0 < γa) (k : ℕ) : wa γa (k + 1) ^ 2 = γa * wA γa (k + 1) := by
  have h0 := wA_nonneg hγ k
  have hs : √(γa ^ 2 + 4 * γa * wA γa k) ^ 2 = γa ^ 2 + 4 * γa * wA γa k :=
    Real.sq_sqrt (by positivity)
  rw [wA_succ]
  simp only [wa]
  nlinarith [hs]

lemma wA_pos (hγ : 0 < γa) (k : ℕ) : 0 < wA γa (k + 1) := by
  rw [wA_succ]
  exact add_pos_of_nonneg_of_pos (wA_nonneg hγ k) (wa_succ_pos hγ k)

/-- `A k ≤ γa k²` and `a k ≤ γa k`. -/
lemma wA_le_and_wa_le (hγ : 0 < γa) : ∀ k : ℕ, wA γa k ≤ γa * k ^ 2 ∧ wa γa k ≤ γa * k
  | 0 => by simp
  | k + 1 => by
    obtain ⟨hA, -⟩ := wA_le_and_wa_le hγ k
    have h0 := wA_nonneg hγ k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    -- `√(γa² + 4 γa A) ≤ γa + 2 γa k`
    have hs : √(γa ^ 2 + 4 * γa * wA γa k) ≤ γa + 2 * γa * k := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have ha : wa γa (k + 1) ≤ γa * ((k + 1 : ℕ) : ℝ) := by
      simp only [wa]; push_cast; linarith
    refine ⟨?_, ha⟩
    rw [wA_succ]
    push_cast at ha ⊢
    nlinarith

lemma wA_le (hγ : 0 < γa) (k : ℕ) : wA γa k ≤ γa * k ^ 2 := (wA_le_and_wa_le hγ k).1

/-- `γa k² / 4 ≤ A k`. -/
lemma wA_ge (hγ : 0 < γa) : ∀ k : ℕ, γa * k ^ 2 / 4 ≤ wA γa k
  | 0 => by simp
  | k + 1 => by
    have hA := wA_ge hγ k
    have h0 := wA_nonneg hγ k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    -- `√(γa² + 4 γa A) ≥ γa k`
    have hs : γa * k ≤ √(γa ^ 2 + 4 * γa * wA γa k) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    rw [wA_succ]
    simp only [wa]
    push_cast
    nlinarith

lemma wa_mono (hγ : 0 < γa) (k : ℕ) : wa γa (k + 1) ≤ wa γa (k + 2) := by
  simp only [wa]
  have := wA_nonneg hγ k
  have h1 : wA γa k ≤ wA γa (k + 1) := by
    rw [wA_succ]; linarith [wa_succ_pos hγ k]
  have : √(γa ^ 2 + 4 * γa * wA γa k) ≤ √(γa ^ 2 + 4 * γa * wA γa (k + 1)) :=
    Real.sqrt_le_sqrt (by nlinarith)
  linarith

lemma wβ_succ (k : ℕ) : wβ γa (k + 1) = (wa γa k - γa) / wa γa (k + 1) := rfl

/-- `β (k + 2) ∈ [0, 1)`. -/
lemma wβ_mem (hγ : 0 < γa) (k : ℕ) : 0 ≤ wβ γa (k + 2) ∧ wβ γa (k + 2) < 1 := by
  rw [wβ_succ]
  have h1 := wa_succ_ge hγ k
  have h2 := wa_mono hγ k
  have hp := wa_succ_pos hγ (k + 1)
  constructor
  · exact div_nonneg (by linarith) hp.le
  · rw [div_lt_one hp]; linarith

/-- `|β k| ≤ 1` for every `k`. -/
lemma abs_wβ_le (hγ : 0 < γa) : ∀ k, |wβ γa k| ≤ 1
  | 0 => by simp [wβ]
  | 1 => by
    rw [wβ_succ, wa_zero]
    have hp := wa_succ_pos hγ 0
    have h1 := wa_succ_ge hγ 0
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ hp]; linarith
    · rw [div_le_iff₀ hp]; linarith
  | k + 2 => by
    obtain ⟨h0, h1⟩ := wβ_mem hγ k
    rw [abs_le]; constructor <;> linarith

end BcoDim.Oct30.Count
