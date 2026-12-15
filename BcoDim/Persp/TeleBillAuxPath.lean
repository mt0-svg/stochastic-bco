/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Data.Fintype.Fin

/-!
# The bill of one path of the interleaved schedule

The reads `2 a T_r` of the three runs and `6 max_r T_r - 2 Σ_r T_r` fillers billed at most `a` each cost at most
`6 a c` when every `T_r` lies in `[0, c]`.
-/

@[expose] public section

open scoped ENNReal

namespace BcoDim.Persp.TeleBillAux

theorem path (T : Fin 3 → ℝ) (a c : ℝ) (β : ℝ≥0∞) (hT0 : ∀ r, 0 ≤ T r) (hTc : ∀ r, T r ≤ c) (ha : 0 ≤ a)
    (hβ : β ≤ ENNReal.ofReal a) :
    ∑ r, ENNReal.ofReal (2 * a * T r) +
        ENNReal.ofReal (6 * Finset.univ.sup' Finset.univ_nonempty T - 2 * ∑ r, T r) * β ≤
      ENNReal.ofReal (6 * a * c) := by
  obtain ⟨M, hM⟩ : ∃ M, M = Finset.univ.sup' Finset.univ_nonempty T := ⟨_, rfl⟩
  rw [← hM]
  have hTM : ∀ r, T r ≤ M := by
    intro r
    rw [hM]
    exact Finset.le_sup' (f := T) (Finset.mem_univ r)
  have hMc : M ≤ c := by
    rw [hM]
    apply Finset.sup'_le
    intro r _
    exact hTc r
  have hS : ∑ r, T r ≤ 3 * M := by
    calc ∑ r, T r ≤ ∑ _r : Fin 3, M := Finset.sum_le_sum (fun r _ => hTM r)
      _ = 3 * M := by simp
  have hS0 : 0 ≤ ∑ r, T r := Finset.sum_nonneg (fun r _ => hT0 r)
  have hpos : 0 ≤ 6 * M - 2 * ∑ r, T r := by linarith
  have hX : ∑ r, ENNReal.ofReal (2 * a * T r) = ENNReal.ofReal (2 * a * ∑ r, T r) := by
    rw [Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg (fun r _ => mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha) (hT0 r))]
  have hY : ENNReal.ofReal (6 * M - 2 * ∑ r, T r) * β ≤
      ENNReal.ofReal ((6 * M - 2 * ∑ r, T r) * a) := by
    rw [ENNReal.ofReal_mul hpos]
    exact mul_le_mul_of_nonneg_left hβ zero_le
  have h2 : 0 ≤ 2 * a * ∑ r, T r := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha) hS0
  have h3 : 0 ≤ (6 * M - 2 * ∑ r, T r) * a := mul_nonneg hpos ha
  have hZ : ENNReal.ofReal (2 * a * ∑ r, T r) + ENNReal.ofReal ((6 * M - 2 * ∑ r, T r) * a) =
      ENNReal.ofReal (6 * a * M) := by
    rw [← ENNReal.ofReal_add h2 h3]
    congr 1
    ring
  have h6a : 0 ≤ 6 * a := by linarith
  have hM6 : ENNReal.ofReal (6 * a * M) ≤ ENNReal.ofReal (6 * a * c) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hMc h6a)
  calc ∑ r, ENNReal.ofReal (2 * a * T r) + ENNReal.ofReal (6 * M - 2 * ∑ r, T r) * β
      ≤ ENNReal.ofReal (2 * a * ∑ r, T r) + ENNReal.ofReal ((6 * M - 2 * ∑ r, T r) * a) := by
        rw [hX]
        exact add_le_add le_rfl hY
    _ = ENNReal.ofReal (6 * a * M) := hZ
    _ ≤ ENNReal.ofReal (6 * a * c) := hM6

end BcoDim.Persp.TeleBillAux
