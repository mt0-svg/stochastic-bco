/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Solve.Spec
public import BcoDim.Solve.Machine
public import BcoDim.Solve.Consts
public import BcoDim.Lib.StochApprox.LevelSum
public import BcoDim.Lib.StochApprox.RtMeasure
public import Mathlib.RingTheory.WittVector.IsPoly

/-!
# The bill of the solve averaged over the level

A run of `n` steps from `0` costs, in the loss's units above the solution, at most
`t_s ρ_v²/2 + G₂² (1 + log n)/2 + d (ρ_v + 2 (G₂² n)^{1/2})` (the regret of Lemma G.1 of the paper at the solution with
the correction of `LevelSumSpec`, `d = ‖a - Y‖`). With `m` runs of `N₀` steps and a last run of `N₀ 2^λ` steps at level
`λ`, the mean over `λ ~ rtLaw L` of the calls `m N₀ + N₀ 2^λ` times the oracle's bill at the solution plus `s` times the
runs' excess is at most `solveBill` (`∑ p_λ 2^λ = 1 + L/2`, `RtAverageSpec`).
-/

public section

open BcoDim.Lib

namespace BcoDim.Solve

/-- The bill of a run of `n` steps above the solution, in the loss's units, for a discarded part of norm `dn`. -/
@[expose] noncomputable def runBill (V : SolveParams) (dn : ℝ) (n : ℕ) : ℝ :=
  V.ts * V.ρv ^ 2 / 2 + V.G2 ^ 2 / 2 * (1 + Real.log n) + dn * (V.ρv + 2 * √(V.G2 ^ 2 * n))

variable {V : SolveParams}

/-- For `G ≥ 0`, `(G² n)^{1/2} = G n^{1/2}`. -/
private lemma sqrt_sq_mul_nat (G : ℝ) (hG : 0 ≤ G) (n : ℕ) : √(G ^ 2 * (n : ℝ)) = G * √(n : ℝ) := by
  rw [Real.sqrt_mul (sq_nonneg G), Real.sqrt_sq hG]

/-- The bill of a run is affine in `log n` and `n^{1/2}`. -/
private lemma runBill_eq_affine (hV : V.Valid) (dn : ℝ) (n : ℕ) :
    runBill V dn n = (V.ts * V.ρv ^ 2 / 2 + dn * V.ρv) + V.G2 ^ 2 / 2 * (1 + Real.log n) +
      2 * dn * V.G2 * √(n : ℝ) := by
  unfold runBill
  rw [sqrt_sq_mul_nat V.G2 (G2_pos hV).le n]
  ring

/-- The bill of a run of `N₀` steps, its logarithm moved from `N₀` to `2 N₀`. -/
private lemma runBill_N0_le (hV : V.Valid) (dn : ℝ) :
    runBill V dn V.N0 ≤ V.ts * V.ρv ^ 2 / 2 + V.G2 ^ 2 / 2 * (1 + Real.log (2 * V.N0)) + dn * V.ρv +
      2 * dn * √(V.G2 ^ 2 * V.N0) := by
  have hN1 : (1 : ℝ) ≤ V.N0 := by exact_mod_cast one_le_N0 hV
  have hlog : Real.log (V.N0 : ℝ) ≤ Real.log (2 * V.N0) :=
    Real.log_le_log (by linarith) (by linarith)
  have hB : 0 ≤ V.G2 ^ 2 / 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hlog hB
  unfold runBill
  linarith [hmul]

/-- The bill of the solve averaged over the level. -/
theorem sum_rtLaw_bill_le (hV : V.Valid) {lev s dn : ℝ} (hs : 0 ≤ s) (hdn : 0 ≤ dn)
    (R : ℕ → ℝ) (hR : ∀ lv, lv ≤ V.Lsv → R lv ≤ V.msv * runBill V dn V.N0 + runBill V dn (V.N0 * 2 ^ lv)) :
    ∑ lv ∈ Finset.range (V.Lsv + 1), rtLaw V.Lsv lv * (((callsAt V lv : ℕ) : ℝ) * lev + s * R lv) ≤
      solveBill V lev s dn := by
  classical
  -- the bill is linear in `lev`, so the sign of `lev` is not used
  have hG : 0 ≤ V.G2 := (G2_pos hV).le
  have hmsv : (0 : ℝ) ≤ V.msv := Nat.cast_nonneg _
  have hrt : ∀ lv, 0 ≤ rtLaw V.Lsv lv := fun lv => (BcoDim.Lib.rtMeasure_isProbability_and_integral V.Lsv).1 lv
  -- split the summand into the calls part and the excess part
  have hsplit : ∑ lv ∈ Finset.range (V.Lsv + 1), rtLaw V.Lsv lv * (((callsAt V lv : ℕ) : ℝ) * lev + s * R lv) =
      lev * (∑ lv ∈ Finset.range (V.Lsv + 1), rtLaw V.Lsv lv * ((callsAt V lv : ℕ) : ℝ)) +
        s * ∑ lv ∈ Finset.range (V.Lsv + 1), rtLaw V.Lsv lv * R lv := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro lv _
    ring
  -- the mean number of calls: `N₀ (m_sv + 1 + L_sv/2)`
  have hcalls : ∑ lv ∈ Finset.range (V.Lsv + 1), rtLaw V.Lsv lv * ((callsAt V lv : ℕ) : ℝ) =
      V.N0 * (V.msv + 1 + V.Lsv / 2) := by
    have h : ∀ lv ∈ Finset.range (V.Lsv + 1), rtLaw V.Lsv lv * ((callsAt V lv : ℕ) : ℝ) =
        (V.msv : ℝ) * V.N0 * rtLaw V.Lsv lv + V.N0 * (rtLaw V.Lsv lv * 2 ^ lv) := by
      intro lv _
      unfold callsAt
      push_cast
      ring
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_rtLaw_eq_one, sum_rtLaw_mul_two_pow]
    ring
  -- the runs: the excess part is at most the bill of the last run plus `m_sv` runs of `N₀` steps
  have hR' : ∑ lv ∈ Finset.range (V.Lsv + 1), rtLaw V.Lsv lv * R lv ≤
      ∑ lv ∈ Finset.range (V.Lsv + 1), rtLaw V.Lsv lv *
        ((V.msv : ℝ) * runBill V dn V.N0 + runBill V dn (V.N0 * 2 ^ lv)) := by
    apply Finset.sum_le_sum
    intro lv hlv
    have hle : lv ≤ V.Lsv := by
      have := Finset.mem_range.mp hlv
      omega
    exact mul_le_mul_of_nonneg_left (hR lv hle) (hrt lv)
  have hsplit2 : ∑ lv ∈ Finset.range (V.Lsv + 1), rtLaw V.Lsv lv *
        ((V.msv : ℝ) * runBill V dn V.N0 + runBill V dn (V.N0 * 2 ^ lv)) =
      (V.msv : ℝ) * runBill V dn V.N0 +
        ∑ lv ∈ Finset.range (V.Lsv + 1), rtLaw V.Lsv lv * runBill V dn (V.N0 * 2 ^ lv) := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_mul, sum_rtLaw_eq_one, one_mul]
  have hT : ∑ lv ∈ Finset.range (V.Lsv + 1), rtLaw V.Lsv lv * runBill V dn (V.N0 * 2 ^ lv) ≤
      (V.ts * V.ρv ^ 2 / 2 + dn * V.ρv) + V.G2 ^ 2 / 2 * (1 + Real.log (2 * V.N0)) +
        2.71 * (2 * dn * V.G2) * √(V.N0 : ℝ) := by
    have hB : (0 : ℝ) ≤ V.G2 ^ 2 / 2 := by positivity
    have hC : (0 : ℝ) ≤ 2 * dn * V.G2 := mul_nonneg (mul_nonneg (by norm_num) hdn) hG
    exact BcoDim.Lib.sum_rtLaw_mul_le V.Lsv V.N0 (runBill V dn) (V.ts * V.ρv ^ 2 / 2 + dn * V.ρv)
      (V.G2 ^ 2 / 2) (2 * dn * V.G2) (one_le_N0 hV) hB hC
      (fun k _ => (runBill_eq_affine hV dn (V.N0 * 2 ^ k)).le)
  have hQ : ∑ lv ∈ Finset.range (V.Lsv + 1), rtLaw V.Lsv lv * R lv ≤
      (V.msv : ℝ) * (V.ts * V.ρv ^ 2 / 2 + V.G2 ^ 2 / 2 * (1 + Real.log (2 * V.N0)) + dn * V.ρv +
        2 * dn * √(V.G2 ^ 2 * V.N0)) +
      ((V.ts * V.ρv ^ 2 / 2 + dn * V.ρv) + V.G2 ^ 2 / 2 * (1 + Real.log (2 * V.N0)) +
        2.71 * (2 * dn * V.G2) * √(V.N0 : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left (runBill_N0_le hV dn) hmsv
    linarith [hR', hsplit2, hT, h1]
  have hsQ := mul_le_mul_of_nonneg_left hQ hs
  -- the bill, with `√(G₂² N₀) = G₂ √N₀` and `2.71 · 2 = 5.42`
  have hfin : solveBill V lev s dn = lev * (V.N0 * (V.msv + 1 + V.Lsv / 2)) +
      s * ((V.msv : ℝ) * (V.ts * V.ρv ^ 2 / 2 + V.G2 ^ 2 / 2 * (1 + Real.log (2 * V.N0)) + dn * V.ρv +
        2 * dn * √(V.G2 ^ 2 * V.N0)) +
      ((V.ts * V.ρv ^ 2 / 2 + dn * V.ρv) + V.G2 ^ 2 / 2 * (1 + Real.log (2 * V.N0)) +
        2.71 * (2 * dn * V.G2) * √(V.N0 : ℝ))) := by
    unfold solveBill
    rw [sqrt_sq_mul_nat V.G2 hG V.N0]
    ring
  rw [hsplit, hcalls, hfin]
  linarith [hsQ]

end BcoDim.Solve
