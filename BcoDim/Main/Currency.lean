/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Defs

@[expose] public section

/-!
# The two currencies of a bill

A component may bill a play at `x` in the price's currency `G (φ(x) - f⋆)` or in the excess `φ(x) - f⋆`
(`octBill φ f⋆`). The two differ by the factor `G > 0`, which comes out of the expected bill
(`ecostN_octBill_le_of_price`): a bill at most `G X` in the first currency is at most `X` in the second.
-/

open MeasureTheory

namespace BcoDim.Main

open BcoDim.Lib.Bandit BcoDim.Count

variable {X ι α : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace α]

/-- A bill at most `G X` in the price's currency is at most `X` in the excess. -/
theorem ecostN_octBill_le_of_price (M : Machine X ι α) {N : NoiseSeq} {φ : X → ℝ} {fs G Y : ℝ} (hG : 0 < G) (i : ι)
    (h : M.ecostN N φ (fun x => ENNReal.ofReal (G * (φ x - fs))) i ≤ ENNReal.ofReal (G * Y)) :
    M.ecostN N φ (octBill φ fs) i ≤ ENNReal.ofReal Y := by
  have hb : (fun x => ENNReal.ofReal (G * (φ x - fs))) = fun x => ENNReal.ofReal G * octBill φ fs x := by
    funext x
    rw [octBill, ← ENNReal.ofReal_mul hG.le]
  rw [hb, M.ecostN_const_mul_bill (N := N) (ℓ := φ) (b := octBill φ fs) ENNReal.ofReal_ne_top i,
    ENNReal.ofReal_mul hG.le] at h
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hG).ne' ENNReal.ofReal_ne_top).1 h

end BcoDim.Main
