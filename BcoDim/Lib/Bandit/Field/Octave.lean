/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Field.Run
public import BcoDim.Lib.Bandit.Octave

@[expose] public section

/-!
# The octave task and its price for random losses

Definition 2.3 of the paper read for losses drawn at random (the octave price for random losses of the paper):
"every `f ∈ LossB D` and every noise sequence of N3" becomes "every random loss `R`", whose mean `R.mean` takes
the place of `f`; the stage runs against the oracle of `R` (the loss of the round at the played point) and is billed
the excess of the mean at the played point.

* `OctaveSucceedsF D G S`: from every centre of excess at most `G`, the output has excess at most `G / 2` with
  probability at least `1/5`, for every random loss.
* `stagePriceF D G S`: the worst case of `G 𝔼 Σ_t Δ(X_t)` over the random losses and the admissible centres.
* `octavePriceF D G = Q^F_D(G)`, the infimum of the prices over the stages that succeed; `OctaveBoundF b C s` the
  bound `Q^F_D(G) ≤ C D^{2b} log^s(2D/G)` for every `D ≥ 1` and `0 < G ≤ 1`.
-/

open MeasureTheory ProbabilityTheory Real

namespace BcoDim.Lib.Bandit

/-- The success requirement of the octave task at scale `G`, for every random loss. -/
def OctaveSucceedsF (D : ℕ) (G : ℝ) (S : Stage D) : Prop :=
  ∀ R : RandLoss D, ∀ c : Euc D, excess R.mean c ≤ G →
    (1 / 5 : ENNReal) ≤ S.olawF R.oracle c {y | excess R.mean y ≤ G / 2}

/-- The price of a stage at scale `G` for random losses: the worst case of `G 𝔼 Σ_t Δ(X_t)`. -/
noncomputable def stagePriceF (D : ℕ) (G : ℝ) (S : Stage D) : ENNReal :=
  ⨆ (R : RandLoss D) (c : Euc D) (_ : excess R.mean c ≤ G),
    ENNReal.ofReal G * S.ecostF R.oracle (physBill R.mean) c

/-- The octave price `Q^F_D(G)` for random losses. -/
noncomputable def octavePriceF (D : ℕ) (G : ℝ) : ENNReal :=
  ⨅ (S : Stage D) (_ : OctaveSucceedsF D G S), stagePriceF D G S

/-- The octave bound `Q^F_D(G) ≤ C D^{2b} log^s(2D/G)` for random losses, for every `D ≥ 1` and `0 < G ≤ 1`. -/
def OctaveBoundF (b C : ℝ) (s : ℕ) : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∀ G : ℝ, 0 < G → G ≤ 1 →
    octavePriceF D G ≤ ENNReal.ofReal (C * (D : ℝ) ^ (2 * b) * log (2 * D / G) ^ s)

/-- A stage that brings every admissible centre to excess at most `G / 2` with probability at least `3/4` meets the
octave task. -/
lemma OctaveSucceedsF.of_three_quarters {D : ℕ} {G : ℝ} {S : Stage D}
    (h : ∀ R : RandLoss D, ∀ c : Euc D, excess R.mean c ≤ G →
      (3 / 4 : ENNReal) ≤ S.olawF R.oracle c {y | excess R.mean y ≤ G / 2}) :
    OctaveSucceedsF D G S := fun R c hc =>
  ((ENNReal.div_le_div_left (by norm_num : (4 : ENNReal) ≤ 5) 1).trans
    (ENNReal.div_le_div_right (by norm_num : (1 : ENNReal) ≤ 3) 4)).trans (h R c hc)

/-- A stage that succeeds and whose expected bill is at most `B` from every admissible centre bounds the price. -/
lemma octavePriceF_le_of_stage {D : ℕ} {G : ℝ} (hG : 0 ≤ G) {S : Stage D} (hS : OctaveSucceedsF D G S) {B : ℝ}
    (hB : ∀ R : RandLoss D, ∀ c : Euc D, excess R.mean c ≤ G →
      S.ecostF R.oracle (physBill R.mean) c ≤ ENNReal.ofReal B) :
    octavePriceF D G ≤ ENNReal.ofReal (G * B) := by
  calc octavePriceF D G ≤ stagePriceF D G S := iInf₂_le _ hS
    _ ≤ ENNReal.ofReal (G * B) := by
        refine iSup_le fun R => iSup₂_le fun c hc => ?_
        refine (mul_le_mul_of_nonneg_left (hB R c hc) zero_le).trans ?_
        rw [← ENNReal.ofReal_mul hG]

end BcoDim.Lib.Bandit
