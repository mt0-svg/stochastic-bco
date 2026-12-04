/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.N3.Run

@[expose] public section

/-!
# The octave price

A stage in dimension `D` is a machine whose input is the supplied centre and whose output is a point; it plays
radially (Game.lean), so every play is physical. At a scale `0 < G ≤ 1`, the octave task asks, for every loss of
`LossB D` and every supplied centre `c` of excess at most `G`, an output of excess at most `G / 2` with probability
at least `1/5` (`OctaveSucceedsN`; a stage that reaches `3/4` meets it, `OctaveSucceedsN.of_three_quarters`). The
price of a stage is the worst case of `G 𝔼 Σ_t Δ(X_t)` over these entries, and the octave price `octavePrice D G` the
infimum of the prices of the stages that meet the task (`⊤` if none does). The stage knows `D` and `G` (it may depend
on them) and is measurable in the centre (it is a machine).

`OctaveBound b C s`: `Q_D(G) ≤ C D^{2b} log^s(2D/G)` for every `D ≥ 1` and `0 < G ≤ 1`,
the form of Theorem 1.1 of the paper (`b = 13/9`); `RegretBoundWith b C s` (Equivalence.lean) is the conclusion of
the frozen `RegretBound b`.

In the noise class N3 (Model/N3): `OctaveSucceedsN`, `stagePriceN`, `octavePriceN`, `OctaveBoundN`, the same with
every noise sequence `N ∈ noiseN3` in place of i.i.d. `N(0, 1)`. The stage is chosen before the noise: the infimum
over the stages is outside, the worst case over `N` inside the price, as in the frozen statement.
-/

open MeasureTheory ProbabilityTheory Real

namespace BcoDim.Lib.Bandit

/-- A stage: input the supplied centre, output a point. -/
abbrev Stage (D : ℕ) := Machine (Euc D) (Euc D) (Euc D)

/-- The success requirement of the octave task at scale `G`, under every noise sequence of the class N3. -/
def OctaveSucceedsN (D : ℕ) (G : ℝ) (S : Stage D) : Prop :=
  ∀ f ∈ LossB D, ∀ N ∈ noiseN3, ∀ c : Euc D, excess f c ≤ G →
    (1 / 5 : ENNReal) ≤ S.olawN N (physOracle f) c {y | excess f y ≤ G / 2}

/-- A stage that brings every admissible centre to excess at most `G / 2` with probability at least `3/4` meets the
octave task. -/
lemma OctaveSucceedsN.of_three_quarters {D : ℕ} {G : ℝ} {S : Stage D}
    (h : ∀ f ∈ LossB D, ∀ N ∈ noiseN3, ∀ c : Euc D, excess f c ≤ G →
      (3 / 4 : ENNReal) ≤ S.olawN N (physOracle f) c {y | excess f y ≤ G / 2}) :
    OctaveSucceedsN D G S := fun f hf N hN c hc =>
  ((ENNReal.div_le_div_left (by norm_num : (4 : ENNReal) ≤ 5) 1).trans
    (ENNReal.div_le_div_right (by norm_num : (1 : ENNReal) ≤ 3) 4)).trans (h f hf N hN c hc)

/-- The price of a stage at scale `G`: the worst case of `G 𝔼 Σ_t Δ(X_t)` over the admissible entries and the
noise sequences of the class N3. -/
noncomputable def stagePriceN (D : ℕ) (G : ℝ) (S : Stage D) : ENNReal :=
  ⨆ (f : Euc D → ℝ) (_ : f ∈ LossB D) (N : NoiseSeq) (_ : N ∈ noiseN3) (c : Euc D) (_ : excess f c ≤ G),
    ENNReal.ofReal G * S.ecostN N (physOracle f) (physBill f) c

/-- The octave price `Q_D(G)` in the class N3. -/
noncomputable def octavePriceN (D : ℕ) (G : ℝ) : ENNReal :=
  ⨅ (S : Stage D) (_ : OctaveSucceedsN D G S), stagePriceN D G S

/-- The octave bound `Q_D(G) ≤ C D^{2b} log^s(2D/G)` in the class N3, for every `D ≥ 1` and `0 < G ≤ 1`. -/
def OctaveBoundN (b C : ℝ) (s : ℕ) : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∀ G : ℝ, 0 < G → G ≤ 1 →
    octavePriceN D G ≤ ENNReal.ofReal (C * (D : ℝ) ^ (2 * b) * log (2 * D / G) ^ s)

end BcoDim.Lib.Bandit
