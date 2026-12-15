/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Anchor.Setting

@[expose] public section

/-!
# The anchor's statements under a field noise

The statements of `BcoDim/Anchor/Statements.lean` that read a probability setting, on a setting under a field noise
(`LGSettingF`, BcoDim/Field/Anchor/Setting.lean): the noise of round `t` is `σ Z_t` with `Z_t` `1`-subgaussian given
the past and the round's exploration vector. The pathwise conclusions (`ModGood`,
the covariance and depth bounds of Lemma 3.5 of the paper) and the constants are those of the N3 statements.
-/

open MeasureTheory ProbabilityTheory Real Finset

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Anchor

/-- **Theorem 3.3 of the paper** under a field noise. -/
def TheoremMODF : Prop :=
  ∀ k : LGConst, k.Valid → ∀ d n : ℕ, 1 ≤ d → 2 ≤ n → (anchorPar k d n).SizeOK →
    ∀ φ : Euc d → ℝ, ConvexOn ℝ Set.univ φ → LipschitzWith 1 φ →
    ∀ v : Euc d, ‖v‖ ≤ √(d : ℝ) →
      (∀ x, (anchorPar k d n).eta * n * (φ v - φ x) ≤ 9.9 * (anchorPar k d n).Fmax) →
    ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (G : LGSettingF d Ω),
      G.P {ω | ¬ ModGood (anchorPar k d n) φ σ v (G.wseq ω) (G.zseq ω)} ≤ ENNReal.ofReal (6 / n)

/-- **Lemma 3.5 of the paper**, items 1 to 3, under a field noise. -/
def LemmaAnchorMF : Prop :=
  RadialExtFacts →
  ∀ k : LGConst, k.Valid → (∀ d n : ℕ, 1 ≤ d → 2 ≤ n → (anchorPar k d n).SizeOK) → k.HorizonOK →
  ∀ d : ℕ, 1 ≤ d → ∀ f : Euc d → ℝ, f ∈ LossB d →
  ∀ xo ∈ Metric.closedBall (0 : Euc d) 1, (∀ x ∈ Metric.closedBall (0 : Euc d) 1, f xo ≤ f x) →
  ∀ h : ℝ, 0 < h → h ≤ 1 →
    let n₁ := anchorHorizon k d h
    let p := anchorPar k d n₁
    (∀ (w : ℕ → Euc d) (z : ℕ → ℝ), ModGood p (anchorLoss f) (2 / 5) xo w z →
      (∀ t ≤ n₁, (∀ x : Euc d, ‖ContinuousLinearMap.adjoint (p.run (anchorLoss f) (2 / 5) w z t).A x‖ ^ 2 ≤
          2 / d * ‖x‖ ^ 2) ∧ depth (p.run (anchorLoss f) (2 / 5) w z t) xo < p.D1) ∧
      n₁ ≤ 2 * ((range n₁).filter fun t =>
          (5 / 2) * cloudMean (anchorLoss f) (p.run (anchorLoss f) (2 / 5) w z t) - f xo ≤ h).card) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (G : LGSettingF d Ω),
      Integrable (fun ω => ∑ t ∈ range n₁,
        (f (retr (p.runPlay (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω) t)) - f xo)) G.P ∧
      ∫ ω, ∑ t ∈ range n₁, (f (retr (p.runPlay (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω) t)) - f xo) ∂G.P
        ≤ (5 / 2) * (p.Fmax / p.eta) + 12

/-- **Lemma 3.4 of the paper** under a field noise. -/
def LemmaREGTF : Prop :=
  RadialExtFacts →
  ∀ k : LGConst, k.Valid → ∀ d T : ℕ, 1 ≤ d → 2 ≤ T → (anchorPar k d T).SizeOK →
  ∀ f : Euc d → ℝ, f ∈ LossB d →
  ∀ xo ∈ Metric.closedBall (0 : Euc d) 1, (∀ x ∈ Metric.closedBall (0 : Euc d) 1, f xo ≤ f x) →
  ∀ (Ω : Type) [MeasurableSpace Ω] (G : LGSettingF d Ω),
    let p := anchorPar k d T
    Integrable (fun ω => ∑ t ∈ range T,
      (f (retr (p.runPlay (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω) t)) - f xo)) G.P ∧
    ∫ ω, ∑ t ∈ range T, (f (retr (p.runPlay (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω) t)) - f xo) ∂G.P
      ≤ (5 / 2) * (p.Fmax / p.eta) + 12

/-- **Proposition C.1 of the paper** under a field noise. -/
def PropAnchorWidthF : Prop :=
  RadialExtFacts →
  ∀ k : LGConst, k.Valid → (∀ d n : ℕ, 1 ≤ d → 2 ≤ n → (anchorPar k d n).SizeOK) → k.HorizonOK →
  ∃ (C : ℝ) (a : ℕ),
  ∀ d : ℕ, 1 ≤ d → ∀ f : Euc d → ℝ, f ∈ LossB d →
  ∀ xo ∈ Metric.closedBall (0 : Euc d) 1, (∀ x ∈ Metric.closedBall (0 : Euc d) 1, f xo ≤ f x) →
  ∀ h : ℝ, 0 < h → h ≤ 1 →
    let n₁ := anchorHorizon k d h
    let p := anchorPar k d n₁
    ∀ (Ω : Type) [MeasurableSpace Ω] (G : LGSettingF d Ω),
      G.P {ω | ¬ ∀ T ≤ n₁, ∀ l0 : ℝ, f xo ≤ l0 →
          gaussianWidth (cutFrame p (ext f) l0 (p.run (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω) T)) (gam d)
            ≤ C * log (2 * d / h) ^ a * ((l0 - f xo) / h + 1) * d} ≤ ENNReal.ofReal (C / n₁)

end BcoDim.Anchor
