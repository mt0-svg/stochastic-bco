/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Anchor.Statements

@[expose] public section

/-!
# Interface: input (P1) of the width under a field noise

`P1N` (BcoDim/Anchor/Spec/P1.lean) read for a field noise. The cloud facts that integrate over the randomness of the
round (`BiasAF`, `BiasBF`, `PsiAF`, `BCondF`) hold for every noise law `L : NoiseLaw (Euc d)`, read through
`nuF d L` (`W ~ N(0, I)` and, given `W = w`, a `1`-subgaussian noise `L.h (w, θ)`) in place of `nuN d ν₀`; Theorem 3.3
of the paper and the measurability of the run hold on every setting under a field noise (`TheoremMODF`, `RunMeasF`).
The deterministic facts (`P1Step`, `CloudFacts`, `FocusY`) and the reads (`rdD`, `rdG`, `rdH`, `linA`, `quadB`) are
those of the N3 interface.
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Probability

namespace BcoDim.Width

open BcoDim.Anchor

variable {d : ℕ}

/-- The conditional mean of the gradient read under the noise law `L`. -/
noncomputable def meanGF (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (κ : NoiseLaw (Euc d)) (t : ℕ) (s : LGState d) :
    Euc d :=
  ∫ q, rdG p φ σ t s q.1 q.2 ∂(nuF d κ)

/-- The conditional mean of the Hessian read under the noise law `L`. -/
noncomputable def meanHF (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (κ : NoiseLaw (Euc d)) (t : ℕ) (s : LGState d) :
    L d :=
  ∫ q, rdH p φ σ t s q.1 q.2 ∂(nuF d κ)

/-- The truncation bias of the gradient under the noise law `L`. -/
noncomputable def biasGF (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (κ : NoiseLaw (Euc d)) (t : ℕ) (s : LGState d) :
    Euc d :=
  cloudGrad φ s - meanGF p φ σ κ t s

/-- The truncation bias of the Hessian under the noise law `L`. -/
noncomputable def biasHF (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (κ : NoiseLaw (Euc d)) (t : ℕ) (s : LGState d) :
    L d :=
  p.lam • cloudHess φ s - meanHF p φ σ κ t s

/-- **(bias-a)** under a noise law `L`. -/
def BiasAF : Prop :=
  ∀ k : LGConst, k.Valid → ∀ d n : ℕ, 1 ≤ d → 2 ≤ n → (anchorPar k d n).SizeOK →
    ∀ φ : Euc d → ℝ, ConvexOn ℝ Set.univ φ → LipschitzWith 1 φ → ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 →
    ∀ κ : NoiseLaw (Euc d), ∀ t : ℕ, 1 ≤ t → ∀ s : LGState d, (∀ x, s.S (s.A x) = x) →
      (anchorPar k d n).StabAB s → (anchorPar k d n).StabC φ s →
      ∀ v : Euc d, |⟪v, biasGF (anchorPar k d n) φ σ κ t s⟫| ≤
        6 * (anchorPar k d n).Dmax * (anchorPar k d n).cP ^ (-(1 / 4 : ℝ)) * ‖s.S v‖

/-- **(bias-b)** under a noise law `L`. -/
def BiasBF : Prop :=
  ∀ k : LGConst, k.Valid → ∀ d n : ℕ, 1 ≤ d → 2 ≤ n → (anchorPar k d n).SizeOK →
    ∀ φ : Euc d → ℝ, ConvexOn ℝ Set.univ φ → LipschitzWith 1 φ → ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 →
    ∀ κ : NoiseLaw (Euc d), ∀ t : ℕ, 1 ≤ t → ∀ s : LGState d, (∀ x, s.S (s.A x) = x) →
      (anchorPar k d n).StabAB s → (anchorPar k d n).StabC φ s →
      ∀ v : Euc d, |⟪v, biasHF (anchorPar k d n) φ σ κ t s v⟫| ≤ ‖s.S v‖ ^ 2 * biasHRate (anchorPar k d n)

/-- **(psi-A)** under a noise law `L`. -/
def PsiAF : Prop :=
  ∀ k : LGConst, k.Valid → ∀ d n : ℕ, 1 ≤ d → 2 ≤ n → (anchorPar k d n).SizeOK →
    ∀ φ : Euc d → ℝ, ConvexOn ℝ Set.univ φ → LipschitzWith 1 φ → ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 →
    ∀ κ : NoiseLaw (Euc d), ∀ t : ℕ, 1 ≤ t → ∀ s : LGState d, (∀ x, s.S (s.A x) = x) →
    (anchorPar k d n).StabAB s →
    ∀ v : Euc d, ‖s.S (s.mu - v)‖ ≤ (anchorPar k d n).D1 →
      ∫⁻ q, ENNReal.ofReal (exp (|linA (anchorPar k d n) φ σ t s v q.1 q.2| /
          (6 * (anchorPar k d n).eta * (anchorPar k d n).Dmax * √(anchorPar k d n).Fmax))) ∂(nuF d κ) ≤ 2

/-- **(B-cond)** under a noise law `L`. -/
def BCondF : Prop :=
  ∀ k : LGConst, k.Valid → ∀ d n : ℕ, 1 ≤ d → 2 ≤ n → (anchorPar k d n).SizeOK →
    ∀ φ : Euc d → ℝ, ConvexOn ℝ Set.univ φ → LipschitzWith 1 φ → ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 →
    ∀ κ : NoiseLaw (Euc d), ∀ t : ℕ, 1 ≤ t → ∀ s : LGState d, (∀ x, s.S (s.A x) = x) →
    (anchorPar k d n).StabAB s →
    ∀ v : Euc d, ‖s.S (s.mu - v)‖ ≤ (anchorPar k d n).D1 →
      nuF d κ {q | 31 * d * (anchorPar k d n).eta ^ 2 * (anchorPar k d n).Dmax ^ 2 * (anchorPar k d n).LP ≤
          quadB (anchorPar k d n) φ σ t s v q.1 q.2} ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2)

/-- **Measurability of the run** on a setting under a field noise. -/
def RunMeasF : Prop :=
  ∀ (k : LGConst) (d n : ℕ) (φ : Euc d → ℝ), Continuous φ → ∀ σ : ℝ,
    ∀ (Ω : Type) [MeasurableSpace Ω] (G : LGSettingF d Ω) (t : ℕ),
      Measurable[G.F t] (fun ω => LGState.tup ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) t))

/-- **(P1)** under a field noise. -/
def P1F : Prop :=
  TheoremMODF ∧ P1Step ∧ CloudFacts ∧ BiasAF ∧ BiasBF ∧ PsiAF ∧ BCondF ∧ FocusY ∧ RunMeasF

/-- **RunMeas** under a field noise holds. -/
theorem runMeasF : RunMeasF :=
  fun k d n _φ hφ σ _Ω _ G t => G.measurable_runF (anchorPar k d n) hφ σ t

end BcoDim.Width
