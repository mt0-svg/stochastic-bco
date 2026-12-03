/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Model.Top.TopParams
public import BcoDim.Oct30.Model.Top.Exit
public import BcoDim.Oct30.Interfaces.Stage.BatchUla

@[expose] public section

/-!
# The bill of the top octave in reals, and its asymptotic facts

The run of the top octave (Model/Top/Run.lean) and its exit (Model/Top/Exit.lean) bill, phase by phase, the bounds
of link 1, the level, Lemma 4.8 of the paper and the octave (Theorem 6.3 of the paper), each phase off its good event
at most `2` per play. This file writes that bill as a real number `topExitR`, at the confidence `δ = G/D⁶` of every
phase and the level read `N_r = ⌈32 log(4/δ)/h₁²⌉` times, and collects in `TopAsympAt` the facts of large `D` that
the middle range (Theorem 2.12 of the paper) reads: `h₂ ≤ 1/10`, the two `ρ` of link 1 and of Lemma 4.8 of the paper,
the regime (R) of the top parameters, the failure budget and the bill `G · topExitR ≤ C D^{44/15} log^s(2D/G)`.
-/

open Real

namespace BcoDim.Oct30.TopOct

open BcoDim.Oct30.Anchor BcoDim.Oct30.Count

/-- The confidence of every phase of the top octave, `δ = G/D⁶`. -/
noncomputable def topDelta (D : ℕ) (G : ℝ) : ℝ := G / (D : ℝ) ^ 6

/-- The reads of the level, `N_r = ⌈32 log(4/δ)/h₁²⌉`. -/
noncomputable def topNr (D : ℕ) (G : ℝ) : ℕ := ⌈32 * log (4 / topDelta D G) / topH1 D G ^ 2⌉₊

/-- The length of the final stage of an octave, `⌈100 C₀ κ² R² n/G²⌉`, as a real. -/
noncomputable def finTR (P : OctParams) : ℝ := (⌈100 * P.C0 * P.κ ^ 2 * P.R ^ 2 * P.n / P.G ^ 2⌉₊ : ℕ)

/-- The bill of an octave (Theorem 6.3 of the paper, item 5) in reals, `min 1 x` read as `x`, for the failure `pst`
of a stage, the confidence `δ` of an oracle call and its bill `co`. -/
noncomputable def octBillR (P : OctParams) (pst δ co : ℝ) : ℝ :=
  P.K * ((stagePlaysN P : ℝ) * (5 * P.G)) +
    P.K * ((stagePlaysN P : ℝ) * (P.G * (1 + 908 * (P.D / P.R) ^ 2))) * (P.K * pst + P.Ntot * δ) +
    P.Ntot * co + 0.64 * P.G * finTR P + P.G * finTR P * (0.07 + 91 * (P.D / P.R) ^ 2) * (P.K * pst + P.Ntot * δ)

/-- The length of an octave in reals, for the length `Ob` of an oracle call. -/
noncomputable def octBoundR (P : OctParams) (Ob : ℝ) : ℝ :=
  P.K * ((stagePlaysN P : ℝ) + (P.Ntot + 1) * Ob) + 2 * finTR P

section Bill

variable (k : LGConst) (C : ℝ) (a : ℕ) (Co Cb : ℝ) (c : ℕ) (D : ℕ) (G : ℝ)

/-- The horizon `n₁` of link 1. -/
noncomputable def topN1 : ℝ := (anchorHorizon k D (topH1 D G) : ℕ)

/-- The horizon `n₂` of Lemma 4.8 of the paper. -/
noncomputable def topN2 : ℝ := (anchorHorizon k D (topH2 D G) : ℕ)

/-- `log(2/δ)`. -/
noncomputable def topLam : ℝ := log (2 / topDelta D G)

/-- `log(2D/(δ G))`, the logarithm of the oracle's length and bill. -/
noncomputable def topLogO : ℝ := log (2 * D / (topDelta D G * G))

/-- The length of an oracle call. -/
noncomputable def topOb : ℝ := max Cb 0 * (D : ℝ) ^ 5 * topLogO D G ^ c / G ^ 2

/-- The bill of an oracle call. -/
noncomputable def topCo : ℝ := max Co 0 * (D : ℝ) ^ (23 / 8 : ℝ) * topLogO D G ^ c / (topKappa2 D * G)

/-- The bill of link 1. -/
noncomputable def topBL : ℝ :=
  (1 + max C 0 * topLam D G ^ 2 / (topH1 D G ^ 2 * topN1 k D G)) * (topH1 D G * topN1 k D G / 2 + 12)

/-- The bill of the level on the good event of link 1. -/
noncomputable def topBV : ℝ := (topNr D G : ℝ) * (2 * topH1 D G)

/-- The bill of Lemma 4.8 of the paper. -/
noncomputable def topBF : ℝ :=
  frameCE * ((1 + max C 0 * topLam D G ^ 2 / (topH2 D G ^ 2 * topN2 k D G)) * (topH2 D G * topN2 k D G / 2 + 12))

/-- The length of Lemma 4.8 of the paper. -/
noncomputable def topF2b : ℝ := topN2 k D G + max C 0 * topLam D G ^ 2 / topH2 D G ^ 2

/-- The failure of link 1. -/
noncomputable def topPL : ℝ := max C 0 / topN1 k D G + topDelta D G

/-- The failure of Lemma 4.8 of the paper. -/
noncomputable def topPF : ℝ := max C 0 / topN2 k D G + topDelta D G

/-- The failure of a stage, `(R/D)²/(32 K)`. -/
noncomputable def topPst : ℝ :=
  ((topP k C a D G).R / (topP k C a D G).D) ^ 2 / (32 * (topP k C a D G).K)

/-- The length of the octave. -/
noncomputable def topMb : ℝ := octBoundR (topP k C a D G) (topOb Cb c D G)

/-- The bill of the octave. -/
noncomputable def topBO : ℝ := octBillR (topP k C a D G) (topPst k C a D G) (topDelta D G) (topCo Co c D G)

/-- The bill of the run, phase by phase (`run_ecostN_le`). -/
noncomputable def topRunR : ℝ :=
  topBL k C D G + ((topNr D G : ℝ) + (topF2b k C D G + topMb k C a Cb c D G)) * 2 * topPL k C D G +
    (topBV D G + ((topF2b k C D G + topMb k C a Cb c D G) * 2 * topDelta D G +
      (topBF k C D G + (topMb k C a Cb c D G * 2 * topPF k C D G + topBO k C a Co c D G))))

/-- The bill of the exit (`exitStage_spec`). -/
noncomputable def topExitR : ℝ := 20 * (topRunR k C a Co Cb c D G + 200000 * exitM G / G)

end Bill

/-- The facts of large `D` that the middle range reads at `(D, G)`, for the constants `k`, `C`, `a` of link 1, `C_o`,
`C_b`, `c` of Lemma 7.7 of the paper and the constants `C_S`, `s` of the bound. -/
structure TopAsympAt (k : LGConst) (C : ℝ) (a : ℕ) (Co Cb : ℝ) (c : ℕ) (CS : ℝ) (s : ℕ) (D : ℕ) (G : ℝ) : Prop where
  D_ge : 13 ≤ D
  delta_lt : topDelta D G < 1
  h2_le : topH2 D G ≤ 1 / 10
  rho1 : k.ceta / (k.CD * k.CF) * (√k.Chor * log (2 * D / topH1 D G) ^ 4 / topH1 D G + 1) * (2 / 5 * G) ≤ 1
  rho2 : k.ceta / (k.CD * k.CF) * (√k.Chor * log (2 * D / topH2 D G) ^ 4 / topH2 D G + 1) *
    (2 / 5 * (2 * topH1 D G / frameCE)) ≤ 1 / 100
  regime : Regime (topP k C a D G)
  fail : max C 0 / topN1 k D G + max C 0 / topN2 k D G + ((topP k C a D G).Ntot + 3) * topDelta D G ≤ 29 / 1000
  bill : G * topExitR k C a Co Cb c D G ≤ CS * (D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ s

end BcoDim.Oct30.TopOct
