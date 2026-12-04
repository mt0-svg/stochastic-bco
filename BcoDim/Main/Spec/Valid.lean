/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Asymp

@[expose] public section

/-!
# Interface: the parameters of the run are valid at every large `n`

`ParamsValidSpec` (BcoDim/Main/Params.lean) is cut into one statement per component of `Point.Valid`, each at every
large `n`, uniformly in `G` in the range, for every valid input; `params_valid_of` assembles them.

* `PosSpec`: the positivity and the first orders of the parameters, gathered in `Point.Pos` (from the order Specs of
  BcoDim/Main/Spec/Orders.lean).
* `SharesSpec`: the stage's shares vanish at the rate `n^{-ρ}` up to `ℓ²` (`b_F`, `b_S`, `b_ng`), `b_norm ≤ 1`, and
  `b_Lip` is at least `n^{-ρ}` over a power of `ℓ` (the shares lemma and the limits of the budget, item (a); the
  lower bound gives `K b_F → ∞`).
* `StageRegimeSpec`, `StageFailSpec`, `PeelValidSpec`, `SolveValidSpec`, `OriginValidSpec`, `TiltValidSpec`,
  `CountValidSpec`, `SolveBridgeSpec`: the conjuncts of `Point.Valid`.

Junk values: on the range `G > 0`, and every statement holds only from some `n` on, past the small `n` where a
logarithm or a ceiling is degenerate.
-/

open Real

namespace BcoDim.Main

/-- The positivity of the parameters and their first orders, at a point. -/
structure Point.Pos (P : Point) : Prop where
  n_ge : 1000 ≤ P.n
  G_pos : 0 < P.G
  G_le : P.G ≤ (P.n : ℝ) ^ (-(P.E.g : ℝ))
  G_le_one : P.G ≤ 1
  ell_ge : 1 ≤ P.ell
  κ_ge : 1 ≤ P.κ
  h_pos : 0 < P.h
  C1h_le : P.A.C1 * P.h ≤ 1
  h1_pos : 0 < P.h1
  h1_le : P.h1 ≤ 1
  L_ge : P.ell / 2 ≤ log (2 * P.n / P.h1)
  L_le : log (2 * P.n / P.h1) ≤ 2 * P.ell
  n1_ge : 2 ≤ P.n1
  D1_ge : (P.n : ℝ) ≤ P.D1
  D1_le_D : P.D1 ≤ P.D
  C0_ge : 25 ≤ P.C0
  wn_nonneg : 0 ≤ P.wn
  cR_ge : P.A.cR0 ≤ P.cR
  cR_ge_wn : P.A.cR0 * P.wn ≤ P.cR
  R0_pos : 0 < P.R0
  R0_le : P.R0 ≤ P.D
  r_ge : 1 ≤ P.r
  K_ge : 8 * √2 * P.r ≤ P.K
  K_le : (P.K : ℝ) ≤ 8 * √2 * P.r + 1
  Mb_ge : 6 ≤ P.Mb
  wsharp_nonneg : 0 ≤ P.wsharp
  bng_nonneg : 0 ≤ P.stage.bng
  bLip_pos : 0 < P.stage.bLip
  bF_pos : 0 < P.bF
  bS_pos : 0 < P.stage.bS
  Ap_pos : 0 < P.Ap
  ε_pos : 0 < P.ε
  δt_pos : 0 < P.δt
  η_pos : 0 < P.η
  Λ_pos : 0 < P.Λ
  Cb_pos : 0 < P.Cb
  σh_pos : 0 < P.σh

/-- The parameters are positive and of their first orders at every large `n`. -/
def PosSpec : Prop :=
  ∀ I : Inputs, I.Valid → I.Eventually Point.Pos

/-- The stage's shares: `b_F`, `b_S`, `b_ng` at most `C n^{-ρ} ℓ²`, `b_norm ≤ 1` and `n^{-ρ} ≤ C ℓ^{a_w + 1} b_Lip`. -/
def SharesSpec : Prop :=
  ∀ I : Inputs, I.Valid → ∃ C : ℝ, 0 < C ∧ I.Eventually fun P =>
    P.bF ≤ C * (P.n : ℝ) ^ (-(P.E.ρ : ℝ)) * P.ell ^ 2 ∧
    P.stage.bS ≤ C * (P.n : ℝ) ^ (-(P.E.ρ : ℝ)) * P.ell ^ 2 ∧
    P.stage.bng ≤ C * (P.n : ℝ) ^ (-(P.E.ρ : ℝ)) * P.ell ^ 2 ∧
    P.stage.bNorm ≤ 1 ∧
    (P.n : ℝ) ^ (-(P.E.ρ : ℝ)) ≤ C * P.ell ^ (P.aw + 1) * P.stage.bLip

/-- The stage's regime (R') at the run's parameters. -/
def StageRegimeSpec : Prop :=
  ∀ I : Inputs, I.Valid → I.Eventually fun P => P.stage.Regime'

/-- The stages' failure budget, `K r² p_st ≤ pstBudget`. -/
def StageFailSpec : Prop :=
  ∀ I : Inputs, I.Valid → I.Eventually fun P => (P.K : ℝ) * P.r ^ 2 * P.stage.pst ≤ P.A.pstBudget

/-- The peel's and the sign step's inequalities. -/
def PeelValidSpec : Prop :=
  ∀ I : Inputs, I.Valid → I.Eventually fun P => P.peel.Valid

/-- The solve's inequalities. -/
def SolveValidSpec : Prop :=
  ∀ I : Inputs, I.Valid → I.Eventually fun P => P.solve.Valid

/-- The origin's inequalities. -/
def OriginValidSpec : Prop :=
  ∀ I : Inputs, I.Valid → I.Eventually fun P => P.origin.Valid

/-- The tilts' inequalities. -/
def TiltValidSpec : Prop :=
  ∀ I : Inputs, I.Valid → I.Eventually fun P => P.tilt.Valid

/-- The count's inequalities (the limits of the budget). -/
def CountValidSpec : Prop :=
  ∀ I : Inputs, I.Valid → I.Eventually fun P => P.count.Valid

/-- The facts of the bridge from the solve to the count's `SolveHyp`. -/
def SolveBridgeSpec : Prop :=
  ∀ I : Inputs, I.Valid → I.Eventually Point.SolveBridge

/-- `params_valid` from its components. -/
theorem params_valid_of (hS : StageRegimeSpec) (hF : StageFailSpec) (hP : PeelValidSpec) (hV : SolveValidSpec)
    (hO : OriginValidSpec) (hT : TiltValidSpec) (hC : CountValidSpec) (hB : SolveBridgeSpec) :
    ParamsValidSpec := by
  intro I hI
  refine ((((((hS I hI).and (hP I hI)).and (hV I hI)).and (hO I hI)).and (hT I hI)).and
    (((hC I hI).and (hF I hI)).and (hB I hI))).mono ?_
  rintro P ⟨⟨⟨⟨⟨hs, hp⟩, hv⟩, ho⟩, ht⟩, ⟨hc, hf⟩, hb⟩
  exact ⟨hs, hp, hv, ho, ht, hc, hf, hb⟩

end BcoDim.Main
