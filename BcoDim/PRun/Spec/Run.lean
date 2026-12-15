/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PRun.LoopDefs
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Interface: the count of the perspective run (Theorem "The count" on the loop)

The loop `loopM P St Sv` (LoopDefs.lean) of the stage `St` and the solve `Sv`, from `(θ, ξ₀)`, read in scaled
frame coordinates; the frame parameter `θ` of the solve (the anchor's frame and the reference value) is fixed along
the loop, and the exact operation `vOp` is the one at that `θ`. Its guarantees hold for every noise of the class N3
under hypotheses each of which is a property of the frame or of one machine at one input, so that the assembly
supplies them from the components:

* `PSFrame`: the scaled free energy `J`, convex and `1`-smooth with gradient `∇J` (the two first-order
  inequalities), `J ≥ 0`, `J(ū) ≤ J_ū`, `J(ξ₀) ≤ J_{ξ₀}`, `‖ū‖ ≤ K`, `‖ξ₀ - ū‖ ≤ c_{ξ₀} K`; the set `S` inside the ball
  of radius `K` holding `ū/2`.
* `StageHypPS`: at every centre `y` with `J(y) ≤ C_J K²` and every held vector `‖s‖ ≤ K`, the stage's output `a`
  fails the good event `StageGood` (with `n = a + ∇J(y)`: `|⟪n, w⟫| ≤ b^S_F` on `S`, `|⟪n, s⟫| ≤ (2 b_U/K) ‖s‖`,
  `‖n‖ ≤ 1`) with probability at most `p_st`. `StageBillPS`: its expected bill is at most `B₀ + B₁ J(y)` there.
* `SolveHypPS`: at the parameter `θ` and every admissible input (`‖a‖ ≤ a_ab`, `‖s‖ ≤ K`) the output's law is
  square integrable, its mean is within `c_s/K` of the exact output `vOp a s` and its second moment about it is at
  most `c_s/K`.
  `SolveBillPS`: its expected bill at `θ` is at most `B_sv` there.
* `VOpHyp`: the exact operation's lead `⟪a - vOp a s, ū - s⟫ ≤ 2 β_lead`, its sign bound for `a = g + n` with the
  `V` part of `n` at most `ν` on `S` and `C ν ≤ min(b, 1)` (`U = span s`, `V = U^⊥`), and its size `‖vOp a s‖ ≤ v_max`,
  at admissible inputs. The assembly derives them from `PerspLeadSpec` and `PerspSignSpec`.

The conclusions, under every noise of the class N3:

* `LoopFailSpec` (Theorem "The count" (d), (e)): the loop aborts or ends at `J(ξ_N) > c_out` with probability at most
  `ε_run = N (p_st + p_cheb) + N w/a_Y² + N q/a_Y` (the stages' failures, Chebyshev on the solve's abort,
  Kolmogorov's inequality on the solve terms, Markov on their squares; `a_Y = x K²/3`).
* `LoopLevelSpec` (Theorem "The count" (a), (b)): `𝔼 J(ξ_N) ≤ P̄/(c_A K²)` with `P̄ = (1 + r)^N ((c_A J_{ξ₀} + 1/2) K² + N c)`
  the bound of the expected potential `A_t J(ξ_t) + ‖s_t - ū‖²/2` (`r = p_st c_{r1}`, `c = K μ + p_st K² c_{r0}`).
* `LoopBillSpec` (Theorem "The count" (c), the loop's part): the expected bill is at most `N (B₀ + B₁ C_y + B_sv)`,
  `C_y = Y_max² + 2 P̄/(c_A K²)`.
* `LoopPathSpec` (PATH (b) at the end): on almost every path the final iterate (frozen after an abort) lies within
  `C_ξ K` of `ū`, so that the final phase's ball holds its comparator.

`RunSpecPS` is the four together. The constants are explicit functions of `PSParams`; `PSParams.Valid` lists what the
proofs use (positivity, `c_k² ≤ c_A/4`, `C_run K ≤ N ≤ C_run K + 1`, the sign condition `C (b^S_F + 2 b_U) ≤ min(b, 1)`,
the proviso `(C_run + 1)(D + c̄ c_s) ≤ x/3`, and the force bound on the good event `2 (2 J_good + Y_good²) ≤
(a_ab - 1)²`).

Junk values: `p_cheb = c_s/(K (C_v - v_max)²)` with `C_v > v_max` and `K ≥ 1` under `Valid`; `Real.sqrt` of
nonnegative reals; the failure event is read with the outer measure (`J` need not be measurable).
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal
open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.PRun

namespace PSParams

variable (P : PSParams)

/-- `a_max = c_A + c_k (C_run + 1)`, so that `A_t ≤ a_max K²` for `t ≤ N`. -/
noncomputable def amax : ℝ := P.cA + P.ck * (P.Crun + 1)

/-- The room `δ = C_v - v_max` of the solve's abort. -/
noncomputable def dv : ℝ := P.Cv - P.vmax

/-- `c̄ = 2 c_k + a_max (a_ab + 1)/2`, so that the solve terms are `⟪ε, c⟫` with `‖c‖ ≤ c̄ K²`. -/
noncomputable def cbar : ℝ := 2 * P.ck + P.amax * (P.aAb + 1) / 2

/-- The pathwise terms of a good stage, per unit of `K`: the lead, (P1), the sign and (P2). -/
noncomputable def Dc : ℝ :=
  2 * P.ck * P.blead + 2 * P.ck * (P.bSF + P.bU) + P.amax * P.Csg * (P.bSF + 2 * P.bU) / 2 +
    P.amax * P.aAb * P.bU

/-- `C_ξ = c_{ξ₀} + C_v (C_run + 1)/2`: `‖ξ_t - ū‖ ≤ C_ξ K` on every path before an abort. -/
noncomputable def Cxi : ℝ := P.cxi0 + P.Cv * (P.Crun + 1) / 2

/-- `Y_max = (c_k/c_A)(2 + C_ξ)`: `‖y_t - ξ_t‖ ≤ Y_max` on every path before an abort. -/
noncomputable def Ymax : ℝ := P.ck / P.cA * (2 + P.Cxi)

/-- The drift `μ` of the potential per unit of `K` on a good stage (Lemma "Drift"). -/
noncomputable def muD : ℝ :=
  P.Dc + P.ck * P.Jub + P.cbar * P.cs * (1 + 1 / P.dv) + 3 / 4 * P.amax * P.cs

/-- The crude step (Lemma "One step" (iii)) per unit of `K²`, the part free of the potential. -/
noncomputable def cr0 : ℝ :=
  2 * P.ck * (P.Cv + 1 / 2) + P.amax * P.Cv ^ 2 / 2 + (2 * P.ck + P.amax) * P.Ymax ^ 2 + P.ck * P.Jub

/-- The crude step's coefficient of the potential. -/
noncomputable def cr1 : ℝ := 2 * (2 * P.ck + P.amax) / P.cA

/-- The growth rate `r = p_st c_{r1}` of the expected potential. -/
noncomputable def rD : ℝ := P.pst * P.cr1

/-- The additive drift `c = K μ + p_st K² c_{r0}` of the expected potential. -/
noncomputable def cD : ℝ := P.K * P.muD + P.pst * (P.K ^ 2 * P.cr0)

/-- The bound `P̄ = (1 + r)^N ((c_A J_{ξ₀} + 1/2) K² + N c)` of the expected potential (Theorem "The count" (a)). -/
noncomputable def Pbar : ℝ := (1 + P.rD) ^ P.N * ((P.cA * P.Jxi0 + 1 / 2) * P.K ^ 2 + P.N * P.cD)

/-- The bound of the expected level `𝔼 J(ξ_t)` (Theorem "The count" (b)). -/
noncomputable def levelB : ℝ := P.Pbar / (P.cA * P.K ^ 2)

/-- The bound `C_y = Y_max² + 2 P̄/(c_A K²)` of the expected level of a centre. -/
noncomputable def Cy : ℝ := P.Ymax ^ 2 + 2 * P.levelB

/-- The bound of the loop's expected bill (Theorem "The count" (c), the loop's part). -/
noncomputable def billB : ℝ := P.N * (P.B0 + P.B1 * P.Cy + P.Bsv)

/-- `J_good`: the level of an iterate on the good event. -/
noncomputable def Jgood : ℝ := (P.cA * P.Jxi0 + 1 / 2 + P.x) / P.cA

/-- The bound of `Σ ‖v_i‖²` on the good event. -/
noncomputable def Vsq : ℝ := 8 * (P.cA * P.Jxi0 + 1 / 2 + P.x + (P.Crun + 1) * P.ck * P.Jub) / P.cA

/-- `Y_good`: the bound of `‖y_t - ξ_t‖` on the good event. -/
noncomputable def Ygood : ℝ :=
  P.ck / P.cA * (2 + P.cxi0 + Real.sqrt (P.Crun + 1) * (Real.sqrt P.Vsq + Real.sqrt (4 * P.x / (9 * P.cA))) / 2)

/-- The output level `c_out` on the good event (Theorem "The count" (e)). -/
noncomputable def cout : ℝ := (P.cA * P.Jxi0 + 1 / 2 + P.x + P.Crun * P.ck * P.Jub) / (P.cA + P.Crun * P.ck)

/-- The bound `w` of the conditional second moment of a centred solve term, `c̄² K³ c_s (1 + 3 c_s/K)`. -/
noncomputable def kolW : ℝ := P.cbar ^ 2 * P.K ^ 3 * P.cs * (1 + 3 * P.cs / P.K)

/-- The bound `q = (3/4) a_max K c_s` of the conditional mean of a square term. -/
noncomputable def mrkQ : ℝ := 3 / 4 * P.amax * P.K * P.cs

/-- The level `a_Y = x K²/3` of the martingale and of the squares. -/
noncomputable def aY : ℝ := P.x * P.K ^ 2 / 3

/-- Chebyshev's bound `c_s/(K δ²)` of the solve's abort. -/
noncomputable def pcheb : ℝ := P.cs / (P.K * P.dv ^ 2)

/-- `ε_run = N (p_st + p_cheb) + N w/a_Y² + N q/a_Y`. -/
noncomputable def epsRun : ℝ := P.N * (P.pst + P.pcheb) + P.N * P.kolW / P.aY ^ 2 + P.N * P.mrkQ / P.aY

/-- What the count uses of the parameters. -/
structure Valid : Prop where
  K_ge : 1 ≤ P.K
  cA_pos : 0 < P.cA
  ck_pos : 0 < P.ck
  ck_sq : P.ck ^ 2 ≤ P.cA / 4
  Crun_nonneg : 0 ≤ P.Crun
  N_ge : P.Crun * P.K ≤ P.N
  N_le : (P.N : ℝ) ≤ P.Crun * P.K + 1
  aAb_ge : 1 ≤ P.aAb
  vmax_nonneg : 0 ≤ P.vmax
  vmax_lt : P.vmax < P.Cv
  x_pos : 0 < P.x
  Jub_nonneg : 0 ≤ P.Jub
  Jub_le : P.Jub ≤ P.Jxi0
  cxi0_ge : 2 ≤ P.cxi0
  CJ_ge : 2 * P.Jub + 2 * Real.sqrt (2 * P.Jub) * P.Cxi + P.Cxi ^ 2 + P.Ymax ^ 2 ≤ P.CJ
  pst_nonneg : 0 ≤ P.pst
  bSF_nonneg : 0 ≤ P.bSF
  bU_nonneg : 0 ≤ P.bU
  Csg_nonneg : 0 ≤ P.Csg
  blead_nonneg : 0 ≤ P.blead
  cs_nonneg : 0 ≤ P.cs
  B0_nonneg : 0 ≤ P.B0
  B1_pos : 0 < P.B1
  Bsv_nonneg : 0 ≤ P.Bsv
  sign : P.Csg * (P.bSF + 2 * P.bU) ≤ min P.bp 1
  proviso : (P.Crun + 1) * (P.Dc + P.cbar * P.cs) ≤ P.x / 3
  grad : 2 * (2 * P.Jgood + P.Ygood ^ 2) ≤ (P.aAb - 1) ^ 2

end PSParams

section Hyps

variable {X Θ E : Type} [MeasurableSpace X] [MeasurableSpace Θ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The frame of the count: the scaled free energy `J` (convex, `1`-smooth with gradient `∇J`, nonnegative), the
comparator `ū`, the start `ξ₀`, and the set `S` of the stage's good event inside the ball of radius `K`, holding
`ū/2`. -/
structure PSFrame (P : PSParams) (J : E → ℝ) (gJ : E → E) (S : Set E) (ub xi0 : E) : Prop where
  upper : ∀ x x', J x' ≤ J x + ⟪gJ x, x' - x⟫ + 1 / 2 * ‖x' - x‖ ^ 2
  lower : ∀ x x', J x + ⟪gJ x, x' - x⟫ ≤ J x'
  nonneg : ∀ x, 0 ≤ J x
  Jub : J ub ≤ P.Jub
  Jxi0 : J xi0 ≤ P.Jxi0
  ub_le : ‖ub‖ ≤ P.K
  xi0_ub : ‖xi0 - ub‖ ≤ P.cxi0 * P.K
  S_le : ∀ w ∈ S, ‖w‖ ≤ P.K
  half_mem : (1 / 2 : ℝ) • ub ∈ S

/-- The stage's good event at the centre `y` for the held vector `s`, for the output `a`, with `n = a - g`,
`g = -∇J(y)`: `|⟪n, w⟫| ≤ b^S_F` on `S`, `|⟪n, s⟫| ≤ (2 b_U/K) ‖s‖` and `‖n‖ ≤ 1`. -/
def StageGood (P : PSParams) (gJ : E → E) (S : Set E) (y s a : E) : Prop :=
  (∀ w ∈ S, |⟪a + gJ y, w⟫| ≤ P.bSF) ∧ |⟪a + gJ y, s⟫| ≤ 2 * P.bU / P.K * ‖s‖ ∧ ‖a + gJ y‖ ≤ 1

variable [MeasurableSpace E]

/-- The stage's hypothesis: at every centre with `J(y) ≤ C_J K²` and every held vector `‖s‖ ≤ K`, the good event
fails with probability at most `p_st`, under every noise of the class N3. -/
def StageHypPS (P : PSParams) (ℓ : X → ℝ) (J : E → ℝ) (gJ : E → E) (S : Set E) (St : Machine X E E) : Prop :=
  ∀ N ∈ noiseN3, ∀ y s : E, J y ≤ P.CJ * P.K ^ 2 → ‖s‖ ≤ P.K →
    St.olawN N ℓ y {a | ¬ StageGood P gJ S y s a} ≤ ENNReal.ofReal P.pst

/-- The stage's bill: at every centre with `J(y) ≤ C_J K²`, at most `B₀ + B₁ J(y)` in mean. -/
def StageBillPS (P : PSParams) (ℓ : X → ℝ) (b : X → ℝ≥0∞) (J : E → ℝ) (St : Machine X E E) : Prop :=
  ∀ N ∈ noiseN3, ∀ y : E, J y ≤ P.CJ * P.K ^ 2 → St.ecostN N ℓ b y ≤ ENNReal.ofReal (P.B0 + P.B1 * J y)

/-- The exact perspective operation as the count reads it, at admissible inputs (`‖a‖ ≤ a_ab`, `‖s‖ ≤ K`): the lead
on `ū - s`, the sign bound for `a = g + n` with `U = span s` and `V = U^⊥`, the size. -/
structure VOpHyp (P : PSParams) (S : Set E) (ub : E) (vOp : E → E → E) : Prop where
  lead : ∀ a s : E, ‖a‖ ≤ P.aAb → ‖s‖ ≤ P.K → ⟪a - vOp a s, ub - s⟫ ≤ 2 * P.blead
  sign : ∀ (a s g : E) (ν : ℝ), ‖a‖ ≤ P.aAb → ‖s‖ ≤ P.K →
    (∀ w ∈ S, ⟪(ℝ ∙ s)ᗮ.starProjection (a - g), w⟫ ≤ ν) → P.Csg * ν ≤ min P.bp 1 →
    -(P.Csg * ν / P.K) - ⟪(ℝ ∙ s).starProjection (a - g), (ℝ ∙ s).starProjection a⟫ ≤ ⟪g - vOp a s, vOp a s⟫
  size : ∀ a s : E, ‖a‖ ≤ P.aAb → ‖s‖ ≤ P.K → ‖vOp a s‖ ≤ P.vmax

/-- The solve's hypothesis at the parameter `θ`: at every admissible input, the output's law is square integrable,
its mean is within `c_s/K` of `vOp a s` and its second moment about `vOp a s` is at most `c_s/K`, under
every noise of the class N3. -/
def SolveHypPS (P : PSParams) (ℓ : X → ℝ) (vOp : E → E → E) (Sv : Machine X (Θ × (E × E)) E) (θ : Θ) : Prop :=
  ∀ N ∈ noiseN3, ∀ a s : E, ‖a‖ ≤ P.aAb → ‖s‖ ≤ P.K →
    MemLp id 2 (Sv.olawN N ℓ (θ, (a, s))) ∧
      ‖∫ v, v ∂(Sv.olawN N ℓ (θ, (a, s))) - vOp a s‖ ≤ P.cs / P.K ∧
      ∫ v, ‖v - vOp a s‖ ^ 2 ∂(Sv.olawN N ℓ (θ, (a, s))) ≤ P.cs / P.K

/-- The solve's bill at the parameter `θ`: at every admissible input, at most `B_sv` in mean. -/
def SolveBillPS (P : PSParams) (ℓ : X → ℝ) (b : X → ℝ≥0∞) (Sv : Machine X (Θ × (E × E)) E) (θ : Θ) : Prop :=
  ∀ N ∈ noiseN3, ∀ a s : E, ‖a‖ ≤ P.aAb → ‖s‖ ≤ P.K → Sv.ecostN N ℓ b (θ, (a, s)) ≤ ENNReal.ofReal P.Bsv

end Hyps

/-- Theorem "The count" (d), (e) on the loop: it aborts or ends above `c_out` with probability at most `ε_run`. -/
def LoopFailSpec : Prop :=
  ∀ (P : PSParams) (X Θ E : Type) [MeasurableSpace X] [Inhabited X] [MeasurableSpace Θ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
    P.Valid →
    ∀ (St : Machine X E E) (Sv : Machine X (Θ × (E × E)) E) (θ : Θ) (ℓ : X → ℝ) (J : E → ℝ) (gJ : E → E)
      (S : Set E) (ub xi0 : E) (vOp : E → E → E),
      Measurable ℓ → PSFrame P J gJ S ub xi0 → VOpHyp P S ub vOp → StageHypPS P ℓ J gJ S St →
      SolveHypPS P ℓ vOp Sv θ →
      ∀ N ∈ noiseN3, (loopM P St Sv).olawN N ℓ (θ, xi0) {o | o.2 = true ∨ P.cout < J o.1} ≤ ENNReal.ofReal P.epsRun

/-- Theorem "The count" (a), (b) on the loop: the expected level of the final iterate (frozen after an abort) is at most
`P̄/(c_A K²)`. -/
def LoopLevelSpec : Prop :=
  ∀ (P : PSParams) (X Θ E : Type) [MeasurableSpace X] [Inhabited X] [MeasurableSpace Θ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
    P.Valid →
    ∀ (St : Machine X E E) (Sv : Machine X (Θ × (E × E)) E) (θ : Θ) (ℓ : X → ℝ) (J : E → ℝ) (gJ : E → E)
      (S : Set E) (ub xi0 : E) (vOp : E → E → E),
      Measurable ℓ → PSFrame P J gJ S ub xi0 → VOpHyp P S ub vOp → StageHypPS P ℓ J gJ S St →
      SolveHypPS P ℓ vOp Sv θ →
      ∀ N ∈ noiseN3, ∫⁻ o, ENNReal.ofReal (J o.1) ∂((loopM P St Sv).olawN N ℓ (θ, xi0)) ≤ ENNReal.ofReal P.levelB

/-- Theorem "The count" (c) on the loop: its expected bill is at most `N (B₀ + B₁ C_y + B_sv)`. -/
def LoopBillSpec : Prop :=
  ∀ (P : PSParams) (X Θ E : Type) [MeasurableSpace X] [Inhabited X] [MeasurableSpace Θ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
    P.Valid →
    ∀ (St : Machine X E E) (Sv : Machine X (Θ × (E × E)) E) (θ : Θ) (ℓ : X → ℝ) (b : X → ℝ≥0∞) (J : E → ℝ)
      (gJ : E → E) (S : Set E) (ub xi0 : E) (vOp : E → E → E),
      Measurable ℓ → Measurable b → PSFrame P J gJ S ub xi0 → VOpHyp P S ub vOp → StageHypPS P ℓ J gJ S St →
      StageBillPS P ℓ b J St → SolveHypPS P ℓ vOp Sv θ → SolveBillPS P ℓ b Sv θ →
      ∀ N ∈ noiseN3, (loopM P St Sv).ecostN N ℓ b (θ, xi0) ≤ ENNReal.ofReal P.billB

/-- PATH (b) at the end of the loop: the final iterate, frozen after an abort, lies within `C_ξ K` of `ū` on almost
every path. -/
def LoopPathSpec : Prop :=
  ∀ (P : PSParams) (X Θ E : Type) [MeasurableSpace X] [Inhabited X] [MeasurableSpace Θ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
    P.Valid →
    ∀ (St : Machine X E E) (Sv : Machine X (Θ × (E × E)) E) (θ : Θ) (ℓ : X → ℝ) (J : E → ℝ) (gJ : E → E)
      (S : Set E) (ub xi0 : E),
      Measurable ℓ → PSFrame P J gJ S ub xi0 →
      ∀ N ∈ noiseN3, ∀ᵐ o ∂((loopM P St Sv).olawN N ℓ (θ, xi0)), ‖o.1 - ub‖ ≤ P.Cxi * P.K

/-- The count of the perspective run: Theorem "The count" (a) to (e) on the loop, and PATH (b) at its end. -/
def RunSpecPS : Prop := LoopFailSpec ∧ LoopLevelSpec ∧ LoopBillSpec ∧ LoopPathSpec

end BcoDim.PRun
