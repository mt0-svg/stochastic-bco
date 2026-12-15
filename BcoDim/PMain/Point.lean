/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PRun.Spec.Run
public import BcoDim.PRun.Spec.VOp
public import BcoDim.PRun.CutSolve
public import BcoDim.PRun.Final
public import BcoDim.Stage.Centre.Spec

/-!
# A point of the perspective run: the parameters of its components and their links

The run of the octave by route PS (Table 1 of the paper) at the scale `G` in dimension `n`, read through its
components, each with its own parameter block:

* link 1 (`Link1N k C_w a_w`) at the level `h/2`, with the confidence `δ₁`: its horizon `n₁ = anchorHorizon k n (h/2)`
  and its depth `D₁ = (anchorPar k n n₁).D1` (`PSPoint.n1`, `PSPoint.D1`);
* the reference value (Lemma "Reference value", `refTest`): `J_ref` groups of `N_ref` pairs, the variance proxy `v_ref`;
* the loop and its count (`BcoDim.PRun.PSParams`), in scaled frame coordinates `ξ = x/R`;
* the perspective solve (`BcoDim.Persp.PSParams`);
* the stage (`StageParams`, the stage of `lemmaStage_at`), read at the frame point `R y` and at the centre level
  `Λ = C_J K²` (`PSPoint.Lam`);
* the final phase `finalM (finalParRho Q ρ_f) Q` at the stage's octave parameters `Q` (`PSPoint.Q`) on the ball of
  radius `ρ_f`.

`PSPoint.Valid` lists what the assembly (`topPS_at`, BcoDim/PMain/TopAt.lean) uses: the validity of each component
and the links between the blocks. Every field is a closed fact about the parameters; its docstring says where it is
used. No field is a formula in `(n, G)`: the lane that fixes the point (I1) chooses the parameters and discharges the
fields for large `n`.

Junk values: no field divides except `√(v_ref/N_ref)` (with `N_ref > 0`, `n ≥ 1`), `2n/(h/2)` (with `h > 0`) and
`29 G/(60 C₀)` (with `C₀ ≥ 25` from the stage's regime); `Real.log` is read at `2n/(h/2) ≥ 1`.
-/

@[expose] public section

open Real

namespace BcoDim.PMain

open BcoDim.Lib.Bandit BcoDim.Count BcoDim.PRun Anchor

/-- The parameters of the run of the octave by route PS, component by component. -/
structure PSPoint where
  /-- The dimension. -/
  n : ℕ
  /-- The scale of the octave. -/
  G : ℝ
  /-- The level unit `h` (`κ G/40` at the point); link 1 runs at the level `h/2`. -/
  h : ℝ
  /-- The frame scale: `ξ = x/R`. -/
  R : ℝ
  /-- Link 1's absolute constants (`Link1N k C_w a_w`). -/
  k : LGConst
  /-- Link 1's constant `C` of `Link1N`. -/
  Cw : ℝ
  /-- Link 1's power of the logarithm in the width (1c). -/
  aw : ℕ
  /-- Link 1's confidence `δ` (its failure is `C_w/n₁ + δ₁`). -/
  δ1 : ℝ
  /-- The reference value's number of groups `J_ref`. -/
  Jr : ℕ
  /-- The reference value's pairs a group `N_ref`. -/
  Nr : ℕ
  /-- The reference value's variance proxy `v_ref ≥ 1 + L²/2`. -/
  vr : ℝ
  /-- The loop and its count. -/
  count : PRun.PSParams
  /-- The perspective solve. -/
  solve : Persp.PSParams
  /-- The stage. -/
  stage : StageParams
  /-- The radius `ρ_f` of the final phase's ball. -/
  rhoF : ℝ

namespace PSPoint

variable (P : PSPoint)

/-- Link 1's horizon at the level `h/2`. -/
noncomputable def n1 : ℕ := anchorHorizon P.k P.n (P.h / 2)

/-- Link 1's depth `D₁` at the level `h/2`. -/
noncomputable def D1 : ℝ := (anchorPar P.k P.n P.n1).D1

/-- The stage's centre level `Λ = C_J K²`: the loop reads the stage at `J(y) ≤ C_J K²`. -/
noncomputable def Lam : ℝ := P.count.CJ * P.count.K ^ 2

/-- The octave parameters of the stage and of the final phase. -/
abbrev Q : OctParams := P.stage.toOctParams

/-- What the run uses of the parameters. -/
structure Valid : Prop where
  /-- Link 1 (`Link1N` asks `1 ≤ n`); `‖retr c‖ ≤ n^{1/2}`. -/
  n_pos : 1 ≤ P.n
  /-- Link 1's level `h/2 > 0`; Lemma "The cut" (`cut_psHyp`). -/
  h_pos : 0 < P.h
  /-- Lemma "The cut" (`cut_psHyp`: `5h/4 ≤ 1`); link 1's level `h/2 ≤ 1`. -/
  h_le : P.h ≤ 4 / 5
  /-- Link 1's confidence (`Link1N`). -/
  δ1_pos : 0 < P.δ1
  /-- Link 1's confidence (`Link1N`). -/
  δ1_lt : P.δ1 < 1
  /-- Link 1's constant: the width bound (1c) is nonnegative (the width of `R S`, Lemma "The cut" (e)). -/
  Cw_nonneg : 0 ≤ P.Cw
  /-- `ρ_v ≤ 1` at a centre of excess at most `G` (link 1's good event asks `ρ_v ≤ 9.9`; the start's depth
  `(1 + ρ_v)^{1/2} D₁ ≤ 2^{1/2} D₁`, `PSFrame.xi0_ub`). -/
  rho : ∀ (f : Euc P.n → ℝ) (xo v : Euc P.n), anchorLoss f v - anchorLoss f xo ≤ P.G →
    linkRho P.k (P.h / 2) f xo v ≤ 1
  /-- The dilation of Lemma "The cut" (e) (`gaussianWidth_le_of_dilate` at `D₁ ≤ K R`). -/
  D1_pos : 0 < P.D1
  /-- The comparator in the held ball (`PSFrame.ub_le`); the start (`PSFrame.xi0_ub`); Lemma "The cut" (e). -/
  D1_le : P.D1 ≤ P.count.K * P.R
  /-- Lemma "The cut" (e): the width of `R S` is at most `(3 K R/D₁ + 7) C_w log^{a_w} n ≤ 13 C_w log^{a_w} n`. -/
  KR_le : P.count.K * P.R ≤ 2 * P.D1
  /-- Lemma "Reference value" (`RefDevSpec`: `N > 0`). -/
  Nr_pos : 0 < P.Nr
  /-- Lemma "Reference value": the variance proxy at the frame's Lipschitz constant `L = (5/2)(2/n)^{1/2}`. -/
  vr_ge : 1 + (5 / 2 * √(2 / (P.n : ℝ))) ^ 2 / 2 ≤ P.vr
  /-- Lemma "Reference value"'s good event `|f_ref - F_{1/2}(0)| ≤ h/4` (Lemma "The cut", `cut_psHyp`). -/
  ref_dev : 2 * √(P.vr / P.Nr) ≤ P.h / 4
  /-- The stage's regime (`lemmaStage_at`); its `RegimeCore` serves the final phase and Lemma 4.2. -/
  stage_reg : P.stage.Regime'
  /-- The stage and the final phase play in the frame of dimension `n`. -/
  stage_n : P.stage.n = P.n
  /-- The stage's scale: `J(y) = (Φ(R y) - f⋆)/G`, `γ G = R²`. -/
  stage_G : P.stage.G = P.G
  /-- The stage's frame scale: `γ = R²/G`, so `J` is `1`-smooth in `y`. -/
  stage_R : P.stage.R = P.R
  /-- The frame's Lipschitz constant `(5/2) C_L n^{-1/2}` with `C_L = 2^{1/2}` (`frameLoss_lip`). -/
  stage_CL : P.stage.CL = √2
  /-- The far body `R S` inside `3D B₂` (`StageFrame'`), and the held line's share `K R b_S/(2D) ≤ b_U`. -/
  stage_D : P.count.K * P.R ≤ 2 * P.stage.D
  /-- Lemma "The cut" (e): the width of the far body `R S` (`StageFrame'.width`). -/
  width : 13 * P.Cw * Real.log (2 * P.n / (P.h / 2)) ^ P.aw * P.n ≤ P.stage.w
  /-- The count (`RunSpecPS`). -/
  count_valid : P.count.Valid
  /-- `J(ū) ≤ J_ū`: `f̂(u) - f⋆ ≤ s h` (smoothing along the anchor's cloud) and `Φ ≤ f̂ + G/50` (`PSFrame.Jub`). -/
  Jub : P.stage.s * P.h + P.G / 50 ≤ P.count.Jub * P.G
  /-- `J(ξ₀) ≤ J_{ξ₀}`: `f̂(x₀) - f⋆ ≤ G + s h` at a centre of excess at most `G` (`PSFrame.Jxi0`). -/
  Jxi0 : P.G + P.stage.s * P.h + P.G / 50 ≤ P.count.Jxi0 * P.G
  /-- `‖ξ₀ - ū‖ ≤ (1 + 2^{1/2}) D₁/R ≤ c_{ξ₀} K` (link 1's (1b), `PSFrame.xi0_ub`). -/
  cxi0 : 1 + √2 ≤ P.count.cxi0
  /-- The stage's failure (`StageHypPS`). -/
  pst : P.stage.pst ≤ P.count.pst
  /-- The stage's share on `S` (`StageHypPS`: `|⟪n, w⟫| ≤ b_F(Λ)` on `S`, from `R S` in the far body). -/
  bSF : P.stage.bFAt P.Lam ≤ P.count.bSF
  /-- The stage's share on the held line (`StageHypPS`: `|⟪n, s⟫| ≤ (R b_S(Λ)/D) ‖s‖ ≤ (2 b_U/K) ‖s‖`). -/
  bU : P.stage.bSAt P.Lam ≤ P.count.bU
  /-- The stage's error in norm (`StageHypPS`: `‖n‖ ≤ γ e_N(Λ)/R = R e_N(Λ)/G ≤ 1`). -/
  eNorm : P.R * P.stage.eNormAt P.Lam ≤ P.G
  /-- The stage's bill, its constant part (`StageBillPS`: the stage's `cost` at `w = m(R y)` with the bound on
  `f̂(c + m(c))` and the mean bound of Lemma 4.2 is `plays (2.2 (Φ(R y) - f⋆) + (29/60) G/C₀)`). -/
  B0 : (stagePlaysN P.Q : ℝ) * (29 / 60 * P.G / P.stage.C0) ≤ P.count.B0
  /-- The stage's bill, its part in `J(y)` (`StageBillPS`). -/
  B1 : (stagePlaysN P.Q : ℝ) * (11 / 5 * P.G) ≤ P.count.B1
  /-- The solve's parameters (`PSSolveSpec`). -/
  solve_valid : P.solve.Valid
  /-- The solve's regime (`PSSolveSpec`). -/
  solve_regime : P.solve.Regime
  /-- The solve's constants fixed by Lemma "The cut" (`cut_psHyp`). -/
  cut : CutConsts P.solve
  /-- The solve plays in the frame of dimension `n` (`PSSolveSpec`, `cut_psHyp`). -/
  solve_d : P.solve.d = P.n
  /-- The solve reads at the frame points `R w ± W/2`: the kernel `M(w) = (F_{1/2}(R w) - f_ref)/h`. -/
  solve_R : P.solve.R = P.R
  /-- The solve's level unit is the run's `h` (`cut_psHyp` at link 1's level `h/2`). -/
  solve_h : P.solve.h = P.h
  /-- The cut's radius is `K`: `S ⊆ K B₂` (`PSFrame.S_le`). -/
  solve_CK : P.solve.CK = 1
  /-- The solve's scale is the count's (`SolveHypPS`: `c/K`; `VOpHyp`: `λ = 1/K`). -/
  K_eq : (P.solve.K : ℝ) = P.count.K
  /-- The stage's abort threshold is admissible for the solve (`PSHyp.a_le`). -/
  aAb_le : P.count.aAb ≤ P.solve.Ca
  /-- The solve's share (`SolveHypPS`). -/
  cs : P.solve.c ≤ P.count.cs
  /-- The sign constant `C = 1 + C_P`, `C_P = P(1) = 3/2` (`VOpHyp.sign` from item (6)). -/
  Csg : 5 / 2 ≤ P.count.Csg
  /-- The sign's `min(b, 1)` (`VOpHyp.sign`). -/
  bp : P.count.bp ≤ P.solve.b
  /-- The lead (`VOpHyp.lead` from `VOpBridgeSpec`). -/
  blead : bleadOf P.solve.b P.solve.ρ P.solve.ω P.solve.lam P.count.K P.count.aAb ≤ P.count.blead
  /-- The size of the exact output (`VOpHyp.size` from `VOpBridgeSpec`). -/
  vmax : vmaxOf P.solve.b P.solve.ω P.solve.lam P.count.aAb ≤ P.count.vmax
  /-- The solve's bill (`SolveBillPS` from `PSSolveSpec`). -/
  Bsv : P.solve.rate * P.solve.playsBound ≤ P.count.Bsv
  /-- The final phase's ball is a true ball (`final_value_rho`, `final_bill_lin_rho`). -/
  rhoF_pos : 0 < P.rhoF
  /-- The final phase's ball holds `c + m(c)` at `Φ(c) - f⋆ ≤ C_J K² G`, which `LoopPathSpec` gives on every path. -/
  rhoF_ge : finalRho P.Q P.Lam ≤ P.rhoF

end PSPoint

end BcoDim.PMain
