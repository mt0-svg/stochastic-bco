/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Const.Exponents
public import BcoDim.Const.Abs
public import BcoDim.Const.AbsLim
public import BcoDim.Const.Stage
public import BcoDim.Const.Peel
public import BcoDim.Const.Solve
public import BcoDim.Const.Origin
public import BcoDim.Count.Spec.Params
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# The parameters of the run as functions of the dimension and the accuracy

`Inputs` gathers what the parameters are built from: the exponents (`Exponents`), the absolute constants (`Abs`), the
constants of link 1 (the anchor's `C_F`, `m` and `C_hor`, and the width bound `C_w log^{a_w}(2n/h₁)` of the cut level
sets), the bottom `exp(-n^{c₁})` of the range of `G`, and the factor `Λ_q` of item 3 at the moment `p`.

At a dimension `n` and an accuracy `G`, the parameters of the run (in the Lean frame):

* the probe scale `κ = n^k`, the level `h = κ G / hDen`, the threshold `τ₀ = G / τDen`;
* link 1 at the level `h₁ = C₁ h / 2` (its frame gives `F₁(m₀) ≤ f⋆ + 2 h₁ = f⋆ + C₁ h`), with the explicit horizon
  `n₁ = ⌈C_hor n³ log⁸(2n/h₁)/h₁²⌉`, `L_P = log max(2, n₁, n, n^{1/2})^m`, the depth `D₁ = (2 C_F n² L_P³)^{1/2}` and the
  width polylogarithm `w_n = C_w log^{a_w}(2n/h₁)`;
* the count's depth `D = (1 + ρ_o) D₁`, `ℓ = log(n/G)`, `C₀ = 25 ℓ`, `c_R = c_R0 max(1, w_n)`,
  `R₀ = n^ρ c_R D/(C₀ n)^{1/2}`, `r = D/R₀`, `K = ⌈8√2 r⌉`, `M = max(6, ⌈log(4·10⁴ r)⌉)`, `B₀ = n`, `δ' = n^{-2}`;
* the far body's width bound at the cap of the cut constant,
  `w♯ = w_n n ((2 + 3ρ_o)(C₁ h/h₁ + 1) + (lo C₁ + C_b^max) h/h₁) + (1 + 2ρ_o) D₁/(2π)^{1/2}` (the far body lemma with
  the width bound of link 1 at the level `h₁`);
* the origin at `η = c' h/D₁`, `δ_o = G/n²`, the Lipschitz constant `Λ = (5/2)(2/n)^{1/2}` of the loss in the frame;
* the peel at the window `A' C_B = R₀² K b_F/(win c_W n)`, the tilt's accuracy
  `δ_t = (2 ε c_δ G/(γ_a K))^{1/2} C_B h/τ₀` with `γ_a = R₀²/(2G)`, the cut constant
  `C_b = max(cut1 b_F C_B, cut2 b_F C_B clip η/δ_t)`;
* the tilts at `δ_T = n^{-5}`; the solve at `σ̂ = c_σ λ_δ^{-1/2}`, `λ_δ = log(2/δ)`, `δ = 1/(64 n)`;
* the count at the peel's parameters with the vote's range `ℓ_B = σ̂/(16 √2 b_sv) + 6/K^{1/2} + 12.4 b_sv/(σ̂ K)` and
  failure `p_v = n^{-5}/K` a stage (the solve in the run).

`Point.Valid` is the conjunction of the components' `Valid` predicates at these parameters (the count's
included), the failure budget of the stages and the facts of the bridge from the solve to the count's `SolveHyp`
(`Point.SolveBridge`).
-/

open Real

namespace BcoDim.Main

/-- What the parameters of the run are built from. -/
structure Inputs where
  /-- The exponents. -/
  E : Exponents
  /-- The absolute constants. -/
  A : Abs
  /-- The anchor's range constant `C_F`. -/
  CF : ℝ
  /-- The exponent `m` of the anchor's `c_P`. -/
  mA : ℕ
  /-- The constant of the anchor's horizon. -/
  Chor : ℝ
  /-- The constant of link 1's width bound. -/
  Cw : ℝ
  /-- The power of the logarithm in link 1's width bound. -/
  aw : ℕ
  /-- The bottom of the range of `G`, `exp(-n^{c₁})`. -/
  c1 : ℝ
  /-- The factor of item 3 at the moment `p`. -/
  Λq : ℝ

/-- The conditions on the inputs under which the parameters are valid at every large `n`, uniformly in `G` in the
range: the absolute constants and the exponents valid, the constants of link 1 positive, and the gaps between the
exponents that the vanishing terms need, each with room `c₁ (4 a_w + 40)` for the powers of `ℓ ≤ 2 n^{c₁}`. -/
structure Inputs.Valid (I : Inputs) : Prop where
  abs : I.A.Valid
  /-- The limits of the count's constants and the solve's vote constants (BcoDim/Const/AbsLim.lean). -/
  absLim : I.A.LimValid
  exps : I.E.Valid
  CF_pos : 0 < I.CF
  mA_pos : 1 ≤ I.mA
  Chor_pos : 0 < I.Chor
  Cw_nonneg : 0 ≤ I.Cw
  Λq_pos : 0 < I.Λq
  /-- The factor of item 3 covers the moment constant at `q = p/2` (BcoDim/Const/Mom.lean). -/
  Λq_mom : Stage.Mom.momK (I.A.p / 2) ≤ I.Λq ^ I.A.p
  c1_pos : 0 < I.c1
  k_pos : 0 < (I.E.k : ℝ)
  /-- The lag of a stage, `κ ≤ n^{1/4}`. -/
  k_le : (I.E.k : ℝ) ≤ 1 / 4
  /-- The level `h = κ G/hDen` is below one on the range. -/
  k_lt_g : (I.E.k : ℝ) < I.E.g
  ρ_pos : 0 < (I.E.ρ : ℝ)
  /-- The shares vanish: `b_F`, `b_S`, `b_ng` are `n^{-ρ}` up to logarithms. -/
  shares : I.c1 * (4 * I.aw + 40) < I.E.ρ
  /-- The tilt's and the peel's terms of the solve's discarded part are below `(G/R₀)²`; with it `ρ < 1/4` gives
  `R₀ ≤ n^{3/2}/(250 C_L)` (condition (A3)). -/
  ρ_lt : 2 * (I.E.ρ : ℝ) + I.c1 * (4 * I.aw + 40) < 1 / 2
  /-- Item 3 at the moment `p` beats the stages' `K r²`. -/
  moment : 3 * (1 / 2 - (I.E.ρ : ℝ)) + I.c1 * (4 * I.aw + 40) < (I.E.k : ℝ) * I.A.p
  /-- The noise event of the stages beats `K r²`. -/
  noise : 3 / 2 + I.c1 * (4 * I.aw + 40) < 5 * (I.E.ρ : ℝ) + 2 * I.E.g + 2 * I.E.k
  /-- Item 5 beats the shares: `b₅ ≍ (ℓ G/κ)^{1/2} ≤ n^{-(g + k)/2} ℓ^{1/2}` is below `n^{-ρ}` up to logarithms. -/
  item5 : 2 * (I.E.ρ : ℝ) + I.c1 * (4 * I.aw + 40) < I.E.g + I.E.k
  /-- Link 1's centre at depth `√2 D₁` with the Lean horizon `n₁ ∝ n³ log⁸(2n/h₁)/h₁²`: `log⁴(2n/h₁) ≪ κ`. -/
  centre : 4 * I.c1 < I.E.k

/-- `G` lies in the range `[exp(-n^{c₁}), n^{-g}]` of the run. -/
def Inputs.InRange (I : Inputs) (n : ℕ) (G : ℝ) : Prop :=
  exp (-(n : ℝ) ^ I.c1) ≤ G ∧ G ≤ (n : ℝ) ^ (-(I.E.g : ℝ))

/-- The inputs at a dimension `n` and an accuracy `G`. -/
structure Point extends Inputs where
  /-- The dimension. -/
  n : ℕ
  /-- The accuracy. -/
  G : ℝ

/-- A property of the points holds at every large `n`, uniformly in `G` in the range. -/
def Inputs.Eventually (I : Inputs) (Q : Point → Prop) : Prop :=
  ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ G : ℝ, I.InRange n G → Q ⟨I, n, G⟩

namespace Point

variable (P : Point)

/-- The probe scale `κ = n^k`. -/
noncomputable def κ : ℝ := (P.n : ℝ) ^ (P.E.k : ℝ)

/-- The level `h = κ G / hDen`. -/
noncomputable def h : ℝ := P.κ * P.G / P.A.hDen

/-- The threshold `τ₀ = G / τDen`. -/
noncomputable def τ0 : ℝ := P.G / P.A.τDen

/-- The level of link 1, `h₁ = C₁ h / 2`. -/
noncomputable def h1 : ℝ := P.A.C1 * P.h / 2

/-- The anchor's horizon `n₁ = ⌈C_hor n³ log⁸(2n/h₁)/h₁²⌉`. -/
noncomputable def n1 : ℕ := ⌈P.Chor * (P.n : ℝ) ^ 3 * log (2 * P.n / P.h1) ^ 8 / P.h1 ^ 2⌉₊

/-- The anchor's logarithm `L_P = log max(2, n₁, n, n^{1/2})^m`. -/
noncomputable def LP : ℝ := log (max (max 2 (P.n1 : ℝ)) (max (P.n : ℝ) √(P.n : ℝ)) ^ P.mA)

/-- The anchor's depth `D₁ = (2 C_F n² L_P³)^{1/2}`. -/
noncomputable def D1 : ℝ := √(2 * (P.CF * (P.n : ℝ) ^ 2 * P.LP ^ 3))

/-- The width polylogarithm of link 1, `w_n = C_w log^{a_w}(2n/h₁)`. -/
noncomputable def wn : ℝ := P.Cw * log (2 * P.n / P.h1) ^ P.aw

/-- The count's depth `D = (1 + ρ_o) D₁`. -/
noncomputable def D : ℝ := (1 + P.A.ρo) * P.D1

/-- The logarithm `ℓ = log(n/G)`. -/
noncomputable def ell : ℝ := log (P.n / P.G)

/-- The temperature constant `C₀ = 25 ℓ`. -/
noncomputable def C0 : ℝ := 25 * P.ell

/-- The radius constant `c_R = c_R0 max(1, w_n)`. -/
noncomputable def cR : ℝ := P.A.cR0 * max 1 (P.wn)

/-- The stage's radius `R₀ = n^ρ c_R D/(C₀ n)^{1/2}`. -/
noncomputable def R0 : ℝ := (P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR * P.D / √(P.C0 * P.n)

/-- The ratio `r = D/R₀`. -/
noncomputable def r : ℝ := P.D / P.R0

/-- The relaxation times `M = max(6, ⌈log(4·10⁴ r)⌉, ⌈log(4.07 r/(30 b₄))⌉)`, with `b₄ = √2 r/(C₀ n)^{1/2}` the share
of item 4 at `B₀ = n`, so that the burn-in is at most `30 b₄ + e^{-M} b₅` (the shares lemma). -/
noncomputable def Mb : ℕ :=
  max (max 6 ⌈log (40000 * P.r)⌉₊) ⌈log (4.07 * √(P.C0 * P.n) / (30 * √2))⌉₊

/-- The far body's width bound at the cap of the cut constant (the far body lemma). -/
noncomputable def wsharp : ℝ :=
  P.wn * P.n * ((2 + 3 * P.A.ρo) * (P.A.C1 * P.h / P.h1 + 1) +
    (P.A.lo * P.A.C1 + P.A.Cbmax) * P.h / P.h1) + (1 + 2 * P.A.ρo) * P.D1 / √(2 * π)

/-- The parameters of the stages. -/
noncomputable def stage : StageParams where
  n := P.n
  G := P.G
  s := 1 / P.κ
  D := P.D
  R := P.R0
  C0 := P.C0
  M := P.Mb
  B0 := P.n
  CL := √2
  Cpad := 0
  p := P.A.p
  Λq := P.Λq
  δ' := ((P.n : ℝ) ^ 2)⁻¹
  c3 := P.A.c3
  dS := P.A.dS
  w := P.wsharp

/-- The number of stages `K = ⌈8√2 D/R₀⌉`. -/
noncomputable def K : ℕ := P.stage.K

/-- The stage's accuracy on the far body. -/
noncomputable def bF : ℝ := P.stage.bF

/-- The origin's target `η = c' h / D₁`. -/
noncomputable def η : ℝ := P.A.cp * P.h / P.D1

/-- The Lipschitz constant of the loss in the frame, `Λ = (5/2)(2/n)^{1/2}`. -/
noncomputable def Λ : ℝ := 5 / 2 * √(2 / (P.n : ℝ))

/-- The peel's strength at the window, `A' = R₀² K b_F/(win c_W n C_B)`. -/
noncomputable def Ap : ℝ :=
  P.R0 ^ 2 * P.K * P.bF / (P.A.win * P.A.cW * P.n * P.A.CB)

/-- The regularisation `ε = c_s C_B A' n / D²`. -/
noncomputable def ε : ℝ := P.A.cs * P.A.CB * P.Ap * P.n / P.D ^ 2

/-- The tilt's accuracy `δ_t = (2 ε c_δ G/(γ_a K))^{1/2} C_B h/τ₀`, `γ_a = R₀²/(2G)`. -/
noncomputable def δt : ℝ :=
  √(2 * P.ε * P.A.cδ * P.G / (P.R0 ^ 2 / (2 * P.G) * P.K)) * P.A.CB * P.h / P.τ0

/-- The cut constant `C_b = max(cut1 b_F C_B, cut2 b_F C_B clip η/δ_t)`. -/
noncomputable def Cb : ℝ :=
  max (P.A.cut1 * P.bF * P.A.CB) (P.A.cut2 * P.bF * P.A.CB * (P.A.clip * P.η) / P.δt)

/-- The parameters of the peel and of the sign step. -/
noncomputable def peel : PeelParams where
  n := P.n
  G := P.G
  h := P.h
  τ0 := P.τ0
  D := P.D
  R0 := P.R0
  K := P.K
  bF := P.bF
  η := P.η
  δt := P.δt
  C1 := P.A.C1
  lo := P.A.lo
  clip := P.A.clip
  abortS := P.A.abortS
  CB := P.A.CB
  cs := P.A.cs
  cW := P.A.cW
  win := P.A.win
  cut1 := P.A.cut1
  cut2 := P.A.cut2
  Cbmax := P.A.Cbmax
  Ap := P.Ap
  Cb := P.Cb

/-- The failure of the origin, `δ_o = G/n²`. -/
noncomputable def δo : ℝ := P.G / (P.n : ℝ) ^ 2

/-- The number of candidates, `m₁ = ⌈log(2/δ_o)/log(16/3)⌉`. -/
noncomputable def m1 : ℕ := ⌈log (2 / P.δo) / log (16 / 3)⌉₊

/-- The variance bound of a play, `v₂ = 2 + (5/2) Λ²`. -/
noncomputable def v2 : ℝ := 2 + 5 / 2 * P.Λ ^ 2

/-- The variance constant `c₀ = 4 v₂`. -/
noncomputable def c0 : ℝ := 4 * P.v2

/-- The descent's smoothness `β = 2 Λ (2/π)^{1/2}`. -/
noncomputable def βD : ℝ := 2 * P.Λ * √(2 / π)

/-- The descent's curvature floor `λ_D = η²/(8 C₁ h)`. -/
noncomputable def lamD : ℝ := P.η ^ 2 / (8 * (P.A.C1 * P.h))

/-- The descent's number of scales, `S = max(1, ⌈log₂(β/λ_D)⌉)`. -/
noncomputable def SD : ℕ := max 1 ⌈logb 2 (P.βD / P.lamD)⌉₊

/-- The descent's horizon, the least `T` with `T ≥ 2304 S² (σ²/η²) log(1 + T) + 23168 S² β C₁ h/η² + 2560`. -/
noncomputable def Tst : ℕ :=
  sInf {T : ℕ | 2304 * (P.SD : ℝ) ^ 2 * (4 * P.n * P.v2 / P.η ^ 2) * log (1 + T) +
    23168 * (P.SD : ℝ) ^ 2 * (P.βD * (P.A.C1 * P.h) / P.η ^ 2) + 2560 ≤ T}

/-- The parameters of the origin. -/
noncomputable def origin : OriginParams where
  n := P.n
  G := P.G
  C1 := P.A.C1
  h := P.h
  η := P.η
  Λ := P.Λ
  δo := P.δo
  m1 := P.m1
  J := ⌈8 * log (4 * P.m1 / P.δo)⌉₊
  Ng := ⌈P.c0 * √(P.n : ℝ) / P.η ^ 2⌉₊
  Nv := ⌈P.A.vN / (P.A.C1 * P.h) ^ 2⌉₊
  v2 := P.v2
  c0 := P.c0
  β := P.βD
  σ2 := 4 * P.n * P.v2
  lamD := P.lamD
  S := P.SD
  Tst := P.Tst
  vVar := P.A.vVar
  vN := P.A.vN

/-- The failure of the tilts, `δ_T = n^{-5}`. -/
noncomputable def δT : ℝ := ((P.n : ℝ) ^ 5)⁻¹

/-- The parameters of the tilts. -/
noncomputable def tilt : TiltParams where
  K := P.K
  r := P.A.dS
  δT := P.δT
  δt := P.δt
  c0 := P.c0
  Jt := ⌈8 * log (P.A.dS * P.K / P.δT)⌉₊
  Nt := ⌈P.A.tiltN / P.δt ^ 2⌉₊

/-- The count's confidence `δ = 1/(64 n)`. -/
noncomputable def δc : ℝ := 1 / (64 * P.n)

/-- The solve's accuracy `σ̂ = c_σ λ_δ^{-1/2}`, `λ_δ = log(2/δ)`. -/
noncomputable def σh : ℝ := P.A.cσ / √(log (2 / P.δc))

/-- The solve's input bound `a_max = abortS G/R₀`. -/
noncomputable def amax : ℝ := P.A.abortS * P.G / P.R0

/-- The root of the oracle's second moment, `ν = (τ₀/(C_B h)) ((4Λ² + 2)(n + 1))^{1/2}`. -/
noncomputable def ν : ℝ := P.τ0 / (P.A.CB * P.h) * √((4 * P.Λ ^ 2 + 2) * (P.n + 1))

/-- The level of a bad origin, `ℓ_bad = C₁ h + Λ ρ_o D₁`. -/
noncomputable def ellBad : ℝ := P.A.C1 * P.h + P.Λ * P.A.ρo * P.D1

/-- The bound on the discarded part on the origin's event (the radius lemma of the solve). -/
noncomputable def dgood : ℝ :=
  √(P.amax ^ 2 + P.peel.cmax ^ 2 / P.peel.ε +
    2 * (P.A.lo * P.A.C1 * P.h) * P.peel.κf / P.peel.lam ^ 2)

/-- The bound on the discarded part on every path (the radius lemma of the solve). -/
noncomputable def dbad : ℝ :=
  √(P.amax ^ 2 + P.peel.cmax ^ 2 / P.peel.ε +
    2 * P.ellBad * P.peel.κf / P.peel.lam ^ 2)

/-- The radius of the solve's solution, `ρ_v = a_max + d_bad`. -/
noncomputable def ρv : ℝ := P.amax + P.dbad

/-- The target accuracy `t_ς = σ̂² G²/(R₀² K)`. -/
noncomputable def tς : ℝ := P.σh ^ 2 * P.G ^ 2 / (P.R0 ^ 2 * P.K)

/-- `t₀` at `L` levels, `t_ς/(svA + svB + (1 + √2) L)²`. -/
noncomputable def t0At (L : ℕ) : ℝ := P.tς / (P.A.svA + (P.A.svB + (1 + √2) * L)) ^ 2

/-- The levels `L_sv`, the least `L` with `2^L ≥ 4 t₀ D²/(b_sv G)²`. -/
noncomputable def Lsv : ℕ := sInf {L : ℕ | 4 * P.t0At L * P.D ^ 2 / (P.A.bsv * P.G) ^ 2 ≤ 2 ^ L}

/-- The solve before its batch, vote and step count are fixed. -/
noncomputable def solve0 : SolveParams where
  n := P.n
  K := P.K
  G := P.G
  D := P.D
  R0 := P.R0
  σh := P.σh
  bsv := P.A.bsv
  svA := P.A.svA
  svB := P.A.svB
  dRatio := P.A.dRatio
  amax := P.amax
  ν := P.ν
  ρv := P.ρv
  dgood := P.dgood
  Lsv := P.Lsv
  N0 := 0
  msv := 0
  ts := 0

/-- The parameters of the solve. -/
noncomputable def solve : SolveParams :=
  { P.solve0 with
    N0 := ⌈P.solve0.G2 ^ 2 * (P.A.svA + P.solve0.CLv) ^ 2 / P.solve0.tς⌉₊
    msv := ⌈8 * log (4 * P.ρv ^ 2 / P.solve0.t0)⌉₊ + ⌈8 * log (P.K * (P.n : ℝ) ^ 5)⌉₊
    ts := ⌊P.solve0.G2 ^ 2 / P.ρv ^ 2⌋₊ }

/-- The vote's range `ℓ_B = σ̂/(16 √2 b_sv) + voteK/K^{1/2} + voteB b_sv/(σ̂ K)` (the solve in the run). -/
noncomputable def ellB : ℝ :=
  P.σh / (16 * √2 * P.A.bsv) + P.A.voteK / √(P.K : ℝ) + P.A.voteB * P.A.bsv / (P.σh * P.K)

/-- The parameters of the count: the peel's, with the anchor's depth, the stage's shares, error bound and failure,
the solve's accuracy and vote, the failures and the absolute numbers. -/
noncomputable def count : CountParams :=
  { P.peel with
    D1 := P.D1
    ρo := P.A.ρo
    Emax := P.A.Emax
    E0 := P.A.E0
    cδ := P.A.cδ
    bS := P.stage.bS
    bng := P.stage.bng
    eN := P.stage.eNorm
    pst := P.stage.pst
    σh := P.σh
    bsv := P.A.bsv
    ℓB := P.ellB
    pv := ((P.n : ℝ) ^ 5)⁻¹ / P.K
    δc := P.δc
    δT := P.δT
    δo := P.δo
    cmpLev := P.A.cmpLev
    gapE := P.A.gapE
    finReg := P.A.finReg
    finTol := P.A.finTol
    succLev := P.A.succLev
    Pbar := P.A.Pbar
    cfinBar := P.A.cfinBar }

/-- The count's parameters extend the peel's. -/
theorem count_toPeelParams : P.count.toPeelParams = P.peel := rfl

end Point

/-- The hypotheses of the solve's bridge to the count (`BcoDim.Solve.SolveHypSpec`, BcoDim/Solve/SpecHyp.lean) at the
count's parameters `P.count`, the solve's `P.solve` and the run's family of `5` vectors, besides `P.solve.Valid`
(the field `solve` of `Point.Valid`) and the facts on the loss: the solve's constants (`LemmaSolveN`); `ε, λ', κ_f`
positive; the solve's and the count's parameters agree; the tail `devR P.solve ≤ ℓ_B σ̂ G/R₀` (written out, `devR`
of BcoDim/Solve/Spec.lean); the radius `a_max + d_good ≤ ρ_v` (the radius lemma of the solve); the oracle's second
moment on spans of dimension `r ≤ 5` at the Lipschitz constant `Λ` of the frame and `dim E = n` (the oracle lemma). -/
structure Point.SolveBridge (P : Point) : Prop where
  svA_sq : 37 ≤ P.solve.svA ^ 2
  svB_ge : 1 + P.solve.svA ≤ P.solve.svB
  ε_pos : 0 < P.count.ε
  lam_pos : 0 < P.count.lam
  κf_pos : 0 < P.count.κf
  D_eq : P.solve.D = P.count.D
  G_eq : P.solve.G = P.count.G
  bsv_eq : P.solve.bsv = P.count.bsv
  tς_le : P.solve.tς ≤ P.count.tς
  amax_le : P.count.amax ≤ P.solve.amax
  pv_ge : 1 / (P.solve.K * (P.solve.n : ℝ) ^ 5) ≤ P.count.pv
  devR : 6 * √P.solve.t0 + P.solve.ccl + P.solve.bsv * P.solve.G / P.solve.D ≤
    P.count.ℓB * P.count.σh * P.count.G / P.count.R0
  radius : P.count.amax + √(P.count.amax ^ 2 + P.count.cmax ^ 2 / P.count.ε +
    2 * (P.count.κf / P.count.lam ^ 2) * (P.count.lo * (P.count.C1 * P.count.h))) ≤ P.solve.ρv
  oracle : ∀ r : ℕ, r ≤ 5 → (P.count.κf / P.count.lam) ^ 2 * (3 * exp 1 * P.Λ ^ 2 + 2) *
    ((P.n : ℝ) - r + r / P.count.ε) ≤ (√2 * P.solve.ν) ^ 2

/-- The parameters of the run at `(n, G)` satisfy every component's inequalities, the stages' failure budget and the
solve's bridge to the count. -/
structure Point.Valid (P : Point) : Prop where
  stage : P.stage.Regime'
  peel : P.peel.Valid
  solve : P.solve.Valid
  origin : P.origin.Valid
  tilt : P.tilt.Valid
  count : P.count.Valid
  /-- The stages fail rarely: `K r² p_st ≤ pstBudget` (the bill off the stages' events and the success). -/
  stageFail : (P.K : ℝ) * P.r ^ 2 * P.stage.pst ≤ P.A.pstBudget
  /-- The bridge from the solve to the count. -/
  bridge : P.SolveBridge

/-- The parameters are valid at every large `n`, uniformly in `G` in the range, for every valid input. -/
def ParamsValidSpec : Prop := ∀ I : Inputs, I.Valid → I.Eventually Point.Valid

end BcoDim.Main
