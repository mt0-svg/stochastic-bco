/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Const.Solve
public import BcoDim.Lib.Bandit.N3.Run
public import BcoDim.Lib.Bandit.FixedRead
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Interface: the solve proposition as a machine

Procedure SOLVE of a stage, in the variables of the held span lemma, item (ii): from the input `a`, `m_sv` independent
runs of the iteration `X 1 = 0`, `X (t+1) = X t - (X t - a + γ t)/(t + t_s)` of `N₀` estimates each, a vote among their
ends projected on the ball of radius `ρ_v`, and one more run with a random number `Λ ≤ L_sv` of levels
(`Pr(Λ ≥ l) = 2^{-l}`) whose telescoping bracket is clipped at `c_cl`. Each estimate `γ t` is one call of an oracle
machine at the query `X t`. The parameters are those of `SolveParams`.

* `OracleSpecN`: the oracle (O) under every noise of the class (N3): at every admissible input `i` and query `z` its
  estimate is square integrable, of mean `g i z` and second moment at most `ν₂²`, and the mean bill of its plays is at
  most `β i z`.
* `SolveOut`: the outputs the count reads (the solve in the run, items (P1a) to (P1c)) for the law `ν` of the output
  and the exact solution `xs`. With the bias `ς̄ = ∫ x dν - xs` (`sbar`) and the centred part `ς^c = x - ∫ y dν`
  (`scent`), so that `x = xs + ς̄ + ς^c` and `∫ ς^c dν = 0`: `D ‖ς̄‖ ≤ b_sv G`, `∫ ‖ς^c‖² dν ≤ t_ς`,
  `ν {‖ς^c‖ > r_dev} ≤ n^{-5}/K` with `r_dev = 6 t₀^{1/2} + c_cl + b_sv G/D` (`devR`, the solve proposition, item (c),
  with the bias), and `‖x - xs‖ ≤ 2 ρ_v + c_cl` almost surely. The event of (P1c) is the output's own event
  `{‖ς^c‖ ≤ r_dev}`, which contains the vote's event; it is decided by the output, so the count can truncate on it.
* `solveBill`: the solve proposition, items (e) with (d): the mean number of estimates `N₀ (m_sv + 1 + L_sv/2)` times
  the oracle's bill `lev` at the exact solution, plus `s` times the bound of (e) on the excess levels of the iterates,
  for a discarded part of norm `dn = ‖a - Y‖`.
* `SolveSpecN`: a solve machine of at most `2 N₀ (m_sv + 2^{L_sv})` plays whose output law at every admissible input
  satisfies `SolveOut` about `Y i` and whose mean bill is at most `B i`, under every noise of the class.
* `LemmaSolveN`: the solve proposition as a machine. From the parameters, an oracle with a fixed schedule of two reads
  (`fixedRead`: its plays are functions of the input, the query and its seed, whatever it observes; so is the
  antithetic pair of the oracle (O)) and the input map `a`, a machine fixed before the loss, which is a `SolveSpecN` about `Y i` with the bill `solveBill` for
  every loss, at the inputs where the oracle is unbiased for a subgradient field `g i` of a convex `ψ i`, its bill is
  `lev i + s i (ψ i z - ψ i (Y i))` (the query's level in the loss's units), `a i - Y i` is a subgradient of `ψ i` at
  `Y i` (`Y i` is the proximal point of `a i`), `‖a i‖ ≤ a_max` and `‖Y i‖ ≤ ρ_v`. The vote needs `36 + 1 ≤ svA²`
  and the bracket `1 + svA ≤ svB` (the solve proposition, item (b): `6.1² ≥ 37`, `C_L = 7.1 + (1 + √2) L`).
* `SolveOutMapSpec`: `SolveOut` passes to the image by a linear map of norm at most one, such as the kept part
  `Π_{S^⊥}` of the variables of the held span lemma.
* `DevRLeSpec`: `r_dev ≤ (σ̂/(2 κ₁ b_sv) + 6 K^{-1/2} + κ₂ b_sv/(σ̂ K)) σ̂ G/R₀` when `κ₁ D ≤ K R₀ ≤ κ₂ D`; at
  `κ₁ = 8√2`, `κ₂ = 12.4` (`K = ⌈8√2 D/R₀⌉ ≥ 12`) this is the radius `ℓ_B σ̂ G/R₀` of the solve in the run.

Junk values: `t_ς`, `t₀`, `c_cl` and `devR` divide by `R₀² K`, `(svA + C_L)²`, `b_sv G` and `D`, positive under
`SolveParams.Valid`; `n^5 K ≥ 1`; `log (2 N₀)` at `N₀ ≥ 1` (from `N0_ge`); `sbar` and `scent` read the integral of a
law that `SolveOut` assumes square integrable, and the laws `olawN` are probability measures.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib.Bandit

namespace BcoDim.Solve

section Out

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The bias of a law `ν` about `xs`: `ς̄ = ∫ x dν - xs`. -/
noncomputable def sbar (ν : Measure E) (xs : E) : E := (∫ x, x ∂ν) - xs

/-- The centred part of `x` under `ν`: `ς^c = x - ∫ y dν`. -/
noncomputable def scent (ν : Measure E) (x : E) : E := x - ∫ y, y ∂ν

/-- The radius of (P1c) in the solve's terms: `6 t₀^{1/2} + c_cl + b_sv G/D` (the solve proposition, item (c), and the
bias). -/
noncomputable def devR (V : SolveParams) : ℝ := 6 * √V.t0 + V.ccl + V.bsv * V.G / V.D

/-- The outputs of the solve that the count reads (the solve in the run, items (P1a) to (P1c)), for the law `ν` of the
output and the exact solution `xs`. -/
structure SolveOut (V : SolveParams) (xs : E) (ν : Measure E) : Prop where
  memLp : MemLp id 2 ν
  /-- (P1a): `D ‖ς̄‖ ≤ b_sv G`. -/
  bias : V.D * ‖sbar ν xs‖ ≤ V.bsv * V.G
  /-- (P1b): `∫ ‖ς^c‖² dν ≤ t_ς`. -/
  var : ∫ x, ‖scent ν x‖ ^ 2 ∂ν ≤ V.tς
  /-- (P1c): `‖ς^c‖ ≤ r_dev` off probability `n^{-5}/K`. -/
  tail : ν {x | devR V < ‖scent ν x‖} ≤ ENNReal.ofReal (1 / (V.K * (V.n : ℝ) ^ 5))
  /-- The solve proposition, item (c), on every path. -/
  always : ∀ᵐ x ∂ν, ‖x - xs‖ ≤ 2 * V.ρv + V.ccl

end Out

/-- The solve proposition, items (e) with (d), in the loss's units: `N₀ (m_sv + 1 + L_sv/2) lev + s ((m_sv + 1)
(t_s ρ_v²/2 + G₂² (1 + log (2 N₀))/2 + dn ρ_v) + (2 m_sv + 5.42) dn (G₂² N₀)^{1/2})`. -/
noncomputable def solveBill (V : SolveParams) (lev s dn : ℝ) : ℝ :=
  V.N0 * (V.msv + 1 + V.Lsv / 2) * lev +
    s * ((V.msv + 1) * (V.ts * V.ρv ^ 2 / 2 + V.G2 ^ 2 / 2 * (1 + Real.log (2 * V.N0)) + dn * V.ρv) +
      (2 * V.msv + 5.42) * dn * √(V.G2 ^ 2 * V.N0))

section Machine

variable {X ι E : Type} [MeasurableSpace X] [MeasurableSpace ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]

/-- The oracle (O) of the solve under every noise of the class (N3), at the admissible inputs: at every query `z` the
estimate is square integrable, of mean `g i z` and second moment at most `ν₂²`, and the mean bill of its plays is at
most `β i z`. -/
structure OracleSpecN (ν₂ : ℝ) (φ : X → ℝ) (b : X → ℝ≥0∞) (Or : Machine X (ι × E) E) (adm : Set ι)
    (g : ι → E → E) (β : ι → E → ℝ) : Prop where
  memLp : ∀ N ∈ noiseN3, ∀ i ∈ adm, ∀ z, MemLp id 2 (Or.olawN N φ (i, z))
  mean : ∀ N ∈ noiseN3, ∀ i ∈ adm, ∀ z, ∫ γ, γ ∂(Or.olawN N φ (i, z)) = g i z
  sq : ∀ N ∈ noiseN3, ∀ i ∈ adm, ∀ z, ∫ γ, ‖γ‖ ^ 2 ∂(Or.olawN N φ (i, z)) ≤ ν₂ ^ 2
  cost : ∀ N ∈ noiseN3, ∀ i ∈ adm, ∀ z, Or.ecostN N φ b (i, z) ≤ ENNReal.ofReal (β i z)

/-- The solve as the count and the bill read it: at most `2 N₀ (m_sv + 2^{L_sv})` plays, and under every noise of the
class, at every admissible input, the law of the output satisfies `SolveOut` about `Y i` and the mean bill is at
most `B i`. -/
structure SolveSpecN (V : SolveParams) (φ : X → ℝ) (b : X → ℝ≥0∞) (Sv : Machine X ι E) (adm : Set ι) (Y : ι → E)
    (B : ι → ℝ) : Prop where
  plays : Sv.bound ≤ 2 * V.N0 * (V.msv + 2 ^ V.Lsv)
  out : ∀ N ∈ noiseN3, ∀ i ∈ adm, SolveOut V (Y i) (Sv.olawN N φ i)
  cost : ∀ N ∈ noiseN3, ∀ i ∈ adm, Sv.ecostN N φ b i ≤ ENNReal.ofReal (B i)

end Machine

/-- The solve proposition as a machine: from the parameters, an oracle with a fixed schedule of two reads (its plays
are functions `pt` of the input, the query and its seed, its estimate a function `o` of these and of the two
observations) and the input map `a`, a solve machine fixed before the loss, with the outputs of `SolveOut` about the
proximal point `Y i` of `a i` for `ψ i` and the bill `solveBill`, at the inputs where the oracle is unbiased for a
subgradient field of the convex `ψ i` with second moment at most `2 ν²`. -/
def LemmaSolveN : Prop :=
  ∀ (X ι E : Type) [MeasurableSpace X] [Inhabited X] [MeasurableSpace ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (V : SolveParams), V.Valid →
    37 ≤ V.svA ^ 2 → 1 + V.svA ≤ V.svB →
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (ν₀ : Measure Ω₀) [IsProbabilityMeasure ν₀] {pt : ℕ → (ι × E) × Ω₀ → X}
      (hpt : ∀ t, Measurable (pt t)) {o : (ι × E) × Ω₀ → (ℕ → ℝ) → E}
      (ho : Measurable fun p : ((ι × E) × Ω₀) × (ℕ → ℝ) => o p.1 p.2) (a : ι → E), Measurable a →
    ∃ Sv : Machine X ι E, ∀ (φ : X → ℝ) (b : X → ℝ≥0∞) (adm : Set ι) (ψ : ι → E → ℝ) (g : ι → E → E)
      (Y : ι → E) (lev s : ι → ℝ), Measurable φ → Measurable b →
      OracleSpecN (√2 * V.ν) φ b (fixedRead ν₀ 2 hpt ho) adm g
        (fun i z => lev i + s i * (ψ i z - ψ i (Y i))) →
      (∀ i ∈ adm, ∀ y z, ψ i y + ⟪g i y, z - y⟫ ≤ ψ i z) →
      (∀ i ∈ adm, ∀ z, ψ i (Y i) + ⟪a i - Y i, z - Y i⟫ ≤ ψ i z) →
      (∀ i ∈ adm, 0 ≤ s i) → (∀ i ∈ adm, ∀ z, 0 ≤ lev i + s i * (ψ i z - ψ i (Y i))) →
      (∀ i ∈ adm, ‖a i‖ ≤ V.amax) → (∀ i ∈ adm, ‖Y i‖ ≤ V.ρv) →
      SolveSpecN V φ b Sv adm Y fun i => solveBill V (lev i) (s i) ‖a i - Y i‖

/-- `SolveOut` passes to the image by a linear map of norm at most one, about the image of the solution. -/
def SolveOutMapSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (V : SolveParams) (xs : E) (ν : Measure E) [IsProbabilityMeasure ν] (P : E →L[ℝ] E),
    0 ≤ V.D → ‖P‖ ≤ 1 → SolveOut V xs ν → SolveOut V (P xs) (ν.map P)

/-- The radius of (P1c) in the count's unit `σ̂ G/R₀`: if `κ₁ D ≤ K R₀ ≤ κ₂ D`, then
`r_dev ≤ (σ̂/(2 κ₁ b_sv) + 6 K^{-1/2} + κ₂ b_sv/(σ̂ K)) σ̂ G/R₀`. -/
def DevRLeSpec : Prop :=
  ∀ (V : SolveParams) (κ₁ κ₂ : ℝ), V.Valid → 1 ≤ V.svA + V.svB → 0 < κ₁ →
    κ₁ * V.D ≤ V.K * V.R0 → V.K * V.R0 ≤ κ₂ * V.D →
    devR V ≤ (V.σh / (2 * κ₁ * V.bsv) + 6 / √(V.K : ℝ) + κ₂ * V.bsv / (V.σh * V.K)) * (V.σh * V.G / V.R0)

end BcoDim.Solve
