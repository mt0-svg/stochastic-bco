/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.Run
public import BcoDim.Count.Spec.Mart

@[expose] public section

/-!
# Interface: the closed parts of the run's ledgers and of its tilt event

The statements that the run's failure potential (Count/RunFail.lean) reads besides `SolveStepSpec`, each closed:

* `LedgerStepSpec`: one step of a ledger's exponential, `exp(t F + a - t ℓ)` with the sum `F` frozen once it exceeds
  `ℓ`, under a measure of mass at most `1` and an increment `X` with `∫ exp(tX) ≤ exp(tc + B)`.
* `SolveInnerMgfSpec`: the exponential moment of the truncated increment `truncInner γ r w xs` under the solve's law,
  with its mean `γ W (β + (m p_v)^{1/2})` and any range `b ≥ γ W r` and variance `v ≥ γ² W² m` (Bennett's bound).
* `LedgerLevelSpec`: the four ledgers' levels hold their means and Bernstein's deviations at `λ_δ`.
* `TiltClipSpec`: the clip of the projected tilt is no farther from the projected target than the tilt.

Junk values: `bsv G/D` with `D > 0` under `PeelParams.Valid`; `bennettPsi b t` with `b > 0`; `√` of nonnegative
reals under the `Valid` predicates.
-/

open MeasureTheory
open scoped RealInnerProductSpace ENNReal
open BcoDim.Lib

namespace BcoDim.Count

/-- One step of a ledger's exponential: under a measure of mass at most `1`, with `t, B ≥ 0` and an increment `X` with
`∫ exp(tX) ≤ exp(tc + B)`, the sum `F` frozen once above `ℓ` (else it adds `X - c`) keeps
`∫ exp(t F' + a - t ℓ) ≤ exp(t F + (a + B) - t ℓ)`. -/
def LedgerStepSpec : Prop :=
  ∀ (α : Type) [MeasurableSpace α] (μ : Measure α) (X : α → ℝ) (t B ℓ F c a : ℝ),
    μ Set.univ ≤ 1 → 0 ≤ t → 0 ≤ B →
    ∫⁻ w, ENNReal.ofReal (Real.exp (t * X w)) ∂μ ≤ ENNReal.ofReal (Real.exp (t * c + B)) →
    ∫⁻ w, ENNReal.ofReal (Real.exp (t * (if ℓ < F then F else F + (X w - c)) + a - t * ℓ)) ∂μ ≤
      ENNReal.ofReal (Real.exp (t * F + (a + B) - t * ℓ))

/-- The exponential moment of a truncated increment under the solve's law (`SolveOutC`), with `β = b_sv G/D`,
`m = β² + t_ς`, `ℓ_B σ̂ G/R₀ + β ≤ r`, a weight `‖w‖ ≤ W`, `γ, t, r ≥ 0`, a range `b > 0` with `γ W r ≤ b` and a
variance `v ≥ γ² W² m`: `∫ exp(t truncInner γ r w xs) ≤ exp(t γ W (β + (m p_v)^{1/2}) + ψ_b(t) v)`. -/
def SolveInnerMgfSpec : Prop :=
  ∀ (C : CountParams) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure E) (xs w : E) (γ r W b v t : ℝ),
    SolveOutC C xs ν → 0 < C.D → 0 ≤ C.pv → C.ℓB * C.σh * C.G / C.R0 + C.bsv * C.G / C.D ≤ r →
    0 ≤ γ → 0 ≤ t → 0 ≤ r → ‖w‖ ≤ W → γ * W * r ≤ b → 0 < b →
    γ ^ 2 * W ^ 2 * ((C.bsv * C.G / C.D) ^ 2 + C.tς) ≤ v →
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * truncInner γ r w xs x)) ∂ν ≤
      ENNReal.ofReal (Real.exp (t * (γ * W * (C.bsv * C.G / C.D +
        √(((C.bsv * C.G / C.D) ^ 2 + C.tς) * C.pv))) + bennettPsi b t * v))

/-- The four ledgers' levels (the oracle lemma, the radius lemma of the solve, the solve in the run), with
`β = b_sv G/D`, `m = β² + t_ς`, `β' = β + (m p_v)^{1/2}` and `λ = λ_δ`: each level is at least `K` means plus
Bernstein's deviation `(2 K v λ)^{1/2} + bλ/3` at the ledger's range `b` and variance `v`.
* (M-ς): mean `γ_a w_B β'`, range `γ_a w_B r_ς`, variance `γ_a² w_B² m`, level `m_ς G`;
* the weighted (M-ς): the same at the scale `γ_a A_K`, level `A_K m_ς G`;
* (B-ς): mean `γ_a m`, range `γ_a r_ς²`, variance `γ_a² r_ς² m`, level `b_ς G`;
* (M-u): the weights' share of the means `γ_a K² D₁ (m p_v)^{1/2}`, range `γ_a K D₁ r_ς`, variance
  `(γ_a K)² D₁² m`, level `m_u D²` (the bias's share `Σ a_{i+1} b_u G` is in the level of `PathFacts`). -/
def LedgerLevelSpec : Prop :=
  ∀ C : CountParams, C.toPeelParams.Valid → C.Valid →
    (C.K * (C.γa * C.wB * (C.bsv * C.G / C.D + √(((C.bsv * C.G / C.D) ^ 2 + C.tς) * C.pv))) +
        (√(2 * (C.K * (C.γa ^ 2 * C.wB ^ 2 * ((C.bsv * C.G / C.D) ^ 2 + C.tς))) * C.lamδ) +
          C.γa * C.wB * C.rς * C.lamδ / 3) ≤ C.mς * C.G) ∧
    (C.K * (C.γa * wA C.γa C.K * C.wB * (C.bsv * C.G / C.D + √(((C.bsv * C.G / C.D) ^ 2 + C.tς) * C.pv))) +
        (√(2 * (C.K * ((C.γa * wA C.γa C.K) ^ 2 * C.wB ^ 2 * ((C.bsv * C.G / C.D) ^ 2 + C.tς))) * C.lamδ) +
          C.γa * wA C.γa C.K * C.wB * C.rς * C.lamδ / 3) ≤ wA C.γa C.K * C.mς * C.G) ∧
    (C.K * (C.γa * ((C.bsv * C.G / C.D) ^ 2 + C.tς)) +
        (√(2 * (C.K * (C.γa ^ 2 * C.rς ^ 2 * ((C.bsv * C.G / C.D) ^ 2 + C.tς))) * C.lamδ) +
          C.γa * C.rς ^ 2 * C.lamδ / 3) ≤ C.bς * C.G) ∧
    (C.γa * C.K ^ 2 * C.D1 * √(((C.bsv * C.G / C.D) ^ 2 + C.tς) * C.pv) +
        (√(2 * (C.K * ((C.γa * C.K) ^ 2 * C.D1 ^ 2 * ((C.bsv * C.G / C.D) ^ 2 + C.tς))) * C.lamδ) +
          C.γa * C.K * C.D1 * C.rς * C.lamδ / 3) ≤ C.mu * C.D ^ 2)

/-- The clip of the projected tilt: for a family `v` of pairwise orthogonal vectors of norm one or zero and a target
`‖q‖ ≤ r`, `‖clip_r(Π_v c) - Π_v q‖ ≤ ‖c - Π_v q‖`. -/
def TiltClipSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (m : ℕ) (v : Fin m → E)
    (r : ℝ) (c q : E), OnFam v → ‖q‖ ≤ r → ‖clipBall r (fproj v c) - fproj v q‖ ≤ ‖c - fproj v q‖

end BcoDim.Count
