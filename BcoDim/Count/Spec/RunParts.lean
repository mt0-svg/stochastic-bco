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
# Interface: the closed parts of the run's proof

The statements that `RunSpec` (Spec/Run.lean) reads besides `PathInductionSpec`, each closed:

* `GradUniqueSpec`: a subgradient at a point where the function has a gradient is that gradient (the tangent
  inequality itself is `convex_ineq`, Smooth.lean).
* `PeelLevelSpec`: the peeled level `ψ̃ z = (κ_f/λ'²)(M(o + λ' z) - M o)` is convex, has the gradient
  `(κ_f/λ') ∇M(o + λ' z)` and is at least `(κ_f/λ'²)(f⋆ - M(o))`.
* `KeptPointSpec`: the kept point of the peel (`keptPoint`) is the proximal point of the partial minimum on `S^⊥`,
  with its partner `w' ∈ S` and the subgradient identity of Lemma G.6 of the paper.
* `FamOfSpec`: the run's family is orthonormal up to zeros, spans `x₀, o, x_k, x_{k-1}, z_k`, has dimension at most
  `5`, and `perp` is the projection on the orthogonal of its span.
* `SolveStepSpec`: one stage of the ledgers from the solve's facts `SolveOutC`: the solve's event and the exponential
  moments of the truncated increments (Bennett's bound at the ledgers' constants).
* `FirstOrderContSpec`: a function with a first-order description is continuous.

Junk values: `ε⁻¹ • c` with `ε > 0`; `bsv G/D` with `D > 0`; `bennettPsi b t` with `b > 0`.
-/

open MeasureTheory
open scoped RealInnerProductSpace ENNReal
open BcoDim.Lib

namespace BcoDim.Count

/-- A subgradient `q` at `v` of a function with gradient `g` at `v` is `g`. -/
def GradUniqueSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (M : E → ℝ) (g q v : E),
    HasGradientAt M g v → (∀ w, M v + ⟪q, w - v⟫ ≤ M w) → q = g

/-- The peeled level of a convex `M` with gradient `gradM` everywhere and `M ≥ f⋆`, for `λ' ≠ 0` and `κ_f ≥ 0`: convex,
with gradient `(κ_f/λ') ∇M(o + λ' z)` at `z`, and at least `(κ_f/λ'²)(f⋆ - M(o))`. -/
def PeelLevelSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (M : E → ℝ) (gradM : E → E)
    (o : E) (lam κf fs : ℝ), lam ≠ 0 → 0 ≤ κf → ConvexOn ℝ Set.univ M → (∀ v, HasGradientAt M (gradM v) v) →
    (∀ v, fs ≤ M v) →
    ConvexOn ℝ Set.univ (peelLevel M o lam κf) ∧
    (∀ z, HasGradientAt (peelLevel M o lam κf) ((κf / lam) • gradM (o + lam • z)) z) ∧
    ∀ z, κf / lam ^ 2 * (fs - M o) ≤ peelLevel M o lam κf z

/-- The peel at one stage (Lemma G.6 of the paper at the kept point): when the peeled level `ψ` is convex,
differentiable and bounded below by `m`, `ε > 0`, `a ∈ S^⊥` and `c ∈ S`, the kept point `x' = keptPoint C M o S a c`
lies in `S^⊥`, is the proximal point at `a` of the partial minimum `Ψ = ψ^ε` (centre `ĉ/ε`) on `S^⊥`, and has a
partner `w' ∈ S` with
`Ψ(x') = ψ(x' + w') + (ε/2)‖w' - ĉ/ε‖²` at which `(a - x') + (ĉ - ε w')` is a subgradient of `ψ`. -/
def KeptPointSpec : Prop :=
  ∀ (C : CountParams) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (M : E → ℝ) (o : E) (m : ℝ) (S : Submodule ℝ E) (a c : E),
    0 < C.ε → ConvexOn ℝ Set.univ (peelLevel M o C.lam C.κf) → Differentiable ℝ (peelLevel M o C.lam C.κf) →
    (∀ z, m ≤ peelLevel M o C.lam C.κf z) → a ∈ Sᗮ → c ∈ S →
    keptPoint C M o S a c ∈ Sᗮ ∧
    (∀ v ∈ Sᗮ, partialMin S (peelLevel M o C.lam C.κf) C.ε (C.ε⁻¹ • c) (keptPoint C M o S a c) +
        ⟪a - keptPoint C M o S a c, v - keptPoint C M o S a c⟫ ≤
      partialMin S (peelLevel M o C.lam C.κf) C.ε (C.ε⁻¹ • c) v) ∧
    ∃ ws ∈ S,
      partialMin S (peelLevel M o C.lam C.κf) C.ε (C.ε⁻¹ • c) (keptPoint C M o S a c) =
        peelLevel M o C.lam C.κf (keptPoint C M o S a c + ws) + C.ε / 2 * ‖ws - C.ε⁻¹ • c‖ ^ 2 ∧
      ∀ y, peelLevel M o C.lam C.κf (keptPoint C M o S a c + ws) +
          ⟪(a - keptPoint C M o S a c) + (c - C.ε • ws), y - (keptPoint C M o S a c + ws)⟫ ≤
        peelLevel M o C.lam C.κf y

/-- The run's family: `perp e` is the projection on `(span e)^⊥` for every family `e` of pairwise orthogonal vectors of
norm one or zero, and the family `famOf s` of a state is one, spans `x₀`, `o`, `x_k`, `x_{k-1}`, `z_k` and has
dimension at most `5`. -/
def FamOfSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    (∀ (m : ℕ) (e : Fin m → E), OnFam e → ∀ w, Run.perp e w = (fspan e)ᗮ.starProjection w) ∧
    ∀ s : Run.RS E, OnFam (Run.famOf s) ∧ Run.sx0 s ∈ fspan (Run.famOf s) ∧ Run.so s ∈ fspan (Run.famOf s) ∧
      Run.sx s ∈ fspan (Run.famOf s) ∧ Run.sxm s ∈ fspan (Run.famOf s) ∧ Run.sz s ∈ fspan (Run.famOf s) ∧
      Module.finrank ℝ (fspan (Run.famOf s)) ≤ 5

/-- One stage of the ledgers from the solve's facts about the law `ν` of the kept part and the kept point `xs`, with
`β = b_sv G/D`, `m = β² + t_ς` and `ℓ_B σ̂ G/R₀ + β ≤ r`: the event `‖x - xs‖ > r` has measure at most `p_v`; for a
weight `‖w‖ ≤ W`, `γ, t ≥ 0` and `γ W r > 0`, the exponential moment of `truncInner γ r w xs` is at most
`exp(t γ W (β + (m p_v)^{1/2}) + ψ_{γWr}(t) γ² W² m)`; for `r ≥ 0` and `γ r² > 0`, that of `truncSq γ r xs` is at most
`exp(t γ m + ψ_{γr²}(t) γ² r² m)`. -/
def SolveStepSpec : Prop :=
  ∀ (C : CountParams) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure E) (xs w : E) (γ r W t : ℝ),
    SolveOutC C xs ν → 0 < C.D → 0 ≤ C.pv → C.ℓB * C.σh * C.G / C.R0 + C.bsv * C.G / C.D ≤ r →
    ν {x | r < ‖x - xs‖} ≤ ENNReal.ofReal C.pv ∧
    (0 ≤ γ → 0 ≤ t → ‖w‖ ≤ W → 0 < γ * W * r →
      ∫⁻ x, ENNReal.ofReal (Real.exp (t * truncInner γ r w xs x)) ∂ν ≤
        ENNReal.ofReal (Real.exp (t * (γ * W * (C.bsv * C.G / C.D +
          √(((C.bsv * C.G / C.D) ^ 2 + C.tς) * C.pv))) +
          bennettPsi (γ * W * r) t * (γ ^ 2 * W ^ 2 * ((C.bsv * C.G / C.D) ^ 2 + C.tς))))) ∧
    (0 ≤ γ → 0 ≤ t → 0 ≤ r → 0 < γ * r ^ 2 →
      ∫⁻ x, ENNReal.ofReal (Real.exp (t * truncSq γ r xs x)) ∂ν ≤
        ENNReal.ofReal (Real.exp (t * (γ * ((C.bsv * C.G / C.D) ^ 2 + C.tς)) +
          bennettPsi (γ * r ^ 2) t * (γ ^ 2 * r ^ 2 * ((C.bsv * C.G / C.D) ^ 2 + C.tς)))))

/-- A function with a first-order description (`FirstOrder`) is continuous. -/
def FirstOrderContSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Φ : E → ℝ) (g : E → E) (L : ℝ),
    FirstOrder Φ g L → Continuous Φ

end BcoDim.Count
