/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import BcoDim.Lib.Convex.SpecPartialMin

@[expose] public section

/-!
# Interface: the sign step of one stage and its sum over a run

The peel of a stage, in the coordinates of the count: the kernel `M` (convex), the origin `o`, the scale `λ'`
(`lam`), the strength `κ_f` (`κf`), the regularisation `ε`, the held span `S` with the tilt `ĉ ∈ S`; the peeled
function is `ψ̃ z = (κ_f/λ'²)(M(o + λ' z) - M o)` (`peelLevel`), and the stage's kept part `x* ∈ S^⊥` is the proximal
point at the input `θ' = θ* - Π_{S^⊥} e` of the weighted partial minimum `Ψ` of `ψ̃` over `S` centred at `ĉ/ε`, attained
at `w* ∈ S` (the outputs of `BcoDim.Lib.PartialMinSpec`). The stage's error is `e`; `N_e` bounds `|⟪e, x - o⟫|` on the cut
`{M ≤ M o + b₀} ∩ B(o, R)`, and `ρ = N_e/(λ' b₀) · (λ'²/κ_f)`.

* `NoiseStepSpec`: `⟪e, x⟫ ≥ -N_e/λ' - ρ (κ_f/λ'²) m̃₊ - L ‖w‖`, `m̃ = M(o + λ'(x + w)) - M o`,
  `L = N_e/R + ‖Π_S e‖`, when `λ'‖x‖ ≤ R` (the dilation of the cut set, with "1" in its maximum).
* `SignPathTSpec` (Lemma 7.7 of the paper): the sign term `Z = ⟪θ* - x*, x*⟫` is at least
  `(κ_f/λ'²)(m̃ - ρ m̃₊) - N_e/λ' + (ε/2)‖w*‖² - ⟪ĉ, w*⟫ - L ‖w*‖`, and at least
  `-N_e/λ' - (1 + ρ)(κ_f/λ') g₀^⊥ ‖x*‖ - a²/(2ε)` with `g₀^⊥ = ‖Π_{S^⊥} q₀‖`, `q₀` a subgradient of `M` at `o`, and
  `a = ‖ĉ - (κ_f/λ') Π_S q₀‖ + ρ (κ_f/λ') ‖Π_S q₀‖ + L`.
* `PeelRangeSpec`: the weighted partial minimum at `0` is at most `ψ 0 + (ε/2)‖w₀‖²` and everywhere at least a lower
  bound of `ψ`.
* `KeptSizeSpec` (Lemma H.4 of the paper): two proximal points `x` at `a` and `x₀` at `0` of a function on a
  subspace, whose value at `0` exceeds its values by at most `m`, satisfy `‖x - x₀‖ ≤ ‖a‖`, `‖x₀‖ ≤ m^{1/2}`,
  `‖x‖ ≤ ‖a‖ + m^{1/2}`.
* `SignSumsSpec` (Lemma 7.8 of the paper): the negative parts of the sign terms summed over the stages `0, ..., k` of
  a run of at most `K` stages, from the second bound of Lemma 7.7 of the paper at each stage, the energy before the
  last stage and a pathwise bound at the last stage.
-/

open scoped RealInnerProductSpace

open Finset

namespace BcoDim.Count

/-- The peeled function `ψ̃ z = (κ_f/λ'²)(M(o + λ' z) - M o)`. -/
noncomputable def peelLevel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : E → ℝ) (o : E)
    (lam κf : ℝ) (z : E) : ℝ :=
  κf / lam ^ 2 * (M (o + lam • z) - M o)

/-- The noise step of the sign lemma: with `N_e` a bound of `|⟪e, x - o⟫|` on the cut set, `ρ` defined by
`N_e/(λ' b₀) = ρ κ_f/λ'²`, and `λ'‖x‖ ≤ R`, `⟪e, x⟫ ≥ -N_e/λ' - ρ (κ_f/λ'²) m̃₊ - (N_e/R + ‖Π_S e‖) ‖w‖` for
`w ∈ S`, where `m̃ = M(o + λ'(x + w)) - M o`. -/
def NoiseStepSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (S : Submodule ℝ E)
    (M : E → ℝ) (o e x w : E) (lam κf b₀ R Ne ρ : ℝ),
    ConvexOn ℝ Set.univ M → 0 < lam → 0 < κf → 0 < b₀ → 0 < R → 0 ≤ ρ →
    (∀ y, M y ≤ M o + b₀ → ‖y - o‖ ≤ R → |⟪e, y - o⟫| ≤ Ne) →
    Ne / (lam * b₀) = ρ * (κf / lam ^ 2) →
    w ∈ S → lam * ‖x‖ ≤ R →
    -(Ne / lam) - ρ * (κf / lam ^ 2) * max (M (o + lam • (x + w)) - M o) 0
      - (Ne / R + ‖S.starProjection e‖) * ‖w‖ ≤ ⟪e, x⟫

/-- Lemma 7.7 of the paper with "1" (the sign step of a stage with the tilt): `x ∈ S^⊥` is the proximal point at
`θ' = θ* - Π_{S^⊥} e` of `Ψ` on `S^⊥` (in subgradient form), `Ψ x = ψ̃(x + w) + (ε/2)‖w - ĉ/ε‖²` and
`Ψ 0 ≤ (ε/2)‖ĉ/ε‖²` (the weighted partial minimum of `ψ̃` over `S` centred at `ĉ/ε`, attained at `w ∈ S`); `q₀` is a
subgradient of `M` at `o`. Then the sign term `⟪θ* - x, x⟫` is at least both displays of the lemma. -/
def SignPathTSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (S : Submodule ℝ E)
    (M Ψ : E → ℝ) (o e q₀ c θs x w : E) (lam κf ε b₀ R Ne ρ : ℝ),
    ConvexOn ℝ Set.univ M → 0 < lam → 0 < κf → 0 < ε → 0 < b₀ → 0 < R → 0 ≤ ρ → ρ ≤ 1 →
    (∀ y, M y ≤ M o + b₀ → ‖y - o‖ ≤ R → |⟪e, y - o⟫| ≤ Ne) →
    Ne / (lam * b₀) = ρ * (κf / lam ^ 2) →
    c ∈ S → x ∈ Sᗮ → w ∈ S → lam * ‖x‖ ≤ R →
    (∀ z, M o + ⟪q₀, z - o⟫ ≤ M z) →
    (∀ y ∈ Sᗮ, Ψ x + ⟪(θs - Sᗮ.starProjection e) - x, y - x⟫ ≤ Ψ y) →
    Ψ x = peelLevel M o lam κf (x + w) + ε / 2 * ‖w - ε⁻¹ • c‖ ^ 2 →
    Ψ 0 ≤ ε / 2 * ‖ε⁻¹ • c‖ ^ 2 →
    (κf / lam ^ 2 * ((M (o + lam • (x + w)) - M o) - ρ * max (M (o + lam • (x + w)) - M o) 0)
        - Ne / lam + ε / 2 * ‖w‖ ^ 2 - ⟪c, w⟫ - (Ne / R + ‖S.starProjection e‖) * ‖w‖ ≤ ⟪θs - x, x⟫) ∧
      (-(Ne / lam) - (1 + ρ) * (κf / lam) * ‖Sᗮ.starProjection q₀‖ * ‖x‖
        - (‖c - (κf / lam) • S.starProjection q₀‖ + ρ * (κf / lam) * ‖S.starProjection q₀‖
            + (Ne / R + ‖S.starProjection e‖)) ^ 2 / (2 * ε) ≤ ⟪θs - x, x⟫)

/-- The range of the weighted partial minimum: for `ψ ≥ m` and `ε ≥ 0`,
`ψ^ε 0 ≤ ψ 0 + (ε/2)‖w₀‖²` and `m ≤ ψ^ε y` at every `y`. -/
def PeelRangeSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : Submodule ℝ E) (ψ : E → ℝ) (ε m : ℝ)
    (w₀ : E), 0 ≤ ε → (∀ z, m ≤ ψ z) →
    BcoDim.Lib.partialMin S ψ ε w₀ 0 ≤ ψ 0 + ε / 2 * ‖w₀‖ ^ 2 ∧ ∀ y, m ≤ BcoDim.Lib.partialMin S ψ ε w₀ y

/-- Lemma H.4 of the paper, its core: `x` is the proximal point at `a` and `x₀` the proximal point at `0` of `Ψ` on the
subspace `V` (subgradient form), and `Ψ 0 ≤ Ψ y + m` on `V`; then `‖x - x₀‖ ≤ ‖a‖`, `‖x₀‖ ≤ m^{1/2}` and
`‖x‖ ≤ ‖a‖ + m^{1/2}`. -/
def KeptSizeSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (V : Submodule ℝ E) (Ψ : E → ℝ) (a x x₀ : E) (m : ℝ),
    x ∈ V → x₀ ∈ V →
    (∀ y ∈ V, Ψ x + ⟪a - x, y - x⟫ ≤ Ψ y) →
    (∀ y ∈ V, Ψ x₀ + ⟪-x₀, y - x₀⟫ ≤ Ψ y) →
    (∀ y ∈ V, Ψ 0 ≤ Ψ y + m) →
    ‖x - x₀‖ ≤ ‖a‖ ∧ ‖x₀‖ ≤ Real.sqrt m ∧ ‖x‖ ≤ ‖a‖ + Real.sqrt m

/-- Lemma 7.8 of the paper on reals: at the stages `j = 0, ..., k` of a run of at most `K` stages, the sign terms
`Z j` obey `-N_j/λ' - (1 + ρ) β g_j ξ_j - a_j²/(2ε) ≤ Z j` (the second display of Lemma 7.7 of the paper,
`β = κ_f/λ'`, `g_j = g₀^⊥`, `ξ_j = ‖x*_j‖`), with `0 ≤ N_j ≤ N`, `0 ≤ g_j ≤ g`, `0 ≤ a_j ≤ A + B`; the energy
before the last stage gives
`Σ_{j<k} ξ_j² ≤ X` and the last stage `ξ_k ≤ a_max + t₀`. Then
`γ_a Σ_{j≤k} (Z j)₋ ≤ γ_a K N/λ' + γ_a (1 + ρ) β g ((K X)^{1/2} + a_max + t₀) + γ_a K (A² + B²)/ε`. -/
def SignSumsSpec : Prop :=
  ∀ (k K : ℕ) (Z N gs a ξ : ℕ → ℝ) (γa lam ε ρ β Nmax g A B amax t₀ X : ℝ),
    0 < γa → 0 < lam → 0 < ε → 0 ≤ ρ → 0 ≤ β → 0 ≤ A → 0 ≤ B → k + 1 ≤ K →
    (∀ j ≤ k, 0 ≤ ξ j) →
    (∀ j ≤ k, -(N j / lam) - (1 + ρ) * β * gs j * ξ j - a j ^ 2 / (2 * ε) ≤ Z j) →
    (∀ j ≤ k, 0 ≤ N j ∧ N j ≤ Nmax) →
    (∀ j ≤ k, 0 ≤ gs j ∧ gs j ≤ g) →
    (∀ j ≤ k, 0 ≤ a j ∧ a j ≤ A + B) →
    ∑ j ∈ range k, ξ j ^ 2 ≤ X → ξ k ≤ amax + t₀ →
    γa * ∑ j ∈ range (k + 1), max (-Z j) 0 ≤
      γa * K * (Nmax / lam) + γa * (1 + ρ) * (β * g) * (Real.sqrt (K * X) + amax + t₀)
        + γa * K * ((A ^ 2 + B ^ 2) / ε)

end BcoDim.Count
