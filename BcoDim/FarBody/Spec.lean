/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Probability.Gaussian.GaussianWidth
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

/-!
# Interface: the far body `K_out` (the definition of the far body and the far body lemma)

In the frame's coordinates (the anchor's centre `m₀ = 0`), with the frame's loss `M` (convex, continuous) above the
cloud's loss `e` (convex, `e ≥ f⋆`, `e(0) ≤ f⋆ + Δ`, `Δ = C₁ h`), whose cut level sets have the width bound of link 1
at the level `h₁` (`w({e ≤ ℓ} ∩ D₁B₂) ≤ W((ℓ - f⋆)/h₁ + 1)` for `ℓ ≥ f⋆`, `W = w_n n`), an origin `o` with
`|o| ≤ ρ_o D₁` and `M(o) ≤ f⋆ + λ` (`λ = lo C₁ h` on the origin's event), a comparator `u` with `|u| ≤ D₁`, the cut
`b₀ ≥ 0` and the radius `R = 2D`, `D = (1 + ρ_o) D₁`:

* `lcut M o b₀ R = {x : M(x) ≤ M(o) + b₀, |x - o| ≤ R}`, the cut low set;
* `kout M o u b₀ R = conv(conv(L_cut ∪ {0}) ∪ {u})`, the far body (`conv(L_cut ∪ {0, u})`);
* `KOutSpec`: the far body is convex and compact, holds `0`, `u`, `o` and `L_cut`, lies in `3D B₂`, and
  `w(K_out) ≤ W ((2 + 3ρ_o)(Δ/h₁ + 1) + (λ + b₀)/h₁) + (1 + 2ρ_o) D₁/(2π)^{1/2}` (the width at a wider cut, with
  `R' = (2 + 3ρ_o) D₁`, the width of a hull twice). It is a function of `M`, `o`, `u`, `b₀`, `R` only, hence fixed
  before the count's stages (item (c) of the far body lemma).
-/

open MeasureTheory ProbabilityTheory

open BcoDim.Lib

namespace BcoDim.FarBody

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The cut low set `L_cut = {x : M(x) ≤ M(o) + b₀, |x - o| ≤ R}`. -/
def lcut (M : E → ℝ) (o : E) (b0 R : ℝ) : Set E := {x | M x ≤ M o + b0} ∩ Metric.closedBall o R

/-- The far body `K_out = conv(conv(L_cut ∪ {0}) ∪ {u})`. -/
noncomputable def kout (M : E → ℝ) (o u : E) (b0 R : ℝ) : Set E :=
  convexHull ℝ (insert u (convexHull ℝ (insert 0 (lcut M o b0 R))))

/-- The far body lemma in the frame's coordinates. -/
def KOutSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (M e : E → ℝ) (o u : E) (fstar Δ D1 ρo h1 W lev b0 : ℝ),
    ConvexOn ℝ Set.univ M → Continuous M → ConvexOn ℝ Set.univ e → (∀ x, e x ≤ M x) → (∀ x, fstar ≤ e x) →
    e 0 ≤ fstar + Δ → 0 < D1 → 0 ≤ ρo → 0 < h1 → 0 ≤ W →
    (∀ ℓ, fstar ≤ ℓ →
      gaussianWidth ({x | e x ≤ ℓ} ∩ Metric.closedBall 0 D1) (stdGaussian E) ≤ W * ((ℓ - fstar) / h1 + 1)) →
    ‖o‖ ≤ ρo * D1 → M o ≤ fstar + lev → ‖u‖ ≤ D1 → 0 ≤ b0 →
    let K := kout M o u b0 (2 * ((1 + ρo) * D1))
    Convex ℝ K ∧ IsCompact K ∧ (0 : E) ∈ K ∧ u ∈ K ∧ o ∈ K ∧ lcut M o b0 (2 * ((1 + ρo) * D1)) ⊆ K ∧
      K ⊆ Metric.closedBall 0 (3 * ((1 + ρo) * D1)) ∧
      gaussianWidth K (stdGaussian E) ≤
        W * ((2 + 3 * ρo) * (Δ / h1 + 1) + (lev + b0) / h1) + (1 + 2 * ρo) * D1 / Real.sqrt (2 * Real.pi)

end BcoDim.FarBody
