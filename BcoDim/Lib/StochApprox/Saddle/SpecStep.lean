/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.Saddle.SpecSad

/-!
# The projected step of the saddle-point run: statements

One step of the run of the perspective solve (Procedure 6.1 of the paper, (9)), on abstract reads. From the state
`x = (p, z, q)` and a read `r = (M̃, m̃)` at `w = p/z`, the estimated operator is `sadG` (the operator `sadF` with
`(M(w), ∇M(w))` replaced by the read); the step moves `x - η 𝓜⁻¹ g̃` (`sadPre`, with
`𝓜⁻¹ g = (Π_V g_p + ρ⁻¹ Π_U g_p, g_z, g_q/σ)`), projects `(p, z)` by a map `proj` and `q` by the positive part
(`sadStep`). The exact projection on the cone in the metric `|Π_V Δp|² + ρ |Π_U Δp|² + Δz²` is `sadProj`, a chosen
minimiser.

* `sadDualSq`: the dual metric `‖g‖²_{𝓜⁻¹} = |Π_V g_p|² + |Π_U g_p|²/ρ + g_z² + g_q²/σ`.
* `SadProjSpec`: for `K` closed, convex, holding `0`, `λ > 0` and `ρ > 0`, the exact projection lies in the cone, is
  Fejér (no farther than `y` from any point of the cone, in the metric) and does not lower `z`.
* `SadPairLeSpec`: Cauchy and Schwarz for the pairing, `|⟪g, y⟫| ≤ ‖g‖_{𝓜⁻¹} ‖y‖_𝓜`.
* `SadNormTriSpec`: the triangle inequality of `‖·‖_𝓜`.
* `SadStepSpec` (Lemma PROJ): for a Fejér `proj` into the cone and a step whose `q` stays at most `2`:
  (i) `z₊ ≥ z - η g_z` when `proj` does not lower `z`; (ii) for `x⋆ ∈ C × [0, 2]`,
  `‖x₊ - x⋆‖²_𝓜 ≤ ‖x - x⋆‖²_𝓜 - 2η ⟪g, x - x⋆⟫ + η² ‖g‖²_{𝓜⁻¹}`; (iii) from `x ∈ C × [0, 2]`,
  `‖x₊ - x‖_𝓜 ≤ η ‖g‖_{𝓜⁻¹}`.

Each `...Spec` is a closed statement, every variable bound; a proof file proves `theorem foo : FooSpec`.

Junk values: `ρ⁻¹` and `g_q/σ` at `ρ, σ > 0` (hypotheses wherever they enter); `sadProj` is `Classical.epsilon` of the
minimiser property, which holds by `SadProjSpec` for a closed convex `K` holding `0`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace BcoDim.Lib

section Defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The estimated operator at `x` from the read `r = (M̃, m̃)` at `w = p/z`. -/
noncomputable def sadG (U : Submodule ℝ E) [U.HasOrthogonalProjection] (P dP : ℝ → ℝ) (B b ρ ω : ℝ) (a : E)
    (x : E × ℝ × ℝ) (r : ℝ × E) : E × ℝ × ℝ :=
  (Uᗮ.starProjection (x.1 - a) + ρ • U.starProjection x.1 + x.2.2 • r.2,
    ω * x.2.1 + b + x.2.2 * (r.1 - B - ⟪r.2, x.2.1⁻¹ • x.1⟫) - P x.2.2,
    -(x.2.1 * (r.1 - B - dP x.2.2)))

/-- The dual metric `‖g‖²_{𝓜⁻¹} = |Π_V g_p|² + |Π_U g_p|²/ρ + g_z² + g_q²/σ`. -/
noncomputable def sadDualSq (U : Submodule ℝ E) [U.HasOrthogonalProjection] (ρ σ : ℝ) (g : E × ℝ × ℝ) : ℝ :=
  ‖Uᗮ.starProjection g.1‖ ^ 2 + ‖U.starProjection g.1‖ ^ 2 / ρ + g.2.1 ^ 2 + g.2.2 ^ 2 / σ

/-- The point `x - η 𝓜⁻¹ g` before the projection. -/
noncomputable def sadPre (U : Submodule ℝ E) [U.HasOrthogonalProjection] (ρ σ η : ℝ) (x g : E × ℝ × ℝ) :
    E × ℝ × ℝ :=
  (x.1 - η • (Uᗮ.starProjection g.1 + ρ⁻¹ • U.starProjection g.1), x.2.1 - η * g.2.1, x.2.2 - η / σ * g.2.2)

/-- The step: `(p, z)` of `x - η 𝓜⁻¹ g` projected by `proj`, `q` by the positive part. -/
noncomputable def sadStep (U : Submodule ℝ E) [U.HasOrthogonalProjection] (proj : E × ℝ → E × ℝ) (ρ σ η : ℝ)
    (x g : E × ℝ × ℝ) : E × ℝ × ℝ :=
  ((proj ((sadPre U ρ σ η x g).1, (sadPre U ρ σ η x g).2.1)).1,
    (proj ((sadPre U ρ σ η x g).1, (sadPre U ρ σ η x g).2.1)).2, max 0 (sadPre U ρ σ η x g).2.2)

/-- The metric of the `(p, z)` block, `|Π_V Δp|² + ρ |Π_U Δp|² + Δz²`. -/
noncomputable def sadBlockSq (U : Submodule ℝ E) [U.HasOrthogonalProjection] (ρ : ℝ) (v : E × ℝ) : ℝ :=
  ‖Uᗮ.starProjection v.1‖ ^ 2 + ρ * ‖U.starProjection v.1‖ ^ 2 + v.2 ^ 2

/-- The exact projection on the cone in the block metric: a chosen nearest point. -/
noncomputable def sadProj (U : Submodule ℝ E) [U.HasOrthogonalProjection] (K : Set E) (ρ lam : ℝ) (y : E × ℝ) :
    E × ℝ :=
  Classical.epsilon fun x : E × ℝ => x ∈ perspCone K lam ∧
    ∀ c ∈ perspCone K lam, sadBlockSq U ρ (x - y) ≤ sadBlockSq U ρ (c - y)

end Defs

/-- The exact projection on the cone: in the cone, Fejér in the block metric, and it does not lower `z`. -/
def SadProjSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U : Submodule ℝ E)
    (K : Set E) (ρ lam : ℝ), IsClosed K → Convex ℝ K → (0 : E) ∈ K → 0 < ρ → 0 < lam → ∀ y : E × ℝ,
    sadProj U K ρ lam y ∈ perspCone K lam ∧
      (∀ c ∈ perspCone K lam, sadBlockSq U ρ (sadProj U K ρ lam y - c) ≤ sadBlockSq U ρ (y - c)) ∧
      y.2 ≤ (sadProj U K ρ lam y).2

/-- Cauchy and Schwarz for the pairing in the metric and its dual. -/
def SadPairLeSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U : Submodule ℝ E)
    (ρ σ : ℝ) (g y : E × ℝ × ℝ), 0 < ρ → 0 < σ →
    |sadPair g y| ≤ √(sadDualSq U ρ σ g) * √(sadNormSq U ρ σ y)

/-- The triangle inequality of the metric. -/
def SadNormTriSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U : Submodule ℝ E)
    (ρ σ : ℝ) (x y : E × ℝ × ℝ), 0 ≤ ρ → 0 ≤ σ →
    √(sadNormSq U ρ σ (x + y)) ≤ √(sadNormSq U ρ σ x) + √(sadNormSq U ρ σ y)

/-- Lemma PROJ: the step of a Fejér map into the cone, with the positive part on `q`. -/
def SadStepSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U : Submodule ℝ E)
    (K : Set E) (proj : E × ℝ → E × ℝ) (ρ σ η lam : ℝ) (x g xs : E × ℝ × ℝ),
    0 < ρ → 0 < σ → 0 ≤ η →
    (∀ y, proj y ∈ perspCone K lam) →
    (∀ y, ∀ c ∈ perspCone K lam, sadBlockSq U ρ (proj y - c) ≤ sadBlockSq U ρ (y - c)) →
    (sadStep U proj ρ σ η x g).2.2 ≤ 2 →
    ((∀ y, y.2 ≤ (proj y).2) → x.2.1 - η * g.2.1 ≤ (sadStep U proj ρ σ η x g).2.1) ∧
    ((xs.1, xs.2.1) ∈ perspCone K lam → xs.2.2 ∈ Set.Icc (0 : ℝ) 2 →
      sadNormSq U ρ σ (sadStep U proj ρ σ η x g - xs) ≤
        sadNormSq U ρ σ (x - xs) - 2 * η * sadPair g (x - xs) + η ^ 2 * sadDualSq U ρ σ g) ∧
    ((x.1, x.2.1) ∈ perspCone K lam → x.2.2 ∈ Set.Icc (0 : ℝ) 2 →
      sadNormSq U ρ σ (sadStep U proj ρ σ η x g - x) ≤ η ^ 2 * sadDualSq U ρ σ g)

end BcoDim.Lib
