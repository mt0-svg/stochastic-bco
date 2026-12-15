/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Convex.Persp.OpDef
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Interface: the exact perspective operation as the count reads it

The count of the perspective run (BcoDim/PRun/Spec/Run.lean, `VOpHyp`) reads the exact operation `v = p_V + a_U` at the
minimiser `(p, z)` of problem (1) with `U = span s` (`vOpPersp`, i.e. `BcoDim.Lib.perspV`) through three facts at an
admissible input `|a| ≤ a_ab`, `|s| ≤ K`; `VOpBridgeSpec` derives them from `PerspLeadSpec`, `PerspSignSpec` and
`PerspMinSpec` (BcoDim/Lib/Convex/Persp/SpecOp.lean), for a comparator `ū` with `ū/2` in the cut at level at most `B` and
`|ū| ≤ K`:

* the lead: `⟪a - v, ū - s⟫ ≤ 2 β_lead` with `β_lead = b + (ω^{1/2} + ρ^{1/2} K/2) Q^{1/2}`,
  `Q = a_ab² + 2 b λ + ω λ²` (item (2) at `u = ū/2`, `a - v = Π_V(a - p) ⊥ s`, and the size (5):
  `|Π_V(p - a)|² + ρ |Π_U p|² + ω z² ≤ Q`);
* the sign: for `a = g + n` with `⟪Π_V n, w⟫ ≤ ν` on `S = {w ∈ E : M(w) ≤ B + 1}` and `(1 + C_P) ν ≤ min(b, 1)`,
  `-((1 + C_P) ν λ) - ⟪Π_U n, Π_U a⟫ ≤ ⟪g - v, v⟫` (item (6));
* the size: `|v| ≤ 2 a_ab + (2 b λ + ω λ²)^{1/2}` (from (5): `|Π_V p| ≤ 2 |Π_V a| + (2 b λ + ω λ²)^{1/2}`).

Junk values: the square roots are read at nonnegative arguments under `PerspData` (`b ≥ 0`, `ρ, ω, λ > 0`); `perspMin`
is the chosen minimiser, which exists and is unique under `PerspData`.
-/

@[expose] public section

open scoped RealInnerProductSpace

open BcoDim.Lib

namespace BcoDim.PRun

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The exact operation at the input `(a, s)`: `perspV` with the held line `U = span s`. -/
noncomputable def vOpPersp (Ecut : Set E) (M : E → ℝ) (P : ℝ → ℝ) (B b ρ ω lam : ℝ) (a s : E) : E :=
  perspV (Submodule.span ℝ {s}) Ecut M P B b ρ ω lam a

/-- The lead's constant `β_lead = b + (ω^{1/2} + ρ^{1/2} K/2) (a_ab² + 2 b λ + ω λ²)^{1/2}`. -/
noncomputable def bleadOf (b ρ ω lam K aAb : ℝ) : ℝ :=
  b + (Real.sqrt ω + Real.sqrt ρ * K / 2) * Real.sqrt (aAb ^ 2 + 2 * b * lam + ω * lam ^ 2)

/-- The size bound `v_max = 2 a_ab + (2 b λ + ω λ²)^{1/2}`. -/
noncomputable def vmaxOf (b ω lam aAb : ℝ) : ℝ := 2 * aAb + Real.sqrt (2 * b * lam + ω * lam ^ 2)

end BcoDim.PRun

namespace BcoDim.PRun

/-- The three facts of the exact operation that the count reads, from the perspective problem's statements. -/
def VOpBridgeSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ecut : Set E) (M : E → ℝ)
    (P : ℝ → ℝ) (B b ρ ω lam CP K aAb : ℝ) (ub : E),
    PerspData Ecut M P B b ρ ω lam CP → (1 / 2 : ℝ) • ub ∈ Ecut → M ((1 / 2 : ℝ) • ub) ≤ B → ‖ub‖ ≤ K →
    (∀ a s : E, ‖a‖ ≤ aAb → ‖s‖ ≤ K →
      ⟪a - vOpPersp Ecut M P B b ρ ω lam a s, ub - s⟫ ≤ 2 * bleadOf b ρ ω lam K aAb) ∧
    (∀ a s g : E, ∀ ν : ℝ, (∀ w ∈ Ecut, M w ≤ B + 1 → ⟪(Submodule.span ℝ {s})ᗮ.starProjection (a - g), w⟫ ≤ ν) →
      (1 + CP) * ν ≤ min b 1 →
      -((1 + CP) * ν * lam) -
          ⟪(Submodule.span ℝ {s}).starProjection (a - g), (Submodule.span ℝ {s}).starProjection a⟫ ≤
        ⟪g - vOpPersp Ecut M P B b ρ ω lam a s, vOpPersp Ecut M P B b ρ ω lam a s⟫) ∧
    (∀ a s : E, ‖a‖ ≤ aAb → ‖vOpPersp Ecut M P B b ρ ω lam a s‖ ≤ vmaxOf b ω lam aAb)

end BcoDim.PRun
