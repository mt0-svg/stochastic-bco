/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.Run
public import BcoDim.Count.Defs
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init

/-!
# Interface: the count's `SolveHyp` from the solve

The run of the count (Count/Spec/Run.lean, `RunSpec`) reads the solve through `SolveHyp`: at every admissible input
`(o, v, a, ĉ)` (`OnFam v`, `a ∈ S^⊥`, `‖a‖ ≤ a_max`, `ĉ ∈ S`, `‖ĉ‖ ≤ c_max`, `S = fspan v`) the law of the output's
part on `S^⊥` satisfies (P1a) to (P1c) of the solve in the run about the peel's kept point `keptPoint`.

`SolveHypSpec`: a solve machine of the count's input shape, fixed before the loss, satisfies `SolveHyp` for every loss
`φ` convex and `Λ`-Lipschitz on the frame `E`, with the kernel `M = F_{1/2} = smoothed φ (1/2)` at least `f⋆` and the
origin's level `M(o) - f⋆ ≤ lo C₁ h`, under the parameter facts the instance supplies:

1. `V.D = C.D`, `V.G = C.G`, `V.bsv = C.bsv`, `V.tς ≤ C.tς`, `C.amax ≤ V.amax`, `1/(V.K n⁵) ≤ C.pv`: the solve's and
   the count's parameters agree;
2. the oracle's second moment (the oracle lemma, last clause, in the Lean's constant):
   `(κ_f/λ')² (3 e Λ² + 2)(dim E - r + r/ε) ≤ 2 ν²` for every `r ≤ m`, `r` the number of nonzero vectors of `v`;
3. the tail: `devR V ≤ ℓ_B σ̂ G/R₀` (by `DevRLeSpec` at the instance);
4. the radius (the radius lemma of the solve on the origin's event): `a_max + d_good ≤ ρ_v` with
   `d_good = (a_max² + c_max²/ε + 2 (κ_f/λ'²) lo C₁ h)^{1/2}`;
5. `37 ≤ svA²` and `1 + svA ≤ svB` (`LemmaSolveN`), and `ε, λ', κ_f > 0`.

The machine is `LemmaSolveN`'s with the antithetic oracle (SpecOracle.lean) at the scale `1/2`, on the solve's
variable `z ∈ E` (`x = Π_{S^⊥} z`, `ω = Π_S z`): the query `o + λ' (ĉ/ε + Π_{S^⊥} z + ε^{-1/2} Π_S z)`, the read-out its
linear part (self-adjoint), `c = κ_f/λ'²`, the input `a`.

Junk values: `ε`, `λ'` and `κ_f` are positive by hypothesis; `dim E - r` is a real difference; the square root's
argument is nonnegative.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib.Bandit BcoDim.Count

namespace BcoDim.Solve

/-- The count's `SolveHyp` from the solve with the antithetic oracle (the solve in the run at the count's inputs). -/
def SolveHypSpec : Prop :=
  ∀ (C : CountParams) (V : SolveParams) (m : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
    V.Valid → 37 ≤ V.svA ^ 2 → 1 + V.svA ≤ V.svB → 0 < C.ε → 0 < C.lam → 0 < C.κf →
    V.D = C.D → V.G = C.G → V.bsv = C.bsv → V.tς ≤ C.tς → C.amax ≤ V.amax →
    1 / (V.K * (V.n : ℝ) ^ 5) ≤ C.pv → devR V ≤ C.ℓB * C.σh * C.G / C.R0 →
    C.amax + √(C.amax ^ 2 + C.cmax ^ 2 / C.ε + 2 * (C.κf / C.lam ^ 2) * (C.lo * (C.C1 * C.h))) ≤ V.ρv →
    ∃ Sv : Machine E (E × (Fin m → E) × E × E) E, ∀ (φ M : E → ℝ) (o : E) (Λ fs : ℝ),
      Measurable φ → 0 ≤ Λ → (∀ x y, |φ x - φ y| ≤ Λ * ‖x - y‖) → ConvexOn ℝ Set.univ φ →
      (∀ x, M x = smoothed φ (1 / 2) x) → (∀ x, fs ≤ M x) → M o - fs ≤ C.lo * (C.C1 * C.h) →
      (∀ r : ℕ, r ≤ m → (C.κf / C.lam) ^ 2 * (3 * Real.exp 1 * Λ ^ 2 + 2) *
        ((Module.finrank ℝ E : ℝ) - r + r / C.ε) ≤ (√2 * V.ν) ^ 2) →
      SolveHyp C φ M o Sv

end BcoDim.Solve
