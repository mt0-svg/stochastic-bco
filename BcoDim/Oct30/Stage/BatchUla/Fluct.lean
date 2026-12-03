/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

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
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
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
public import Mathlib.Topology.UniformSpace.Uniformizable
public import Std.Internal.Order.Automation

@[expose] public section

/-!
# Lemma 5.6 of the paper, item 6 on the stage: the fluctuation of `x̄̃` over the directions

Item 6 of Lemma 5.6 of the paper, by Lemma C.4 of the paper (`Gauss/Pisier.lean`).
At a fixed noise `z = (z_k)_{k < N}` the output `x̄̃` of the chain with the exact gradient (Tilde.lean) is a Lipschitz
function of the directions `W = (W_{k j})`, seen as one vector of the `L²` product `DirSp N B₀ E`, whose standard
Gaussian is the law of the directions (`map_unflat_std`, by characteristic functions, `map_pi_std_eq`).

* Two paths with the same noise: the centres and counts agree, and with `δ_k = ‖x_k - x'_k‖`,
  `δ_{k+1} ≤ (1 - a) δ_k + u_k`, `u_k = h ‖ĝ_k - ĝ'_k‖` (item 1); the invariant
  `a B + (1 - a) δ ≤ Σ u` with `B` a bound on the gap of the second-half sums gives
  `‖x̄̃ - x̄̃'‖ ≤ (T_B/burn) Σ_k u_k`.
* `‖ĝ(W, z) - ĝ(W', z)‖ ≤ (κ/(2B₀)) σ(z) ‖W - W'‖` with `σ(z)² = Σ_j (z(2j) - z(2j+1))²` (Cauchy-Schwarz), so
  `W ↦ x̄̃/γ` is `L(z)`-Lipschitz with `L(z) = κ (Σ_k σ(z_k)²)^{1/2}/(2 B₀ burn)`, using `T_B h = γ`.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Oct30.Stage

section ProdLaw

variable {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℝ (G i)]
  [∀ i, FiniteDimensional ℝ (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]

/-- A finite product of standard Gaussians is the standard Gaussian of the `L²` product. -/
theorem map_pi_std_eq :
    (Measure.pi fun i => stdGaussian (G i)).map (WithLp.toLp 2) = stdGaussian (PiLp 2 G) := by
  apply Measure.ext_of_charFun
  ext t
  simp_rw [charFun_pi, charFun_stdGaussian, ← Complex.exp_sum, ← Complex.ofReal_pow, PiLp.norm_sq_eq_of_L2]
  simp [Finset.sum_div, neg_div]

end ProdLaw

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

section Dirs

/-- The directions of `k` steps of `b` directions each, as one vector of an `L²` product. -/
abbrev DirSp (k b : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Type :=
  PiLp 2 (fun _ : Fin k => PiLp 2 (fun _ : Fin b => E))

/-- The directions as an array. -/
def unflat {k b : ℕ} (v : DirSp k b E) : Fin k → Fin b → E := fun i j => v i j

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_unflat {k b : ℕ} : Measurable (unflat (E := E) (k := k) (b := b)) :=
  measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j =>
    (measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 _).comp
      ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)))

/-- The law of the directions is the standard Gaussian of `DirSp`. -/
theorem map_unflat_std (k b : ℕ) :
    (stdGaussian (DirSp k b E)).map unflat =
      Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin b => stdGaussian E := by
  have hin : Measurable fun w : Fin k → Fin b → E => fun i => WithLp.toLp 2 (w i) :=
    measurable_pi_iff.2 fun i => (WithLp.measurable_toLp 2 _).comp (measurable_pi_apply i)
  have h1 : stdGaussian (DirSp k b E) =
      ((Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin b => stdGaussian E).map
        (fun w i => WithLp.toLp 2 (w i))).map (WithLp.toLp 2) := by
    rw [Measure.pi_map_pi (fun i => (WithLp.measurable_toLp 2 _).aemeasurable)]
    simp_rw [map_pi_std_eq]
  rw [h1, Measure.map_map measurable_unflat (WithLp.measurable_toLp 2 _),
    Measure.map_map (measurable_unflat.comp (WithLp.measurable_toLp 2 _)) hin]
  have hid : (unflat ∘ WithLp.toLp 2) ∘ (fun (w : Fin k → Fin b → E) i => WithLp.toLp 2 (w i)) = id := by
    funext w
    rfl
  rw [hid, Measure.map_id]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_sq_dirSp {k b : ℕ} (v : DirSp k b E) : ‖v‖ ^ 2 = ∑ i, ∑ j, ‖unflat v i j‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

end Dirs

end BcoDim.Oct30.Stage
