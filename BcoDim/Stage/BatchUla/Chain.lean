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
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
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
public import Std.Internal.Order.Automation

@[expose] public section

/-!
# The stage on a path: the law of the output as an image of a product measure

A path of a step map `S : Q → Ξ → Q` reads `ω : Fin m → Ξ`, step `k` reading `ω k` (`pathMap`, defined by its last
step); under `μ^m` the last step is independent of the rest (`lintegral_pathMap_succ`).

The randomness of one step of a stage (Machine.lean) is a pair `ξ = (W, z)`, the `B₀` directions and the
observation noise, of law `xiLaw P = N(0, I)^{B₀} ⊗ noise`; one step is the map `stepMap P φ`. The law of the state
after `m` runs of `stageStep P` is the image of `xiLaw P ^ m` under `pathMap (stepMap P φ) m q`,
so the output of a stage is the second-half mean of the path from `stageInit y` after `nsteps P`
steps. The statements of Lemma 5.5 of the paper and of Lemmas D.2 to D.5 are statements about this map; the
couplings of Lemmas D.2 and D.3 are paths of step maps on pairs of states.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BcoDim.Stage

section Path

variable {Q Ξ : Type} [MeasurableSpace Q] [MeasurableSpace Ξ] (S : Q → Ξ → Q)

/-- The state after `m` steps of `S` from `q`, step `k` reading `ω k`. -/
def pathMap : (m : ℕ) → Q → (Fin m → Ξ) → Q
  | 0, q, _ => q
  | m + 1, q, ω => S (pathMap m q (Fin.init ω)) (ω (Fin.last m))

theorem measurable_pathMap (hS : Measurable fun p : Q × Ξ => S p.1 p.2) :
    ∀ m : ℕ, Measurable fun p : Q × (Fin m → Ξ) => pathMap S m p.1 p.2
  | 0 => by simp only [pathMap]; exact measurable_fst
  | m + 1 => by
    have hi : Measurable fun p : Q × (Fin (m + 1) → Ξ) => (p.1, Fin.init p.2) :=
      measurable_fst.prodMk (measurable_pi_iff.2 fun j => (measurable_pi_apply j.castSucc).comp measurable_snd)
    simp only [pathMap]
    exact hS.comp (((measurable_pathMap hS m).comp hi).prodMk
      ((measurable_pi_apply (Fin.last m)).comp measurable_snd))

/-- The last step of a path is independent of the rest. -/
theorem lintegral_pathMap_succ (μ : Measure Ξ) [SigmaFinite μ] (hS : Measurable fun p : Q × Ξ => S p.1 p.2)
    {F : Q → ℝ≥0∞} (hF : Measurable F) (m : ℕ) (q : Q) :
    ∫⁻ ω, F (pathMap S (m + 1) q ω) ∂(Measure.pi fun _ : Fin (m + 1) => μ) =
      ∫⁻ ω, ∫⁻ ξ, F (S (pathMap S m q ω) ξ) ∂μ ∂(Measure.pi fun _ : Fin m => μ) := by
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) (Fin.last m)).symm
  rw [← he.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) (fun ω => F (pathMap S (m + 1) q ω))]
  have hK : Measurable fun p : Ξ × (Fin m → Ξ) => F (S (pathMap S m q p.2) p.1) :=
    hF.comp (hS.comp (((measurable_pathMap S hS m).comp (measurable_const.prodMk measurable_snd)).prodMk
      measurable_fst))
  rw [← lintegral_prod_symm _ hK.aemeasurable]
  refine lintegral_congr fun p => ?_
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
    Fin.insertNth_last', pathMap, Fin.init_snoc, Fin.snoc_last]

end Path

end BcoDim.Stage
