/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.LeaderRep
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
public import Mathlib.RingTheory.WittVector.IsPoly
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
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation

@[expose] public section

/-!
# The leader core with a general failure probability of an attempt

`leaderOut_olawN_stop` (LeaderRep.lean) asks the attempt to land in `Gd` except with probability at most `1/4`. The
retry loop of a level of Case S of Lemma 7.7 of the paper runs an octave as its attempt, which lands in the
accepted band only with probability `1 - p` for some `p < 1` (Markov on the probability bound of Theorem 6.3 of
the paper); so the stops are bounded here
for every `p ≤ 1`:

* `leaderOut_olawN_stopP`: the procedure stops with probability at most `p^R + 2 R δ` under the class N3;
* `leaderMach_olawN_stopP`: the same for the parametric leader `leaderMach` (BBLeader.lean) at every parameter.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BcoDim.Oct30.Count

open BcoDim.Oct30 BcoDim.Oct30.Machine

section RepP

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [Inhabited X]
  (Att : Machine X Unit Y) (Tst : Machine X Y (Bool × Y)) {lead : Set Y} (hlead : MeasurableSet lead)
  {ℓ : X → ℝ}

/-- The potential of a stop with `j` rounds left, `min 1 (p^j + j δ)` before an acceptance. -/
noncomputable def potStopP (p δ : ℝ≥0∞) (j : ℕ) : Bool × Y → ℝ≥0∞ :=
  {s : Bool × Y | s.1 = false}.indicator fun _ => min 1 (p ^ j + j * δ)

omit [Inhabited X] in
/-- The attempt of a round stops with probability at most `p + δ` under the class N3, when its candidate is in `Gd`
except with probability at most `p` under every `N ∈ noiseN3`. -/
lemma lrAttempt_olawN_stopP (hℓ : Measurable ℓ) {Gd : Set Y} (hGd : MeasurableSet Gd) {p δ : ℝ≥0∞}
    (hT2 : ∀ N ∈ noiseN3, ∀ y ∈ Gd, Tst.olawN N ℓ y {s | s.1 = false} ≤ δ)
    (hAtt : ∀ N ∈ noiseN3, Att.olawN N ℓ () Gdᶜ ≤ p) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (lrAttempt Att Tst).olawN N ℓ () {s | s.1 = false} ≤ p + δ := by
  refine (olawN_andThen_apply_le Att Tst shiftClosed_noiseN3 hℓ () measurableSet_notFound
    (g := fun y => Gdᶜ.indicator 1 y + δ) ((measurable_one.indicator hGd.compl).add measurable_const)
    (fun N' hN' y => ?_) hN).trans ?_
  · by_cases hy : y ∈ Gd
    · exact (hT2 N' hN' y hy).trans le_add_self
    · rw [Set.indicator_of_mem (show y ∈ Gdᶜ from hy), Pi.one_apply]
      exact prob_le_one.trans le_self_add
  · rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_indicator_one hGd.compl]
    gcongr
    exact hAtt N hN

lemma stop_step_leP {p : ℝ≥0∞} (hp : p ≤ 1) (δ : ℝ≥0∞) (j : ℕ) {q : ℝ≥0∞} (hq : q ≤ p + δ) (hq1 : q ≤ 1) :
    min 1 (p ^ j + j * δ) * q ≤ min 1 (p ^ (j + 1) + ((j + 1 : ℕ) : ℝ≥0∞) * δ) := by
  set m := min 1 (p ^ j + j * δ)
  refine le_min ?_ ?_
  · calc m * q ≤ 1 * 1 := mul_le_mul' (min_le_left _ _) hq1
      _ = 1 := one_mul 1
  · calc m * q ≤ m * (p + δ) := mul_le_mul' le_rfl hq
      _ = m * p + m * δ := mul_add _ _ _
      _ ≤ (p ^ j + j * δ) * p + 1 * δ := add_le_add (mul_le_mul' (min_le_right _ _) le_rfl)
          (mul_le_mul' (min_le_left _ _) le_rfl)
      _ = p ^ (j + 1) + j * δ * p + δ := by rw [add_mul, pow_succ, one_mul]
      _ ≤ p ^ (j + 1) + j * δ * 1 + δ := by gcongr
      _ = p ^ (j + 1) + ((j + 1 : ℕ) : ℝ≥0∞) * δ := by push_cast; ring

lemma lrRound_potStopNP (hℓ : Measurable ℓ) {Gd : Set Y} (hGd : MeasurableSet Gd) {p δ : ℝ≥0∞} (hp : p ≤ 1)
    (hT2 : ∀ N ∈ noiseN3, ∀ y ∈ Gd, Tst.olawN N ℓ y {s | s.1 = false} ≤ δ)
    (hAtt : ∀ N ∈ noiseN3, Att.olawN N ℓ () Gdᶜ ≤ p) (j : ℕ) :
    PotLeN (lrRound Att Tst) ℓ (fun _ => 0) (potStopP p δ (j + 1)) (potStopP p δ j) := by
  refine PotLeN.condM hℓ measurable_const measurableSet_found (fun N _ s hs => ?_) (fun N hN s hs => ?_)
  · rw [ecostN_pure, olawN_pure, zero_add]
    refine (lintegral_dirac_le _ _).trans ?_
    have hs' : s ∉ {s : Bool × Y | s.1 = false} := fun h => by
      simp only [Set.mem_ofPred_eq] at h hs; rw [h] at hs; exact Bool.false_ne_true hs
    show potStopP p δ j s ≤ potStopP p δ (j + 1) s
    unfold potStopP
    rw [Set.indicator_of_notMem hs', Set.indicator_of_notMem hs']
  · rw [lr_ecostN_zero, zero_add, olawN_comap]
    have hs' : s ∈ {s : Bool × Y | s.1 = false} := by
      simp only [Set.mem_ofPred_eq] at hs ⊢; exact Bool.eq_false_iff.2 hs
    unfold potStopP
    rw [Set.indicator_of_mem hs', lintegral_indicator_const measurableSet_notFound]
    exact stop_step_leP hp δ j (lrAttempt_olawN_stopP Att Tst hℓ hGd hT2 hAtt hN) prob_le_one

/-- **The stops** under the class N3, for an attempt that lands in `Gd` except with probability at most `p ≤ 1`
under every `N ∈ noiseN3`, `Bad` holding the complement of `lead`: at most `p^R + 2 R δ`. -/
theorem leaderOut_olawN_stopP (hℓ : Measurable ℓ) {Bad Gd : Set Y} (hBad : MeasurableSet Bad)
    (hGd : MeasurableSet Gd) (hlB : leadᶜ ⊆ Bad) {p δ : ℝ≥0∞} (hp : p ≤ 1)
    (hT : ∀ N ∈ noiseN3, ∀ y, Tst.olawN N ℓ y (accIn Bad) ≤ δ)
    (hT2 : ∀ N ∈ noiseN3, ∀ y ∈ Gd, Tst.olawN N ℓ y {s | s.1 = false} ≤ δ)
    (hAtt : ∀ N ∈ noiseN3, Att.olawN N ℓ () Gdᶜ ≤ p) (y0 : Y) (R : ℕ) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (leaderOut Att Tst hlead y0 R).olawN N ℓ () {o | o.1 = false} ≤ p ^ R + 2 * R * δ := by
  classical
  rw [olawN_andThen_pure hℓ _ (measurable_lrFilter hlead) () measurableSet_notFound]
  have hsub : lrFilter lead ⁻¹' {o : Bool × Y | o.1 = false} ⊆ {s : Bool × Y | s.1 = false} ∪ accIn Bad := by
    intro s hs
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, lrFilter] at hs
    split_ifs at hs with hc
    · by_cases h1 : s.1 = true
      · exact Or.inr ⟨h1, hlB fun h2 => hc ⟨h1, h2⟩⟩
      · exact Or.inl (Bool.eq_false_iff.2 h1)
  have hP := leaderM_potLeN Att Tst hℓ measurable_const (lrRound_potStopNP Att Tst hℓ hGd hp hT2 hAtt) y0 R N hN ()
  rw [lr_ecostN_zero, zero_add] at hP
  have h1 : (leaderM Att Tst y0 R).olawN N ℓ () {s | s.1 = false} ≤ p ^ R + R * δ := by
    have e : ∫⁻ s, potStopP p δ 0 s ∂((leaderM Att Tst y0 R).olawN N ℓ ()) =
        (leaderM Att Tst y0 R).olawN N ℓ () {s | s.1 = false} := by
      unfold potStopP
      rw [lintegral_indicator_const measurableSet_notFound]
      simp
    rw [← e]
    refine hP.trans ?_
    unfold potStopP
    rw [Set.indicator_of_mem (show ((false, y0) : Bool × Y) ∈ {s : Bool × Y | s.1 = false} from rfl)]
    exact min_le_right _ _
  calc (leaderM Att Tst y0 R).olawN N ℓ () (lrFilter lead ⁻¹' {o | o.1 = false})
      ≤ (leaderM Att Tst y0 R).olawN N ℓ () ({s | s.1 = false} ∪ accIn Bad) := measure_mono hsub
    _ ≤ (leaderM Att Tst y0 R).olawN N ℓ () {s | s.1 = false} +
          (leaderM Att Tst y0 R).olawN N ℓ () (accIn Bad) := measure_union_le _ _
    _ ≤ (p ^ R + R * δ) + R * δ := add_le_add h1 (leaderM_olawN_accIn Att Tst hℓ hBad hT y0 R hN)
    _ = p ^ R + 2 * R * δ := by ring

end RepP

end BcoDim.Oct30.Count
