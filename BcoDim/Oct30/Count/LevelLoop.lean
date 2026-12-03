/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.LeaderP
public import BcoDim.Oct30.Count.BBLeader

@[expose] public section

/-!
# The retry loop of a level

Case S of Lemma 7.7 of the paper runs each inner octave through a retry loop: the octave
`Oct` from a start `x₀` (with `w₀ = x₀`) is tried up to `M` times, each output `Y` checked, a candidate of norm above
`ρ` discarded with no play and the others tested by the value test `VP` of `ℓ(Y) - lam θ`; the first accepted output
is kept. As a machine it is `leaderMach` (BBLeader.lean) at the parameter `(θ, x₀)`, with the attempt `levAtt` (the
octave at `(θ, (x₀, x₀))`) and the test `bbTest`. For any machine `Oct` and under the class N3:

* on every path a returned point has norm at most `ρ`;
* a returned point has `ℓ - lam θ ≥ hi` with probability at most `M δ`; under the noise class, the same holds for
  `ℓ - lam θ ≥ hi` or norm above `ρ`;
* `levMach_stopN`: if the octave lands in `{|Y| ≤ ρ, ℓ(Y) - lam θ < lo}` except with probability at most `p ≤ 1`
  under every noise of N3, the loop stops with probability at most `p^M + 2 M δ`;
* `levMach_ecostN`: the bill is at most `M` times a bound of the bill of the octave plus a bound of the bill of one
  test on the ball `ρ`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BcoDim.Oct30.Count

open BcoDim.Oct30 BcoDim.Oct30.Machine

section Level

variable {Θ : Type} [MeasurableSpace Θ] {d : ℕ} (Oct : Machine (Euc d) (Θ × (Euc d × Euc d)) (Euc d))
  {lam : Θ → ℝ} (hlam : Measurable lam) (ρ : ℝ) (VP : VTestPar) (M : ℕ)

/-- The attempt of the loop at `(θ, x₀)`: the octave from `x₀`, with `w₀ = x₀`. -/
noncomputable def levAtt : PMachine (Θ × Euc d) (Euc d) Unit (Euc d) :=
  PMachine.ofInput (Oct.comap (fun p : (Θ × Euc d) × Unit => (p.1.1, (p.1.2, p.1.2)))
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_fst.snd)))

/-- The candidates kept: the ball of radius `ρ`. -/
def levLead (ρ : ℝ) (_ : Θ × Euc d) : Set (Euc d) := {Y | ‖Y‖ ≤ ρ}

omit [MeasurableSpace Θ] in
lemma measurableSet_levLead [MeasurableSpace Θ] :
    MeasurableSet {p : (Θ × Euc d) × Euc d | p.2 ∈ levLead ρ p.1} :=
  measurableSet_le measurable_snd.norm measurable_const

/-- The retry loop of a level, from `(θ, x₀)` to a flag and a point. -/
noncomputable def levMach : Machine (Euc d) (Θ × Euc d) (Bool × Euc d) :=
  leaderMach (levAtt Oct) (bbTest VP (hlam.comp measurable_fst) (measurableSet_levLead ρ))
    (measurableSet_levLead ρ) 0 M

variable {ℓ : Euc d → ℝ} {b : Euc d → ℝ≥0∞}

lemma levAtt_olawN (N : NoiseSeq) (p : Θ × Euc d) :
    ((levAtt Oct).freeze p).olawN N ℓ () = Oct.olawN N ℓ (p.1, (p.2, p.2)) := by
  rw [levAtt, PMachine.freeze_ofInput, olawN_comap, olawN_comap]

lemma levAtt_ecostN (N : NoiseSeq) (p : Θ × Euc d) :
    ((levAtt Oct).freeze p).ecostN N ℓ b () = Oct.ecostN N ℓ b (p.1, (p.2, p.2)) := by
  rw [levAtt, PMachine.freeze_ofInput, ecostN_comap, ecostN_comap]

/-- **The bad answers** under the class N3: a returned point has `ℓ - lam θ ≥ hi` or norm above `ρ` with probability
at most `M δ`. -/
theorem levMach_badInN (hℓ : Measurable ℓ) (hn : ∀ k ≤ VP.L, VP.n k ≠ 0) (hL : VP.lo ≤ VP.hi - 2 * VP.w VP.L)
    {δ : ℝ≥0∞} (hδ : ∀ N ∈ noiseN3, noiseOf N {z | ¬ VP.Good z} ≤ δ) (p : Θ × Euc d) {N : NoiseSeq}
    (hN : N ∈ noiseN3) :
    (levMach Oct hlam ρ VP M).olawN N ℓ p {o | o.1 = true ∧ (VP.hi ≤ ℓ o.2 - lam p.1 ∨ ρ < ‖o.2‖)} ≤ M * δ := by
  have hslice := PMachine.measurableSet_slice (measurableSet_levLead (Θ := Θ) (d := d) ρ) p
  have hB : MeasurableSet ({y : Euc d | VP.hi ≤ ℓ y - lam p.1} ∪ (levLead ρ p)ᶜ) :=
    (measurableSet_le measurable_const (hℓ.sub measurable_const)).union hslice.compl
  have hsub : {o : Bool × Euc d | o.1 = true ∧ (VP.hi ≤ ℓ o.2 - lam p.1 ∨ ρ < ‖o.2‖)} ⊆
      accIn ({y : Euc d | VP.hi ≤ ℓ y - lam p.1} ∪ (levLead ρ p)ᶜ) := by
    rintro o ⟨ho1, ho2 | ho2⟩
    · exact ⟨ho1, Or.inl ho2⟩
    · exact ⟨ho1, Or.inr fun h => absurd (lt_of_lt_of_le ho2 h) (lt_irrefl _)⟩
  refine (measure_mono hsub).trans ?_
  rw [levMach, leaderMach_olawN]
  refine leaderOut_olawN_bad _ _ hslice hℓ hB (fun N' hN' y => ?_) 0 M hN
  rw [freeze_bbTest]
  exact lrTest_olawN_bad hslice _ hℓ (hℓ.sub measurable_const)
    (testSpecN_bbVTest VP (hlam.comp measurable_fst) hℓ hn hL hδ p) hN' y

/-- **The stops** under the class N3: if the octave from `x₀` lands in `{|Y| ≤ ρ, ℓ(Y) - lam θ < lo}` except with
probability at most `p ≤ 1` under every noise of N3, the loop stops with probability at most `p^M + 2 M δ`. -/
theorem levMach_stopN (hℓ : Measurable ℓ) (hn : ∀ k ≤ VP.L, VP.n k ≠ 0) (hL : VP.lo ≤ VP.hi - 2 * VP.w VP.L)
    {δ : ℝ≥0∞} (hδ : ∀ N ∈ noiseN3, noiseOf N {z | ¬ VP.Good z} ≤ δ) (q : Θ × Euc d) {p : ℝ≥0∞} (hp : p ≤ 1)
    (hAtt : ∀ N ∈ noiseN3, Oct.olawN N ℓ (q.1, (q.2, q.2)) {Y | ¬ (‖Y‖ ≤ ρ ∧ ℓ Y - lam q.1 < VP.lo)} ≤ p)
    {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (levMach Oct hlam ρ VP M).olawN N ℓ q {o | o.1 = false} ≤ p ^ M + 2 * M * δ := by
  have hslice := PMachine.measurableSet_slice (measurableSet_levLead (Θ := Θ) (d := d) ρ) q
  have hB : MeasurableSet ({y : Euc d | VP.hi ≤ ℓ y - lam q.1} ∪ (levLead ρ q)ᶜ) :=
    (measurableSet_le measurable_const (hℓ.sub measurable_const)).union hslice.compl
  have hGd : MeasurableSet {y : Euc d | y ∈ levLead ρ q ∧ ℓ y - lam q.1 < VP.lo} :=
    hslice.inter (measurableSet_lt (hℓ.sub measurable_const) measurable_const)
  rw [levMach, leaderMach_olawN]
  refine leaderOut_olawN_stopP _ _ hslice hℓ hB hGd Set.subset_union_right hp (fun N' hN' y => ?_)
    (fun N' hN' y hy => ?_) (fun N' hN' => ?_) 0 M hN
  · rw [freeze_bbTest]
    exact lrTest_olawN_bad hslice _ hℓ (hℓ.sub measurable_const)
      (testSpecN_bbVTest VP (hlam.comp measurable_fst) hℓ hn hL hδ q) hN' y
  · rw [freeze_bbTest]
    exact lrTest_olawN_reject hslice _ hℓ (testSpecN_bbVTest VP (hlam.comp measurable_fst) hℓ hn hL hδ q) hN'
      hy.1 hy.2
  · rw [levAtt_olawN]
    exact hAtt N' hN'

/-- **The bill** under the class N3: at most `M (BA + Ct)`, for a bound `BA` of the bill of the octave from `x₀` and
a bound `Ct` of the bill of one test of a candidate of norm at most `ρ`. -/
theorem levMach_ecostN (hℓ : Measurable ℓ) (hb : Measurable b) (hn : ∀ k ≤ VP.L, VP.n k ≠ 0)
    {δ : ℝ≥0∞} (hδ : ∀ N ∈ noiseN3, noiseOf N {z | ¬ VP.Good z} ≤ δ) (q : Θ × Euc d) {BA Ct : ℝ≥0∞}
    (hBA : ∀ N ∈ noiseN3, Oct.ecostN N ℓ b (q.1, (q.2, q.2)) ≤ BA)
    (hCt : ∀ y : Euc d, ‖y‖ ≤ ρ → ∑ k ∈ Finset.range (VP.L + 1),
        (VP.n k : ℝ≥0∞) * (if VP.Band k (ℓ y - lam q.1) then b y else 0) + VP.N * b y * δ ≤ Ct)
    {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (levMach Oct hlam ρ VP M).ecostN N ℓ b q ≤ M * (BA + Ct) := by
  rw [levMach, leaderMach_ecostN]
  refine leaderOut_ecostN _ _ _ hℓ hb (fun N' hN' => lrAttempt_ecostN_le _ _ hℓ hb (fun N'' hN'' => ?_)
    (fun N'' hN'' y => ?_) hN') 0 M hN
  · rw [levAtt_ecostN]
    exact hBA N'' hN''
  · refine (bbTest_ecostN_le VP (hlam.comp measurable_fst) (measurableSet_levLead ρ) hℓ hb hn hδ hN'' q y).trans ?_
    by_cases hy : y ∈ levLead ρ q
    · rw [Set.indicator_of_mem hy]
      exact hCt y hy
    · rw [Set.indicator_of_notMem hy]
      exact zero_le

end Level

end BcoDim.Oct30.Count
