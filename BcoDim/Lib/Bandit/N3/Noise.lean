/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Noise
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section

/-!
# Noise sequences with a law per round (the noise class N3)

The noise of Theorem 1.1 of the paper, in the class N3 of Lemma 2.1 of the paper: the noises of the rounds are
independent, round `t` has its own law `N t`, fixed before the game. A `NoiseSeq` is the sequence of these laws;
`noiseOf N` is the law of the noise sequence, the product of the `N t`.

* `shiftN N`: the laws of the rounds after the first. Under `noiseOf N` the first value and the shifted sequence are
  independent, of laws `N 0` and `noiseOf (shiftN N)` (`map_consSeq_noiseOf`, `lintegral_noiseOf_cons`); every
  one-step recursion of the semantics rests on it.
* `ShiftClosed C`: a set of noise sequences closed under the shift. The sequences whose laws all lie in a set `K`
  (`seqIn K`) form one; the class N3 is `seqIn subG1Laws`, with `subG1Laws` the laws `ν` with
  `HasSubgaussianMGF id 1 ν` (the class `SubG1` of the frozen statement).
* the i.i.d. `N(0, 1)` laws; `noiseOf` of them is `noise` by definition, so the semantics of Machine.lean is the
  case `N = gaussSeq`.
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib.Bandit

/-- A law for the noise of every round. -/
abbrev NoiseSeq : Type := ℕ → ProbabilityMeasure ℝ

/-- The law of the noise sequence when round `t` has the law `N t`, the rounds independent. -/
noncomputable def noiseOf (N : NoiseSeq) : Measure (ℕ → ℝ) := Measure.infinitePi fun t => (N t : Measure ℝ)

instance (N : NoiseSeq) : IsProbabilityMeasure (noiseOf N) := by unfold noiseOf; infer_instance

/-- The laws of the rounds after the first. -/
def shiftN (N : NoiseSeq) : NoiseSeq := fun t => N (t + 1)

@[simp] lemma shiftN_apply (N : NoiseSeq) (t : ℕ) : shiftN N t = N (t + 1) := rfl

/-- The standard Gaussian law. -/
noncomputable def gaussPM : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩

@[simp] lemma coe_gaussPM : (gaussPM : Measure ℝ) = gaussianReal 0 1 := rfl

/-- Under `N 0 ⊗ noiseOf (shiftN N)`, prepending the first value to the second gives `noiseOf N`. -/
theorem map_consSeq_noiseOf (N : NoiseSeq) :
    ((N 0 : Measure ℝ).prod (noiseOf (shiftN N))).map (fun p => consSeq p.1 p.2) = noiseOf N := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hpi : MeasurableSet (Set.pi (↑s : Set ℕ) t) :=
    MeasurableSet.pi s.countable_toSet fun i _ => ht i
  rw [Measure.map_apply measurable_consSeq hpi]
  have hpre : (fun p : ℝ × (ℕ → ℝ) => consSeq p.1 p.2) ⁻¹' Set.pi (↑s : Set ℕ) t =
      (if 0 ∈ s then t 0 else Set.univ) ×ˢ
        Set.pi (↑(s.preimage Nat.succ (Nat.succ_injective.injOn)) : Set ℕ) (fun i => t (i + 1)) := by
    ext ⟨a, w⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_preimage]
    constructor
    · intro h
      refine ⟨?_, fun i hi => h (i + 1) hi⟩
      split_ifs with h0
      · exact h 0 h0
      · trivial
    · rintro ⟨h0, h1⟩ i hi
      cases i with
      | zero => simpa [hi] using h0
      | succ i => exact h1 i hi
  rw [hpre, Measure.prod_prod, noiseOf, Measure.infinitePi_pi _ (fun i _ => ht (i + 1)),
    prod_split_zero s fun i => (N i : Measure ℝ) (t i)]
  split_ifs <;> simp

/-- The integral form: `𝔼 F(z) = 𝔼_a 𝔼_w F(a :: w)` with `a ~ N 0` and `w ~ noiseOf (shiftN N)` independent. -/
theorem lintegral_noiseOf_cons (N : NoiseSeq) {F : (ℕ → ℝ) → ENNReal} (hF : Measurable F) :
    ∫⁻ z, F z ∂noiseOf N = ∫⁻ a, ∫⁻ w, F (consSeq a w) ∂noiseOf (shiftN N) ∂(N 0 : Measure ℝ) := by
  conv_lhs => rw [← map_consSeq_noiseOf N]
  rw [lintegral_map hF measurable_consSeq]
  exact lintegral_prod (fun p : ℝ × (ℕ → ℝ) => F (consSeq p.1 p.2)) (hF.comp measurable_consSeq).aemeasurable

/-- The law of the noise of round `t`. -/
lemma noiseOf_map_eval (N : NoiseSeq) (t : ℕ) : (noiseOf N).map (fun z : ℕ → ℝ => z t) = N t :=
  Measure.infinitePi_map_eval (fun t => (N t : Measure ℝ)) t

/-- The noises of the rounds are independent. -/
lemma iIndepFun_noiseOf (N : NoiseSeq) {Y : ℕ → ℝ → ℝ} (hY : ∀ t, Measurable (Y t)) :
    iIndepFun (fun t (z : ℕ → ℝ) => Y t (z t)) (noiseOf N) :=
  iIndepFun_infinitePi (P := fun t => (N t : Measure ℝ)) (X := Y) hY

/-! ### Classes of noise sequences -/

/-- A set of noise sequences closed under dropping the first round. -/
def ShiftClosed (C : Set NoiseSeq) : Prop := ∀ N ∈ C, shiftN N ∈ C

/-- The noise sequences whose laws all lie in `K`. -/
def seqIn (K : Set (ProbabilityMeasure ℝ)) : Set NoiseSeq := {N | ∀ t, N t ∈ K}

lemma shiftClosed_seqIn (K : Set (ProbabilityMeasure ℝ)) : ShiftClosed (seqIn K) :=
  fun _ hN t => hN (t + 1)

/-- The `1`-subgaussian laws, in the moment generating function sense (`SubG1` of the frozen statement). -/
def subG1Laws : Set (ProbabilityMeasure ℝ) := {ν | HasSubgaussianMGF id 1 (ν : Measure ℝ)}

/-- The noise class N3: independent rounds, each of its own `1`-subgaussian law. -/
def noiseN3 : Set NoiseSeq := seqIn subG1Laws

lemma shiftClosed_noiseN3 : ShiftClosed noiseN3 := shiftClosed_seqIn _

end BcoDim.Lib.Bandit
