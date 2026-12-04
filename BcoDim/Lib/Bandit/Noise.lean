/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Game
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The noise sequence splits into its first value and an independent copy of itself

`noise` is the law of an i.i.d. `N(0, 1)` sequence. Under it, the first value and the shifted sequence are
independent, of laws `N(0, 1)` and `noise`: `map_consSeq_noise`, and its integral form `lintegral_noise_cons`. Every
one-step recursion of the semantics of a machine (Run.lean) rests on it.
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib.Bandit

/-- Prepend a value to a sequence. -/
def consSeq (a : ℝ) (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => a
  | t + 1 => w t

/-- Drop the first value of a sequence. -/
def tailSeq (z : ℕ → ℝ) : ℕ → ℝ := fun t => z (t + 1)

@[simp] lemma consSeq_zero (a : ℝ) (w : ℕ → ℝ) : consSeq a w 0 = a := rfl

@[simp] lemma consSeq_succ (a : ℝ) (w : ℕ → ℝ) (t : ℕ) : consSeq a w (t + 1) = w t := rfl

@[simp] lemma tailSeq_apply (z : ℕ → ℝ) (t : ℕ) : tailSeq z t = z (t + 1) := rfl

@[simp] lemma tailSeq_consSeq (a : ℝ) (w : ℕ → ℝ) : tailSeq (consSeq a w) = w := rfl

lemma measurable_consSeq : Measurable fun p : ℝ × (ℕ → ℝ) => consSeq p.1 p.2 := by
  rw [measurable_pi_iff]
  intro t
  cases t with
  | zero => exact measurable_fst
  | succ t => exact (measurable_pi_apply t).comp measurable_snd

lemma measurable_tailSeq : Measurable tailSeq :=
  measurable_pi_iff.2 fun t => measurable_pi_apply (t + 1)

/-- The product over a finite set of naturals, split at `0`. -/
lemma prod_split_zero {M : Type*} [CommMonoid M] (s : Finset ℕ) (g : ℕ → M) :
    ∏ i ∈ s, g i = (if 0 ∈ s then g 0 else 1) *
      ∏ i ∈ s.preimage Nat.succ (Nat.succ_injective.injOn), g (i + 1) := by
  classical
  rw [Finset.prod_preimage', ← Finset.prod_filter_mul_prod_filter_not s (fun x => x ∈ Set.range Nat.succ)]
  rw [mul_comm]
  congr 1
  have : s.filter (fun x => ¬ x ∈ Set.range Nat.succ) = s.filter (fun x => x = 0) := by
    ext x
    simp only [Finset.mem_filter, Set.mem_range]
    constructor
    · rintro ⟨hx, h⟩
      refine ⟨hx, ?_⟩
      cases x with
      | zero => rfl
      | succ x => exact absurd ⟨x, rfl⟩ h
    · rintro ⟨hx, rfl⟩
      exact ⟨hx, fun ⟨y, hy⟩ => Nat.succ_ne_zero y hy⟩
  rw [this, Finset.filter_eq' s 0]
  split_ifs <;> simp

/-- Under `N(0, 1) ⊗ noise`, prepending the first value to the second gives `noise`. -/
theorem map_consSeq_noise :
    ((gaussianReal 0 1).prod noise).map (fun p => consSeq p.1 p.2) = noise := by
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
  rw [hpre, Measure.prod_prod, noise, Measure.infinitePi_pi _ (fun i _ => ht (i + 1)),
    prod_split_zero s fun i => gaussianReal 0 1 (t i)]
  split_ifs <;> simp

/-- The integral form: `𝔼 F(z) = 𝔼_a 𝔼_w F(a :: w)` with `a ~ N(0, 1)` and `w ~ noise` independent. -/
theorem lintegral_noise_cons {F : (ℕ → ℝ) → ENNReal} (hF : Measurable F) :
    ∫⁻ z, F z ∂noise = ∫⁻ a, ∫⁻ w, F (consSeq a w) ∂noise ∂(gaussianReal 0 1) := by
  conv_lhs => rw [← map_consSeq_noise]
  rw [lintegral_map hF measurable_consSeq]
  exact lintegral_prod (fun p : ℝ × (ℕ → ℝ) => F (consSeq p.1 p.2)) (hF.comp measurable_consSeq).aemeasurable

end BcoDim.Lib.Bandit
