/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.SpecIChain
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# A chain driven by independent inputs

Proofs of the statements of `BcoDim.Lib.StochApprox.SpecIChain`.

* `iCons a ξ`: the input sequence `a, ξ 0, ξ 1, ...`; the chain from `x` on `iCons a ξ` is the chain from `G x a` on
  `ξ`, one step later (`iChain_iCons`).
* `map_iCons_iLaw`: under `Q 0 ⊗ iLaw (iShift Q)`, `iCons` has the law `iLaw Q` (the product law is determined by its
  cylinders, `Measure.eq_infinitePi`); `lintegral_iLaw_cons` is its integral form.
* `iChain_measurable : IChainMeasSpec`, by induction on the number of steps.
* `lintegral_iChain_step : IChainStepLintegralSpec`, by induction on the step: the first input is integrated out by
  `lintegral_iLaw_cons`, and the rest is the statement one step earlier for the shifted laws.
* `integral_iChain_step : IChainStepIntegralSpec`, from the lower-integral form applied to `H + C ≥ 0`.
* `lintegral_iChain_pot : IChainPotSpec`, by induction through the step lemma.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace BcoDim.Lib

variable {S Ξ : Type*}

/-- The input sequence `a, ξ 0, ξ 1, ...`. -/
def iCons (a : Ξ) (ξ : ℕ → Ξ) : ℕ → Ξ
  | 0 => a
  | n + 1 => ξ n

instance [MeasurableSpace Ξ] (Q : ℕ → ProbabilityMeasure Ξ) : IsProbabilityMeasure (iLaw Q) := by
  unfold iLaw; infer_instance

/-- The chain one step later is the chain from the first step, on the remaining inputs. -/
theorem iChain_succ' (G : S → Ξ → S) (x : S) (ξ : ℕ → Ξ) (n : ℕ) :
    iChain G x ξ (n + 1) = iChain G (G x (ξ 0)) (fun k => ξ (k + 1)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iChain, ih]; rfl

theorem iChain_iCons (G : S → Ξ → S) (x : S) (a : Ξ) (ξ : ℕ → Ξ) (n : ℕ) :
    iChain G x (iCons a ξ) (n + 1) = iChain G (G x a) ξ n := by
  rw [iChain_succ']; rfl

variable [MeasurableSpace Ξ]

/-- The laws of the steps after the first. -/
def iShift (Q : ℕ → ProbabilityMeasure Ξ) : ℕ → ProbabilityMeasure Ξ := fun n => Q (n + 1)

theorem measurable_iCons : Measurable fun p : Ξ × (ℕ → Ξ) => iCons p.1 p.2 := by
  refine measurable_pi_iff.2 fun n => ?_
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

private lemma prod_split_zero' {M : Type*} [CommMonoid M] (s : Finset ℕ) (g : ℕ → M) :
    ∏ i ∈ s, g i = (if 0 ∈ s then g 0 else 1) *
      ∏ i ∈ s.preimage Nat.succ (Nat.succ_injective.injOn), g (i + 1) := by
  classical
  have hs : s = (s.filter (· = 0)) ∪ (s.filter (· ≠ 0)) := (Finset.filter_union_filter_not_eq _ s).symm
  conv_lhs => rw [hs, Finset.prod_union (Finset.disjoint_filter_filter_not _ _ _)]
  congr 1
  · split_ifs with h0
    · have : s.filter (· = 0) = {0} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ h0, h⟩⟩
      rw [this, Finset.prod_singleton]
    · have : s.filter (· = 0) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        exact fun hi h => h0 (h ▸ hi)
      rw [this, Finset.prod_empty]
  · refine Finset.prod_bij (fun i hi => i - 1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter] at hi
      simp only [Finset.mem_preimage]
      rw [Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi.2)]
      exact hi.1
    · intro i hi j hj h
      simp only [Finset.mem_filter] at hi hj
      omega
    · intro j hj
      refine ⟨j + 1, ?_, by simp⟩
      simp only [Finset.mem_preimage, Nat.succ_eq_add_one] at hj
      simp only [Finset.mem_filter]
      exact ⟨hj, by omega⟩
    · intro i hi
      simp only [Finset.mem_filter] at hi
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi.2)]

/-- Under `Q 0 ⊗ iLaw (iShift Q)`, prepending the first input gives `iLaw Q`. -/
theorem map_iCons_iLaw (Q : ℕ → ProbabilityMeasure Ξ) :
    (((Q 0 : Measure Ξ)).prod (iLaw (iShift Q))).map (fun p => iCons p.1 p.2) = iLaw Q := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hpi : MeasurableSet (Set.pi (↑s : Set ℕ) t) :=
    MeasurableSet.pi s.countable_toSet fun i _ => ht i
  rw [Measure.map_apply measurable_iCons hpi]
  have hpre : (fun p : Ξ × (ℕ → Ξ) => iCons p.1 p.2) ⁻¹' Set.pi (↑s : Set ℕ) t =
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
      | zero => show a ∈ t 0; simpa [hi] using h0
      | succ i => exact h1 i hi
  rw [hpre, Measure.prod_prod, iLaw, Measure.infinitePi_pi _ (fun i _ => ht (i + 1)),
    prod_split_zero' s fun i => (Q i : Measure Ξ) (t i)]
  split_ifs <;> simp [iShift]

/-- The integral form: `∫ F dQ = ∫_a ∫_ξ F(a :: ξ)` with `a ∼ Q 0` and `ξ ∼ iLaw (iShift Q)`. -/
theorem lintegral_iLaw_cons (Q : ℕ → ProbabilityMeasure Ξ) {F : (ℕ → Ξ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ξ, F ξ ∂iLaw Q = ∫⁻ a, ∫⁻ ξ, F (iCons a ξ) ∂iLaw (iShift Q) ∂(Q 0 : Measure Ξ) := by
  conv_lhs => rw [← map_iCons_iLaw Q]
  rw [lintegral_map hF measurable_iCons]
  exact lintegral_prod (fun p : Ξ × (ℕ → Ξ) => F (iCons p.1 p.2)) (hF.comp measurable_iCons).aemeasurable

/-- The `n`-th input has the law `Q n`. -/
theorem lintegral_iLaw_eval (Q : ℕ → ProbabilityMeasure Ξ) (n : ℕ) {f : Ξ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ξ, f (ξ n) ∂iLaw Q = ∫⁻ a, f a ∂(Q n : Measure Ξ) := by
  have h := (measurePreserving_eval_infinitePi (fun n => (Q n : Measure Ξ)) n)
  rw [← h.map_eq, lintegral_map hf (measurable_pi_apply n)]
  rfl

/-- The chain is measurable in the start and the inputs. -/
theorem iChain_measurable : IChainMeasSpec := by
  intro S Ξ _ _ G hG n
  induction n with
  | zero => exact measurable_fst
  | succ n ih => exact hG.comp (ih.prodMk ((measurable_pi_apply n).comp measurable_snd))

/-- A nonnegative function of `(x_n, ξ_n)` has the mean of its partial mean in `ξ_n`. -/
theorem lintegral_iChain_step : IChainStepLintegralSpec := by
  intro S Ξ _ _ G Q H hG hH x n
  induction n generalizing x Q with
  | zero =>
    have hl := lintegral_iLaw_eval Q 0 (f := fun a => H (x, a)) (hH.comp measurable_prodMk_left)
    simp only [iChain]
    rw [hl, lintegral_const, measure_univ, mul_one]
  | succ n ih =>
    have hm := iChain_measurable S Ξ G hG
    have hF1 : Measurable fun ξ : ℕ → Ξ => H (iChain G x ξ (n + 1), ξ (n + 1)) :=
      hH.comp (((hm (n + 1)).comp (measurable_const.prodMk measurable_id)).prodMk (measurable_pi_apply _))
    have hF2 : Measurable fun ξ : ℕ → Ξ => ∫⁻ a, H (iChain G x ξ (n + 1), a) ∂(Q (n + 1) : Measure Ξ) := by
      have : Measurable fun p : (ℕ → Ξ) × Ξ => H (iChain G x p.1 (n + 1), p.2) :=
        hH.comp ((((hm (n + 1)).comp (measurable_const.prodMk measurable_id)).comp measurable_fst).prodMk
          measurable_snd)
      exact this.lintegral_prod_right'
    rw [lintegral_iLaw_cons Q hF1, lintegral_iLaw_cons Q hF2]
    refine lintegral_congr fun a => ?_
    simp only [iChain_iCons]
    exact ih (iShift Q) (G x a)

/-- A bounded function of `(x_n, ξ_n)` has the mean of its partial mean in `ξ_n`. -/
theorem integral_iChain_step : IChainStepIntegralSpec := by
  intro S Ξ _ _ G Q H C hG hH hC x n
  have hm := iChain_measurable S Ξ G hG n
  -- the shifted function `H + C` is nonnegative and bounded
  set H' : S × Ξ → ℝ := fun y => H y + C
  have hH'0 : ∀ y, 0 ≤ H' y := fun y => by have := (abs_le.1 (hC y)).1; simp only [H']; linarith
  have hH'le : ∀ y, H' y ≤ 2 * C := fun y => by have := (abs_le.1 (hC y)).2; simp only [H']; linarith
  have hH'm : Measurable H' := hH.add measurable_const
  have hstep := lintegral_iChain_step S Ξ G Q (fun y => ENNReal.ofReal (H' y)) hG
    (ENNReal.measurable_ofReal.comp hH'm) x n
  have hA : Measurable fun ξ : ℕ → Ξ => (iChain G x ξ n, ξ n) :=
    (hm.comp (measurable_const.prodMk measurable_id)).prodMk (measurable_pi_apply n)
  have hB : Measurable fun p : (ℕ → Ξ) × Ξ => (iChain G x p.1 n, p.2) :=
    ((hm.comp (measurable_const.prodMk measurable_id)).comp measurable_fst).prodMk measurable_snd
  have hbdd : ∀ y, ‖H' y‖ ≤ 2 * C := fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hH'0 y)]; exact hH'le y
  have hint1 : Integrable (fun ξ : ℕ → Ξ => H' (iChain G x ξ n, ξ n)) (iLaw Q) :=
    Integrable.of_bound (hH'm.comp hA).aestronglyMeasurable (2 * C) (Filter.Eventually.of_forall fun ξ => hbdd _)
  have hinner : ∀ ξ : ℕ → Ξ, ∫ a, H' (iChain G x ξ n, a) ∂(Q n : Measure Ξ) =
      (∫⁻ a, ENNReal.ofReal (H' (iChain G x ξ n, a)) ∂(Q n : Measure Ξ)).toReal := fun ξ =>
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun a => hH'0 _)
      (hH'm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hin_nn : ∀ ξ : ℕ → Ξ, 0 ≤ ∫ a, H' (iChain G x ξ n, a) ∂(Q n : Measure Ξ) := fun ξ =>
    integral_nonneg fun a => hH'0 _
  have hin_m : Measurable fun ξ : ℕ → Ξ => ∫ a, H' (iChain G x ξ n, a) ∂(Q n : Measure Ξ) :=
    (StronglyMeasurable.integral_prod_right' (f := fun p : (ℕ → Ξ) × Ξ => H' (iChain G x p.1 n, p.2))
      (hH'm.comp hB).stronglyMeasurable).measurable
  have hin_le : ∀ ξ : ℕ → Ξ, ‖∫ a, H' (iChain G x ξ n, a) ∂(Q n : Measure Ξ)‖ ≤ 2 * C := fun ξ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hin_nn ξ)]
    calc ∫ a, H' (iChain G x ξ n, a) ∂(Q n : Measure Ξ) ≤ ∫ _a, 2 * C ∂(Q n : Measure Ξ) :=
          integral_mono (Integrable.of_bound (hH'm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (2 * C) (Filter.Eventually.of_forall fun a => hbdd _)) (integrable_const _) fun a => hH'le _
      _ = 2 * C := by simp
  have hint2 : Integrable (fun ξ : ℕ → Ξ => ∫ a, H' (iChain G x ξ n, a) ∂(Q n : Measure Ξ)) (iLaw Q) :=
    Integrable.of_bound hin_m.aestronglyMeasurable (2 * C) (Filter.Eventually.of_forall hin_le)
  have key : ∫ ξ, H' (iChain G x ξ n, ξ n) ∂iLaw Q =
      ∫ ξ, ∫ a, H' (iChain G x ξ n, a) ∂(Q n : Measure Ξ) ∂iLaw Q := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ξ => hH'0 _)
      (hH'm.comp hA).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hin_nn) hin_m.aestronglyMeasurable, hstep]
    congr 1
    refine lintegral_congr fun ξ => ?_
    rw [hinner ξ, ENNReal.ofReal_toReal]
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun a => ENNReal.ofReal_le_ofReal (hH'le _)) ?_)
    simp only [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  have e1 : ∫ ξ, H' (iChain G x ξ n, ξ n) ∂iLaw Q = ∫ ξ, H (iChain G x ξ n, ξ n) ∂iLaw Q + C := by
    simp only [H']
    rw [integral_add (hint1.sub (integrable_const C) |>.congr (Filter.Eventually.of_forall fun ξ => by
      simp [H'])) (integrable_const C)]
    simp
  have e2 : ∀ ξ : ℕ → Ξ, ∫ a, H' (iChain G x ξ n, a) ∂(Q n : Measure Ξ) =
      ∫ a, H (iChain G x ξ n, a) ∂(Q n : Measure Ξ) + C := fun ξ => by
    simp only [H']
    have hi : Integrable (fun a => H (iChain G x ξ n, a)) (Q n : Measure Ξ) :=
      Integrable.of_bound (hH.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hC _)
    rw [integral_add hi (integrable_const C)]
    simp
  simp_rw [e2] at key hint2
  rw [e1, integral_add (hint2.sub (integrable_const C) |>.congr (Filter.Eventually.of_forall fun ξ => by simp))
    (integrable_const C)] at key
  simpa using key

/-- The potential bound along the chain. -/
theorem lintegral_iChain_pot : IChainPotSpec := by
  intro S Ξ _ _ G Q Φ α c hG hΦ hstep x n
  induction n with
  | zero => simp [iChain]
  | succ n ih =>
    have h1 := lintegral_iChain_step S Ξ G Q (fun y => Φ (G y.1 y.2)) hG (hΦ.comp hG) x n
    have hm := iChain_measurable S Ξ G hG n
    have hΦn : Measurable fun ξ : ℕ → Ξ => Φ (iChain G x ξ n) := hΦ.comp (hm.comp (measurable_const.prodMk measurable_id))
    calc ∫⁻ ξ, Φ (iChain G x ξ (n + 1)) ∂iLaw Q
        = ∫⁻ ξ, ∫⁻ a, Φ (G (iChain G x ξ n) a) ∂(Q n : Measure Ξ) ∂iLaw Q := h1
      _ ≤ ∫⁻ ξ, (α * Φ (iChain G x ξ n) + c) ∂iLaw Q := lintegral_mono fun ξ => hstep n _
      _ = α * ∫⁻ ξ, Φ (iChain G x ξ n) ∂iLaw Q + c := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hΦn, lintegral_const, measure_univ,
            mul_one]
      _ ≤ α * (α ^ n * Φ x + c * ∑ k ∈ Finset.range n, α ^ k) + c := by gcongr
      _ = α ^ (n + 1) * Φ x + c * ∑ k ∈ Finset.range (n + 1), α ^ k := by
          rw [Finset.sum_range_succ', pow_zero]
          simp_rw [pow_succ]
          rw [← Finset.sum_mul]
          ring

end BcoDim.Lib
