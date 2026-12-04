/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Learner.Read
public import BcoDim.Anchor.Conc.Bernstein
public import BcoDim.Anchor.Learner.Surrogate
public import BcoDim.Width.Run
public import Mathlib.Analysis.Convex.Integral

@[expose] public section

/-!
# Theorem 4.2 of the paper: common tools

* The freezing lemma for an event (`measure_frozen_le`): if `U` is independent of `m` and `B` is measurable for
  `m ⊗ B`, then `P((ω, U ω) ∈ B) ≤ δ` as soon as every section `{u | (ω, u) ∈ B}` has law at most `δ`. On a setting of
  the anchor's run, with `U = (W_r, Z_r)` and `m = F r` (`frozen_le`); events read on the tuple of the state before
  round `r` are measurable for `F r ⊗ B` (`measurableSet_frozen_state`).
* `Σ ⪯ 2 c² I` gives `‖A y‖ ≤ 2^{1/2} c ‖y‖` (`norm_A_le_of_stabAB`).
* The level of a cloud: a Lipschitz loss of the play is integrable (`integrable_lip_play`), the level is at least
  the loss at the centre for a convex loss (`le_cloudMean`, Jensen), and it moves by at most
  `‖μ' - μ‖ + ‖A' - A‖ d^{1/2}` between two clouds (`abs_cloudMean_sub_le`).
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace ENNReal NNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Anchor

open BcoDim.Width

variable {d : ℕ}

/-! ## The freezing lemma for events -/

section Frozen

variable {Ω β : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace β]

/-- **The freezing lemma for an event.** For `U` independent of `m ≤ m0` and `B` measurable for `m ⊗ B`, if every
section of `B` has law at most `δ`, then `P((ω, U ω) ∈ B) ≤ δ`. -/
theorem measure_frozen_le (hm : m ≤ m0) {U : Ω → β} (hU : Measurable U)
    (hind : Indep m (MeasurableSpace.comap U inferInstance) μ) {B : Set (Ω × β)}
    (hB : MeasurableSet[m.prod inferInstance] B) {δ : ℝ≥0∞} (h : ∀ ω, μ.map U {u | (ω, u) ∈ B} ≤ δ) :
    μ {ω | (ω, U ω) ∈ B} ≤ δ := by
  have hF : Measurable[m.prod inferInstance] (B.indicator (1 : Ω × β → ℝ≥0∞)) := by
    let : MeasurableSpace (Ω × β) := m.prod inferInstance
    exact measurable_const.indicator hB
  have hid : @Measurable Ω Ω m0 m id := measurable_id'' hm
  have hpair : @Measurable Ω (Ω × β) m0 (m.prod inferInstance) (fun ω ↦ (ω, U ω)) := hid.prodMk hU
  have hS : MeasurableSet {ω | (ω, U ω) ∈ B} := hpair hB
  have e1 : μ {ω | (ω, U ω) ∈ B} = ∫⁻ ω, B.indicator 1 (ω, U ω) ∂μ := by
    rw [← lintegral_indicator_one hS]
    refine lintegral_congr fun ω => ?_
    simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
  rw [e1, Conc.lintegral_freeze hm hU hind hF]
  calc ∫⁻ ω, ∫⁻ u, B.indicator 1 (ω, u) ∂(μ.map U) ∂μ ≤ ∫⁻ _ω, δ ∂μ := by
        refine lintegral_mono fun ω => ?_
        have e2 : (fun u => B.indicator (1 : Ω × β → ℝ≥0∞) (ω, u)) = {u | (ω, u) ∈ B}.indicator 1 := by
          funext u
          simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
        rw [e2]
        exact (lintegral_indicator_one_le _).trans (h ω)
    _ = δ := by rw [lintegral_const, measure_univ, mul_one]

end Frozen

/-- An event read on the tuple of an `m`-measurable state and the randomness of the round is measurable for
`m ⊗ B`. -/
theorem measurableSet_frozen_state {Ω : Type*} {m : MeasurableSpace Ω} {st : Ω → LGState d}
    (hst : Measurable[m] (fun ω => LGState.tup (st ω))) {C : Set (Tup d × (Euc d × ℝ))} (hC : MeasurableSet C) :
    MeasurableSet[m.prod inferInstance] {x : Ω × (Euc d × ℝ) | (LGState.tup (st x.1), x.2) ∈ C} := by
  have h1 : Measurable[m.prod inferInstance] (fun x : Ω × (Euc d × ℝ) => (LGState.tup (st x.1), x.2)) :=
    (hst.comp (@measurable_fst Ω (Euc d × ℝ) m _)).prodMk (@measurable_snd Ω (Euc d × ℝ) m _)
  exact h1 hC

/-- The freezing lemma on a setting of the anchor's run, for the randomness `U_r = (W_r, Z_r)` of round `r`. -/
theorem frozen_le {Ω : Type*} [MeasurableSpace Ω] (G : LGSettingN d Ω) (r : ℕ) {B : Set (Ω × (Euc d × ℝ))}
    (hB : MeasurableSet[(G.F r).prod inferInstance] B) {δ : ℝ≥0∞} (h : ∀ ω, nuN d (G.N r) {q | (ω, q) ∈ B} ≤ δ) :
    G.P {ω | (ω, LGSettingWN.U G r ω) ∈ B} ≤ δ := by
  have := G.isProb
  refine measure_frozen_le (G.F.le r) ((LGSettingWN.measurable_U G r).mono (G.F.le (r + 1)) le_rfl)
    (LGSettingWN.indep_U G r) hB fun ω => ?_
  rw [LGSettingWN.map_U]
  exact h ω

/-! ## The factor of a stable cloud -/

/-- `Σ ⪯ 2 c² I` in the form of `StabAB` gives `‖A y‖ ≤ 2^{1/2} c ‖y‖`. -/
theorem norm_A_le_of_stabAB {A : L d} {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ x, ‖ContinuousLinearMap.adjoint A x‖ ^ 2 ≤ 2 * c ^ 2 * ‖x‖ ^ 2) (y : Euc d) :
    ‖A y‖ ≤ √2 * c * ‖y‖ := by
  have hAt : ∀ v, ‖ContinuousLinearMap.adjoint A v‖ ≤ √2 * c * ‖v‖ := fun v => by
    have h2 : (√2 * c * ‖v‖) ^ 2 = 2 * c ^ 2 * ‖v‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    have hpos : 0 ≤ √2 * c * ‖v‖ := by positivity
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hpos two_ne_zero).mp (by rw [h2]; exact hA v)
  have h1 : ‖A y‖ ^ 2 = ⟪ContinuousLinearMap.adjoint A (A y), y⟫ := by
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  have h2 : ⟪ContinuousLinearMap.adjoint A (A y), y⟫ ≤ ‖ContinuousLinearMap.adjoint A (A y)‖ * ‖y‖ :=
    real_inner_le_norm _ _
  have h3 := hAt (A y)
  rcases eq_or_lt_of_le (norm_nonneg (A y)) with h0 | h0
  · rw [← h0]; positivity
  · have h4 : ‖A y‖ * ‖A y‖ ≤ (√2 * c * ‖y‖) * ‖A y‖ := by
      have := mul_le_mul_of_nonneg_right h3 (norm_nonneg y)
      nlinarith
    exact le_of_mul_le_mul_right h4 h0

/-! ## The level of a cloud -/

theorem integrable_lip_play {K : ℝ≥0} {φ : Euc d → ℝ} (hφ : LipschitzWith K φ) (μ : Euc d) (A : L d) :
    Integrable (fun w => φ (μ + A w)) (gam d) := by
  set B := (|φ 0| + K) * (1 + ‖μ‖ + ‖A‖)
  refine Integrable.mono' ((integrable_one_add_norm_pow (d := d) 1).const_mul B) ?_
    (Filter.Eventually.of_forall fun g => ?_)
  · exact (continuous_comp_affine hφ μ A).aestronglyMeasurable
  · rw [Real.norm_eq_abs, pow_one]
    exact lip_comp_growth hφ μ A g

/-- **Jensen** for the cloud: `φ(μ) ≤ F = E φ(μ + A W)` for a convex Lipschitz loss. -/
theorem le_cloudMean {K : ℝ≥0} {φ : Euc d → ℝ} (hφc : ConvexOn ℝ Set.univ φ) (hφ : LipschitzWith K φ)
    (s : LGState d) : φ s.mu ≤ cloudMean φ s := by
  have hid : Integrable (fun w : Euc d => w) (gam d) := by
    have h := integrable_norm_pow_gam (d := d) 1
    simp only [pow_one] at h
    exact (integrable_norm_iff (by fun_prop)).1 h
  have hAi : Integrable (fun w : Euc d => s.A w) (gam d) := s.A.integrable_comp hid
  have hfi : Integrable (fun w : Euc d => s.mu + s.A w) (gam d) := (integrable_const _).add hAi
  have hmean : ∫ w, (s.mu + s.A w) ∂(gam d) = s.mu := by
    rw [integral_add (integrable_const _) hAi, integral_const, s.A.integral_comp_comm hid]
    simp [gam]
  have hJ := hφc.map_integral_le hφ.continuous.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hfi (integrable_lip_play hφ s.mu s.A)
  rw [hmean] at hJ
  exact hJ

/-- Two clouds of a `1`-Lipschitz loss: `|F' - F| ≤ ‖μ' - μ‖ + ‖A' - A‖ d^{1/2}`. -/
theorem abs_cloudMean_sub_le {φ : Euc d → ℝ} (hφ : LipschitzWith 1 φ) (s s' : LGState d) :
    |cloudMean φ s' - cloudMean φ s| ≤ ‖s'.mu - s.mu‖ + ‖s'.A - s.A‖ * √(d : ℝ) := by
  have h1 := integrable_lip_play hφ s'.mu s'.A
  have h2 := integrable_lip_play hφ s.mu s.A
  have hn : Integrable (fun w : Euc d => ‖w‖) (gam d) := by
    simpa using integrable_norm_pow_gam (d := d) 1
  have hpt : ∀ w : Euc d, |φ (s'.mu + s'.A w) - φ (s.mu + s.A w)| ≤ ‖s'.mu - s.mu‖ + ‖s'.A - s.A‖ * ‖w‖ := by
    intro w
    have h := hφ.dist_le_mul (s'.mu + s'.A w) (s.mu + s.A w)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at h
    refine h.trans ?_
    have e : s'.mu + s'.A w - (s.mu + s.A w) = (s'.mu - s.mu) + (s'.A - s.A) w := by
      rw [sub_apply]; abel
    rw [e]
    have hop : ‖(s'.A - s.A) w‖ ≤ ‖s'.A - s.A‖ * ‖w‖ := (s'.A - s.A).le_opNorm w
    calc ‖s'.mu - s.mu + (s'.A - s.A) w‖ ≤ ‖s'.mu - s.mu‖ + ‖(s'.A - s.A) w‖ := norm_add_le _ _
      _ ≤ ‖s'.mu - s.mu‖ + ‖s'.A - s.A‖ * ‖w‖ := by linarith
  have e : cloudMean φ s' - cloudMean φ s = ∫ w, (φ (s'.mu + s'.A w) - φ (s.mu + s.A w)) ∂(gam d) := by
    rw [integral_sub h1 h2]
    simp only [cloudMean, LGState.play]
  rw [e]
  calc |∫ w, (φ (s'.mu + s'.A w) - φ (s.mu + s.A w)) ∂(gam d)|
      ≤ ∫ w, |φ (s'.mu + s'.A w) - φ (s.mu + s.A w)| ∂(gam d) := abs_integral_le_integral_abs
    _ ≤ ∫ w, (‖s'.mu - s.mu‖ + ‖s'.A - s.A‖ * ‖w‖) ∂(gam d) :=
        integral_mono (h1.sub h2).abs ((integrable_const _).add (hn.const_mul _)) hpt
    _ = ‖s'.mu - s.mu‖ + ‖s'.A - s.A‖ * ∫ w, ‖w‖ ∂(gam d) := by
        rw [integral_add (integrable_const _) (hn.const_mul _), integral_const, integral_const_mul]
        simp
    _ ≤ ‖s'.mu - s.mu‖ + ‖s'.A - s.A‖ * √(d : ℝ) := by
        gcongr
        exact integral_norm_le_sqrt

end BcoDim.Anchor
