/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Stage.Item5.Cftp
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

@[expose] public section

/-!
# Item 5 of Lemma 5.6 of the paper: uniqueness of the invariant law of a random contraction

For a random `ρ`-contraction `F` (`RContr`) and a bounded `C`-Lipschitz test function `G`, the averaged function
`Q G (a) = ∫ G(F(a, ξ)) dν(ξ)` is bounded and `ρC`-Lipschitz (`qop_bl`), and `∫ G dμ = ∫ Q G dμ` under an invariant
`μ` (`integral_qop`). Iterating, two invariant probability laws `μ₁`, `μ₂` with first moments `M₁`, `M₂` satisfy
`‖∫ G dμ₁ - ∫ G dμ₂‖ ≤ ρ^k C (M₁ + M₂)` for every `k`, so they give the same integral to every bounded Lipschitz
function, in particular to `exp(i L(·))`: `μ₁ = μ₂` (`invariant_unique`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped ENNReal

namespace BcoDim.Oct30.Stage

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X]
variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- `G` is bounded by `1` and `C`-Lipschitz. -/
def BLip (C : ℝ) (G : X → ℂ) : Prop := (∀ a, ‖G a‖ ≤ 1) ∧ ∀ a b, ‖G a - G b‖ ≤ C * ‖a - b‖

/-- The averaged test function `Q G (a) = ∫ G(F(a, ξ)) dν(ξ)`. -/
noncomputable def qop (F : X → Ξ → X) (ν : Measure Ξ) (G : X → ℂ) (a : X) : ℂ := ∫ ξ, G (F a ξ) ∂ν

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X] in
theorem BLip.continuous {C : ℝ} {G : X → ℂ} (hC : 0 ≤ C) (hG : BLip C G) : Continuous G :=
  (LipschitzWith.of_dist_le_mul fun a b => by
    rw [dist_eq_norm, dist_eq_norm]
    exact (hG.2 a b).trans (le_of_eq (by rw [Real.coe_toNNReal _ hC])) :
    LipschitzWith C.toNNReal G).continuous

namespace RContr

variable {F : X → Ξ → X} {ρ : ℝ} (h : RContr F ρ) (ν : Measure Ξ) [IsProbabilityMeasure ν]
include h

theorem integrable_comp_left {C : ℝ} {G : X → ℂ} (hC : 0 ≤ C) (hG : BLip C G) (a : X) :
    Integrable (fun ξ => G (F a ξ)) ν :=
  Integrable.of_bound ((hG.continuous hC).measurable.comp (h.measurable_right a)).aestronglyMeasurable 1
    (Eventually.of_forall fun _ => hG.1 _)

theorem qop_bl {C : ℝ} {G : X → ℂ} (hC : 0 ≤ C) (hG : BLip C G) : BLip (ρ * C) (qop F ν G) := by
  constructor
  · intro a
    unfold qop
    calc ‖∫ ξ, G (F a ξ) ∂ν‖ ≤ 1 * ν.real Set.univ :=
          norm_integral_le_of_norm_le_const (Eventually.of_forall fun _ => hG.1 _)
      _ = 1 := by simp
  · intro a b
    unfold qop
    rw [← integral_sub (h.integrable_comp_left ν hC hG a) (h.integrable_comp_left ν hC hG b)]
    calc ‖∫ ξ, (G (F a ξ) - G (F b ξ)) ∂ν‖ ≤ (ρ * C * ‖a - b‖) * ν.real Set.univ := by
          refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun ξ => ?_)
          calc ‖G (F a ξ) - G (F b ξ)‖ ≤ C * ‖F a ξ - F b ξ‖ := hG.2 _ _
            _ ≤ C * (ρ * ‖a - b‖) := mul_le_mul_of_nonneg_left (h.lip ξ a b) hC
            _ = ρ * C * ‖a - b‖ := by ring
      _ = ρ * C * ‖a - b‖ := by simp

theorem integral_qop {μ : Measure X} [IsProbabilityMeasure μ] (hμ : Invariant F ν μ) {C : ℝ} {G : X → ℂ}
    (hC : 0 ≤ C) (hG : BLip C G) : ∫ a, G a ∂μ = ∫ a, qop F ν G a ∂μ := by
  refine integral_invariant h.meas hμ (hG.continuous hC).aestronglyMeasurable ?_
  exact Integrable.of_bound ((hG.continuous hC).measurable.comp h.meas).aestronglyMeasurable 1
    (Eventually.of_forall fun _ => hG.1 _)

omit h in
theorem norm_integral_sub_le {μ : Measure X} [IsProbabilityMeasure μ] (hm : Integrable (fun a => ‖a‖) μ)
    {C : ℝ} {G : X → ℂ} (hC : 0 ≤ C) (hG : BLip C G) :
    ‖∫ a, G a ∂μ - G 0‖ ≤ C * ∫ a, ‖a‖ ∂μ := by
  have hi : Integrable G μ := Integrable.of_bound (hG.continuous hC).aestronglyMeasurable 1
    (Eventually.of_forall fun a => hG.1 a)
  have e : ∫ a, G a ∂μ - G 0 = ∫ a, (G a - G 0) ∂μ := by
    rw [integral_sub hi (integrable_const _), integral_const]
    simp
  rw [e, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hm.const_mul C) (Eventually.of_forall fun a => ?_)
  simpa using hG.2 a 0

theorem norm_integral_sub_integral_le {μ₁ μ₂ : Measure X} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : Invariant F ν μ₁) (h₂ : Invariant F ν μ₂) (hm₁ : Integrable (fun a => ‖a‖) μ₁)
    (hm₂ : Integrable (fun a => ‖a‖) μ₂) :
    ∀ k : ℕ, ∀ C : ℝ, ∀ G : X → ℂ, 0 ≤ C → BLip C G →
      ‖∫ a, G a ∂μ₁ - ∫ a, G a ∂μ₂‖ ≤ ρ ^ k * C * (∫ a, ‖a‖ ∂μ₁ + ∫ a, ‖a‖ ∂μ₂)
  | 0, C, G, hC, hG => by
      have e1 := norm_integral_sub_le hm₁ hC hG
      have e2 := norm_integral_sub_le hm₂ hC hG
      calc ‖∫ a, G a ∂μ₁ - ∫ a, G a ∂μ₂‖ = ‖(∫ a, G a ∂μ₁ - G 0) - (∫ a, G a ∂μ₂ - G 0)‖ := by
            congr 1; ring
        _ ≤ ‖∫ a, G a ∂μ₁ - G 0‖ + ‖∫ a, G a ∂μ₂ - G 0‖ := norm_sub_le _ _
        _ ≤ C * ∫ a, ‖a‖ ∂μ₁ + C * ∫ a, ‖a‖ ∂μ₂ := add_le_add e1 e2
        _ = _ := by ring
  | k + 1, C, G, hC, hG => by
      have ih := norm_integral_sub_integral_le h₁ h₂ hm₁ hm₂ k (ρ * C) (qop F ν G)
        (mul_nonneg h.ρ_pos.le hC) (h.qop_bl ν hC hG)
      rw [h.integral_qop ν h₁ hC hG, h.integral_qop ν h₂ hC hG]
      calc _ ≤ ρ ^ k * (ρ * C) * (∫ a, ‖a‖ ∂μ₁ + ∫ a, ‖a‖ ∂μ₂) := ih
        _ = _ := by ring

/-- Uniqueness of the invariant law of a random contraction. -/
theorem invariant_unique {μ₁ μ₂ : Measure X} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : Invariant F ν μ₁) (h₂ : Invariant F ν μ₂) (hm₁ : Integrable (fun a => ‖a‖) μ₁)
    (hm₂ : Integrable (fun a => ‖a‖) μ₂) : μ₁ = μ₂ := by
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  set G : X → ℂ := fun a => exp (L a * I)
  have hG : BLip ‖L‖ G := by
    refine ⟨fun a => by simp [G, norm_exp_ofReal_mul_I], fun a b => ?_⟩
    have e : G a - G b = G b * (exp (I * ((L a - L b : ℝ) : ℂ)) - 1) := by
      simp only [G, mul_sub, ← Complex.exp_add, mul_one]
      congr 2
      push_cast
      ring
    rw [e, norm_mul]
    have h1 : ‖G b‖ = 1 := by simp [G, norm_exp_ofReal_mul_I]
    rw [h1, one_mul]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, ← map_sub]
    exact L.le_opNorm (a - b)
  have hk := h.norm_integral_sub_integral_le ν h₁ h₂ hm₁ hm₂
  have hlim : Tendsto (fun k : ℕ => ρ ^ k * ‖L‖ * (∫ a, ‖a‖ ∂μ₁ + ∫ a, ‖a‖ ∂μ₂)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one h.ρ_pos.le h.ρ_lt).mul_const
      (‖L‖ * (∫ a, ‖a‖ ∂μ₁ + ∫ a, ‖a‖ ∂μ₂))
    simpa [mul_assoc] using this
  have h0 : ‖∫ a, G a ∂μ₁ - ∫ a, G a ∂μ₂‖ ≤ 0 :=
    ge_of_tendsto hlim (Eventually.of_forall fun k => hk k ‖L‖ G (norm_nonneg _) hG)
  rw [charFunDual_apply, charFunDual_apply]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

end RContr

end BcoDim.Oct30.Stage
