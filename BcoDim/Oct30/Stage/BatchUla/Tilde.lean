/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Stage.BatchUla.Chain
public import BcoDim.Oct30.Stage.BatchUla.Bill
public import BcoDim.Oct30.Stage.BatchUla.Cost

@[expose] public section

/-!
# Lemma 5.6 of the paper, item 3: the chain with the exact gradient

The chain `x̃` of item 3 runs on the same randomness as the stage but moves with the
exact gradient of `f̂` in place of the antithetic estimate: `x̃' = (1 - a) x̃ - h ∇f̂(c + x̃) - h N`, `N` the part of
the batch estimate due to the noise of the observations. The noise cancels in the difference:
`x' - x̃' = (F(x) - F(x̃)) - (h/B₀) Σ_j (X(W_j) - ∇f̂(c + x))`, `F` the drift map of item 1, a
`(1 - a)`-contraction (Contract.lean). So `E ‖x_m - x̃_m‖² ≤ V₀ = h² V/(B₀ (1 - (1 - a)²))` with
`V ≥ E ‖X - ∇f̂‖²`, and the second-half means satisfy the same bound: the joint path carries a ghost sum `Q` of the
squared distances of the second half, with `‖S - S̃‖² ≤ (k - burn) Q` on every path
and `E Q ≤ (k - burn) V₀`. Finally `V₀ ≤ η γ V`
(`tildeV0_le`), the bound of item 3.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Oct30.Stage

open BcoDim.Oct30 BcoDim.Oct30.Count BcoDim.Oct30.Machine

section PathInv

variable {Q Ξ : Type} (S : Q → Ξ → Q)

/-- An invariant of the steps holds along every path. -/
theorem pathMap_inv {I : Q → Prop} (hI : ∀ q ξ, I q → I (S q ξ)) :
    ∀ (m : ℕ) (q : Q) (ω : Fin m → Ξ), I q → I (pathMap S m q ω)
  | 0, _, _, h => h
  | m + 1, q, ω, h => hI _ _ (pathMap_inv hI m q (Fin.init ω) h)

/-- A map that intertwines two step maps intertwines their paths. -/
theorem pathMap_semiconj {Q' : Type} (S' : Q' → Ξ → Q') (π : Q → Q') (hπ : ∀ q ξ, π (S q ξ) = S' (π q) ξ) :
    ∀ (m : ℕ) (q : Q) (ω : Fin m → Ξ), π (pathMap S m q ω) = pathMap S' m (π q) ω
  | 0, _, _ => rfl
  | m + 1, q, ω => by
    simp only [pathMap]
    rw [hπ, pathMap_semiconj S' π hπ m q (Fin.init ω)]

theorem pathMap_succ_count : ∀ (m k : ℕ) (ω : Fin m → Ξ), pathMap (fun k (_ : Ξ) => k + 1) m k ω = k + m
  | 0, _, _ => rfl
  | m + 1, k, ω => by
    simp only [pathMap]
    rw [pathMap_succ_count m k (Fin.init ω)]
    omega

end PathInv

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

section Pi

variable {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]

omit [MeasurableSpace E] [BorelSpace E] in
/-- `E ‖A - c Σ_j Y_j‖² = ‖A‖² + c² k E ‖Y‖²` for `k` i.i.d. centred square-integrable vectors. -/
theorem integral_norm_sub_smul_sum_pi {Y : α → E} (hY : Integrable Y μ)
    (hY2 : Integrable (fun a => ‖Y a‖ ^ 2) μ) (h0 : ∫ a, Y a ∂μ = 0) (A : E) (c : ℝ) (k : ℕ) :
    Integrable (fun ω : Fin k → α => ‖A - c • ∑ j, Y (ω j)‖ ^ 2) (Measure.pi fun _ => μ) ∧
      ∫ ω, ‖A - c • ∑ j, Y (ω j)‖ ^ 2 ∂(Measure.pi fun _ : Fin k => μ) =
        ‖A‖ ^ 2 + c ^ 2 * (k * ∫ a, ‖Y a‖ ^ 2 ∂μ) := by
  set ν := Measure.pi fun _ : Fin k => μ
  have hAY : Integrable (fun a => ⟪A, Y a⟫) μ := hY.const_inner A
  have hAY0 : ∫ a, ⟪A, Y a⟫ ∂μ = 0 := by rw [integral_inner hY, h0, inner_zero_right]
  have i1 : Integrable (fun ω : Fin k → α => ∑ j, ⟪A, Y (ω j)⟫) ν :=
    integrable_finsetSum _ fun j _ => integrable_comp_eval_pi μ hAY j
  have i2 : Integrable (fun ω : Fin k → α => ‖∑ j, Y (ω j)‖ ^ 2) ν := integrable_norm_sq_sum_pi μ hY hY2 k
  have hfun : (fun ω : Fin k → α => ‖A - c • ∑ j, Y (ω j)‖ ^ 2) =
      fun ω => ‖A‖ ^ 2 - 2 * c * ∑ j, ⟪A, Y (ω j)⟫ + c ^ 2 * ‖∑ j, Y (ω j)‖ ^ 2 := funext fun ω => by
    rw [norm_sub_smul_sq, inner_sum]
  have hI1 : Integrable (fun ω : Fin k → α => ‖A‖ ^ 2 - 2 * c * ∑ j, ⟪A, Y (ω j)⟫) ν :=
    (integrable_const _).sub (i1.const_mul _)
  have hI2 : Integrable (fun ω : Fin k → α => c ^ 2 * ‖∑ j, Y (ω j)‖ ^ 2) ν := i2.const_mul _
  have hI3 : Integrable (fun ω : Fin k → α => 2 * c * ∑ j, ⟪A, Y (ω j)⟫) ν := i1.const_mul _
  refine ⟨hfun ▸ hI1.add hI2, ?_⟩
  rw [hfun, integral_add hI1 hI2, integral_sub (integrable_const _) hI3, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun j _ => integrable_comp_eval_pi μ hAY j, integral_norm_sq_sum_pi μ hY hY2 h0 k]
  simp only [integral_comp_eval_pi μ hAY.aestronglyMeasurable, hAY0, Finset.sum_const_zero, mul_zero, sub_zero,
    integral_const, probReal_univ, one_smul]

end Pi

/-- The hypotheses on one step used by items 3 and 4: `φ` convex and `L`-Lipschitz, the damping `a = 1/T_B` in
`(0, 1]`, and `h L_sm ≤ 2 (1 - a)` for the constant `L_sm = √(2/π) L/s` of item 1. -/
structure StepHyp (P : OctParams) (φ : E → ℝ) (L : ℝ) : Prop where
  L_pos : 0 < L
  lip : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖
  convex : ConvexOn ℝ Set.univ φ
  s_pos : 0 < P.s
  dim : 1 ≤ Module.finrank ℝ E
  B0_pos : 0 < P.B0
  a_pos : 0 < P.TB⁻¹
  a_le : P.TB⁻¹ ≤ 1
  h_pos : 0 < P.h
  hL : P.h * (√(2 / Real.pi) * L / P.s) ≤ 2 * (1 - P.TB⁻¹)
  burn_pos : 0 < burn P

variable (P : OctParams) (φ : E → ℝ)

/-- The joint state: the stage, the chain with the exact gradient, the ghost sum of the squared distances of the
second half. -/
abbrev JState (E : Type) := StState E × StState E × ℝ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_add_sq_le_succ {Δ d : E} {Q : ℝ} {c : ℕ} (hQ : 0 ≤ Q) (hΔ : ‖Δ‖ ^ 2 ≤ c * Q) :
    ‖Δ + d‖ ^ 2 ≤ ((c + 1 : ℕ) : ℝ) * (Q + ‖d‖ ^ 2) := by
  have ht := norm_add_le Δ d
  have ht0 := norm_nonneg (Δ + d)
  have ha := norm_nonneg Δ
  have hb := norm_nonneg d
  have hsq : ‖Δ + d‖ ^ 2 ≤ (‖Δ‖ + ‖d‖) ^ 2 := pow_le_pow_left₀ ht0 ht 2
  push_cast
  rcases Nat.eq_zero_or_pos c with h0 | hpos
  · rw [h0, Nat.cast_zero, zero_mul] at hΔ
    have : ‖Δ‖ = 0 := by nlinarith
    rw [this, zero_add] at hsq
    rw [h0, Nat.cast_zero, zero_add, one_mul]
    linarith
  · have hc : (0 : ℝ) < c := Nat.cast_pos.2 hpos
    have h1 : (c : ℝ) * (‖Δ‖ + ‖d‖) ^ 2 ≤ c * ((c + 1) * (Q + ‖d‖ ^ 2)) := by
      have := mul_le_mul_of_nonneg_left hΔ (by linarith : (0 : ℝ) ≤ c + 1)
      nlinarith [sq_nonneg (‖Δ‖ - c * ‖d‖)]
    have h2 := le_of_mul_le_mul_left h1 hc
    linarith

/-- The bound `V₀ = h² V/(B₀ (1 - (1 - a)²))` on `E ‖x_m - x̃_m‖²`. -/
noncomputable def tildeV0 (V : ℝ) : ℝ := P.h ^ 2 * V / (P.B0 * (1 - (1 - P.TB⁻¹) ^ 2))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `V₀ ≤ η γ V` (`1 - (1 - a)² ≥ a`, `a = h/γ`, `h = B₀ η`). -/
theorem tildeV0_le {L : ℝ} (hS : StepHyp P φ L) (hγ : 0 < P.γ) {V : ℝ} (hV : 0 ≤ V) :
    tildeV0 P V ≤ P.η * P.γ * V := by
  have hB : (0 : ℝ) < P.B0 := Nat.cast_pos.2 hS.B0_pos
  have ha := hS.a_pos
  have ha1 := hS.a_le
  have hd : P.TB⁻¹ ≤ 1 - (1 - P.TB⁻¹) ^ 2 := by nlinarith
  have hd0 : 0 < 1 - (1 - P.TB⁻¹) ^ 2 := lt_of_lt_of_le ha hd
  have hh : P.h = P.B0 * P.η := rfl
  have hη : 0 < P.η := pos_of_mul_pos_right (hh ▸ hS.h_pos) hB.le
  unfold tildeV0
  rw [div_le_iff₀ (mul_pos hB hd0)]
  have e : P.η * P.γ * V * (P.B0 * P.TB⁻¹) = P.h ^ 2 * V := by
    rw [stage_TB_inv P, hh]
    field_simp
  calc P.h ^ 2 * V = P.η * P.γ * V * (P.B0 * P.TB⁻¹) := e.symm
    _ ≤ P.η * P.γ * V * (P.B0 * (1 - (1 - P.TB⁻¹) ^ 2)) := by gcongr

end BcoDim.Oct30.Stage
