/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Stage.Gauss.Transfer
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Lemma 5.6 of the paper, item 2: the bill of a stage

The bill field of the stage hypothesis says: for every `w`, the expected bill of a stage from the centre `y` is at most
`stagePlays P · (f̂(y + w) - ψ⋆ + (3/10)‖w‖²/γ + G/(3 C₀))`.

Item 2 of Lemma 5.6 of the paper, from the one-step facts of Cost.lean, with `a = 1/T_B = h/γ`:

* a step from `x` bills `2 B₀ (f̂(c + x) - ψ⋆)` in expectation, each play being `φ(c + x ± s W)` with
  `W ∼ N(0, I)`;
* the measurement terms `(3/2) h L² + (h/(2B₀))(E ‖X - g‖² + κ² n/2)` are at most `G/(3 C₀)` (`stage_const_le`), with
  `L = (5/2) C_L n^{-1/2}`, `E ‖X - g‖² ≤ 8.5 n L²` (AntiConc/Lemma.lean), `B₀ ≤ n`, `κ ≥ 1` and `432 C_L² ≤ n`;
* the potential `‖x - w‖²/(2h)`, infinite off the centre `y`, rises by at most
  `f̂(y + w) - ψ⋆ + ‖w‖²/(γ(4 - 3a)) + G/(3C₀)` per step, the bill of the step weighted by `1/(2B₀)` included
  (the potential bound of Model/FixedRead.lean); from `x₀ = 0` over `N = 2 M ⌈T/B₀⌉` steps, `hN ≥ 2Mγ` and
  `1/(4M) + 1/(4 - 3a) ≤ 1/44 + 10/37 ≤ 3/10` for `M ≥ 11` and `T_B ≥ 10` (`stage_coef_le`).

`M ≥ 11` follows from `Regime.M_ge` (`M ≥ log(4·10⁴ D/R) > 10`). `T_B ≥ 10` (the interface's own reading of
item 2) and `432 C_L² ≤ n` (the measurement terms; for the anchor's frames, `C_L = √2`, this is `n ≥ 864`) are the
fields `Regime.TB_ge` and `Regime.CL_n`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Oct30.Stage

open BcoDim.Oct30 BcoDim.Oct30.Count BcoDim.Oct30.Machine

section Consts

variable {P : OctParams}

theorem stage_B0_pos (hR : Regime P) : 0 < P.B0 := by
  rw [hR.B0_eq]
  exact Nat.ceil_pos.2 (Real.rpow_pos_of_pos (Nat.cast_pos.2 (by have := hR.pos_n; omega)) _)

theorem stage_B0_le (hR : Regime P) : (P.B0 : ℝ) ≤ P.n := by
  have hn : (1 : ℝ) ≤ P.n := by exact_mod_cast hR.pos_n
  have h1 : (P.n : ℝ) ^ (3 / 4 : ℝ) ≤ P.n :=
    calc (P.n : ℝ) ^ (3 / 4 : ℝ) ≤ (P.n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
      _ = P.n := Real.rpow_one _
  rw [hR.B0_eq]
  exact_mod_cast Nat.ceil_le.2 h1

theorem stage_κ_ge (hR : Regime P) : 1 ≤ P.κ := by
  unfold OctParams.κ
  exact one_le_one_div hR.pos_s hR.s_le

theorem stage_C0_pos (hR : Regime P) : 0 < P.C0 := by linarith [hR.C0_ge.2]

theorem stage_γ_pos (hR : Regime P) : 0 < P.γ := by
  unfold OctParams.γ
  have := hR.pos_R
  have := hR.pos_G
  positivity

theorem stage_η_pos (hR : Regime P) : 0 < P.η := by
  unfold OctParams.η
  have := hR.pos_G
  have := stage_C0_pos hR
  have : 0 < P.κ := by linarith [stage_κ_ge hR]
  have : (0 : ℝ) < P.n := Nat.cast_pos.2 (by have := hR.pos_n; omega)
  positivity

theorem stage_h_pos (hR : Regime P) : 0 < P.h := by
  unfold OctParams.h
  have := stage_η_pos hR
  have : (0 : ℝ) < P.B0 := Nat.cast_pos.2 (stage_B0_pos hR)
  positivity

theorem stage_TB_inv (P : OctParams) : P.TB⁻¹ = P.h / P.γ := by
  unfold OctParams.TB OctParams.T OctParams.h
  rw [div_div, inv_div, mul_comm]

/-- `M ≥ 11`, from `M ≥ log(4·10⁴ D/R)`, `D ≥ R` and `e^{10} < 4·10⁴`. -/
theorem stage_M_ge (hR : Regime P) : 11 ≤ P.M := by
  have hr : 1 ≤ P.r := by
    unfold OctParams.r
    rw [le_div_iff₀ hR.pos_R]
    linarith [hR.R_le_D]
  have he : Real.exp 10 < 40000 := by
    have h2 : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h2]
    calc Real.exp 1 ^ 10 < 2.7182818286 ^ 10 :=
          pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
      _ < 40000 := by norm_num
  have hlog : (10 : ℝ) < Real.log (40000 * P.r) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith
  have hM : (10 : ℝ) < P.M := lt_of_lt_of_le hlog hR.M_ge.2
  have : 10 < P.M := by exact_mod_cast hM
  omega

end Consts

section Constants

/-- The measurement terms in real numbers, with `η = G/(C₀ κ² n)` and `h = B₀ η`. -/
theorem const_le_real {G C0 k2 n B CL V : ℝ} (hG : 0 < G) (hC0 : 0 < C0) (hk2 : 1 ≤ k2) (hn : 1 ≤ n)
    (hB : 0 < B) (hBn : B ≤ n) (hCL : 432 * CL ^ 2 ≤ n) (hV : V ≤ 17 / 2 * n * (25 / 4 * CL ^ 2 / n)) :
    3 / 2 * (B * (G / (C0 * k2 * n))) * (25 / 4 * CL ^ 2 / n) +
        (B * (G / (C0 * k2 * n))) ^ 2 / B * (V + k2 * n / 2) / (2 * (B * (G / (C0 * k2 * n)))) ≤
      G / (3 * C0) := by
  have hn0 : 0 < n := by linarith
  have hk0 : 0 < k2 := by linarith
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = G / (C0 * k2 * n) := ⟨_, rfl⟩
  rw [← hη]
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηn : η * n = G / (C0 * k2) := by
    rw [hη]
    have := hn0.ne'
    have := hk0.ne'
    have := hC0.ne'
    field_simp
  have hGk : G / (C0 * k2) ≤ G / C0 :=
    div_le_div_of_nonneg_left hG.le hC0 (le_mul_of_one_le_right hC0.le hk2)
  have ht : CL ^ 2 / n ≤ 1 / 432 := by
    rw [div_le_div_iff₀ hn0 (by norm_num)]
    linarith
  have ht0 : 0 ≤ CL ^ 2 / n := by positivity
  have e : 3 / 2 * (B * η) * (25 / 4 * CL ^ 2 / n) + (B * η) ^ 2 / B * (V + k2 * n / 2) / (2 * (B * η)) =
      75 / 8 * (B * η * (CL ^ 2 / n)) + η / 2 * V + η * n * k2 / 4 := by
    have := hn0.ne'
    have := hB.ne'
    have := hη0.ne'
    field_simp; ring
  rw [e, hηn]
  have hX : 0 < G / C0 := by positivity
  have p1 : B * η * (CL ^ 2 / n) ≤ G / C0 * (1 / 432) := by
    have hBη : B * η ≤ G / C0 :=
      calc B * η ≤ n * η := mul_le_mul_of_nonneg_right hBn hη0.le
        _ = G / (C0 * k2) := by rw [mul_comm, hηn]
        _ ≤ G / C0 := hGk
    exact mul_le_mul hBη ht ht0 hX.le
  have hV' : V ≤ 425 / 8 * CL ^ 2 := by
    have e' : 17 / 2 * n * (25 / 4 * CL ^ 2 / n) = 425 / 8 * CL ^ 2 := by
      have := hn0.ne'
      field_simp; ring
    rw [e'] at hV
    exact hV
  have p2 : η / 2 * V ≤ 425 / 16 * (G / C0) * (1 / 432) :=
    calc η / 2 * V ≤ η / 2 * (425 / 8 * CL ^ 2) := mul_le_mul_of_nonneg_left hV' (by positivity)
      _ = 425 / 16 * (η * n) * (CL ^ 2 / n) := by
          have := hn0.ne'
          field_simp; ring
      _ ≤ 425 / 16 * (G / C0) * (1 / 432) := by
          rw [hηn]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hGk (by norm_num)) ht ht0 (by positivity)
  have p3 : G / (C0 * k2) * k2 / 4 = G / C0 / 4 := by
    have := hk0.ne'
    have := hC0.ne'
    field_simp
  have p4 : G / (3 * C0) = G / C0 / 3 := by
    have := hC0.ne'
    field_simp
  rw [p3, p4]
  linarith

variable {P : OctParams}

/-- The measurement terms of a step: `(3/2) h L² + (h²/B₀)(V + κ² n/2)/(2h) ≤ G/(3 C₀)` for `V ≤ 8.5 n L²`,
`L = (5/2) C_L n^{-1/2}`, under the regime and `432 C_L² ≤ n`. -/
theorem stage_const_le (hR : Regime P) (hCL : 432 * P.CL ^ 2 ≤ P.n) {V : ℝ}
    (hV : V ≤ 17 / 2 * P.n * (5 / 2 * P.CL / Real.sqrt P.n) ^ 2) :
    3 / 2 * P.h * (5 / 2 * P.CL / Real.sqrt P.n) ^ 2 + P.h ^ 2 / P.B0 * (V + P.κ ^ 2 * P.n / 2) / (2 * P.h) ≤
      P.G / (3 * P.C0) := by
  have hn : (1 : ℝ) ≤ P.n := by exact_mod_cast hR.pos_n
  have hL2 : (5 / 2 * P.CL / Real.sqrt P.n) ^ 2 = 25 / 4 * P.CL ^ 2 / P.n := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]
    ring
  have hk : 1 ≤ P.κ ^ 2 := one_le_pow₀ (stage_κ_ge hR)
  have hh : P.h = P.B0 * (P.G / (P.C0 * P.κ ^ 2 * P.n)) := rfl
  rw [hL2] at hV ⊢
  rw [hh]
  exact const_le_real hR.pos_G (stage_C0_pos hR) hk hn (Nat.cast_pos.2 (stage_B0_pos hR)) (stage_B0_le hR) hCL hV

/-- The coefficient of `‖w‖²`: `u/(2h) + N u/(γ(4 - 3a)) ≤ N (3/10) u/γ` for `M ≥ 11`, `a ≤ 1/10`, `hN ≥ 2Mγ`. -/
theorem stage_coef_le {M a γ h N u : ℝ} (hM : 11 ≤ M) (ha : a ≤ 1 / 10) (hγ : 0 < γ) (hh : 0 < h)
    (hN0 : 0 ≤ N) (hN : 2 * M * γ ≤ h * N) (hu : 0 ≤ u) :
    u / (2 * h) + N * (u / (γ * (4 - 3 * a))) ≤ N * (3 / 10 * u / γ) := by
  have h43 : 0 < 4 - 3 * a := by linarith
  have hM0 : 0 < M := by linarith
  have e1 : u / (2 * h) ≤ N * u / (4 * M * γ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hN (by positivity : (0 : ℝ) ≤ 2 * u)]
  have e2 : 1 / (4 * M) ≤ 1 / 44 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have e3 : 1 / (4 - 3 * a) ≤ 10 / 37 := by
    rw [div_le_div_iff₀ h43 (by norm_num)]
    linarith
  have e4 : N * u / (4 * M * γ) + N * (u / (γ * (4 - 3 * a))) =
      N * u / γ * (1 / (4 * M) + 1 / (4 - 3 * a)) := by
    have := hM0.ne'
    have := hγ.ne'
    have := h43.ne'
    field_simp
  have hNu : 0 ≤ N * u / γ := by positivity
  calc u / (2 * h) + N * (u / (γ * (4 - 3 * a))) ≤ N * u / (4 * M * γ) + N * (u / (γ * (4 - 3 * a))) := by
        linarith
    _ = N * u / γ * (1 / (4 * M) + 1 / (4 - 3 * a)) := e4
    _ ≤ N * u / γ * (3 / 10) := mul_le_mul_of_nonneg_left (by linarith) hNu
    _ = N * (3 / 10 * u / γ) := by ring

end Constants

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

section Plays

theorem le_smoothed {φ : E → ℝ} {L ψs : ℝ} (hL : 0 ≤ L) (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    (hlow : ∀ y, ψs ≤ φ y) (s : ℝ) (y : E) : ψs ≤ smoothed φ s y := by
  unfold smoothed
  calc ψs = ∫ _w, ψs ∂stdGaussian E := by rw [integral_const, probReal_univ, one_smul]
    _ ≤ ∫ w, φ (y + s • w) ∂stdGaussian E :=
        integral_mono (integrable_const _) (integrable_comp_affine hL hφ y s) fun w => hlow _

theorem integral_smul_neg_eq (φ : E → ℝ) (s : ℝ) (y : E) :
    ∫ W, φ (y + (-s) • W) ∂stdGaussian E = smoothed φ s y := by
  have h := integral_neg_eq (E := E) (fun W => φ (y + s • W))
  simp only [smul_neg, ← neg_smul] at h
  exact h

/-- The mean bill of a play at `z ± s W`. -/
theorem lintegral_bill_play {φ : E → ℝ} {ψs L : ℝ} (hL : 0 ≤ L) (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    (hlow : ∀ y, ψs ≤ φ y) {s σ : ℝ} (hσ : σ = s ∨ σ = -s) (z : E) :
    ∫⁻ W, octBill φ ψs (z + σ • W) ∂stdGaussian E = ENNReal.ofReal (smoothed φ s z - ψs) := by
  have hi : Integrable (fun W => φ (z + σ • W) - ψs) (stdGaussian E) :=
    (integrable_comp_affine hL hφ z σ).sub (integrable_const ψs)
  unfold octBill
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun W => sub_nonneg.2 (hlow _)),
    integral_sub (integrable_comp_affine hL hφ z σ) (integrable_const ψs), integral_const, probReal_univ,
    one_smul]
  congr 2
  rcases hσ with rfl | rfl
  · rfl
  · exact integral_smul_neg_eq φ s z

theorem lintegral_comp_eval_pi {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {k : ℕ}
    {F : α → ℝ≥0∞} (hF : Measurable F) (j : Fin k) :
    ∫⁻ ω, F (ω j) ∂Measure.pi (fun _ : Fin k => μ) = ∫⁻ a, F a ∂μ :=
  (measurePreserving_eval (fun _ : Fin k => μ) j).lintegral_comp hF

variable (P : OctParams)

end Plays

end BcoDim.Oct30.Stage
