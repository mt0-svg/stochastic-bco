/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.BatchUla.Good
public import BcoDim.Stage.BatchUla.Tilde
public import BcoDim.Stage.Item5.Dyadic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-!
# Lemma D.4 of the paper: the assembly

At a centre `y` the ULA chain of a stage runs the kernel of the potential `f̂(y + ·) + ‖·‖²/(2γ)`
(`pot_smoothed`). Its invariant law `μ` has `‖m_μ - m_π‖ ≤ 2h√S(h) ≤ 4√W₂sq` (`Pot.mean_bias`, `dyS_le_W2`); the
burn-in gives `‖E x̄ - m_μ‖ ≤ (1 - h/γ)^b E_μ‖x‖ ≤ e^{-M} E_μ‖x‖`; and
`E_μ‖x‖ ≤ √(2νn/m) + ‖m_μ‖` by the variance around the fixed point of the drift (`Pot.integral_norm_le`), with
`2νγn = R²/(2C₀)` and `‖m_π‖ ≤ 3R`. Hence item 5 and the stage lemma hold.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage

open BcoDim.Count

/-- `h² S(h) ≤ 4 W₂sq` for `16 h L ≤ 1`, `Λθ ≤ 2Λ` and `K² ≤ 18 C_L² κ⁴`. -/
theorem dyS_le_W2 {L γ ν Λ Λθ K h CL κ : ℝ} (hγ : 0 < γ) (hL0 : 0 ≤ L) (hν : 0 ≤ ν)
    (hΛ : 0 ≤ Λ) (hθ : Λθ ≤ 2 * Λ) (hK : K ^ 2 ≤ 18 * CL ^ 2 * κ ^ 4) (hhL : 16 * h * L ≤ 1)
    (hhm : h * (1 / γ) ≤ 1) :
    h ^ 2 * dyS L (1 / γ) ν Λ Λθ K h ≤
      4 * (4 / 3 * h ^ 2 * ν * L * Λ * γ + h ^ 2 * γ ^ 2 * (L ^ 2 * ν * Λ + 9 * CL ^ 2 * κ ^ 4 * ν ^ 2)) := by
  unfold dyS
  obtain ⟨X, hX⟩ : ∃ X, X = ν * Λ / (1 - h * L / 4) := ⟨_, rfl⟩
  rw [← hX]
  have hd : 0 < 1 - h * L / 4 := by nlinarith
  have hX0 : 0 ≤ X := by rw [hX]; exact div_nonneg (mul_nonneg hν hΛ) hd.le
  have hX1 : X ≤ 2 * (ν * Λ) := by
    rw [hX, div_le_iff₀ hd]
    nlinarith [mul_nonneg hν hΛ, mul_nonneg (mul_nonneg hν hΛ) (show 0 ≤ 1 - 16 * h * L by linarith)]
  have e : h ^ 2 * (L * ν * Λθ / (4 * (1 / γ)) + (1 + h * (1 / γ)) * (L ^ 2 * X + ν ^ 2 * K ^ 2) /
      (8 * (1 / γ) ^ 2)) = h ^ 2 * γ * (L * ν * Λθ) / 4 +
      h ^ 2 * γ ^ 2 * ((1 + h * (1 / γ)) * (L ^ 2 * X + ν ^ 2 * K ^ 2)) / 8 := by
    field_simp
  rw [e]
  have p1 : 0 ≤ h ^ 2 * γ * (L * ν) := by positivity
  have h1 : h ^ 2 * γ * (L * ν * Λθ) / 4 ≤ h ^ 2 * γ * (L * ν * Λ) / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hθ p1]
  have hB : 0 ≤ h ^ 2 * γ ^ 2 := by positivity
  have hY0 : 0 ≤ L ^ 2 * X + ν ^ 2 * K ^ 2 := by positivity
  have hY : L ^ 2 * X + ν ^ 2 * K ^ 2 ≤ L ^ 2 * (2 * (ν * Λ)) + ν ^ 2 * (18 * CL ^ 2 * κ ^ 4) :=
    add_le_add (mul_le_mul_of_nonneg_left hX1 (sq_nonneg L)) (mul_le_mul_of_nonneg_left hK (sq_nonneg ν))
  have h2 : (1 + h * (1 / γ)) * (L ^ 2 * X + ν ^ 2 * K ^ 2) ≤
      2 * (L ^ 2 * (2 * (ν * Λ)) + ν ^ 2 * (18 * CL ^ 2 * κ ^ 4)) :=
    mul_le_mul (by linarith) hY hY0 (by norm_num)
  have h3 := mul_le_mul_of_nonneg_left h2 hB
  have p2 : 0 ≤ h ^ 2 * γ * (L * ν * Λ) := by positivity
  have p3 : 0 ≤ h ^ 2 * γ ^ 2 * (L ^ 2 * (ν * Λ)) := by positivity
  have p4 : 0 ≤ h ^ 2 * γ ^ 2 * (ν ^ 2 * (CL ^ 2 * κ ^ 4)) := by positivity
  nlinarith [h1, h3, p2, p3, p4]

/-- `h² S(h) ≤ W₂sq(h)/2` under the hypotheses of `dyS_le_W2` (whose factor `4` is a slack). -/
theorem dyS_le_W2_half {L γ ν Λ Λθ K h CL κ : ℝ} (hγ : 0 < γ) (hL0 : 0 ≤ L) (hν : 0 ≤ ν)
    (hΛ : 0 ≤ Λ) (hθ : Λθ ≤ 2 * Λ) (hK : K ^ 2 ≤ 18 * CL ^ 2 * κ ^ 4) (hhL : 16 * h * L ≤ 1)
    (hhm : h * (1 / γ) ≤ 1) :
    h ^ 2 * dyS L (1 / γ) ν Λ Λθ K h ≤
      (4 / 3 * h ^ 2 * ν * L * Λ * γ + h ^ 2 * γ ^ 2 * (L ^ 2 * ν * Λ + 9 * CL ^ 2 * κ ^ 4 * ν ^ 2)) / 2 := by
  unfold dyS
  obtain ⟨X, hX⟩ : ∃ X, X = ν * Λ / (1 - h * L / 4) := ⟨_, rfl⟩
  rw [← hX]
  have hd : 0 < 1 - h * L / 4 := by nlinarith
  have hX0 : 0 ≤ X := by rw [hX]; exact div_nonneg (mul_nonneg hν hΛ) hd.le
  have hX1 : X ≤ 2 * (ν * Λ) := by
    rw [hX, div_le_iff₀ hd]
    nlinarith [mul_nonneg hν hΛ, mul_nonneg (mul_nonneg hν hΛ) (show 0 ≤ 1 - 16 * h * L by linarith)]
  have e : h ^ 2 * (L * ν * Λθ / (4 * (1 / γ)) + (1 + h * (1 / γ)) * (L ^ 2 * X + ν ^ 2 * K ^ 2) /
      (8 * (1 / γ) ^ 2)) = h ^ 2 * γ * (L * ν * Λθ) / 4 +
      h ^ 2 * γ ^ 2 * ((1 + h * (1 / γ)) * (L ^ 2 * X + ν ^ 2 * K ^ 2)) / 8 := by
    field_simp
  rw [e]
  have p1 : 0 ≤ h ^ 2 * γ * (L * ν) := by positivity
  have h1 : h ^ 2 * γ * (L * ν * Λθ) / 4 ≤ h ^ 2 * γ * (L * ν * Λ) / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hθ p1]
  have hB : 0 ≤ h ^ 2 * γ ^ 2 := by positivity
  have hY0 : 0 ≤ L ^ 2 * X + ν ^ 2 * K ^ 2 := by positivity
  have hY : L ^ 2 * X + ν ^ 2 * K ^ 2 ≤ L ^ 2 * (2 * (ν * Λ)) + ν ^ 2 * (18 * CL ^ 2 * κ ^ 4) :=
    add_le_add (mul_le_mul_of_nonneg_left hX1 (sq_nonneg L)) (mul_le_mul_of_nonneg_left hK (sq_nonneg ν))
  have h2 : (1 + h * (1 / γ)) * (L ^ 2 * X + ν ^ 2 * K ^ 2) ≤
      2 * (L ^ 2 * (2 * (ν * Λ)) + ν ^ 2 * (18 * CL ^ 2 * κ ^ 4)) :=
    mul_le_mul (by linarith) hY hY0 (by norm_num)
  have h3 := mul_le_mul_of_nonneg_left h2 hB
  have p2 : 0 ≤ h ^ 2 * γ * (L * ν * Λ) := by positivity
  have p3 : 0 ≤ h ^ 2 * γ ^ 2 * (L ^ 2 * (ν * Λ)) := by positivity
  have p4 : 0 ≤ h ^ 2 * γ ^ 2 * (ν ^ 2 * (CL ^ 2 * κ ^ 4)) := by positivity
  nlinarith [h1, h3, p2, p3, p4]

/-- `2h√S ≤ 4√W` from `h² S ≤ 4W`. -/
theorem two_mul_sqrt_le {h S W : ℝ} (h0 : 0 ≤ h) (hS : h ^ 2 * S ≤ 4 * W) : 2 * h * √S ≤ 4 * √W := by
  have e : (2 * h) ^ 2 * S = 4 * (h ^ 2 * S) := by ring
  calc 2 * h * √S = √((2 * h) ^ 2 * S) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    _ ≤ √(4 ^ 2 * W) := Real.sqrt_le_sqrt (by rw [e]; linarith)
    _ = 4 * √W := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- `2h√S ≤ √W` from `h² S ≤ W/4`. -/
theorem two_mul_sqrt_le_sqrt {h S W : ℝ} (h0 : 0 ≤ h) (hS : h ^ 2 * S ≤ W / 4) : 2 * h * √S ≤ √W := by
  have e : (2 * h) ^ 2 * S = 4 * (h ^ 2 * S) := by ring
  calc 2 * h * √S = √((2 * h) ^ 2 * S) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    _ ≤ √W := Real.sqrt_le_sqrt (by rw [e]; linarith)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

namespace Pot

section Moment

variable {f : E → ℝ} {gf : E → E} {ℓ Lf m Λf Λθf K : ℝ} (Q : Pot f gf ℓ Lf m Λf Λθf K)
include Q

/-- The first moment of an invariant law: `E_μ ‖x‖ ≤ √(2νn/m) + ‖m_μ‖`, from the variance around the fixed point
of the drift (`var_le`). -/
theorem integral_norm_le {h ν : ℝ} (h0 : 0 < h) (hν : 0 ≤ ν) (hL : h * (Lf + m) ≤ 1) {μ : Measure E}
    [IsProbabilityMeasure μ] (hμ : Invariant (kstep gf m h ν) (stdGaussian E) μ)
    (hμ2 : Integrable (fun a => ‖a‖ ^ 2) μ) :
    ∫ x, ‖x‖ ∂μ ≤ √(2 * ν * (Module.finrank ℝ E : ℝ) / m) + ‖∫ x, x ∂μ‖ := by
  have hm := Q.m_pos
  have hLf := Q.Lf_pos
  have ha : 0 < h * m := mul_pos h0 hm
  have ha1 : h * m ≤ 1 := by nlinarith
  have ha0 : 0 ≤ 1 - h * m := by linarith
  have hKc : ContractingWith (Real.toNNReal (1 - h * m)) (drift gf m h) :=
    ⟨by rw [Real.toNNReal_lt_one]; linarith,
      LipschitzWith.of_dist_le_mul fun x z => by
        rw [Real.coe_toNNReal _ ha0, dist_eq_norm, dist_eq_norm]; exact Q.drift_contract h0.le hL x z⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, drift gf m h x₀ = x₀ := ⟨_, hKc.fixedPoint_isFixedPt⟩
  have hvar := Q.var_le h0 hν hL hx₀ hμ hμ2
  have hV0n : 0 ≤ ∫ x, ‖x - x₀‖ ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hV : ∫ x, ‖x - x₀‖ ^ 2 ∂μ ≤ 2 * ν * (Module.finrank ℝ E : ℝ) / m := by
    rw [le_div_iff₀ hm]
    have h1 : h * m ≤ 1 - (1 - h * m) ^ 2 := by nlinarith
    have h2 := le_trans (mul_le_mul_of_nonneg_right h1 hV0n) hvar
    nlinarith
  have hsq := integral_sq_sub_eq hμ2 x₀
  have hi1 : Integrable (fun x : E => ‖x - ∫ y, y ∂μ‖) μ :=
    ((integrable_id_of_sq hμ2).sub (integrable_const _)).norm
  have hi2 := integrable_sq_sub hμ2 (∫ y, y ∂μ)
  have hJ : (∫ x, ‖x - ∫ y, y ∂μ‖ ∂μ) ^ 2 ≤ ∫ x, ‖x - ∫ y, y ∂μ‖ ^ 2 ∂μ := by
    have := ConvexOn.map_integral_le (g := fun t : ℝ => t ^ 2) (s := Set.univ) (μ := μ)
      (f := fun x => ‖x - ∫ y, y ∂μ‖) (Even.convexOn_pow even_two)
      (continuous_pow 2).continuousOn isClosed_univ (Eventually.of_forall fun _ => Set.mem_univ _)
      hi1 (by simpa [Function.comp_def] using hi2)
    simpa [Function.comp_def] using this
  have hJ2 : ∫ x, ‖x - ∫ y, y ∂μ‖ ∂μ ≤ √(2 * ν * (Module.finrank ℝ E : ℝ) / m) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖(∫ y, y ∂μ) - x₀‖])
  have hi3 : Integrable (fun x : E => ‖x - ∫ y, y ∂μ‖ + ‖∫ y, y ∂μ‖) μ := hi1.add (integrable_const _)
  calc ∫ x, ‖x‖ ∂μ ≤ ∫ x, (‖x - ∫ y, y ∂μ‖ + ‖∫ y, y ∂μ‖) ∂μ :=
        integral_mono (integrable_norm_of_sq hμ2) hi3 fun x => by linarith [norm_sub_norm_le x (∫ y, y ∂μ)]
    _ = ∫ x, ‖x - ∫ y, y ∂μ‖ ∂μ + ‖∫ y, y ∂μ‖ := by
        rw [integral_add hi1 (integrable_const _), integral_const, probReal_univ, one_smul]
    _ ≤ _ := by linarith

end Moment

end Pot

variable (P : OctParams)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The hypotheses of the chains of a stage from the regime and the hypotheses of item 5 on `φ`, at
`L = (5/2) C_L n^{-1/2}` (the proof of `stepHyp_of_regime`, which uses only these fields of the frame). -/
theorem stepHyp_of_lip {φ : E → ℝ} (hR : RegimeCore P) (hdim : Module.finrank ℝ E = P.n)
    (hconv : ConvexOn ℝ Set.univ φ) (hlip : ∀ x y, |φ x - φ y| ≤ 5 / 2 * P.CL / √P.n * ‖x - y‖) :
    StepHyp P φ (5 / 2 * P.CL / √P.n) := by
  have hCL := hR.CL_pos
  have hn : (0 : ℝ) < P.n := Nat.cast_pos.2 (by have := hR.pos_n; omega)
  have hsn : 0 < √(P.n : ℝ) := Real.sqrt_pos.2 hn
  have hTB := hR.TB_ge
  have hG := hR.pos_G
  have hs := hR.pos_s
  have hC0 := hR.C0_ge.2
  have hB0 : (0 : ℝ) < P.B0 := Nat.cast_pos.2 (stage_B0_pos hR)
  refine ⟨div_pos (by positivity) hsn, hlip, hconv, hs, by rw [hdim]; exact hR.pos_n, stage_B0_pos hR,
    inv_pos.2 (by linarith), inv_le_one_of_one_le₀ (by linarith), stage_h_pos hR, ?_, ?_⟩
  · have hhs : P.h / P.s = P.B0 * P.G * P.s / (P.C0 * P.n) := by
      unfold OctParams.h OctParams.η OctParams.κ
      have := hs.ne'; have : P.C0 ≠ 0 := by linarith
      have := hn.ne'
      field_simp
    have e : P.h * (√(2 / Real.pi) * (5 / 2 * P.CL / √P.n) / P.s) =
        P.h / P.s * √(2 / Real.pi) * (5 / 2 * P.CL / √P.n) := by ring
    have h1 : (P.B0 : ℝ) * P.G * P.s ≤ P.n :=
      calc (P.B0 : ℝ) * P.G * P.s ≤ P.B0 * 1 * 1 := by have := hR.G_le; have := hR.s_le; gcongr
        _ = P.B0 := by ring
        _ ≤ P.n := stage_B0_le hR
    have hk : P.h / P.s ≤ 1 / 25 := by
      have : 0 < P.C0 := by linarith
      rw [hhs, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hC0) hn.le]
    have hc : √(2 / Real.pi) ≤ 1 := by
      rw [Real.sqrt_le_one, div_le_one Real.pi_pos]
      linarith [Real.pi_gt_three]
    have h20 : 20 * P.CL ≤ √(P.n : ℝ) :=
      calc 20 * P.CL = √((20 * P.CL) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ √(P.n : ℝ) := Real.sqrt_le_sqrt (by nlinarith [hR.CL_n])
    have hL8 : 5 / 2 * P.CL / √P.n ≤ 1 / 8 := by
      rw [div_le_iff₀ hsn]
      linarith
    have hk0 : 0 ≤ P.h / P.s := div_nonneg (stage_h_pos hR).le hs.le
    have hkc := mul_le_mul hk hc (Real.sqrt_nonneg _) (by norm_num)
    have hkcL := mul_le_mul hkc hL8 (by positivity) (by norm_num)
    have ha : P.TB⁻¹ ≤ 1 / 10 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hTB
    rw [e]
    linarith
  · show 0 < P.M * ⌈P.T / P.B0⌉₊
    refine Nat.mul_pos (by have := stage_M_ge hR; omega) (Nat.ceil_pos.2 (div_pos ?_ hB0))
    unfold OctParams.T
    exact div_pos (stage_γ_pos hR) (stage_η_pos hR)

/-- `‖m‖ ≤ 3R` at `Φ - ψs ≤ 4G` (the proof of `norm_gibbsMean_le` on the hypotheses of item 5). -/
theorem norm_gibbsMean_le_of_lip {φ : E → ℝ} {ψs : ℝ} (hR : RegimeCore P) (hconv : ConvexOn ℝ Set.univ φ)
    (hlip : ∀ x y, |φ x - φ y| ≤ 5 / 2 * P.CL / √P.n * ‖x - y‖) (hlow : ∀ y, ψs ≤ φ y) (y : E)
    (hy : freeEnergy (smoothed φ P.s) P.ν P.γ y - ψs ≤ 4 * P.G) :
    ‖gibbsMean (smoothed φ P.s) P.ν P.γ y‖ ≤ 3 * P.R := by
  have hL : 0 ≤ 5 / 2 * P.CL / √P.n := by have := hR.CL_pos; positivity
  have H : GibbsHyp (smoothed φ P.s) (5 / 2 * P.CL / √P.n) ψs P.ν P.γ :=
    ⟨hL, lip_smoothed hL hlip P.s, le_smoothed hL hlip hlow P.s, stage_ν_pos P hR, stage_γ_pos hR⟩
  have h := H.sq_norm_gibbsMean_le (convexOn_smoothed hL hlip hconv P.s) y
  have hγG := stage_γ_mul_G P hR
  have hγ := stage_γ_pos hR
  have h8 : ‖gibbsMean (smoothed φ P.s) P.ν P.γ y‖ ^ 2 ≤ (3 * P.R) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hy hγ.le, sq_nonneg P.R]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by have := hR.pos_R; positivity) two_ne_zero).1 h8

/-! The constants of the potential `f̂(y + ·) + ‖·‖²/(2γ)` at `ℓ = (5/2) C_L n^{-1/2}` (`pot_smoothed`). -/

/-- `L_F + m = L_U`. -/
theorem item5_LU : √(2 / Real.pi) * (5 / 2 * P.CL / √(P.n : ℝ)) / P.s + 1 / P.γ = P.LU := by
  unfold OctParams.LU OctParams.κ; ring

theorem item5_LU_pos (hR : RegimeCore P) : 0 < P.LU := by
  have := hR.CL_pos; have := hR.pos_s; have := stage_γ_pos hR
  unfold OctParams.LU OctParams.κ; positivity

/-- `Λ_F + m n = Λ`. -/
theorem item5_Λ (hR : RegimeCore P) : 5 / 2 * P.CL / √(P.n : ℝ) * √(P.n : ℝ) / P.s + 1 / P.γ * (P.n : ℝ) = P.Λ := by
  have hsn : √(P.n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (stage_n_pos P hR)).ne'
  rw [div_mul_cancel₀ _ hsn]; unfold OctParams.Λ OctParams.κ; ring

theorem item5_Λ_nonneg (hR : RegimeCore P) : 0 ≤ P.Λ := by
  have := hR.CL_pos; have := hR.pos_s; have := stage_γ_pos hR
  unfold OctParams.Λ OctParams.κ; positivity

/-- `Λθ_F + m n ≤ 2Λ`. -/
theorem item5_Λθ (hR : RegimeCore P) :
    √2 * (5 / 2 * P.CL / √(P.n : ℝ)) * √(P.n : ℝ) / P.s + 1 / P.γ * (P.n : ℝ) ≤ 2 * P.Λ := by
  have hsn : √(P.n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (stage_n_pos P hR)).ne'
  have := hR.CL_pos; have := hR.pos_s; have := stage_γ_pos hR
  have h2 : √2 ≤ 2 :=
    calc √2 ≤ √(2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hA : 0 ≤ 5 / 2 * P.CL / P.s := by positivity
  have hnγ : 0 ≤ (P.n : ℝ) / P.γ := by positivity
  calc √2 * (5 / 2 * P.CL / √(P.n : ℝ)) * √(P.n : ℝ) / P.s + 1 / P.γ * (P.n : ℝ) =
        √2 * (5 / 2 * P.CL / P.s) + (P.n : ℝ) / P.γ := by
        rw [mul_assoc √2, div_mul_cancel₀ _ hsn]; ring
    _ ≤ 2 * (5 / 2 * P.CL / P.s) + 2 * ((P.n : ℝ) / P.γ) :=
        add_le_add (mul_le_mul_of_nonneg_right h2 hA) (by linarith)
    _ = 2 * P.Λ := by unfold OctParams.Λ OctParams.κ; ring

/-- `K_F² = (50/π) C_L² κ⁴ ≤ 18 C_L² κ⁴`. -/
theorem item5_K (hR : RegimeCore P) :
    (2 * √(2 / Real.pi) * (5 / 2 * P.CL / √(P.n : ℝ)) * √(P.n : ℝ) / P.s ^ 2) ^ 2 ≤ 18 * P.CL ^ 2 * P.κ ^ 4 := by
  have hsn : √(P.n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (stage_n_pos P hR)).ne'
  have hq : √(2 / Real.pi) ^ 2 = 2 / Real.pi := Real.sq_sqrt (by positivity)
  have hpi : 2 / Real.pi ≤ 2 / 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_three.le
  have hc : 0 ≤ P.CL ^ 2 * P.κ ^ 4 := by positivity
  calc (2 * √(2 / Real.pi) * (5 / 2 * P.CL / √(P.n : ℝ)) * √(P.n : ℝ) / P.s ^ 2) ^ 2 =
        25 * √(2 / Real.pi) ^ 2 * (P.CL ^ 2 * P.κ ^ 4) := by
        rw [mul_assoc (2 * √(2 / Real.pi)), div_mul_cancel₀ _ hsn]; unfold OctParams.κ; ring
    _ = 25 * (2 / Real.pi) * (P.CL ^ 2 * P.κ ^ 4) := by rw [hq]
    _ ≤ 18 * (P.CL ^ 2 * P.κ ^ 4) := mul_le_mul_of_nonneg_right (by linarith) hc
    _ = 18 * P.CL ^ 2 * P.κ ^ 4 := by ring

theorem item5_hL (hR : RegimeCore P) :
    P.h * (√(2 / Real.pi) * (5 / 2 * P.CL / √(P.n : ℝ)) / P.s + 1 / P.γ) ≤ 1 := by
  rw [item5_LU P]
  have := mul_pos (stage_h_pos hR) (item5_LU_pos P hR)
  have h16 : 16 * (P.h * P.LU) ≤ 1 := by rw [← mul_assoc]; exact hR.hLU_le
  linarith

theorem item5_hm1 (hR : RegimeCore P) : P.h * (1 / P.γ) < 1 := by
  rw [mul_one_div, ← stage_TB_inv]; exact inv_lt_one_of_one_lt₀ (by linarith [hR.TB_ge])

theorem item5_σm (hR : RegimeCore P) : √(P.ν * P.γ) ^ 2 * (1 / P.γ) = P.ν := by
  have hγ := stage_γ_pos hR
  have hν := stage_ν_pos P hR
  rw [Real.sq_sqrt (by positivity)]; field_simp

/-- `2νγn = R²/(2C₀)`. -/
theorem item5_var (hR : RegimeCore P) : 2 * P.ν * (P.n : ℝ) / (1 / P.γ) = P.R ^ 2 / (2 * P.C0) := by
  unfold OctParams.ν OctParams.γ
  have := hR.pos_G.ne'; have := (stage_C0_pos hR).ne'; have := (stage_n_pos P hR).ne'
  field_simp; ring

/-- `√(R²/(2C₀)) + 3R ≤ √(R²/(2C₀) + 16R²)`, as `R²/(2C₀) ≤ R²`. -/
theorem item5_sqrt (hR : RegimeCore P) :
    √(P.R ^ 2 / (2 * P.C0)) + 3 * P.R ≤ √(P.R ^ 2 / (2 * P.C0) + 16 * P.R ^ 2) := by
  have hRp := hR.pos_R
  have hC0 := stage_C0_pos hR
  have hC025 := hR.C0_ge.2
  have ha := Real.sqrt_nonneg (P.R ^ 2 / (2 * P.C0))
  have ha2 : √(P.R ^ 2 / (2 * P.C0)) ^ 2 = P.R ^ 2 / (2 * P.C0) := Real.sq_sqrt (by positivity)
  have haR : √(P.R ^ 2 / (2 * P.C0)) ≤ P.R :=
    calc √(P.R ^ 2 / (2 * P.C0)) ≤ √(P.R ^ 2) := Real.sqrt_le_sqrt (div_le_self (sq_nonneg _) (by linarith))
      _ = P.R := Real.sqrt_sq hRp.le
  exact Real.le_sqrt_of_sq_le (by nlinarith [mul_le_mul_of_nonneg_right haR hRp.le])

end BcoDim.Stage
