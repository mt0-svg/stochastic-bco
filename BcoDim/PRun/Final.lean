/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Final.Value
public import BcoDim.Main.Final.Bill

/-!
# The final phase of the perspective run, on a ball of any radius

The paper's final phase (BcoDim/Main/Final: `finalM (finalParOf Q) Q`, a projected stochastic descent on `B(c, ρ)` for
`F_c = f̂ + (λ/2)‖· - c‖²`, `T = ⌈100 C₀ κ² R² n/G²⌉` pairs, `η = R/(κ (n T)^{1/2})`, `λ = G/(100 R²)`) with the radius
`ρ` a parameter (`finalParRho Q ρ`) in place of `60 D`. Route PS runs it at `c = R ξ_N` and
`ρ_f = R (0.02 + 4 X)^{1/2}` (`finalRho Q X`), where `Φ(c) - f⋆ ≤ X G` on every path (Lemma "Paths": `X = C_J K²`).

* `final_value_cmp_rho`, `final_bill_cmp_rho`: the value and the bill against a comparator `w ∈ B(c, ρ)`, as in
  `final_value_cmp` and `final_bill_cmp`.
* `final_mean_le_rho`: `‖m(c)‖ ≤ ρ_f` when `Φ(c) - f⋆ ≤ X G` (the mean bound of Lemma 4.2 of the paper, `final_mean_sq`), so
  the comparator `c + m(c)` lies in the ball.
* `final_value_rho`: `E[φ(x) - f⋆] ≤ 1.06 (Φ(c) - f⋆) + 0.006675 G` when `Φ(c) - f⋆ ≤ X G` and `ρ_f ≤ ρ`.
* `final_bill_lin_rho`: the bill at most `T (2.12 (Φ(c) - f⋆) + 0.01335 G)` under the same hypotheses.

Junk values: `√(0.02 + 4 X)` is read at `X ≥ 0`; `ρ > 0` is a hypothesis wherever `FinHyp` is formed.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace BcoDim.PRun

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count BcoDim.Main

/-- The final phase at the parameters `Q` on the ball of radius `ρ`: `η`, `λ`, `T` of `finalParOf Q`. -/
noncomputable def finalParRho (Q : OctParams) (ρ : ℝ) : FinPar where
  η := (finalParOf Q).η
  lam := (finalParOf Q).lam
  ρ := ρ
  T := (finalParOf Q).T

/-- The radius `ρ_f = R (0.02 + 4 X)^{1/2}` of the final phase when `Φ(c) - f⋆ ≤ X G`. -/
noncomputable def finalRho (Q : OctParams) (X : ℝ) : ℝ := Q.R * √(0.02 + 4 * X)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {Q : OctParams} {φ : E → ℝ} {fs : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The hypotheses of the final phase's analysis on the ball of radius `ρ > 0`. -/
theorem finHyp_rho (hR : RegimeCore Q) (hdim : Module.finrank ℝ E = Q.n) (hconv : ConvexOn ℝ Set.univ φ)
    (hlip : ∀ x y, |φ x - φ y| ≤ finalL Q * ‖x - y‖) (hlow : ∀ y, fs ≤ φ y) {ρ : ℝ} (hρ : 0 < ρ) :
    FinHyp Q (finalParRho Q ρ) φ fs (finalL Q) := by
  have H := final_finHyp hR hdim hconv hlip hlow
  exact { lip := H.lip, L_pos := H.L_pos, convex := H.convex, lower := H.lower, s_pos := H.s_pos, dim := H.dim,
          η_pos := H.η_pos, lam_nonneg := H.lam_nonneg, ρ_pos := hρ }

/-- The value of the final phase against a comparator `w ∈ B(c, ρ)`:
`E[φ(x) - f⋆] ≤ f̂(w) - f⋆ + 0.015 G ‖w - c‖²/R² + 0.006375 G`. -/
theorem final_value_cmp_rho (hR : RegimeCore Q) (hdim : Module.finrank ℝ E = Q.n)
    (hconv : ConvexOn ℝ Set.univ φ) (hlip : ∀ x y, |φ x - φ y| ≤ finalL Q * ‖x - y‖) (hlow : ∀ y, fs ≤ φ y)
    {ρ : ℝ} (hρ : 0 < ρ) {c w : E} (hw : ‖w - c‖ ≤ ρ) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    ∫⁻ x, ENNReal.ofReal (φ x - fs) ∂((finalM (finalParRho Q ρ) Q).olawN N φ c) ≤
      ENNReal.ofReal (smoothed φ Q.s w - fs + 0.015 * Q.G * ‖w - c‖ ^ 2 / Q.R ^ 2 + 0.006375 * Q.G) := by
  have H := finHyp_rho hR hdim hconv hlip hlow hρ
  obtain ⟨hT1, hη, hRη, hV⟩ := final_key (E := E) hR hdim
  have hv := finalM_valueN H hT1 hw hN
  refine le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_) (hv.trans (ENNReal.ofReal_le_ofReal ?_))
  · have h1 := H.self_le_smoothed x
    have h2 := H.smoothed_le_Fobj c x
    linarith
  · have hG := hR.pos_G
    have hRp := hR.pos_R
    set a := ‖w - c‖ ^ 2 with ha
    have ha0 : 0 ≤ a := sq_nonneg _
    have hT : ((finalParRho Q ρ).T : ℝ) = finalT Q := rfl
    have hηe : (finalParRho Q ρ).η = (finalParOf Q).η := rfl
    have hTr : (0 : ℝ) < finalT Q := by exact_mod_cast hT1
    have e1 : Fobj Q φ (finalParRho Q ρ).lam c w = smoothed φ Q.s w + 0.005 * Q.G * a / Q.R ^ 2 := by
      show smoothed φ Q.s w + Q.G / (100 * Q.R ^ 2) / 2 * ‖w - c‖ ^ 2 = _
      rw [ha]
      ring
    have e2 : ‖c - w‖ ^ 2 = a := by rw [ha, norm_sub_rev]
    have hR2 : Q.R ^ 2 ≤ Q.G * finalT Q / 50 * (finalParOf Q).η := (div_le_iff₀ hη).1 hRη
    have k1 : a / (2 * (finalParRho Q ρ).η * (finalParRho Q ρ).T) ≤ 0.01 * Q.G * a / Q.R ^ 2 := by
      rw [hT, hηe, div_le_div_iff₀ (by positivity) (by positivity)]
      calc a * Q.R ^ 2 ≤ a * (Q.G * finalT Q / 50 * (finalParOf Q).η) := mul_le_mul_of_nonneg_left hR2 ha0
        _ = 0.01 * Q.G * a * (2 * (finalParOf Q).η * finalT Q) := by ring
    have k2 : (finalParRho Q ρ).η / 2 * finV E Q (finalL Q) ≤ 0.006375 * Q.G := by rw [hηe]; linarith
    rw [e1, e2]
    have e3 : 0.015 * Q.G * a / Q.R ^ 2 = 0.005 * Q.G * a / Q.R ^ 2 + 0.01 * Q.G * a / Q.R ^ 2 := by ring
    rw [e3]
    linarith

/-- The bill of the final phase against a comparator `w ∈ B(c, ρ)`:
at most `T (2(f̂(w) - f⋆) + 0.03 G ‖w - c‖²/R² + 0.01275 G)`. -/
theorem final_bill_cmp_rho (hR : RegimeCore Q) (hdim : Module.finrank ℝ E = Q.n)
    (hconv : ConvexOn ℝ Set.univ φ) (hlip : ∀ x y, |φ x - φ y| ≤ finalL Q * ‖x - y‖) (hlow : ∀ y, fs ≤ φ y)
    {ρ : ℝ} (hρ : 0 < ρ) {c w : E} (hw : ‖w - c‖ ≤ ρ) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (finalM (finalParRho Q ρ) Q).ecostN N φ (octBill φ fs) c ≤
      ENNReal.ofReal (finalT Q * (2 * (smoothed φ Q.s w - fs) + 0.03 * Q.G * ‖w - c‖ ^ 2 / Q.R ^ 2 +
        0.01275 * Q.G)) := by
  have H := finHyp_rho hR hdim hconv hlip hlow hρ
  obtain ⟨hT1, hη, hRη, hV⟩ := final_key (E := E) hR hdim
  refine (finalM_costN H hw hN).trans (ENNReal.ofReal_le_ofReal ?_)
  have hG := hR.pos_G
  have hRp := hR.pos_R
  set a := ‖w - c‖ ^ 2 with ha
  have ha0 : 0 ≤ a := sq_nonneg _
  have hT : ((finalParRho Q ρ).T : ℝ) = finalT Q := rfl
  have hηe : (finalParRho Q ρ).η = (finalParOf Q).η := rfl
  have hTr : (0 : ℝ) < finalT Q := by exact_mod_cast hT1
  have e1 : Fobj Q φ (finalParRho Q ρ).lam c w = smoothed φ Q.s w + 0.005 * Q.G * a / Q.R ^ 2 := by
    show smoothed φ Q.s w + Q.G / (100 * Q.R ^ 2) / 2 * ‖w - c‖ ^ 2 = _
    rw [ha]
    ring
  have e2 : ‖c - w‖ ^ 2 = a := by rw [ha, norm_sub_rev]
  have hR2 : Q.R ^ 2 ≤ Q.G * finalT Q / 50 * (finalParOf Q).η := (div_le_iff₀ hη).1 hRη
  have k1 : a / (finalParOf Q).η ≤ finalT Q * (0.02 * Q.G * a / Q.R ^ 2) := by
    rw [div_le_iff₀ hη]
    have e : finalT Q * (0.02 * Q.G * a / Q.R ^ 2) * (finalParOf Q).η =
        a * (Q.G * finalT Q / 50 * (finalParOf Q).η) / Q.R ^ 2 := by ring
    rw [e, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hR2 ha0
  have k2 : (finalT Q : ℝ) * ((finalParOf Q).η * finV E Q (finalL Q)) ≤ finalT Q * (0.01275 * Q.G) :=
    mul_le_mul_of_nonneg_left hV hTr.le
  rw [e1, e2, hT, hηe]
  have e3 : (finalT Q : ℝ) * (2 * (smoothed φ Q.s w + 0.005 * Q.G * a / Q.R ^ 2 - fs) +
      (finalParOf Q).η * finV E Q (finalL Q)) =
      finalT Q * (2 * (smoothed φ Q.s w - fs) + 0.01 * Q.G * a / Q.R ^ 2) +
        finalT Q * ((finalParOf Q).η * finV E Q (finalL Q)) := by ring
  have e4 : (finalT Q : ℝ) * (2 * (smoothed φ Q.s w - fs) + 0.03 * Q.G * a / Q.R ^ 2 + 0.01275 * Q.G) =
      finalT Q * (2 * (smoothed φ Q.s w - fs) + 0.01 * Q.G * a / Q.R ^ 2) +
        finalT Q * (0.02 * Q.G * a / Q.R ^ 2) + finalT Q * (0.01275 * Q.G) := by ring
  rw [e3, e4]
  linarith

omit [BorelSpace E] in
/-- The Gibbs mean is within `ρ_f = R (0.02 + 4 X)^{1/2}` of `0` when `Φ(c) - f⋆ ≤ X G`. -/
theorem final_mean_le_rho (hR : RegimeCore Q) (hS : SmoothPhiAt Q (smoothed φ Q.s) fs) {c : E} {X : ℝ}
    (hc : freeEnergy (smoothed φ Q.s) Q.ν Q.γ c - fs ≤ X * Q.G) :
    ‖gibbsMean (smoothed φ Q.s) Q.ν Q.γ c‖ ≤ finalRho Q X := by
  have hG := hR.pos_G
  have hRp := hR.pos_R
  have h := final_mean_sq hR hS c
  set m := gibbsMean (smoothed φ Q.s) Q.ν Q.γ c
  set x := freeEnergy (smoothed φ Q.s) Q.ν Q.γ c - fs
  have hx0 : 0 ≤ x := sub_nonneg.2 (hS.lower c)
  have hX : 0 ≤ 0.02 + 4 * X := by
    have : 0 ≤ X * Q.G := hx0.trans hc
    have : 0 ≤ X := nonneg_of_mul_nonneg_left this hG
    linarith
  have h1 : Q.G * ‖m‖ ^ 2 ≤ Q.G * (Q.R ^ 2 * (0.02 + 4 * X)) := by
    calc Q.G * ‖m‖ ^ 2 ≤ Q.R ^ 2 * (0.02 * Q.G + 4 * x) := h
      _ ≤ Q.R ^ 2 * (0.02 * Q.G + 4 * (X * Q.G)) := by gcongr
      _ = Q.G * (Q.R ^ 2 * (0.02 + 4 * X)) := by ring
  have h2 : ‖m‖ ^ 2 ≤ finalRho Q X ^ 2 := by
    rw [finalRho, mul_pow, Real.sq_sqrt hX]
    exact le_of_mul_le_mul_left h1 hG
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by unfold finalRho; positivity) two_ne_zero).1 h2

/-- **The value of the final phase** from a centre with `Φ(c) - f⋆ ≤ X G`, on a ball of radius `ρ ≥ ρ_f`, against
`c + m(c)`: `E[φ(x) - f⋆] ≤ 1.06 (Φ(c) - f⋆) + 0.006675 G`, under every noise of the class N3. -/
theorem final_value_rho (hR : RegimeCore Q) (hdim : Module.finrank ℝ E = Q.n) (hconv : ConvexOn ℝ Set.univ φ)
    (hlip : ∀ x y, |φ x - φ y| ≤ finalL Q * ‖x - y‖) (hlow : ∀ y, fs ≤ φ y) {X ρ : ℝ} (hρ : 0 < ρ)
    (hρX : finalRho Q X ≤ ρ) {c : E} (hc : freeEnergy (smoothed φ Q.s) Q.ν Q.γ c - fs ≤ X * Q.G)
    {N : NoiseSeq} (hN : N ∈ noiseN3) :
    ∫⁻ x, ENNReal.ofReal (φ x - fs) ∂((finalM (finalParRho Q ρ) Q).olawN N φ c) ≤
      ENNReal.ofReal (1.06 * (freeEnergy (smoothed φ Q.s) Q.ν Q.γ c - fs) + 0.006675 * Q.G) := by
  have hG := hR.pos_G
  have hRp := hR.pos_R
  have hS := final_smoothPhiAt hR hdim hconv hlip hlow
  have hm := final_mean_sq hR hS c
  have hml := (final_mean_le_rho hR hS hc).trans hρX
  have hle := hS.mean_le c
  set m := gibbsMean (smoothed φ Q.s) Q.ν Q.γ c
  set x := freeEnergy (smoothed φ Q.s) Q.ν Q.γ c - fs with hx_def
  have hw : ‖(c + m) - c‖ ≤ ρ := by rwa [add_sub_cancel_left]
  refine (final_value_cmp_rho hR hdim hconv hlip hlow hρ hw hN).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [add_sub_cancel_left]
  have h1 : 0.015 * Q.G * ‖m‖ ^ 2 / Q.R ^ 2 ≤ 0.015 * (0.02 * Q.G + 4 * x) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hm]
  have h2 : smoothed φ Q.s (c + m) - fs ≤ x := by rw [hx_def]; linarith
  linarith

/-- **The bill of the final phase** from a centre with `Φ(c) - f⋆ ≤ X G`, on a ball of radius `ρ ≥ ρ_f`: at most
`T (2.12 (Φ(c) - f⋆) + 0.01335 G)`, under every noise of the class N3. -/
theorem final_bill_lin_rho (hR : RegimeCore Q) (hdim : Module.finrank ℝ E = Q.n)
    (hconv : ConvexOn ℝ Set.univ φ) (hlip : ∀ x y, |φ x - φ y| ≤ finalL Q * ‖x - y‖) (hlow : ∀ y, fs ≤ φ y)
    {X ρ : ℝ} (hρ : 0 < ρ) (hρX : finalRho Q X ≤ ρ) {c : E}
    (hc : freeEnergy (smoothed φ Q.s) Q.ν Q.γ c - fs ≤ X * Q.G) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (finalM (finalParRho Q ρ) Q).ecostN N φ (octBill φ fs) c ≤
      ENNReal.ofReal (finalT Q * (2.12 * (freeEnergy (smoothed φ Q.s) Q.ν Q.γ c - fs) + 0.01335 * Q.G)) := by
  have hG := hR.pos_G
  have hRp := hR.pos_R
  have hS := final_smoothPhiAt hR hdim hconv hlip hlow
  have hm := final_mean_sq hR hS c
  have hml := (final_mean_le_rho hR hS hc).trans hρX
  have hle := hS.mean_le c
  have hTr : (0 : ℝ) ≤ finalT Q := Nat.cast_nonneg _
  set m := gibbsMean (smoothed φ Q.s) Q.ν Q.γ c
  set x := freeEnergy (smoothed φ Q.s) Q.ν Q.γ c - fs with hx_def
  have hw : ‖(c + m) - c‖ ≤ ρ := by rwa [add_sub_cancel_left]
  refine (final_bill_cmp_rho hR hdim hconv hlip hlow hρ hw hN).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [add_sub_cancel_left]
  refine mul_le_mul_of_nonneg_left ?_ hTr
  have h1 : 0.03 * Q.G * ‖m‖ ^ 2 / Q.R ^ 2 ≤ 0.03 * (0.02 * Q.G + 4 * x) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hm]
  have h2 : smoothed φ Q.s (c + m) - fs ≤ x := by rw [hx_def]; linarith
  linarith

end BcoDim.PRun
