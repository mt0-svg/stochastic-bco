/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PRun.Final
public import BcoDim.Field.Count.FinalIter

/-!
# The final phase of the perspective run against a random oracle, on a ball of any radius

Field port of BcoDim/PRun/Final.lean. The final phase `finalM (finalParRho Q ρ) Q` (a projected stochastic descent on
`B(c, ρ)` for `F_c = f̂ + (λ/2)‖· - c‖²`, the parameters of `finalParOf Q`) runs against a random oracle `O` centred at
`φ` with proxy `1` (`O.Centred φ 1`) in place of the noise `N ∈ noiseN3` of the original file: `olawN N φ` becomes
`olawF O` and `ecostN N φ` becomes `ecostF O`.

* `final_value_cmp_rhoF`, `final_bill_cmp_rhoF`: the value and the bill against a comparator `w ∈ B(c, ρ)`, as in
  `final_value_cmp_rho` and `final_bill_cmp_rho`.
* `final_value_rhoF`: `E[φ(x) - f⋆] ≤ 1.06 (Φ(c) - f⋆) + 0.006675 G` when `Φ(c) - f⋆ ≤ X G` and `ρ_f ≤ ρ`.
* `final_bill_lin_rhoF`: the bill at most `T (2.12 (Φ(c) - f⋆) + 0.01335 G)` under the same hypotheses.

The noise-free `finalParRho`, `finalRho`, `finHyp_rho` and `final_mean_le_rho` are used by name from
BcoDim/PRun/Final.lean.

Junk values: `√(0.02 + 4 X)` is read at `X ≥ 0`; `ρ > 0` is a hypothesis wherever `FinHyp` is formed.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace BcoDim.PRun

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count BcoDim.Main

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {Q : OctParams} {φ : E → ℝ} {fs : ℝ}

/-- The value of the final phase against a comparator `w ∈ B(c, ρ)`, against an oracle centred at `φ`:
`E[φ(x) - f⋆] ≤ f̂(w) - f⋆ + 0.015 G ‖w - c‖²/R² + 0.006375 G`. -/
theorem final_value_cmp_rhoF (hR : RegimeCore Q) (hdim : Module.finrank ℝ E = Q.n)
    (hconv : ConvexOn ℝ Set.univ φ) (hlip : ∀ x y, |φ x - φ y| ≤ finalL Q * ‖x - y‖) (hlow : ∀ y, fs ≤ φ y)
    {ρ : ℝ} (hρ : 0 < ρ) {c w : E} (hw : ‖w - c‖ ≤ ρ) {O : ROracle E} (hO : O.Centred φ 1) :
    ∫⁻ x, ENNReal.ofReal (φ x - fs) ∂((finalM (finalParRho Q ρ) Q).olawF O c) ≤
      ENNReal.ofReal (smoothed φ Q.s w - fs + 0.015 * Q.G * ‖w - c‖ ^ 2 / Q.R ^ 2 + 0.006375 * Q.G) := by
  have H := finHyp_rho hR hdim hconv hlip hlow hρ
  obtain ⟨hT1, hη, hRη, hV⟩ := final_key (E := E) hR hdim
  have hv := finalM_valueF H hT1 hw hO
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

/-- The bill of the final phase against a comparator `w ∈ B(c, ρ)`, against an oracle centred at `φ`:
at most `T (2(f̂(w) - f⋆) + 0.03 G ‖w - c‖²/R² + 0.01275 G)`. -/
theorem final_bill_cmp_rhoF (hR : RegimeCore Q) (hdim : Module.finrank ℝ E = Q.n)
    (hconv : ConvexOn ℝ Set.univ φ) (hlip : ∀ x y, |φ x - φ y| ≤ finalL Q * ‖x - y‖) (hlow : ∀ y, fs ≤ φ y)
    {ρ : ℝ} (hρ : 0 < ρ) {c w : E} (hw : ‖w - c‖ ≤ ρ) {O : ROracle E} (hO : O.Centred φ 1) :
    (finalM (finalParRho Q ρ) Q).ecostF O (octBill φ fs) c ≤
      ENNReal.ofReal (finalT Q * (2 * (smoothed φ Q.s w - fs) + 0.03 * Q.G * ‖w - c‖ ^ 2 / Q.R ^ 2 +
        0.01275 * Q.G)) := by
  have H := finHyp_rho hR hdim hconv hlip hlow hρ
  obtain ⟨hT1, hη, hRη, hV⟩ := final_key (E := E) hR hdim
  refine (finalM_costF H hw hO).trans (ENNReal.ofReal_le_ofReal ?_)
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

/-- **The value of the final phase** from a centre with `Φ(c) - f⋆ ≤ X G`, on a ball of radius `ρ ≥ ρ_f`, against
`c + m(c)`, against an oracle centred at `φ`: `E[φ(x) - f⋆] ≤ 1.06 (Φ(c) - f⋆) + 0.006675 G`. -/
theorem final_value_rhoF (hR : RegimeCore Q) (hdim : Module.finrank ℝ E = Q.n) (hconv : ConvexOn ℝ Set.univ φ)
    (hlip : ∀ x y, |φ x - φ y| ≤ finalL Q * ‖x - y‖) (hlow : ∀ y, fs ≤ φ y) {X ρ : ℝ} (hρ : 0 < ρ)
    (hρX : finalRho Q X ≤ ρ) {c : E} (hc : freeEnergy (smoothed φ Q.s) Q.ν Q.γ c - fs ≤ X * Q.G)
    {O : ROracle E} (hO : O.Centred φ 1) :
    ∫⁻ x, ENNReal.ofReal (φ x - fs) ∂((finalM (finalParRho Q ρ) Q).olawF O c) ≤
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
  refine (final_value_cmp_rhoF hR hdim hconv hlip hlow hρ hw hO).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [add_sub_cancel_left]
  have h1 : 0.015 * Q.G * ‖m‖ ^ 2 / Q.R ^ 2 ≤ 0.015 * (0.02 * Q.G + 4 * x) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hm]
  have h2 : smoothed φ Q.s (c + m) - fs ≤ x := by rw [hx_def]; linarith
  linarith

/-- **The bill of the final phase** from a centre with `Φ(c) - f⋆ ≤ X G`, on a ball of radius `ρ ≥ ρ_f`, against an
oracle centred at `φ`: at most `T (2.12 (Φ(c) - f⋆) + 0.01335 G)`. -/
theorem final_bill_lin_rhoF (hR : RegimeCore Q) (hdim : Module.finrank ℝ E = Q.n)
    (hconv : ConvexOn ℝ Set.univ φ) (hlip : ∀ x y, |φ x - φ y| ≤ finalL Q * ‖x - y‖) (hlow : ∀ y, fs ≤ φ y)
    {X ρ : ℝ} (hρ : 0 < ρ) (hρX : finalRho Q X ≤ ρ) {c : E}
    (hc : freeEnergy (smoothed φ Q.s) Q.ν Q.γ c - fs ≤ X * Q.G) {O : ROracle E} (hO : O.Centred φ 1) :
    (finalM (finalParRho Q ρ) Q).ecostF O (octBill φ fs) c ≤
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
  refine (final_bill_cmp_rhoF hR hdim hconv hlip hlow hρ hw hO).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [add_sub_cancel_left]
  refine mul_le_mul_of_nonneg_left ?_ hTr
  have h1 : 0.03 * Q.G * ‖m‖ ^ 2 / Q.R ^ 2 ≤ 0.03 * (0.02 * Q.G + 4 * x) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hm]
  have h2 : smoothed φ Q.s (c + m) - fs ≤ x := by rw [hx_def]; linarith
  linarith

end BcoDim.PRun
