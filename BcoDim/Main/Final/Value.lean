/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.FinalIter
public import BcoDim.Main.Final.Params

@[expose] public section

/-!
# The final stage of the run: its value

The final stage `finalM (finalParOf Q) Q` from a centre `c`, for a convex `(5/2) C_L n^{-1/2}`-Lipschitz loss `φ` at
least `f⋆` in a space of dimension `n`, at parameters `Q` in the core of the regime, under every noise of the class
N3. With `Φ = freeEnergy f̂ ν γ` and `m(c)` the Gibbs mean (Lemma 4.2 of the paper at `f̂ = smoothed φ s`):

* `final_value_cmp`: against every comparator `w ∈ B(c, 60 D)`,
  `E[φ(x) - f⋆] ≤ f̂(w) - f⋆ + 0.015 G ‖w - c‖²/R² + 0.006375 G` (the value bound `finalM_valueN` with
  `φ ≤ f̂ ≤ F_c`, `(λ/2)‖w - c‖² = 0.005 G ‖w - c‖²/R²`, `‖c - w‖²/(2ηT) ≤ 0.01 G ‖w - c‖²/R²` from `R²/η ≤ GT/50`,
  and `ηV/2 ≤ 0.006375 G`);
* `final_mean_sq`: `G ‖m(c)‖² ≤ R² (0.02 G + 4(Φ(c) - f⋆))` (the mean bound of Lemma 4.2 of the paper with `C₀ ≥ 25`), so
  `‖m(c)‖ ≤ 60 D` when `Φ(c) - f⋆ ≤ 800 G` (`final_mean_le`);
* `final_value`: at the comparator `w = c + m(c)`, where `f̂(w) ≤ Φ(c)`, when `Φ(c) - f⋆ ≤ 0.8 G`:
  `E[φ(x) - f⋆] ≤ Φ(c) - f⋆ + (0.02 G + 4(Φ(c) - f⋆))/200 + 0.04 G`
  (the left side is at most `1.06 (Φ(c) - f⋆) + 0.006675 G`);
* `finalPar_value`: the same at a valid point, for a `Λ`-Lipschitz loss, `Λ = (5/2)(2/n)^{1/2}`.
-/

open MeasureTheory
open scoped ENNReal

namespace BcoDim.Main

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {Q : OctParams} {φ : E → ℝ} {fs : ℝ}

/-- The value of the final stage against a comparator `w ∈ B(c, 60 D)`:
`E[φ(x) - f⋆] ≤ f̂(w) - f⋆ + 0.015 G ‖w - c‖²/R² + 0.006375 G`. -/
theorem final_value_cmp (hR : RegimeCore Q) (hdim : Module.finrank ℝ E = Q.n) (hconv : ConvexOn ℝ Set.univ φ)
    (hlip : ∀ x y, |φ x - φ y| ≤ finalL Q * ‖x - y‖) (hlow : ∀ y, fs ≤ φ y) {c w : E} (hw : ‖w - c‖ ≤ 60 * Q.D)
    {N : NoiseSeq} (hN : N ∈ noiseN3) :
    ∫⁻ x, ENNReal.ofReal (φ x - fs) ∂((finalM (finalParOf Q) Q).olawN N φ c) ≤
      ENNReal.ofReal (smoothed φ Q.s w - fs + 0.015 * Q.G * ‖w - c‖ ^ 2 / Q.R ^ 2 + 0.006375 * Q.G) := by
  have H := final_finHyp hR hdim hconv hlip hlow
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
    have hT : ((finalParOf Q).T : ℝ) = finalT Q := rfl
    have hTr : (0 : ℝ) < finalT Q := by exact_mod_cast hT1
    have e1 : Fobj Q φ (finalParOf Q).lam c w = smoothed φ Q.s w + 0.005 * Q.G * a / Q.R ^ 2 := by
      show smoothed φ Q.s w + Q.G / (100 * Q.R ^ 2) / 2 * ‖w - c‖ ^ 2 = _
      rw [ha]
      ring
    have e2 : ‖c - w‖ ^ 2 = a := by rw [ha, norm_sub_rev]
    have hR2 : Q.R ^ 2 ≤ Q.G * finalT Q / 50 * (finalParOf Q).η := (div_le_iff₀ hη).1 hRη
    have k1 : a / (2 * (finalParOf Q).η * (finalParOf Q).T) ≤ 0.01 * Q.G * a / Q.R ^ 2 := by
      rw [hT, div_le_div_iff₀ (by positivity) (by positivity)]
      calc a * Q.R ^ 2 ≤ a * (Q.G * finalT Q / 50 * (finalParOf Q).η) := mul_le_mul_of_nonneg_left hR2 ha0
        _ = 0.01 * Q.G * a * (2 * (finalParOf Q).η * finalT Q) := by ring
    have k2 : (finalParOf Q).η / 2 * finV E Q (finalL Q) ≤ 0.006375 * Q.G := by linarith
    rw [e1, e2]
    have e3 : 0.015 * Q.G * a / Q.R ^ 2 = 0.005 * Q.G * a / Q.R ^ 2 + 0.01 * Q.G * a / Q.R ^ 2 := by ring
    rw [e3]
    linarith

omit [BorelSpace E] in
/-- The mean bound of Lemma 4.2 of the paper with `C₀ ≥ 25`: `G ‖m(c)‖² ≤ R² (0.02 G + 4(Φ(c) - f⋆))`. -/
theorem final_mean_sq (hR : RegimeCore Q) (hS : SmoothPhiAt Q (smoothed φ Q.s) fs) (c : E) :
    Q.G * ‖gibbsMean (smoothed φ Q.s) Q.ν Q.γ c‖ ^ 2 ≤
      Q.R ^ 2 * (0.02 * Q.G + 4 * (freeEnergy (smoothed φ Q.s) Q.ν Q.γ c - fs)) := by
  have hG := hR.pos_G
  have hRp := hR.pos_R
  have hC := hR.C0_ge.2
  have h := hS.mean_sq c
  set x := freeEnergy (smoothed φ Q.s) Q.ν Q.γ c - fs
  have hx : 0 ≤ x := sub_nonneg.2 (hS.lower c)
  have h1 : Q.R ^ 2 / (2 * Q.C0) ≤ 0.02 * Q.R ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hC) (sq_nonneg Q.R)]
  have h2 : Q.G * (4 * Q.γ * x) = 4 * Q.R ^ 2 * x := by
    show Q.G * (4 * (Q.R ^ 2 / Q.G) * x) = _
    field_simp
  calc Q.G * ‖gibbsMean (smoothed φ Q.s) Q.ν Q.γ c‖ ^ 2 ≤ Q.G * (Q.R ^ 2 / (2 * Q.C0) + 4 * Q.γ * x) :=
        mul_le_mul_of_nonneg_left h hG.le
    _ = Q.G * (Q.R ^ 2 / (2 * Q.C0)) + Q.G * (4 * Q.γ * x) := by ring
    _ ≤ Q.G * (0.02 * Q.R ^ 2) + 4 * Q.R ^ 2 * x := by rw [h2]; gcongr
    _ = Q.R ^ 2 * (0.02 * Q.G + 4 * x) := by ring

omit [BorelSpace E] in
/-- The Gibbs mean is within `60 D` of `0` when `Φ(c) - f⋆ ≤ 800 G`. -/
theorem final_mean_le (hR : RegimeCore Q) (hS : SmoothPhiAt Q (smoothed φ Q.s) fs) {c : E}
    (hc : freeEnergy (smoothed φ Q.s) Q.ν Q.γ c - fs ≤ 800 * Q.G) :
    ‖gibbsMean (smoothed φ Q.s) Q.ν Q.γ c‖ ≤ 60 * Q.D := by
  have hG := hR.pos_G
  have hRp := hR.pos_R
  have hRD := hR.R_le_D
  have h := final_mean_sq hR hS c
  set m := gibbsMean (smoothed φ Q.s) Q.ν Q.γ c
  set x := freeEnergy (smoothed φ Q.s) Q.ν Q.γ c - fs
  have h1 : Q.G * ‖m‖ ^ 2 ≤ Q.G * (3600 * Q.D ^ 2) := by
    have hR2 : Q.R ^ 2 ≤ Q.D ^ 2 := pow_le_pow_left₀ hRp.le hRD 2
    calc Q.G * ‖m‖ ^ 2 ≤ Q.R ^ 2 * (0.02 * Q.G + 4 * x) := h
      _ ≤ Q.R ^ 2 * (3600 * Q.G) := by gcongr; linarith
      _ ≤ Q.D ^ 2 * (3600 * Q.G) := by gcongr
      _ = Q.G * (3600 * Q.D ^ 2) := by ring
  have h2 : ‖m‖ ^ 2 ≤ (60 * Q.D) ^ 2 := by
    have := le_of_mul_le_mul_left h1 hG
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1 h2

/-- **The value of the final stage** from a centre with `Φ(c) - f⋆ ≤ 0.8 G`, against `c + m(c)`:
`E[φ(x) - f⋆] ≤ Φ(c) - f⋆ + (0.02 G + 4(Φ(c) - f⋆))/200 + 0.04 G`, under every noise of the class N3. -/
theorem final_value (hR : RegimeCore Q) (hdim : Module.finrank ℝ E = Q.n) (hconv : ConvexOn ℝ Set.univ φ)
    (hlip : ∀ x y, |φ x - φ y| ≤ finalL Q * ‖x - y‖) (hlow : ∀ y, fs ≤ φ y) {c : E}
    (hc : freeEnergy (smoothed φ Q.s) Q.ν Q.γ c - fs ≤ 0.8 * Q.G) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    ∫⁻ x, ENNReal.ofReal (φ x - fs) ∂((finalM (finalParOf Q) Q).olawN N φ c) ≤
      ENNReal.ofReal (freeEnergy (smoothed φ Q.s) Q.ν Q.γ c - fs +
        (0.02 * Q.G + 4 * (freeEnergy (smoothed φ Q.s) Q.ν Q.γ c - fs)) / 200 + 0.04 * Q.G) := by
  have hG := hR.pos_G
  have hRp := hR.pos_R
  have hS := final_smoothPhiAt hR hdim hconv hlip hlow
  have hm := final_mean_sq hR hS c
  have hml := final_mean_le hR hS (c := c) (by linarith)
  have hle := hS.mean_le c
  set m := gibbsMean (smoothed φ Q.s) Q.ν Q.γ c
  set x := freeEnergy (smoothed φ Q.s) Q.ν Q.γ c - fs with hx_def
  have hw : ‖(c + m) - c‖ ≤ 60 * Q.D := by rwa [add_sub_cancel_left]
  refine (final_value_cmp hR hdim hconv hlip hlow hw hN).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [add_sub_cancel_left]
  have h1 : 0.015 * Q.G * ‖m‖ ^ 2 / Q.R ^ 2 ≤ 0.015 * (0.02 * Q.G + 4 * x) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hm]
  have h2 : smoothed φ Q.s (c + m) - fs ≤ x := by rw [hx_def]; linarith
  linarith

/-! ### At a point -/

variable {P : Point}

/-- **The value of the final stage at a valid point**, for a convex `Λ`-Lipschitz loss at least `f⋆` in a space of
dimension `n`, from a centre with `Φ(c) - f⋆ ≤ 0.8 G`, `Φ = freeEnergy (smoothed φ s) ν γ` at the stages' parameters:
`E[φ(x) - f⋆] ≤ Φ(c) - f⋆ + (0.02 G + 4(Φ(c) - f⋆))/200 + 0.04 G`, under every noise of the class N3. -/
theorem finalPar_value (hP : P.Valid) (hdim : Module.finrank ℝ E = P.n) (hconv : ConvexOn ℝ Set.univ φ)
    (hlip : ∀ x y, |φ x - φ y| ≤ P.Λ * ‖x - y‖) (hlow : ∀ y, fs ≤ φ y) {c : E}
    (hc : freeEnergy (smoothed φ P.stage.s) P.stage.ν P.stage.γ c - fs ≤ 0.8 * P.G) {N : NoiseSeq}
    (hN : N ∈ noiseN3) :
    ∫⁻ x, ENNReal.ofReal (φ x - fs) ∂((finalM (finalPar P) P.stage.toOctParams).olawN N φ c) ≤
      ENNReal.ofReal (freeEnergy (smoothed φ P.stage.s) P.stage.ν P.stage.γ c - fs +
        (0.02 * P.G + 4 * (freeEnergy (smoothed φ P.stage.s) P.stage.ν P.stage.γ c - fs)) / 200 + 0.04 * P.G) := by
  rw [← finalL_stage P] at hlip
  exact final_value hP.stage.toRegimeCore hdim hconv hlip hlow hc hN

end BcoDim.Main
