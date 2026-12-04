/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Final.Value

@[expose] public section

/-!
# The final stage of the run: its bill

The expected bill `b = octBill φ f⋆` (the excess `φ(y) - f⋆` of each play) of the final stage
`finalM (finalParOf Q) Q` from a centre `c`, for a convex `(5/2) C_L n^{-1/2}`-Lipschitz loss `φ` at least `f⋆` in a
space of dimension `n`, at parameters `Q` in the core of the regime, under every noise of the class N3, with
`T = finalT Q` pairs:

* `final_bill_cmp`: against every comparator `w ∈ B(c, 60 D)`, at most
  `T (2(f̂(w) - f⋆) + 0.03 G ‖w - c‖²/R² + 0.01275 G)` (the bill `finalM_costN` with `‖c - w‖²/η ≤ 0.02 G T ‖w - c‖²/R²`
  from `R²/η ≤ GT/50`, `λ‖w - c‖² = 0.01 G ‖w - c‖²/R²` and `ηV ≤ 0.01275 G`);
* `final_bill_lin`: at `w = c + m(c)` when `Φ(c) - f⋆ ≤ 800 G`, at most `T (2.12 (Φ(c) - f⋆) + 0.01335 G)`;
* `final_bill_good`: at most `0.64 G T` when `Φ(c) - f⋆ ≤ 0.29 G`;
* `final_bill_far`: at `w = u` for a comparator `u` with `f̂(u) - f⋆ ≤ G/40` and `‖u - c‖ ≤ 55 D`, at most
  `G T (0.07 + 91 (D/R)²)`;
* `finalPar_bill_good`, `finalPar_bill_far`: the last two at a valid point, for a `Λ`-Lipschitz loss.
-/

open MeasureTheory
open scoped ENNReal

namespace BcoDim.Main

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {Q : OctParams} {φ : E → ℝ} {fs : ℝ}

/-- The bill of the final stage against a comparator `w ∈ B(c, 60 D)`:
at most `T (2(f̂(w) - f⋆) + 0.03 G ‖w - c‖²/R² + 0.01275 G)`. -/
theorem final_bill_cmp (hR : RegimeCore Q) (hdim : Module.finrank ℝ E = Q.n) (hconv : ConvexOn ℝ Set.univ φ)
    (hlip : ∀ x y, |φ x - φ y| ≤ finalL Q * ‖x - y‖) (hlow : ∀ y, fs ≤ φ y) {c w : E} (hw : ‖w - c‖ ≤ 60 * Q.D)
    {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (finalM (finalParOf Q) Q).ecostN N φ (octBill φ fs) c ≤
      ENNReal.ofReal (finalT Q * (2 * (smoothed φ Q.s w - fs) + 0.03 * Q.G * ‖w - c‖ ^ 2 / Q.R ^ 2 +
        0.01275 * Q.G)) := by
  have H := final_finHyp hR hdim hconv hlip hlow
  obtain ⟨hT1, hη, hRη, hV⟩ := final_key (E := E) hR hdim
  refine (finalM_costN H hw hN).trans (ENNReal.ofReal_le_ofReal ?_)
  have hG := hR.pos_G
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
  have k1 : a / (finalParOf Q).η ≤ finalT Q * (0.02 * Q.G * a / Q.R ^ 2) := by
    rw [div_le_iff₀ hη]
    have e : finalT Q * (0.02 * Q.G * a / Q.R ^ 2) * (finalParOf Q).η =
        a * (Q.G * finalT Q / 50 * (finalParOf Q).η) / Q.R ^ 2 := by ring
    rw [e, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hR2 ha0
  have k2 : (finalT Q : ℝ) * ((finalParOf Q).η * finV E Q (finalL Q)) ≤ finalT Q * (0.01275 * Q.G) :=
    mul_le_mul_of_nonneg_left hV hTr.le
  rw [e1, e2, hT]
  have e3 : (finalT Q : ℝ) * (2 * (smoothed φ Q.s w + 0.005 * Q.G * a / Q.R ^ 2 - fs) +
      (finalParOf Q).η * finV E Q (finalL Q)) =
      finalT Q * (2 * (smoothed φ Q.s w - fs) + 0.01 * Q.G * a / Q.R ^ 2) +
        finalT Q * ((finalParOf Q).η * finV E Q (finalL Q)) := by ring
  have e4 : (finalT Q : ℝ) * (2 * (smoothed φ Q.s w - fs) + 0.03 * Q.G * a / Q.R ^ 2 + 0.01275 * Q.G) =
      finalT Q * (2 * (smoothed φ Q.s w - fs) + 0.01 * Q.G * a / Q.R ^ 2) +
        finalT Q * (0.02 * Q.G * a / Q.R ^ 2) + finalT Q * (0.01275 * Q.G) := by ring
  rw [e3, e4]
  linarith

/-- The bill of the final stage at the comparator `c + m(c)` when `Φ(c) - f⋆ ≤ 800 G`:
at most `T (2.12 (Φ(c) - f⋆) + 0.01335 G)`. -/
theorem final_bill_lin (hR : RegimeCore Q) (hdim : Module.finrank ℝ E = Q.n) (hconv : ConvexOn ℝ Set.univ φ)
    (hlip : ∀ x y, |φ x - φ y| ≤ finalL Q * ‖x - y‖) (hlow : ∀ y, fs ≤ φ y) {c : E}
    (hc : freeEnergy (smoothed φ Q.s) Q.ν Q.γ c - fs ≤ 800 * Q.G) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (finalM (finalParOf Q) Q).ecostN N φ (octBill φ fs) c ≤
      ENNReal.ofReal (finalT Q * (2.12 * (freeEnergy (smoothed φ Q.s) Q.ν Q.γ c - fs) + 0.01335 * Q.G)) := by
  have hG := hR.pos_G
  have hRp := hR.pos_R
  have hS := final_smoothPhiAt hR hdim hconv hlip hlow
  have hm := final_mean_sq hR hS c
  have hml := final_mean_le hR hS hc
  have hle := hS.mean_le c
  have hT1 := (final_key (E := E) hR hdim).1
  have hTr : (0 : ℝ) ≤ finalT Q := Nat.cast_nonneg _
  set m := gibbsMean (smoothed φ Q.s) Q.ν Q.γ c
  set x := freeEnergy (smoothed φ Q.s) Q.ν Q.γ c - fs with hx_def
  have hw : ‖(c + m) - c‖ ≤ 60 * Q.D := by rwa [add_sub_cancel_left]
  refine (final_bill_cmp hR hdim hconv hlip hlow hw hN).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [add_sub_cancel_left]
  refine mul_le_mul_of_nonneg_left ?_ hTr
  have h1 : 0.03 * Q.G * ‖m‖ ^ 2 / Q.R ^ 2 ≤ 0.03 * (0.02 * Q.G + 4 * x) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hm]
  have h2 : smoothed φ Q.s (c + m) - fs ≤ x := by rw [hx_def]; linarith
  linarith

/-- **The bill of the final stage at a good centre**: at most `0.64 G T` when `Φ(c) - f⋆ ≤ 0.29 G`. -/
theorem final_bill_good (hR : RegimeCore Q) (hdim : Module.finrank ℝ E = Q.n) (hconv : ConvexOn ℝ Set.univ φ)
    (hlip : ∀ x y, |φ x - φ y| ≤ finalL Q * ‖x - y‖) (hlow : ∀ y, fs ≤ φ y) {c : E}
    (hc : freeEnergy (smoothed φ Q.s) Q.ν Q.γ c - fs ≤ 0.29 * Q.G) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (finalM (finalParOf Q) Q).ecostN N φ (octBill φ fs) c ≤ ENNReal.ofReal (0.64 * Q.G * finalT Q) := by
  have hG := hR.pos_G
  have hTr : (0 : ℝ) ≤ finalT Q := Nat.cast_nonneg _
  refine (final_bill_lin hR hdim hconv hlip hlow (by linarith) hN).trans (ENNReal.ofReal_le_ofReal ?_)
  have h : 2.12 * (freeEnergy (smoothed φ Q.s) Q.ν Q.γ c - fs) + 0.01335 * Q.G ≤ 0.64 * Q.G := by linarith
  calc (finalT Q : ℝ) * (2.12 * (freeEnergy (smoothed φ Q.s) Q.ν Q.γ c - fs) + 0.01335 * Q.G)
      ≤ finalT Q * (0.64 * Q.G) := mul_le_mul_of_nonneg_left h hTr
    _ = 0.64 * Q.G * finalT Q := by ring

/-- **The bill of the final stage within reach of a comparator** `u` with `f̂(u) - f⋆ ≤ G/40` and `‖u - c‖ ≤ 55 D`:
at most `G T (0.07 + 91 (D/R)²)`. -/
theorem final_bill_far (hR : RegimeCore Q) (hdim : Module.finrank ℝ E = Q.n) (hconv : ConvexOn ℝ Set.univ φ)
    (hlip : ∀ x y, |φ x - φ y| ≤ finalL Q * ‖x - y‖) (hlow : ∀ y, fs ≤ φ y) {c u : E}
    (hfu : smoothed φ Q.s u - fs ≤ Q.G / 40) (hu : ‖u - c‖ ≤ 55 * Q.D) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (finalM (finalParOf Q) Q).ecostN N φ (octBill φ fs) c ≤
      ENNReal.ofReal (Q.G * finalT Q * (0.07 + 91 * (Q.D / Q.R) ^ 2)) := by
  have hG := hR.pos_G
  have hRp := hR.pos_R
  have hD : 0 < Q.D := hRp.trans_le hR.R_le_D
  have hTr : (0 : ℝ) ≤ finalT Q := Nat.cast_nonneg _
  have hw : ‖u - c‖ ≤ 60 * Q.D := by linarith
  refine (final_bill_cmp hR hdim hconv hlip hlow hw hN).trans (ENNReal.ofReal_le_ofReal ?_)
  have hu2 : ‖u - c‖ ^ 2 ≤ 3025 * Q.D ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hu 2
    nlinarith
  have h1 : 0.03 * Q.G * ‖u - c‖ ^ 2 / Q.R ^ 2 ≤ 90.75 * Q.G * (Q.D / Q.R) ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have e : 90.75 * Q.G * (Q.D ^ 2 / Q.R ^ 2) * Q.R ^ 2 = 0.03 * Q.G * (3025 * Q.D ^ 2) := by
      field_simp
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hu2 (by positivity)
  have hr : 0 ≤ Q.G * (Q.D / Q.R) ^ 2 := by positivity
  have h : 2 * (smoothed φ Q.s u - fs) + 0.03 * Q.G * ‖u - c‖ ^ 2 / Q.R ^ 2 + 0.01275 * Q.G ≤
      Q.G * (0.07 + 91 * (Q.D / Q.R) ^ 2) := by
    nlinarith
  calc (finalT Q : ℝ) * (2 * (smoothed φ Q.s u - fs) + 0.03 * Q.G * ‖u - c‖ ^ 2 / Q.R ^ 2 + 0.01275 * Q.G)
      ≤ finalT Q * (Q.G * (0.07 + 91 * (Q.D / Q.R) ^ 2)) := mul_le_mul_of_nonneg_left h hTr
    _ = Q.G * finalT Q * (0.07 + 91 * (Q.D / Q.R) ^ 2) := by ring

/-! ### At a point -/

variable {P : Point}

/-- **The bill of the final stage at a valid point from a good centre**, for a convex `Λ`-Lipschitz loss at least
`f⋆` in a space of dimension `n`: at most `0.64 G T` when `Φ(c) - f⋆ ≤ 0.29 G`, `Φ = freeEnergy (smoothed φ s) ν γ`
at the stages' parameters, under every noise of the class N3. -/
theorem finalPar_bill_good (hP : P.Valid) (hdim : Module.finrank ℝ E = P.n) (hconv : ConvexOn ℝ Set.univ φ)
    (hlip : ∀ x y, |φ x - φ y| ≤ P.Λ * ‖x - y‖) (hlow : ∀ y, fs ≤ φ y) {c : E}
    (hc : freeEnergy (smoothed φ P.stage.s) P.stage.ν P.stage.γ c - fs ≤ 0.29 * P.G) {N : NoiseSeq}
    (hN : N ∈ noiseN3) :
    (finalM (finalPar P) P.stage.toOctParams).ecostN N φ (octBill φ fs) c ≤
      ENNReal.ofReal (0.64 * P.G * (finalPar P).T) := by
  rw [← finalL_stage P] at hlip
  exact final_bill_good hP.stage.toRegimeCore hdim hconv hlip hlow hc hN

/-- **The bill of the final stage at a valid point within reach of a comparator** `u` with `f̂(u) - f⋆ ≤ G/40` and
`‖u - c‖ ≤ 55 D`, for a convex `Λ`-Lipschitz loss at least `f⋆` in a space of dimension `n`: at most
`G T (0.07 + 91 (D/R₀)²)`, under every noise of the class N3. -/
theorem finalPar_bill_far (hP : P.Valid) (hdim : Module.finrank ℝ E = P.n) (hconv : ConvexOn ℝ Set.univ φ)
    (hlip : ∀ x y, |φ x - φ y| ≤ P.Λ * ‖x - y‖) (hlow : ∀ y, fs ≤ φ y) {c u : E}
    (hfu : smoothed φ P.stage.s u - fs ≤ P.G / 40) (hu : ‖u - c‖ ≤ 55 * P.D) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (finalM (finalPar P) P.stage.toOctParams).ecostN N φ (octBill φ fs) c ≤
      ENNReal.ofReal (P.G * (finalPar P).T * (0.07 + 91 * (P.D / P.R0) ^ 2)) := by
  rw [← finalL_stage P] at hlip
  exact final_bill_far hP.stage.toRegimeCore hdim hconv hlip hlow hfu hu hN

end BcoDim.Main
