/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Origin.Spec.Sizes

/-!
# The gradient test's decision and the tilt's sizes

`grad_test_accept_reject : GradDecideSpec` and `tilt_sizes_le : TiltSizesSpec` (Spec/Sizes.lean). The gradient test
accepts a candidate with `|∇M| ≤ gLo η` and rejects one with `|∇M| > clip η`: the radius of the product test is at
most `2 η (2 g² + η²)^{1/2}`, and `x ↦ x² - 2 (2x² + 1)^{1/2}` increases on `[2, ∞)`. The tilt's sizes follow from the
offset's bound `‖p‖ ≤ (1 + 2 ρ_o) D₁ / λ` and the lead's tilt bound `Abs.tiltLead`.
-/

public section

open Real

namespace BcoDim.Origin

/-- The square root of the scaled quadratic `2 (x η)² + η²`. -/
private lemma sizes_sqrt_scaled (x η : ℝ) (hη : 0 < η) :
    √(2 * (x * η) ^ 2 + η ^ 2) = η * √(2 * x ^ 2 + 1) := by
  rw [show 2 * (x * η) ^ 2 + η ^ 2 = η ^ 2 * (2 * x ^ 2 + 1) by ring,
    Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη.le]

/-- The radius of the product test is at most `η (2 g² + η²)^{1/2}` once `s ≤ η²` and `s t ≤ η⁴`. -/
private lemma sizes_radius_le (s t g η : ℝ) (hη : 0 < η) (hs : s ≤ η ^ 2) (hst : s * t ≤ η ^ 4) :
    √(2 * s * g ^ 2 + s * t) ≤ η * √(2 * g ^ 2 + η ^ 2) := by
  have h1 : 2 * s * g ^ 2 + s * t ≤ η ^ 2 * (2 * g ^ 2 + η ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg g)]
  calc √(2 * s * g ^ 2 + s * t) ≤ √(η ^ 2 * (2 * g ^ 2 + η ^ 2)) := Real.sqrt_le_sqrt h1
    _ = η * √(2 * g ^ 2 + η ^ 2) := by rw [Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη.le]

/-- `x ↦ x² - 2 (2x² + 1)^{1/2}` is strictly increasing on `[2, ∞)`: for `2 ≤ a < b` the difference is
`(q - p) (p + q - 4) / 2 > 0` with `p = (2a² + 1)^{1/2} ≥ 3` and `q = (2b² + 1)^{1/2}`. -/
private lemma sizes_quad_mono {a b : ℝ} (ha : 2 ≤ a) (hab : a < b) :
    a ^ 2 - 2 * √(2 * a ^ 2 + 1) < b ^ 2 - 2 * √(2 * b ^ 2 + 1) := by
  have hp : √(2 * a ^ 2 + 1) ^ 2 = 2 * a ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hq : √(2 * b ^ 2 + 1) ^ 2 = 2 * b ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hp0 := Real.sqrt_nonneg (2 * a ^ 2 + 1)
  have ha2 : 4 ≤ a ^ 2 := by nlinarith
  have hp3 : 3 ≤ √(2 * a ^ 2 + 1) := by nlinarith
  have hb : 0 < b := by linarith
  have hpq : √(2 * a ^ 2 + 1) < √(2 * b ^ 2 + 1) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith [mul_pos (sub_pos.mpr hab) (show (0 : ℝ) < a + b by linarith)])
  nlinarith [mul_pos (sub_pos.mpr hpq) (show (0 : ℝ) < √(2 * a ^ 2 + 1) + √(2 * b ^ 2 + 1) - 4 by linarith)]

theorem grad_test_accept_reject : GradDecideSpec := by
  intro A n N c0 η g P hA hn hc0 hη hg hN hP
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq1 : 1 ≤ √(n : ℝ) := by simpa using Real.sqrt_le_sqrt hn1
  have hsqpos : 0 < √(n : ℝ) := by linarith
  have hNpos : (0 : ℝ) < N := by
    have hpos : 0 < c0 * √(n : ℝ) / η ^ 2 := div_pos (mul_pos hc0 hsqpos) (pow_pos hη 2)
    linarith
  have hcn : c0 * √(n : ℝ) ≤ N * η ^ 2 := (div_le_iff₀ (pow_pos hη 2)).mp hN
  have hc1 : c0 * 1 ≤ c0 * √(n : ℝ) := mul_le_mul_of_nonneg_left hsq1 hc0.le
  have hs : c0 / (N : ℝ) ≤ η ^ 2 := by
    rw [div_le_iff₀ hNpos]
    nlinarith
  have hst : c0 / (N : ℝ) * ((n : ℝ) * c0 / (N : ℝ)) ≤ η ^ 4 := by
    have h2 : (c0 * √(n : ℝ)) ^ 2 ≤ (N * η ^ 2) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hc0.le (Real.sqrt_nonneg _)) hcn 2
    have hsq : (c0 * √(n : ℝ)) ^ 2 = c0 ^ 2 * n := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos hNpos hNpos)]
    nlinarith [h2, hsq]
  obtain ⟨x, rfl⟩ : ∃ x, g = x * η := ⟨g / η, (div_mul_cancel₀ g hη.ne').symm⟩
  have hx0 : 0 ≤ x := (mul_nonneg_iff_of_pos_right hη).mp hg
  have hrad := sizes_radius_le (c0 / (N : ℝ)) ((n : ℝ) * c0 / (N : ℝ)) (x * η) η hη hs hst
  rw [sizes_sqrt_scaled x η hη] at hrad
  obtain ⟨hPlo, hPhi⟩ := abs_le.mp hP
  refine ⟨fun hgle => ?_, fun hPle => ?_⟩
  · -- accept: `x ≤ gLo`, so `P ≤ η² (x² + 2 (2x²+1)^{1/2}) ≤ η² gTest`
    have hxle : x ≤ A.gLo := le_of_mul_le_mul_right hgle hη
    have hx2 : x ^ 2 ≤ A.gLo ^ 2 := pow_le_pow_left₀ hx0 hxle 2
    have hr : √(2 * x ^ 2 + 1) ≤ √(2 * A.gLo ^ 2 + 1) := Real.sqrt_le_sqrt (by linarith)
    have hgauss : x ^ 2 + 2 * √(2 * x ^ 2 + 1) ≤ A.gTest := by
      linarith [hA.gradAccept]
    have h3 : η ^ 2 * (x ^ 2 + 2 * √(2 * x ^ 2 + 1)) ≤ η ^ 2 * A.gTest :=
      mul_le_mul_of_nonneg_left hgauss (sq_nonneg η)
    nlinarith [hPhi, hrad, h3]
  · -- reject: `clip < x`, so `P ≥ η² (x² - 2 (2x²+1)^{1/2}) > η² (clip² - 2 (2 clip² + 1)^{1/2}) ≥ η² gTest`
    by_contra hlt
    have hCx : A.clip < x := lt_of_mul_lt_mul_right (not_le.mp hlt) hη.le
    have hf := sizes_quad_mono hA.two_le_clip hCx
    have hlow : η ^ 2 * (x ^ 2 - 2 * √(2 * x ^ 2 + 1)) ≤ P := by
      nlinarith [hPlo, hrad]
    have hup : P ≤ η ^ 2 * (A.clip ^ 2 - 2 * √(2 * A.clip ^ 2 + 1)) := by
      have := mul_le_mul_of_nonneg_right hA.gradReject (sq_nonneg η)
      nlinarith [hPle, this]
    have hmul := mul_lt_mul_of_pos_left hf (pow_pos hη 2)
    nlinarith [hlow, hup, hmul]

/-- The offset's bound `‖p‖ ≤ (1 + 2 ρ_o) D₁ / λ` and the three tilt terms of the lead (the sizes of the tilt). -/
theorem tilt_sizes_le : TiltSizesSpec := by
  intro A P D1 E _ o u c p hA hP hD1 hη hD hclip hCB hcs ho hu hc hp
  have hh : 0 < P.h := hP.h_pos
  have hτ : 0 < P.τ0 := hP.τ0_pos
  have hnpos : (0 : ℝ) < P.n := by
    have : (1 : ℝ) ≤ P.n := by exact_mod_cast hP.pos_n
    linarith
  have hAp : 0 < P.Ap := hP.Ap_pos
  have hCB0 : 0 < P.CB := hP.CB_pos
  have hcsA : 0 < A.cs := hA.cs_pos
  have hcs0 : 0 < P.cs := by rw [hcs]; exact hcsA
  have hCBA : 0 < A.CB := hA.CB_pos
  have hcp : 0 < A.cp := hA.cp_pos
  have hρ : 0 ≤ A.ρo := by
    unfold Abs.ρo
    exact div_nonneg (mul_nonneg hA.dTest_pos.le hA.C1_pos.le) hcp.le
  have hq : 0 < 1 + 2 * A.ρo := by linarith
  have h1ρ : 0 < 1 + A.ρo := by linarith
  have hlam : 0 < P.lam := by
    unfold PeelParams.lam
    exact div_pos (mul_pos (mul_pos hAp hnpos) hCB0) hτ
  have hεpos : 0 < P.ε := by
    unfold PeelParams.ε
    exact div_pos (mul_pos (mul_pos (mul_pos hcs0 hCB0) hAp) hnpos) (pow_pos hP.D_pos 2)
  have hτ0' : P.τ0 ≠ 0 := hτ.ne'
  have hcs0' : P.cs ≠ 0 := hcs0.ne'
  have hCB0' : P.CB ≠ 0 := hCB0.ne'
  have hAp0 : P.Ap ≠ 0 := hAp.ne'
  have hn0 : (P.n : ℝ) ≠ 0 := hnpos.ne'
  have hD0 : P.D ≠ 0 := hP.D_pos.ne'
  have hD10 : D1 ≠ 0 := hD1.ne'
  have hh0 : P.h ≠ 0 := hh.ne'
  have hACB0 : A.CB ≠ 0 := hCBA.ne'
  have h1ρ0 : 1 + A.ρo ≠ 0 := h1ρ.ne'
  have hlamε : P.lam / P.ε = P.D ^ 2 / (P.τ0 * P.cs) := by
    unfold PeelParams.lam PeelParams.ε
    field_simp
  have hεeq : P.ε = P.lam * (P.cs * P.τ0 / P.D ^ 2) := by
    unfold PeelParams.lam PeelParams.ε
    field_simp
  have hcmaxD : P.cmax * D1 = P.τ0 * (A.clip * A.cp) / A.CB := by
    unfold PeelParams.cmax
    rw [hη, hclip, hCB]
    field_simp
  have hp1 : ‖p‖ ≤ (1 + 2 * A.ρo) * D1 / P.lam := by
    refine hp.trans ?_
    exact div_le_div_of_nonneg_right (by linarith) hlam.le
  have hp' : ‖p‖ * P.lam ≤ (1 + 2 * A.ρo) * D1 := (le_div_iff₀ hlam).mp hp1
  have hp'' : P.lam * ‖p‖ ≤ (1 + 2 * A.ρo) * D1 := by linarith [hp']
  have hcD1 : ‖c‖ * D1 ≤ P.τ0 * (A.clip * A.cp) / A.CB := by
    have := mul_le_mul_of_nonneg_right hc hD1.le
    rw [hcmaxD] at this
    exact this
  have h4 : (1 + 2 * A.ρo) * (P.τ0 * (A.clip * A.cp) / A.CB) ≤ A.ct * P.τ0 := by
    rw [show (1 + 2 * A.ρo) * (P.τ0 * (A.clip * A.cp) / A.CB)
        = P.τ0 * (A.clip * A.cp * (1 + 2 * A.ρo)) / A.CB by ring, div_le_iff₀ hCBA]
    nlinarith [mul_le_mul_of_nonneg_left hA.tiltLead hτ.le]
  -- part 1: the offset's bound
  have part1 : ‖p‖ ≤ (1 + 2 * A.ρo) * D1 / P.lam := hp1
  -- part 2: the lead's tilt term
  have part2 : P.lam * ‖c‖ * ‖p‖ ≤ A.ct * P.τ0 := by
    have hcm : 0 ≤ P.cmax := (norm_nonneg c).trans hc
    have h2 : ‖c‖ * (P.lam * ‖p‖) ≤ P.cmax * ((1 + 2 * A.ρo) * D1) :=
      mul_le_mul hc hp'' (mul_nonneg hlam.le (norm_nonneg p)) hcm
    have h3 : P.cmax * ((1 + 2 * A.ρo) * D1) = (1 + 2 * A.ρo) * (P.cmax * D1) := by ring
    rw [hcmaxD] at h3
    nlinarith [h2, h3, h4]
  -- part 3: the regularised tilt term
  have hwq : (1 + 2 * A.ρo) * (‖c‖ * D1) ≤ A.ct * P.τ0 :=
    le_trans (mul_le_mul_of_nonneg_left hcD1 hq.le) h4
  have part3 : P.lam * ‖c‖ ^ 2 / P.ε ≤ A.ct ^ 2 * (1 + A.ρo) ^ 2 / (A.cs * (1 + 2 * A.ρo) ^ 2) * P.τ0 := by
    have hL : P.lam * ‖c‖ ^ 2 / P.ε = (1 + A.ρo) ^ 2 * (D1 * ‖c‖) ^ 2 / (P.τ0 * A.cs) := by
      rw [show P.lam * ‖c‖ ^ 2 / P.ε = P.lam / P.ε * ‖c‖ ^ 2 by ring, hlamε, hD, hcs]
      ring
    have hR : A.ct ^ 2 * (1 + A.ρo) ^ 2 / (A.cs * (1 + 2 * A.ρo) ^ 2) * P.τ0
        = A.ct ^ 2 * (1 + A.ρo) ^ 2 * P.τ0 / (A.cs * (1 + 2 * A.ρo) ^ 2) := by ring
    rw [hL, hR, div_le_div_iff₀ (mul_pos hτ hcsA) (mul_pos hcsA (pow_pos hq 2))]
    have hsq : ((1 + 2 * A.ρo) * (‖c‖ * D1)) ^ 2 ≤ (A.ct * P.τ0) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hq.le (mul_nonneg (norm_nonneg c) hD1.le)) hwq 2
    nlinarith [mul_le_mul_of_nonneg_left hsq (mul_nonneg (sq_nonneg (1 + A.ρo)) hcsA.le)]
  -- part 4: the regularised offset term
  have part4 : P.lam * P.ε * ‖p‖ ^ 2 / 4 ≤ A.cs * (1 + 2 * A.ρo) ^ 2 / (4 * (1 + A.ρo) ^ 2) * P.τ0 := by
    have hsq2 : (P.lam * ‖p‖) ^ 2 ≤ ((1 + 2 * A.ρo) * D1) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hlam.le (norm_nonneg p)) hp'' 2
    have hLHS : P.lam * P.ε * ‖p‖ ^ 2 / 4 = (P.lam * ‖p‖) ^ 2 * (P.cs * P.τ0) / (4 * P.D ^ 2) := by
      rw [hεeq]
      ring
    have hD2 : P.D ^ 2 = (1 + A.ρo) ^ 2 * D1 ^ 2 := by
      rw [hD]
      ring
    rw [hLHS]
    have hcsτ : 0 ≤ P.cs * P.τ0 := (mul_pos hcs0 hτ).le
    calc (P.lam * ‖p‖) ^ 2 * (P.cs * P.τ0) / (4 * P.D ^ 2)
        ≤ ((1 + 2 * A.ρo) * D1) ^ 2 * (P.cs * P.τ0) / (4 * P.D ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq2 hcsτ) (by positivity)
      _ = A.cs * (1 + 2 * A.ρo) ^ 2 / (4 * (1 + A.ρo) ^ 2) * P.τ0 := by
          rw [hD2, hcs]
          field_simp
  exact ⟨part1, part2, part3, part4⟩

end BcoDim.Origin
