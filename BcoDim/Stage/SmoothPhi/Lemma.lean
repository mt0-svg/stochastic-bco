/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.SmoothPhi.Gibbs
public import BcoDim.Stage.Spec.SmoothPhi

@[expose] public section

/-!
# Lemma 4.2 of the paper

`lemmaSmoothPhi : LemmaSmoothPhi` (BcoDim/Stage/Spec/SmoothPhi.lean): the conclusions of Gibbs.lean at
`L = (5/2) C_L n^{-1/2}`, `ν = G/(4 C₀ n)`, `γ = R²/G`. The constants of the bound `Φ(c) ≤ f̂(c) + G/50` (`smoothPhi_consts`): with
`σ = √(νγ) = R/(2√(C₀ n))` the two error terms of `freeEnergy_le` are `(G/(4C₀)) log(1/λ)` and
`5 C_L R λ/(4√(C₀ n))`; at `λ = min 1 (G √(C₀ n)/(125 C_L R))` each is at most `G/100`, the first since
`125 C_L R/(G √(C₀ n)) ≤ 250 C_L R/(G √n)` and `25 log(250 C_L R/(G √n)) ≤ C₀`.
-/

open MeasureTheory Real

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage

open BcoDim.Count

/-- The constants of the bound `Φ(c) ≤ f̂(c) + G/50` of Lemma 4.2 of the paper. -/
theorem smoothPhi_consts {G R CL C0 N : ℝ} (hN : 1 ≤ N) (hG : 0 < G) (hR : 0 < R) (hCL : 0 < CL)
    (hC0 : 25 ≤ C0) (hlog : 25 * Real.log (250 * CL * R / (G * Real.sqrt N)) ≤ C0) :
    ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧ G / (4 * C0) * Real.log (1 / lam) ≤ G / 100 ∧
      5 * CL * R / (4 * Real.sqrt (C0 * N)) * lam ≤ G / 100 := by
  have hC0p : 0 < C0 := by linarith
  have hNp : 0 < N := by linarith
  have hs : 0 < Real.sqrt (C0 * N) := Real.sqrt_pos.mpr (mul_pos hC0p hNp)
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNp
  have hsle : Real.sqrt N ≤ Real.sqrt (C0 * N) := Real.sqrt_le_sqrt (by nlinarith)
  have hX : 0 < G * Real.sqrt (C0 * N) / (125 * CL * R) := by positivity
  have hXeq : 5 * CL * R / (4 * Real.sqrt (C0 * N)) * (G * Real.sqrt (C0 * N) / (125 * CL * R)) = G / 100 := by
    field_simp
    ring
  have hA : 0 < 5 * CL * R / (4 * Real.sqrt (C0 * N)) := by positivity
  rcases le_total 1 (G * Real.sqrt (C0 * N) / (125 * CL * R)) with hX1 | hX1
  · refine ⟨1, one_pos, le_rfl, ?_, ?_⟩
    · rw [div_one, Real.log_one, mul_zero]; positivity
    · rw [← hXeq]; exact mul_le_mul_of_nonneg_left hX1 hA.le
  · refine ⟨_, hX, hX1, ?_, hXeq.le⟩
    have hlg : Real.log (1 / (G * Real.sqrt (C0 * N) / (125 * CL * R))) ≤ C0 / 25 := by
      rw [one_div_div]
      have hle : 125 * CL * R / (G * Real.sqrt (C0 * N)) ≤ 250 * CL * R / (G * Real.sqrt N) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hp : 0 < CL * R * G := by positivity
        nlinarith
      have := Real.log_le_log (by positivity) hle
      linarith
    calc G / (4 * C0) * Real.log (1 / (G * Real.sqrt (C0 * N) / (125 * CL * R)))
        ≤ G / (4 * C0) * (C0 / 25) := mul_le_mul_of_nonneg_left hlg (by positivity)
      _ = G / 100 := by field_simp; ring

/-- Lemma 4.2 of the paper. -/
theorem lemmaSmoothPhi : LemmaSmoothPhi := by
  intro E _ _ _ _ _ P fh ψs hn h1n hG hR hCL hC0 hlog hfc hlip hlow
  have hN : (1 : ℝ) ≤ P.n := by exact_mod_cast h1n
  have hNp : (0 : ℝ) < P.n := by linarith
  have hC0p : 0 < P.C0 := by linarith
  have hν : 0 < P.ν := by
    unfold OctParams.ν
    exact div_pos hG (mul_pos (mul_pos (by norm_num) hC0p) hNp)
  have hγ : 0 < P.γ := by
    unfold OctParams.γ
    exact div_pos (pow_pos hR 2) hG
  have hL : 0 ≤ 5 / 2 * P.CL / Real.sqrt P.n := div_nonneg (by positivity) (Real.sqrt_nonneg _)
  have H : GibbsHyp fh (5 / 2 * P.CL / Real.sqrt P.n) ψs P.ν P.γ := ⟨hL, hlip, hlow, hν, hγ⟩
  refine ⟨H.firstOrder_freeEnergy hfc, H.freeEnergy_ge, H.fh_add_gibbsMean_le hfc, fun c => ?_, fun c => ?_⟩
  · obtain ⟨lam, hl0, hl1, hT1, hT2⟩ := smoothPhi_consts hN hG hR hCL hC0 hlog
    have hb := H.freeEnergy_le c hl0 hl1
    rw [hn] at hb
    have hs : 0 < Real.sqrt (P.C0 * P.n) := Real.sqrt_pos.mpr (mul_pos hC0p hNp)
    have hsN : 0 < Real.sqrt (P.n : ℝ) := Real.sqrt_pos.mpr hNp
    have hσ : Real.sqrt (P.ν * P.γ) = P.R / (2 * Real.sqrt (P.C0 * P.n)) := by
      have e : P.ν * P.γ = (P.R / (2 * Real.sqrt (P.C0 * P.n))) ^ 2 := by
        unfold OctParams.ν OctParams.γ
        rw [div_pow, mul_pow, Real.sq_sqrt (mul_pos hC0p hNp).le]
        field_simp
        ring
      rw [e, Real.sqrt_sq (by positivity)]
    have e1 : P.ν * (P.n : ℝ) * Real.log (1 / lam) = P.G / (4 * P.C0) * Real.log (1 / lam) := by
      unfold OctParams.ν
      field_simp
    have e2 : 5 / 2 * P.CL / Real.sqrt P.n * lam * Real.sqrt (P.ν * P.γ) * Real.sqrt P.n =
        5 * P.CL * P.R / (4 * Real.sqrt (P.C0 * P.n)) * lam := by
      rw [hσ]
      field_simp
      ring
    rw [e1, e2] at hb
    linarith
  · have h := H.sq_norm_gibbsMean_le hfc c
    have hp := mul_nonneg hγ.le (sub_nonneg.mpr (H.freeEnergy_ge c))
    have hq : 0 ≤ P.R ^ 2 / (2 * P.C0) := by positivity
    linarith

end BcoDim.Stage
