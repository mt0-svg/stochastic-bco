/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Spec.Valid
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# The stage's shares at the run's parameters (the shares lemma and the limits of the budget, item (a))

`sharesSpec (hP : PosSpec) : SharesSpec`. With `q = n^ρ`, `s = (C₀ n)^{1/2}` and `R₀ s = q c_R D` (the definition
of `R₀`):

* `b_Lip = 5^{1/2} (π w♯ + 3 D t)/(2 M^{1/2} q c_R D)`, and `w♯ ≤ w_n n Y₀ + (1 + 2ρ_o) D₁`, `w_n ≤ c_R/c_R0`,
  `n ≤ D₁ ≤ D`, `t = (4 log n)^{1/2} ≤ 2ℓ`: `b_Lip ≤ C ℓ/q`; and `b_Lip ≥ 3·5^{1/2} t/(2 M^{1/2} q c_R)` with `t ≥ 1`,
  `M ≤ 3ℓ`, `c_R ≤ c_R0 (1 + C_w 2^{a_w} ℓ^{a_w})`: `1/q ≤ C ℓ^{a_w + 1} b_Lip`.
* `b₄ = 2^{1/2}/(q c_R)`, `b₃ = c₃ b₄`; `b₅ = (D/R₀²) W₂` with `W₂² ≤ c R₀⁴ G/(κ n²)` (`shares_W2sq_le`), so
  `b₅² ≤ c D² G/(κ n²) ≤ c' ℓ⁴ n^{-(g + k)} ≤ c' ℓ⁴ n^{-2ρ}` (`Inputs.Valid.item5`); the burn-in
  `b_bu ≤ 5 r e^{-M} + b₅` with `e^M ≥ 4.07 s/(30·2^{1/2})`.
* `b_S = 5^{1/2} ((π/2) d_S^{1/2} + t)/(2 M^{1/2} q c_R) + b_ng`; `b_norm = 5^{1/2} ((π/2) n^{1/2} + t)/(2 (M C₀ n)^{1/2})
  ≤ 1`.
-/

open Real

namespace BcoDim.Main

/-- The squared `W₂` bias of a stage at the run's parameters: with `h ≤ G/κ²`, `ν ≤ G/n`, `γ = R²/G`,
`L_U ≤ 4κ/n^{1/2}`, `Λ ≤ 5κ`, `C_L² = 2`, `n ≤ R²` and `G κ ≤ c`, it is at most `(80/3 + 80 + 18c) R⁴ G/(κ n²)`. -/
theorem shares_W2sq_le {h ν γ LU Λ CL κ G R n c : ℝ} (hG : 0 < G) (hG1 : G ≤ 1) (hκ : 1 ≤ κ) (hn : 1 ≤ n)
    (hR : n ≤ R ^ 2) (hh0 : 0 ≤ h) (hh : h ≤ G / κ ^ 2) (hν0 : 0 ≤ ν) (hν : ν ≤ G / n) (hγ : γ = R ^ 2 / G)
    (hLU0 : 0 ≤ LU) (hLU : LU ≤ 4 * κ / √n) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ 5 * κ) (hCL : CL ^ 2 = 2)
    (hGκ : G * κ ≤ c) :
    4 / 3 * h ^ 2 * ν * LU * Λ * γ + h ^ 2 * γ ^ 2 * (LU ^ 2 * ν * Λ + 9 * CL ^ 2 * κ ^ 4 * ν ^ 2) ≤
      (80 / 3 + 80 + 18 * c) * (R ^ 4 * G / (κ * n ^ 2)) := by
  have hκ0 : 0 < κ := by linarith
  have hn0 : 0 < n := by linarith
  have hsn : 0 < √n := Real.sqrt_pos.2 hn0
  have hsn2 : √n ^ 2 = n := Real.sq_sqrt hn0.le
  have hsn1 : 1 ≤ √n := by rw [Real.one_le_sqrt]; exact hn
  have hγ0 : 0 ≤ γ := by rw [hγ]; positivity
  have hR0 : 0 < R ^ 2 := by linarith
  -- bounds of the squares and the products of the factors
  have hh2 : h ^ 2 ≤ (G / κ ^ 2) ^ 2 := pow_le_pow_left₀ hh0 hh 2
  have hLU2 : LU ^ 2 ≤ (4 * κ / √n) ^ 2 := pow_le_pow_left₀ hLU0 hLU 2
  have hν2 : ν ^ 2 ≤ (G / n) ^ 2 := pow_le_pow_left₀ hν0 hν 2
  -- term A
  have hA : 4 / 3 * h ^ 2 * ν * LU * Λ * γ ≤ 4 / 3 * (G / κ ^ 2) ^ 2 * (G / n) * (4 * κ / √n) * (5 * κ) * γ := by
    gcongr
  have hA' : 4 / 3 * (G / κ ^ 2) ^ 2 * (G / n) * (4 * κ / √n) * (5 * κ) * γ ≤ 80 / 3 * (R ^ 4 * G / (κ * n ^ 2)) := by
    rw [hγ]
    have e : 4 / 3 * (G / κ ^ 2) ^ 2 * (G / n) * (4 * κ / √n) * (5 * κ) * (R ^ 2 / G) =
        80 / 3 * (R ^ 4 * G / (κ * n ^ 2)) * (G * √n / (κ * R ^ 2)) := by
      field_simp
      rw [show √n ^ 2 = n from hsn2] at *
      nlinarith [hsn2]
    rw [e]
    have hle : G * √n / (κ * R ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : √n ≤ n := by nlinarith
      nlinarith
    have h0 : 0 ≤ 80 / 3 * (R ^ 4 * G / (κ * n ^ 2)) := by positivity
    nlinarith
  -- term B
  have hB : h ^ 2 * γ ^ 2 * (LU ^ 2 * ν * Λ) ≤ (G / κ ^ 2) ^ 2 * γ ^ 2 * ((4 * κ / √n) ^ 2 * (G / n) * (5 * κ)) := by
    gcongr
  have hB' : (G / κ ^ 2) ^ 2 * γ ^ 2 * ((4 * κ / √n) ^ 2 * (G / n) * (5 * κ)) = 80 * (R ^ 4 * G / (κ * n ^ 2)) := by
    rw [hγ, div_pow (4 * κ) (√n), hsn2]
    field_simp
    ring
  -- term C
  have hC : h ^ 2 * γ ^ 2 * (9 * CL ^ 2 * κ ^ 4 * ν ^ 2) ≤ (G / κ ^ 2) ^ 2 * γ ^ 2 * (9 * 2 * κ ^ 4 * (G / n) ^ 2) := by
    rw [hCL]
    gcongr
  have hC' : (G / κ ^ 2) ^ 2 * γ ^ 2 * (9 * 2 * κ ^ 4 * (G / n) ^ 2) ≤ 18 * c * (R ^ 4 * G / (κ * n ^ 2)) := by
    rw [hγ]
    have e : (G / κ ^ 2) ^ 2 * (R ^ 2 / G) ^ 2 * (9 * 2 * κ ^ 4 * (G / n) ^ 2) =
        18 * (G * κ) * (R ^ 4 * G / (κ * n ^ 2)) := by
      field_simp
      ring
    rw [e]
    have h0 : 0 ≤ R ^ 4 * G / (κ * n ^ 2) := by positivity
    nlinarith
  have hsplit : h ^ 2 * γ ^ 2 * (LU ^ 2 * ν * Λ + 9 * CL ^ 2 * κ ^ 4 * ν ^ 2) =
      h ^ 2 * γ ^ 2 * (LU ^ 2 * ν * Λ) + h ^ 2 * γ ^ 2 * (9 * CL ^ 2 * κ ^ 4 * ν ^ 2) := by ring
  rw [hsplit]
  nlinarith [hA, hA', hB, hB', hC, hC']

namespace Point

variable (P : Point)

/-- `Y₀ = 3 (2 + 3ρ_o) + 2 (lo C₁ + C_b^max)/C₁`, the factor of `w_n n` in `w♯` (`h/h₁ = 2/C₁`). -/
noncomputable def shY0 : ℝ := 3 * (2 + 3 * P.A.ρo) + 2 * (P.A.lo * P.A.C1 + P.A.Cbmax) / P.A.C1

theorem shares_wsharp_eq (hC1 : 0 < P.A.C1) (hh : 0 < P.h) :
    P.wsharp = P.wn * P.n * P.shY0 + (1 + 2 * P.A.ρo) * P.D1 / √(2 * π) := by
  have hh1 : P.h1 = P.A.C1 * P.h / 2 := rfl
  have e1 : P.A.C1 * P.h / P.h1 = 2 := by rw [hh1]; field_simp
  have e2 : (P.A.lo * P.A.C1 + P.A.Cbmax) * P.h / P.h1 = 2 * (P.A.lo * P.A.C1 + P.A.Cbmax) / P.A.C1 := by
    rw [hh1]; field_simp
  show P.wn * P.n * ((2 + 3 * P.A.ρo) * (P.A.C1 * P.h / P.h1 + 1) +
    (P.A.lo * P.A.C1 + P.A.Cbmax) * P.h / P.h1) + (1 + 2 * P.A.ρo) * P.D1 / √(2 * π) = _
  rw [e1, e2, shY0]
  ring

/-- The definition of `R₀`, cleared: `R₀ (C₀ n)^{1/2} = n^ρ c_R D`. -/
theorem shares_R0_mul (hs : 0 < √(P.C0 * P.n)) :
    P.R0 * √(P.C0 * P.n) = (P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR * P.D := by
  show (P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR * P.D / √(P.C0 * P.n) * √(P.C0 * P.n) = _
  field_simp

/-- `L₀ = 5^{1/2} G/(2 M^{1/2} n^ρ c_R D)` at the stage. -/
theorem shares_L0_eq (hC0 : 0 < P.C0) (hn : 0 < (P.n : ℝ)) :
    P.stage.L0 = √5 * P.G / (2 * √(P.Mb : ℝ) * ((P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR * P.D)) := by
  have hs : 0 < √(P.C0 * P.n) := Real.sqrt_pos.2 (by positivity)
  have hM : √((P.Mb : ℝ) * P.C0 * P.n) = √(P.Mb : ℝ) * √(P.C0 * P.n) := by
    rw [mul_assoc, Real.sqrt_mul (Nat.cast_nonneg _)]
  show √5 * P.G / (2 * √((P.Mb : ℝ) * P.C0 * P.n) * P.R0) = _
  rw [hM, ← P.shares_R0_mul hs]
  ring

/-- The Gaussian tail at `δ' = n^{-2}`: `t = (4 log n)^{1/2}`. -/
theorem shares_tail_eq : P.stage.tail = √(4 * log (P.n : ℝ)) := by
  show √(2 * log (1 / ((P.n : ℝ) ^ 2)⁻¹)) = _
  rw [one_div, inv_inv, Real.log_pow]
  ring_nf

/-- `1 ≤ t ≤ 2ℓ` once `n ≥ 2` and `log n ≤ ℓ`, `1 ≤ ℓ`. -/
theorem shares_tail_bounds (hn : 2 ≤ (P.n : ℝ)) (hlog : log (P.n : ℝ) ≤ P.ell) (hℓ : 1 ≤ P.ell) :
    1 ≤ P.stage.tail ∧ P.stage.tail ≤ 2 * P.ell := by
  rw [P.shares_tail_eq]
  have hl2 : (1 / 2 : ℝ) ≤ log (P.n : ℝ) := by
    have := Real.log_two_gt_d9
    have : log 2 ≤ log (P.n : ℝ) := Real.log_le_log (by norm_num) hn
    linarith
  refine ⟨?_, ?_⟩
  · rw [Real.one_le_sqrt]; linarith
  · rw [Real.sqrt_le_left (by linarith)]
    nlinarith

/-- The Gaussian part on the far body, `b_Lip = 5^{1/2} (π w♯ + 3 D t)/(2 M^{1/2} n^ρ c_R D)`. -/
theorem shares_bLip_eq (hC0 : 0 < P.C0) (hn : 0 < (P.n : ℝ)) (hG : 0 < P.G) :
    P.stage.bLip = √5 * (π * P.wsharp + 3 * P.D * P.stage.tail) /
      (2 * √(P.Mb : ℝ) * ((P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR * P.D)) := by
  show P.stage.L0 / P.G * (π * P.wsharp + 3 * P.D * P.stage.tail) = _
  rw [P.shares_L0_eq hC0 hn]
  field_simp

/-- The share of item 4, `b₄ = 2^{1/2}/(n^ρ c_R)`. -/
theorem shares_b4_eq (hC0 : 0 < P.C0) (hn : 0 < (P.n : ℝ)) (hG : 0 < P.G) (hR : 0 < P.R0) (hD : 0 < P.D) :
    P.stage.b4 = √2 / ((P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR) := by
  have hs : 0 < √(P.C0 * P.n) := Real.sqrt_pos.2 (by positivity)
  have hid := P.shares_R0_mul hs
  have e : √(2 * P.R0 ^ 2 / (P.C0 * (P.n : ℕ))) = √2 * P.R0 / √(P.C0 * P.n) := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hR.le]
  show P.D / (P.R0 ^ 2 / P.G * P.G) * √(2 * P.R0 ^ 2 / (P.C0 * (P.n : ℕ))) = _
  rw [e]
  have hq : 0 < (P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR := by
    have : 0 < (P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR * P.D := by rw [← hid]; positivity
    exact pos_of_mul_pos_left this hD.le
  have e2 : P.R0 ^ 2 / P.G * P.G = P.R0 ^ 2 := by field_simp
  have e3 : P.D / P.R0 ^ 2 * (√2 * P.R0 / √(P.C0 * P.n)) = √2 * P.D / (P.R0 * √(P.C0 * P.n)) := by
    field_simp
  rw [e2, e3, hid]
  field_simp

/-- The stage's probe scale is `κ`. -/
theorem shares_κo : P.stage.κ = P.κ := by
  show 1 / (1 / P.κ) = P.κ
  rw [one_div_one_div]

/-- `G κ ≤ hDen/C₁` (from `C₁ h ≤ 1`, `h = κ G/hDen`). -/
theorem shares_Gκ (hA : P.A.Valid) (hp : P.Pos) : P.G * P.κ ≤ P.A.hDen / P.A.C1 := by
  have h1 := hp.C1h_le
  have hC1 := hA.C1_pos
  have hD := hA.hDen_pos
  have e : P.h = P.κ * P.G / P.A.hDen := rfl
  rw [le_div_iff₀ hC1]
  rw [e] at h1
  have : P.A.C1 * (P.κ * P.G / P.A.hDen) * P.A.hDen = P.G * P.κ * P.A.C1 := by field_simp
  nlinarith

/-- The squared `W₂` bias of the stage at the run's parameters, once `n ≤ R₀²`. -/
theorem shares_W2sq_point (hA : P.A.Valid) (hp : P.Pos) (hRn : (P.n : ℝ) ≤ P.R0 ^ 2) :
    P.stage.W2sq ≤ (80 / 3 + 80 + 18 * (P.A.hDen / P.A.C1)) * (P.R0 ^ 4 * P.G / (P.κ * (P.n : ℝ) ^ 2)) := by
  have hκo := P.shares_κo
  have hG := hp.G_pos
  have hG1 := hp.G_le_one
  have hκ := hp.κ_ge
  have hn : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hC0 := hp.C0_ge
  have hR := hp.R0_pos
  have hsn : 0 < √(P.n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsn1 : 1 ≤ √(P.n : ℝ) := by rw [Real.one_le_sqrt]; linarith
  have hsnn : √(P.n : ℝ) ≤ P.n := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hγ : P.stage.γ = P.R0 ^ 2 / P.G := rfl
  -- the factors
  have hh : P.stage.h = P.G / (P.C0 * P.κ ^ 2) := by
    show (P.n : ℝ) * (P.G / (P.C0 * P.stage.κ ^ 2 * P.n)) = _
    rw [hκo]; field_simp
  have hh' : P.stage.h ≤ P.G / P.stage.κ ^ 2 := by
    rw [hh, hκo]
    exact div_le_div_of_nonneg_left hG.le (by positivity) (by nlinarith [pow_pos (by linarith : (0:ℝ) < P.κ) 2])
  have hν : P.stage.ν = P.G / (4 * P.C0 * P.n) := rfl
  have hν' : P.stage.ν ≤ P.G / P.n := by
    rw [hν]; exact div_le_div_of_nonneg_left hG.le (by positivity) (by nlinarith)
  have hpi : √(2 : ℝ) * √(2 / π) ≤ 6 / 5 := by
    rw [← Real.sqrt_mul (by norm_num), Real.sqrt_le_left (by norm_num)]
    have := Real.pi_gt_three
    rw [show (2 : ℝ) * (2 / π) = 4 / π by ring, div_le_iff₀ (by positivity)]
    nlinarith
  have hGR : P.G / P.R0 ^ 2 ≤ 1 / P.n := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
  have hLU : P.stage.LU ≤ 4 * P.stage.κ / √(P.n : ℝ) := by
    show 5 / 2 * √2 * P.stage.κ * √(2 / π) / √(P.n : ℝ) + 1 / (P.R0 ^ 2 / P.G) ≤ _
    rw [hκo, one_div_div]
    have h1 : 5 / 2 * √2 * P.κ * √(2 / π) / √(P.n : ℝ) ≤ 3 * P.κ / √(P.n : ℝ) := by
      apply div_le_div_of_nonneg_right _ hsn.le
      have : 5 / 2 * √2 * P.κ * √(2 / π) = 5 / 2 * P.κ * (√2 * √(2 / π)) := by ring
      rw [this]; nlinarith
    have h2 : P.G / P.R0 ^ 2 ≤ P.κ / √(P.n : ℝ) := by
      refine hGR.trans ?_
      rw [div_le_div_iff₀ (by linarith) hsn]; nlinarith
    have : 3 * P.κ / √(P.n : ℝ) + P.κ / √(P.n : ℝ) = 4 * P.κ / √(P.n : ℝ) := by ring
    linarith
  have hLU0 : 0 ≤ P.stage.LU := by
    show 0 ≤ 5 / 2 * √2 * P.stage.κ * √(2 / π) / √(P.n : ℝ) + 1 / (P.R0 ^ 2 / P.G)
    rw [hκo]; have : 0 < P.κ := by linarith
    positivity
  have hΛ : P.stage.Λ ≤ 5 * P.stage.κ := by
    show 5 / 2 * √2 * P.stage.κ + (P.n : ℝ) / (P.R0 ^ 2 / P.G) ≤ _
    rw [hκo]
    have hs2 : √(2 : ℝ) ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h2 : (P.n : ℝ) / (P.R0 ^ 2 / P.G) ≤ 1 := by
      rw [div_div_eq_mul_div, div_le_one (by positivity)]; nlinarith
    nlinarith
  have hΛ0 : 0 ≤ P.stage.Λ := by
    show 0 ≤ 5 / 2 * √2 * P.stage.κ + (P.n : ℝ) / (P.R0 ^ 2 / P.G)
    rw [hκo]; have : 0 < P.κ := by linarith
    positivity
  have hCL : P.stage.CL ^ 2 = 2 := by
    show √2 ^ 2 = 2
    exact Real.sq_sqrt (by norm_num)
  have hh0 : 0 ≤ P.stage.h := by
    rw [hh]
    exact div_nonneg hG.le (mul_nonneg (by linarith) (sq_nonneg _))
  have hν0 : 0 ≤ P.stage.ν := by rw [hν]; positivity
  have key := shares_W2sq_le (h := P.stage.h) (ν := P.stage.ν) (γ := P.stage.γ) (LU := P.stage.LU)
    (Λ := P.stage.Λ) (CL := P.stage.CL) (κ := P.stage.κ) (G := P.G) (R := P.R0) (n := (P.n : ℝ))
    (c := P.A.hDen / P.A.C1) hG hG1 (by rw [hκo]; exact hκ) (by linarith) hRn hh0 hh' hν0 hν' hγ hLU0 hLU hΛ0
    hΛ hCL (by rw [hκo]; exact P.shares_Gκ hA hp)
  have key' : P.stage.W2sq ≤ (80 / 3 + 80 + 18 * (P.A.hDen / P.A.C1)) *
      (P.R0 ^ 4 * P.G / (P.stage.κ * (P.n : ℝ) ^ 2)) := key
  rw [hκo] at key'
  exact key'

end Point

/-- `n ≤ R₀²` at a point where `25 ℓ ≤ c_R0² n^{2ρ}`: `R₀ = n^ρ c_R D/(C₀ n)^{1/2}` with `c_R ≥ c_R0`, `D ≥ n`,
`C₀ = 25ℓ`. -/
theorem Point.shares_n_le_R0sq (P : Point) (hp : P.Pos)
    (hq : 25 / P.A.cR0 ^ 2 * P.ell ≤ ((P.n : ℝ) ^ (P.E.ρ : ℝ)) ^ 2) (hcR0 : 0 < P.A.cR0) :
    (P.n : ℝ) ≤ P.R0 ^ 2 := by
  have hn : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hC0 := hp.C0_ge
  have hs : 0 < √(P.C0 * P.n) := Real.sqrt_pos.2 (by positivity)
  have hid := P.shares_R0_mul hs
  have hs2 : √(P.C0 * P.n) ^ 2 = P.C0 * P.n := Real.sq_sqrt (by positivity)
  have hC0e : P.C0 = 25 * P.ell := rfl
  set q := (P.n : ℝ) ^ (P.E.ρ : ℝ)
  have hcR := hp.cR_ge
  have hD : (P.n : ℝ) ≤ P.D := hp.D1_ge.trans hp.D1_le_D
  have hqcRD : q * P.A.cR0 * P.n ≤ q * P.cR * P.D := by
    have : 0 ≤ q := by positivity
    have := mul_le_mul hcR hD (by linarith) (by linarith)
    nlinarith
  -- `(R₀ s)² = (q c_R D)² ≥ (q c_R0 n)² ≥ 25 ℓ n² ≥ s² n`, with `s² = 25 ℓ n`
  have h1 : (q * P.A.cR0 * P.n) ^ 2 ≤ (P.R0 * √(P.C0 * P.n)) ^ 2 := by
    rw [hid]
    have : 0 ≤ q * P.A.cR0 * P.n := by positivity
    exact pow_le_pow_left₀ this hqcRD 2
  have h2 : (q * P.A.cR0 * P.n) ^ 2 = q ^ 2 * P.A.cR0 ^ 2 * (P.n : ℝ) ^ 2 := by ring
  have h3 : 25 * P.ell ≤ q ^ 2 * P.A.cR0 ^ 2 := by
    have := mul_le_mul_of_nonneg_right hq (sq_nonneg P.A.cR0)
    rw [show 25 / P.A.cR0 ^ 2 * P.ell * P.A.cR0 ^ 2 = 25 * P.ell by field_simp] at this
    linarith
  have h4 : P.C0 * P.n * P.n ≤ (P.R0 * √(P.C0 * P.n)) ^ 2 := by
    have : P.C0 * P.n * P.n ≤ q ^ 2 * P.A.cR0 ^ 2 * (P.n : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h3 (sq_nonneg (P.n : ℝ))
      rw [hC0e]
      nlinarith
    linarith
  rw [mul_pow, hs2] at h4
  have hC0n : 0 < P.C0 * P.n := by positivity
  nlinarith

/-- `n ≤ R₀²` at every large `n`. -/
theorem eventually_n_le_R0sq (hP : PosSpec) {I : Inputs} (hI : I.Valid) :
    I.Eventually fun P => (P.n : ℝ) ≤ P.R0 ^ 2 := by
  have hcR0 := hI.abs.cR0_pos
  have hlt : (0 : ℝ) + (1 : ℕ) * I.c1 < 2 * (I.E.ρ : ℝ) := by
    have h1 := hI.shares
    have h2 := hI.c1_pos
    have h3 : (0 : ℝ) ≤ I.aw := Nat.cast_nonneg _
    push_cast; nlinarith
  have t := Inputs.eventually_polylog_le (I := I) hI.c1_pos hI.g_pos.le (25 / I.A.cR0 ^ 2) 0 (2 * (I.E.ρ : ℝ)) 1 hlt
  obtain ⟨N0, hN0⟩ := (hP I hI).and t
  refine ⟨N0, fun n hn G hG => ?_⟩
  obtain ⟨hp, ht⟩ := hN0 n hn G hG
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  simp only [Real.rpow_zero, mul_one, pow_one] at ht
  refine (⟨I, n, G⟩ : Point).shares_n_le_R0sq hp ?_ hcR0
  show 25 / I.A.cR0 ^ 2 * log (n / G) ≤ ((n : ℝ) ^ (I.E.ρ : ℝ)) ^ 2
  have e : ((n : ℝ) ^ (I.E.ρ : ℝ)) ^ 2 = (n : ℝ) ^ (2 * (I.E.ρ : ℝ)) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (I.E.ρ : ℝ)) 2, ← Real.rpow_mul hn0]
    congr 1
    push_cast
    ring
  rw [e]
  exact ht

end BcoDim.Main
