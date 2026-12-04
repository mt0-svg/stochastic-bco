/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Spec.Valid

@[expose] public section

/-!
# The count's constants at the run's parameters: identities

The constants of `CountParams` (BcoDim/Count/Spec/Params.lean) at `Point.count`, written through the stage's shares,
`K R₀/D`, `R₀/D`, `σ̂`, `λ_δ` and the constants of `Abs` (the limits of the budget): the noise part of the sign sums is
`c_W`, the tilt part `8 c_δ`, the span part `win c_W (b_F + b_S)²/(2 c_s b_F)`, `t₀⋆ = (G/R₀)(Q/(K b_F))^{1/2}` with
`Q = cntQ`, and the lead's constant is its limit `cLeadLim` plus terms in `b_F`, `b_S` and `1/κ`.
-/

open Real

namespace BcoDim.Main

/-- The constant `Q` of `t₀⋆ = (G/R₀)(Q/(K b_F))^{1/2}`. -/
noncomputable def cntQ (A : Abs) : ℝ :=
  2 * A.lo * A.C1 * A.win * A.cW / (A.τDen ^ 2 * A.CB) +
    (A.clip * A.cp) ^ 2 * A.win * A.cW * (1 + A.ρo) ^ 2 / (A.τDen ^ 2 * A.CB ^ 2 * A.cs)

namespace Point

variable {P : Point}

/-- The positivity facts the identities use. -/
structure CntPos (P : Point) : Prop where
  G : 0 < P.G
  n : (0 : ℝ) < P.n
  κ : 0 < P.κ
  D1 : 0 < P.D1
  ρo : 0 < 1 + P.A.ρo
  R0 : 0 < P.R0
  K : (0 : ℝ) < P.K
  bF : 0 < P.bF
  CB : 0 < P.A.CB
  cs : 0 < P.A.cs
  win : 0 < P.A.win
  cW : 0 < P.A.cW
  τDen : 0 < P.A.τDen
  hDen : 0 < P.A.hDen
  cp : 0 < P.A.cp

theorem cntPos (hA : P.A.Valid) (hp : P.Pos) : P.CntPos where
  G := hp.G_pos
  n := by have := hp.n_ge; exact_mod_cast (show 0 < P.n by omega)
  κ := by linarith [hp.κ_ge]
  D1 := by linarith [hp.D1_ge, (show (0 : ℝ) < P.n by have := hp.n_ge; exact_mod_cast (show 0 < P.n by omega))]
  ρo := by
    have : 0 ≤ P.A.ρo := (div_pos (mul_pos hA.dTest_pos hA.C1_pos) hA.cp_pos).le
    linarith
  R0 := hp.R0_pos
  K := by have := hp.K_ge; have := hp.r_ge; have : (0 : ℝ) < 8 * √2 := by positivity
          nlinarith
  bF := hp.bF_pos
  CB := hA.CB_pos
  cs := hA.cs_pos
  win := hA.win_pos
  cW := hA.cW_pos
  τDen := hA.τDen_pos
  hDen := hA.hDen_pos
  cp := hA.cp_pos

theorem cnt_D_eq : P.D = (1 + P.A.ρo) * P.D1 := rfl

/-- `C_noise = c_W` (`win = τDen`). -/
theorem cnt_cnoise (hA : P.A.Valid) (c : P.CntPos) : P.count.cnoise = P.A.cW := by
  show P.R0 ^ 2 / (2 * P.G) * (P.K : ℝ) * (2 * P.bF * P.G /
    (P.R0 ^ 2 * P.K * P.bF / (P.A.win * P.A.cW * P.n * P.A.CB) * P.n * P.A.CB / (P.G / P.A.τDen))) /
      P.G = P.A.cW
  rw [hA.win_eq]
  have := c.G; have := c.n; have := c.R0; have := c.K; have := c.bF; have := c.CB; have := c.cW
  have := c.τDen
  field_simp

theorem cnt_Ap_pos (c : P.CntPos) : 0 < P.Ap := by
  have := c.R0; have := c.K; have := c.bF; have := c.win; have := c.cW; have := c.n; have := c.CB
  unfold Point.Ap; positivity

theorem cnt_h_pos (c : P.CntPos) : 0 < P.h := by
  have := c.κ; have := c.G; have := c.hDen; unfold Point.h; positivity

theorem cnt_τ0_pos (c : P.CntPos) : 0 < P.τ0 := by
  have := c.G; have := c.τDen; unfold Point.τ0; positivity

theorem cnt_D_pos (c : P.CntPos) : 0 < P.D := by
  rw [cnt_D_eq]; exact mul_pos c.ρo c.D1

theorem cnt_ε_pos (c : P.CntPos) : 0 < P.ε := by
  have := cnt_Ap_pos c; have := c.cs; have := c.CB; have := c.n; have := cnt_D_pos c
  unfold Point.ε; positivity

/-- `C_tilt = 8 c_δ`. -/
theorem cnt_ctilt (hA : P.A.Valid) (c : P.CntPos) : P.count.ctilt = 8 * P.A.cδ := by
  show P.R0 ^ 2 / (2 * P.G) * (P.K : ℝ) *
    (2 * (P.Ap * P.n / P.h / (P.Ap * P.n * P.A.CB / P.τ0)) * P.δt) ^ 2 / (P.ε * P.G) = 8 * P.A.cδ
  have hAp := cnt_Ap_pos c; have hh := cnt_h_pos c; have hτ := cnt_τ0_pos c; have hε := cnt_ε_pos c
  have := c.G; have := c.n; have := c.R0; have := c.K; have := c.CB; have := hA.cδ_pos
  have hX : 0 ≤ 2 * P.ε * P.A.cδ * P.G / (P.R0 ^ 2 / (2 * P.G) * P.K) := by positivity
  have e1 : 2 * (P.Ap * P.n / P.h / (P.Ap * P.n * P.A.CB / P.τ0)) * P.δt =
      2 * √(2 * P.ε * P.A.cδ * P.G / (P.R0 ^ 2 / (2 * P.G) * P.K)) := by
    unfold Point.δt
    field_simp
  rw [e1, mul_pow, Real.sq_sqrt hX]
  field_simp
  ring

/-- `c_sp = win c_W (b_F + b_S)²/(2 c_s b_F)`. -/
theorem cnt_csp (c : P.CntPos) :
    P.count.csp = P.A.win * P.A.cW * (P.bF + P.stage.bS) ^ 2 / (2 * P.A.cs * P.bF) := by
  show P.R0 ^ 2 / (2 * P.G) * (P.K : ℝ) * ((P.bF + P.stage.bS) * P.G / P.D) ^ 2 / (P.ε * P.G) = _
  have := c.G; have := c.n; have := c.R0; have := c.K; have := c.CB; have := c.bF; have := c.cs
  have := c.win; have := c.cW; have := cnt_D_pos c
  unfold Point.ε Point.Ap
  field_simp

/-- `t₀⋆ = (G/R₀)(Q/(K b_F))^{1/2}`. -/
theorem cnt_t0star (c : P.CntPos) :
    P.count.t0star = P.G / P.R0 * √(cntQ P.A / (P.K * P.bF)) := by
  show √(2 * (P.Ap * P.n / P.h / (P.Ap * P.n * P.A.CB / P.τ0) ^ 2) * (P.A.lo * P.A.C1 * P.h) +
    (P.τ0 / (P.A.CB * P.h) * (P.A.clip * P.η)) ^ 2 / P.ε) = _
  have hAp := cnt_Ap_pos c; have hh := cnt_h_pos c; have hτ := cnt_τ0_pos c
  have := c.G; have := c.n; have := c.R0; have := c.K; have := c.CB; have := c.bF; have := c.cs
  have := c.win; have := c.cW; have := c.τDen; have := c.D1; have := c.ρo
  have e : 2 * (P.Ap * P.n / P.h / (P.Ap * P.n * P.A.CB / P.τ0) ^ 2) * (P.A.lo * P.A.C1 * P.h) +
      (P.τ0 / (P.A.CB * P.h) * (P.A.clip * P.η)) ^ 2 / P.ε =
      (P.G / P.R0) ^ 2 * (cntQ P.A / (P.K * P.bF)) := by
    unfold Point.ε Point.η Point.τ0 cntQ
    rw [cnt_D_eq]
    unfold Point.Ap
    field_simp
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- `λ_δ = log(128 n)`. -/
theorem cnt_lamδ (c : P.CntPos) : P.count.lamδ = log (128 * P.n) := by
  show log (2 / (1 / (64 * (P.n : ℝ)))) = _
  have := c.n
  congr 1
  field_simp
  ring

theorem cnt_σh : P.σh = P.A.cσ / √P.count.lamδ := rfl

/-- The lead's constant: its limit, the terms in `b_F`, `b_S`, and `cmpLev hDen/(κ C_B)`. -/
theorem cnt_cLead (c : P.CntPos) :
    P.count.cLead = 4 * P.A.τDen ^ 2 * P.bF * P.count.cZB / (P.A.win * P.A.cW) + 4 * P.A.τDen * P.bF +
      ((2 * P.A.lo + 1) * P.A.C1 / P.A.CB + P.A.cmpLev * P.A.hDen / (P.κ * P.A.CB)) +
      (2 * P.A.clip * P.A.cp * (1 + 2 * P.A.ρo) / P.A.CB +
        (P.A.clip * P.A.cp) ^ 2 * (1 + P.A.ρo) ^ 2 / (P.A.cs * P.A.CB ^ 2) +
        P.A.cs * (1 + 2 * P.A.ρo) ^ 2 / (4 * (1 + P.A.ρo) ^ 2)) +
      P.A.τDen ^ 2 * (P.bF + P.stage.bS) ^ 2 / P.A.cs := by
  have hAp := cnt_Ap_pos c; have hh := cnt_h_pos c; have hτ := cnt_τ0_pos c; have hε := cnt_ε_pos c
  have := c.G; have := c.n; have := c.R0; have := c.K; have := c.CB; have := c.bF; have := c.cs
  have := c.win; have := c.cW; have := c.τDen; have := c.D1; have := c.ρo; have := c.κ; have := c.hDen
  have := c.cp
  have hD := cnt_D_pos c
  have e1 : 2 * (P.Ap * P.n * P.A.CB / P.τ0) * P.count.cZB * P.G / (P.R0 ^ 2 / (2 * P.G) * P.τ0 * P.K) =
      4 * P.A.τDen ^ 2 * P.bF * P.count.cZB / (P.A.win * P.A.cW) := by
    unfold Point.Ap Point.τ0; field_simp; ring
  have e2 : 4 * P.bF * P.G / P.τ0 = 4 * P.A.τDen * P.bF := by unfold Point.τ0; field_simp
  have e3 : P.Ap * P.n / P.h / (P.Ap * P.n * P.A.CB / P.τ0) *
      ((2 * P.A.lo + 1) * P.A.C1 * P.h + P.A.cmpLev * P.G) / P.τ0 =
      (2 * P.A.lo + 1) * P.A.C1 / P.A.CB + P.A.cmpLev * P.A.hDen / (P.κ * P.A.CB) := by
    unfold Point.h; field_simp
  have e4 : 2 * (P.τ0 / (P.A.CB * P.h) * (P.A.clip * P.η)) * ((1 + 2 * P.A.ρo) * P.D1) / P.τ0 +
      P.Ap * P.n * P.A.CB / P.τ0 * (P.τ0 / (P.A.CB * P.h) * (P.A.clip * P.η)) ^ 2 / (P.ε * P.τ0) +
      P.ε * ((1 + 2 * P.A.ρo) * P.D1) ^ 2 / (4 * (P.Ap * P.n * P.A.CB / P.τ0) * P.τ0) =
      2 * P.A.clip * P.A.cp * (1 + 2 * P.A.ρo) / P.A.CB +
        (P.A.clip * P.A.cp) ^ 2 * (1 + P.A.ρo) ^ 2 / (P.A.cs * P.A.CB ^ 2) +
        P.A.cs * (1 + 2 * P.A.ρo) ^ 2 / (4 * (1 + P.A.ρo) ^ 2) := by
    unfold Point.ε Point.η
    rw [cnt_D_eq]
    field_simp
  have e5 : P.Ap * P.n * P.A.CB / P.τ0 * ((P.bF + P.stage.bS) * P.G / P.D) ^ 2 / (P.ε * P.τ0) =
      P.A.τDen ^ 2 * (P.bF + P.stage.bS) ^ 2 / P.A.cs := by
    unfold Point.ε Point.τ0; field_simp
  show 2 * (P.Ap * P.n * P.A.CB / P.τ0) * P.count.cZB * P.G / (P.R0 ^ 2 / (2 * P.G) * P.τ0 * P.K) +
      4 * P.bF * P.G / P.τ0 +
      P.Ap * P.n / P.h / (P.Ap * P.n * P.A.CB / P.τ0) *
        ((2 * P.A.lo + 1) * P.A.C1 * P.h + P.A.cmpLev * P.G) / P.τ0 +
      (2 * (P.τ0 / (P.A.CB * P.h) * (P.A.clip * P.η)) * ((1 + 2 * P.A.ρo) * P.D1) / P.τ0 +
        P.Ap * P.n * P.A.CB / P.τ0 * (P.τ0 / (P.A.CB * P.h) * (P.A.clip * P.η)) ^ 2 / (P.ε * P.τ0) +
        P.ε * ((1 + 2 * P.A.ρo) * P.D1) ^ 2 / (4 * (P.Ap * P.n * P.A.CB / P.τ0) * P.τ0)) +
      P.Ap * P.n * P.A.CB / P.τ0 * ((P.bF + P.stage.bS) * P.G / P.D) ^ 2 / (P.ε * P.τ0) = _
  rw [e1, e2, e3, e4, e5]

/-- `c_ℓ = (K R₀/D)² c_lead/(2 τDen)`. -/
theorem cnt_cℓ (c : P.CntPos) : P.count.cℓ = P.count.kr ^ 2 * P.count.cLead / (2 * P.A.τDen) := by
  show P.R0 ^ 2 / (2 * P.G) * (P.K : ℝ) ^ 2 * P.count.cLead * P.τ0 / P.D ^ 2 =
    ((P.K : ℝ) * P.R0 / P.D) ^ 2 * P.count.cLead / (2 * P.A.τDen)
  have := c.G; have := c.τDen; have := cnt_D_pos c
  unfold Point.τ0; field_simp

/-- `m_u = (K R₀/D) σ̂ mLev/(1 + ρ_o)`. -/
theorem cnt_mu (c : P.CntPos) :
    P.count.mu = P.count.kr / (1 + P.A.ρo) * (P.σh * P.count.mLev) := by
  show P.count.kr * (P.D1 / P.D) * P.σh * P.count.mLev = _
  have := c.D1; have := c.ρo
  rw [cnt_D_eq]; field_simp

/-- `P₀/D² = (1 + √2)²/(2 (1 + ρ_o)²)`. -/
theorem cnt_P0 (c : P.CntPos) : P.count.P0 / P.D ^ 2 = (1 + √2) ^ 2 / (2 * (1 + P.A.ρo) ^ 2) := by
  show (1 + √2) ^ 2 * P.D1 ^ 2 / 2 / P.D ^ 2 = _
  have := c.D1; have := c.ρo
  rw [cnt_D_eq]; field_simp

/-- `2 c_lead τ₀/G = 2 c_lead/τDen`. -/
theorem cnt_lead_τ0 (c : P.CntPos) : 2 * P.count.cLead * P.count.τ0 / P.count.G = 2 * P.count.cLead / P.A.τDen := by
  show 2 * P.count.cLead * (P.G / P.A.τDen) / P.G = _
  have := c.G; have := c.τDen
  field_simp

/-- The smallness of the count's vanishing quantities at a parameter `t ∈ (0, 1]` (the limits of the budget):
`R₀/D`, `1/K`, the shares, the span's ratio `(b_F + b_S)²/b_F`, `t₀⋆ R₀/G = (Q/(K b_F))^{1/2}`, the error in norm
`e_N R₀/G`, `σ̂`, the vote's range `ℓ_V λ_δ^{1/2}` near `ellLim`, `ω` near `1`, `K p_v`, `1/κ`, and
`K R₀/D` near `8√2`. -/
structure CntSmall (P : Point) (t : ℝ) : Prop where
  t_pos : 0 < t
  t_le : t ≤ 1
  e1 : P.R0 / P.D ≤ t
  K : 1 / (P.K : ℝ) ≤ t ^ 2
  bF : P.bF ≤ t
  bS : P.stage.bS ≤ t
  sp : (P.bF + P.stage.bS) ^ 2 / P.bF ≤ t
  u : cntQ P.A / (P.K * P.bF) ≤ t ^ 2
  eN : P.stage.eNorm * P.R0 / P.G ≤ t
  σ : P.σh ≤ t
  ℓV : P.count.ℓV * √P.count.lamδ ≤ P.A.ellLim + t
  ω : P.count.omg ≤ 1 + t
  pv : (P.K : ℝ) * P.count.pv ≤ t
  κ : 1 / P.κ ≤ t
  kr : P.count.kr ≤ 8 * √2 + t

end Point

end BcoDim.Main
