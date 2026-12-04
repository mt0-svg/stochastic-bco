/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Valid.CountId
public import BcoDim.Main.Valid.CountT
public import BcoDim.Main.Valid.Peel

@[expose] public section

/-!
# The count's constants under the smallness at `t`

At a point where the count's vanishing quantities are at most `t` (`Point.CntSmall`), each constant of the count is
at most its bound in BcoDim/Main/Valid/CountT.lean: `Γ_B ≤ Γ`, `β_B σ̂² ≤ B`, `σ̂ mLev ≤ L`, `m_E2 ≤ M`, the
energy's terms, the lead's constant, `m_u`, and the left sides of (BUD-B), the potential's inequality at `P̄`, and
`c_fin ≤ c̄_fin` (the limits of the budget).
-/

open Real

namespace BcoDim.Main

namespace Point

variable {P : Point} {t : ℝ}

/-- The facts of the point the bounds use. -/
structure CntFacts (P : Point) : Prop where
  pos : P.CntPos
  lam : 0 < P.count.lamδ
  σlam : P.σh * √P.count.lamδ = P.A.cσ
  σ : 0 < P.σh
  ℓV : 0 ≤ P.count.ℓV
  ω : 1 ≤ P.count.omg
  kr : 8 * √2 ≤ P.count.kr
  e1 : 0 ≤ P.R0 / P.D
  bS : 0 ≤ P.stage.bS
  pv : 0 ≤ (P.K : ℝ) * P.count.pv
  ρ0 : 0 ≤ P.count.ρ
  ρ : P.count.ρ ≤ 1 / 2
  ellLim : 0 ≤ P.A.ellLim
  Emax : 0 < P.A.Emax
  bsv : 0 < P.A.bsv
  cσ : 0 < P.A.cσ
  abortS : 0 < P.A.abortS
  clip : 0 < P.A.clip
  E0 : 0 < P.A.E0

theorem cntFacts (hA : P.A.Valid) (hL : P.A.LimValid) (hp : P.Pos) : P.CntFacts := by
  have c := cntPos hA hp
  have hlam : 0 < P.count.lamδ := by
    rw [cnt_lamδ c]
    apply Real.log_pos
    have := hp.n_ge
    have : (1000 : ℝ) ≤ P.n := by exact_mod_cast this
    linarith
  have hσ := hp.σh_pos
  have hD := cnt_D_pos c
  have := c.R0; have := c.K; have := hA.bsv_pos; have := hA.voteK_pos; have := hA.voteB_pos
  refine ⟨c, hlam, ?_, hσ, ?_, ?_, ?_, ?_, hp.bS_pos.le, ?_, ?_, ?_, ?_, hA.Emax_pos, hA.bsv_pos, hA.cσ_pos, hA.abortS_pos,
    by linarith [hA.two_le_clip], hL.E0_pos⟩
  · rw [cnt_σh]; field_simp
  · show 0 ≤ P.ellB + P.A.bsv * P.R0 / (P.σh * P.D)
    unfold Point.ellB
    positivity
  · show 1 ≤ 1 + (P.K : ℝ) * P.A.bsv ^ 2 * P.R0 ^ 2 / (P.σh ^ 2 * P.D ^ 2)
    have : 0 ≤ (P.K : ℝ) * P.A.bsv ^ 2 * P.R0 ^ 2 / (P.σh ^ 2 * P.D ^ 2) := by positivity
    linarith
  · show 8 * √2 ≤ (P.K : ℝ) * P.R0 / P.D
    have hK := hp.K_ge
    have hr : P.r = P.D / P.R0 := rfl
    rw [le_div_iff₀ hD]
    have : 8 * √2 * P.r * P.R0 = 8 * √2 * P.D := by rw [hr]; field_simp
    nlinarith
  · positivity
  · show 0 ≤ (P.K : ℝ) * (((P.n : ℝ) ^ 5)⁻¹ / P.K)
    have := c.n; positivity
  · show 0 ≤ P.A.cut2 * P.bF * P.A.CB / P.Cb
    have := hA.cut2_pos; have := hp.bF_pos; have := hA.CB_pos; have := hp.Cb_pos
    positivity
  · exact peel_ρ_le P hA hp
  · unfold Abs.ellLim; have := hA.cσ_pos; positivity

/-- `Γ_B ≤ 2 E_max^{1/2} + 4t`. -/
theorem cnt_ΓB_le (f : P.CntFacts) (hs : P.CntSmall t) : P.count.ΓB ≤ CntT.Γ P.A t := by
  have c := f.pos
  have := c.G; have := c.R0
  show 2 * √P.A.Emax + 2 * P.stage.eNorm * P.R0 / P.G + 2 * P.count.t0star * P.R0 / P.G ≤
    2 * √P.A.Emax + 4 * t
  rw [cnt_t0star c]
  have e : 2 * (P.G / P.R0 * √(cntQ P.A / (P.K * P.bF))) * P.R0 / P.G = 2 * √(cntQ P.A / (P.K * P.bF)) := by
    field_simp
  have e2 : 2 * P.stage.eNorm * P.R0 / P.G = 2 * (P.stage.eNorm * P.R0 / P.G) := by ring
  rw [e, e2]
  have hu : √(cntQ P.A / (P.K * P.bF)) ≤ t := by
    calc √(cntQ P.A / (P.K * P.bF)) ≤ √(t ^ 2) := Real.sqrt_le_sqrt hs.u
      _ = t := Real.sqrt_sq hs.t_pos.le
  linarith [hs.eN]

/-- `σ̂² ≤ t²`. -/
theorem cnt_σ2_le (f : P.CntFacts) (hs : P.CntSmall t) : P.σh ^ 2 ≤ t ^ 2 :=
  pow_le_pow_left₀ f.σ.le hs.σ 2

/-- `β_B σ̂² ≤ B`. -/
theorem cnt_βσ_le (f : P.CntFacts) (hs : P.CntSmall t) : P.count.βB * P.σh ^ 2 ≤ CntT.B P.A t := by
  set X := P.count.ℓV * √P.count.lamδ with hX
  have hX0 : 0 ≤ X := mul_nonneg f.ℓV (Real.sqrt_nonneg _)
  have hXle := hs.ℓV
  have hω := f.ω
  have e1 : P.count.ℓV * √(2 * P.count.omg * P.count.lamδ) = X * √(2 * P.count.omg) := by
    rw [hX, Real.sqrt_mul (by linarith)]; ring
  have e2 : P.count.ℓV ^ 2 * P.count.lamδ = X ^ 2 := by
    rw [hX, mul_pow, Real.sq_sqrt f.lam.le]
  have hβ : P.count.βB * P.σh ^ 2 = P.σh ^ 2 + X * √(2 * P.count.omg) * P.σh ^ 2 + X ^ 2 * P.σh ^ 2 / 3 := by
    show (1 + P.count.ℓV * √(2 * P.count.omg * P.count.lamδ) + P.count.ℓV ^ 2 * P.count.lamδ / 3) *
      P.σh ^ 2 = _
    rw [e1, e2]; ring
  rw [hβ]
  have hσ2 := cnt_σ2_le f hs
  have hσ0 : 0 ≤ P.σh ^ 2 := sq_nonneg _
  have hsq : √(2 * P.count.omg) ≤ √(2 * (1 + t)) := Real.sqrt_le_sqrt (by linarith [hs.ω])
  have h1 : X * √(2 * P.count.omg) * P.σh ^ 2 ≤ (P.A.ellLim + t) * √(2 * (1 + t)) * t ^ 2 := by
    have := f.ellLim; have := hs.t_pos
    gcongr
  have h2 : X ^ 2 * P.σh ^ 2 / 3 ≤ (P.A.ellLim + t) ^ 2 * t ^ 2 / 3 := by
    have := f.ellLim; have := hs.t_pos
    gcongr
  unfold CntT.B
  linarith

/-- `σ̂ mLev ≤ L`. -/
theorem cnt_σmLev_le (f : P.CntFacts) (hs : P.CntSmall t) : P.σh * P.count.mLev ≤ CntT.L P.A t := by
  set X := P.count.ℓV * √P.count.lamδ with hX
  have hX0 : 0 ≤ X := mul_nonneg f.ℓV (Real.sqrt_nonneg _)
  have hω := f.ω
  have e1 : P.σh * √(P.count.omg * P.count.lamδ / 2) = P.A.cσ * √(P.count.omg / 2) := by
    rw [show P.count.omg * P.count.lamδ / 2 = P.count.omg / 2 * P.count.lamδ by ring,
      Real.sqrt_mul (by linarith), ← f.σlam]
    ring
  have e2 : P.σh * (P.count.ℓV * P.count.lamδ / 6) = P.A.cσ * X / 6 := by
    rw [← f.σlam, hX, show P.σh * √P.count.lamδ * (P.count.ℓV * √P.count.lamδ) =
      P.σh * P.count.ℓV * (√P.count.lamδ * √P.count.lamδ) by ring, Real.mul_self_sqrt f.lam.le]
    ring
  have hKω : (P.K : ℝ) * P.count.omg * P.count.pv ≤ (1 + t) * t := by
    rw [show (P.K : ℝ) * P.count.omg * P.count.pv = P.count.omg * ((P.K : ℝ) * P.count.pv) by ring]
    exact mul_le_mul hs.ω hs.pv f.pv (by linarith [hs.t_pos])
  have h3 : P.σh * (√((P.K : ℝ) * P.count.omg * P.count.pv) / 2) ≤ t * √((1 + t) * t) / 2 := by
    have := Real.sqrt_le_sqrt hKω
    have := Real.sqrt_nonneg ((P.K : ℝ) * P.count.omg * P.count.pv)
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul hs.σ ‹_› ‹_› hs.t_pos.le
  have h1 : P.A.cσ * √(P.count.omg / 2) ≤ P.A.cσ * √((1 + t) / 2) := by
    have := f.cσ
    gcongr; exact hs.ω
  have h2 : P.A.cσ * X / 6 ≤ P.A.cσ * (P.A.ellLim + t) / 6 := by
    have := f.cσ
    gcongr; exact hs.ℓV
  show P.σh * (√(P.count.omg * P.count.lamδ / 2) + P.count.ℓV * P.count.lamδ / 6 +
    √((P.K : ℝ) * P.count.omg * P.count.pv) / 2) ≤ _
  rw [mul_add, mul_add, e1, e2]
  unfold CntT.L
  linarith

theorem cnt_σmLev_nonneg (f : P.CntFacts) : 0 ≤ P.σh * P.count.mLev := by
  have := f.σ.le; have := f.ℓV; have := f.lam.le
  show 0 ≤ P.σh * (√(P.count.omg * P.count.lamδ / 2) + P.count.ℓV * P.count.lamδ / 6 +
    √((P.K : ℝ) * P.count.omg * P.count.pv) / 2)
  positivity

theorem cntT_Γ_nonneg (hs : P.CntSmall t) : 0 ≤ CntT.Γ P.A t := by
  unfold CntT.Γ; have := hs.t_pos; positivity

theorem cntT_L_nonneg (f : P.CntFacts) (hs : P.CntSmall t) : 0 ≤ CntT.L P.A t := by
  unfold CntT.L; have := hs.t_pos; have := f.cσ; have := f.ellLim; positivity

/-- `m_E2 ≤ M`. -/
theorem cnt_mE2_le (f : P.CntFacts) (hs : P.CntSmall t) : P.count.mE2 ≤ CntT.M P.A t := by
  show P.count.ΓB * P.σh * P.count.mLev ≤ CntT.Γ P.A t * CntT.L P.A t
  rw [mul_assoc]
  exact mul_le_mul (cnt_ΓB_le f hs) (cnt_σmLev_le f hs) (cnt_σmLev_nonneg f) (cntT_Γ_nonneg hs)

theorem cnt_kr_nonneg (f : P.CntFacts) : 0 ≤ P.count.kr := le_trans (by positivity) f.kr

/-- The span's term of the energy. -/
theorem cnt_spanE_le (f : P.CntFacts) (hs : P.CntSmall t) : P.count.spanE ≤ CntT.span P.A t := by
  have hkr := cnt_kr_nonneg f
  have hbS := f.bS
  have he := f.e1
  have := f.Emax
  show P.count.kr * (2 * P.stage.bS * √P.A.Emax + P.stage.bS ^ 2 / 2 * (P.R0 / P.D)) ≤
    (8 * √2 + t) * (2 * t * √P.A.Emax + t ^ 3 / 2)
  have hin : 2 * P.stage.bS * √P.A.Emax + P.stage.bS ^ 2 / 2 * (P.R0 / P.D) ≤ 2 * t * √P.A.Emax + t ^ 3 / 2 := by
    have h1 : P.stage.bS ^ 2 / 2 * (P.R0 / P.D) ≤ t ^ 2 / 2 * t := by
      gcongr
      · exact hs.bS
      · exact hs.e1
    have h2 : 2 * P.stage.bS * √P.A.Emax ≤ 2 * t * √P.A.Emax := by gcongr; exact hs.bS
    nlinarith
  have := hs.t_pos
  calc P.count.kr * (2 * P.stage.bS * √P.A.Emax + P.stage.bS ^ 2 / 2 * (P.R0 / P.D))
      ≤ P.count.kr * (2 * t * √P.A.Emax + t ^ 3 / 2) := mul_le_mul_of_nonneg_left hin hkr
    _ ≤ (8 * √2 + t) * (2 * t * √P.A.Emax + t ^ 3 / 2) := mul_le_mul_of_nonneg_right hs.kr (by positivity)

/-- The solve's perturbation. -/
theorem cnt_pert_le (f : P.CntFacts) (hs : P.CntSmall t) : P.count.pert ≤ CntT.pert P.A t := by
  have hkr := cnt_kr_nonneg f
  have he := f.e1
  have := f.bsv
  have := hs.t_pos
  show P.count.kr / 2 * (P.count.ΓB * P.A.bsv + P.A.bsv ^ 2 * (P.R0 / P.D)) ≤
    (8 * √2 + t) / 2 * (CntT.Γ P.A t * P.A.bsv + P.A.bsv ^ 2 * t)
  have hin : P.count.ΓB * P.A.bsv + P.A.bsv ^ 2 * (P.R0 / P.D) ≤ CntT.Γ P.A t * P.A.bsv + P.A.bsv ^ 2 * t := by
    have h1 := mul_le_mul_of_nonneg_right (cnt_ΓB_le f hs) f.bsv.le
    have h2 : P.A.bsv ^ 2 * (P.R0 / P.D) ≤ P.A.bsv ^ 2 * t := by gcongr; exact hs.e1
    linarith
  have h0 : 0 ≤ CntT.Γ P.A t * P.A.bsv + P.A.bsv ^ 2 * t := by
    have := cntT_Γ_nonneg hs; positivity
  have := hs.kr
  calc P.count.kr / 2 * (P.count.ΓB * P.A.bsv + P.A.bsv ^ 2 * (P.R0 / P.D))
      ≤ P.count.kr / 2 * (CntT.Γ P.A t * P.A.bsv + P.A.bsv ^ 2 * t) := mul_le_mul_of_nonneg_left hin (by positivity)
    _ ≤ (8 * √2 + t) / 2 * (CntT.Γ P.A t * P.A.bsv + P.A.bsv ^ 2 * t) :=
        mul_le_mul_of_nonneg_right (by linarith) h0

/-- The span part of the sign sums. -/
theorem cnt_csp_le (f : P.CntFacts) (hs : P.CntSmall t) : P.count.csp ≤ CntT.csp P.A t := by
  have c := f.pos
  rw [cnt_csp c]
  have := c.win; have := c.cW; have := c.cs; have := c.bF
  unfold CntT.csp
  rw [show P.A.win * P.A.cW * (P.bF + P.stage.bS) ^ 2 / (2 * P.A.cs * P.bF) =
    P.A.win * P.A.cW / (2 * P.A.cs) * ((P.bF + P.stage.bS) ^ 2 / P.bF) by field_simp,
    show P.A.win * P.A.cW * t / (2 * P.A.cs) = P.A.win * P.A.cW / (2 * P.A.cs) * t by ring]
  gcongr
  exact hs.sp

/-- The centre part of the sign sums: `s_g = (1 + ρ) c_g (R₀/D)((K X)^{1/2} + abortS + (Q/(K b_F))^{1/2})`, with
`X_max = X G²/R₀²`. -/
theorem cnt_sg_eq (f : P.CntFacts) :
    P.count.sg = (1 + P.count.ρ) * CntT.cg P.A * (P.R0 / P.D) *
      (√((P.K : ℝ) * (16 * P.A.Emax + 2 * P.count.βB * P.σh ^ 2 +
        2 * (P.K : ℝ) * P.A.bsv ^ 2 * P.R0 ^ 2 / P.D ^ 2)) + P.A.abortS + √(cntQ P.A / (P.K * P.bF))) := by
  have c := f.pos
  have := c.G; have := c.R0; have := c.D1; have := c.ρo; have := c.τDen; have := c.CB; have := c.cp
  have hh := cnt_h_pos c
  have hD := cnt_D_pos c
  set X := 16 * P.A.Emax + 2 * P.count.βB * P.σh ^ 2 + 2 * (P.K : ℝ) * P.A.bsv ^ 2 * P.R0 ^ 2 / P.D ^ 2
  have hX : √((P.K : ℝ) * P.count.Xmax) = √((P.K : ℝ) * X) * (P.G / P.R0) := by
    rw [show (P.K : ℝ) * P.count.Xmax = (P.K : ℝ) * X * (P.G / P.R0) ^ 2 by
      show (P.K : ℝ) * (X * P.G ^ 2 / P.R0 ^ 2) = _; ring]
    rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]
  show P.R0 ^ 2 / (2 * P.G) * (1 + P.count.ρ) * (P.τ0 / (P.A.CB * P.h) * (P.A.clip * P.η)) *
    (√((P.K : ℝ) * P.count.Xmax) + P.A.abortS * P.G / P.R0 + P.count.t0star) / P.G = _
  rw [hX, cnt_t0star c]
  unfold Point.τ0 Point.η CntT.cg
  rw [cnt_D_eq]
  field_simp

/-- The centre part of the sign sums is at most its bound. -/
theorem cnt_sg_le (f : P.CntFacts) (hs : P.CntSmall t) : P.count.sg ≤ CntT.sg P.A t := by
  have c := f.pos
  have ht := hs.t_pos
  have hK := c.K
  rw [cnt_sg_eq f]
  set X := 16 * P.A.Emax + 2 * P.count.βB * P.σh ^ 2 + 2 * (P.K : ℝ) * P.A.bsv ^ 2 * P.R0 ^ 2 / P.D ^ 2
    with hXdef
  have hkr := cnt_kr_nonneg f
  have hkrt : P.count.kr ^ 2 ≤ CntT.kr t ^ 2 := pow_le_pow_left₀ hkr hs.kr 2
  have hkr_eq : P.count.kr = (P.K : ℝ) * P.R0 / P.D := rfl
  -- `K (R₀/D)² = kr²/K`
  have hKe : (P.K : ℝ) * P.A.bsv ^ 2 * P.R0 ^ 2 / P.D ^ 2 = P.A.bsv ^ 2 * P.count.kr ^ 2 * (1 / (P.K : ℝ)) := by
    rw [hkr_eq]; have := cnt_D_pos c; field_simp
  have hX : X ≤ 16 * P.A.Emax + 2 * CntT.B P.A t + 2 * CntT.kr t ^ 2 * P.A.bsv ^ 2 * t ^ 2 := by
    have h1 := cnt_βσ_le f hs
    have h2 : P.A.bsv ^ 2 * P.count.kr ^ 2 * (1 / (P.K : ℝ)) ≤ P.A.bsv ^ 2 * CntT.kr t ^ 2 * t ^ 2 := by
      have := f.bsv
      have : 0 ≤ 1 / (P.K : ℝ) := by positivity
      gcongr
      exact hs.K
    rw [hXdef, show 2 * (P.K : ℝ) * P.A.bsv ^ 2 * P.R0 ^ 2 / P.D ^ 2 =
      2 * ((P.K : ℝ) * P.A.bsv ^ 2 * P.R0 ^ 2 / P.D ^ 2) by ring, hKe]
    nlinarith
  -- `(R₀/D) √(K X) = kr √(1/K) √X`
  have hsplit : P.R0 / P.D * √((P.K : ℝ) * X) = P.count.kr * √(1 / (P.K : ℝ)) * √X := by
    rw [Real.sqrt_mul hK.le, hkr_eq, Real.sqrt_div' 1 hK.le, Real.sqrt_one]
    have hsK : 0 < √(P.K : ℝ) := Real.sqrt_pos.2 hK
    have hsK2 : √(P.K : ℝ) * √(P.K : ℝ) = P.K := Real.mul_self_sqrt hK.le
    have := cnt_D_pos c
    field_simp
    rw [Real.sq_sqrt hK.le]
    ring
  have hsK : √(1 / (P.K : ℝ)) ≤ t := by
    calc √(1 / (P.K : ℝ)) ≤ √(t ^ 2) := Real.sqrt_le_sqrt hs.K
      _ = t := Real.sqrt_sq ht.le
  have hu : √(cntQ P.A / (P.K * P.bF)) ≤ t := by
    calc √(cntQ P.A / (P.K * P.bF)) ≤ √(t ^ 2) := Real.sqrt_le_sqrt hs.u
      _ = t := Real.sqrt_sq ht.le
  have hsX : √X ≤ √(16 * P.A.Emax + 2 * CntT.B P.A t + 2 * CntT.kr t ^ 2 * P.A.bsv ^ 2 * t ^ 2) :=
    Real.sqrt_le_sqrt hX
  have hkrT : P.count.kr ≤ CntT.kr t := hs.kr
  have hXT0 : 0 ≤ CntT.kr t := by unfold CntT.kr; positivity
  have hY : P.R0 / P.D * (√((P.K : ℝ) * X) + P.A.abortS + √(cntQ P.A / (P.K * P.bF))) ≤
      CntT.kr t * t * √(16 * P.A.Emax + 2 * CntT.B P.A t + 2 * CntT.kr t ^ 2 * P.A.bsv ^ 2 * t ^ 2) +
        t * (P.A.abortS + t) := by
    rw [mul_add, mul_add, hsplit]
    have h1 : P.count.kr * √(1 / (P.K : ℝ)) * √X ≤
        CntT.kr t * t * √(16 * P.A.Emax + 2 * CntT.B P.A t + 2 * CntT.kr t ^ 2 * P.A.bsv ^ 2 * t ^ 2) :=
      mul_le_mul (mul_le_mul hkrT hsK (Real.sqrt_nonneg _) hXT0) hsX (Real.sqrt_nonneg _)
        (mul_nonneg hXT0 ht.le)
    have h2 := mul_le_mul_of_nonneg_right hs.e1 f.abortS.le
    have h3 := mul_le_mul hs.e1 hu (Real.sqrt_nonneg _) ht.le
    nlinarith
  have hY0 : 0 ≤ P.R0 / P.D * (√((P.K : ℝ) * X) + P.A.abortS + √(cntQ P.A / (P.K * P.bF))) := by
    have := f.e1; have := f.abortS; positivity
  have hcg : 0 ≤ CntT.cg P.A := by
    unfold CntT.cg; have := f.clip; have := c.cp; have := c.ρo; have := c.τDen; have := c.CB; positivity
  have hρ := f.ρ
  have hρ0 := f.ρ0
  unfold CntT.sg
  calc (1 + P.count.ρ) * CntT.cg P.A * (P.R0 / P.D) *
        (√((P.K : ℝ) * X) + P.A.abortS + √(cntQ P.A / (P.K * P.bF))) =
        ((1 + P.count.ρ) * CntT.cg P.A) *
          (P.R0 / P.D * (√((P.K : ℝ) * X) + P.A.abortS + √(cntQ P.A / (P.K * P.bF)))) := by ring
    _ ≤ (3 / 2 * CntT.cg P.A) *
        (CntT.kr t * t * √(16 * P.A.Emax + 2 * CntT.B P.A t + 2 * CntT.kr t ^ 2 * P.A.bsv ^ 2 * t ^ 2) +
          t * (P.A.abortS + t)) := mul_le_mul (by nlinarith) hY hY0 (by positivity)
    _ = _ := by ring

/-- `B_Π ≤ Bpi`. -/
theorem cnt_Bpi_le (hA : P.A.Valid) (f : P.CntFacts) (hs : P.CntSmall t) : P.count.Bpi ≤ CntT.Bpi P.A t := by
  have c := f.pos
  show P.count.cnoise + P.count.sg + P.count.ctilt + P.count.csp + P.count.pert + P.count.βB * P.σh ^ 2 / 2 ≤ _
  rw [cnt_cnoise hA c, cnt_ctilt hA c]
  unfold CntT.Bpi CntT.csign
  linarith [cnt_sg_le f hs, cnt_csp_le f hs, cnt_pert_le f hs, cnt_βσ_le f hs]

/-- The left side of (BUD-B). -/
theorem cnt_budget_le (hA : P.A.Valid) (f : P.CntFacts) (hs : P.CntSmall t) :
    P.count.E0 + P.count.spanE + P.count.Bpi + P.count.mE2 ≤ CntT.bud P.A t := by
  show P.A.E0 + P.count.spanE + P.count.Bpi + P.count.mE2 ≤ _
  unfold CntT.bud
  linarith [cnt_spanE_le f hs, cnt_Bpi_le hA f hs, cnt_mE2_le f hs]

/-- `c_Z^B ≤ cZB`. -/
theorem cnt_cZB_le (f : P.CntFacts) (hs : P.CntSmall t) : P.count.cZB ≤ CntT.cZB P.A t := by
  show P.A.E0 + P.count.spanE + P.count.pert + P.count.βB * P.σh ^ 2 / 2 + P.count.mE2 ≤ _
  unfold CntT.cZB
  linarith [cnt_spanE_le f hs, cnt_pert_le f hs, cnt_βσ_le f hs, cnt_mE2_le f hs]

theorem cntT_B_nonneg (f : P.CntFacts) (hs : P.CntSmall t) : 0 ≤ CntT.B P.A t := by
  unfold CntT.B; have := hs.t_pos; have := f.ellLim; positivity

theorem cntT_M_nonneg (f : P.CntFacts) (hs : P.CntSmall t) : 0 ≤ CntT.M P.A t :=
  mul_nonneg (cntT_Γ_nonneg hs) (cntT_L_nonneg f hs)

theorem cntT_span_nonneg (f : P.CntFacts) (hs : P.CntSmall t) : 0 ≤ CntT.span P.A t := by
  unfold CntT.span CntT.kr; have := hs.t_pos; have := f.Emax; positivity

theorem cntT_pert_nonneg (f : P.CntFacts) (hs : P.CntSmall t) : 0 ≤ CntT.pert P.A t := by
  unfold CntT.pert CntT.kr; have := hs.t_pos; have := f.bsv; have := cntT_Γ_nonneg hs; positivity

theorem cntT_cZB_nonneg (f : P.CntFacts) (hs : P.CntSmall t) : 0 ≤ CntT.cZB P.A t := by
  unfold CntT.cZB
  have := f.E0; have := cntT_span_nonneg f hs; have := cntT_pert_nonneg f hs; have := cntT_B_nonneg f hs
  have := cntT_M_nonneg f hs
  positivity

theorem cntT_sg_nonneg (f : P.CntFacts) (hs : P.CntSmall t) : 0 ≤ CntT.sg P.A t := by
  have c := f.pos
  unfold CntT.sg CntT.cg CntT.kr
  have := hs.t_pos; have := f.clip; have := c.cp; have := c.ρo; have := c.τDen; have := c.CB; have := f.abortS
  positivity

theorem cntT_Bpi_nonneg (hA : P.A.Valid) (f : P.CntFacts) (hs : P.CntSmall t) : 0 ≤ CntT.Bpi P.A t := by
  have c := f.pos
  unfold CntT.Bpi CntT.csign CntT.csp
  have := hs.t_pos; have := hA.cW_pos; have := hA.cδ_pos; have := c.win; have := c.cs
  have := cntT_sg_nonneg f hs; have := cntT_pert_nonneg f hs; have := cntT_B_nonneg f hs
  positivity

theorem cLeadLim_nonneg (hA : P.A.Valid) (f : P.CntFacts) : 0 ≤ P.A.cLeadLim := by
  have c := f.pos
  have hlo : 0 ≤ P.A.lo := by linarith [hA.lo_ge, hA.one_lt_vTest]
  unfold Abs.cLeadLim
  have := hA.C1_pos; have := f.clip; have := c.cp; have := c.ρo; have := c.CB; have := c.cs
  have : 0 ≤ P.A.ρo := (div_pos (mul_pos hA.dTest_pos hA.C1_pos) hA.cp_pos).le
  positivity

theorem cntT_cLead_nonneg (hA : P.A.Valid) (f : P.CntFacts) (hs : P.CntSmall t) : 0 ≤ CntT.cLead P.A t := by
  have c := f.pos
  unfold CntT.cLead
  have := cLeadLim_nonneg hA f; have := cntT_cZB_nonneg f hs; have := hs.t_pos
  have := c.τDen; have := c.win; have := hA.cW_pos; have := hA.cmpLev_pos; have := c.hDen; have := c.CB
  have := c.cs
  positivity

/-- The lead's constant. -/
theorem cnt_cLead_le (hA : P.A.Valid) (f : P.CntFacts) (hs : P.CntSmall t) :
    P.count.cLead ≤ CntT.cLead P.A t := by
  have c := f.pos
  have ht := hs.t_pos
  rw [cnt_cLead c]
  unfold CntT.cLead Abs.cLeadLim
  have := c.τDen; have := c.win; have := hA.cW_pos; have := hA.cmpLev_pos; have := c.hDen; have := c.CB
  have := c.cs; have := c.κ
  have hbF := c.bF
  have hZ := cntT_cZB_nonneg f hs
  have h1 : 4 * P.A.τDen ^ 2 * P.bF * P.count.cZB / (P.A.win * P.A.cW) ≤
      4 * P.A.τDen ^ 2 * t * CntT.cZB P.A t / (P.A.win * P.A.cW) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : P.bF * P.count.cZB ≤ t * CntT.cZB P.A t :=
      calc P.bF * P.count.cZB ≤ P.bF * CntT.cZB P.A t := mul_le_mul_of_nonneg_left (cnt_cZB_le f hs) hbF.le
        _ ≤ t * CntT.cZB P.A t := mul_le_mul_of_nonneg_right hs.bF hZ
    have h4 : 0 ≤ 4 * P.A.τDen ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this h4]
  have h2 : 4 * P.A.τDen * P.bF ≤ 4 * P.A.τDen * t := by have := hs.bF; gcongr
  have h3 : P.A.cmpLev * P.A.hDen / (P.κ * P.A.CB) ≤ P.A.cmpLev * P.A.hDen * t / P.A.CB := by
    rw [show P.A.cmpLev * P.A.hDen / (P.κ * P.A.CB) = P.A.cmpLev * P.A.hDen / P.A.CB * (1 / P.κ) by
      field_simp, show P.A.cmpLev * P.A.hDen * t / P.A.CB = P.A.cmpLev * P.A.hDen / P.A.CB * t by ring]
    gcongr
    exact hs.κ
  have h4 : P.A.τDen ^ 2 * (P.bF + P.stage.bS) ^ 2 / P.A.cs ≤ P.A.τDen ^ 2 * (2 * t) ^ 2 / P.A.cs := by
    have h0 : 0 ≤ P.bF + P.stage.bS := by linarith [f.bS]
    have : P.bF + P.stage.bS ≤ 2 * t := by linarith [hs.bF, hs.bS]
    gcongr
  linarith

/-- `c_ℓ ≤ kr² cLead/(2 τDen)`. -/
theorem cnt_cℓ_le (hA : P.A.Valid) (f : P.CntFacts) (hs : P.CntSmall t) :
    P.count.cℓ ≤ CntT.kr t ^ 2 * CntT.cLead P.A t / (2 * P.A.τDen) := by
  have c := f.pos
  rw [cnt_cℓ c]
  have := c.τDen
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hkr := cnt_kr_nonneg f
  have hk2 : P.count.kr ^ 2 ≤ CntT.kr t ^ 2 := pow_le_pow_left₀ hkr hs.kr 2
  calc P.count.kr ^ 2 * P.count.cLead ≤ P.count.kr ^ 2 * CntT.cLead P.A t :=
        mul_le_mul_of_nonneg_left (cnt_cLead_le hA f hs) (sq_nonneg _)
    _ ≤ CntT.kr t ^ 2 * CntT.cLead P.A t := mul_le_mul_of_nonneg_right hk2 (cntT_cLead_nonneg hA f hs)

/-- `m_u ≤ mu`. -/
theorem cnt_mu_le (f : P.CntFacts) (hs : P.CntSmall t) : P.count.mu ≤ CntT.mu P.A t := by
  have c := f.pos
  rw [cnt_mu c]
  unfold CntT.mu
  have := c.ρo
  have hkr := cnt_kr_nonneg f
  have h1 : P.count.kr / (1 + P.A.ρo) ≤ CntT.kr t / (1 + P.A.ρo) :=
    div_le_div_of_nonneg_right hs.kr this.le
  exact mul_le_mul h1 (cnt_σmLev_le f hs) (cnt_σmLev_nonneg f) (by unfold CntT.kr; have := hs.t_pos; positivity)

theorem cnt_mu_nonneg (f : P.CntFacts) : 0 ≤ P.count.mu := by
  have c := f.pos
  rw [cnt_mu c]
  have := c.ρo; have := cnt_kr_nonneg f; have := cnt_σmLev_nonneg f
  positivity

theorem cntT_cpot_nonneg (hA : P.A.Valid) (f : P.CntFacts) (hs : P.CntSmall t) : 0 ≤ CntT.cpot P.A t := by
  unfold CntT.cpot CntT.kr
  have := hs.t_pos; have := f.Emax; have := f.bsv; have := cntT_Bpi_nonneg hA f hs; have := cntT_M_nonneg f hs
  positivity

/-- The potential's constant at `P̄`. -/
theorem cnt_cpot_le (hA : P.A.Valid) (f : P.CntFacts) (hs : P.CntSmall t) :
    P.count.cpot P.count.Pbar ≤ CntT.cpot P.A t := by
  have c := f.pos
  have ht := hs.t_pos
  have hkr := cnt_kr_nonneg f
  have hbS := f.bS
  have he := f.e1
  have := f.Emax
  have hu : 0 ≤ P.A.cmpLev + P.A.gapE := by linarith [hA.cmpLev_pos, hA.gapE_pos]
  show P.bF + P.stage.bS * (1 + √(2 * P.A.Pbar + (P.A.cmpLev + P.A.gapE) * P.count.kr ^ 2)) +
      P.count.kr * (P.stage.bS * √P.A.Emax + P.stage.bS ^ 2 / 2 * (P.R0 / P.D)) + P.count.Bpi +
      2 * P.count.mE2 + P.A.bsv ≤ _
  unfold CntT.cpot
  have hk2 : P.count.kr ^ 2 ≤ CntT.kr t ^ 2 := pow_le_pow_left₀ hkr hs.kr 2
  have h1 : P.stage.bS * (1 + √(2 * P.A.Pbar + (P.A.cmpLev + P.A.gapE) * P.count.kr ^ 2)) ≤
      t * (1 + √(2 * P.A.Pbar + (P.A.cmpLev + P.A.gapE) * CntT.kr t ^ 2)) := by
    apply mul_le_mul hs.bS _ (by positivity) ht.le
    gcongr
  have h2 : P.count.kr * (P.stage.bS * √P.A.Emax + P.stage.bS ^ 2 / 2 * (P.R0 / P.D)) ≤
      CntT.kr t * (t * √P.A.Emax + t ^ 3 / 2) := by
    have hin : P.stage.bS * √P.A.Emax + P.stage.bS ^ 2 / 2 * (P.R0 / P.D) ≤ t * √P.A.Emax + t ^ 3 / 2 := by
      have g1 : P.stage.bS ^ 2 / 2 * (P.R0 / P.D) ≤ t ^ 2 / 2 * t := by
        gcongr
        · exact hs.bS
        · exact hs.e1
      have g2 : P.stage.bS * √P.A.Emax ≤ t * √P.A.Emax := by gcongr; exact hs.bS
      nlinarith
    calc P.count.kr * (P.stage.bS * √P.A.Emax + P.stage.bS ^ 2 / 2 * (P.R0 / P.D))
        ≤ P.count.kr * (t * √P.A.Emax + t ^ 3 / 2) := mul_le_mul_of_nonneg_left hin hkr
      _ ≤ CntT.kr t * (t * √P.A.Emax + t ^ 3 / 2) := mul_le_mul_of_nonneg_right hs.kr (by positivity)
  linarith [hs.bF, cnt_Bpi_le hA f hs, cnt_mE2_le f hs]

/-- The left side of the potential's inequality at `P̄`. -/
theorem cnt_pot_le (hA : P.A.Valid) (f : P.CntFacts) (hs : P.CntSmall t) :
    P.count.P0 / P.count.D ^ 2 + P.count.cℓ + P.count.mu + P.count.kr ^ 2 / 2 * P.count.cpot P.count.Pbar ≤
      CntT.pot P.A t := by
  have c := f.pos
  have hP0 : P.count.P0 / P.count.D ^ 2 = P.A.startLim := cnt_P0 c
  have hkr := cnt_kr_nonneg f
  have hk2 : P.count.kr ^ 2 ≤ CntT.kr t ^ 2 := pow_le_pow_left₀ hkr hs.kr 2
  have h4 : P.count.kr ^ 2 / 2 * P.count.cpot P.count.Pbar ≤ CntT.kr t ^ 2 / 2 * CntT.cpot P.A t := by
    calc P.count.kr ^ 2 / 2 * P.count.cpot P.count.Pbar ≤ P.count.kr ^ 2 / 2 * CntT.cpot P.A t :=
          mul_le_mul_of_nonneg_left (cnt_cpot_le hA f hs) (by positivity)
      _ ≤ CntT.kr t ^ 2 / 2 * CntT.cpot P.A t :=
          mul_le_mul_of_nonneg_right (by linarith) (cntT_cpot_nonneg hA f hs)
  unfold CntT.pot
  linarith [cnt_cℓ_le hA f hs, cnt_mu_le f hs]

/-- The output's constant. -/
theorem cnt_cout_le (hA : P.A.Valid) (f : P.CntFacts) (hs : P.CntSmall t) :
    P.count.cout ≤ CntT.cout P.A t := by
  have c := f.pos
  have hP0 : P.count.P0 / P.D ^ 2 = P.A.startLim := cnt_P0 c
  have hkr := f.kr
  have hAlo : 16 ≤ P.count.Alo := by
    show 16 ≤ P.count.kr ^ 2 / 8
    have h8 : (8 * √2) ^ 2 = 128 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have : (8 * √2) ^ 2 ≤ P.count.kr ^ 2 := pow_le_pow_left₀ (by positivity) hkr 2
    linarith
  have hx : 0 ≤ P.count.P0 / P.D ^ 2 + P.count.mu := by
    rw [hP0]; unfold Abs.startLim; have := c.ρo; have := cnt_mu_nonneg f; positivity
  have h1 : (P.count.P0 / P.D ^ 2 + P.count.mu) / P.count.Alo ≤ (P.A.startLim + CntT.mu P.A t) / 16 := by
    calc (P.count.P0 / P.D ^ 2 + P.count.mu) / P.count.Alo ≤ (P.count.P0 / P.D ^ 2 + P.count.mu) / 16 :=
          div_le_div_of_nonneg_left hx (by norm_num) hAlo
      _ ≤ (P.A.startLim + CntT.mu P.A t) / 16 := by
          rw [hP0]; linarith [cnt_mu_le f hs]
  have h2 : 2 * P.count.cLead * P.count.τ0 / P.count.G ≤ 2 * CntT.cLead P.A t / P.A.τDen := by
    rw [cnt_lead_τ0 c]
    have := c.τDen
    apply div_le_div_of_nonneg_right _ this.le
    linarith [cnt_cLead_le hA f hs]
  show P.A.cmpLev + P.A.gapE + (P.count.P0 / P.D ^ 2 + P.count.mu) / P.count.Alo +
      2 * P.count.cLead * P.count.τ0 / P.count.G + P.count.cpot P.count.Pbar ≤ _
  unfold CntT.cout
  linarith [cnt_cpot_le hA f hs]

/-- The final constant. -/
theorem cnt_cfin_le (hA : P.A.Valid) (f : P.CntFacts) (hs : P.CntSmall t) :
    P.count.cfin ≤ CntT.cfin P.A t := by
  have h := cnt_cout_le hA f hs
  have hR := hA.finReg_pos
  show P.count.cout + (P.A.gapE + 4 * P.count.cout) / (2 * P.A.finReg) + P.A.finTol ≤ _
  unfold CntT.cfin
  have : (P.A.gapE + 4 * P.count.cout) / (2 * P.A.finReg) ≤ (P.A.gapE + 4 * CntT.cout P.A t) / (2 * P.A.finReg) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

end Point

end BcoDim.Main
