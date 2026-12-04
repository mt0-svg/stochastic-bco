/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Valid.Shares
public import BcoDim.Main.Orders.Level
public import BcoDim.Main.Orders.Depth
public import BcoDim.Main.Orders.Ratio

@[expose] public section

/-!
# The stage's shares at the run's parameters: the bounds

The pointwise bounds of the shares with `q = n^ρ` (BcoDim/Main/Valid/Shares.lean has the identities), and
`sharesSpec`. Each bound is a constant of the inputs times `ℓ²/q` (or `ℓ/q`); the constants are
`shKL`, `shK4`, `shKW`, `shK5`, `shKng`, `shKS`, `shKLo` below.
-/

open Real

namespace BcoDim.Main

namespace Point

variable (P : Point)

/-- The constant of `b_Lip`: `(π Y₀ + π (1 + 2ρ_o) + 6)/c_R0`. -/
noncomputable def shKL : ℝ := (π * P.shY0 + π * (1 + 2 * P.A.ρo) + 6) / P.A.cR0

/-- The constant of `b₄`: `2^{1/2}/c_R0`. -/
noncomputable def shK4 : ℝ := √2 / P.A.cR0

/-- The constant of the `W₂` bound: `80/3 + 80 + 18 hDen/C₁`. -/
noncomputable def shKW : ℝ := 80 / 3 + 80 + 18 * (P.A.hDen / P.A.C1)

/-- The constant of `b₅` at the depth constant `c`: `shKW^{1/2} (1 + ρ_o) c`. -/
noncomputable def shK5 (c : ℝ) : ℝ := √P.shKW * (1 + P.A.ρo) * c

/-- The constant of `b_ng`. -/
noncomputable def shKng (c : ℝ) : ℝ := P.A.c3 * P.shK4 + P.shK4 + 2 * P.shK5 c + 53 / P.A.cR0

/-- The constant of `b_S`. -/
noncomputable def shKS (c : ℝ) : ℝ := (π / 2 * √(P.A.dS : ℝ) + 2) / P.A.cR0 + P.shKng c

/-- The constant of the lower bound of `b_Lip`. -/
noncomputable def shKLo : ℝ := 4 * P.A.cR0 * (1 + P.Cw * 2 ^ P.aw) / (3 * √5)

section Bounds

variable {P}

/-- `5^{1/2}/(2 M^{1/2}) ≤ 1` for `M ≥ 6`. -/
theorem shares_sqrt5_le (hp : P.Pos) : √5 / (2 * √(P.Mb : ℝ)) ≤ 1 := by
  have hM : (6 : ℝ) ≤ P.Mb := by exact_mod_cast hp.Mb_ge
  have h1 : √5 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h2 : 2 ≤ √(P.Mb : ℝ) := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  rw [div_le_one (by linarith)]
  linarith

/-- `b_Lip ≤ shKL ℓ/q`. -/
theorem shares_bLip_le (hA : P.A.Valid) (hp : P.Pos) (hlog : log (P.n : ℝ) ≤ P.ell) :
    P.stage.bLip ≤ P.shKL * P.ell / (P.n : ℝ) ^ (P.E.ρ : ℝ) := by
  have hn : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hC0 := hp.C0_ge
  have hG := hp.G_pos
  have hcR0 := hA.cR0_pos
  have hcR := hp.cR_ge
  have hcRw := hp.cR_ge_wn
  have hD1n := hp.D1_ge
  have hD1D := hp.D1_le_D
  have hD : 0 < P.D := by linarith
  have hℓ := hp.ell_ge
  have hwn := hp.wn_nonneg
  have hρo : 0 ≤ P.A.ρo := by
    unfold Abs.ρo; exact div_nonneg (mul_nonneg hA.dTest_pos.le hA.C1_pos.le) hA.cp_pos.le
  have hY0 : 0 ≤ P.shY0 := by
    unfold shY0
    have hlo : 0 < P.A.lo := by linarith [hA.lo_ge, hA.one_lt_vTest]
    have := hA.C1_pos
    have := hA.Cbmax_pos
    positivity
  have ht := P.shares_tail_bounds (by linarith) hlog hℓ
  have hq : 0 < (P.n : ℝ) ^ (P.E.ρ : ℝ) := by positivity
  set q := (P.n : ℝ) ^ (P.E.ρ : ℝ)
  rw [P.shares_bLip_eq (by linarith) (by linarith) hG, P.shares_wsharp_eq hA.C1_pos hp.h_pos]
  set N := π * (P.wn * P.n * P.shY0 + (1 + 2 * P.A.ρo) * P.D1 / √(2 * π)) + 3 * P.D * P.stage.tail
  have hpi := Real.pi_pos
  have hs2π : 1 ≤ √(2 * π) := by
    rw [Real.one_le_sqrt]; nlinarith [Real.pi_gt_three]
  have hN0 : 0 ≤ N := by
    have h1 : 0 ≤ P.stage.tail := by linarith [ht.1]
    have h2 : 0 ≤ P.wn * P.n * P.shY0 := mul_nonneg (mul_nonneg hwn (by linarith)) hY0
    have h3 : 0 ≤ (1 + 2 * P.A.ρo) * P.D1 / √(2 * π) := div_nonneg (mul_nonneg (by linarith) (by linarith))
      (by linarith)
    have h4 : 0 ≤ 3 * P.D * P.stage.tail := mul_nonneg (by linarith) h1
    simp only [N]
    have := mul_nonneg hpi.le (add_nonneg h2 h3)
    linarith
  -- `c_R0 N ≤ c_R D (π Y₀ + π (1 + 2ρ_o) + 6) ℓ`
  have hN : P.A.cR0 * N ≤ P.cR * P.D * ((π * P.shY0 + π * (1 + 2 * P.A.ρo) + 6) * P.ell) := by
    have e1 : P.A.cR0 * (P.wn * P.n) ≤ P.cR * P.D := by
      have : P.A.cR0 * P.wn * P.n ≤ P.cR * P.n := mul_le_mul_of_nonneg_right hcRw (by linarith)
      have : P.cR * P.n ≤ P.cR * P.D := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    have e2 : P.A.cR0 * (P.D1 / √(2 * π)) ≤ P.cR * P.D := by
      have : P.D1 / √(2 * π) ≤ P.D1 := div_le_self (by linarith) hs2π
      have : P.A.cR0 * P.D1 ≤ P.cR * P.D := mul_le_mul hcR hD1D (by linarith) (by linarith)
      nlinarith
    have e3 : P.A.cR0 * (P.D * P.stage.tail) ≤ P.cR * P.D * (2 * P.ell) := by
      have : P.A.cR0 * P.D ≤ P.cR * P.D := mul_le_mul_of_nonneg_right hcR hD.le
      have h0 : 0 ≤ P.stage.tail := by linarith [ht.1]
      calc P.A.cR0 * (P.D * P.stage.tail) = P.A.cR0 * P.D * P.stage.tail := by ring
        _ ≤ P.cR * P.D * (2 * P.ell) := mul_le_mul this ht.2 h0 (by nlinarith)
    have hcRD : 0 ≤ P.cR * P.D := by nlinarith
    have hpiY : 0 ≤ π * P.shY0 := by positivity
    have hpiρ : 0 ≤ π * (1 + 2 * P.A.ρo) := by positivity
    calc P.A.cR0 * N = π * P.shY0 * (P.A.cR0 * (P.wn * P.n)) +
          π * (1 + 2 * P.A.ρo) * (P.A.cR0 * (P.D1 / √(2 * π))) + 3 * (P.A.cR0 * (P.D * P.stage.tail)) := by
          simp only [N]; ring
      _ ≤ π * P.shY0 * (P.cR * P.D) + π * (1 + 2 * P.A.ρo) * (P.cR * P.D) + 3 * (P.cR * P.D * (2 * P.ell)) := by
          gcongr
      _ ≤ P.cR * P.D * ((π * P.shY0 + π * (1 + 2 * P.A.ρo) + 6) * P.ell) := by
          nlinarith [mul_nonneg hcRD hpiY, mul_nonneg hcRD hpiρ]
  have h5 := shares_sqrt5_le hp
  have hcRD : 0 < P.cR * P.D := by nlinarith
  have hM : 0 < √(P.Mb : ℝ) := Real.sqrt_pos.2 (by have := hp.Mb_ge; positivity)
  calc √5 * N / (2 * √(P.Mb : ℝ) * (q * P.cR * P.D)) = √5 / (2 * √(P.Mb : ℝ)) * (N / (q * (P.cR * P.D))) := by
        field_simp
    _ ≤ 1 * (N / (q * (P.cR * P.D))) := by
        gcongr
    _ ≤ P.shKL * P.ell / q := by
        rw [one_mul, div_le_div_iff₀ (by positivity) hq]
        unfold shKL
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hcR0]
        nlinarith [mul_le_mul_of_nonneg_left hN hq.le]

/-- `b₅ ≤ shK5 c ℓ²/q`, from `W₂² ≤ shKW R₀⁴ G/(κ n²)`, `G/κ ≤ q⁻²` and `D ≤ (1 + ρ_o) c n ℓ²`. -/
theorem shares_b5_le (hA : P.A.Valid) (hp : P.Pos) (hRn : (P.n : ℝ) ≤ P.R0 ^ 2) {c : ℝ}
    (hD1 : P.D1 ≤ c * P.n * P.ell ^ 2) (hGκ : P.G / P.κ ≤ (((P.n : ℝ) ^ (P.E.ρ : ℝ))⁻¹) ^ 2) :
    P.stage.b5 ≤ P.shK5 c * P.ell ^ 2 / (P.n : ℝ) ^ (P.E.ρ : ℝ) := by
  have hn : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hG := hp.G_pos
  have hR := hp.R0_pos
  have hκ : 0 < P.κ := by linarith [hp.κ_ge]
  have hq : 0 < (P.n : ℝ) ^ (P.E.ρ : ℝ) := by positivity
  set q := (P.n : ℝ) ^ (P.E.ρ : ℝ)
  have hKW : 0 ≤ P.shKW := by
    unfold shKW; have := hA.hDen_pos; have := hA.C1_pos; positivity
  have hW : P.stage.W2sq ≤ P.shKW * (P.R0 ^ 4 * P.G / (P.κ * (P.n : ℝ) ^ 2)) := P.shares_W2sq_point hA hp hRn
  have hsW : √P.stage.W2sq ≤ √P.shKW * (P.R0 ^ 2 / P.n * q⁻¹) := by
    have e : P.R0 ^ 4 * P.G / (P.κ * (P.n : ℝ) ^ 2) = (P.R0 ^ 2 / P.n) ^ 2 * (P.G / P.κ) := by
      field_simp
    calc √P.stage.W2sq ≤ √(P.shKW * (P.R0 ^ 4 * P.G / (P.κ * (P.n : ℝ) ^ 2))) := Real.sqrt_le_sqrt hW
      _ = √P.shKW * (P.R0 ^ 2 / P.n * √(P.G / P.κ)) := by
          rw [Real.sqrt_mul hKW, e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      _ ≤ √P.shKW * (P.R0 ^ 2 / P.n * q⁻¹) := by
          gcongr
          calc √(P.G / P.κ) ≤ √((q⁻¹) ^ 2) := Real.sqrt_le_sqrt hGκ
            _ = q⁻¹ := Real.sqrt_sq (inv_nonneg.2 hq.le)
  have hρo : 0 ≤ P.A.ρo := by
    unfold Abs.ρo; exact div_nonneg (mul_nonneg hA.dTest_pos.le hA.C1_pos.le) hA.cp_pos.le
  have hDle : P.D ≤ (1 + P.A.ρo) * c * P.n * P.ell ^ 2 := by
    show (1 + P.A.ρo) * P.D1 ≤ _
    have := mul_le_mul_of_nonneg_left hD1 (by linarith : (0 : ℝ) ≤ 1 + P.A.ρo)
    linarith [show (1 + P.A.ρo) * (c * P.n * P.ell ^ 2) = (1 + P.A.ρo) * c * P.n * P.ell ^ 2 by ring]
  have hb5 : P.stage.b5 = P.D / P.R0 ^ 2 * √P.stage.W2sq := by
    show P.D / (P.R0 ^ 2 / P.G * P.G) * √P.stage.W2sq = _
    congr 2; field_simp
  rw [hb5]
  have hD0 : 0 ≤ P.D / P.R0 ^ 2 := div_nonneg (by linarith [hp.D1_le_D, hp.D1_ge]) (sq_nonneg _)
  calc P.D / P.R0 ^ 2 * √P.stage.W2sq ≤ P.D / P.R0 ^ 2 * (√P.shKW * (P.R0 ^ 2 / P.n * q⁻¹)) := by gcongr
    _ = √P.shKW * (P.D / P.n) / q := by field_simp
    _ ≤ √P.shKW * ((1 + P.A.ρo) * c * P.ell ^ 2) / q := by
        gcongr
        rw [div_le_iff₀ (by linarith)]
        linarith [show (1 + P.A.ρo) * c * P.ell ^ 2 * P.n = (1 + P.A.ρo) * c * P.n * P.ell ^ 2 by ring]
    _ = P.shK5 c * P.ell ^ 2 / q := by unfold shK5; ring

/-- `b₄ ≤ shK4/q`. -/
theorem shares_b4_le (hA : P.A.Valid) (hp : P.Pos) :
    P.stage.b4 ≤ P.shK4 / (P.n : ℝ) ^ (P.E.ρ : ℝ) := by
  have hn : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hcR0 := hA.cR0_pos
  have hq : 0 < (P.n : ℝ) ^ (P.E.ρ : ℝ) := by positivity
  have hD : 0 < P.D := by linarith [hp.D1_le_D, hp.D1_ge]
  rw [P.shares_b4_eq (by linarith [hp.C0_ge]) (by linarith) hp.G_pos hp.R0_pos hD]
  unfold shK4
  rw [div_div, div_le_div_iff₀ (by nlinarith [hp.cR_ge]) (by positivity)]
  have := hp.cR_ge
  have h2 : 0 ≤ √(2 : ℝ) := Real.sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg h2 hq.le)]

/-- The burn-in, `b_bu ≤ 53/(c_R0 q) + b₅`, from `e^M ≥ 4.07 (C₀ n)^{1/2}/(30·2^{1/2})`. -/
theorem shares_bbu_le (hA : P.A.Valid) (hp : P.Pos)
    (heM : 4.07 * √(P.C0 * P.n) / (30 * √2) ≤ exp (P.Mb : ℝ)) :
    P.stage.bbu ≤ 53 / P.A.cR0 / (P.n : ℝ) ^ (P.E.ρ : ℝ) + P.stage.b5 := by
  have hn : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hC0 := hp.C0_ge
  have hG := hp.G_pos
  have hR := hp.R0_pos
  have hcR0 := hA.cR0_pos
  have hcR := hp.cR_ge
  have hD : 0 < P.D := by linarith [hp.D1_le_D, hp.D1_ge]
  have hq : 0 < (P.n : ℝ) ^ (P.E.ρ : ℝ) := by positivity
  have hs : 0 < √(P.C0 * P.n) := Real.sqrt_pos.2 (by positivity)
  have hid := P.shares_R0_mul hs
  set q := (P.n : ℝ) ^ (P.E.ρ : ℝ)
  set s := √(P.C0 * P.n)
  have hW0 : 0 ≤ √P.stage.W2sq := Real.sqrt_nonneg _
  have hu : P.stage.unitInv = P.D / P.R0 ^ 2 := by
    show P.D / (P.R0 ^ 2 / P.G * P.G) = _
    congr 1; field_simp
  have hb5 : P.stage.b5 = P.D / P.R0 ^ 2 * √P.stage.W2sq := by
    show P.stage.unitInv * √P.stage.W2sq = _
    rw [hu]
  have hbbu : P.stage.bbu = exp (-(P.Mb : ℝ)) * (P.D / P.R0 ^ 2 * √(P.R0 ^ 2 / (2 * P.C0) + 16 * P.R0 ^ 2)) +
      exp (-(P.Mb : ℝ)) * P.stage.b5 := by
    show P.stage.unitInv * (exp (-(P.Mb : ℝ)) * (√(P.R0 ^ 2 / (2 * P.C0) + 16 * P.R0 ^ 2) + √P.stage.W2sq)) = _
    rw [hu, hb5]; ring
  have hsq : √(P.R0 ^ 2 / (2 * P.C0) + 16 * P.R0 ^ 2) ≤ 5 * P.R0 := by
    rw [Real.sqrt_le_left (by linarith)]
    have : P.R0 ^ 2 / (2 * P.C0) ≤ P.R0 ^ 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    nlinarith
  have hexp : exp (-(P.Mb : ℝ)) ≤ 30 * √2 / (4.07 * s) := by
    rw [Real.exp_neg, inv_le_comm₀ (exp_pos _) (by positivity), inv_div]
    exact heM
  have hexp1 : exp (-(P.Mb : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := hp.Mb_ge; linarith [show (0 : ℝ) ≤ P.Mb from Nat.cast_nonneg _]
  have hb50 : 0 ≤ P.stage.b5 := by rw [hb5]; have : 0 ≤ P.D / P.R0 ^ 2 := by positivity
                                   positivity
  have h1 : exp (-(P.Mb : ℝ)) * (P.D / P.R0 ^ 2 * √(P.R0 ^ 2 / (2 * P.C0) + 16 * P.R0 ^ 2)) ≤
      53 / P.A.cR0 / q := by
    have hDR : 0 ≤ P.D / P.R0 ^ 2 := by positivity
    calc exp (-(P.Mb : ℝ)) * (P.D / P.R0 ^ 2 * √(P.R0 ^ 2 / (2 * P.C0) + 16 * P.R0 ^ 2))
        ≤ 30 * √2 / (4.07 * s) * (P.D / P.R0 ^ 2 * (5 * P.R0)) := by gcongr
      _ = 150 * √2 / 4.07 * (P.D / (P.R0 * s)) := by field_simp; ring
      _ = 150 * √2 / 4.07 / (q * P.cR) := by rw [hid]; field_simp
      _ ≤ 53 / P.A.cR0 / q := by
          have hs2 : √(2 : ℝ) ≤ 1.4143 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          rw [div_div, div_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
          have h150 : 150 * √2 ≤ 53 * 4.07 := by nlinarith
          have hcq : 0 ≤ P.A.cR0 * q := by positivity
          nlinarith [mul_le_mul_of_nonneg_right h150 hcq, mul_le_mul_of_nonneg_left hcR hq.le]
  have h2 : exp (-(P.Mb : ℝ)) * P.stage.b5 ≤ P.stage.b5 := by nlinarith [exp_pos (-(P.Mb : ℝ))]
  rw [hbbu]
  linarith

/-- `b_ng ≤ shKng c ℓ²/q`. -/
theorem shares_bng_le (hA : P.A.Valid) (hp : P.Pos) (hRn : (P.n : ℝ) ≤ P.R0 ^ 2) {c : ℝ}
    (hD1 : P.D1 ≤ c * P.n * P.ell ^ 2) (hGκ : P.G / P.κ ≤ (((P.n : ℝ) ^ (P.E.ρ : ℝ))⁻¹) ^ 2)
    (heM : 4.07 * √(P.C0 * P.n) / (30 * √2) ≤ exp (P.Mb : ℝ)) :
    P.stage.bng ≤ P.shKng c * P.ell ^ 2 / (P.n : ℝ) ^ (P.E.ρ : ℝ) := by
  have hn : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hq : 0 < (P.n : ℝ) ^ (P.E.ρ : ℝ) := by positivity
  set q := (P.n : ℝ) ^ (P.E.ρ : ℝ)
  have hℓ := hp.ell_ge
  have hℓ2 : 1 ≤ P.ell ^ 2 := by nlinarith
  have h4 := shares_b4_le hA hp
  have h5 := shares_b5_le hA hp hRn hD1 hGκ
  have hbu := shares_bbu_le hA hp heM
  have hc3 := hA.c3_pos
  have hcR0 := hA.cR0_pos
  have hK4 : 0 ≤ P.shK4 := by unfold shK4; positivity
  have h3 : P.stage.b3 ≤ P.A.c3 * P.shK4 / q := by
    show P.A.c3 * P.stage.b4 ≤ _
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h4 hc3.le
  show P.stage.b3 + P.stage.b4 + P.stage.b5 + P.stage.bbu ≤ _
  have e : P.shKng c * P.ell ^ 2 / q = (P.A.c3 * P.shK4 + P.shK4 + 53 / P.A.cR0) * P.ell ^ 2 / q +
      2 * (P.shK5 c * P.ell ^ 2 / q) := by unfold shKng; ring
  rw [e]
  have hconst : (P.A.c3 * P.shK4 + P.shK4 + 53 / P.A.cR0) / q ≤
      (P.A.c3 * P.shK4 + P.shK4 + 53 / P.A.cR0) * P.ell ^ 2 / q := by
    have hX : 0 ≤ P.A.c3 * P.shK4 + P.shK4 + 53 / P.A.cR0 := by positivity
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hX hℓ2) hq.le
  have hsum : P.A.c3 * P.shK4 / q + P.shK4 / q + 53 / P.A.cR0 / q =
      (P.A.c3 * P.shK4 + P.shK4 + 53 / P.A.cR0) / q := by ring
  linarith

/-- `b_F = b_Lip + 3 b_ng ≤ (shKL + 3 shKng) ℓ²/q`. -/
theorem shares_bF_le (hA : P.A.Valid) (hp : P.Pos) (hRn : (P.n : ℝ) ≤ P.R0 ^ 2) {c : ℝ}
    (hD1 : P.D1 ≤ c * P.n * P.ell ^ 2) (hGκ : P.G / P.κ ≤ (((P.n : ℝ) ^ (P.E.ρ : ℝ))⁻¹) ^ 2)
    (heM : 4.07 * √(P.C0 * P.n) / (30 * √2) ≤ exp (P.Mb : ℝ)) (hlog : log (P.n : ℝ) ≤ P.ell) :
    P.bF ≤ (P.shKL + 3 * P.shKng c) * P.ell ^ 2 / (P.n : ℝ) ^ (P.E.ρ : ℝ) := by
  have hn : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hq : 0 < (P.n : ℝ) ^ (P.E.ρ : ℝ) := by positivity
  have hℓ := hp.ell_ge
  have hL := shares_bLip_le hA hp hlog
  have hng := shares_bng_le hA hp hRn hD1 hGκ heM
  have hKL : 0 ≤ P.shKL := by
    have := hp.bLip_pos
    by_contra h
    have : P.shKL * P.ell / (P.n : ℝ) ^ (P.E.ρ : ℝ) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (not_le.1 h) (by linarith)) hq
    linarith
  have h1 : P.shKL * P.ell / (P.n : ℝ) ^ (P.E.ρ : ℝ) ≤ P.shKL * P.ell ^ 2 / (P.n : ℝ) ^ (P.E.ρ : ℝ) := by
    apply div_le_div_of_nonneg_right _ hq.le
    exact mul_le_mul_of_nonneg_left (by nlinarith) hKL
  show P.stage.bLip + 3 * P.stage.bng ≤ _
  have e : (P.shKL + 3 * P.shKng c) * P.ell ^ 2 / (P.n : ℝ) ^ (P.E.ρ : ℝ) =
      P.shKL * P.ell ^ 2 / (P.n : ℝ) ^ (P.E.ρ : ℝ) + 3 * (P.shKng c * P.ell ^ 2 / (P.n : ℝ) ^ (P.E.ρ : ℝ)) := by
    ring
  rw [e]
  linarith

/-- `b_S ≤ shKS ℓ²/q`. -/
theorem shares_bS_le (hA : P.A.Valid) (hp : P.Pos) (hRn : (P.n : ℝ) ≤ P.R0 ^ 2) {c : ℝ}
    (hD1 : P.D1 ≤ c * P.n * P.ell ^ 2) (hGκ : P.G / P.κ ≤ (((P.n : ℝ) ^ (P.E.ρ : ℝ))⁻¹) ^ 2)
    (heM : 4.07 * √(P.C0 * P.n) / (30 * √2) ≤ exp (P.Mb : ℝ)) (hlog : log (P.n : ℝ) ≤ P.ell) :
    P.stage.bS ≤ P.shKS c * P.ell ^ 2 / (P.n : ℝ) ^ (P.E.ρ : ℝ) := by
  have hn : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hq : 0 < (P.n : ℝ) ^ (P.E.ρ : ℝ) := by positivity
  set q := (P.n : ℝ) ^ (P.E.ρ : ℝ)
  have hℓ := hp.ell_ge
  have hℓ2 : P.ell ≤ P.ell ^ 2 := by nlinarith
  have hG := hp.G_pos
  have hcR0 := hA.cR0_pos
  have hcR := hp.cR_ge
  have hD : 0 < P.D := by linarith [hp.D1_le_D, hp.D1_ge]
  have hng := shares_bng_le hA hp hRn hD1 hGκ heM
  have ht := P.shares_tail_bounds (by linarith) hlog hℓ
  have h5 := shares_sqrt5_le hp
  have hM : 0 < √(P.Mb : ℝ) := Real.sqrt_pos.2 (by have := hp.Mb_ge; positivity)
  have hdS : 0 ≤ π / 2 * √(P.A.dS : ℝ) := by positivity
  set X := π / 2 * √(P.A.dS : ℝ) + P.stage.tail
  have hX0 : 0 ≤ X := add_nonneg hdS (by linarith [ht.1])
  have hX : X ≤ (π / 2 * √(P.A.dS : ℝ) + 2) * P.ell := by
    simp only [X]; nlinarith [ht.2]
  have e : P.D * P.stage.L0 * X / P.G = √5 / (2 * √(P.Mb : ℝ)) * (X / (q * P.cR)) := by
    rw [P.shares_L0_eq (by linarith [hp.C0_ge]) (by linarith)]
    field_simp
    simp only [q]; ring
  have h1 : P.D * P.stage.L0 * X / P.G ≤ (π / 2 * √(P.A.dS : ℝ) + 2) / P.A.cR0 * P.ell ^ 2 / q := by
    rw [e]
    have hqc : 0 < q * P.cR := by nlinarith
    calc √5 / (2 * √(P.Mb : ℝ)) * (X / (q * P.cR)) ≤ 1 * (X / (q * P.cR)) := by gcongr
      _ ≤ (π / 2 * √(P.A.dS : ℝ) + 2) * P.ell / (q * P.A.cR0) := by
          rw [one_mul]
          exact div_le_div₀ (by positivity) hX (by positivity) (mul_le_mul_of_nonneg_left hcR hq.le)
      _ ≤ (π / 2 * √(P.A.dS : ℝ) + 2) / P.A.cR0 * P.ell ^ 2 / q := by
          rw [show (π / 2 * √(P.A.dS : ℝ) + 2) / P.A.cR0 * P.ell ^ 2 / q =
              (π / 2 * √(P.A.dS : ℝ) + 2) * P.ell ^ 2 / (q * P.A.cR0) by field_simp]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hℓ2 (by positivity)
  show P.D * P.stage.L0 * X / P.G + P.stage.bng ≤ _
  have e2 : P.shKS c * P.ell ^ 2 / q = (π / 2 * √(P.A.dS : ℝ) + 2) / P.A.cR0 * P.ell ^ 2 / q +
      P.shKng c * P.ell ^ 2 / q := by unfold shKS; ring
  rw [e2]
  linarith

/-- `b_norm ≤ 1`: `b_norm = 5^{1/2} ((π/2) n^{1/2} + t)/(2 M^{1/2} (C₀ n)^{1/2}) ≤ (π/2 + 1)/5`. -/
theorem shares_bNorm_le (hp : P.Pos) : P.stage.bNorm ≤ 1 := by
  have hn : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hC0 := hp.C0_ge
  have hG := hp.G_pos
  have hR := hp.R0_pos
  have hs : 0 < √(P.C0 * P.n) := Real.sqrt_pos.2 (by positivity)
  have hid := P.shares_R0_mul hs
  have hD : 0 < P.D := by linarith [hp.D1_le_D, hp.D1_ge]
  have h5 := shares_sqrt5_le hp
  have hM : 0 < √(P.Mb : ℝ) := Real.sqrt_pos.2 (by have := hp.Mb_ge; positivity)
  have hsn : 0 < √(P.n : ℝ) := Real.sqrt_pos.2 (by linarith)
  -- `t ≤ n^{1/2}`
  have ht : P.stage.tail ≤ √(P.n : ℝ) := by
    rw [P.shares_tail_eq]
    apply Real.sqrt_le_sqrt
    have hlog := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ P.n) (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at hlog
    have h8 : 8 ≤ √(P.n : ℝ) := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hsq : √(P.n : ℝ) * √(P.n : ℝ) = P.n := Real.mul_self_sqrt (by linarith)
    nlinarith
  have ht0 : 0 ≤ P.stage.tail := by
    rw [P.shares_tail_eq]; exact Real.sqrt_nonneg _
  -- `(C₀ n)^{1/2} ≥ 5 n^{1/2}`
  have hs5 : 5 * √(P.n : ℝ) ≤ √(P.C0 * P.n) := by
    rw [show (5 : ℝ) * √(P.n : ℝ) = √(25 * P.n) by
      rw [Real.sqrt_mul (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hpi := Real.pi_le_four
  have e : P.stage.bNorm = √5 / (2 * √(P.Mb : ℝ)) * ((π / 2 * √(P.n : ℝ) + P.stage.tail) / √(P.C0 * P.n)) := by
    show P.R0 ^ 2 / P.G * P.stage.L0 * (π / 2 * √(P.n : ℝ) + P.stage.tail) / P.R0 = _
    rw [P.shares_L0_eq (by linarith) (by linarith), ← hid]
    field_simp
  rw [e]
  have hX0 : 0 ≤ (π / 2 * √(P.n : ℝ) + P.stage.tail) / √(P.C0 * P.n) := by
    have := Real.pi_pos; positivity
  calc √5 / (2 * √(P.Mb : ℝ)) * ((π / 2 * √(P.n : ℝ) + P.stage.tail) / √(P.C0 * P.n))
      ≤ 1 * ((π / 2 * √(P.n : ℝ) + P.stage.tail) / √(P.C0 * P.n)) := by gcongr
    _ ≤ 1 := by
        rw [one_mul, div_le_one hs]
        nlinarith

/-- The lower bound `1/q ≤ shKLo ℓ^{a_w + 1} b_Lip`. -/
theorem shares_bLip_ge (hA : P.A.Valid) (hp : P.Pos) (hCw : 0 ≤ P.Cw)
    (hcR : P.cR ≤ P.A.cR0 * (1 + P.Cw * 2 ^ P.aw * P.ell ^ P.aw)) (hM3 : (P.Mb : ℝ) ≤ 3 * P.ell)
    (hlog : log (P.n : ℝ) ≤ P.ell) :
    ((P.n : ℝ) ^ (P.E.ρ : ℝ))⁻¹ ≤ P.shKLo * P.ell ^ (P.aw + 1) * P.stage.bLip := by
  have hn : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hq : 0 < (P.n : ℝ) ^ (P.E.ρ : ℝ) := by positivity
  set q := (P.n : ℝ) ^ (P.E.ρ : ℝ)
  have hℓ := hp.ell_ge
  have hG := hp.G_pos
  have hcR0 := hA.cR0_pos
  have hcRp : 0 < P.cR := lt_of_lt_of_le hcR0 hp.cR_ge
  have hD : 0 < P.D := by linarith [hp.D1_le_D, hp.D1_ge]
  have ht := P.shares_tail_bounds (by linarith) hlog hℓ
  have hM : 0 < √(P.Mb : ℝ) := Real.sqrt_pos.2 (by have := hp.Mb_ge; positivity)
  have hM2 : √(P.Mb : ℝ) ≤ 2 * P.ell := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hw := hp.wsharp_nonneg
  have hℓa : 1 ≤ P.ell ^ P.aw := one_le_pow₀ hℓ
  have hcR' : P.cR ≤ P.A.cR0 * (1 + P.Cw * 2 ^ P.aw) * P.ell ^ P.aw := by
    have : 1 + P.Cw * 2 ^ P.aw * P.ell ^ P.aw ≤ (1 + P.Cw * 2 ^ P.aw) * P.ell ^ P.aw := by
      nlinarith [mul_nonneg hCw (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) P.aw)]
    nlinarith [mul_le_mul_of_nonneg_left this hcR0.le]
  -- `b_Lip ≥ 3·5^{1/2}/(2 M^{1/2} q c_R)`
  have hlow : 3 * √5 / (2 * √(P.Mb : ℝ) * (q * P.cR)) ≤ P.stage.bLip := by
    rw [P.shares_bLip_eq (by linarith [hp.C0_ge]) (by linarith) hG]
    have e : 3 * √5 / (2 * √(P.Mb : ℝ) * (q * P.cR)) = √5 * (3 * P.D * 1) / (2 * √(P.Mb : ℝ) * (q * P.cR * P.D)) := by
      field_simp
    rw [e]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    have : 3 * P.D * 1 ≤ 3 * P.D * P.stage.tail := mul_le_mul_of_nonneg_left ht.1 (by linarith)
    have := Real.pi_pos
    nlinarith [mul_nonneg this.le hw]
  have hK : 0 < P.shKLo := by
    unfold shKLo
    have : 0 < 1 + P.Cw * 2 ^ P.aw := by positivity
    positivity
  have hA2 : 0 < 1 + P.Cw * 2 ^ P.aw := by positivity
  -- `q⁻¹ = shKLo ℓ^{a_w+1} · 3·5^{1/2}/(4 ℓ^{a_w + 1} q c_R0 (1 + C_w 2^{a_w}))`
  have hden : 0 < 2 * √(P.Mb : ℝ) * (q * P.cR) := by positivity
  have hkey : q⁻¹ ≤ P.shKLo * P.ell ^ (P.aw + 1) * (3 * √5 / (2 * √(P.Mb : ℝ) * (q * P.cR))) := by
    unfold shKLo
    have h5 : 0 < √(5 : ℝ) := by positivity
    rw [pow_succ]
    have hprod : 2 * √(P.Mb : ℝ) * (q * P.cR) ≤
        2 * (2 * P.ell) * (q * (P.A.cR0 * (1 + P.Cw * 2 ^ P.aw) * P.ell ^ P.aw)) := by
      gcongr
    rw [inv_eq_one_div, div_le_iff₀ hq]
    rw [show 4 * P.A.cR0 * (1 + P.Cw * 2 ^ P.aw) / (3 * √5) * (P.ell ^ P.aw * P.ell) *
        (3 * √5 / (2 * √(P.Mb : ℝ) * (q * P.cR))) * q =
        (2 * (2 * P.ell) * (q * (P.A.cR0 * (1 + P.Cw * 2 ^ P.aw) * P.ell ^ P.aw))) /
          (2 * √(P.Mb : ℝ) * (q * P.cR)) by field_simp; ring]
    rw [le_div_iff₀ hden, one_mul]
    exact hprod
  calc q⁻¹ ≤ P.shKLo * P.ell ^ (P.aw + 1) * (3 * √5 / (2 * √(P.Mb : ℝ) * (q * P.cR))) := hkey
    _ ≤ P.shKLo * P.ell ^ (P.aw + 1) * P.stage.bLip := by gcongr

/-- `G/κ ≤ n^{-2ρ}`, from `G ≤ n^{-g}`, `κ = n^k` and `2ρ < g + k` (`Inputs.Valid.item5`). -/
theorem shares_Gκ_le (hI : P.toInputs.Valid) (hp : P.Pos) :
    P.G / P.κ ≤ (((P.n : ℝ) ^ (P.E.ρ : ℝ))⁻¹) ^ 2 := by
  have hn : (1 : ℝ) ≤ P.n := by exact_mod_cast (show 1 ≤ P.n by have := hp.n_ge; omega)
  have hn0 : (0 : ℝ) < P.n := by linarith
  have hroom : 0 ≤ P.c1 * (4 * (P.aw : ℝ) + 40) := by have := hI.c1_pos; positivity
  have h5 := hI.item5
  show P.G / (P.n : ℝ) ^ (P.E.k : ℝ) ≤ _
  rw [← Real.rpow_neg hn0.le, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
  calc P.G / (P.n : ℝ) ^ (P.E.k : ℝ) ≤ (P.n : ℝ) ^ (-(P.E.g : ℝ)) / (P.n : ℝ) ^ (P.E.k : ℝ) :=
        div_le_div_of_nonneg_right hp.G_le (by positivity)
    _ = (P.n : ℝ) ^ (-(P.E.g : ℝ) + -(P.E.k : ℝ)) := by
        rw [Real.rpow_add hn0, Real.rpow_neg hn0.le (P.E.k : ℝ), div_eq_mul_inv]
    _ ≤ (P.n : ℝ) ^ (-(P.E.ρ : ℝ) * ((2 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hn (by push_cast; linarith)

/-- `log n ≤ ℓ = log(n/G)` for `G ≤ 1`. -/
theorem shares_log_le (hp : P.Pos) : log (P.n : ℝ) ≤ P.ell := by
  have hn0 : (0 : ℝ) < P.n := by exact_mod_cast (show 0 < P.n by have := hp.n_ge; omega)
  exact Real.log_le_log hn0 (le_div_self hn0.le hp.G_pos hp.G_le_one)

end Bounds

/-- The constant of `sharesSpec`: `1 + |shKL| + 3|shKng| + |shKS| + |shKLo|`. -/
noncomputable def shC (c : ℝ) : ℝ := 1 + |P.shKL| + 3 * |P.shKng c| + |P.shKS c| + |P.shKLo|

theorem shC_pos (c : ℝ) : 0 < P.shC c := by unfold shC; positivity

/-- `b ≤ K ℓ²/q` with `K ≤ C` gives `b ≤ C q⁻¹ ℓ²`. -/
theorem shares_scale {b K C x q : ℝ} (hb : b ≤ K * x / q) (hK : K ≤ C) (hx : 0 ≤ x) (hq : 0 < q) :
    b ≤ C * q⁻¹ * x := by
  calc b ≤ K * x / q := hb
    _ = K * q⁻¹ * x := by ring
    _ ≤ C * q⁻¹ * x := by gcongr

/-- The five conjuncts of `SharesSpec` at a point, with the constant `shC c`. -/
theorem shares_at (hI : P.toInputs.Valid) (hp : P.Pos) (hRn : (P.n : ℝ) ≤ P.R0 ^ 2) {c : ℝ}
    (hD1 : P.D1 ≤ c * P.n * P.ell ^ 2) (hcR : P.cR ≤ P.A.cR0 * (1 + P.Cw * 2 ^ P.aw * P.ell ^ P.aw))
    (heM : 4.07 * √(P.C0 * P.n) / (30 * √2) ≤ exp (P.Mb : ℝ)) (hM3 : (P.Mb : ℝ) ≤ 3 * P.ell) :
    P.bF ≤ P.shC c * (P.n : ℝ) ^ (-(P.E.ρ : ℝ)) * P.ell ^ 2 ∧
    P.stage.bS ≤ P.shC c * (P.n : ℝ) ^ (-(P.E.ρ : ℝ)) * P.ell ^ 2 ∧
    P.stage.bng ≤ P.shC c * (P.n : ℝ) ^ (-(P.E.ρ : ℝ)) * P.ell ^ 2 ∧
    P.stage.bNorm ≤ 1 ∧
    (P.n : ℝ) ^ (-(P.E.ρ : ℝ)) ≤ P.shC c * P.ell ^ (P.aw + 1) * P.stage.bLip := by
  have hA := hI.abs
  have hn0 : (0 : ℝ) < P.n := by exact_mod_cast (show 0 < P.n by have := hp.n_ge; omega)
  have hq : 0 < (P.n : ℝ) ^ (P.E.ρ : ℝ) := by positivity
  have hlog := shares_log_le hp
  have hGκ := shares_Gκ_le hI hp
  have hℓ2 : 0 ≤ P.ell ^ 2 := by positivity
  rw [Real.rpow_neg hn0.le]
  have hC1 : |P.shKL| + 3 * |P.shKng c| ≤ P.shC c := by
    unfold shC; have := abs_nonneg (P.shKS c); have := abs_nonneg P.shKLo; linarith
  refine ⟨?_, ?_, ?_, shares_bNorm_le hp, ?_⟩
  · refine shares_scale (shares_bF_le hA hp hRn hD1 hGκ heM hlog) ?_ hℓ2 hq
    linarith [le_abs_self P.shKL, le_abs_self (P.shKng c)]
  · refine shares_scale (shares_bS_le hA hp hRn hD1 hGκ heM hlog) ?_ hℓ2 hq
    unfold shC; linarith [le_abs_self (P.shKS c), abs_nonneg P.shKL, abs_nonneg (P.shKng c),
      abs_nonneg P.shKLo]
  · refine shares_scale (shares_bng_le hA hp hRn hD1 hGκ heM) ?_ hℓ2 hq
    unfold shC; linarith [le_abs_self (P.shKng c), abs_nonneg (P.shKng c), abs_nonneg P.shKL, abs_nonneg (P.shKS c),
      abs_nonneg P.shKLo]
  · refine le_trans (shares_bLip_ge hA hp hI.Cw_nonneg hcR hM3 hlog) ?_
    have hb := hp.bLip_pos
    have hℓ : 0 ≤ P.ell ^ (P.aw + 1) := pow_nonneg (by linarith [hp.ell_ge]) _
    have : P.shKLo ≤ P.shC c := by
      unfold shC; linarith [le_abs_self P.shKLo, abs_nonneg P.shKL, abs_nonneg (P.shKng c),
        abs_nonneg (P.shKS c)]
    gcongr

end Point

/-- The stage's shares at the run's parameters (the shares lemma and the limits of the budget, item (a)). -/
theorem sharesSpec (hP : PosSpec) : SharesSpec := by
  intro I hI
  have hH0 : HorizonSpec := Orders.horizonSpec Orders.levelSpec Orders.anchorLogSpec
  have hD0 : DepthSpec := Orders.depthSpec Orders.anchorLogSpec hH0
  have hR0 : RadiusConstSpec := Orders.radiusConstSpec Orders.anchorLogSpec
  have hr0 : RatioSpec := Orders.ratioSpec Orders.anchorLogSpec hR0 hD0
  have hM0 : RelaxSpec := Orders.relaxSpec hR0 hr0
  obtain ⟨c, -, hDE⟩ := hD0 I hI
  refine ⟨(⟨I, 0, 0⟩ : Point).shC c, Point.shC_pos _ c, ?_⟩
  obtain ⟨N, hN⟩ := (((hP I hI).and (eventually_n_le_R0sq hP hI)).and hDE).and ((hR0 I hI).and (hM0 I hI))
  refine ⟨N, fun n hn G hG => ?_⟩
  obtain ⟨⟨⟨hp, hRn⟩, hDe⟩, ⟨-, hcR⟩, -, -, heM, hM3⟩ := hN n hn G hG
  exact Point.shares_at ⟨I, n, G⟩ hI hp hRn hDe.2 hcR heM hM3

end BcoDim.Main
