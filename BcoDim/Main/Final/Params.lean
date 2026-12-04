/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.FinalBound
public import BcoDim.Count.SmoothedFacts
public import BcoDim.Stage.SmoothPhi.Lemma
public import BcoDim.Main.Params

@[expose] public section

/-!
# The final stage of the run: its parameters

From the run's last point `c`, the final stage (`Count.finalM`, BcoDim/Count/FinalStage.lean) runs a projected
stochastic descent on `B(c, ρ)` for `F_c = f̂ + (λ/2)‖· - c‖²`. At the parameters `Q` of a stage (an `OctParams` in the
core of the regime, `Count.RegimeCore`), with the loss `(5/2) C_L n^{-1/2}`-Lipschitz (`finalL`):

* `T = ⌈100 C₀ κ² R² n/G²⌉` pairs (`finalT`), the step `η = R/(κ (n T)^{1/2})`, `λ = G/(100 R²)`, `ρ = 60 D`
  (`finalParOf`); `finalPar P` is `finalParOf` at the stages' parameters of the point `P`;
* `final_finV_le`: the second moment of a pair, `V ≤ 0.6375 κ² n` (from `432 C_L² ≤ n` and `κ ≥ 1`);
* `final_key`: `T ≥ 1`, `η > 0`, `R²/η ≤ G T/50` and `η V ≤ 0.01275 G` (with `X = κ (n T)^{1/2}`, `Y = R X/T`:
  `Y² = R² κ² n/T ≤ G²/(100 C₀) ≤ (G/50)²`, `R²/η = Y T`, `η V ≤ 0.6375 Y`);
* `final_finHyp`: the hypotheses `FinHyp` of the stage's analysis for a convex `(5/2) C_L n^{-1/2}`-Lipschitz loss at
  least `f⋆`, in a space of dimension `n`;
* `final_smoothPhiAt`: Lemma 5.2 of the paper at the smoothed loss `f̂ = smoothed φ s`;
* at a point: `finalL` is the Lipschitz constant `Λ = (5/2)(2/n)^{1/2}` of the frame (`finalL_stage`),
  `1 ≤ T < 100 C₀ κ² R₀² n/G² + 1` (`finalPar_T`) and `finHyp_finalPar`.

Junk values: `R > 0`, `G > 0`, `s > 0`, `n ≥ 1` in the core of the regime, so `κ = 1/s ≥ 1`, `T ≥ 1` and the square
root `(n T)^{1/2}` is positive: `η` is a true quotient.
-/

open Real

namespace BcoDim.Main

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count

/-- The pairs of the final stage, `T = ⌈100 C₀ κ² R² n/G²⌉`. -/
noncomputable def finalT (Q : OctParams) : ℕ := ⌈100 * Q.C0 * Q.κ ^ 2 * Q.R ^ 2 * Q.n / Q.G ^ 2⌉₊

/-- The final stage at the parameters `Q`: `η = R/(κ (n T)^{1/2})`, `λ = G/(100 R²)`, `ρ = 60 D`, `T = finalT Q`. -/
noncomputable def finalParOf (Q : OctParams) : FinPar where
  η := Q.R / (Q.κ * √(Q.n * finalT Q))
  lam := Q.G / (100 * Q.R ^ 2)
  ρ := 60 * Q.D
  T := finalT Q

/-- The final stage of the run at the point `P`, at the stages' parameters. -/
noncomputable def finalPar (P : Point) : FinPar := finalParOf P.stage.toOctParams

/-- The Lipschitz constant of the loss, `(5/2) C_L n^{-1/2}`. -/
noncomputable abbrev finalL (Q : OctParams) : ℝ := 5 / 2 * Q.CL / √Q.n

section Generic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Q : OctParams}

theorem final_one_le_κ (hR : RegimeCore Q) : 1 ≤ Q.κ := one_le_one_div hR.pos_s hR.s_le

theorem finalL_pos (hR : RegimeCore Q) : 0 < finalL Q := by
  have := hR.CL_pos
  have : (0 : ℝ) < Q.n := by exact_mod_cast hR.pos_n
  unfold finalL
  positivity

/-- The second moment of a pair: `V ≤ 0.6375 κ² n` (`432 C_L² ≤ n`). -/
theorem final_finV_le (hR : RegimeCore Q) (hdim : Module.finrank ℝ E = Q.n) :
    finV E Q (finalL Q) ≤ 0.6375 * Q.κ ^ 2 * Q.n := by
  have hCL := hR.CL_n
  unfold finV finalL
  rw [hdim]
  have hn : (1 : ℝ) ≤ Q.n := by exact_mod_cast hR.pos_n
  have hn0 : (0 : ℝ) < Q.n := by linarith
  have hs : √(Q.n : ℝ) ^ 2 = Q.n := Real.sq_sqrt hn0.le
  have hκ := final_one_le_κ hR
  have hL : (5 / 2 * Q.CL / √(Q.n : ℝ)) ^ 2 = 6.25 * Q.CL ^ 2 / Q.n := by rw [div_pow, hs]; ring
  rw [hL]
  have e : (17 / 2 * (Q.n : ℝ) + 1) * (6.25 * Q.CL ^ 2 / Q.n) = 53.125 * Q.CL ^ 2 + 6.25 * Q.CL ^ 2 / Q.n := by
    field_simp
    ring
  rw [e]
  have h1 : 6.25 * Q.CL ^ 2 / Q.n ≤ 6.25 * Q.CL ^ 2 := div_le_self (by positivity) hn
  have h3 : (Q.n : ℝ) ≤ Q.κ ^ 2 * Q.n := le_mul_of_one_le_left hn0.le (by nlinarith)
  linarith

/-- The numbers of the final stage: `T ≥ 1`, `η > 0`, `R²/η ≤ G T/50` and `η V ≤ 0.01275 G`. -/
theorem final_key (hR : RegimeCore Q) (hdim : Module.finrank ℝ E = Q.n) :
    1 ≤ finalT Q ∧ 0 < (finalParOf Q).η ∧ Q.R ^ 2 / (finalParOf Q).η ≤ Q.G * finalT Q / 50 ∧
      (finalParOf Q).η * finV E Q (finalL Q) ≤ 0.01275 * Q.G := by
  have hG := hR.pos_G
  have hRp := hR.pos_R
  have hC := hR.C0_ge.2
  have hn : (1 : ℝ) ≤ Q.n := by exact_mod_cast hR.pos_n
  have hn0 : (0 : ℝ) < Q.n := by linarith
  have hκ := final_one_le_κ hR
  have hκ0 : 0 < Q.κ := by linarith
  have hT0 : 100 * Q.C0 * Q.κ ^ 2 * Q.R ^ 2 * Q.n / Q.G ^ 2 ≤ (finalT Q : ℝ) := Nat.le_ceil _
  have hTpos : 0 < 100 * Q.C0 * Q.κ ^ 2 * Q.R ^ 2 * Q.n / Q.G ^ 2 := by
    have : 0 < Q.C0 := by linarith
    positivity
  have hT1 : 1 ≤ finalT Q := Nat.one_le_ceil_iff.2 hTpos
  set Tr : ℝ := (finalT Q : ℝ) with hTr_def
  have hTr : 0 < Tr := by
    have : (1 : ℝ) ≤ Tr := by rw [hTr_def]; exact_mod_cast hT1
    linarith
  set X := Q.κ * √(Q.n * Tr) with hX_def
  have hX : X ^ 2 = Q.κ ^ 2 * (Q.n * Tr) := by
    rw [hX_def, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ Q.n * Tr)]
  have hXpos : 0 < X := by rw [hX_def]; positivity
  set Y := Q.R * X / Tr with hY_def
  have hY0 : 0 ≤ Y := by rw [hY_def]; positivity
  have hY2 : Y ^ 2 ≤ Q.G ^ 2 / 2500 := by
    have e : Y ^ 2 = Q.R ^ 2 * Q.κ ^ 2 * Q.n / Tr := by
      rw [hY_def, div_pow, mul_pow, hX]
      field_simp
    rw [e, div_le_iff₀ hTr]
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < Q.G ^ 2)).1 hT0
    have hk : 0 ≤ Q.κ ^ 2 * Q.R ^ 2 * Q.n := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hC hk]
  have hY : Y ≤ Q.G / 50 := by nlinarith [hY2, hY0, hG]
  have hV := final_finV_le (E := E) hR hdim
  have hk : 0.6375 * Q.κ ^ 2 * Q.n = 0.6375 * (X ^ 2 / Tr) := by
    have h : X ^ 2 / Tr = Q.κ ^ 2 * Q.n := by
      rw [hX, div_eq_iff hTr.ne']
      ring
    rw [h]
    ring
  refine ⟨hT1, ?_, ?_, ?_⟩
  · show 0 < Q.R / X
    positivity
  · show Q.R ^ 2 / (Q.R / X) ≤ Q.G * Tr / 50
    have e : Q.R ^ 2 / (Q.R / X) = Y * Tr := by
      rw [hY_def]
      field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_right hY hTr.le
    linarith
  · show Q.R / X * finV E Q (finalL Q) ≤ 0.01275 * Q.G
    have k : Q.R / X * finV E Q (finalL Q) ≤ Q.R / X * (0.6375 * Q.κ ^ 2 * Q.n) :=
      mul_le_mul_of_nonneg_left hV (by positivity)
    have e2 : Q.R / X * (0.6375 * Q.κ ^ 2 * Q.n) = 0.6375 * Y := by
      rw [hk, hY_def]
      field_simp
    linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The hypotheses of the final stage's analysis, for a convex `(5/2) C_L n^{-1/2}`-Lipschitz loss at least `f⋆`. -/
theorem final_finHyp (hR : RegimeCore Q) (hdim : Module.finrank ℝ E = Q.n) {φ : E → ℝ} {fs : ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hlip : ∀ x y, |φ x - φ y| ≤ finalL Q * ‖x - y‖) (hlow : ∀ y, fs ≤ φ y) :
    FinHyp Q (finalParOf Q) φ fs (finalL Q) where
  lip := hlip
  L_pos := finalL_pos hR
  convex := hconv
  lower := hlow
  s_pos := hR.pos_s
  dim := by rw [hdim]; exact hR.pos_n
  η_pos := (final_key (E := E) hR hdim).2.1
  lam_nonneg := by
    have := hR.pos_G
    show 0 ≤ Q.G / (100 * Q.R ^ 2)
    positivity
  ρ_pos := by
    have := hR.pos_R.trans_le hR.R_le_D
    show 0 < 60 * Q.D
    linarith

/-- Lemma 5.2 of the paper at the smoothed loss `f̂ = smoothed φ s`, in the core of the regime. -/
theorem final_smoothPhiAt (hR : RegimeCore Q) (hdim : Module.finrank ℝ E = Q.n) {φ : E → ℝ} {fs : ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hlip : ∀ x y, |φ x - φ y| ≤ finalL Q * ‖x - y‖) (hlow : ∀ y, fs ≤ φ y) :
    SmoothPhiAt Q (smoothed φ Q.s) fs :=
  Stage.lemmaSmoothPhi E Q (smoothed φ Q.s) fs hdim hR.pos_n hR.pos_G hR.pos_R hR.CL_pos hR.C0_ge.2 hR.C0_ge.1
    (smoothed_convexOn (finalL_pos hR).le hlip hconv Q.s) (smoothed_lip (finalL_pos hR).le hlip Q.s)
    (smoothed_lower (finalL_pos hR).le hlip hlow Q.s)

end Generic

/-! ### At a point -/

section Point

variable (P : Point)

/-- The Lipschitz constant of the loss at the stages' parameters is the frame's, `Λ = (5/2)(2/n)^{1/2}`. -/
theorem finalL_stage : finalL P.stage.toOctParams = P.Λ := by
  show 5 / 2 * √2 / √(P.n : ℝ) = 5 / 2 * √(2 / (P.n : ℝ))
  rw [Real.sqrt_div' 2 (Nat.cast_nonneg P.n)]
  ring

variable {P}

/-- The pairs of the final stage at a valid point: `1 ≤ T < 100 C₀ κ² R₀² n/G² + 1`. -/
theorem finalPar_T (hP : P.Valid) :
    1 ≤ (finalPar P).T ∧ ((finalPar P).T : ℝ) < 100 * P.C0 * P.κ ^ 2 * P.R0 ^ 2 * P.n / P.G ^ 2 + 1 := by
  have hR := hP.stage.toRegimeCore
  have hG := hR.pos_G
  have hRp := hR.pos_R
  have hC := hR.C0_ge.2
  have hκ := final_one_le_κ hR
  have hpos : 0 < 100 * P.stage.C0 * P.stage.κ ^ 2 * P.stage.R ^ 2 * P.stage.n / P.stage.G ^ 2 := by
    have : 0 < P.stage.C0 := by linarith
    have : 0 < P.stage.κ := by linarith
    have : (0 : ℝ) < P.stage.n := by exact_mod_cast hR.pos_n
    positivity
  have he : P.stage.κ = P.κ := one_div_one_div P.κ
  have e1 : P.stage.C0 = P.C0 := rfl
  have e2 : P.stage.R = P.R0 := rfl
  have e3 : (P.stage.n : ℝ) = P.n := rfl
  have e4 : P.stage.G = P.G := rfl
  refine ⟨Nat.one_le_ceil_iff.2 hpos, ?_⟩
  have hT : (finalPar P).T =
      ⌈100 * P.stage.C0 * P.stage.κ ^ 2 * P.stage.R ^ 2 * P.stage.n / P.stage.G ^ 2⌉₊ := rfl
  have h := Nat.ceil_lt_add_one hpos.le
  rw [hT]
  rw [he, e1, e2, e3, e4] at h ⊢
  exact h

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The hypotheses of the final stage's analysis at a valid point, for a convex `Λ`-Lipschitz loss at least `f⋆` in a
space of dimension `n`. -/
theorem finHyp_finalPar (hP : P.Valid) (hdim : Module.finrank ℝ E = P.n) {φ : E → ℝ} {fs : ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hlip : ∀ x y, |φ x - φ y| ≤ P.Λ * ‖x - y‖) (hlow : ∀ y, fs ≤ φ y) :
    FinHyp P.stage.toOctParams (finalPar P) φ fs P.Λ := by
  rw [← finalL_stage P] at hlip ⊢
  exact final_finHyp hP.stage.toRegimeCore hdim hconv hlip hlow

end Point

end BcoDim.Main
