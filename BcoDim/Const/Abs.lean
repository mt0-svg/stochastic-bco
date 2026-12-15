/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The absolute constants of the run

`Abs` holds the numbers of the run and of its proof that do not depend on the dimension `n` or the accuracy `G`: the
thresholds of the tests, the shares of the budgets, the moment of the stage, the caps. Every lemma of the components
takes its numbers from an `Abs` and the hypothesis `Abs.Valid`, never from a literal.

`Abs.Valid` lists the inequalities among these numbers that the proof uses, one conjunct each, so that a moved constant
breaks exactly the conjuncts it enters. The inequalities that involve `n` or `G` are the `Valid` predicates of the
component parameters (`StageParams`, `PeelParams`, `SolveParams`, `OriginParams`, `TiltParams`) and are proved
eventually in `n` by `Main.params_valid`.

* The origin (Proposition "The origin with high probability" of version 1.2 of the paper): its target `η = c' h / D₁`, the distance test at
  `dTest C₁ h / η`, the value test
  at `vTest C₁ h` with `vN / (C₁ h)²` differences a mean, the gradient test at `gTest η²`, the clip of the tilt at
  `clip η`. The gradient test accepts every point with `|∇M| ≤ gLo η` and rejects every point with `|∇M| > clip η`
  (`gradAccept`, `gradReject`: `x² ± 2 (2x² + 1)^{1/2}` bounds the test's statistic at `|∇M| = x η`).
* The peel: the tilt's share `c_t`, the scale constant `C_B`, the strength share `c_s`; the lead's tilt bound
  `clip c' (1 + 2 ρ_o) ≤ c_t C_B` (`tiltLead`), with `ρ_o = dTest C₁ / c'`.
* The sign step: the shares `c_W` (noise) and `c_δ` (tilt), the window's denominator `win`, the two
  branches `cut1`, `cut2` of the cut constant and its cap `C_b^max`.
* The solve: `σ̂ = c_σ λ_δ^{-1/2}`, the bias share `b_sv`.
* The energy: its bound `E_max`, its start `E₀`, and the limit of the budget of the energy step as `n → ∞`
  (`budgetLim`), which `budget` asks to be below `E_max`. The other terms of the budget vanish as `n → ∞`
  uniformly in `G`; the solve's terms tend to the constants `pertLim` and `mE2Lim` once `σ̂` is of order
  `λ_δ^{-1/2}`.
* The stage: the moment `p` of item 3, the threshold of item 3 at `c₃` times the share of item 4, the dimension `d_S`
  of the held span, the constant `c_R0` of the stage's radius.
* The count (the limits of the budget and the potential lemma): the bound `P̄` of the potential, the bound `c̄_fin`
  of the output's mean excess, the comparator's level, the free energy's gap, the final stage's radius,
  regularisation and regret, the success level.

`abs18` is the set of the raise to `δ = 1/18`; `abs18_valid` checks `Abs.Valid` there.
-/

namespace BcoDim

/-- The absolute constants of the run and of its proof. -/
structure Abs where
  /-- The bound of the energy, `E_k ≤ E_max G`. -/
  Emax : ℝ
  /-- The energy at the start, `E₀ ≤ E₀ G`. -/
  E0 : ℝ
  /-- The anchor's level in units of `h`: the cloud's mean is within `C₁ h` of the minimum. -/
  C1 : ℝ
  /-- The level `h = κ G / hDen`. -/
  hDen : ℝ
  /-- The threshold `τ₀ = G / τDen`. -/
  τDen : ℝ
  /-- The origin's target `η = c' h / D₁`. -/
  cp : ℝ
  /-- The origin's distance test: a candidate `o` with `|o| > dTest C₁ h / η` is rejected. -/
  dTest : ℝ
  /-- The clip of the tilt and the gradient bound on the origin's event, `clip η`. -/
  clip : ℝ
  /-- The gradient bound `gLo η` of a candidate that the gradient test must accept. -/
  gLo : ℝ
  /-- The gradient test's threshold `gTest η²`. -/
  gTest : ℝ
  /-- The value test's threshold `vTest C₁ h`. -/
  vTest : ℝ
  /-- The variance bound of a difference of the value test, in units of `(C₁ h)²`. -/
  vVar : ℝ
  /-- The value test's mean of `vN / (C₁ h)²` differences. -/
  vN : ℝ
  /-- The mean excess of the descent's output, in units of `C₁ h` (Markov's inequality in the value test). -/
  dMean : ℝ
  /-- The level of the origin on its event, `M(o) - f⋆ ≤ lo C₁ h`. -/
  lo : ℝ
  /-- The peel's tilt share `c_t`. -/
  ct : ℝ
  /-- The peel's scale constant `C_B`, `λ' = A' n C_B / τ₀`. -/
  CB : ℝ
  /-- The peel's strength share `c_s`, `ε = c_s C_B A' n / D²`. -/
  cs : ℝ
  /-- The sign step's share for the noise, `c_W`. -/
  cW : ℝ
  /-- The tilt's accuracy share `c_δ`. -/
  cδ : ℝ
  /-- The window `A' C_B = R₀² K b_F / (win c_W n)`. -/
  win : ℝ
  /-- The first branch of the cut constant, `C_b ≥ cut1 b_F C_B`. -/
  cut1 : ℝ
  /-- The second branch of the cut constant, `C_b ≥ cut2 b_F C_B clip η / δ_t`. -/
  cut2 : ℝ
  /-- The cap of the cut constant, `C_b ≤ C_b^max`. -/
  Cbmax : ℝ
  /-- The solve's accuracy `σ̂ = c_σ λ_δ^{-1/2}`. -/
  cσ : ℝ
  /-- The solve's bias share `b_sv`. -/
  bsv : ℝ
  /-- The stage's abort radius, `|x̄| ≤ abortS R₀`; the solve's input is at most `abortS G/R₀`. -/
  abortS : ℝ
  /-- The ratio constant of the radius lemma of the solve, item (d), `d_good/t_ς^{1/2} ≤ dRatio K^{1/2}/σ̂`. -/
  dRatio : ℝ
  /-- The solve's vote constant (`6.1` in `t₀ = t_ς / (svA + C_L)²`). -/
  svA : ℝ
  /-- The solve's level constant (`7.1` in `C_L = svB + (1 + √2) L_sv`). -/
  svB : ℝ
  /-- The moment of item 3 of the stage. -/
  p : ℕ
  /-- The threshold of item 3, `b₃ = c₃ b₄`. -/
  c3 : ℝ
  /-- The dimension of the held span of a stage. -/
  dS : ℕ
  /-- The stage's radius `R₀ = n^ρ c_R D / (C₀ n)^{1/2}` with `c_R = c_R0 max(1, w_n)`. -/
  cR0 : ℝ
  /-- The tilt's sample size `N_t = ⌈tiltN / δ_t²⌉`. -/
  tiltN : ℝ
  /-- The failure budget of the stages, `K r² p_st ≤ pstBudget`. -/
  pstBudget : ℝ
  /-- The bound `P̄` of the potential, `P_k ≤ P̄ D²` (the potential lemma, read as a post-fixed point). -/
  Pbar : ℝ
  /-- The bound `c̄_fin` of the output's mean excess, `c_fin ≤ c̄_fin` (the limits of the budget). -/
  cfinBar : ℝ
  /-- The comparator's level in units of `G` (the count). -/
  cmpLev : ℝ
  /-- The free energy's gap in units of `G` (the count). -/
  gapE : ℝ
  /-- The final stage's radius `ρ = finRad D`. -/
  finRad : ℝ
  /-- The final stage's regularisation `λ = G/(finReg R²)`, so that `λ/2 = G/(2 finReg R²)`. -/
  finReg : ℝ
  /-- The final stage's regret in units of `G`. -/
  finTol : ℝ
  /-- The success level of the output, `Δ(z̄_fin) ≤ succLev G`. -/
  succLev : ℝ
  /-- The vote range's batch constant, the `6` of `ℓ_B = σ̂/(16 √2 b_sv) + 6/K^{1/2} + 12.4 b_sv/(σ̂ K)` (the solve in
  the run). -/
  voteK : ℝ
  /-- The vote range's bias constant, the `12.4` of `ℓ_B` (the solve in the run). -/
  voteB : ℝ

namespace Abs

variable (A : Abs)

/-- The ratio `ρ_o = dTest C₁ / c'` of the origin's depth to the anchor's: `|o| ≤ ρ_o D₁`. -/
noncomputable def ρo : ℝ := A.dTest * A.C1 / A.cp

/-- The limit of `ℓ_B λ_δ^{1/2}` as `n → ∞`: `c_σ / (16 √2 b_sv)`. -/
noncomputable def ellLim : ℝ := A.cσ / (16 * Real.sqrt 2 * A.bsv)

/-- The limit of the solve's perturbation in the energy, `(K R₀ / (2D)) Γ_B b_sv` at `K R₀ / D → 8 √2`,
`Γ_B → 2 E_max^{1/2}`. -/
noncomputable def pertLim : ℝ := 4 * Real.sqrt 2 * (2 * Real.sqrt A.Emax) * A.bsv

/-- The limit of the martingale term of the energy, `Γ_B σ̂ ((λ_δ / 2)^{1/2} + ℓ_B λ_δ / 3)` at `σ̂ = c_σ λ_δ^{-1/2}`. -/
noncomputable def mE2Lim : ℝ := 2 * Real.sqrt A.Emax * A.cσ * (Real.sqrt (1 / 2) + A.ellLim / 3)

/-- The limit of the budget of the energy step: the start, the noise and tilt shares of the sign step, the solve's
perturbation and martingale. -/
noncomputable def budgetLim : ℝ := A.E0 + A.cW + 8 * A.cδ + A.pertLim + A.mE2Lim

/-- The inequalities among the absolute constants that the proof uses. -/
structure Valid : Prop where
  Emax_pos : 0 < A.Emax
  C1_pos : 0 < A.C1
  hDen_pos : 0 < A.hDen
  τDen_pos : 0 < A.τDen
  cp_pos : 0 < A.cp
  dTest_pos : 0 < A.dTest
  ct_pos : 0 < A.ct
  CB_pos : 0 < A.CB
  cs_pos : 0 < A.cs
  cW_pos : 0 < A.cW
  cδ_pos : 0 < A.cδ
  win_pos : 0 < A.win
  cut1_pos : 0 < A.cut1
  cut2_pos : 0 < A.cut2
  Cbmax_pos : 0 < A.Cbmax
  cσ_pos : 0 < A.cσ
  bsv_pos : 0 < A.bsv
  abortS_pos : 0 < A.abortS
  dRatio_pos : 0 < A.dRatio
  svA_pos : 0 < A.svA
  svB_pos : 0 < A.svB
  p_pos : 1 ≤ A.p
  /-- The moment of item 3 is even, `p = 2q` (Markov's inequality at an even moment). -/
  p_even : A.p = 2 * (A.p / 2)
  c3_pos : 0 < A.c3
  dS_pos : 1 ≤ A.dS
  cR0_pos : 0 < A.cR0
  tiltN_pos : 0 < A.tiltN
  pstBudget_pos : 0 < A.pstBudget
  Pbar_pos : 0 < A.Pbar
  cfinBar_pos : 0 < A.cfinBar
  cmpLev_pos : 0 < A.cmpLev
  gapE_pos : 0 < A.gapE
  finRad_pos : 0 < A.finRad
  finReg_pos : 0 < A.finReg
  finTol_pos : 0 < A.finTol
  succLev_pos : 0 < A.succLev
  voteK_pos : 0 < A.voteK
  voteB_pos : 0 < A.voteB
  /-- The lead's tilt term (the sizes of the tilt): `clip c' (1 + 2 ρ_o) ≤ c_t C_B`. -/
  tiltLead : A.clip * A.cp * (1 + 2 * A.ρo) ≤ A.ct * A.CB
  /-- The gradient test accepts a candidate with `|∇M| ≤ gLo η`. -/
  gradAccept : A.gLo ^ 2 + 2 * Real.sqrt (2 * A.gLo ^ 2 + 1) ≤ A.gTest
  /-- The gradient test rejects a candidate with `|∇M| > clip η` (`x² - 2(2x² + 1)^{1/2}` increases for `x ≥ 2`). -/
  gradReject : A.gTest ≤ A.clip ^ 2 - 2 * Real.sqrt (2 * A.clip ^ 2 + 1)
  two_le_clip : 2 ≤ A.clip
  /-- The value test's variance bound is above the limit `2` of `2 + Λ²/2` (`OriginParams.Valid.vVar_ge` at large `n`). -/
  two_lt_vVar : 2 < A.vVar
  /-- The value test reads at least one difference (`valueRadius` alone allows `vN = 0`, by `x/0 = 0`). -/
  vN_pos : 0 < A.vN
  /-- The value test's radius: `2 (vVar / vN)^{1/2} ≤ 1/2`. -/
  valueRadius : 2 * Real.sqrt (A.vVar / A.vN) ≤ 1 / 2
  /-- Markov's inequality on the descent's output in the value test: `dMean / (vTest - 1/2) ≤ 1/16`. -/
  markov : A.dMean / (A.vTest - 1 / 2) ≤ 1 / 16
  one_lt_vTest : 1 / 2 < A.vTest
  /-- The two branches of the cut constant give `ρ ≤ 1/2`: `2 cut2 ≤ cut1`. -/
  cut_half : 2 * A.cut2 ≤ A.cut1
  /-- The tilt's sample: `4 d_S c₀ ≤ tiltN` once `c₀ = 8 + 10 Λ²` is near `8`. -/
  tiltN_gt : 32 * (A.dS : ℝ) < A.tiltN
  /-- The origin's level on its event covers the value test (the descent theorem): `vTest + 3/2 ≤ lo`. -/
  lo_ge : A.vTest + 3 / 2 ≤ A.lo
  /-- The gradient bound of an accepted candidate is at least the descent theorem's `14`. -/
  gLo_ge : 14 ≤ A.gLo
  /-- The distance test's constant is at least the descent theorem's `96`. -/
  dTest_ge : 96 ≤ A.dTest
  /-- The descent's mean excess in units of `C₁ h` is at least the descent theorem's `1.03`. -/
  dMean_ge : 103 / 100 ≤ A.dMean
  /-- The solve's ratio: `d_good ≤ dRatio G/R₀` with `a_max = abortS G/R₀`. -/
  abortS_lt : A.abortS < A.dRatio
  /-- The cut's second branch covers the sign step's noise (the cut constant lemma): `N_e ≤ 2 b_F G = 2 τDen b_F τ₀`,
  so `ρ_k ≤ 2 τDen b_F C_B/C_b ≤ cut2 b_F C_B/C_b`. -/
  cut2_ge : 2 * A.τDen ≤ A.cut2
  /-- The window's denominator is the threshold's (the sign sums lemma: `γ_a K 2 b_F G/λ' = win c_W τ₀ = c_W G`). -/
  win_eq : A.win = A.τDen
  /-- The limit of the budget of the energy step is below `E_max`, strictly, so that the budget holds at every large
  `n` (the energy lemma with the solve's accuracy of order `λ_δ^{-1/2}`). -/
  budget : A.budgetLim < A.Emax

end Abs

/-- The absolute constants of the raise to `δ = 1/18` (the main theorem). -/
noncomputable def abs18 : Abs where
  Emax := 11 / 10
  E0 := 1045 / 1000
  C1 := 1
  hDen := 40
  τDen := 40
  cp := 96
  dTest := 96
  clip := 28
  gLo := 14
  gTest := 400
  vTest := 17
  vVar := 201 / 100
  vN := 33
  dMean := 103 / 100
  lo := 37 / 2
  ct := 1 / 100
  CB := 806400
  cs := 1 / 10
  cW := 1 / 200
  cδ := 5 / 10000
  win := 40
  cut1 := 160
  cut2 := 80
  Cbmax := 10000
  cσ := 172 / 100000
  bsv := 1 / 4000
  abortS := 12
  dRatio := 1201 / 100
  svA := 61 / 10
  svB := 71 / 10
  p := 24
  c3 := 30
  dS := 5
  cR0 := 37700
  tiltN := 193
  pstBudget := 1 / 1000
  Pbar := 21 / 10
  cfinBar := 1 / 5
  cmpLev := 1 / 40
  gapE := 1 / 50
  finRad := 60
  finReg := 100
  finTol := 1 / 25
  succLev := 23 / 50
  voteK := 6
  voteB := 62 / 5

private lemma sqrt_le_of_sq_le {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y ^ 2) : Real.sqrt x ≤ y :=
  (Real.sqrt_le_left hy).2 h

private lemma le_sqrt_of_sq_le {x y : ℝ} (hy : 0 < y) (h : y ^ 2 ≤ x) : y ≤ Real.sqrt x :=
  (Real.le_sqrt' hy).2 h

/-- The budget's limit at `abs18` is at most `1.06`. -/
theorem abs18_budgetLim_le : abs18.budgetLim ≤ 106 / 100 := by
  have h2u : Real.sqrt 2 ≤ 1415 / 1000 := sqrt_le_of_sq_le (by norm_num) (by norm_num)
  have h2l : 1414 / 1000 ≤ Real.sqrt 2 := le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have hE : Real.sqrt (11 / 10) ≤ 105 / 100 := sqrt_le_of_sq_le (by norm_num) (by norm_num)
  have hh : Real.sqrt (1 / 2) ≤ 7072 / 10000 := sqrt_le_of_sq_le (by norm_num) (by norm_num)
  have hE0 : 0 ≤ Real.sqrt (11 / 10) := Real.sqrt_nonneg _
  have hell : abs18.ellLim ≤ 3042 / 10000 := by
    simp only [Abs.ellLim, abs18]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hell0 : 0 ≤ abs18.ellLim := by simp only [Abs.ellLim, abs18]; positivity
  have hpert : abs18.pertLim ≤ 2972 / 1000000 := by
    simp only [Abs.pertLim, abs18]
    have : Real.sqrt 2 * Real.sqrt (11 / 10) ≤ 1415 / 1000 * (105 / 100) :=
      mul_le_mul h2u hE hE0 (by norm_num)
    nlinarith
  have hm : abs18.mE2Lim ≤ 2921 / 1000000 := by
    simp only [Abs.mE2Lim]
    have e : abs18.Emax = 11 / 10 := rfl
    have e2 : abs18.cσ = 172 / 100000 := rfl
    rw [e, e2]
    have h1 : Real.sqrt (1 / 2) + abs18.ellLim / 3 ≤ 7072 / 10000 + 3042 / 10000 / 3 := by linarith
    have h0 : 0 ≤ Real.sqrt (1 / 2) + abs18.ellLim / 3 := by positivity
    have := mul_le_mul hE h1 h0 (by norm_num)
    nlinarith
  simp only [Abs.budgetLim]
  have e : abs18.E0 + abs18.cW + 8 * abs18.cδ = 1054 / 1000 := by norm_num [abs18]
  linarith

theorem abs18_valid : abs18.Valid where
  Emax_pos := by norm_num [abs18]
  C1_pos := by norm_num [abs18]
  hDen_pos := by norm_num [abs18]
  τDen_pos := by norm_num [abs18]
  cp_pos := by norm_num [abs18]
  dTest_pos := by norm_num [abs18]
  ct_pos := by norm_num [abs18]
  CB_pos := by norm_num [abs18]
  cs_pos := by norm_num [abs18]
  cW_pos := by norm_num [abs18]
  cδ_pos := by norm_num [abs18]
  win_pos := by norm_num [abs18]
  cut1_pos := by norm_num [abs18]
  cut2_pos := by norm_num [abs18]
  Cbmax_pos := by norm_num [abs18]
  cσ_pos := by norm_num [abs18]
  bsv_pos := by norm_num [abs18]
  abortS_pos := by norm_num [abs18]
  dRatio_pos := by norm_num [abs18]
  svA_pos := by norm_num [abs18]
  svB_pos := by norm_num [abs18]
  p_pos := by norm_num [abs18]
  p_even := by norm_num [abs18]
  c3_pos := by norm_num [abs18]
  dS_pos := by norm_num [abs18]
  cR0_pos := by norm_num [abs18]
  tiltN_pos := by norm_num [abs18]
  pstBudget_pos := by norm_num [abs18]
  Pbar_pos := by norm_num [abs18]
  cfinBar_pos := by norm_num [abs18]
  cmpLev_pos := by norm_num [abs18]
  gapE_pos := by norm_num [abs18]
  finRad_pos := by norm_num [abs18]
  finReg_pos := by norm_num [abs18]
  finTol_pos := by norm_num [abs18]
  succLev_pos := by norm_num [abs18]
  voteK_pos := by norm_num [abs18]
  voteB_pos := by norm_num [abs18]
  tiltLead := by norm_num [abs18, Abs.ρo]
  gradAccept := by
    have : Real.sqrt (2 * 14 ^ 2 + 1) ≤ 20 := sqrt_le_of_sq_le (by norm_num) (by norm_num)
    simp only [abs18]
    linarith
  gradReject := by
    have : Real.sqrt (2 * 28 ^ 2 + 1) ≤ 40 := sqrt_le_of_sq_le (by norm_num) (by norm_num)
    simp only [abs18]
    linarith
  two_le_clip := by norm_num [abs18]
  two_lt_vVar := by norm_num [abs18]
  vN_pos := by norm_num [abs18]
  valueRadius := by
    have : Real.sqrt (201 / 100 / 33) ≤ 1 / 4 := sqrt_le_of_sq_le (by norm_num) (by norm_num)
    simp only [abs18]
    linarith
  markov := by norm_num [abs18]
  one_lt_vTest := by norm_num [abs18]
  cut_half := by norm_num [abs18]
  tiltN_gt := by norm_num [abs18]
  lo_ge := by norm_num [abs18]
  gLo_ge := by norm_num [abs18]
  dTest_ge := by norm_num [abs18]
  dMean_ge := by norm_num [abs18]
  abortS_lt := by norm_num [abs18]
  cut2_ge := by norm_num [abs18]
  win_eq := by norm_num [abs18]
  budget := by
    have := abs18_budgetLim_le
    have e : abs18.Emax = 11 / 10 := rfl
    rw [e]
    linarith

end BcoDim
