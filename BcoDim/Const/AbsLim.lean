/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Const.Abs

@[expose] public section

/-!
# The limits of the constants at `abs18`

The limits `cLeadLim`, `muLim`, `cpotLim`, `startLim`, `potLim`, `coutLim` and `cfinLim` are closed expressions in the
absolute constants of `Abs`: they bound the lead's constant, the level of `M - u`, the potential's constant and the
output's constant as the dimension tends to infinity. At `abs18` the two theorems of this file compare the potential's
limit with its bound `Pbar` and the final constant's limit with `cfinBar`. Each piece is bounded above by a rational,
using rational bounds on `Real.sqrt 2`, `Real.sqrt (11/10)` and `Real.sqrt (1/2)`.
-/

namespace BcoDim

namespace Abs

variable (A : Abs)

/-- The limit of the lead's constant in units of `τ₀`. -/
noncomputable def cLeadLim : ℝ :=
  (2 * A.lo + 1) * A.C1 / A.CB + 2 * A.clip * A.cp * (1 + 2 * A.ρo) / A.CB +
    (A.clip * A.cp) ^ 2 * (1 + A.ρo) ^ 2 / (A.cs * A.CB ^ 2) + A.cs * (1 + 2 * A.ρo) ^ 2 / (4 * (1 + A.ρo) ^ 2)

/-- A bound of the limit of the level of (M-u). -/
noncomputable def muLim : ℝ := 8 * Real.sqrt 2 / (1 + A.ρo) * A.cσ * (Real.sqrt (1 / 2) + A.ellLim / 3)

/-- A bound of the limit of the potential's constant. -/
noncomputable def cpotLim : ℝ := A.cW + 8 * A.cδ + A.pertLim + 2 * A.mE2Lim + A.bsv

/-- The start's share of the potential, `P₀/D² = (1 + √2)²/(2 (1 + ρ_o)²)`. -/
noncomputable def startLim : ℝ := (1 + Real.sqrt 2) ^ 2 / (2 * (1 + A.ρo) ^ 2)

/-- A bound of the limit of the potential's post-fixed point inequality. -/
noncomputable def potLim : ℝ := A.startLim + 64 * A.cLeadLim / A.τDen + A.muLim + 64 * A.cpotLim

/-- A bound of the limit of the output's constant. -/
noncomputable def coutLim : ℝ :=
  A.cmpLev + A.gapE + (A.startLim + A.muLim) / 16 + 2 * A.cLeadLim / A.τDen + A.cpotLim

/-- A bound of the limit of the final constant. -/
noncomputable def cfinLim : ℝ := A.coutLim + (A.gapE + 4 * A.coutLim) / (2 * A.finReg) + A.finTol

end Abs

private lemma absLim_sqrt_le {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y ^ 2) : Real.sqrt x ≤ y :=
  (Real.sqrt_le_left hy).2 h

private lemma absLim_le_sqrt {x y : ℝ} (hy : 0 < y) (h : y ^ 2 ≤ x) : y ≤ Real.sqrt x :=
  (Real.le_sqrt' hy).2 h

private lemma absLim_rho : abs18.ρo = 1 := by
  unfold Abs.ρo
  norm_num [abs18]

private lemma absLim_sqrt2_le : Real.sqrt 2 ≤ 1415 / 1000 :=
  absLim_sqrt_le (by norm_num) (by norm_num)

private lemma absLim_sqrt2_ge : 1414 / 1000 ≤ Real.sqrt 2 :=
  absLim_le_sqrt (by norm_num) (by norm_num)

private lemma absLim_sqrtE_le : Real.sqrt (11 / 10) ≤ 105 / 100 :=
  absLim_sqrt_le (by norm_num) (by norm_num)

private lemma absLim_sqrtH_le : Real.sqrt (1 / 2) ≤ 7072 / 10000 :=
  absLim_sqrt_le (by norm_num) (by norm_num)

private lemma absLim_ell_le : abs18.ellLim ≤ 31 / 100 := by
  unfold Abs.ellLim
  simp only [abs18]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [absLim_sqrt2_ge]

private lemma absLim_ell_nonneg : 0 ≤ abs18.ellLim := by
  unfold Abs.ellLim
  simp only [abs18]
  positivity

private lemma absLim_mu_aux (s X : ℝ) (hs : s ≤ 1415 / 1000) (hX : X ≤ 811 / 1000) (hX0 : 0 ≤ X) :
    8 * s / (1 + 1) * (172 / 100000) * X ≤ 1 / 100 := by
  have h := mul_le_mul hs hX hX0 (by norm_num)
  have e : 8 * s / (1 + 1) * (172 / 100000) * X = 688 / 100000 * (s * X) := by ring
  rw [e]
  linarith

private lemma absLim_mE_aux (s X : ℝ) (hs : s ≤ 105 / 100) (hX : X ≤ 811 / 1000) (hX0 : 0 ≤ X) :
    2 * s * (172 / 100000) * X ≤ 2935 / 1000000 := by
  have h := mul_le_mul hs hX hX0 (by norm_num)
  have e : 2 * s * (172 / 100000) * X = 344 / 100000 * (s * X) := by ring
  rw [e]
  linarith

private lemma absLim_cLead_le : abs18.cLeadLim ≤ 77 / 1000 := by
  unfold Abs.cLeadLim
  rw [absLim_rho]
  norm_num [abs18]

private lemma absLim_mu_le : abs18.muLim ≤ 1 / 100 := by
  have hX : Real.sqrt (1 / 2) + abs18.ellLim / 3 ≤ 811 / 1000 := by
    linarith [absLim_sqrtH_le, absLim_ell_le]
  have hX0 : 0 ≤ Real.sqrt (1 / 2) + abs18.ellLim / 3 := by
    linarith [absLim_ell_nonneg, Real.sqrt_nonneg (1 / 2)]
  unfold Abs.muLim
  have hcσ : abs18.cσ = 172 / 100000 := rfl
  rw [absLim_rho, hcσ]
  exact absLim_mu_aux _ _ absLim_sqrt2_le hX hX0

private lemma absLim_pert_le : abs18.pertLim ≤ 2973 / 1000000 := by
  have hE : abs18.Emax = 11 / 10 := rfl
  have hb : abs18.bsv = 1 / 4000 := rfl
  unfold Abs.pertLim
  rw [hE, hb]
  have h := mul_le_mul absLim_sqrt2_le absLim_sqrtE_le (Real.sqrt_nonneg _) (by norm_num)
  nlinarith [h]

private lemma absLim_mE_le : abs18.mE2Lim ≤ 2935 / 1000000 := by
  have hX : Real.sqrt (1 / 2) + abs18.ellLim / 3 ≤ 811 / 1000 := by
    linarith [absLim_sqrtH_le, absLim_ell_le]
  have hX0 : 0 ≤ Real.sqrt (1 / 2) + abs18.ellLim / 3 := by
    linarith [absLim_ell_nonneg, Real.sqrt_nonneg (1 / 2)]
  unfold Abs.mE2Lim
  have hE : abs18.Emax = 11 / 10 := rfl
  have hcσ : abs18.cσ = 172 / 100000 := rfl
  rw [hE, hcσ]
  exact absLim_mE_aux _ _ absLim_sqrtE_le hX hX0

private lemma absLim_cpot_le : abs18.cpotLim ≤ 19 / 1000 := by
  have hW : abs18.cW = 1 / 200 := rfl
  have hδ : abs18.cδ = 5 / 10000 := rfl
  have hb : abs18.bsv = 1 / 4000 := rfl
  unfold Abs.cpotLim
  rw [hW, hδ, hb]
  linarith [absLim_pert_le, absLim_mE_le]

private lemma absLim_start_le : abs18.startLim ≤ 73 / 100 := by
  unfold Abs.startLim
  rw [absLim_rho, div_le_iff₀ (by norm_num)]
  nlinarith [absLim_sqrt2_le, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private lemma absLim_pot_le : abs18.potLim ≤ 208 / 100 := by
  have hτ : abs18.τDen = 40 := rfl
  unfold Abs.potLim
  rw [hτ]
  linarith [absLim_start_le, absLim_cLead_le, absLim_mu_le, absLim_cpot_le]

private lemma absLim_cout_le : abs18.coutLim ≤ 115 / 1000 := by
  have h1 : abs18.cmpLev = 1 / 40 := rfl
  have h2 : abs18.gapE = 1 / 50 := rfl
  have h3 : abs18.τDen = 40 := rfl
  unfold Abs.coutLim
  rw [h1, h2, h3]
  linarith [absLim_start_le, absLim_mu_le, absLim_cLead_le, absLim_cpot_le]

/-- The potential's limit at `abs18` is below its bound `Pbar = 21/10`. -/
theorem abs18_potLim_lt : abs18.potLim < abs18.Pbar := by
  have h : abs18.Pbar = 21 / 10 := rfl
  rw [h]
  linarith [absLim_pot_le]

/-- The final constant's limit at `abs18` is below its bound `cfinBar = 1/5`. -/
theorem abs18_cfinLim_lt : abs18.cfinLim < abs18.cfinBar := by
  have h1 : abs18.gapE = 1 / 50 := rfl
  have h2 : abs18.finReg = 100 := rfl
  have h3 : abs18.finTol = 1 / 25 := rfl
  have h4 : abs18.cfinBar = 1 / 5 := rfl
  have h5 : (2 : ℝ) * 100 = 200 := by norm_num
  unfold Abs.cfinLim
  rw [h1, h2, h3, h4, h5]
  linarith [absLim_cout_le]

/-- The conditions on `Abs` that the count and the solve's bridge add: the count's limits below their bounds (the
limits of the budget, the potential and the final constant), `E_max ≤ 2` (the stage's centre), `E₀ > 0`,
`abortS ≥ 12` (the abort radius), and the constants of the solve in the run (`voteK ≥ 6`, `voteB > 8√2`, the
levels). -/
structure Abs.LimValid (A : Abs) : Prop where
  /-- The stage's centre: `Φ(y) - f⋆ ≤ 2 E_max G ≤ 4G`. -/
  Emax_le : A.Emax ≤ 2
  pot : A.potLim < A.Pbar
  cfin : A.cfinLim < A.cfinBar
  /-- The energy at the start is positive. -/
  E0_pos : 0 < A.E0
  /-- The stage's abort radius covers its output: `‖x̄‖ ≤ 12 R₀` gives `‖ĝ‖ ≤ a_max`. -/
  abortS_ge : 12 ≤ A.abortS
  /-- The vote's batch term: `voteK ≥ 6`. -/
  voteK_ge : 6 ≤ A.voteK
  /-- The vote's ratio term covers `K R₀/D → 8√2`. -/
  voteB_gt : 8 * Real.sqrt 2 < A.voteB
  /-- The solve's level constants (the solve in the run, `LemmaSolveN`). -/
  svAB : 1 ≤ A.svA + A.svB
  svA_sq : 37 ≤ A.svA ^ 2
  svB_ge : 1 + A.svA ≤ A.svB

theorem abs18_limValid : abs18.LimValid where
  Emax_le := by norm_num [abs18]
  pot := abs18_potLim_lt
  cfin := abs18_cfinLim_lt
  E0_pos := by norm_num [abs18]
  voteK_ge := by norm_num [abs18]
  voteB_gt := by
    have h : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have : abs18.voteB = 62 / 5 := rfl
    rw [this]; linarith
  svAB := by norm_num [abs18]
  svA_sq := by norm_num [abs18]
  svB_ge := by norm_num [abs18]
  abortS_ge := by norm_num [abs18]

end BcoDim
