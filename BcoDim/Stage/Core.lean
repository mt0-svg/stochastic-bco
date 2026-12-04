/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Defs

@[expose] public section

/-!
# The core of a stage's regime

`RegimeCore P` lists the conditions of the regime that the items of a stage use for their own bounds: positivity,
the lag, `R ≤ D`, the floors of `C₀` and `M`, `4 ≤ B₀ ≤ n`, the step's contraction `16 h L_U ≤ 1`, `T_B ≥ 10` and
`432 C_L² ≤ n`. It carries no share: the regime (R) (`Regime`, with its shares at the
fixed accuracies `0.0085`, `0.001`) and the regime (R') (`StageParams.Regime'`, with the shares as
definitions) both give it (`Regime.core`, `StageParams.Regime'.core`).
-/

namespace BcoDim.Count

/-- The conditions of a stage's regime that carry no share. -/
structure RegimeCore (P : OctParams) : Prop where
  pos_n : 1 ≤ P.n
  pos_G : 0 < P.G
  G_le : P.G ≤ 1
  pos_s : 0 < P.s
  s_le : P.s ≤ 1
  lag : 1 / P.s ≤ (P.n : ℝ) ^ (1 / 4 : ℝ)
  pos_R : 0 < P.R
  R_le_D : P.R ≤ P.D
  CL_pos : 0 < P.CL
  /-- `C₀ ≥ 25 log(250 C_L R/(G √n))`, and `C₀ ≥ 25` (the free energy lemma). -/
  C0_ge : 25 * Real.log (250 * P.CL * P.R / (P.G * Real.sqrt P.n)) ≤ P.C0 ∧ 25 ≤ P.C0
  /-- `M ≥ max(6, log(4·10⁴ D/R))`. -/
  M_ge : 6 ≤ P.M ∧ Real.log (40000 * P.r) ≤ P.M
  /-- At least four antithetic pairs a step. -/
  B0_ge : 4 ≤ P.B0
  /-- At most `n` pairs a step. -/
  B0_le : (P.B0 : ℝ) ≤ P.n
  /-- `16 h L_U ≤ 1`. -/
  hLU_le : 16 * P.h * P.LU ≤ 1
  /-- `T_B ≥ 10`. -/
  TB_ge : 10 ≤ P.TB
  /-- `432 C_L² ≤ n`. -/
  CL_n : 432 * P.CL ^ 2 ≤ P.n

namespace Regime

variable {P : OctParams}

/-- `B₀ ≥ 4` in the regime (R): `n² ≥ 384 K r² ≥ 384` (`fail_n`), so `n > 9` and `n^{3/4} ≥ √n > 3`. -/
theorem B0_ge (hR : Regime P) : 4 ≤ P.B0 := by
  have hr : 1 ≤ P.r := by
    unfold OctParams.r
    rw [le_div_iff₀ hR.pos_R]
    linarith [hR.R_le_D]
  have hK : (1 : ℝ) ≤ P.K := by
    have hD : 0 < P.D := lt_of_lt_of_le hR.pos_R hR.R_le_D
    have hR0 := hR.pos_R
    have : 1 ≤ P.K := by
      unfold OctParams.K
      rw [Nat.one_le_ceil_iff]
      positivity
    exact_mod_cast this
  have h1 : 1 ≤ P.r ^ 2 := one_le_pow₀ hr
  have hn2 : (384 : ℝ) ≤ (P.n : ℝ) ^ 2 := by
    have := hR.fail_n
    nlinarith [mul_le_mul hK h1 zero_le_one (by linarith)]
  have hn1 : (1 : ℝ) ≤ P.n := by exact_mod_cast hR.pos_n
  have hsq : 3 < Real.sqrt P.n := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  have hpow : Real.sqrt P.n ≤ (P.n : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  rw [hR.B0_eq]
  have h3 : ((3 : ℕ) : ℝ) < (P.n : ℝ) ^ (3 / 4 : ℝ) := by
    push_cast
    linarith
  exact Nat.succ_le_of_lt (Nat.lt_ceil.2 h3)

/-- `B₀ = ⌈n^{3/4}⌉ ≤ n`. -/
theorem B0_le (hR : Regime P) : (P.B0 : ℝ) ≤ P.n := by
  have hn : (1 : ℝ) ≤ P.n := by exact_mod_cast hR.pos_n
  have h1 : (P.n : ℝ) ^ (3 / 4 : ℝ) ≤ P.n :=
    calc (P.n : ℝ) ^ (3 / 4 : ℝ) ≤ (P.n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
      _ = P.n := Real.rpow_one _
  rw [hR.B0_eq]
  exact_mod_cast Nat.ceil_le.2 h1

/-- The regime (R) gives its core. -/
theorem core (hR : Regime P) : RegimeCore P :=
  ⟨hR.pos_n, hR.pos_G, hR.G_le, hR.pos_s, hR.s_le, hR.lag, hR.pos_R, hR.R_le_D, hR.CL_pos, hR.C0_ge, hR.M_ge,
    hR.B0_ge, hR.B0_le, hR.hLU_le, hR.TB_ge, hR.CL_n⟩

instance : Coe (Regime P) (RegimeCore P) := ⟨core⟩

end Regime

end BcoDim.Count
