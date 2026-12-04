/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Top.BillDef
public import BcoDim.Main.Spec.Valid
public import BcoDim.Main.Valid.ParamsValid
public import BcoDim.Main.Inputs18
public import BcoDim.Main.Link1

@[expose] public section

/-!
# The failure of the run of the octave is at most `4/5`

At a valid point with the absolute constants of the theorem (`c̄_fin = 1/5`, the stages' failure budget `1/1000`), the
failure at `0.46 G` is at most `4/5` once the first link's horizon is at least `20 C_w` (`topFail_le`): the final stage
fails with probability at most `c_fin/0.46 ≤ 10/23`, the run of the count at most `K p_st + 2δ + K p_v + δ_T ≤
1/1000 + 1/32000 + 2 n^{-5}` (`K r² p_st ≤ 1/1000` with `r ≥ 1`), the origin `G/n² ≤ 10^{-6}`, and the first link
`C_w/n₁ + (G/n)² ≤ 1/20 + 10^{-6}`.
-/

open Real

namespace BcoDim.Main

/-- **The failure of the run of the octave** at a valid point is at most `4/5`. -/
theorem topFail_le {P : Point} (hV : P.Valid) (hp : P.Pos) (hcf : P.A.cfinBar = 1 / 5)
    (hpb : P.A.pstBudget = 1 / 1000) (hn1 : P.Cw ≤ (P.n1 : ℝ) / 20) : topFail P ≤ 4 / 5 := by
  have hn : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hn0 : (0 : ℝ) < P.n := by linarith
  have hG := hp.G_pos
  have hG1 := hp.G_le_one
  have hr := hp.r_ge
  have hK : (1 : ℝ) ≤ P.K := by
    have := hp.K_ge
    nlinarith [Real.sqrt_nonneg 2, show (1 : ℝ) ≤ 8 * √2 by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]]
  -- the final stage
  have h4 : topP4 P ≤ 10 / 23 := by
    have := hV.count.cfin_le
    unfold topP4
    rw [div_le_iff₀ (by norm_num)]
    have h' : P.count.cfinBar = P.A.cfinBar := rfl
    rw [h', hcf] at this
    linarith
  -- the stages
  have hst : (P.K : ℝ) * P.stage.pst ≤ 1 / 1000 := by
    have h := hV.stageFail
    rw [hpb] at h
    rcases le_or_gt ((P.K : ℝ) * P.stage.pst) 0 with h0 | h0
    · linarith
    · have hr2 : (1 : ℝ) ≤ P.r ^ 2 := by nlinarith
      nlinarith
  have hpv : (P.K : ℝ) * P.count.pv = ((P.n : ℝ) ^ 5)⁻¹ := by
    show (P.K : ℝ) * (((P.n : ℝ) ^ 5)⁻¹ / P.K) = _
    field_simp
  have hn5 : ((P.n : ℝ) ^ 5)⁻¹ ≤ 1 / 10 ^ 15 := by
    calc ((P.n : ℝ) ^ 5)⁻¹ ≤ ((1000 : ℝ) ^ 5)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hn 5)
      _ = 1 / 10 ^ 15 := by norm_num
  have hδc : P.count.δc ≤ 1 / 64000 := by
    show 1 / (64 * (P.n : ℝ)) ≤ _
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hδT : P.count.δT ≤ 1 / 10 ^ 15 := hn5
  have hrun : runFail P ≤ 1 / 1000 + 2 / 64000 + 2 / 10 ^ 15 := by
    unfold runFail
    have e1 : (P.count.K : ℝ) * P.count.pst = (P.K : ℝ) * P.stage.pst := rfl
    have e2 : (P.count.K : ℝ) * P.count.pv = (P.K : ℝ) * P.count.pv := rfl
    rw [e1, e2, hpv]
    linarith
  -- the origin and the first link
  have hG2 : P.G / (P.n : ℝ) ^ 2 ≤ 1 / 10 ^ 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    calc P.G * 10 ^ 6 ≤ 1 * 10 ^ 6 := by gcongr
      _ = 1000 ^ 2 := by norm_num
      _ ≤ (P.n : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hn 2
  have hδo : P.δo ≤ 1 / 10 ^ 6 := hG2
  have hδ1 : topδ1 P ≤ 1 / 10 ^ 6 := by
    unfold topδ1
    rw [div_pow]
    refine le_trans ?_ hG2
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have hn1pos : (0 : ℝ) < P.n1 := by
    have := hp.n1_ge
    exact_mod_cast (show 0 < P.n1 by omega)
  have h1 : topP1 P ≤ 1 / 20 + 1 / 10 ^ 6 := by
    unfold topP1
    have : P.Cw / P.n1 ≤ 1 / 20 := by
      rw [div_le_iff₀ hn1pos]; linarith
    linarith
  unfold topFail
  linarith

/-- The failure of the run of the octave is at most `4/5` at every large `n`, uniformly in `G` in the range, at the
inputs of the theorem. -/
theorem eventually_topFail_le {k : Anchor.LGConst} {C : ℝ} {a : ℕ} (hk : k.Valid) (hChor : 0 < k.Chor) (hC : 0 ≤ C) :
    (inputs18 k C a).Eventually fun P => topFail P ≤ 4 / 5 := by
  have hI := inputs18_valid (a := a) hk hChor hC
  obtain ⟨n1, h1⟩ := params_valid _ hI
  obtain ⟨n2, h2⟩ := posSpec _ hI
  refine ⟨max (max n1 n2) ⌈20 * C / k.Chor⌉₊, fun n hn G hG => ?_⟩
  have hV := h1 n (by omega) G hG
  have hp := h2 n (by omega) G hG
  set P : Point := ⟨inputs18 k C a, n, G⟩
  have hPI : P.toInputs = inputs18 k C a := rfl
  refine topFail_le hV hp rfl rfl ?_
  have hCw : P.Cw = C := rfl
  rw [hCw, Point.n1_eq P hPI]
  have hnX : 20 * C / k.Chor ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈20 * C / k.Chor⌉₊ ≤ n by omega))
  have hn1000 : 1000 ≤ n := hp.n_ge
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hh1 := hp.h1_pos
  have hh1le := hp.h1_le
  have hL : 1 ≤ log (2 * n / P.h1) := by
    have hn1000r : (1000 : ℝ) ≤ n := by exact_mod_cast hn1000
    have hx : 2 * (n : ℝ) ≤ 2 * n / P.h1 := by rw [le_div_iff₀ hh1]; nlinarith
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  have hA : k.Chor * (n : ℝ) ^ 3 * log (2 * n / P.h1) ^ 8 / P.h1 ^ 2 ≤ (Anchor.anchorHorizon k n P.h1 : ℝ) := Nat.le_ceil _
  have hn3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    simpa using pow_le_pow_right₀ hn1 (show 1 ≤ 3 by norm_num)
  have hL8 : 1 ≤ log (2 * n / P.h1) ^ 8 := one_le_pow₀ hL
  have hh2 : P.h1 ^ 2 ≤ 1 := by nlinarith
  have hB : k.Chor * (n : ℝ) ≤ k.Chor * (n : ℝ) ^ 3 * log (2 * n / P.h1) ^ 8 / P.h1 ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc k.Chor * (n : ℝ) * P.h1 ^ 2 ≤ k.Chor * (n : ℝ) * 1 := by gcongr
      _ ≤ k.Chor * (n : ℝ) ^ 3 * log (2 * n / P.h1) ^ 8 := by
          rw [mul_one, mul_assoc]
          gcongr
          nlinarith
  have hX : 20 * C ≤ k.Chor * n := by rw [div_le_iff₀ hChor] at hnX; linarith
  linarith

end BcoDim.Main
