/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Bill.Base
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Std.Internal.Order.Automation

@[expose] public section

/-!
# The solve's batch and levels

The orders of the solve's parameters (`a = a_w`): the target `t_ς = σ̂² G²/(R₀² K)` between `n^{-5/3} G² ℓ^{-2a - 9/2}`
and `n^{-5/3} G² ℓ^{a + 1/2}`; the levels, `2^{L_sv} ≤ max(1, 2·4 t_ς D²/((svA + svB) b_sv G)²) ≲ n^{1/3} ℓ^{a + 9/2}`
(the least `L` of its set: `L_sv - 1` is outside it, and `t₀(L) ≤ t_ς/(svA + svB)²`), so `L_sv ≲ ℓ` and
`C_L = svB + (1 + √2) L_sv ≲ ℓ`; `t₀ = t_ς/(svA + C_L)² ≳ n^{-5/3} G² ℓ^{-2a - 13/2}`; the oracle's root
`ν = (τ₀/(C_B h)) ((4Λ² + 2)(n + 1))^{1/2} ≲ n^{7/18}` and `G₂ = 2 max(a_max, √2 ν) = 2√2 ν`; the batch
`N₀ = ⌈G₂² (svA + C_L)²/t_ς⌉ ≲ n^{22/9} G^{-2} ℓ^{2a + 13/2}`, at least one.
-/

open Real

namespace BcoDim.Main

namespace Bill

variable {I : Inputs} (h : Hyp I)

/-! ### Facts on the solve's parameters, pointwise -/

theorem solvep_CLv_nonneg (V : SolveParams) (hV : V.Valid) : 0 ≤ V.CLv := by
  have h1 : (0 : ℝ) ≤ (1 + √2) * (V.Lsv : ℝ) := mul_nonneg (by positivity) (Nat.cast_nonneg _)
  have h2 := hV.svB_pos
  unfold SolveParams.CLv
  linarith

theorem solvep_RK_pos (V : SolveParams) (hV : V.Valid) : 0 < V.R0 ^ 2 * (V.K : ℝ) :=
  mul_pos (pow_pos hV.R0_pos 2) (Nat.cast_pos.mpr (by have := hV.K_pos; omega))

theorem solvep_tς_pos (V : SolveParams) (hV : V.Valid) : 0 < V.tς := by
  unfold SolveParams.tς
  exact div_pos (mul_pos (pow_pos hV.σh_pos 2) (pow_pos hV.pos_G 2)) (solvep_RK_pos V hV)

theorem solvep_G2_pos (V : SolveParams) (hV : V.Valid) : 0 < V.G2 := by
  have h1 : 0 < √2 * V.ν := mul_pos (by positivity) hV.ν_pos
  have h2 : √2 * V.ν ≤ max V.amax (√2 * V.ν) := le_max_right _ _
  unfold SolveParams.G2
  linarith

theorem solvep_G2_eq (V : SolveParams) (hV : V.Valid) : V.G2 = 2 * √2 * V.ν := by
  unfold SolveParams.G2
  rw [max_eq_right hV.amax_le]
  ring

theorem solvep_N0_one_le (V : SolveParams) (hV : V.Valid) :
    1 ≤ ⌈V.G2 ^ 2 * (V.svA + V.CLv) ^ 2 / V.tς⌉₊ := by
  have h1 : 0 < V.svA + V.CLv := by linarith [solvep_CLv_nonneg V hV, hV.svA_pos]
  exact Nat.one_le_ceil_iff.mpr
    (div_pos (mul_pos (pow_pos (solvep_G2_pos V hV) 2) (pow_pos h1 2)) (solvep_tς_pos V hV))

/-- The levels: `2^{L_sv} ≤ max(1, 2 X₀)` with `X₀ = 4 t_ς/(svA + svB)² · D²/(b_sv G)²`. The least `L` of the set
is the level: `L_sv - 1` is outside it, so `2^{L_sv - 1} < 4 t₀(L_sv - 1) D²/(b_sv G)² ≤ X₀`. -/
theorem solvep_two_pow_Lsv_le (P : Point) (hs : 0 < P.A.svA + P.A.svB) (htς : 0 ≤ P.tς) :
    (2 : ℝ) ^ P.Lsv ≤ max 1 (2 * (4 * (P.tς / (P.A.svA + P.A.svB) ^ 2) * P.D ^ 2 / (P.A.bsv * P.G) ^ 2)) := by
  rcases Nat.eq_zero_or_pos P.Lsv with h0 | hpos
  · rw [h0, pow_zero]
    exact le_max_left _ _
  · obtain ⟨k, hk⟩ : ∃ k, P.Lsv = k + 1 := ⟨P.Lsv - 1, by omega⟩
    have hk' : k < P.Lsv := by omega
    have hm : k ∉ {L : ℕ | 4 * P.t0At L * P.D ^ 2 / (P.A.bsv * P.G) ^ 2 ≤ 2 ^ L} :=
      Nat.notMem_of_lt_sInf hk'
    have hm2 : (2 : ℝ) ^ k < 4 * P.t0At k * P.D ^ 2 / (P.A.bsv * P.G) ^ 2 := not_le.mp hm
    have hle : P.A.svA + P.A.svB ≤ P.A.svA + (P.A.svB + (1 + √2) * (k : ℝ)) := by
      have : (0 : ℝ) ≤ (1 + √2) * (k : ℝ) := mul_nonneg (by positivity) (Nat.cast_nonneg _)
      linarith
    have ht0 : P.t0At k ≤ P.tς / (P.A.svA + P.A.svB) ^ 2 := by
      unfold Point.t0At
      exact div_le_div_of_nonneg_left htς (pow_pos hs 2) (pow_le_pow_left₀ hs.le hle 2)
    have hX : 4 * P.t0At k * P.D ^ 2 / (P.A.bsv * P.G) ^ 2 ≤
        4 * (P.tς / (P.A.svA + P.A.svB) ^ 2) * P.D ^ 2 / (P.A.bsv * P.G) ^ 2 := by
      gcongr
    rw [hk, pow_succ]
    refine le_max_of_le_right ?_
    linarith

include h

theorem ub_tς : UB I (fun P => P.solve.tς) (-5 / 3) 2 ((I.aw : ℝ) + 1 / 2) := by
  have hX : UB I (fun P => P.σh ^ 2 * P.G ^ 2) 0 2 0 :=
    (((ub_σh h).pow 2).mul (UB.G.pow 2)).congr (by norm_num) (by norm_num) (by norm_num)
  have hden : LB I (fun P => P.R0 ^ 2 * (P.K : ℝ)) (5 / 3) 0 (-1 / 2 - (I.aw : ℝ)) :=
    (((lb_R0 h).pow 2).mul (lb_K h)).congr (by norm_num) (by norm_num) (by ring)
  have hY : UB I (fun P => P.σh ^ 2 * P.G ^ 2 / (P.R0 ^ 2 * (P.K : ℝ))) (-5 / 3) 2 ((I.aw : ℝ) + 1 / 2) :=
    (hX.div hden).congr (by norm_num) (by norm_num) (by ring)
  exact hY.of_eq ⟨0, fun _ _ _ _ _ => rfl⟩

theorem lb_tς : LB I (fun P => P.solve.tς) (-5 / 3) 2 (-2 * (I.aw : ℝ) - 9 / 2) := by
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  have hX : LB I (fun P => P.σh ^ 2 * P.G ^ 2) 0 2 (-1) :=
    (((lb_σh h).pow 2).mul (LB.G.pow 2)).congr (by norm_num) (by norm_num) (by norm_num)
  have hden : UB I (fun P => P.R0 ^ 2 * (P.K : ℝ)) (5 / 3) 0 (2 * (I.aw : ℝ) + 7 / 2) :=
    (((ub_R0 h).pow 2).mul (ub_K h)).congr (by norm_num) (by norm_num) (by ring)
  have hpos : I.Eventually fun P => Base P → 0 < P.R0 ^ 2 * (P.K : ℝ) :=
    facts_mono hF fun P hP => solvep_RK_pos P.solve hP.valid.solve
  have hY : LB I (fun P => P.σh ^ 2 * P.G ^ 2 / (P.R0 ^ 2 * (P.K : ℝ))) (-5 / 3) 2
      (-2 * (I.aw : ℝ) - 9 / 2) :=
    (hX.div hden hpos).congr (by norm_num) (by norm_num) (by ring)
  exact hY.of_eq ⟨0, fun _ _ _ _ _ => rfl⟩

theorem ub_two_pow_Lsv : UB I (fun P => (2 : ℝ) ^ P.solve.Lsv) (1 / 3) 0 ((I.aw : ℝ) + 9 / 2) := by
  have hA := h.valid.abs
  have hc : 0 < (I.A.svA + I.A.svB) ^ 2 := pow_pos (add_pos hA.svA_pos hA.svB_pos) 2
  have hT : UB I (fun P => P.solve.tς) (-5 / 3) 2 ((I.aw : ℝ) + 1 / 2) := ub_tς h
  have hNum : UB I (fun P => 8 / (I.A.svA + I.A.svB) ^ 2 * P.solve.tς * P.D ^ 2) (1 / 3) 2
      ((I.aw : ℝ) + 9 / 2) :=
    ((hT.const_mul (8 / (I.A.svA + I.A.svB) ^ 2) (div_nonneg (by norm_num) hc.le)).mul
      ((ub_D h).pow 2)).congr (by norm_num) (by norm_num) (by ring)
  have hG : LB I (fun P => (I.A.bsv * P.G) ^ 2) 0 2 0 :=
    ((LB.G.const_mul I.A.bsv hA.bsv_pos).pow 2).congr (by norm_num) (by norm_num) (by norm_num)
  have hX0 : UB I (fun P => 8 / (I.A.svA + I.A.svB) ^ 2 * P.solve.tς * P.D ^ 2 / (I.A.bsv * P.G) ^ 2)
      (1 / 3) 0 ((I.aw : ℝ) + 9 / 2) :=
    (hNum.div hG).congr (by norm_num) (by norm_num) (by ring)
  have hY : UB I (fun P => max 1 (8 / (I.A.svA + I.A.svB) ^ 2 * P.solve.tς * P.D ^ 2 / (I.A.bsv * P.G) ^ 2))
      (1 / 3) 0 ((I.aw : ℝ) + 9 / 2) :=
    ((UB.const (I := I) 1 zero_le_one).weaken (by norm_num) (by positivity)).max' hX0
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine hY.of_le (facts_mono hF fun P hP => ?_)
  have hs : 0 < P.A.svA + P.A.svB := by
    rw [hP.inp]
    exact add_pos hA.svA_pos hA.svB_pos
  have htς : 0 ≤ P.tς := (solvep_tς_pos P.solve hP.valid.solve).le
  have key := solvep_two_pow_Lsv_le P hs htς
  rw [hP.inp] at key
  have e2 : max (1 : ℝ) (2 * (4 * (P.tς / (I.A.svA + I.A.svB) ^ 2) * P.D ^ 2 / (I.A.bsv * P.G) ^ 2))
      = max 1 (8 / (I.A.svA + I.A.svB) ^ 2 * P.tς * P.D ^ 2 / (I.A.bsv * P.G) ^ 2) := by
    congr 1
    ring
  exact ⟨by positivity, key.trans (le_of_eq e2)⟩

theorem ub_Lsv : UB I (fun P => (P.solve.Lsv : ℝ)) 0 0 1 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hne : Real.log 2 ≠ 0 := hl2.ne'
  have h1 : I.Eventually fun P => Base P → 1 ≤ (2 : ℝ) ^ P.solve.Lsv :=
    ⟨0, fun _ _ _ _ _ => one_le_pow₀ (by norm_num)⟩
  have hL := ((ub_two_pow_Lsv h).log h1).const_mul (1 / Real.log 2) (div_nonneg zero_le_one hl2.le)
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  exact hL.of_eq (facts_mono hF fun P hP => by
    show (P.solve.Lsv : ℝ) = 1 / Real.log 2 * Real.log ((2 : ℝ) ^ P.solve.Lsv)
    rw [Real.log_pow]
    field_simp)

theorem ub_CLv : UB I (fun P => P.solve.CLv) 0 0 1 := by
  have hA := h.valid.abs
  have hB : UB I (fun _ : Point => I.A.svB) 0 0 1 :=
    (UB.const (I := I) I.A.svB hA.svB_pos.le).weaken (by norm_num) zero_le_one
  have hL := (ub_Lsv h).const_mul (1 + √2) (by positivity)
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  exact (hB.add hL).of_eq (facts_mono hF fun P hP => by
    show P.A.svB + (1 + √2) * ((P.solve.Lsv : ℕ) : ℝ) = I.A.svB + (1 + √2) * ((P.solve.Lsv : ℕ) : ℝ)
    rw [hP.inp])

theorem lb_t0 : LB I (fun P => P.solve.t0) (-5 / 3) 2 (-2 * (I.aw : ℝ) - 13 / 2) := by
  have hA := h.valid.abs
  have hsvA : UB I (fun _ : Point => I.A.svA) 0 0 1 :=
    (UB.const (I := I) I.A.svA hA.svA_pos.le).weaken (by norm_num) zero_le_one
  have hsum : UB I (fun P => I.A.svA + P.solve.CLv) 0 0 1 := hsvA.add (ub_CLv h)
  have hden : UB I (fun P => (I.A.svA + P.solve.CLv) ^ 2) 0 0 2 :=
    (hsum.pow 2).congr (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  have hpos : I.Eventually fun P => Base P → 0 < (I.A.svA + P.solve.CLv) ^ 2 :=
    facts_mono hF fun P hP =>
      pow_pos (add_pos_of_pos_of_nonneg hA.svA_pos (solvep_CLv_nonneg P.solve hP.valid.solve)) 2
  have hX : LB I (fun P => P.solve.tς / (I.A.svA + P.solve.CLv) ^ 2) (-5 / 3) 2 (-2 * (I.aw : ℝ) - 13 / 2) :=
    ((lb_tς h).div hden hpos).congr (by norm_num) (by norm_num) (by ring)
  exact hX.of_eq (facts_mono hF fun P hP => by
    show P.solve.tς / (P.A.svA + P.solve.CLv) ^ 2 = P.solve.tς / (I.A.svA + P.solve.CLv) ^ 2
    rw [hP.inp])

theorem ub_ν : UB I (fun P => P.solve.ν) (7 / 18) 0 0 := by
  have hA := h.valid.abs
  have hq : UB I (fun P => P.τ0 / (I.A.CB * P.h)) (-1 / 9) 0 0 :=
    ((ub_τ0 h).div ((lb_h h).const_mul I.A.CB hA.CB_pos)).congr (by norm_num) (by norm_num) (by norm_num)
  have h1 : UB I (fun P => P.Λ ^ 2) (-1) 0 0 :=
    ((ub_Λ h).pow 2).congr (by norm_num) (by norm_num) (by norm_num)
  have h4 : UB I (fun P => 4 * P.Λ ^ 2) (-1) 0 0 := h1.const_mul 4 (by norm_num)
  have h5 : UB I (fun P => 4 * P.Λ ^ 2) 0 0 0 := h4.weaken (by norm_num) (le_refl 0)
  have h6 : UB I (fun P => 4 * P.Λ ^ 2 + 2) 0 0 0 := h5.add (UB.const (I := I) 2 (by norm_num))
  have h7 : UB I (fun _ : Point => (1 : ℝ)) 1 0 0 :=
    (UB.const (I := I) 1 zero_le_one).weaken (by norm_num) (le_refl 0)
  have h8 : UB I (fun P => (P.n : ℝ) + 1) 1 0 0 := (UB.n (I := I)).add h7
  have hprod : UB I (fun P => (4 * P.Λ ^ 2 + 2) * ((P.n : ℝ) + 1)) (0 + 1) (0 + 0) (0 + 0) :=
    h6.mul h8
  have hsq : UB I (fun P => √((4 * P.Λ ^ 2 + 2) * ((P.n : ℝ) + 1))) (1 / 2) 0 0 :=
    (hprod.sqrt).congr (by norm_num) (by norm_num) (by norm_num)
  have hν : UB I (fun P => P.τ0 / (I.A.CB * P.h) * √((4 * P.Λ ^ 2 + 2) * ((P.n : ℝ) + 1))) (7 / 18) 0 0 :=
    (hq.mul hsq).congr (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  exact hν.of_eq (facts_mono hF fun P hP => by
    show P.τ0 / (P.A.CB * P.h) * √((4 * P.Λ ^ 2 + 2) * ((P.n : ℝ) + 1))
      = P.τ0 / (I.A.CB * P.h) * √((4 * P.Λ ^ 2 + 2) * ((P.n : ℝ) + 1))
    rw [hP.inp])

theorem ub_G2 : UB I (fun P => P.solve.G2) (7 / 18) 0 0 := by
  have hν : UB I (fun P => 2 * √2 * P.solve.ν) (7 / 18) 0 0 := (ub_ν h).const_mul (2 * √2) (by positivity)
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  exact hν.of_eq (facts_mono hF fun P hP => solvep_G2_eq P.solve hP.valid.solve)

theorem ub_N0 : UB I (fun P => (P.solve.N0 : ℝ)) (22 / 9) (-2) (2 * (I.aw : ℝ) + 13 / 2) := by
  have hA := h.valid.abs
  have hsvA : UB I (fun _ : Point => I.A.svA) 0 0 1 :=
    (UB.const (I := I) I.A.svA hA.svA_pos.le).weaken (by norm_num) zero_le_one
  have hsum : UB I (fun P => I.A.svA + P.solve.CLv) 0 0 1 := hsvA.add (ub_CLv h)
  have hden : UB I (fun P => (I.A.svA + P.solve.CLv) ^ 2) 0 0 2 :=
    (hsum.pow 2).congr (by norm_num) (by norm_num) (by norm_num)
  have hX : UB I (fun P => P.solve.G2 ^ 2 * (I.A.svA + P.solve.CLv) ^ 2 / P.solve.tς) (22 / 9) (-2)
      (2 * (I.aw : ℝ) + 13 / 2) :=
    ((((ub_G2 h).pow 2).mul hden).div (lb_tς h)).congr (by norm_num) (by norm_num) (by ring)
  have hN := hX.natCeil (by norm_num) (by norm_num) (by positivity)
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  exact hN.of_eq (facts_mono hF fun P hP => by
    have e : P.solve.N0 = ⌈P.solve.G2 ^ 2 * (P.A.svA + P.solve.CLv) ^ 2 / P.solve.tς⌉₊ := rfl
    show ((P.solve.N0 : ℕ) : ℝ) = ((⌈P.solve.G2 ^ 2 * (I.A.svA + P.solve.CLv) ^ 2 / P.solve.tς⌉₊ : ℕ) : ℝ)
    rw [e, hP.inp])

theorem one_le_N0 : I.Eventually fun P => Base P → 1 ≤ (P.solve.N0 : ℝ) := by
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  have e : P.solve.N0 = ⌈P.solve.G2 ^ 2 * (P.solve.svA + P.solve.CLv) ^ 2 / P.solve.tς⌉₊ := rfl
  show (1 : ℝ) ≤ ((P.solve.N0 : ℕ) : ℝ)
  rw [e]
  exact_mod_cast solvep_N0_one_le P.solve hP.valid.solve

end Bill

end BcoDim.Main
