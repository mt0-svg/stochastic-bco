/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Bill.Solve
public import BcoDim.Main.Bill.SolveP
public import BcoDim.Main.Top.BillDef

@[expose] public section

/-!
# The solves' bills

The solve's bill `solveBill V lev s d = N₀ (m_sv + 1 + L_sv/2) lev + s ((m_sv + 1)(t_s ρ_v²/2 + G₂²/2 (1 + log 2N₀)
+ d ρ_v) + (2 m_sv + 5.42) d (G₂² N₀)^{1/2})` at the slope `s = 2λ'²/κ_f` and the discarded part `d = d_good`: its
part off the level is at most `n^{23/9} G^{-1}` up to logarithms (term A at `n^{43/18} G^{-1}`, term B at
`n^{23/9} G^{-1}`), its level part `N₀ (m_sv + 1 + L_sv/2) 2 lev` at most `n^{22/9} G^{-2}` times the level. With
`m_sv ≲ ℓ` (`m_sv = ⌈8 log(4ρ_v²/t₀)⌉ + ⌈8 log(K n⁵)⌉`) and `t_s ρ_v² ≤ G₂²`:

* at a good stage, `G K c_Vg ≲ n^{26/9} ℓ^{12a + 31}` (`a = a_w`);
* the sign term's coefficient, `G c_Vz (2G/γ_a) ≲ n^{49/18} ℓ^{8a + 21}`;
* at an admissible input, `c_Vb ≲ n^{49/18} G^{-1} ℓ^{12a + 26}`;
* the solves' plays, `K · 2 N₀ (m_sv + 2^{L_sv}) ≲ n^{28/9} G^{-2} ℓ^{3a + 23/2}`.
-/

open Real

namespace BcoDim.Main

namespace Bill

variable {I : Inputs} (h : Hyp I)
include h

/-- The vote's size, `m_sv = ⌈8 log(4ρ_v²/t₀)⌉ + ⌈8 log(K n⁵)⌉ ≲ ℓ`. -/
theorem ub_msv : UB I (fun P => (P.solve.msv : ℝ)) 0 0 1 := by
  have hX1 := (((ub_ρv h).pow 2).const_mul 4 (by norm_num)).div (lb_t0 h)
  have hX1p : I.Eventually fun P => Base P → 0 < 4 * P.solve.ρv ^ 2 / P.solve.t0 := by
    obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
    refine ((lb_t0 h).pos.and (facts_mono hF fun P hP => hP.valid.solve.ρv_pos)).mono fun P ⟨h1, h2⟩ hB => ?_
    have := h1 hB
    have := h2 hB
    positivity
  have hX2 := (ub_K h).mul ((UB.n (I := I)).pow 5)
  have hX2p : I.Eventually fun P => Base P → 0 < (P.K : ℝ) * (P.n : ℝ) ^ 5 :=
    (lb_K h).pos.mono fun P h1 hB => by have := h1 hB; have := hB.n_pos; positivity
  refine ((UB.natCeil_log hX1 hX1p 8 (by norm_num)).add (UB.natCeil_log hX2 hX2p 8 (by norm_num))).of_eq
    ⟨0, fun _ _ _ _ _ => Nat.cast_add _ _⟩

/-- `t_s ρ_v² ≤ G₂²`. -/
theorem ub_tsρv : UB I (fun P => (P.solve.ts : ℝ) * P.solve.ρv ^ 2) (7 / 9) 0 0 := by
  refine (((ub_G2 h).pow 2).congr (by norm_num) (by norm_num) (by norm_num)).of_le ?_
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  have hρ := hP.valid.solve.ρv_pos
  have hts := hP.valid.solve.ts_le
  refine ⟨by positivity, ?_⟩
  rw [le_div_iff₀ (by positivity)] at hts
  exact hts

/-- `1 + log(2 N₀) ≲ ℓ`. -/
theorem ub_logN0 : UB I (fun P => 1 + Real.log (2 * P.solve.N0)) 0 0 1 := by
  have hN := ((ub_N0 h).const_mul 2 (by norm_num)).log
    ((one_le_N0 h).mono fun P h1 hB => by have := h1 hB; linarith)
  exact ((UB.const (I := I) 1 zero_le_one).add' hN (a'' := 0) (b'' := 0) (j'' := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))

/-- `(G₂² N₀)^{1/2}`. -/
theorem ub_sqrtG2N0 : UB I (fun P => √(P.solve.G2 ^ 2 * P.solve.N0)) (29 / 18) (-1) (I.aw + 13 / 4) :=
  (((ub_G2 h).pow 2).mul (ub_N0 h)).sqrt.congr (by norm_num) (by norm_num) (by push_cast; ring)

/-- `m_sv + 1 + L_sv/2 ≲ ℓ`. -/
theorem ub_msvL : UB I (fun P => (P.solve.msv : ℝ) + 1 + P.solve.Lsv / 2) 0 0 1 := by
  have h1 := ((ub_msv h).add' (UB.const (I := I) 1 zero_le_one) (a'' := 0) (b'' := 0) (j'' := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  exact (h1.add ((ub_Lsv h).div (LB.const (I := I) 2 (by norm_num)) |>.congr (by norm_num) (by norm_num)
    (by norm_num)))

/-- The slope at the bill's scale one, `2λ'²/κ_f`. -/
theorem ub_slopeSv : UB I (fun P => Solve.slopeSv P.count 1) (29 / 18) (-1) (6 * I.aw + 25 / 2) :=
  ((((ub_lam h).pow 2).div (lb_κf h)).const_mul 2 (by norm_num)).of_eq ⟨0, fun _ _ _ _ _ => by
    unfold Solve.slopeSv; ring⟩ |>.congr (by norm_num) (by norm_num) (by push_cast; ring)

/-- The solve's bill off its level: `s ((m_sv + 1)(t_s ρ_v²/2 + G₂²/2 (1 + log 2N₀) + d ρ_v) + (2 m_sv + 5.42) d
(G₂² N₀)^{1/2})` at `s = 2λ'²/κ_f`, `d = d_good`. -/
theorem ub_solveRest : UB I (fun P => Solve.slopeSv P.count 1 * (((P.solve.msv : ℝ) + 1) *
    ((P.solve.ts : ℝ) * P.solve.ρv ^ 2 / 2 + P.solve.G2 ^ 2 / 2 * (1 + Real.log (2 * P.solve.N0)) +
      Solve.dGood P.count * P.solve.ρv) +
    (2 * (P.solve.msv : ℝ) + 5.42) * Solve.dGood P.count * √(P.solve.G2 ^ 2 * P.solve.N0)))
    (23 / 9) (-1) (12 * I.aw + 23) := by
  have ha : (0 : ℝ) ≤ I.aw := Nat.cast_nonneg _
  have i1 := (ub_tsρv h).div (LB.const (I := I) 2 (by norm_num))
  have i2 := (((ub_G2 h).pow 2).div (LB.const (I := I) 2 (by norm_num))).mul (ub_logN0 h)
  have i3 := ((ub_dGood h).mul (ub_ρv h)).weakenG (b' := 0) (by norm_num)
  have inner := (i1.add' i2 (a'' := 7 / 9) (b'' := 0) (j'' := 6 * I.aw + 19 / 2) (by norm_num) (by norm_num)
    (by linarith) (by norm_num) (by norm_num) (by linarith)).add' i3 (a'' := 7 / 9) (b'' := 0)
    (j'' := 6 * I.aw + 19 / 2) (by norm_num) (by norm_num) (by linarith) (by norm_num) (by norm_num) (by linarith)
  have m1 := (ub_msv h).add' (UB.const (I := I) 1 zero_le_one) (a'' := 0) (b'' := 0) (j'' := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t2 := m1.mul inner
  have m2 := ((ub_msv h).const_mul 2 (by norm_num)).add' (UB.const (I := I) 5.42 (by norm_num)) (a'' := 0)
    (b'' := 0) (j'' := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := (m2.mul (ub_dGood h)).mul (ub_sqrtG2N0 h)
  have t23 := t2.add' t3 (a'' := 17 / 18) (b'' := 0) (j'' := 6 * I.aw + 21 / 2) (by norm_num) (by norm_num)
    (by linarith) (by norm_num) (by norm_num) (by linarith)
  exact ((ub_slopeSv h).mul t23).congr (by norm_num) (by norm_num) (by ring)

/-- The solve's level part, `N₀ (m_sv + 1 + L_sv/2) (2 lev)`. -/
theorem ub_solveLev {lev : Point → ℝ} {al jl : ℝ} (hlev : UB I lev al 1 jl) :
    UB I (fun P => (P.solve.N0 : ℝ) * ((P.solve.msv : ℝ) + 1 + P.solve.Lsv / 2) * (2 * 1 * lev P))
      (22 / 9 + al) (-1) (2 * I.aw + 15 / 2 + jl) :=
  (((ub_N0 h).mul (ub_msvL h)).mul (hlev.const_mul (2 * 1) (by norm_num))).congr (by ring) (by norm_num)
    (by ring)

/-- The solve's bill at a good stage, `G K c_Vg ≲ n^{26/9} ℓ^{12a + 31}`. -/
theorem ub_cVg_row : UB I (fun P => P.G * (P.K * Solve.cVgOf P.count P.solve 1)) (26 / 9) 0
    (12 * I.aw + 31) := by
  have ha : (0 : ℝ) ≤ I.aw := Nat.cast_nonneg _
  have s := (ub_solveLev h (ub_levGood h)).add' (ub_solveRest h) (a'' := 23 / 9) (b'' := -1)
    (j'' := 12 * I.aw + 30) (by norm_num) (by norm_num) (by linarith) (by norm_num) (by norm_num) (by linarith)
  refine ((UB.G.mul ((ub_K h).mul s)).weaken' (a' := 26 / 9) (b' := 0) (j' := 12 * I.aw + 31) (by norm_num)
    (by norm_num) (by linarith)).of_eq ⟨0, fun _ _ _ _ _ => ?_⟩
  unfold Solve.cVgOf Solve.solveBill
  rfl

/-- The solve's bill at an admissible input, `c_Vb ≲ n^{49/18} G^{-1} ℓ^{12a + 26}`. -/
theorem ub_cVb : UB I (fun P => Solve.cVbOf P.count P.solve 1) (49 / 18) (-1) (12 * I.aw + 26) := by
  have ha : (0 : ℝ) ≤ I.aw := Nat.cast_nonneg _
  refine ((ub_solveLev h (ub_levAdm h)).add' (ub_solveRest h) (a'' := 49 / 18) (b'' := -1)
    (j'' := 12 * I.aw + 26) (by norm_num) (by norm_num) (by linarith) (by norm_num) (by norm_num)
    (by linarith)).of_eq ⟨0, fun _ _ _ _ _ => ?_⟩
  unfold Solve.cVbOf Solve.solveBill
  rfl

/-- The sign term's coefficient against `2G/γ_a`, `G c_Vz (2G/γ_a) ≲ n^{49/18} ℓ^{8a + 21}`. -/
theorem ub_cVz_row : UB I (fun P => P.G * (Solve.cVzOf P.count P.solve 1 * (2 * P.count.G / P.count.γa)))
    (49 / 18) 0 (8 * I.aw + 21) := by
  have ha : (0 : ℝ) ≤ I.aw := Nat.cast_nonneg _
  have q := (((ub_N0 h).mul (ub_msvL h)).const_mul (2 * 1) (by norm_num)).mul
    (((ub_lam h).pow 2).div ((lb_κf h).mul (lb_one_sub_ρ h)))
  have g := ((UB.G (I := I)).pow 2).const_mul 4 (by norm_num) |>.div ((lb_R0 h).pow 2)
  refine ((UB.G.mul (q.mul g)).congr (by norm_num) (by norm_num) (by push_cast; ring)).of_eq ?_
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  have hG := hP.base.G_pos
  have hR := hP.pos.R0_pos
  unfold Solve.cVzOf
  show _ = P.G * (2 * 1 * ((P.solve.N0 : ℝ) * ((P.solve.msv : ℝ) + 1 + P.solve.Lsv / 2)) *
    (P.count.lam ^ 2 / (P.count.κf * (1 - P.count.ρ))) * (4 * P.G ^ 2 / P.R0 ^ 2))
  have e : 2 * P.count.G / P.count.γa = 4 * P.G ^ 2 / P.R0 ^ 2 := by
    show 2 * P.G / (P.R0 ^ 2 / (2 * P.G)) = _
    field_simp
    ring
  rw [e]
  ring

/-- The solves' plays over the run, `K · 2 N₀ (m_sv + 2^{L_sv})`. -/
theorem ub_KtopNS : UB I (fun P => (P.K : ℝ) * (topNS P : ℝ)) (28 / 9) (-2) (3 * I.aw + 23 / 2) := by
  have ha : (0 : ℝ) ≤ I.aw := Nat.cast_nonneg _
  have m := (ub_msv h).add' (ub_two_pow_Lsv h) (a'' := 1 / 3) (b'' := 0) (j'' := I.aw + 9 / 2) (by norm_num)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  refine (((ub_K h).mul (((ub_N0 h).const_mul 2 (by norm_num)).mul m)).congr (by norm_num) (by norm_num)
    (by ring)).of_eq ⟨0, fun _ _ _ _ _ => ?_⟩
  unfold topNS
  push_cast
  ring

end Bill

end BcoDim.Main
