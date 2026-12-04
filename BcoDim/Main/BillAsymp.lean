/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Spec.Bill
public import BcoDim.Main.Bill.Absorb
public import BcoDim.Main.Bill.Anchor
public import BcoDim.Main.Bill.Origin
public import BcoDim.Main.Bill.Tilt
public import BcoDim.Main.Bill.Stage
public import BcoDim.Main.Bill.SolveRow
public import BcoDim.Main.Bill.Fail

@[expose] public section

/-!
# The bill of the octave against `n^{26/9} log^s(2n/G)`

The price `G · 20 (topBill + 200000 m/G)` is at most `20` times the sum of the rows of the bill in the price currency
plus the exit's `4·10⁶ m` (`price_le`; the sign term's coefficient is taken at `c_Z^B + c_sign ≤ E_max ≤ 2`, the
budget of the count). Each row is at most `C n^{26/9} ℓ^{14 a_w + 31}` at every large `n`, uniformly in `G` in the
range: the first link (`n^{26/9}`), the plays after the first link and after the origin weighted by their failures
(`n^{2/3}`, `n^{10/9}`), the origin (`n^{26/9}`), the tilts (`n^{43/18}`), the stages at a good centre (`n^{26/9}`),
the solves at a good stage (`n^{26/9}`) and their sign term (`n^{49/18}`), the stages and solves within reach weighted
by the run's failure (`n^{26/9}`), the final stage within reach weighted by it (`n^{23/9}`), the final stage
(`n^{23/9}`) and the exit (`ℓ`). With `ℓ = log(n/G) ≤ log(2n/G)` and `log(2n/G) ≥ log 2` this is `billAsymp`.
-/

open Real

namespace BcoDim.Main

namespace Bill

variable {I : Inputs} (h : Hyp I)
include h

/-- The plays of the run of the count, `topNR = K (2 J_t N_t + T_st + topNS)`. -/
theorem ub_topNR : UB I (fun P => (topNR P : ℝ)) (28 / 9) (-2) (3 * I.aw + 23 / 2) := by
  have ha : (0 : ℝ) ≤ I.aw := Nat.cast_nonneg _
  have t1 := ub_tiltPlays h
  have t2 := (ub_K h).mul (ub_stagePlays h)
  have t3 := ub_KtopNS h
  refine ((t1.add' t2 (a'' := 28 / 9) (b'' := -2) (j'' := 3 * I.aw + 23 / 2) (by norm_num) (by norm_num)
    (by linarith) (by norm_num) (by norm_num) (by linarith)).add t3).of_eq ⟨0, fun _ _ _ _ _ => ?_⟩
  unfold topNR
  push_cast
  ring

/-- The plays after the first link, weighted by its failure, in the price currency. -/
theorem ub_row2 : UB I (fun P => P.G * (((topNO P + (topNR P + topNF P) : ℕ) : ℝ) * 2 * topP1 P)) (2 / 3) 0
    (3 * I.aw + 23 / 2) := by
  have ha : (0 : ℝ) ≤ I.aw := Nat.cast_nonneg _
  have N := ((ub_topNO h).add' (ub_topNR h) (a'' := 28 / 9) (b'' := -2) (j'' := 3 * I.aw + 23 / 2) (by norm_num)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num)).add' (ub_topNF h) (a'' := 28 / 9)
    (b'' := -2) (j'' := 3 * I.aw + 23 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith)
  refine ((UB.G.mul ((N.const_mul 2 (by norm_num)).mul (ub_topP1 h))).weakenG (b' := 0) (by norm_num) |>.congr
    (by norm_num) (by norm_num) (by ring)).of_eq ⟨0, fun _ _ _ _ _ => ?_⟩
  push_cast
  ring

/-- The plays after the origin, weighted by its failure `δ_o = G/n²`, in the price currency. -/
theorem ub_row4 : UB I (fun P => P.G * (((topNR P + topNF P : ℕ) : ℝ) * 2 * P.δo)) (10 / 9) 0
    (3 * I.aw + 23 / 2) := by
  have ha : (0 : ℝ) ≤ I.aw := Nat.cast_nonneg _
  have N := (ub_topNR h).add' (ub_topNF h) (a'' := 28 / 9) (b'' := -2) (j'' := 3 * I.aw + 23 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)
  refine ((UB.G.mul ((N.const_mul 2 (by norm_num)).mul (ub_δo (I := I)))).congr (by norm_num) (by norm_num)
    (by ring)).of_eq ⟨0, fun _ _ _ _ _ => ?_⟩
  push_cast
  ring

/-- The stages and solves within reach, weighted by the run's failure, in the price currency. -/
theorem ub_row5e : UB I (fun P => P.G * (P.K * (runCB P + Solve.cVbOf P.count P.solve 1) * runFail P)) (26 / 9) 0
    (14 * I.aw + 53 / 2) := by
  have ha : (0 : ℝ) ≤ I.aw := Nat.cast_nonneg _
  have s := (ub_runCB h).add' (ub_cVb h) (a'' := 29 / 9) (b'' := -1) (j'' := 12 * I.aw + 26) (by norm_num)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  exact ((UB.G.mul (((ub_K h).mul s).mul (ub_runFail h))).congr (by norm_num) (by norm_num) (by ring))

/-- The final stage within reach, weighted by the run's failure, in the price currency. -/
theorem ub_row6 : UB I (fun P => P.G * (topBFfar P * runFail P)) (23 / 9) 0 (4 * I.aw + 5) :=
  (UB.G.mul ((ub_topBFfar h).mul (ub_runFail h))).congr (by norm_num) (by norm_num) (by ring)

omit h in
/-- The exit's comparisons, `4·10⁶ m`. -/
theorem ub_row8 : UB I (fun P => 4000000 * (Exit.exitM P.G : ℝ)) 0 0 1 :=
  (ub_exitM (I := I)).const_mul 4000000 (by norm_num)

/-- The rows of the bill in the price currency. -/
noncomputable def rows (P : Point) : ℝ :=
  20 * (P.G * topBL P + P.G * (((topNO P + (topNR P + topNF P) : ℕ) : ℝ) * 2 * topP1 P) + P.G * topBO P +
    P.G * (((topNR P + topNF P : ℕ) : ℝ) * 2 * P.δo) + P.G * (P.K * runCT P) + P.G * (P.K * runCG P) +
    P.G * (P.K * Solve.cVgOf P.count P.solve 1) +
    P.G * (Solve.cVzOf P.count P.solve 1 * (2 * P.count.G / P.count.γa)) +
    P.G * (P.K * (runCB P + Solve.cVbOf P.count P.solve 1) * runFail P) + P.G * (topBFfar P * runFail P) +
    P.G * topBF P) + 4000000 * (Exit.exitM P.G : ℝ)

omit h in
/-- The price is at most the rows: the sign term's coefficient at `c_Z^B + c_sign ≤ E_max ≤ 2`. -/
theorem price_le_rows {P : Point} (hB : Base P) (hV : P.Valid) :
    P.G * (20 * (topBill P + 200000 * Exit.exitM P.G / P.G)) ≤ rows P := by
  have hG := hB.G_pos
  have hcz : P.count.cZB + P.count.csign ≤ 2 := by
    have hb := hV.count.budget
    have he := hV.count.Emax_le
    unfold CountParams.cZB
    unfold CountParams.Bpi at hb
    linarith
  have hκ := hV.peel.Ap_pos
  have hρ := hV.peel.ρ_le
  have hz : 0 ≤ Solve.cVzOf P.count P.solve 1 := by
    unfold Solve.cVzOf
    have h1 : 0 < P.count.κf := hV.bridge.κf_pos
    have h2 : (0 : ℝ) < 1 - P.count.ρ := by
      have : P.count.ρ ≤ 1 / 2 := hρ
      linarith
    positivity
  have hγ : 0 ≤ P.count.G / P.count.γa := by
    have hR := hV.peel.R0_pos
    show 0 ≤ P.G / (P.R0 ^ 2 / (2 * P.G))
    positivity
  have key : Solve.cVzOf P.count P.solve 1 * ((P.count.cZB + P.count.csign) * P.count.G / P.count.γa) ≤
      Solve.cVzOf P.count P.solve 1 * (2 * P.count.G / P.count.γa) := by
    apply mul_le_mul_of_nonneg_left _ hz
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hcz hγ
  have e : P.G * (20 * (topBill P + 200000 * Exit.exitM P.G / P.G)) =
      20 * (P.G * topBill P) + 4000000 * (Exit.exitM P.G : ℝ) := by
    field_simp
    ring
  rw [e]
  unfold rows topBill runBill
  have hK : (P.count.K : ℝ) = P.K := rfl
  rw [hK]
  nlinarith [mul_le_mul_of_nonneg_left key hG.le]

/-- The rows are at most `C n^{26/9} ℓ^{14 a_w + 31}` at every large `n`, uniformly in `G` in the range. -/
theorem ub_rows : UB I rows (26 / 9) 0 (14 * I.aw + 31) := by
  have ha : (0 : ℝ) ≤ I.aw := Nat.cast_nonneg _
  have w : ∀ {X : Point → ℝ} {a j : ℝ}, UB I X a 0 j → a ≤ 26 / 9 → j ≤ 14 * I.aw + 31 →
      UB I X (26 / 9) 0 (14 * I.aw + 31) := fun hX ha hj => hX.weaken ha hj
  have s := w (ub_topBL_row h) (by norm_num) (by linarith)
    |>.add (w (ub_row2 h) (by norm_num) (by linarith))
    |>.add (w (ub_topBO h) (by norm_num) (by linarith))
    |>.add (w (ub_row4 h) (by norm_num) (by linarith))
    |>.add (w (ub_runCT_row h) (by norm_num) (by linarith))
    |>.add (w (ub_runCG_row h) (by norm_num) (by linarith))
    |>.add (w (ub_cVg_row h) (by norm_num) (by linarith))
    |>.add (w (ub_cVz_row h) (by norm_num) (by linarith))
    |>.add (w (ub_row5e h) (by norm_num) (by linarith))
    |>.add (w (ub_row6 h) (by norm_num) (by linarith))
    |>.add (w (ub_topBF_row h) (by norm_num) (by linarith))
  exact ((s.const_mul 20 (by norm_num)).add (w (ub_row8 (I := I)) (by norm_num) (by linarith))).of_eq
    ⟨0, fun _ _ _ _ _ => rfl⟩

end Bill

open Bill in
/-- **The bill of the octave against `n^{26/9} log^s(2n/G)`**: at the inputs of the theorem, the price
`G · 20 (topBill + 200000 m/G)` is at most `C_S n^{26/9} log^s(2n/G)` at every large `n`, uniformly in `G` in the
range, with `s = 14 a_w + 31`. -/
theorem billAsymp : BillAsympSpec := by
  intro k C a hk hChor hC
  have h := hyp_inputs18 (a := a) hk hChor hC
  set I := inputs18 k C a with hI
  obtain ⟨Cb, hCb⟩ := ub_rows h
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  set s : ℕ := 14 * I.aw + 31 with hs
  refine ⟨max Cb 0 / log 2 ^ s, s, (hCb.and hF).mono fun P ⟨h1, hP⟩ => ?_⟩
  have hB := hP.base
  obtain ⟨-, h2⟩ := h1 hB
  have hle := price_le_rows hB hP.valid
  have hm : mono P (26 / 9) 0 (14 * I.aw + 31) = (P.n : ℝ) ^ (26 / 9 : ℝ) * log (P.n / P.G) ^ s := by
    unfold mono
    rw [rpow_zero, mul_one, show ((14 * I.aw + 31 : ℝ)) = ((s : ℕ) : ℝ) by rw [hs]; push_cast; ring,
      rpow_natCast]
    rfl
  rw [hm] at h2
  have hn := hB.n_pos
  have hX : P.G * (20 * (topBill P + 200000 * Exit.exitM P.G / P.G)) ≤
      max Cb 0 * (P.n : ℝ) ^ (26 / 9 : ℝ) * log (P.n / P.G) ^ s := by
    refine hle.trans (h2.trans ?_)
    have hl : 0 ≤ log (P.n / P.G) := by
      have := hB.ell_ge
      have e : P.ell = log (P.n / P.G) := rfl
      linarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
  exact row_le_of_top hB.n_ge hB.G_pos hB.G_le_one (le_max_right _ _) le_rfl hX

end BcoDim.Main
