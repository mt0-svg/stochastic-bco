/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Solve.SolveHyp
public import BcoDim.Solve.HypRadius
public import BcoDim.Stage.BatchUla.Moments

/-!
# The solve's bill per call at the count (the solve in the run, item (e), with the levels lemma)

The solve's bill at an input of the count is `solveBill` at the level of its exact solution's query, the slope
`2 G_b λ'²/κ_f` and the discarded part `‖a - Y‖` (`ecostN_hypSv_le`, SolveHyp.lean). Here the level and the
discarded part are bounded by explicit functions of the parameters:

* at every admissible input (`ecostN_hypSv_adm_le`): the level is at most `levAdm = lo C₁ h + (λ'²/κ_f)(a_max²/2 +
  c_max²/(2ε))` (the bound on the level of the exact resolvent's query, from the radius lemma of the solve, item (c):
  `level_le_of_isMin_solveObj`) and `‖a - Y‖ ≤ d_good` (`norm_sub_le_of_isMin_solveObj`), so the bill is at most
  `cVbOf`;
* at the input of a good stage (HypGood.lean): the level is at most `levGood + λ'²/(κ_f (1 - ρ)) (Z)₊` with the
  stage's sign term `Z` (the levels lemma per stage, `peel_level_le_of_sign`), so the bill is at most
  `cVgOf + cVzOf (Z)₊`.

The constants are those of `solveBill` (the solve proposition, items (e) with (d)) at these levels, the slope and
`d_good`.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count BcoDim.Stage

namespace BcoDim.Solve

section Consts

/-- The level of a good stage's exact solution without its sign term:
`lo C₁ h + λ'²/(κ_f (1 - ρ)) (N_e/λ' + (c_max + N_e/R + b_S G/D)²/(2ε))`, `N_e = 2 b_F G`. -/
@[expose] noncomputable def levGood (C : CountParams) : ℝ :=
  C.lo * (C.C1 * C.h) + C.lam ^ 2 / (C.κf * (1 - C.ρ)) *
    (2 * C.bF * C.G / C.lam + (C.cmax + (2 * C.bF * C.G / C.R + C.bS * C.G / C.D)) ^ 2 / (2 * C.ε))

/-- The level of an admissible input's exact solution (the bound on the level of the exact resolvent's query):
`lo C₁ h + (λ'²/κ_f)(a_max²/2 + c_max²/(2ε))`. -/
@[expose] noncomputable def levAdm (C : CountParams) : ℝ :=
  C.lo * (C.C1 * C.h) + C.lam ^ 2 / C.κf * (C.amax ^ 2 / 2 + C.cmax ^ 2 / (2 * C.ε))

/-- The bound `d_good` of the discarded part (the radius lemma of the solve, item (a)). -/
@[expose] noncomputable def dGood (C : CountParams) : ℝ :=
  √(C.amax ^ 2 + C.cmax ^ 2 / C.ε + 2 * (C.κf / C.lam ^ 2) * (C.lo * (C.C1 * C.h)))

/-- The slope of the solve's bill, `2 G_b λ'²/κ_f`. -/
@[expose] noncomputable def slopeSv (C : CountParams) (Gb : ℝ) : ℝ := 2 * Gb * C.lam ^ 2 / C.κf

/-- The solve's bill at a good stage without the sign term. -/
@[expose] noncomputable def cVgOf (C : CountParams) (V : SolveParams) (Gb : ℝ) : ℝ :=
  solveBill V (2 * Gb * levGood C) (slopeSv C Gb) (dGood C)

/-- The coefficient of the sign term `(Z)₊` in the solve's bill at a good stage,
`N₀ (m_sv + 1 + L_sv/2) 2 G_b λ'²/(κ_f (1 - ρ))`. -/
@[expose] noncomputable def cVzOf (C : CountParams) (V : SolveParams) (Gb : ℝ) : ℝ :=
  V.N0 * (V.msv + 1 + V.Lsv / 2) * (2 * Gb) * (C.lam ^ 2 / (C.κf * (1 - C.ρ)))

/-- The solve's bill at an admissible input. -/
@[expose] noncomputable def cVbOf (C : CountParams) (V : SolveParams) (Gb : ℝ) : ℝ :=
  solveBill V (2 * Gb * levAdm C) (slopeSv C Gb) (dGood C)

end Consts

/-- `solveBill` is monotone in the level and the discarded part, for a nonnegative slope. -/
lemma solveBill_mono {V : SolveParams} (hV : V.Valid) {lev lev' s dn dn' : ℝ} (hs : 0 ≤ s) (hl : lev ≤ lev')
    (hd : dn ≤ dn') : solveBill V lev s dn ≤ solveBill V lev' s dn' := by
  unfold solveBill
  have hρ := hV.ρv_pos.le
  have h1 : (0 : ℝ) ≤ V.N0 * (V.msv + 1 + V.Lsv / 2) := by positivity
  have h2 : (0 : ℝ) ≤ √(V.G2 ^ 2 * V.N0) := Real.sqrt_nonneg _
  have h3 : (0 : ℝ) ≤ 2 * V.msv + 5.42 := by positivity
  have h4 : ((V.msv : ℝ) + 1) * (dn * V.ρv) ≤ (V.msv + 1) * (dn' * V.ρv) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hρ) (by positivity)
  have h5 : (2 * V.msv + 5.42) * dn * √(V.G2 ^ 2 * V.N0) ≤ (2 * V.msv + 5.42) * dn' * √(V.G2 ^ 2 * V.N0) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd h3) h2
  have h6 := mul_le_mul_of_nonneg_left hl h1
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add (by nlinarith [h4] :
    ((V.msv : ℝ) + 1) * (V.ts * V.ρv ^ 2 / 2 + V.G2 ^ 2 / 2 * (1 + Real.log (2 * V.N0)) + dn * V.ρv) ≤
      (V.msv + 1) * (V.ts * V.ρv ^ 2 / 2 + V.G2 ^ 2 / 2 * (1 + Real.log (2 * V.N0)) + dn' * V.ρv)) h5) hs]

/-- `solveBill` is nonnegative at a nonnegative level, slope and discarded part. -/
lemma solveBill_nonneg {V : SolveParams} (hV : V.Valid) {lev s dn : ℝ} (hl : 0 ≤ lev) (hs : 0 ≤ s) (hd : 0 ≤ dn) :
    0 ≤ solveBill V lev s dn := by
  unfold solveBill
  have hρ := hV.ρv_pos.le
  have hlog : 0 ≤ Real.log (2 * (V.N0 : ℝ)) := by
    rcases Nat.eq_zero_or_pos V.N0 with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ V.N0 := by exact_mod_cast h
      exact Real.log_nonneg (by linarith)
  have h1 : 0 ≤ (V.msv + 1 : ℝ) * (V.ts * V.ρv ^ 2 / 2 + V.G2 ^ 2 / 2 * (1 + Real.log (2 * V.N0)) + dn * V.ρv) :=
    mul_nonneg (by positivity) (add_nonneg (add_nonneg (by positivity)
      (mul_nonneg (by positivity) (by linarith))) (mul_nonneg hd hρ))
  have h2 : 0 ≤ (2 * V.msv + 5.42) * dn * √(V.G2 ^ 2 * V.N0) :=
    mul_nonneg (mul_nonneg (by positivity) hd) (Real.sqrt_nonneg _)
  exact add_nonneg (mul_nonneg (by positivity) hl) (mul_nonneg hs (add_nonneg h1 h2))

/-- `solveBill` is affine in the level. -/
lemma solveBill_add_level (V : SolveParams) (lev k z s dn : ℝ) :
    solveBill V (lev + k * z) s dn = solveBill V lev s dn + V.N0 * (V.msv + 1 + V.Lsv / 2) * k * z := by
  unfold solveBill
  ring

/-- From `(κ_f/λ'²) X ≤ A` to `X ≤ (λ'²/κ_f) A`. -/
lemma div_mul_le_of_mul_le {lam κf X A : ℝ} (hlam : 0 < lam) (hκ : 0 < κf) (h : κf / lam ^ 2 * X ≤ A) :
    X ≤ lam ^ 2 / κf * A := by
  have hk' : 0 < lam ^ 2 / κf := div_pos (pow_pos hlam 2) hκ
  calc X = (κf / lam ^ 2 * X) * (lam ^ 2 / κf) := by field_simp
    _ ≤ A * (lam ^ 2 / κf) := mul_le_mul_of_nonneg_right h hk'.le
    _ = lam ^ 2 / κf * A := by ring

section Adm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {m : ℕ}

/-- The solve's bill at an admissible input (the solve in the run, item (e), with the levels lemma), at most
`cVbOf`. -/
theorem ecostN_hypSv_adm_le (C : CountParams) (V : SolveParams) (hV : V.Valid) (h37 : 37 ≤ V.svA ^ 2)
    (hAB : 1 + V.svA ≤ V.svB) (hε : 0 < C.ε) (hlam : 0 < C.lam) (hκ : 0 < C.κf) (hamax : C.amax ≤ V.amax)
    (hρ : C.amax + √(C.amax ^ 2 + C.cmax ^ 2 / C.ε + 2 * (C.κf / C.lam ^ 2) * (C.lo * (C.C1 * C.h))) ≤ V.ρv)
    {φ : E → ℝ} {o : E} {Λ fs : ℝ} (hφ : Measurable φ) (hΛ : 0 ≤ Λ) (hlip : ∀ x y, |φ x - φ y| ≤ Λ * ‖x - y‖)
    (hconv : ConvexOn ℝ Set.univ φ) (hlow : ∀ x, fs ≤ φ x) (hL : smoothed φ (1 / 2) o - fs ≤ C.lo * (C.C1 * C.h))
    (h2 : ∀ r : ℕ, r ≤ m → (C.κf / C.lam) ^ 2 * (3 * Real.exp 1 * Λ ^ 2 + 2) *
      ((Module.finrank ℝ E : ℝ) - r + r / C.ε) ≤ (√2 * V.ν) ^ 2)
    {b : E → ℝ≥0∞} {Gb : ℝ} (hb : Measurable b) (hGb : 0 ≤ Gb) (hbill : ∀ x, b x ≤ ENNReal.ofReal (Gb * (φ x - fs)))
    {N : NoiseSeq} (hN : N ∈ noiseN3) {v : Fin m → E} {a c : E} (hv : OnFam v) (ha : a ∈ (fspan v)ᗮ)
    (haM : ‖a‖ ≤ C.amax) (hc : c ∈ fspan v) (hcM : ‖c‖ ≤ C.cmax) :
    (hypSv C m E V hV h37 hAB).ecostN N φ b (o, v, a, c) ≤ ENNReal.ofReal (cVbOf C V Gb) := by
  have hi : ((o, v, a, c) : HypIn m E) ∈ hypAdm C o := ⟨rfl, hv, ha, haM, hc, hcM⟩
  refine (ecostN_hypSv_le C V hV h37 hAB hε hlam hκ hamax hρ hφ hΛ hlip hconv hlow hL h2 hb hGb hbill hN hi).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hk : 0 < C.κf / C.lam ^ 2 := by positivity
  have hfs : ∀ x, fs ≤ smoothed φ (1 / 2) x := le_smoothed_of_le hΛ hlip hlow _
  have hMc : ConvexOn ℝ Set.univ (smoothed φ (1 / 2)) := convexOn_smoothed hΛ hlip hconv (1 / 2)
  have hMd : Differentiable ℝ (smoothed φ (1 / 2)) := fun x =>
    (hasGradientAt_smoothed hΛ hlip (by norm_num) x).differentiableAt
  have hY := solvePt_isMin hε hk.le hMc hMd hi
  have hq := hyp_query_eq hv o c C.lam C.ε (solvePt C (smoothed φ (1 / 2)) ((o, v, a, c) : HypIn m E))
  have hlev := level_le_of_isMin_solveObj (fspan v) o hε ha hc haM hcM hY
  have hd := norm_sub_le_of_isMin_solveObj (fspan v) o hε hk.le ha hc hfs haM hcM hL hY
  refine solveBill_mono hV (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hGb) (sq_nonneg _)) hκ.le) ?_ hd
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two hGb)
  show smoothed φ (1 / 2) (o + C.lam • C.ε⁻¹ • c + peelA C.lam C.ε v
    (solvePt C (smoothed φ (1 / 2)) ((o, v, a, c) : HypIn m E))) - fs ≤ levAdm C
  rw [hq]
  have hl2 : smoothed φ (1 / 2) (o + C.lam • (C.ε⁻¹ • c +
      (solvePt C (smoothed φ (1 / 2)) ((o, v, a, c) : HypIn m E) -
        (fspan v).starProjection (solvePt C (smoothed φ (1 / 2)) ((o, v, a, c) : HypIn m E))) +
      (√C.ε)⁻¹ • (fspan v).starProjection (solvePt C (smoothed φ (1 / 2)) ((o, v, a, c) : HypIn m E)))) -
      smoothed φ (1 / 2) o ≤ C.lam ^ 2 / C.κf * (C.amax ^ 2 / 2 + C.cmax ^ 2 / (2 * C.ε)) := by
    exact div_mul_le_of_mul_le hlam hκ hlev
  unfold levAdm
  linarith

end Adm

end BcoDim.Solve
