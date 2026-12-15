/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Stage.Triple

@[expose] public section

/-!
# The ledger chain of item 4 pathwise (Lemma "Item 4 for random losses")

The three chains of a field stage (`triStepF`) run with six real accumulators (`LState`), from zero:

* `n_bad`, the number of steps where the gap `c = (2h'ν X̄)^{1/2} - (2h'ν)^{1/2}` of the noise scales of `x̃` and `x̂`
  has `c² > c̄²` (`cW`; `c̄² = cb`);
* `a_S`, the cross term `Σ c̃ ⟪Φ', Z⟫` compensated by `(λ c̄²/2) Σ ‖Φ'‖²`, with the truncation `c̃ = c 1{c² ≤ c̄²}`
  (`cT`) and the drift gap `Φ' = F(x̃) - F(x̂)` (`phiG`);
* `a_Q`, the chi-square term `Σ c̃² (‖Z‖² - n)` compensated by `(n/2) Σ c̃²`, `n = dim E`;
* `a_Y`, `Σ ((X̄ - 1)² - 2μ)`;
* `U`, the sum of the squared gaps `‖x̃ - x̂‖²` after every step (`gapSq`);
* `C`, `Σ c̃²`.

Each compensated accumulator gives an exponential supermartingale at every state, and the projection on the three
chains is `triPathF` (`ledPath_fst`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage.N3

open BcoDim BcoDim.Count BcoDim.Stage

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The state of the ledger chain: the three chains and the accumulators `(n_bad, a_S, a_Q, a_Y, U, C)`. -/
abbrev LState (E : Type) := TState E × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

section Defs

variable (P : OctParams) (O : ROracle E) (φ : E → ℝ)

/-- The gap of the noise scales of `x̃` and `x̂`, `c = (2h'ν X̄)^{1/2} - (2h'ν)^{1/2}`, read from the calibration
directions and the blocks. -/
def cW (q : StState E) (W' : Fin P.B0 → E) (β : Fin P.B0 → Fin 4 → O.Θ) : ℝ :=
  √(2 * (P.h / 2) * P.ν * calXW P O φ q W' β) - √(2 * (P.h / 2) * P.ν)

/-- The truncated gap `c̃ = c 1{c² ≤ c̄²}`. -/
def cT (cb : ℝ) (q : StState E) (W' : Fin P.B0 → E) (β : Fin P.B0 → Fin 4 → O.Θ) : ℝ :=
  if cW P O φ q W' β ^ 2 ≤ cb then cW P O φ q W' β else 0

/-- The drift gap `Φ' = F(x̃) - F(x̂)` of a state of the three chains. -/
def phiG (p : TState E) : E := driftExN P φ p.2.1 - driftExN P φ p.2.2

/-- The squared gap of the points of `x̃` and `x̂`. -/
def gapSq (p : TState E) : ℝ := ‖p.2.1.2.1 - p.2.2.2.1‖ ^ 2

/-- The increment of `a_S`: `c̃ ⟪Φ', Z⟫ - (λ c̄²/2) ‖Φ'‖²`. -/
def incS (cb lam : ℝ) (p : TState E) (ζ : CInF E P.B0 O.Θ) : ℝ :=
  cT P O φ cb p.1 ζ.1.2 ζ.2 * ⟪phiG P φ p, Zf P O φ p.1 ζ⟫ - lam * cb / 2 * ‖phiG P φ p‖ ^ 2

/-- The increment of `a_Q`: `c̃² (‖Z‖² - n) - (n/2) c̃²`. -/
def incQ (cb : ℝ) (q : StState E) (ζ : CInF E P.B0 O.Θ) : ℝ :=
  cT P O φ cb q ζ.1.2 ζ.2 ^ 2 * (‖Zf P O φ q ζ‖ ^ 2 - Module.finrank ℝ E) -
    Module.finrank ℝ E / 2 * cT P O φ cb q ζ.1.2 ζ.2 ^ 2

/-- A step of the ledger chain. -/
def ledStep (cb lam mu : ℝ) (x : LState E) (ζ : CInF E P.B0 O.Θ) : LState E :=
  (triStepF P O φ x.1 ζ,
    x.2.1 + (if cb < cW P O φ x.1.1 ζ.1.2 ζ.2 ^ 2 then 1 else 0),
    x.2.2.1 + incS P O φ cb lam x.1 ζ,
    x.2.2.2.1 + incQ P O φ cb x.1.1 ζ,
    x.2.2.2.2.1 + ((calX P O φ x.1.1 ζ - 1) ^ 2 - 2 * mu),
    x.2.2.2.2.2.1 + gapSq (triStepF P O φ x.1 ζ),
    x.2.2.2.2.2.2 + cT P O φ cb x.1.1 ζ.1.2 ζ.2 ^ 2)

/-- The start of the ledger chain: the three chains at `(y, 0, 0, 0)`, the accumulators at `0`. -/
def ledInit (y : E) : LState E := ((stageInit y, stageInit y, stageInit y), 0, 0, 0, 0, 0, 0)

/-- The path of the ledger chain over the `nstepsN P` steps of the stage. -/
def ledPath (cb lam mu : ℝ) (y : E) (ω : Fin (nstepsN P) → CInF E P.B0 O.Θ) : LState E :=
  pathMap (ledStep P O φ cb lam mu) (nstepsN P) (ledInit y) ω

end Defs

variable {P : OctParams} {O : ROracle E} {φ : E → ℝ}

omit [BorelSpace E] in
/-- The ledger chain carries the three chains. -/
theorem ledPath_fst (cb lam mu : ℝ) (y : E) (ω : Fin (nstepsN P) → CInF E P.B0 O.Θ) :
    (ledPath P O φ cb lam mu y ω).1 = triPathF P O φ y ω :=
  pathMap_semiconj (ledStep P O φ cb lam mu) (triStepF P O φ) Prod.fst (fun _ _ => rfl) (nstepsN P) _ ω

omit [BorelSpace E] in
/-- `c² = 2h'ν (X̄^{1/2} - 1)² ≤ 2h'ν (X̄ - 1)²`. -/
theorem cW_sq_le {q : StState E} {W' : Fin P.B0 → E} {β : Fin P.B0 → Fin 4 → O.Θ}
    (hh : 0 ≤ 2 * (P.h / 2) * P.ν) (hX : 0 ≤ calXW P O φ q W' β) :
    cW P O φ q W' β ^ 2 ≤ 2 * (P.h / 2) * P.ν * (calXW P O φ q W' β - 1) ^ 2 := by
  unfold cW
  set a := 2 * (P.h / 2) * P.ν
  set X := calXW P O φ q W' β
  set s := √X with hs_def
  have hs : 0 ≤ s := Real.sqrt_nonneg X
  have h : s * s = X := Real.mul_self_sqrt hX
  have e1 : √(a * X) - √a = √a * (s - 1) := by rw [Real.sqrt_mul hh, ← hs_def]; ring
  have e2 : (X - 1) ^ 2 = (s - 1) ^ 2 + (s - 1) ^ 2 * (s * (s + 2)) := by
    linear_combination (X + s * s - 2) * h.symm
  rw [e1, mul_pow, Real.sq_sqrt hh, e2]
  have : 0 ≤ (s - 1) ^ 2 * (s * (s + 2)) := mul_nonneg (sq_nonneg _) (mul_nonneg hs (by linarith))
  exact mul_le_mul_of_nonneg_left (by linarith) hh

omit [BorelSpace E] in
theorem cT_sq_le {cb : ℝ} (hcb : 0 ≤ cb) (q : StState E) (W' : Fin P.B0 → E) (β : Fin P.B0 → Fin 4 → O.Θ) :
    cT P O φ cb q W' β ^ 2 ≤ cb := by
  unfold cT
  split_ifs with h
  · exact h
  · simpa using hcb

omit [BorelSpace E] in
theorem cT_sq_le_cW (cb : ℝ) (q : StState E) (W' : Fin P.B0 → E) (β : Fin P.B0 → Fin 4 → O.Θ) :
    cT P O φ cb q W' β ^ 2 ≤ cW P O φ q W' β ^ 2 := by
  unfold cT
  split_ifs
  · exact le_rfl
  · simpa using sq_nonneg (cW P O φ q W' β)

omit [BorelSpace E] in
theorem cT_eq_of_le {cb : ℝ} {q : StState E} {W' : Fin P.B0 → E} {β : Fin P.B0 → Fin 4 → O.Θ}
    (h : cW P O φ q W' β ^ 2 ≤ cb) : cT P O φ cb q W' β = cW P O φ q W' β := by
  simp only [cT, h, ↓reduceIte]

theorem measurable_calXW (hφ : Measurable φ) :
    Measurable fun p : StState E × ((Fin P.B0 → E) × (Fin P.B0 → Fin 4 → O.Θ)) =>
      calXW P O φ p.1 p.2.1 p.2.2 := by
  have h : Measurable fun p : StState E × ((Fin P.B0 → E) × (Fin P.B0 → Fin 4 → O.Θ)) =>
      ((p.1, (((0 : Fin (P.B0 + 1) → E), p.2.1), p.2.2)) : StState E × CInF E P.B0 O.Θ) :=
    measurable_fst.prodMk ((measurable_const.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  have h2 := (measurable_calX (P := P) (O := O) hφ).comp h
  exact h2

theorem measurable_cW (hφ : Measurable φ) :
    Measurable fun p : StState E × ((Fin P.B0 → E) × (Fin P.B0 → Fin 4 → O.Θ)) =>
      cW P O φ p.1 p.2.1 p.2.2 := by
  have h := measurable_calXW (P := P) (O := O) hφ
  have h2 : Measurable fun p : StState E × ((Fin P.B0 → E) × (Fin P.B0 → Fin 4 → O.Θ)) =>
      √(2 * (P.h / 2) * P.ν * calXW P O φ p.1 p.2.1 p.2.2) - √(2 * (P.h / 2) * P.ν) :=
    (Real.continuous_sqrt.measurable.comp (h.const_mul _)).sub_const _
  exact h2

theorem measurable_cT (hφ : Measurable φ) (cb : ℝ) :
    Measurable fun p : StState E × ((Fin P.B0 → E) × (Fin P.B0 → Fin 4 → O.Θ)) =>
      cT P O φ cb p.1 p.2.1 p.2.2 := by
  have h := measurable_cW (P := P) (O := O) hφ
  have hs : MeasurableSet {p : StState E × ((Fin P.B0 → E) × (Fin P.B0 → Fin 4 → O.Θ)) |
      cW P O φ p.1 p.2.1 p.2.2 ^ 2 ≤ cb} := measurableSet_le (h.pow_const 2) measurable_const
  exact Measurable.ite hs h measurable_const

/-- The calibration gap read on a state of the ledger chain and an input. -/
theorem measurable_cW_led (hφ : Measurable φ) :
    Measurable fun p : LState E × CInF E P.B0 O.Θ => cW P O φ p.1.1.1 p.2.1.2 p.2.2 := by
  have h : Measurable fun p : LState E × CInF E P.B0 O.Θ => (p.1.1.1, (p.2.1.2, p.2.2)) :=
    (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  have h2 := (measurable_cW (P := P) (O := O) hφ).comp h
  exact h2

theorem measurable_cT_led (hφ : Measurable φ) (cb : ℝ) :
    Measurable fun p : LState E × CInF E P.B0 O.Θ => cT P O φ cb p.1.1.1 p.2.1.2 p.2.2 := by
  have h : Measurable fun p : LState E × CInF E P.B0 O.Θ => (p.1.1.1, (p.2.1.2, p.2.2)) :=
    (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  have h2 := (measurable_cT (P := P) (O := O) hφ cb).comp h
  exact h2

theorem measurable_phiG {L : ℝ} (hS : StepHyp P φ L) : Measurable (phiG (E := E) P φ) := by
  have hg := continuous_steinGrad_of_stepHyp P φ hS
  have hd := measurable_driftExN P φ hg
  exact (hd.comp (measurable_fst.comp measurable_snd)).sub (hd.comp (measurable_snd.comp measurable_snd))

theorem measurable_gapSq : Measurable (gapSq (E := E)) := by
  have h1 : Measurable fun p : TState E => p.2.1.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
  have h2 : Measurable fun p : TState E => p.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  exact ((h1.sub h2).norm).pow_const 2

theorem measurable_ledStep (hφ : Measurable φ) {L : ℝ} (hS : StepHyp P φ L) (cb lam mu : ℝ) :
    Measurable fun p : LState E × CInF E P.B0 O.Θ => ledStep P O φ cb lam mu p.1 p.2 := by
  have hT : Measurable fun p : LState E × CInF E P.B0 O.Θ => triStepF P O φ p.1.1 p.2 := by
    have h : Measurable fun p : LState E × CInF E P.B0 O.Θ => (p.1.1, p.2) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have h2 := (measurable_triStepF (P := P) (O := O) hφ hS).comp h
    exact h2
  have hc := measurable_cW_led (P := P) (O := O) hφ
  have hct := measurable_cT_led (P := P) (O := O) hφ cb
  have hZ : Measurable fun p : LState E × CInF E P.B0 O.Θ => Zf P O φ p.1.1.1 p.2 := by
    have h : Measurable fun p : LState E × CInF E P.B0 O.Θ => (p.1.1.1, p.2) :=
      (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd
    have h2 := (measurable_Zf (P := P) (O := O) hφ).comp h
    exact h2
  have hX : Measurable fun p : LState E × CInF E P.B0 O.Θ => calX P O φ p.1.1.1 p.2 := by
    have h : Measurable fun p : LState E × CInF E P.B0 O.Θ => (p.1.1.1, p.2) :=
      (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd
    have h2 := (measurable_calX (P := P) (O := O) hφ).comp h
    exact h2
  have hΦ : Measurable fun p : LState E × CInF E P.B0 O.Θ => phiG P φ p.1.1 :=
    (measurable_phiG hS).comp (measurable_fst.comp measurable_fst)
  have ha : Measurable fun p : LState E × CInF E P.B0 O.Θ => p.1.2 := measurable_snd.comp measurable_fst
  have hbad : Measurable fun p : LState E × CInF E P.B0 O.Θ =>
      (if cb < cW P O φ p.1.1.1 p.2.1.2 p.2.2 ^ 2 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const (hc.pow_const 2)) measurable_const measurable_const
  have hS' : Measurable fun p : LState E × CInF E P.B0 O.Θ => incS P O φ cb lam p.1.1 p.2 := by
    unfold incS
    exact (hct.mul (hΦ.inner hZ)).sub (((hΦ.norm).pow_const 2).const_mul _)
  have hQ : Measurable fun p : LState E × CInF E P.B0 O.Θ => incQ P O φ cb p.1.1.1 p.2 := by
    unfold incQ
    exact ((hct.pow_const 2).mul ((hZ.norm.pow_const 2).sub_const _)).sub ((hct.pow_const 2).const_mul _)
  have hG : Measurable fun p : LState E × CInF E P.B0 O.Θ => gapSq (triStepF P O φ p.1.1 p.2) :=
    measurable_gapSq.comp hT
  unfold ledStep
  exact hT.prodMk (((measurable_fst.comp ha).add hbad).prodMk
    (((measurable_fst.comp (measurable_snd.comp ha)).add hS').prodMk
    (((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp ha))).add hQ).prodMk
    (((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp ha)))).add
      (((hX.sub_const 1).pow_const 2).sub_const _)).prodMk
    (((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp ha))))).add hG).prodMk
    ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp ha))))).add (hct.pow_const 2)))))))

end

end BcoDim.Stage.N3
