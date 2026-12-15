/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.BridgeStage
public import BcoDim.Field.PRun.Spec.Run
public import BcoDim.Field.Stage.Spec
public import BcoDim.Lib.Bandit.Field.Calculus

@[expose] public section

/-!
# Bridge a against a random oracle: the count's stage hypotheses from the field stage

The field form of the bridges of BcoDim/PMain/BridgeStage.lean (the frame energy `JS`, its gradient `gJS` and the
good event's transfer `stageGood_of_at` are reused). The stage read in scaled coordinates `stagePS R St` has the image
law of the stage at `R y` (`olawF_stagePS_apply`) and its bill (`ecostF_stagePS`); so the field stage's `good` and
`cost` (`StageSpecAtF`) give the count's `StageHypPSF` and `StageBillPSF` against every oracle of the stage's class
`StageOracleF` (`stageHypPSF_of_at`, `stageBillPSF_of_at`), with the field failure `p^F_st ≤ p_st` of the count.
-/

open MeasureTheory
open scoped RealInnerProductSpace ENNReal Pointwise

namespace BcoDim.PMain

open BcoDim.Lib.Bandit BcoDim.Count BcoDim.Stage BcoDim.PRun

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

omit [FiniteDimensional ℝ E] in
/-- The stage read in scaled coordinates has the image law of the stage at `R y` by `x̄ ↦ x̄/R`, on every set. -/
theorem olawF_stagePS_apply [Inhabited E] {R : ℝ} (hR : R ≠ 0) (St : Machine E E E) (O : ROracle E)
    (y : E) (T : Set E) :
    (stagePS R St).olawF O y T = St.olawF O (R • y) ((fun x : E => R⁻¹ • x) ⁻¹' T) := by
  have hne : (R⁻¹ : ℝ) ≠ 0 := inv_ne_zero hR
  let e : E ≃ᵐ E := (Homeomorph.smulOfNeZero R⁻¹ hne).toMeasurableEquiv
  have he : (e : E → E) = fun x : E => R⁻¹ • x := rfl
  have hmap : (stagePS R St).olawF O y = (St.olawF O (R • y)).map e := by
    ext A hA
    rw [stagePS, Machine.olawF_andThen_pure _ (measurable_const_smul R⁻¹) y hA, Machine.olawF_comap,
      Measure.map_apply e.measurable hA, he]
  rw [hmap, e.map_apply, he]

omit [FiniteDimensional ℝ E] in
/-- The stage read in scaled coordinates bills as the stage at `R y`. -/
theorem ecostF_stagePS [Inhabited E] (R : ℝ) (St : Machine E E E) (O : ROracle E) {b : E → ℝ≥0∞}
    (hb : Measurable b) (y : E) :
    (stagePS R St).ecostF O b y = St.ecostF O b (R • y) := by
  rw [stagePS, Machine.ecostF_andThen_pure hb, Machine.ecostF_comap]

/-- **Bridge a, the good event, against a random oracle**: the count's `StageHypPSF` from the field stage at the
centre level `Λ = C_J K²`. -/
theorem stageHypPSF_of_at [Inhabited E] (S : StageParams) (hR : S.Regime') (C : PRun.PSParams) {φ : E → ℝ}
    {ψs : ℝ} {Sset : Set E} {St : Machine E E E} (hSt : StageSpecAtF S φ ψs (S.R • Sset) St) {O : ROracle E}
    (hO : StageOracleF O φ (5 / 2 * S.CL / √(S.n : ℝ))) (hK : 0 < C.K) (hKR : C.K * S.R ≤ 2 * S.D)
    (hbF : S.bFAt (C.CJ * C.K ^ 2) ≤ C.bSF) (hbU : S.bSAt (C.CJ * C.K ^ 2) ≤ C.bU)
    (heN : S.R * S.eNormAt (C.CJ * C.K ^ 2) ≤ S.G) (hpst : S.pstF ≤ C.pst) :
    StageHypPSF C O (JS S φ ψs) (gJS S φ) Sset (stagePS S.R St) := by
  intro y s hy _
  have hRp : 0 < S.R := hR.pos_R
  have hG : 0 < S.G := hR.pos_G
  set Λ := C.CJ * C.K ^ 2
  set V := Submodule.span ℝ {s}
  have hV : Module.finrank ℝ V ≤ S.dS := ((finrank_span_le_card ({s} : Set E)).trans (by simp)).trans hR.dS_pos
  have hlev : freeEnergy (smoothed φ S.s) S.ν S.γ (S.R • y) - ψs ≤ Λ * S.G := by
    have h : JS S φ ψs y ≤ Λ := hy
    unfold JS at h
    rwa [div_le_iff₀ hG] at h
  rw [olawF_stagePS_apply hRp.ne' St O y]
  refine (measure_mono fun xbar hx => ?_).trans ((hSt.good O hO Λ (S.R • y) V hV hlev).trans
    (ENNReal.ofReal_le_ofReal hpst))
  intro hgood
  exact hx (stageGood_of_at S hR.toRegimeCore C Λ Sset φ y s xbar hK hKR hbF hbU heN hgood)

/-- **Bridge a, the bill, against a random oracle**: the count's `StageBillPSF` from the field stage's `cost` at
`w = m(R y)`, with the bound on `f̂(c + m(c))` and the mean bound of Lemma 4.2 of the paper. -/
theorem stageBillPSF_of_at [Inhabited E] (S : StageParams) (hR : RegimeCore S.toOctParams) (C : PRun.PSParams)
    {φ : E → ℝ} (hφ : Measurable φ) {ψs : ℝ} {Kout : Set E} {St : Machine E E E}
    (hSt : StageSpecAtF S φ ψs Kout St) {O : ROracle E} (hO : StageOracleF O φ (5 / 2 * S.CL / √(S.n : ℝ)))
    (hS : SmoothPhiAt S.toOctParams (smoothed φ S.s) ψs)
    (hB0 : (stagePlaysN S.toOctParams : ℝ) * (29 / 60 * S.G / S.C0) ≤ C.B0)
    (hB1 : (stagePlaysN S.toOctParams : ℝ) * (11 / 5 * S.G) ≤ C.B1) :
    StageBillPSF C O (octBill φ ψs) (JS S φ ψs) (stagePS S.R St) := by
  intro y _
  have hRp : 0 < S.R := hR.pos_R
  have hG : 0 < S.G := hR.pos_G
  have hC0 : 0 < S.C0 := by linarith [hR.C0_ge.2]
  have hb : Measurable (octBill φ ψs) := ENNReal.measurable_ofReal.comp (hφ.sub_const _)
  rw [ecostF_stagePS S.R St O hb y]
  set c := S.R • y
  set m := gibbsMean (smoothed φ S.s) S.ν S.γ c
  set x := freeEnergy (smoothed φ S.s) S.ν S.γ c - ψs with hx
  have hx0 : 0 ≤ x := sub_nonneg.2 (hS.lower c)
  have hJ : x = S.G * JS S φ ψs y := by
    unfold JS
    field_simp
    exact hx
  have hγ : S.γ = S.R ^ 2 / S.G := rfl
  have hγp : 0 < S.γ := by rw [hγ]; positivity
  have h1 : smoothed φ S.s (c + m) - ψs ≤ x := by rw [hx]; linarith [hS.mean_le c]
  have h2 : 3 / 10 * ‖m‖ ^ 2 / S.γ ≤ 3 / 20 * S.G / S.C0 + 6 / 5 * x := by
    have hm := hS.mean_sq c
    rw [div_le_iff₀ hγp]
    have e : (3 / 20 * S.G / S.C0 + 6 / 5 * x) * S.γ = 3 / 10 * (S.R ^ 2 / (2 * S.C0) + 4 * S.γ * x) := by
      rw [hγ]
      field_simp
      ring
    rw [e]
    have : ‖m‖ ^ 2 ≤ S.R ^ 2 / (2 * S.C0) + 4 * S.γ * x := hm
    linarith
  have hJ0 : 0 ≤ JS S φ ψs y := div_nonneg hx0 hG.le
  have hpl : (0 : ℝ) ≤ stagePlaysN S.toOctParams := Nat.cast_nonneg _
  refine (hSt.cost O hO c m).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hpl]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : smoothed φ S.s (c + m) - ψs + 3 / 10 * ‖m‖ ^ 2 / S.γ + S.G / (3 * S.C0) ≤
      11 / 5 * S.G * JS S φ ψs y + 29 / 60 * S.G / S.C0 := by
    have e : S.G / (3 * S.C0) = 1 / 3 * S.G / S.C0 := by field_simp
    rw [e]
    have h4 : 11 / 5 * S.G * JS S φ ψs y = 11 / 5 * x := by rw [hJ]; ring
    rw [h4]
    have e2 : 3 / 20 * S.G / S.C0 + 1 / 3 * S.G / S.C0 = 29 / 60 * S.G / S.C0 := by field_simp; ring
    linarith
  calc (stagePlaysN S.toOctParams : ℝ) *
        (smoothed φ S.s (c + m) - ψs + 3 / 10 * ‖m‖ ^ 2 / S.γ + S.G / (3 * S.C0))
      ≤ (stagePlaysN S.toOctParams : ℝ) * (11 / 5 * S.G * JS S φ ψs y + 29 / 60 * S.G / S.C0) := by gcongr
    _ = (stagePlaysN S.toOctParams : ℝ) * (29 / 60 * S.G / S.C0) +
          (stagePlaysN S.toOctParams : ℝ) * (11 / 5 * S.G) * JS S φ ψs y := by ring
    _ ≤ C.B0 + C.B1 * JS S φ ψs y := by gcongr

end

end BcoDim.PMain
