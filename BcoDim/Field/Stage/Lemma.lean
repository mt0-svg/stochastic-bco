/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Stage.Item4
public import BcoDim.Field.Stage.Item4Rhs
public import BcoDim.Field.Stage.Good

@[expose] public section

/-!
# The field stage lemma (Lemma "The sampler for random losses")

* `N3.item4PathF`: Lemma "Item 4 for random losses" at the stage's parameters, `Item4PathF S O φ y` under (R') and `RegimeF`, from
  `item4_tail` with `c̄² = 2h'ν τ²`, `μ = μ_Y`, `t = calDev`, the bias `c_b = calBias` (the Gaussian Poincaré inequality, through
  `calMean_ge` at `ℓ_ξ = ℓ + L`) and `δ = δ'`; the right side is at most `(b₄ γG/D)²` (`item4_rhs_le`).
* `lemmaStage_atF`: the machine `N3.stageF` meets `StageSpecAtF` at every frame; `lemmaStageAtF : LemmaStageAtF`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage

open BcoDim BcoDim.Count

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

namespace N3

/-- **Lemma "Item 4 for random losses"** at the stage's parameters: the window means of `x̃` and `x̂` differ by more than
`b₄ γG/D` with probability at most `4δ'`. -/
theorem item4PathF (S : StageParams) (hR : S.Regime') (hRF : S.RegimeF) {φ : E → ℝ} {ψs : ℝ} {Kout : Set E}
    (hF' : StageFrame' S φ ψs Kout) {O : ROracle E} (hO : StageOracleF O φ (5 / 2 * S.CL / √(S.n : ℝ)))
    (y : E) : Item4PathF S O φ y := by
  have hRc : RegimeCore S.toOctParams := hR.toRegimeCore
  have hF := hF'.toFrame hR
  have hS := stepHyp_of_regime S.toOctParams hRc hF
  have hB : 0 < S.B0 := stage_B0_pos hRc
  have hBR : (0 : ℝ) < S.B0 := Nat.cast_pos.2 hB
  have hb := stageN_burn_pos S.toOctParams hRc
  have hbR : (0 : ℝ) < burnN S.toOctParams := Nat.cast_pos.2 hb
  have hδ0 := hR.δ'_pos
  have hδ1 := hR.δ'_lt
  have hh : 0 < 2 * (S.h / 2) * S.ν := by
    have := hS.h_pos
    have : 0 < S.ν := by
      unfold OctParams.ν
      have := hR.pos_G
      have : (0 : ℝ) < S.n := by have := hR.pos_n; exact_mod_cast this
      have : 0 < S.C0 := by have := hR.C0_ge.2; linarith
      positivity
    positivity
  have hburn : (S.burn : ℝ) = burnN S.toOctParams := rfl
  have h4b : 1 < 4 * (S.burn : ℝ) / S.δ' := by
    rw [hburn, lt_div_iff₀ hδ0]
    have : (1 : ℝ) ≤ burnN S.toOctParams := by exact_mod_cast hb
    linarith
  have hlog : 0 < Real.log (4 * S.burn / S.δ') := Real.log_pos h4b
  have hdev2 : S.calDev ^ 2 = Real.log (4 * S.burn / S.δ') / (16 * S.B0) :=
    Real.sq_sqrt (by positivity)
  have hdev0 : 0 < S.calDev := Real.sqrt_pos.2 (by positivity)
  have hbias : 0 ≤ S.calBias := by unfold StageParams.calBias; positivity
  have htau : 0 < S.calTau := by unfold StageParams.calTau; linarith
  have hcb : 0 < 2 * (S.h / 2) * S.ν * S.calTau ^ 2 := by positivity
  have hℓ : 0 ≤ 5 / 2 * S.CL / √(S.n : ℝ) := by have := hR.CL_pos; positivity
  have hm : ∀ z : E, -(4 * S.calBias) ≤ calMean O φ S.s z := by
    intro z
    have h := calMean_ge hO hℓ hℓ hF'.lip hR.pos_s z
    have e : -(4 * S.calBias) = -2 * (S.s * (5 / 2 * S.CL / √(S.n : ℝ) + 5 / 2 * S.CL / √(S.n : ℝ))) ^ 2 := by
      unfold StageParams.calBias StageParams.lξ
      ring
    rw [e]
    exact h
  have hmu : ∀ q : StState E, ∫ ζ, (calX S.toOctParams O φ q ζ - 1) ^ 2 ∂cinLawF E O S.B0 ≤ S.muY := by
    intro q
    refine (integral_calX_sub_one_sq S.toOctParams hO hB q).trans ?_
    unfold StageParams.muY
    have h1 := hm (q.1 + q.2.1)
    have h2 := calMean_le hO S.s (q.1 + q.2.1)
    have : (calMean O φ S.s (q.1 + q.2.1) / 4) ^ 2 ≤ S.calBias ^ 2 := sq_le_sq' (by linarith) (by linarith)
    linarith
  have hdev : (nstepsN S.toOctParams : ℝ) * (2 * Real.exp (-16 * S.B0 * S.calDev ^ 2)) ≤ S.δ' := by
    rw [hdev2]
    have e : -16 * (S.B0 : ℝ) * (Real.log (4 * S.burn / S.δ') / (16 * S.B0)) = -Real.log (4 * S.burn / S.δ') := by
      field_simp
    have hns : (nstepsN S.toOctParams : ℝ) = 2 * burnN S.toOctParams := by unfold nstepsN; push_cast; ring
    rw [e, Real.exp_neg, Real.exp_log (by linarith), hns, hburn]
    apply le_of_eq
    field_simp
    ring
  have hBd : 0 ≤ S.γ * S.G * S.b4 / S.D := by rw [StageParams.gG_b4 S hR]; exact Real.sqrt_nonneg _
  have hdim : (Module.finrank ℝ E : ℝ) = S.n := by rw [hF'.dim]
  have hrhs := item4_rhs_le S hR hRF
  unfold StageParams.logInvδ at hrhs
  rw [← hdim] at hrhs
  exact item4_tail hRc hO hS hcb hdev0.le (by unfold StageParams.calTau; exact le_rfl) hm hmu hδ0 hδ1.le hdev
    hh.le hBd hrhs y

end N3

/-- **The field stage lemma** for the machine `N3.stageF` of the parameters. -/
theorem lemmaStage_atF (S : StageParams) (hR : S.Regime') (hF : S.RegimeF) (φ : E → ℝ) (ψs : ℝ) (Kout : Set E)
    (hfr : StageFrame' S φ ψs Kout) : StageSpecAtF S φ ψs Kout (N3.stageF S.toOctParams) :=
  lemmaStage_atF_of_item4 S hR hfr fun _O hO y => N3.item4PathF S hR hF hfr hO y

/-- **The field stage lemma at (R')**, `LemmaStageAtF`. -/
theorem lemmaStageAtF : LemmaStageAtF := fun _E _ _ _ _ _ S hR hF =>
  ⟨N3.stageF S.toOctParams, fun φ ψs Kout hfr => lemmaStage_atF S hR hF φ ψs Kout hfr⟩

end BcoDim.Stage
