/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Stage.Triple
public import BcoDim.Field.Stage.UlaTail
public import BcoDim.Field.Stage.Item3
public import BcoDim.Field.Stage.Canon
public import BcoDim.Field.Stage.Cost
public import BcoDim.Field.Stage.Spec
public import BcoDim.Stage.Centre.Good

/-!
# The good event of a field stage and the field stage lemma

The assembly of `stage_goodN_at` (BcoDim/Stage/Centre/Good.lean) for the field stage `N3.stageF`, on the canonical
inputs, where the stage `x`, the chain with the exact gradient `x̃` and the Gaussian ULA chain `x̂` run together
(`triPathF`). With `u = E x̂` (`ulaMeanN`), the bounds of `stageGoodAt_of_bounds` are read at `x̃` and at the
pathwise centre `mΨ = γ⁻¹ (u + x̄̃ - x̄̂)`: then `γ mΨ - u = x̄̃ - x̄̂` (item 4 pathwise, `Item4PathF`, off `4δ'`) and
`γ⁻¹ x̄̃ - mΨ = γ⁻¹ (x̄̂ - u)`, whose three tails are those of `ulaOutN` (`ulaTail_le`, off `δ'` each), since `x̄̂` has
the law of `ulaOutN` (`map_triPathF_out`). Item 3 is `item3MomF` on the first two chains (`triPathF_pair`) and item 5
is `itemFiveN_at`. The failure is `item3Fail + 4δ' + 3δ' = p^F_st`.

* `stageF_goodAt`: the good event of `N3.stageF` off `p^F_st`, given item 4 pathwise at the centre.
* `lemmaStage_atF_of_item4`: the field stage hypothesis for `N3.stageF` at every frame, given item 4 pathwise against
  every oracle of the class.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Pointwise RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage

open BcoDim BcoDim.Count BcoDim.Lib.Bandit.Machine BcoDim.Stage.N3

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The three chains are measurable in the canonical inputs. -/
theorem measurable_triPathF {P : OctParams} {O : ROracle E} {φ : E → ℝ} (hφ : Measurable φ) {L : ℝ}
    (hS : StepHyp P φ L) (y : E) :
    Measurable fun ω : Fin (nstepsN P) → CInF E P.B0 O.Θ => triPathF P O φ y ω := by
  have h : Measurable fun ω : Fin (nstepsN P) → CInF E P.B0 O.Θ =>
      (((stageInit y, stageInit y, stageInit y) : TState E), ω) := measurable_const.prodMk measurable_id
  exact (measurable_pathMap (triStepF P O φ) (measurable_triStepF hφ hS) (nstepsN P)).comp h

/-- A measurable event of `x̄̂` has the probability it has under the law of `ulaOutN`. -/
theorem triPathF_out_apply {P : OctParams} {O : ROracle E} {φ : E → ℝ} {ℓ : ℝ} (hO : StageOracleF O φ ℓ) {L : ℝ}
    (hS : StepHyp P φ L) (y : E) {A : Set E} (hA : MeasurableSet A) :
    (Measure.pi fun _ : Fin (nstepsN P) => cinLawF E O P.B0) {ω | stageOutN P (triPathF P O φ y ω).2.2 ∈ A} =
      (Measure.pi fun _ : Fin (nstepsN P) => stdGaussian E) {Z | ulaOutN P φ y Z ∈ A} := by
  have hφ : Measurable φ := hO.measurable_mean
  have hT : Measurable fun ω : Fin (nstepsN P) → CInF E P.B0 O.Θ => stageOutN P (triPathF P O φ y ω).2.2 :=
    (measurable_stageOutN P).comp (measurable_snd.comp (measurable_snd.comp (measurable_triPathF hφ hS y)))
  have h := congrArg (fun μ : Measure E => μ A) (map_triPathF_out hO hS y)
  rw [Measure.map_apply hT hA, Measure.map_apply (measurable_ulaOutN P φ hS y) hA] at h
  exact h

/-- The tail event of item 6 read on `x̂` is measurable when `T` is nonempty and bounded. -/
theorem measurableSet_tail6 (S : StageParams) {T : Set E} (hT : T.Nonempty) {ρ : ℝ} (hM : ∀ p ∈ T, ‖p‖ ≤ ρ)
    (u : E) : MeasurableSet {x : E | thr6' S T ρ ≤ supportFn T (S.γ⁻¹ • x - S.γ⁻¹ • u)} := by
  have hc : Continuous (supportFn T) := continuous_of_lip (supportFn_lip hT hM)
  exact (isClosed_le continuous_const
    (hc.comp ((continuous_const.smul continuous_id).sub continuous_const))).measurableSet

/-- **The good event of a field stage.** At (R'), for every oracle of the class and every centre with
`Φ(y) - ψs ≤ ΛG`, the output of `N3.stageF` fails `StageGoodAt S Λ` with probability at most `p^F_st`, given item 4
pathwise at `y`. -/
theorem stageF_goodAt (S : StageParams) (hR : S.Regime') {φ : E → ℝ} {ψs : ℝ} {Kout : Set E}
    (hF' : StageFrame' S φ ψs Kout) {O : ROracle E} (hO : StageOracleF O φ (5 / 2 * S.CL / √(S.n : ℝ)))
    (Λ : ℝ) (y : E) (h4p : Item4PathF S O φ y) (V : Submodule ℝ E) (hSd : Module.finrank ℝ V ≤ S.dS)
    (hy : freeEnergy (smoothed φ S.s) S.ν S.γ y - ψs ≤ Λ * S.G) :
    (stageF S.toOctParams).olawF O y
      {xbar | ¬ StageGoodAt S Λ Kout (gibbsMean (smoothed φ S.s) S.ν S.γ y) V xbar} ≤ ENNReal.ofReal S.pstF := by
  set P := S.toOctParams with hP
  have hRc : RegimeCore P := hR.toRegimeCore
  have hF : StageFrame P φ ψs Kout := hF'.toFrame hR
  have hS := stepHyp_of_regime P hRc hF
  have hγ := stage_γ_pos hRc
  have hD := stage_D_pos P hRc
  set my := gibbsMean (smoothed φ P.s) P.ν P.γ y with hmy
  set u := ulaMeanN P φ y with hu
  set Bad := {xbar : E | ¬ StageGoodAt S Λ Kout my V xbar} with hBad
  have hA : MeasurableSet Bad := (isClosed_stageGoodAt S Λ Kout my V).measurableSet.compl
  rw [olawF_stageF_apply_canon P O y hA]
  set μ := Measure.pi fun _ : Fin (nstepsN P) => cinLawF E O P.B0 with hμ
  set x1 := fun ω : Fin (nstepsN P) → CInF E P.B0 O.Θ => stageOutN P (triPathF P O φ y ω).1 with hx1
  set x2 := fun ω : Fin (nstepsN P) → CInF E P.B0 O.Θ => stageOutN P (triPathF P O φ y ω).2.1 with hx2
  set x3 := fun ω : Fin (nstepsN P) → CInF E P.B0 O.Θ => stageOutN P (triPathF P O φ y ω).2.2 with hx3
  have hset : {ω | stageOutN P (pathMap (cstepF P O) (nstepsN P) (stageInit y) ω) ∈ Bad} = {ω | x1 ω ∈ Bad} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hx1, triPathF_fst]
  rw [hset]
  set B3 := {ω | S.γ * S.G * S.b3 / S.D < ‖x1 ω - x2 ω‖} with hB3
  set B4 := {ω | S.γ * S.G * S.b4 / S.D < ‖x2 ω - x3 ω‖} with hB4
  set Tl := fun (T : Set E) (ρ : ℝ) => {ω | thr6' S T ρ ≤ supportFn T (S.γ⁻¹ • x3 ω - S.γ⁻¹ • u)} with hTl
  set TK := Kout ∪ -Kout
  set TS := (V : Set E) ∩ Metric.closedBall 0 1
  set TT := ((⊤ : Submodule ℝ E) : Set E) ∩ Metric.closedBall 0 1
  have hsub : {ω | x1 ω ∈ Bad} ⊆ B3 ∪ B4 ∪ (Tl TK (3 * P.D) ∪ Tl TS 1 ∪ Tl TT 1) := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, not_or] at hc
    obtain ⟨⟨h3, h4⟩, ⟨hK6, hS6⟩, hT6⟩ := hc
    apply hω
    have hξ : S.γ⁻¹ • x2 ω - S.γ⁻¹ • (u + x2 ω - x3 ω) = S.γ⁻¹ • x3 ω - S.γ⁻¹ • u := by
      rw [smul_sub, smul_add]
      abel
    have hlt : ∀ {T : Set E} {ρ : ℝ}, ω ∉ Tl T ρ →
        supportFn T (S.γ⁻¹ • x2 ω - S.γ⁻¹ • (u + x2 ω - x3 ω)) < thr6' S T ρ := fun h => by
      rw [hξ]
      exact not_le.1 h
    have h4' : ‖S.γ • S.γ⁻¹ • (u + x2 ω - x3 ω) - u‖ ≤ S.γ * S.G * S.b4 / S.D := by
      rw [smul_smul, mul_inv_cancel₀ hγ.ne', one_smul, show u + x2 ω - x3 ω - u = x2 ω - x3 ω by abel]
      exact not_lt.1 h4
    have h5 : ‖my - u‖ ≤ S.γ * S.G * (S.b5 + S.bbuAt Λ) / S.D := by
      rw [S.gG_b5_bbuAt hR Λ, norm_sub_rev]
      exact itemFiveN_at P hRc hF.dim hF.convex hF.lip hF.lower y hy
    exact stageGoodAt_of_bounds S hRc Λ hF.kout_ball V (u := u) (xt := x2 ω) (xbar := x1 ω)
      (mΨ := S.γ⁻¹ • (u + x2 ω - x3 ω)) h5 h4' (not_lt.1 h3)
      ((hlt hK6).le.trans (thrK_le' S hR hF'))
      ((mul_le_mul_of_nonneg_left (hlt hS6).le hD.le).trans (thrS_le' S hR V hSd))
      ((hlt hT6).le.trans (thrT_le' S hR hF.dim))
  -- item 3 on the first two chains
  have h3b : μ B3 ≤ ENNReal.ofReal S.item3Fail := by
    have e : B3 = {ω | S.γ * S.G * S.b3 / S.D < ‖stageOutN P (pairPathF P O φ y ω).1 -
        stageOutN P (pairPathF P O φ y ω).2‖} := by
      ext ω
      simp only [hB3, hx1, hx2, Set.mem_ofPred_eq, ← triPathF_pair]
    rw [e]
    exact item3MomF S hR hF' hO y
  -- the three tails of `x̂`
  have htail : ∀ {T : Set E}, T.Nonempty → ∀ {ρ : ℝ}, 0 < ρ → (∀ p ∈ T, ‖p‖ ≤ ρ) →
      μ (Tl T ρ) ≤ ENNReal.ofReal S.δ' := by
    intro T hT ρ hρ hM
    have e : Tl T ρ = {ω | x3 ω ∈ {x : E | thr6' S T ρ ≤ supportFn T (S.γ⁻¹ • x - S.γ⁻¹ • u)}} := rfl
    rw [e, hμ, hx3, triPathF_out_apply hO hS y (measurableSet_tail6 S hT hM u)]
    exact ulaTail_le S hR hF y hT hρ hM
  have hMK : ∀ p ∈ Kout, ‖p‖ ≤ 3 * P.D := fun p hp => by simpa using hF.kout_ball hp
  have h0 : ∀ p ∈ Kout ∪ -Kout, ‖p‖ ≤ 3 * P.D := norm_le_of_mem_symm hMK
  have hK6 := htail (T := TK) ⟨0, Or.inl hF.kout_zero⟩ (by positivity) h0
  have hS6 := htail (T := TS) ⟨0, V.zero_mem, by simp⟩ one_pos (norm_le_one_of_mem_subspace_ball V)
  have hT6 := htail (T := TT) ⟨0, Submodule.zero_mem _, by simp⟩ one_pos (norm_le_one_of_mem_subspace_ball ⊤)
  have hδ := hR.δ'_pos
  have hi3 := item3Fail_nonneg S hR
  set cn := ENNReal.ofReal S.δ' with hcn
  calc μ {ω | x1 ω ∈ Bad}
      ≤ μ (B3 ∪ B4 ∪ (Tl TK (3 * P.D) ∪ Tl TS 1 ∪ Tl TT 1)) := measure_mono hsub
    _ ≤ μ B3 + μ B4 + (μ (Tl TK (3 * P.D)) + μ (Tl TS 1) + μ (Tl TT 1)) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _)
          ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)))
    _ ≤ ENNReal.ofReal S.item3Fail + ENNReal.ofReal (4 * S.δ') + (cn + cn + cn) :=
        add_le_add (add_le_add h3b h4p) (add_le_add (add_le_add hK6 hS6) hT6)
    _ = ENNReal.ofReal S.pstF := by
        rw [hcn, ← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_add (by positivity) hδ.le,
          ← ENNReal.ofReal_add hi3 (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        unfold StageParams.pstF
        ring_nf

/-- **The field stage lemma for `N3.stageF`, given item 4 pathwise.** At (R'), if item 4 pathwise holds against
every oracle of the class at every centre, `N3.stageF S.toOctParams` meets the field stage hypothesis at the frame. -/
theorem lemmaStage_atF_of_item4 (S : StageParams) (hR : S.Regime') {φ : E → ℝ} {ψs : ℝ} {Kout : Set E}
    (hfr : StageFrame' S φ ψs Kout)
    (h4 : ∀ O : ROracle E, StageOracleF O φ (5 / 2 * S.CL / √(S.n : ℝ)) → ∀ y : E, Item4PathF S O φ y) :
    StageSpecAtF S φ ψs Kout (N3.stageF S.toOctParams) where
  plays := stageF_bound_le _
  good O hO Λ y V hSd hy := stageF_goodAt S hR hfr hO Λ y (h4 O hO y) V hSd hy
  cost _O hO y w := stageF_ecostF_le hR.toRegimeCore (hfr.toFrame hR) hO y w

end

end BcoDim.Stage
