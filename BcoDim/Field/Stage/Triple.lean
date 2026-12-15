/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Stage.Noise
public import BcoDim.Field.Stage.Ledger
public import BcoDim.Stage.N3.Burnin

@[expose] public section

/-!
# The three chains of a field stage on the canonical inputs

On the canonical inputs of the `nstepsN P` steps, the stage `x` (`cXF`), the chain with the exact gradient `x̃`
(`tX`, reading the stage's state) and the Gaussian ULA chain `x̂` driven by the stage's noise direction `Z` (`Zf`,
reading the stage's state) run together (`triStepF`, `triPathF`, from `(y, 0, 0, 0)` three times).

* `triPathF_fst`, `triPathF_pair`: the first component is the canonical path of the stage, the first two are the
  pair path of item 3.
* `lintegral_triPathF_ula`, `lintegral_triPathF_out`: the third component has the law of the ULA chain under
  i.i.d. standard Gaussian inputs, since `Z` has law `N(0, I)` at every state (`map_cinLawF_Zf`); so `x̄̂` has the
  law of `ulaOutN`.
* `Item4PathF`: the statement of item 4 pathwise (Lemma "Item 4 for random losses"), the window means of `x̃` and `x̂` within
  `b₄ γG/D` off probability `4δ'`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage.N3

open BcoDim BcoDim.Count BcoDim.Stage

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The state of the three chains. -/
abbrev TState (E : Type) := StState E × StState E × StState E

section Defs

variable (P : OctParams) (O : ROracle E) (φ : E → ℝ)

/-- A step of the three chains: the stage, the chain with the exact gradient and the ULA chain driven by the
stage's noise direction. -/
def triStepF (p : TState E) (ζ : CInF E P.B0 O.Θ) : TState E :=
  (cStep (burnN P) (cXF P O) p.1 ζ, cStep (burnN P) (tX P O φ p.1) p.2.1 ζ,
    cStep (burnN P) (ulaXN P φ) p.2.2 (Zf P O φ p.1 ζ))

/-- The path of the three chains from `(y, 0, 0, 0)` three times. -/
def triPathF (y : E) (ω : Fin (nstepsN P) → CInF E P.B0 O.Θ) : TState E :=
  pathMap (triStepF P O φ) (nstepsN P) (stageInit y, stageInit y, stageInit y) ω

end Defs

variable {P : OctParams} {O : ROracle E} {φ : E → ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem triPathF_fst [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (y : E)
    (ω : Fin (nstepsN P) → CInF E P.B0 O.Θ) :
    (triPathF P O φ y ω).1 = pathMap (cstepF P O) (nstepsN P) (stageInit y) ω :=
  pathMap_semiconj (triStepF P O φ) (cstepF P O) Prod.fst (fun _ _ => rfl) (nstepsN P) _ ω

omit [BorelSpace E] in
theorem triPathF_pair (y : E) (ω : Fin (nstepsN P) → CInF E P.B0 O.Θ) :
    ((triPathF P O φ y ω).1, (triPathF P O φ y ω).2.1) = pairPathF P O φ y ω :=
  pathMap_semiconj (triStepF P O φ) (pairStepF P O φ) (fun p : TState E => (p.1, p.2.1)) (fun _ _ => rfl)
    (nstepsN P) _ ω

theorem measurable_triStepF (hφ : Measurable φ) {L : ℝ} (hS : StepHyp P φ L) :
    Measurable fun p : TState E × CInF E P.B0 O.Θ => triStepF P O φ p.1 p.2 := by
  have hg := continuous_steinGrad_of_stepHyp P φ hS
  have h1 : Measurable fun p : TState E × CInF E P.B0 O.Θ => cStep (burnN P) (cXF P O) p.1.1 p.2 := by
    have h : Measurable fun p : TState E × CInF E P.B0 O.Θ => (p.1.1, p.2) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have h2 := (measurable_cStep (burnN P) (cXF P O) (measurable_cXF P O)).comp h
    exact h2
  have hX2 : Measurable fun p : TState E × CInF E P.B0 O.Θ => tX P O φ p.1.1 p.1.2.1 p.2 := by
    have h : Measurable fun p : TState E × CInF E P.B0 O.Θ => ((p.1.1, p.1.2.1), p.2) :=
      ((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd
    have h2 := (measurable_tX P O φ hφ hg).comp h
    exact h2
  have hq : Measurable fun p : TState E × CInF E P.B0 O.Θ => p.1.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hk : Measurable fun p : TState E × CInF E P.B0 O.Θ => p.1.2.1.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hq))
  have hS2 : Measurable fun p : TState E × CInF E P.B0 O.Θ => p.1.2.1.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hq))
  have hset : MeasurableSet {p : TState E × CInF E P.B0 O.Θ | burnN P ≤ p.1.2.1.2.2.2} :=
    hk (MeasurableSet.of_discrete (s := {k : ℕ | burnN P ≤ k}))
  have h2 : Measurable fun p : TState E × CInF E P.B0 O.Θ => cStep (burnN P) (tX P O φ p.1.1) p.1.2.1 p.2 := by
    unfold cStep
    exact (measurable_fst.comp hq).prodMk
      (hX2.prodMk ((hS2.add (Measurable.ite hset hX2 measurable_const)).prodMk (hk.add_const 1)))
  have h3 : Measurable fun p : TState E × CInF E P.B0 O.Θ =>
      cStep (burnN P) (ulaXN P φ) p.1.2.2 (Zf P O φ p.1.1 p.2) := by
    have hZ : Measurable fun p : TState E × CInF E P.B0 O.Θ => Zf P O φ p.1.1 p.2 := by
      have h : Measurable fun p : TState E × CInF E P.B0 O.Θ => (p.1.1, p.2) :=
        (measurable_fst.comp measurable_fst).prodMk measurable_snd
      have h2 := (measurable_Zf (P := P) (O := O) hφ).comp h
      exact h2
    have h : Measurable fun p : TState E × CInF E P.B0 O.Θ => (p.1.2.2, Zf P O φ p.1.1 p.2) :=
      (measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk hZ
    have h2 := (measurable_ulaStepN P φ hS).comp h
    exact h2
  unfold triStepF
  exact h1.prodMk (h2.prodMk h3)

/-- The third component of the three chains follows the ULA chain driven by i.i.d. standard Gaussian vectors. -/
theorem lintegral_triPathF_ula {ℓ : ℝ} (hO : StageOracleF O φ ℓ) {L : ℝ} (hS : StepHyp P φ L) (y : E)
    {F : StState E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (triPathF P O φ y ω).2.2 ∂(Measure.pi fun _ : Fin (nstepsN P) => cinLawF E O P.B0) =
      ∫⁻ Z, F (pathMap (cStep (burnN P) (ulaXN P φ)) (nstepsN P) (stageInit y) Z)
        ∂(Measure.pi fun _ : Fin (nstepsN P) => stdGaussian E) := by
  have hφ : Measurable φ := hO.measurable_mean
  have hg : Measurable fun p : TState E × CInF E P.B0 O.Θ => Zf P O φ p.1.1 p.2 := by
    have h : Measurable fun p : TState E × CInF E P.B0 O.Θ => (p.1.1, p.2) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have h2 := (measurable_Zf (P := P) (O := O) hφ).comp h
    exact h2
  exact lintegral_pathMap_proj (triStepF P O φ) (cStep (burnN P) (ulaXN P φ)) (cinLawF E O P.B0)
    (stdGaussian E) (measurable_triStepF hφ hS) (measurable_ulaStepN P φ hS) (fun p : TState E => p.2.2)
    (measurable_snd.comp measurable_snd) (fun p ζ => Zf P O φ p.1 ζ) hg (fun _ _ => rfl)
    (fun p => map_cinLawF_Zf hO hS.B0_pos p.1) (nstepsN P) _ hF

/-- `x̄̂` has the law of `ulaOutN`. -/
theorem lintegral_triPathF_out {ℓ : ℝ} (hO : StageOracleF O φ ℓ) {L : ℝ} (hS : StepHyp P φ L) (y : E)
    {F : E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (stageOutN P (triPathF P O φ y ω).2.2) ∂(Measure.pi fun _ : Fin (nstepsN P) => cinLawF E O P.B0) =
      ∫⁻ Z, F (ulaOutN P φ y Z) ∂(Measure.pi fun _ : Fin (nstepsN P) => stdGaussian E) :=
  lintegral_triPathF_ula hO hS y (hF.comp (measurable_stageOutN P))

/-- The law of `x̄̂` under the canonical inputs is the law of `ulaOutN`. -/
theorem map_triPathF_out {ℓ : ℝ} (hO : StageOracleF O φ ℓ) {L : ℝ} (hS : StepHyp P φ L) (y : E) :
    (Measure.pi fun _ : Fin (nstepsN P) => cinLawF E O P.B0).map
        (fun ω => stageOutN P (triPathF P O φ y ω).2.2) =
      (Measure.pi fun _ : Fin (nstepsN P) => stdGaussian E).map (ulaOutN P φ y) := by
  have hφ : Measurable φ := hO.measurable_mean
  have hT : Measurable fun ω : Fin (nstepsN P) → CInF E P.B0 O.Θ => stageOutN P (triPathF P O φ y ω).2.2 := by
    have h1 : Measurable fun ω : Fin (nstepsN P) → CInF E P.B0 O.Θ => triPathF P O φ y ω := by
      have h : Measurable fun ω : Fin (nstepsN P) → CInF E P.B0 O.Θ =>
          (((stageInit y, stageInit y, stageInit y) : TState E), ω) := measurable_const.prodMk measurable_id
      have h2 := (measurable_pathMap (triStepF P O φ) (measurable_triStepF hφ hS) (nstepsN P)).comp h
      exact h2
    exact (measurable_stageOutN P).comp (measurable_snd.comp (measurable_snd.comp h1))
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF hT, lintegral_map hF (measurable_ulaOutN P φ hS y)]
  exact lintegral_triPathF_out hO hS y hF

/-- Item 4 pathwise (Lemma "Item 4 for random losses"): the window means of `x̃` and `x̂` differ by more than `b₄ γG/D` with
probability at most `4δ'`. -/
def Item4PathF (S : StageParams) (O : ROracle E) (φ : E → ℝ) (y : E) : Prop :=
  (Measure.pi fun _ : Fin (nstepsN S.toOctParams) => cinLawF E O S.B0)
    {ω | S.γ * S.G * S.b4 / S.D < ‖stageOutN S.toOctParams (triPathF S.toOctParams O φ y ω).2.1 -
      stageOutN S.toOctParams (triPathF S.toOctParams O φ y ω).2.2‖} ≤ ENNReal.ofReal (4 * S.δ')

end

end BcoDim.Stage.N3
