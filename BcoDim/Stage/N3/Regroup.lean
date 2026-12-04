/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.N3.Item34

@[expose] public section

/-!
# The law of the output of the calibrated stage, at fixed coins and noise

Under the noise laws `N`, the output of `stageN P` from `y` is the second-half mean of the path of its steps, the inputs
of step `k` independent of law `runLaw (seedLaw E B₀) (4B₀) N k`: the coins, the `B₀ + 1` directions, the noise of the
rounds of step `k` (Law.lean). Each such law is the coins and the noise, then the directions, regrouped
(`measurePreserving_rg`), so the law of a path is that of the coins and noise of all steps, then of all directions
(`lintegral_runLaw_regroup`), and at fixed coins and noise `ζ` the steps run on `inLaw P ζ` (`olawN_stageN_apply`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage.N3

open BcoDim BcoDim.Count BcoDim.Lib.Bandit.Machine BcoDim.Stage

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

section Regroup

variable {B : ℕ}

/-- The input of a step as the machine reads it, from the regrouped input. -/
def unRg (ξ : InN E B) : SeedN E B × (ℕ → ℝ) := ((ξ.1.1, ξ.2), ξ.1.2)

/-- The input of a step regrouped. -/
def rg (p : SeedN E B × (ℕ → ℝ)) : InN E B := ((p.1.1, p.2), p.1.2)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_unRg : Measurable (unRg (E := E) (B := B)) :=
  ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst)

omit [BorelSpace E] in
/-- The law of the input of a step, regrouped. -/
theorem measurePreserving_rg (μN : Measure (ℕ → ℝ)) [IsProbabilityMeasure μN] :
    MeasurePreserving (rg (E := E) (B := B)) ((seedLaw E B).prod μN)
      (((coins B).prod μN).prod (Measure.pi fun _ : Fin (B + 1) => stdGaussian E)) := by
  have h1 := measurePreserving_prodAssoc (coins B) (Measure.pi fun _ : Fin (B + 1) => stdGaussian E) μN
  have h2 : MeasurePreserving (Prod.map id Prod.swap)
      ((coins B).prod ((Measure.pi fun _ : Fin (B + 1) => stdGaussian E).prod μN))
      ((coins B).prod (μN.prod (Measure.pi fun _ : Fin (B + 1) => stdGaussian E))) := by
    refine ⟨measurable_id.prodMap measurable_swap, ?_⟩
    rw [← Measure.map_prod_map _ _ measurable_id measurable_swap, Measure.map_id, Measure.prod_swap]
  have h3 := (measurePreserving_prodAssoc (coins B) μN (Measure.pi fun _ : Fin (B + 1) => stdGaussian E)).symm
  exact h3.comp (h2.comp h1)

variable (P : OctParams)

/-- The path the machine reads, from the coins and noise `ζ` and the directions `V` of its steps. -/
def mixN {m : ℕ} (ζ : Fin m → ZetaN P.B0) (V : Fin m → Fin (P.B0 + 1) → E) : Fin m → SeedN E P.B0 × (ℕ → ℝ) :=
  fun k => unRg (ζ k, V k)
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_mixN {m : ℕ} :
    Measurable fun p : (Fin m → ZetaN P.B0) × (Fin m → Fin (P.B0 + 1) → E) => mixN P p.1 p.2 :=
  measurable_pi_iff.2 fun k => measurable_unRg.comp
    (((measurable_pi_apply k).comp measurable_fst).prodMk ((measurable_pi_apply k).comp measurable_snd))

omit [BorelSpace E] in
/-- The law of a path of `m` steps: the coins and noise of all steps, then all directions. -/
theorem lintegral_runLaw_regroup (N : NoiseSeq) {m : ℕ} {F : (Fin m → SeedN E P.B0 × (ℕ → ℝ)) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ ω, F ω ∂(Measure.pi fun k : Fin m => runLaw (seedLaw E P.B0) (4 * P.B0) N k) =
      ∫⁻ ζ, ∫⁻ V, F (mixN P ζ V) ∂(Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin (P.B0 + 1) => stdGaussian E)
        ∂(Measure.pi fun k : Fin m => cnLaw P.B0 (shiftN^[4 * P.B0 * k] N)) := by
  have hA := measurePreserving_pi (fun k : Fin m => runLaw (seedLaw E P.B0) (4 * P.B0) N k)
    (fun k : Fin m => (cnLaw P.B0 (shiftN^[4 * P.B0 * k] N)).prod
      (Measure.pi fun _ : Fin (P.B0 + 1) => stdGaussian E))
    (fun k => measurePreserving_rg (noiseOf (shiftN^[4 * P.B0 * k] N)))
  have hB := measurePreserving_arrowProdEquivProdArrow (ZetaN P.B0) (Fin (P.B0 + 1) → E) (Fin m)
    (fun k : Fin m => cnLaw P.B0 (shiftN^[4 * P.B0 * k] N)) (fun _ => Measure.pi fun _ : Fin (P.B0 + 1) => stdGaussian E)
  have hC := hB.comp hA
  have hG : Measurable fun p : (Fin m → ZetaN P.B0) × (Fin m → Fin (P.B0 + 1) → E) => F (mixN P p.1 p.2) :=
    hF.comp (measurable_mixN P)
  calc ∫⁻ ω, F ω ∂(Measure.pi fun k : Fin m => runLaw (seedLaw E P.B0) (4 * P.B0) N k)
      = ∫⁻ ω, (fun p : (Fin m → ZetaN P.B0) × (Fin m → Fin (P.B0 + 1) → E) => F (mixN P p.1 p.2))
          ((MeasurableEquiv.arrowProdEquivProdArrow (ZetaN P.B0) (Fin (P.B0 + 1) → E) (Fin m))
            (fun k => rg (ω k))) ∂(Measure.pi fun k : Fin m => runLaw (seedLaw E P.B0) (4 * P.B0) N k) := rfl
    _ = ∫⁻ p, F (mixN P p.1 p.2) ∂((Measure.pi fun k : Fin m => cnLaw P.B0 (shiftN^[4 * P.B0 * k] N)).prod
          (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin (P.B0 + 1) => stdGaussian E)) := hC.lintegral_comp hG
    _ = _ := lintegral_prod _ hG.aemeasurable

/-- The coins and noise of a path, extended to all steps. -/
def zext {m : ℕ} (ζ : Fin m → ZetaN P.B0) (k : ℕ) : ZetaN P.B0 :=
  if h : k < m then ζ ⟨k, h⟩ else (fun _ => true, 0)

theorem zext_fin {m : ℕ} (ζ : Fin m → ZetaN P.B0) (k : Fin m) : zext P ζ k = ζ k := by
  simp only [zext, k.isLt, ↓reduceDIte, Fin.eta]

omit [BorelSpace E] in
/-- The steps at fixed coins and noise run on `inLaw`. -/
theorem pi_inLaw_eq {m : ℕ} (ζ : Fin m → ZetaN P.B0) :
    (Measure.pi fun k : Fin m => inLaw (E := E) P (zext P ζ) k) =
      (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin (P.B0 + 1) => stdGaussian E).map
        (fun V k => (ζ k, V k)) := by
  rw [Measure.pi_map_pi (fun k => measurable_prodMk_left.aemeasurable)]
  congr 1
  funext k
  rw [inLaw, zext_fin]

variable {P}

/-- The law of the output of the calibrated stage under `N`: at fixed coins and noise `ζ`, the second-half mean of
the stage run on `inLaw P ζ`, then averaged over `ζ`. -/
theorem olawN_stageN_apply {φ : E → ℝ} (hφ : Measurable φ) (N : NoiseSeq) (y : E) {A : Set E}
    (hA : MeasurableSet A) :
    (stageN P).olawN N φ y A = ∫⁻ ζ, (Measure.pi fun k : Fin (nstepsN P) => inLaw (E := E) P (zext P ζ) k)
        {ω | outN P (stXN P φ) y ω ∈ A} ∂(Measure.pi fun k : Fin (nstepsN P) => cnLaw P.B0 (shiftN^[4 * P.B0 * k] N)) := by
  unfold stageN
  rw [olawN_pure_andThen hφ measurable_stageInit _ y hA, olawN_andThen_pure hφ _ (measurable_stageOutN P) _ hA]
  have hA' : MeasurableSet (stageOutN (E := E) P ⁻¹' A) := measurable_stageOutN P hA
  have hS := measurable_fixedStep (4 * P.B0) (measurable_stepPtN (E := E) P) (measurable_stepNextN P) hφ
  have hpm : Measurable fun ω : Fin (nstepsN P) → SeedN E P.B0 × (ℕ → ℝ) =>
      (stageOutN P ⁻¹' A).indicator (1 : StState E → ℝ≥0∞)
        (pathMap (fixedStep (4 * P.B0) (stepPtN P) (stepNextN P) φ) (nstepsN P)
        (stageInit y) ω) :=
    (measurable_one.indicator hA').comp ((measurable_pathMap _ hS (nstepsN P)).comp
      (measurable_const.prodMk measurable_id))
  rw [← lintegral_indicator_one hA']
  unfold stageStepN
  rw [lintegral_olawN_iter_fixedRead (seedLaw E P.B0) (4 * P.B0)
    (measurable_stepPtN P) (measurable_stepNextN P) hφ (measurable_one.indicator hA') (nstepsN P) N (stageInit y),
    lintegral_runLaw_regroup P N hpm]
  refine lintegral_congr fun ζ => ?_
  have hpath : ∀ V : Fin (nstepsN P) → Fin (P.B0 + 1) → E,
      pathMap (fixedStep (4 * P.B0) (stepPtN P) (stepNextN P) φ) (nstepsN P) (stageInit y) (mixN P ζ V) =
        pathMap (cStep (burnN P) (stXN P φ)) (nstepsN P) (stageInit y) (fun k => (ζ k, V k)) := fun V =>
    (pathMap_semiconj_map (cStep (burnN P) (stXN P φ)) (fixedStep (4 * P.B0) (stepPtN P) (stepNextN P) φ) id unRg
      (fun q ξ => cStep_stXN P φ q ξ) (nstepsN P) (stageInit y) (fun k => (ζ k, V k))).symm
  have hmV : Measurable fun V : Fin (nstepsN P) → Fin (P.B0 + 1) → E => fun k => (ζ k, V k) :=
    measurable_pi_iff.2 fun k => measurable_prodMk_left.comp (measurable_pi_apply k)
  have hset : MeasurableSet {ω : Fin (nstepsN P) → InN E P.B0 | outN P (stXN P φ) y ω ∈ A} :=
    measurable_outN P (measurable_stXN P φ hφ) y hA
  rw [pi_inLaw_eq, Measure.map_apply hmV hset, ← lintegral_indicator_one (hmV hset)]
  refine lintegral_congr fun V => ?_
  rw [hpath]
  rfl

end Regroup

end

end BcoDim.Stage.N3
