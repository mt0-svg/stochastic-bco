/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Stage.Machine
public import BcoDim.Stage.N3.Law
public import BcoDim.Lib.Bandit.Field.Calculus

@[expose] public section

/-!
# The law of the field stage against a random oracle

Against a random oracle the law of the parameters is the same at every round, so `andThen M₁ M₂` has the law of `M₂`
run from the output of `M₁`, with no read count (`lintegral_olawF_andThen_eq`, the field form of
`lintegral_olawN_andThen_fixedRead`). Iterated, `m` runs of one fixed schedule of `n` reads are the path of the step
map `(y, (ω, θ)) ↦ g (y, ω) (fixedHistF O pt n (y, ω) θ)` (`fixedStepF`) under the product of `m` copies of
`ν ⊗ P^ℕ` (`lintegral_olawF_iter_fixedRead`): the runs read disjoint blocks of rounds, whose parameters are
independent of one law.

For the field stage (`stageF`, Machine.lean): the output law is the law of the second-half mean of the path of
`stepF P O` from `(y, 0, 0, 0)` under `nstepsN P` independent inputs of law `inLawF O P.B0 = seedLawF ⊗ P^ℕ`
(`lintegral_olawF_stageF`, `olawF_stageF_apply`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage.N3

open BcoDim BcoDim.Lib.Bandit.Machine BcoDim.Stage

/-! ### The field calculus with equalities -/

section Calc

variable {X : Type} [MeasurableSpace X]

theorem measurable_fixedHistF {κ : Type} [MeasurableSpace κ] (O : ROracle X) {pt : ℕ → κ → X}
    (hpt : ∀ t, Measurable (pt t)) (n : ℕ) :
    Measurable fun q : κ × (ℕ → O.Θ) => fixedHistF O pt n q.1 q.2 := by
  unfold fixedHistF
  refine measurable_pi_iff.2 fun u => ?_
  by_cases hu : u < n
  · simp only [hu, ↓reduceIte]
    have h : Measurable fun q : κ × (ℕ → O.Θ) => ((q.2 u, pt u q.1) : O.Θ × X) :=
      ((measurable_pi_apply u).comp measurable_snd).prodMk ((hpt u).comp measurable_fst)
    exact O.measurable_ev.comp h
  · simp only [hu, ↓reduceIte]
    exact measurable_const

variable {ι α : Type} [MeasurableSpace ι] [MeasurableSpace α]

/-- The integral of a function against the law of the output is measurable in the input. -/
theorem measurable_lintegral_olawF (M : Machine X ι α) (O : ROracle X) {g : α → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun i => ∫⁻ y, g y ∂(M.olawF O i) := by
  have : (fun i => ∫⁻ y, g y ∂(M.olawF O i)) =
      fun i => ∫⁻ ω, M.valF O (fun _ => 0) (g ∘ M.out) M.bound (M.init i ω) ∂M.μ :=
    funext fun i => lintegral_olawF i hg
  rw [this]
  exact ((measurable_valF measurable_const (hg.comp M.measurable_out) _).comp
    M.measurable_init).lintegral_prod_right'

/-- The law of the output of `andThen M₁ M₂` against a random oracle: `M₂` runs from the output of `M₁` against the
same oracle. -/
theorem lintegral_olawF_andThen_eq {β : Type} [MeasurableSpace β] (M₁ : Machine X ι β) (M₂ : Machine X β α)
    (O : ROracle X) {G : α → ℝ≥0∞} (hG : Measurable G) (i : ι) :
    ∫⁻ y, G y ∂((andThen M₁ M₂).olawF O i) = ∫⁻ y, (∫⁻ y', G y' ∂(M₂.olawF O y)) ∂(M₁.olawF O i) := by
  have hg := measurable_lintegral_olawF M₂ O hG
  refine le_antisymm (lintegral_olawF_andThen_le M₁ M₂ i hG hg fun y => le_rfl) ?_
  exact lintegral_olawF_bind_ge M₁ (M₂.comap Prod.snd measurable_snd) i hG hg
    (fun y => (congrArg (fun μ => ∫⁻ y', G y' ∂μ)
      (olawF_comap (M := M₂) (hh := measurable_snd) (O := O) (i, y))).ge)

end Calc

/-! ### Iterated fixed schedules -/

section Iter

variable {X Y Ω : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]

/-- One run of a fixed schedule of `n` reads against the oracle `O`, as a map of its input, its seed and the
parameters of its rounds. -/
noncomputable def fixedStepF (O : ROracle X) (n : ℕ) (pt : ℕ → Y × Ω → X) (g : Y × Ω → (ℕ → ℝ) → Y) (y : Y)
    (p : Ω × (ℕ → O.Θ)) : Y :=
  g (y, p.1) (fixedHistF O pt n (y, p.1) p.2)

theorem measurable_fixedStepF (O : ROracle X) (n : ℕ) {pt : ℕ → Y × Ω → X} (hpt : ∀ t, Measurable (pt t))
    {g : Y × Ω → (ℕ → ℝ) → Y} (hg : Measurable fun p : (Y × Ω) × (ℕ → ℝ) => g p.1 p.2) :
    Measurable fun q : Y × (Ω × (ℕ → O.Θ)) => fixedStepF O n pt g q.1 q.2 := by
  have h1 : Measurable fun q : Y × (Ω × (ℕ → O.Θ)) => ((q.1, q.2.1) : Y × Ω) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  exact hg.comp (h1.prodMk ((measurable_fixedHistF O hpt n).comp
    (h1.prodMk (measurable_snd.comp measurable_snd))))

variable [Inhabited X]

/-- `m` runs of a fixed schedule of `n` reads against the oracle `O`: the path of `fixedStepF` under `m` independent
copies of `ν ⊗ P^ℕ`. -/
theorem lintegral_olawF_iter_fixedRead (O : ROracle X) (ν : Measure Ω) [IsProbabilityMeasure ν] (n : ℕ)
    {pt : ℕ → Y × Ω → X} (hpt : ∀ t, Measurable (pt t)) {g : Y × Ω → (ℕ → ℝ) → Y}
    (hg : Measurable fun p : (Y × Ω) × (ℕ → ℝ) => g p.1 p.2) {F : Y → ℝ≥0∞} (hF : Measurable F) :
    ∀ (m : ℕ) (y : Y),
      ∫⁻ y', F y' ∂((iter (fixedRead ν n hpt hg) m).olawF O y) =
        ∫⁻ ω, F (pathMap (fixedStepF O n pt g) m y ω) ∂(Measure.pi fun _ : Fin m => ν.prod O.seqLaw) := by
  have hS := measurable_fixedStepF O n hpt hg
  intro m
  induction m with
  | zero =>
    intro y
    rw [olawF_iter_zero, lintegral_dirac' _ hF]
    simp only [pathMap, lintegral_const, measure_univ, mul_one]
  | succ m ih =>
    intro y
    show ∫⁻ y', F y' ∂((andThen (fixedRead ν n hpt hg) (iter (fixedRead ν n hpt hg) m)).olawF O y) = _
    rw [lintegral_olawF_andThen_eq _ _ O hF y]
    have hG : Measurable fun y' => ∫⁻ y'', F y'' ∂((iter (fixedRead ν n hpt hg) m).olawF O y') :=
      measurable_lintegral_olawF _ O hF
    rw [lintegral_olawF_fixedRead ν n hpt hg y hG]
    simp_rw [ih]
    have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν.prod O.seqLaw) 0).symm
    rw [← he.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
      (fun ω => F (pathMap (fixedStepF O n pt g) (m + 1) y ω))]
    have hK : Measurable fun q : (Ω × (ℕ → O.Θ)) × (Fin m → Ω × (ℕ → O.Θ)) =>
        F (pathMap (fixedStepF O n pt g) m (fixedStepF O n pt g y q.1) q.2) :=
      hF.comp ((measurable_pathMap _ hS m).comp
        ((hS.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))
    have e : ∀ q : (Ω × (ℕ → O.Θ)) × (Fin m → Ω × (ℕ → O.Θ)),
        F (pathMap (fixedStepF O n pt g) (m + 1) y
          ((MeasurableEquiv.piFinSuccAbove (fun _ => Ω × (ℕ → O.Θ)) 0).symm q)) =
        F (pathMap (fixedStepF O n pt g) m (fixedStepF O n pt g y q.1) q.2) := by
      intro q
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
        Fin.insertNth_zero']
      rw [pathMap_cons]
    simp_rw [e]
    rw [lintegral_prod _ hK.aemeasurable]
    have hK2 : Measurable fun x : Ω × (ℕ → O.Θ) => ∫⁻ ω', F (pathMap (fixedStepF O n pt g) m
        (fixedStepF O n pt g y x) ω') ∂(Measure.pi fun _ : Fin m => ν.prod O.seqLaw) :=
      hK.lintegral_prod_right'
    rw [lintegral_prod (fun x : Ω × (ℕ → O.Θ) => ∫⁻ ω', F (pathMap (fixedStepF O n pt g) m
        (fixedStepF O n pt g y x) ω') ∂(Measure.pi fun _ : Fin m => ν.prod O.seqLaw)) hK2.aemeasurable]
    rfl

end Iter

/-! ### The field stage -/

section Stage

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The input of a step of the field stage: its seed and the parameters of its rounds. -/
abbrev InF (E : Type) (B : ℕ) (Θ : Type) := SeedF E B × (ℕ → Θ)

variable (E) in
/-- The law of the input of a step: the seed and independent parameters of law `O.P`. -/
noncomputable def inLawF (O : ROracle E) (B : ℕ) : Measure (InF E B O.Θ) := (seedLawF E B).prod O.seqLaw

instance (O : ROracle E) (B : ℕ) : IsProbabilityMeasure (inLawF E O B) := by unfold inLawF; infer_instance

/-- One step of the field stage against `O`, as a map of the state and the input. -/
noncomputable def stepF (P : Count.OctParams) (O : ROracle E) (q : StState E) (ξ : InF E P.B0 O.Θ) : StState E :=
  fixedStepF O (4 * P.B0) (stepPtF P) (stepNextF P) q ξ

theorem measurable_stepF (P : Count.OctParams) (O : ROracle E) :
    Measurable fun p : StState E × InF E P.B0 O.Θ => stepF P O p.1 p.2 :=
  measurable_fixedStepF O (4 * P.B0) (measurable_stepPtF P) (measurable_stepNextF P)

/-- The path of the field stage: `m` steps from `q` with the inputs `ω`. -/
noncomputable def pathF (P : Count.OctParams) (O : ROracle E) (m : ℕ) (q : StState E) (ω : Fin m → InF E P.B0 O.Θ) :
    StState E :=
  pathMap (stepF P O) m q ω

/-- The output law of the field stage, integrated: the second-half mean of the path of `stepF` from `(y, 0, 0, 0)`
under `nstepsN P` independent inputs of law `inLawF`. -/
theorem lintegral_olawF_stageF (P : Count.OctParams) (O : ROracle E) {G : E → ℝ≥0∞} (hG : Measurable G) (y : E) :
    ∫⁻ x, G x ∂((stageF P).olawF O y) =
      ∫⁻ ω, G (stageOutN P (pathF P O (nstepsN P) (stageInit y) ω))
        ∂(Measure.pi fun _ : Fin (nstepsN P) => inLawF E O P.B0) := by
  unfold stageF
  rw [lintegral_olawF_andThen_eq _ _ O hG y]
  have h1 : Measurable fun q : StState E => ∫⁻ x, G x ∂((andThen (iter (stageStepF P) (nstepsN P))
      (pure (X := E) (stageOutN P) (measurable_stageOutN P))).olawF O q) :=
    measurable_lintegral_olawF _ O hG
  rw [olawF_pure, lintegral_dirac' _ h1, lintegral_olawF_andThen_eq _ _ O hG]
  have h2 : ∀ q : StState E, ∫⁻ x, G x ∂((pure (X := E) (stageOutN P) (measurable_stageOutN P)).olawF O q) =
      G (stageOutN P q) := fun q => by
    rw [olawF_pure, lintegral_dirac' _ hG]
  simp_rw [h2]
  exact lintegral_olawF_iter_fixedRead O (seedLawF E P.B0) (4 * P.B0) (measurable_stepPtF P)
    (measurable_stepNextF P) (hG.comp (measurable_stageOutN P)) (nstepsN P) (stageInit y)

/-- The output law of the field stage on a measurable set. -/
theorem olawF_stageF_apply (P : Count.OctParams) (O : ROracle E) (y : E) {A : Set E} (hA : MeasurableSet A) :
    (stageF P).olawF O y A = (Measure.pi fun _ : Fin (nstepsN P) => inLawF E O P.B0)
      {ω | stageOutN P (pathF P O (nstepsN P) (stageInit y) ω) ∈ A} := by
  have hm : Measurable fun ω : Fin (nstepsN P) → InF E P.B0 O.Θ =>
      stageOutN P (pathF P O (nstepsN P) (stageInit y) ω) :=
    (measurable_stageOutN P).comp ((measurable_pathMap _ (measurable_stepF P O) _).comp
      (measurable_const.prodMk measurable_id))
  rw [← lintegral_indicator_one hA, lintegral_olawF_stageF P O (measurable_one.indicator hA) y]
  change _ = (Measure.pi fun _ : Fin (nstepsN P) => inLawF E O P.B0)
    ((fun ω => stageOutN P (pathF P O (nstepsN P) (stageInit y) ω)) ⁻¹' A)
  rw [← lintegral_indicator_one (hm hA)]
  rfl

end Stage

end BcoDim.Stage.N3
