/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.OctF
public import BcoDim.Oct30.Model.ParamCount
public import BcoDim.Oct30.Interfaces.Count.OctF
public import BcoDim.Oct30.Model.N3.PSimulate

@[expose] public section

/-!
# Theorem 6.3 of the paper, parametric form

The octave `octM` of OctF.lean written with the parametric machines (`PMachine`), for a stage and an oracle that
read a parameter `θ`: the stage and the oracle enter through `PMachine.ofInput`, the maps of the run through
`PMachine.comap` and `PMachine.pure` with constant first argument, the final stage through `PMachine.const`.
Frozen at `θ`, the machine is `octM` with the stage and the oracle frozen at `θ`
(`octMP_freeze`, by the `freeze` lemmas); so the conclusions of the unparametric octave transfer to `toMachine`.

* `callMP`, `slotMP`, `liveStageP`, `stageMP`, `runMP`, `octMP`: the machines of RunM.lean and OctF.lean, parametric.
* `octFP`: the octave from `(w₀, x₀)` to the returned point.
* the point form: items 1 and 3 of Theorem 6.3 of the paper give it by Markov's inequality on the good event
  `H`: `P(a G < φ(x) - ψ⋆) ≤ P(Hᶜ) + 0.34/a`; item 5 is the bill.
* `octFParamN`: `OctFParamN`, the same machine, through `octFN` and `PMachine.olawN_toMachine`,
  `PMachine.ecostN_toMachine`.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Oct30.Count

open BcoDim.Oct30

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

attribute [local instance] inhabE

lemma measurable_initRun {m : ℕ} : Measurable fun p : E × E => (initRun p.1 p.2 : RunSt E m) := by
  have h1 : Measurable fun p : E × E => gsAddN (fun _ : Fin m => (0 : E)) 0 p.2 :=
    (measurable_gsAddN 0).comp (measurable_const.prodMk measurable_snd)
  have h2 : Measurable fun p : E × E => span0 (m := m) p.2 p.1 :=
    (measurable_gsAddN 1).comp (h1.prodMk measurable_fst)
  exact (measurable_snd.prodMk (measurable_snd.prodMk (measurable_snd.prodMk (measurable_const.prodMk h2)))).prodMk
    measurable_const

section Mach

variable {Θ : Type} [MeasurableSpace Θ] (P : OctParams) (F : FinPar) (St : Machine E (Θ × E) E)
  (O : Machine E (Θ × E) (Bool × E)) (hτ : 0 < P.τ0) {m N : ℕ}

/-- `callM`, parametric. -/
noncomputable def callMP : PMachine Θ E (PeelSt E m N) (PeelSt E m N) :=
  PMachine.bind ((PMachine.ofInput O).comap (fun _ => peelPoint P) ((measurable_peelPoint P hτ).comp measurable_snd))
    (PMachine.pure (fun _ => callUpd) (measurable_callUpd.comp measurable_snd))

/-- `slotM`, parametric. -/
noncomputable def slotMP : PMachine Θ E (PeelSt E m N) (PeelSt E m N) :=
  PMachine.condM (PMachine.pure (fun _ => id) measurable_snd)
    (PMachine.condM (PMachine.pure (fun _ => setDone) (measurable_setDone.comp measurable_snd))
      (PMachine.condM (PMachine.pure (fun _ => setDead) (measurable_setDead.comp measurable_snd)) (callMP P O hτ)
        (A := fun _ => {p : PeelSt E m N | P.Ntot ≤ rcalls (pr p)}) ((measurableSet_cap P).preimage measurable_snd))
      (A := fun _ => {p : PeelSt E m N | P.D * ‖peelPoint P p‖ ≤ P.τ0 / 8})
      ((measurableSet_small P hτ).preimage measurable_snd))
    (A := fun _ => {p : PeelSt E m N | rdead (pr p) = true ∨ pdone p = true})
    (measurableSet_deadOrDone.preimage measurable_snd)

/-- `liveStage`, parametric. -/
noncomputable def liveStageP : PMachine Θ E (RunSt E m) (RunSt E m) :=
  PMachine.bind ((PMachine.ofInput St).comap (fun _ => center P) ((measurable_center P).comp measurable_snd))
    (PMachine.andThen ((PMachine.iterM (slotMP (N := N) P O hτ) N).comap (fun _ => peelInit P)
        ((measurable_peelInit P).comp measurable_snd))
      (PMachine.pure (fun _ => finish P) ((measurable_finish P hτ).comp measurable_snd)))

/-- `stageM`, parametric. -/
noncomputable def stageMP : PMachine Θ E (RunSt E m) (RunSt E m) :=
  PMachine.condM (PMachine.pure (fun _ => id) measurable_snd) (liveStageP (N := N) P St O hτ)
    (A := fun _ => {r : RunSt E m | rdead r = true ∨ P.K ≤ rk r}) ((measurableSet_skip P).preimage measurable_snd)

/-- `runM`, parametric. -/
noncomputable def runMP : PMachine Θ E (RunSt E (P.K + 2)) (RunSt E (P.K + 2)) :=
  PMachine.iterM (stageMP (N := P.Ntot + 1) P St O hτ) P.K

/-- `octM`, parametric. -/
noncomputable def octMP : PMachine Θ E (RunSt E (P.K + 2)) (RunSt E (P.K + 2) × E) :=
  PMachine.andThen (runMP P St O hτ)
    (PMachine.condM (PMachine.const (carryFin P F)) (PMachine.const carryPure)
      (A := fun _ => {r : RunSt E (P.K + 2) | rdead r = false}) (measurableSet_alive.preimage measurable_snd))

/-- The octave of Theorem 6.3 of the paper from `(w₀, x₀)` to the returned point, parametric. -/
noncomputable def octFP : PMachine Θ E (E × E) E :=
  PMachine.andThen
    ((octMP P (finParOct P) St O hτ).comap (fun _ p => initRun p.1 p.2) (measurable_initRun.comp measurable_snd))
    (PMachine.pure (fun _ o => o.2) measurable_snd.snd)

lemma slotMP_freeze (θ : Θ) :
    (slotMP (m := m) (N := N) P O hτ).freeze θ = slotM P (O.comap (Prod.mk θ) measurable_prodMk_left) hτ := by
  simp only [slotMP, callMP, PMachine.freeze_condM, PMachine.freeze_bind, PMachine.freeze_comap,
    PMachine.freeze_ofInput, PMachine.freeze_pure]
  rfl

lemma stageMP_freeze (θ : Θ) :
    (stageMP (m := m) (N := N) P St O hτ).freeze θ =
      stageM (N := N) P (St.comap (Prod.mk θ) measurable_prodMk_left) (O.comap (Prod.mk θ) measurable_prodMk_left)
        hτ := by
  simp only [stageMP, liveStageP, PMachine.freeze_condM, PMachine.freeze_bind, PMachine.freeze_andThen,
    PMachine.freeze_comap, PMachine.freeze_iterM, slotMP_freeze, PMachine.freeze_ofInput, PMachine.freeze_pure]
  rfl

lemma octMP_freeze (θ : Θ) :
    (octMP P F St O hτ).freeze θ =
      octM P F (St.comap (Prod.mk θ) measurable_prodMk_left) (O.comap (Prod.mk θ) measurable_prodMk_left) hτ := by
  simp only [octMP, runMP, PMachine.freeze_andThen, PMachine.freeze_iterM, stageMP_freeze, PMachine.freeze_condM,
    PMachine.freeze_const]
  rfl

lemma octFP_freeze (θ : Θ) :
    (octFP P St O hτ).freeze θ =
      Machine.andThen ((octM P (finParOct P) (St.comap (Prod.mk θ) measurable_prodMk_left)
          (O.comap (Prod.mk θ) measurable_prodMk_left) hτ).comap (fun p : E × E => initRun p.1 p.2) measurable_initRun)
        (Machine.pure (X := E) (fun o : RunSt E (P.K + 2) × E => o.2) measurable_snd) := by
  simp only [octFP, PMachine.freeze_andThen, PMachine.freeze_comap, octMP_freeze, PMachine.freeze_pure]

end Mach

/-! ### The length of the octave -/

lemma iterP_bound {Θ X β : Type} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace β] [Inhabited X]
    (R : PMachine Θ X β β) : ∀ m, (PMachine.iter R m).bound = m * R.bound
  | 0 => (zero_mul _).symm
  | m + 1 => by
    show R.bound + (PMachine.iter R m).bound = (m + 1) * R.bound
    rw [iterP_bound R m]
    ring

lemma iterM_bound_eq {X β : Type} [MeasurableSpace X] [MeasurableSpace β] [Inhabited X] (R : Machine X β β) :
    ∀ m, (iterM R m).bound = m * R.bound
  | 0 => (zero_mul _).symm
  | m + 1 => by
    show R.bound + (iterM R m).bound = (m + 1) * R.bound
    rw [iterM_bound_eq R m]
    ring

section BoundSec

variable {Θ : Type} [MeasurableSpace Θ] (P : OctParams) (St : Machine E (Θ × E) E)
  (O : Machine E (Θ × E) (Bool × E)) (hτ : 0 < P.τ0)

/-- The octave plays at most `K (|St| + (N_tot + 1) |O|) + 2 T` times, `T = finT P` the length of the final
stage. -/
theorem octFP_bound :
    (octFP P St O hτ).bound = P.K * (St.bound + (P.Ntot + 1) * O.bound) + 2 * finT P := by
  have hslot : (slotMP (m := P.K + 2) (N := P.Ntot + 1) P O hτ).bound = O.bound := by
    show max 0 (max 0 (max 0 (O.bound + 0))) = O.bound
    simp
  have hstage : (stageMP (m := P.K + 2) (N := P.Ntot + 1) P St O hτ).bound =
      St.bound + (P.Ntot + 1) * O.bound := by
    show max 0 (St.bound + ((PMachine.iter (slotMP (m := P.K + 2) (N := P.Ntot + 1) P O hτ) (P.Ntot + 1)).bound
      + 0)) = _
    rw [iterP_bound, hslot]
    simp
  have hrun : (runMP P St O hτ).bound = P.K * (St.bound + (P.Ntot + 1) * O.bound) := by
    show (PMachine.iter (stageMP (N := P.Ntot + 1) P St O hτ) P.K).bound = _
    rw [iterP_bound, hstage]
  have hfin : (carryFin (E := E) (m := P.K + 2) P (finParOct P)).bound = 2 * finT P := by
    show (iterM (pairM (E := E) (finParOct P) P) (finParOct P).T).bound + 0 + 0 = _
    rw [iterM_bound_eq]
    show finT P * 2 + 0 + 0 = 2 * finT P
    ring
  show (runMP P St O hτ).bound + max (carryFin (E := E) (m := P.K + 2) P (finParOct P)).bound 0 + 0 = _
  rw [hrun, hfin]
  simp

end BoundSec

/-- **Theorem 6.3 of the paper**, parametric form under every noise of the class N3 (`OctFParamN`): the machine of
`(octFP P St O hτ).toMachine`, built before the loss and the noise; `octFN` at each `N ∈ noiseN3`. -/
theorem octFParamN : OctFParamN := by
  intro E _ _ _ _ _ P hτ Θ _ St O
  refine ⟨(octFP P St O hτ).toMachine, (octFP_bound P St O hτ).le, ?_⟩
  intro θ φ ψs v x0 w0 Kout Dir pst δL co hR hFr hS hSt hO hDir hOc Nz hNz
  set St' := St.comap (Prod.mk θ) measurable_prodMk_left with hSt'
  set O' := O.comap (Prod.mk θ) measurable_prodMk_left with hO'
  have H : OctHypN P φ ψs v x0 w0 Kout Dir pst δL St' O' := ⟨hR, hFr, hS, hSt, hO, hDir⟩
  have hOc' : ∀ Nz ∈ noiseN3, ∀ g, O'.ecostN Nz φ (octBill φ ψs) g ≤ co := fun Nz hNz g => by
    rw [hO', Machine.ecostN_comap]; exact hOc Nz hNz g
  obtain ⟨h1, -, h3, -, h5⟩ := octFN H hτ hOc' hNz
  have hφ := H.base.measurable_φ
  have hb : Measurable (octBill φ ψs) := ENNReal.measurable_ofReal.comp (hφ.sub_const _)
  have hfz := octFP_freeze P St O hτ θ
  refine ⟨fun a ha => ?_, ?_⟩
  · have hA : MeasurableSet {x : E | a * P.G < φ x - ψs} := measurableSet_lt measurable_const (hφ.sub_const _)
    rw [PMachine.olawN_toMachine, hfz, Machine.olawN_andThen_pure hφ _ measurable_snd _ hA, Machine.olawN_comap]
    set μ := (octM P (finParOct P) St' O' hτ).olawN Nz φ (initRun w0 x0)
    set Hg := octGood P φ ψs x0 v
    have hHm : MeasurableSet Hg := measurableSet_runEnd H.base.measurable_Φ
    have hG := hR.pos_G
    have haG : 0 < a * P.G := mul_pos ha hG
    set S := {o : RunSt E (P.K + 2) × E | o.1 ∈ Hg ∧ a * P.G < φ o.2 - ψs} with hSdef
    have hSm : MeasurableSet S :=
      (measurable_fst hHm).inter (measurableSet_lt measurable_const ((hφ.comp measurable_snd).sub_const ψs))
    have hsub : (fun o : RunSt E (P.K + 2) × E => o.2) ⁻¹' {x | a * P.G < φ x - ψs} ⊆
        {o | o.1 ∉ Hg} ∪ S := by
      intro o ho
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at ho
      by_cases h : o.1 ∈ Hg
      · exact Or.inr ⟨h, ho⟩
      · exact Or.inl h
    have hlam : 0 ≤ (finParOct P).lam := by
      show 0 ≤ P.G / (100 * P.R ^ 2)
      positivity
    set g : RunSt E (P.K + 2) × E → ℝ≥0∞ := {o : RunSt E (P.K + 2) × E | o.1 ∈ Hg}.indicator
      (fun o => ENNReal.ofReal (φ o.2 - ψs + (finParOct P).lam / 2 * ‖o.2 - rx o.1‖ ^ 2)) with hgdef
    have hpt : ∀ o, S.indicator (fun _ => ENNReal.ofReal (a * P.G)) o ≤ g o := by
      intro o
      by_cases ho : o ∈ S
      · rw [Set.indicator_of_mem ho, hgdef,
          Set.indicator_of_mem (show o ∈ {o : RunSt E (P.K + 2) × E | o.1 ∈ Hg} from ho.1)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := ho.2
        have : 0 ≤ (finParOct P).lam / 2 * ‖o.2 - rx o.1‖ ^ 2 := by positivity
        linarith
      · rw [Set.indicator_of_notMem ho]
        exact zero_le
    have hS1 : ENNReal.ofReal (a * P.G) * μ S ≤ ENNReal.ofReal (0.34 * P.G) := by
      calc ENNReal.ofReal (a * P.G) * μ S = ∫⁻ o, S.indicator (fun _ => ENNReal.ofReal (a * P.G)) o ∂μ :=
            (lintegral_indicator_const hSm _).symm
        _ ≤ ∫⁻ o, g o ∂μ := lintegral_mono hpt
        _ ≤ ENNReal.ofReal (0.34 * P.G) * μ {o | o.1 ∈ Hg} := h3
        _ ≤ ENNReal.ofReal (0.34 * P.G) * 1 := by gcongr; exact prob_le_one
        _ = ENNReal.ofReal (0.34 * P.G) := mul_one _
    have hS2 : μ S ≤ ENNReal.ofReal (0.34 / a) := by
      have hne : ENNReal.ofReal (a * P.G) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact haG
      have e : ENNReal.ofReal (0.34 / a) = ENNReal.ofReal (0.34 * P.G) / ENNReal.ofReal (a * P.G) := by
        rw [← ENNReal.ofReal_div_of_pos haG]
        congr 1
        field_simp
      rw [e, ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact hS1
    calc μ ((fun o : RunSt E (P.K + 2) × E => o.2) ⁻¹' {x | a * P.G < φ x - ψs})
        ≤ μ ({o | o.1 ∉ Hg} ∪ S) := measure_mono hsub
      _ ≤ μ {o | o.1 ∉ Hg} + μ S := measure_union_le _ _
      _ ≤ (P.K * ENNReal.ofReal pst + P.Ntot * ENNReal.ofReal δL) + ENNReal.ofReal (0.34 / a) := add_le_add h1 hS2
  · rw [PMachine.ecostN_toMachine, hfz, Machine.ecostN_andThen_pure hφ hb, Machine.ecostN_comap]
    exact h5

end BcoDim.Oct30.Count
