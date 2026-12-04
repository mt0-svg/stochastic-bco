/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.RunFail
public import BcoDim.Count.Bill.Stage
public import BcoDim.Count.FirstOrderCont

@[expose] public section

/-!
# The run's guarantee (`RunSpec`, the events lemma and the output lemma on the run)

The output of `runM` is bad (`Φ(x) - f⋆ > c_out G`) with probability at most `K p_st + 2δ + K p_v + δ_T` under every
noise of the class N3. The failure potential of RunFail.lean, read at the zero bill, runs through the machine stage
by stage (`runPot`: `fail0` at the start of a stage, `⊤` off the states the run reaches after `j` stages), call by call
inside a stage (`fail1` after the tilt, `fail2` after the stage), by the potential lemmas of Bill/Stage.lean. At the
end, a bad output means a failure: an aborted run has failed (`one_le_fail0_of_dead`), and a run through its `K`
stages whose records meet their events and the ledgers ends at `Φ(x_K) - f⋆ ≤ c_out G` (the induction,
the output lemma).
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace ENNReal
open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Count.Run

section Main

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {C : CountParams} {Φ : E → ℝ} {grad : E → E} {M : E → ℝ} {gradM : E → E} {fs : ℝ}
  {o u x0 : E}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma ecostN_zero_bill {ι α : Type} [MeasurableSpace ι] [MeasurableSpace α] (Mc : Machine E ι α) (N : NoiseSeq)
    (φ : E → ℝ) (i : ι) : Mc.ecostN N φ (fun _ => 0) i = 0 := by
  simp [Machine.ecostN, Machine.cost]

attribute [local instance] inhab

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The mean of any function under a Dirac mass is at most its value there (the function need not be measurable). -/
lemma lintegral_dirac_le' {α : Type} [MeasurableSpace α] (f : α → ℝ≥0∞) (a : α) :
    ∫⁻ x, f x ∂(Measure.dirac a) ≤ f a := by
  obtain ⟨g, hg, hgle, hgeq⟩ := exists_measurable_le_lintegral_eq (Measure.dirac a) f
  rw [hgeq, lintegral_dirac' a hg]
  exact hgle a

variable (C grad M gradM o u x0)

/-- The failure potential after `j` stages of the run: `fail0` at a state that has aborted or reached stage `j`,
`⊤` elsewhere. -/
noncomputable def runPot (j : ℕ) (s : RS E) : ℝ≥0∞ := by
  classical
  exact if sdead s = true ∨ sk s = j then fail0 C grad M gradM o u x0 j s else ⊤

/-- The failure potential after the tilt of stage `j`. -/
noncomputable def runPot1 (j : ℕ) (t : RS E) : ℝ≥0∞ := by
  classical
  exact if Inv1 C x0 o t ∧ sk t = j then fail1 C grad M gradM o u x0 j t else ⊤

/-- The failure potential after the stage of stage `j`. -/
noncomputable def runPot2 (j : ℕ) (t : RS E) : ℝ≥0∞ := by
  classical
  exact if sdead t = true then fail0 C grad M gradM o u x0 j t
    else if Inv2 C x0 o t ∧ sk t = j then fail2 C grad M gradM o u x0 j t else ⊤

variable {C grad M gradM o u x0}

/-- One stage of the run does not raise the failure potential's mean. -/
lemma stageM_runPot (hP : C.toPeelParams.Valid) (hC : C.Valid) (hF : RunFrame C Φ grad M gradM fs o u x0)
    {St : Machine E E E} {Tm : Machine E (E × Fam E) E} {Sv : Machine E (E × Fam E × E × E) E} {φ : E → ℝ}
    (hφ : Measurable φ) (hSt : StageHyp C φ Φ fs grad M o u St) (hT : TiltHyp C φ gradM o Tm)
    (hSv : SolveHyp C φ M o Sv) {j : ℕ} (hj : j < C.K) {N : NoiseSeq} (hN : N ∈ noiseN3) (s : RS E) :
    (stageM C St Tm Sv).ecostN N φ (fun _ => 0) s +
      ∫⁻ s', runPot C grad M gradM o u x0 (j + 1) s' ∂((stageM C St Tm Sv).olawN N φ s) ≤
      runPot C grad M gradM o u x0 j s := by
  classical
  have hb : Measurable (fun _ : E => (0 : ℝ≥0∞)) := measurable_const
  by_cases hd : sdead s = true
  · refine (stageM_pot_skip C St Tm Sv hφ hb _ N (Or.inl hd)).trans (le_of_eq ?_)
    simp only [runPot, hd, true_or, ↓reduceIte]
    rfl
  have hal : sdead s = false := by simpa using hd
  by_cases hk : sk s = j
  swap
  · have : runPot C grad M gradM o u x0 j s = ⊤ := by simp [runPot, hal, hk]
    rw [this]; exact le_top
  by_cases hs : Inv0 C x0 o s
  swap
  · have : runPot C grad M gradM o u x0 j s = ⊤ := by
      simp only [runPot, hk, or_true, ↓reduceIte, fail0, hs]
    rw [this]; exact le_top
  have hlive : ¬ (sdead s = true ∨ C.K ≤ sk s) := by
    rintro (h | h)
    · exact hd h
    · omega
  rw [stageM_pot_live C St Tm Sv hφ hb _ N hlive]
  have h₂ : ∀ N' ∈ noiseN3, ∀ t, (solveQ C Sv).ecostN N' φ (fun _ => 0) t +
      ∫⁻ s', runPot C grad M gradM o u x0 (j + 1) s' ∂((solveQ C Sv).olawN N' φ t) ≤
      runPot2 C grad M gradM o u x0 j t := by
    intro N' hN' t
    by_cases htd : sdead t = true
    · refine (solveQ_pot_dead C Sv hφ hb _ N' htd).trans (le_of_eq ?_)
      simp only [runPot, runPot2, htd, true_or, ↓reduceIte]
      rfl
    have hta : sdead t = false := by simpa using htd
    by_cases h2 : Inv2 C x0 o t ∧ sk t = j
    swap
    · have : runPot2 C grad M gradM o u x0 j t = ⊤ := by simp [runPot2, hta, h2]
      rw [this]; exact le_top
    refine (solveQ_pot_live C Sv hφ hb _ N' hta).trans ?_
    rw [ecostN_zero_bill, zero_add]
    have hpt : ∀ w, runPot C grad M gradM o u x0 (j + 1) (stepUpd C (t, w)) =
        fail0 C grad M gradM o u x0 (sk t + 1) (stepUpd C (t, w)) := by
      intro w
      have hc : sdead (stepUpd C (t, w)) = true ∨ sk (stepUpd C (t, w)) = j + 1 := by
        unfold stepUpd
        split_ifs
        · right; show sk t + 1 = j + 1; rw [h2.2]
        · left; rfl
      simp only [runPot, hc, ↓reduceIte]
      rfl
    simp_rw [hpt]
    have := fail2_solve hP hC hF hSv hN' h2.1
    rw [h2.2] at this
    refine this.trans (le_of_eq ?_)
    simp only [runPot2, hta, h2, and_self, ↓reduceIte, Bool.false_eq_true]
  have h₁ : ∀ N' ∈ noiseN3, ∀ t, St.ecostN N' φ (fun _ => 0) (center C t) +
      ∫⁻ g, runPot2 C grad M gradM o u x0 j (setGh C (t, g)) ∂(St.olawN N' φ (center C t)) ≤
      runPot1 C grad M gradM o u x0 j t := by
    intro N' hN' t
    by_cases h1 : Inv1 C x0 o t ∧ sk t = j
    swap
    · have : runPot1 C grad M gradM o u x0 j t = ⊤ := by simp only [runPot1, h1, ↓reduceIte]
      rw [this]; exact le_top
    rw [ecostN_zero_bill, zero_add]
    have hpt : ∀ g, runPot2 C grad M gradM o u x0 j (setGh C (t, g)) =
        fail2 C grad M gradM o u x0 (sk t) (setGh C (t, g)) := by
      intro g
      by_cases hg : ‖g‖ ≤ C.amax
      · have he : setGh C (t, g) = (t.1, t.2.1, (sc t, g), t.2.2.2) := by simp [setGh, hg]
        have h2 := inv2_setGh h1.1 hg
        rw [he] at h2 ⊢
        have hal2 : sdead ((t.1, t.2.1, (sc t, g), t.2.2.2) : RS E) = false := h2.inv1.alive
        have hk2 : sk ((t.1, t.2.1, (sc t, g), t.2.2.2) : RS E) = j := h1.2
        simp only [runPot2, hal2, h2, hk2, and_self, ↓reduceIte, Bool.false_eq_true]
        rw [h1.2]
      · obtain ⟨h0, hdd⟩ := inv0_setGh_abort h1.1 (not_le.1 hg)
        have hn2 : ¬ (Inv2 C x0 o (setGh C (t, g)) ∧ sk (setGh C (t, g)) = sk t) := fun h2 => by
          rw [h2.1.inv1.alive] at hdd; exact Bool.false_ne_true hdd
        simp only [runPot2, hdd, ↓reduceIte, fail2, hn2]
        rfl
    simp_rw [hpt]
    have := fail1_stage hP hC hF hSt hN' h1.1
    refine this.trans (le_of_eq ?_)
    simp only [runPot1, h1, and_self, ↓reduceIte]
  refine (liveM_pot_le C St Tm Sv hφ hb h₂ h₁ hN s).trans ?_
  rw [ecostN_zero_bill, zero_add]
  have hpt : ∀ c, runPot1 C grad M gradM o u x0 j (setTilt C (s, c)) =
      fail1 C grad M gradM o u x0 (sk s) (setTilt C (s, c)) := by
    intro c
    have hcl : 0 ≤ C.κf / C.lam ∧ 0 ≤ C.clip * C.η ∧ C.κf / C.lam * (C.clip * C.η) ≤ C.cmax := by
      have hlam := lam_pos hP; have hκ := κf_pos hP
      refine ⟨div_nonneg hκ.le hlam.le, mul_nonneg hC.clip_nonneg hP.η_pos.le, le_of_eq ?_⟩
      show C.κf / C.lam * (C.clip * C.η) = C.τ0 / (C.CB * C.h) * (C.clip * C.η)
      congr 1
      show C.Ap * C.n / C.h / (C.Ap * C.n * C.CB / C.τ0) = C.τ0 / (C.CB * C.h)
      have := hP.Ap_pos; have := hP.CB_pos; have := hP.τ0_pos; have := hP.h_pos
      have hn : (0 : ℝ) < C.n := by exact_mod_cast hP.pos_n
      field_simp
    have h1 : Inv1 C x0 o (setTilt C (s, c)) ∧ sk (setTilt C (s, c)) = j :=
      ⟨inv1_setTilt hcl hs hal (by rw [hk]; exact hj) c, hk⟩
    simp only [runPot1, h1, and_self, ↓reduceIte]
    rw [hk]
  simp_rw [hpt]
  refine (fail0_tilt hP hC hF hT hN hs hal (by rw [hk]; exact hj)).trans (le_of_eq ?_)
  simp only [runPot, hk, or_true, ↓reduceIte]

omit [MeasurableSpace E] [BorelSpace E] in
/-- At the run's end a bad output means a failure. -/
lemma indicator_bad_le_runPot (hP : C.toPeelParams.Valid) (hC : C.Valid) (hF : RunFrame C Φ grad M gradM fs o u x0)
    (s : RS E) :
    (outOf ⁻¹' {x | C.cout * C.G < Φ x - fs}).indicator 1 s ≤ runPot C grad M gradM o u x0 C.K s := by
  classical
  by_cases hbad : s ∈ outOf ⁻¹' {x | C.cout * C.G < Φ x - fs}
  swap
  · rw [Set.indicator_of_notMem hbad]; exact zero_le
  rw [Set.indicator_of_mem hbad, Pi.one_apply]
  by_cases hc : sdead s = true ∨ sk s = C.K
  swap
  · simp only [runPot, hc, ↓reduceIte]; exact le_top
  by_cases hs : Inv0 C x0 o s
  swap
  · simp only [runPot, hc, ↓reduceIte, fail0, hs]; exact le_top
  simp only [runPot, hc, ↓reduceIte]
  by_cases hd : sdead s = true
  · exact one_le_fail0_of_dead hP hC hF hs hd C.K
  have hal : sdead s = false := by simpa using hd
  have hk : sk s = C.K := hc.resolve_left hd
  have hA : ¬ AllOK C grad M gradM o u (sh s) (nrec s) := by
    intro hA
    rw [nrec_of_alive hal] at hA
    have hrec : ∀ j < sk s, RecOK C x0 o (sh s) j := fun j hj =>
      hs.recs j (by rw [nrec_of_alive hal]; exact hj)
    have := (allOK_path hP hC hF hs.k_le hrec hA).2.2.2 hk
    rw [← hs.x_eq] at this
    have hout : outOf s = sx s := by simp [outOf, hal]
    have hb : C.cout * C.G < Φ (outOf s) - fs := hbad
    rw [hout] at hb
    exact absurd this (not_le.2 hb)
  have h1 := one_le_of_not_allOK hP hC (by rw [nrec_of_alive hal]; exact hs.k_le) hA
  rw [fail0_eq hs]
  exact h1.trans (add_le_add (le_add_right le_rfl) le_rfl)

end Main

end BcoDim.Count.Run

namespace BcoDim.Count

open Run

attribute [local instance] inhab

/-- The run's guarantee (`RunSpec`). -/
theorem run_spec : RunSpec := by
  intro C E _ _ _ _ _ hP hC St Tm Sv φ Φ M grad gradM fs o u x0 hφ hF hSt hT hSv N hN
  have hb : Measurable (fun _ : E => (0 : ℝ≥0∞)) := measurable_const
  have hΦ : Continuous Φ := firstOrder_continuous E Φ grad _ hF.smooth
  set B : Set E := {x | C.cout * C.G < Φ x - fs}
  have hB : MeasurableSet B := measurableSet_lt measurable_const (hΦ.measurable.sub_const _)
  rw [runM, Machine.olawN_pure_andThen hφ measurable_init _ _ hB,
    Machine.olawN_andThen_pure hφ _ measurable_outOf _ hB]
  have hpre : MeasurableSet (outOf ⁻¹' B : Set (RS E)) := measurable_outOf hB
  rw [← lintegral_indicator_one hpre]
  have hseq := Machine.seqM_pot_le shiftClosed_noiseN3 hφ hb (fun _ => stageM C St Tm Sv)
    (Ψ := runPot C grad M gradM o u x0) 0 hN (init (x0, o)) C.K
    fun j _ hj N' hN' s => stageM_runPot hP hC hF hφ hSt hT hSv (by omega) hN' s
  simp only [zero_add] at hseq
  have h0 : (Machine.seqM (fun _ => stageM C St Tm Sv) 0).ecostN N φ (fun _ => 0) (init (x0, o)) +
      ∫⁻ s, runPot C grad M gradM o u x0 0 s ∂((Machine.seqM (fun _ => stageM C St Tm Sv) 0).olawN N φ
        (init (x0, o))) ≤ runPot C grad M gradM o u x0 0 (init (x0, o)) := by
    rw [Machine.seqM, Machine.ecostN_pure, Machine.olawN_pure, zero_add]
    exact lintegral_dirac_le' _ _
  have hend : ∫⁻ s, (outOf ⁻¹' B).indicator 1 s ∂((stagesM C St Tm Sv C.K).olawN N φ (init (x0, o))) ≤
      ∫⁻ s, runPot C grad M gradM o u x0 C.K s
        ∂((Machine.seqM (fun _ => stageM C St Tm Sv) C.K).olawN N φ (init (x0, o))) :=
    lintegral_mono fun s => indicator_bad_le_runPot hP hC hF s
  have hinit : runPot C grad M gradM o u x0 0 (init (x0, o)) ≤
      ENNReal.ofReal (C.K * C.pst + 2 * C.δc + C.K * C.pv + C.δT) := by
    have hc : sdead (init (x0, o) : RS E) = true ∨ sk (init (x0, o) : RS E) = 0 := Or.inr rfl
    simp only [runPot, hc, ↓reduceIte]
    exact fail0_init_le hP hC
  exact hend.trans (le_add_self.trans (hseq.trans (h0.trans hinit)))

end BcoDim.Count
