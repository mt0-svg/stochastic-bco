/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PRun.LoopMean
public import BcoDim.PRun.Moments
public import BcoDim.Field.PRun.LoopPot
public import BcoDim.Field.PRun.Spec.Run

/-!
# Lemma "Drift" through the loop's machine against a random oracle: the drift and the bill of one stage

The field form of BcoDim/PRun/LoopMean.lean. The loop runs against one random oracle `O : ROracle X` at every round: each
`ecostN N ℓ b` becomes `ecostF O b`, each `olawN N ℓ` becomes `olawF O`, and each hypothesis `StageHypPS`, `StageBillPS`,
`SolveHypPS`, `SolveBillPS` becomes its field form against `O` at the input (BcoDim/Field/PRun/Spec/Run.lean). The loss
needs no measurability. The potentials `phiD`, `phiD1`, the bound `bndD` and the lemmas on the invariant are noise-free:
they are used by name from BcoDim/PRun/LoopMean.lean, and so is `lintegral_indicator_one_le''`.

* `solveQ_driftF`: the solve's step of Lemma "Drift", from the potential after the stage's answer to the next stage.
* `stage_driftF`: the stage's step, the good event failing with probability at most `p_st`.
* `stageM_driftF` (Theorem "The count" (a) through one stage, Lemma "Drift"): the mean potential after the stage is at most `(1 + r) Ψ̂ + c`.
* `stageM_billF` (Theorem "The count" (c) through one stage): the bill of the stage is affine in the potential.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal
open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.PRun

variable {Θ E X : Type} [MeasurableSpace Θ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [Inhabited X] {P : PSParams} {St : Machine X E E}
  {Sv : Machine X (Θ × (E × E)) E} {O : ROracle X} {J : E → ℝ} {gJ : E → E} {S : Set E} {ub xi0 : E}
  {vOp : E → E → E} {θ : Θ}

/-- The solve's step of Lemma "Drift" against the oracle `O`: from the potential after the stage's answer to the potential at
the next stage. -/
lemma solveQ_driftF (hv : P.Valid) (hF : PSFrame P J gJ S ub xi0) (hV : VOpHyp P S ub vOp)
    (hSv : SolveHypPSF P O vOp Sv θ) {j : ℕ} (hj : j < P.N) (t : PState Θ E) :
    (solveQ P Sv).ecostF O (fun _ => 0) t + ∫⁻ s', phiD P θ J ub (j + 1) s' ∂((solveQ P Sv).olawF O t) ≤
      phiD1 P θ J gJ S ub j t := by
  classical
  have hb : Measurable (fun _ : X => (0 : ℝ≥0∞)) := measurable_const
  by_cases hc : InvB P θ ub t ∧ (sdead t = false → sk t = j ∧ ‖sa t‖ ≤ P.aAb)
  swap
  · simp only [phiD1, hc, ↓reduceIte]; exact le_top
  obtain ⟨hI, hcl⟩ := hc
  by_cases htd : sdead t = true
  · refine (solveQ_pot_deadF P Sv hb _ O htd).trans (le_of_eq ?_)
    have h1 : InvB P θ ub t ∧ (sdead t = false → sk t = j + 1) := ⟨hI, fun h => by simp [htd] at h⟩
    have e1 : phiD P θ J ub (j + 1) t = ENNReal.ofReal (psiH P J ub t) := by unfold phiD; rw [ite_eq_left h1]
    have e2 : phiD1 P θ J gJ S ub j t = ENNReal.ofReal (psiH P J ub t) := by
      unfold phiD1; rw [ite_eq_left ⟨hI, hcl⟩, ite_eq_left htd]
    rw [e1, e2]
  have hta : sdead t = false := by simpa using htd
  obtain ⟨hk, ha⟩ := hcl hta
  have hkN : sk t < P.N := hk ▸ hj
  refine (solveQ_pot_liveF P Sv hb _ O hta).trans ?_
  rw [ecostF_zero_bill', zero_add]
  -- the potential after the step
  have hstep : ∀ v, phiD P θ J ub (j + 1) (stepUpd P (t, v)) = ENNReal.ofReal (psiH P J ub (stepUpd P (t, v))) := by
    intro v
    have hI' := invB_stepUpd hv hF hI hkN v
    have h2 : sdead (stepUpd P (t, v)) = false → sk (stepUpd P (t, v)) = j + 1 := by
      intro hd
      unfold stepUpd at hd ⊢
      split_ifs with hv' <;> simp_all [advance, abortRec, sdead, sk]
    unfold phiD; rw [ite_eq_left ⟨hI', h2⟩]
  simp_rw [hstep]
  have hval : phiD1 P θ J gJ S ub j t = ENNReal.ofReal (psiH P J ub t + bndD P J gJ S ub t) := by
    unfold phiD1; rw [ite_eq_left ⟨hI, hcl⟩, ite_eq_right (by simp [hta])]
  rw [hval]
  have hθ : solveIn t = (θ, (sa t, ss t)) := by rw [← hI.θ_eq]; rfl
  rw [hθ]
  set μ := Sv.olawF O (θ, (sa t, ss t))
  have hpsi0 := psiH_nonneg hv hF t
  by_cases hG : StageGood P gJ S (cen P t) (ss t) (sa t)
  · -- the good event: `driftMom`
    have hbnd : bndD P J gJ S ub t = P.K * P.muD := by simp [bndD, hG]
    rw [hbnd]
    obtain ⟨hL2, hmean, hsq⟩ := hSv (sa t) (ss t) ha hI.s_le
    have hsize := hV.size (sa t) (ss t) ha hI.s_le
    have hD0 : 0 ≤ Dst P (sk t) + P.kk * P.Jub := by
      unfold Dst
      have := hv.kk_pos; have := hv.blead_nonneg; have := hv.bSF_nonneg; have := hv.bU_nonneg
      have := hv.Csg_nonneg; have := hv.aAb_ge; have := hv.wA_pos (sk t + 1); have := hv.K_pos
      have := hv.Jub_nonneg
      positivity
    have hq0 : 0 ≤ 3 * P.wA (sk t + 1) / 4 := by have := hv.wA_pos (sk t + 1); positivity
    have h := driftMom E μ (vOp (sa t) (ss t)) (cvec P gJ ub t) (P.cs / P.K) P.dv P.Cv (psiH P J ub t)
      (Dst P (sk t) + P.kk * P.Jub) (3 * P.wA (sk t + 1) / 4) (fun v => psiH P J ub (stepUpd P (t, v))) hL2 hmean
      hsq hv.dv_pos (by unfold PSParams.dv; linarith) hD0 hq0 (fun v => psiH_nonneg hv hF _) ?_
    · refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      have := drift_consts hv hF hI hkN ha hG
      linarith
    · intro v
      rw [psiH_stepUpd]
      split_ifs with hvC
      · have := psiH_advance_good hv hF hV hI ha hG v
        linarith
      · linarith
  · -- off the good event: the crude step on every path
    have hbnd : bndD P J gJ S ub t = P.K ^ 2 * P.cr0 + P.cr1 * psiH P J ub t := by simp [bndD, hG]
    rw [hbnd]
    have hX : 0 ≤ P.K ^ 2 * P.cr0 + P.cr1 * psiH P J ub t :=
      add_nonneg (mul_nonneg (sq_nonneg _) hv.cr0_nonneg) (mul_nonneg hv.cr1_nonneg hpsi0)
    calc ∫⁻ v, ENNReal.ofReal (psiH P J ub (stepUpd P (t, v))) ∂μ
        ≤ ∫⁻ _, ENNReal.ofReal (psiH P J ub t + (P.K ^ 2 * P.cr0 + P.cr1 * psiH P J ub t)) ∂μ := by
          refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
          rw [psiH_stepUpd]
          split_ifs with hvC
          · exact psiH_advance_crude hv hF hI hkN hvC
          · linarith
      _ = ENNReal.ofReal (psiH P J ub t + (P.K ^ 2 * P.cr0 + P.cr1 * psiH P J ub t)) := by
          rw [lintegral_const, measure_univ, mul_one]

omit [MeasurableSpace Θ] [FiniteDimensional ℝ E] [BorelSpace E] [Inhabited X] in
/-- The stage's step of Lemma "Drift" against the oracle `O`: the good event fails with probability at most `p_st`. -/
lemma stage_driftF (hv : P.Valid) (hF : PSFrame P J gJ S ub xi0) (hSt : StageHypPSF P O J gJ S St) {j : ℕ}
    {s : PState Θ E} (hI : InvB P θ ub s) (hal : sdead s = false) (hk : sk s = j) :
    ∫⁻ a, phiD1 P θ J gJ S ub j (setA P (s, a)) ∂(St.olawF O (cen P s)) ≤
      ENNReal.ofReal (1 + P.rD) * ENNReal.ofReal (psiH P J ub s) + ENNReal.ofReal P.cD := by
  classical
  have hpsi0 := psiH_nonneg hv hF s
  set X := P.K ^ 2 * P.cr0 + P.cr1 * psiH P J ub s with hXdef
  have hX : 0 ≤ X := add_nonneg (mul_nonneg (sq_nonneg _) hv.cr0_nonneg) (mul_nonneg hv.cr1_nonneg hpsi0)
  have hKmu : 0 ≤ P.K * P.muD := mul_nonneg hv.K_pos.le hv.muD_nonneg
  set A : Set E := {a | ¬ StageGood P gJ S (cen P s) (ss s) a} with hA
  have hpt : ∀ a, phiD1 P θ J gJ S ub j (setA P (s, a)) ≤
      ENNReal.ofReal (psiH P J ub s + P.K * P.muD) + ENNReal.ofReal X * A.indicator 1 a := by
    intro a
    rcases le_or_gt ‖a‖ P.aAb with ha | ha
    · rw [setA_of_le ha]
      have hI' : InvB P θ ub ((sξ s, ss s, a, sk s, sdead s, sh s, sθ s) : PState Θ E) :=
        ⟨hI.θ_eq, hI.k_le, hI.s_le, hI.ξ_le⟩
      have hc : sdead ((sξ s, ss s, a, sk s, sdead s, sh s, sθ s) : PState Θ E) = false →
          sk ((sξ s, ss s, a, sk s, sdead s, sh s, sθ s) : PState Θ E) = j ∧
            ‖sa ((sξ s, ss s, a, sk s, sdead s, sh s, sθ s) : PState Θ E)‖ ≤ P.aAb := fun _ => ⟨hk, ha⟩
      have hal' : sdead ((sξ s, ss s, a, sk s, sdead s, sh s, sθ s) : PState Θ E) = false := hal
      simp only [phiD1, hI', hc, hal', and_self, ↓reduceIte, Bool.false_eq_true]
      have hp : psiH P J ub ((sξ s, ss s, a, sk s, sdead s, sh s, sθ s) : PState Θ E) = psiH P J ub s := rfl
      rw [hp]
      by_cases hG : StageGood P gJ S (cen P s) (ss s) a
      · have hb : bndD P J gJ S ub ((sξ s, ss s, a, sk s, sdead s, sh s, sθ s) : PState Θ E) = P.K * P.muD := by
          unfold bndD; exact ite_eq_left (show StageGood P gJ S (cen P s) (ss s) a from hG)
        rw [hb]; exact le_self_add
      · have hb : bndD P J gJ S ub ((sξ s, ss s, a, sk s, sdead s, sh s, sθ s) : PState Θ E) = X := by
          unfold bndD; exact ite_eq_right (show ¬ StageGood P gJ S (cen P s) (ss s) a from hG)
        rw [hb, Set.indicator_of_mem (show a ∈ A from hG), Pi.one_apply, mul_one]
        refine (ENNReal.ofReal_add hpsi0 hX).le.trans ?_
        gcongr
        linarith
    · rw [setA_of_lt ha]
      have hI' : InvB P θ ub (abortRec s (sξ s, ss s, a, 0)) := ⟨hI.θ_eq, hI.k_le, hI.s_le, hI.ξ_le⟩
      have hd : sdead (abortRec s (sξ s, ss s, a, 0)) = true := rfl
      have hc : sdead (abortRec s (sξ s, ss s, a, 0)) = false →
          sk (abortRec s (sξ s, ss s, a, 0)) = j ∧ ‖sa (abortRec s (sξ s, ss s, a, 0))‖ ≤ P.aAb := by
        intro h; rw [hd] at h; exact absurd h (by decide)
      simp only [phiD1, hI', hd, ↓reduceIte, psiH_abortRec]
      exact le_add_right (ENNReal.ofReal_le_ofReal (by linarith))
  have hpst := hSt (cen P s) (ss s) (invB_J_cen hv hF hI) hI.s_le
  calc ∫⁻ a, phiD1 P θ J gJ S ub j (setA P (s, a)) ∂(St.olawF O (cen P s))
      ≤ ∫⁻ a, (ENNReal.ofReal (psiH P J ub s + P.K * P.muD) + ENNReal.ofReal X * A.indicator 1 a)
          ∂(St.olawF O (cen P s)) := lintegral_mono hpt
    _ = ENNReal.ofReal (psiH P J ub s + P.K * P.muD) +
          ENNReal.ofReal X * ∫⁻ a, A.indicator 1 a ∂(St.olawF O (cen P s)) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (psiH P J ub s + P.K * P.muD) + ENNReal.ofReal X * ENNReal.ofReal P.pst := by
        gcongr
        exact (lintegral_indicator_one_le'' _ A).trans hpst
    _ = ENNReal.ofReal (1 + P.rD) * ENNReal.ofReal (psiH P J ub s) + ENNReal.ofReal P.cD := by
        have hr : 0 ≤ P.rD := mul_nonneg hv.pst_nonneg hv.cr1_nonneg
        have hc : 0 ≤ P.cD := add_nonneg (mul_nonneg hv.K_pos.le hv.muD_nonneg)
          (mul_nonneg hv.pst_nonneg (mul_nonneg (sq_nonneg _) hv.cr0_nonneg))
        rw [← ENNReal.ofReal_mul hX, ← ENNReal.ofReal_add (by linarith) (mul_nonneg hX hv.pst_nonneg),
          ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (mul_nonneg (by linarith) hpsi0) hc]
        congr 1
        unfold PSParams.rD PSParams.cD
        rw [hXdef]
        ring

/-- Lemma "Drift" through one stage against the oracle `O`: the mean potential after it is at most `(1 + r) Ψ̂ + c`. -/
theorem stageM_driftF (hv : P.Valid) (hF : PSFrame P J gJ S ub xi0) (hV : VOpHyp P S ub vOp)
    (hSt : StageHypPSF P O J gJ S St) (hSv : SolveHypPSF P O vOp Sv θ) {j : ℕ} (hj : j < P.N) (s : PState Θ E) :
    ∫⁻ s', phiD P θ J ub (j + 1) s' ∂((stageM P St Sv).olawF O s) ≤
      ENNReal.ofReal (1 + P.rD) * phiD P θ J ub j s + ENNReal.ofReal P.cD := by
  classical
  have hb : Measurable (fun _ : X => (0 : ℝ≥0∞)) := measurable_const
  have hr1 : ENNReal.ofReal (1 + P.rD) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; linarith [hv.rD_nonneg]
  by_cases hc : InvB P θ ub s ∧ (sdead s = false → sk s = j)
  swap
  · have : phiD P θ J ub j s = ⊤ := by unfold phiD; exact ite_eq_right hc
    rw [this, ENNReal.mul_top hr1, top_add]; exact le_top
  have hval : phiD P θ J ub j s = ENNReal.ofReal (psiH P J ub s) := by unfold phiD; exact ite_eq_left hc
  rw [hval]
  by_cases hd : sdead s = true
  · have h := stageM_pot_skipF P St Sv hb (phiD P θ J ub (j + 1)) O (Or.inl hd)
    rw [ecostF_zero_bill', zero_add] at h
    refine h.trans ?_
    have e : phiD P θ J ub (j + 1) s = ENNReal.ofReal (psiH P J ub s) := by
      unfold phiD; exact ite_eq_left ⟨hc.1, fun h => by rw [hd] at h; exact absurd h (by decide)⟩
    rw [e]
    calc ENNReal.ofReal (psiH P J ub s) ≤ ENNReal.ofReal (1 + P.rD) * ENNReal.ofReal (psiH P J ub s) :=
          le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (by linarith [hv.rD_nonneg]))
      _ ≤ _ := le_self_add
  have hal : sdead s = false := by simpa using hd
  have hk : sk s = j := hc.2 hal
  have hlive : ¬ (sdead s = true ∨ P.N ≤ sk s) := by
    rintro (h | h)
    · exact hd h
    · omega
  have h := stageM_pot_liveF P St Sv hb (phiD P θ J ub (j + 1)) O hlive
  rw [ecostF_zero_bill', ecostF_zero_bill', zero_add, zero_add] at h
  rw [h]
  have h2 := liveM_pot_leF P St Sv hb (Ψ₁ := phiD1 P θ J gJ S ub j) (Ψ' := phiD P θ J ub (j + 1))
    (fun t => solveQ_driftF hv hF hV hSv hj t) s
  rw [ecostF_zero_bill', ecostF_zero_bill', zero_add, zero_add] at h2
  exact h2.trans (stage_driftF hv hF hSt hc.1 hal hk)

/-- The bill of one stage against the oracle `O`: at most `B₀ + B₁ Y_max² + B_sv + (2 B₁/(c_A K²)) Ψ̂`. -/
theorem stageM_billF (hv : P.Valid) (hF : PSFrame P J gJ S ub xi0) {b : X → ℝ≥0∞}
    (hStB : StageBillPSF P O b J St) (hSvB : SolveBillPSF P O b Sv θ) (hb : Measurable b)
    {j : ℕ} (hj : j < P.N) (s : PState Θ E) :
    (stageM P St Sv).ecostF O b s ≤ ENNReal.ofReal (P.B0 + P.B1 * P.Ymax ^ 2 + P.Bsv) +
      ENNReal.ofReal (2 * P.B1 / (P.cA * P.K ^ 2)) * phiD P θ J ub j s := by
  classical
  have hγ : ENNReal.ofReal (2 * P.B1 / (P.cA * P.K ^ 2)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; have := hv.B1_pos; have := hv.cAK_pos; positivity
  by_cases hc : InvB P θ ub s ∧ (sdead s = false → sk s = j)
  swap
  · have : phiD P θ J ub j s = ⊤ := by unfold phiD; exact ite_eq_right hc
    rw [this, ENNReal.mul_top hγ, add_top]; exact le_top
  have hval : phiD P θ J ub j s = ENNReal.ofReal (psiH P J ub s) := by unfold phiD; exact ite_eq_left hc
  rw [hval]
  by_cases hd : sdead s = true
  · have h := stageM_pot_skipF P St Sv hb (fun _ => 0) O (Or.inl hd)
    rw [lintegral_zero, add_zero] at h
    exact h.trans zero_le
  have hal : sdead s = false := by simpa using hd
  have hk : sk s = j := hc.2 hal
  have hlive : ¬ (sdead s = true ∨ P.N ≤ sk s) := by
    rintro (h | h)
    · exact hd h
    · omega
  have h := stageM_pot_liveF P St Sv hb (fun _ => 0) O hlive
  rw [lintegral_zero, lintegral_zero, add_zero, add_zero] at h
  rw [h]
  set bill1 : PState Θ E → ℝ≥0∞ := fun t => if sdead t = true then 0
    else if InvB P θ ub t ∧ ‖sa t‖ ≤ P.aAb then ENNReal.ofReal P.Bsv else ⊤ with hbill1
  have h₁ : ∀ t, (solveQ P Sv).ecostF O b t +
      ∫⁻ s', (fun _ => (0 : ℝ≥0∞)) s' ∂((solveQ P Sv).olawF O t) ≤ bill1 t := by
    intro t
    by_cases htd : sdead t = true
    · refine (solveQ_pot_deadF P Sv hb _ O htd).trans (le_of_eq ?_)
      simp [hbill1, htd]
    have hta : sdead t = false := by simpa using htd
    by_cases ht : InvB P θ ub t ∧ ‖sa t‖ ≤ P.aAb
    swap
    · simp only [hbill1, hta, ht, Bool.false_eq_true, ↓reduceIte]; exact le_top
    refine (solveQ_pot_liveF P Sv hb _ O hta).trans ?_
    rw [lintegral_zero, add_zero]
    have hθ : solveIn t = (θ, (sa t, ss t)) := by rw [← ht.1.θ_eq]; rfl
    rw [hθ]
    refine (hSvB (sa t) (ss t) ht.2 ht.1.s_le).trans (le_of_eq ?_)
    simp only [hbill1, hta, ht, and_self, Bool.false_eq_true, ↓reduceIte]
  have h2 := liveM_pot_leF P St Sv hb (Ψ₁ := bill1) (Ψ' := fun _ => 0) h₁ s
  rw [lintegral_zero, add_zero] at h2
  refine h2.trans ?_
  have hpt : ∀ a, bill1 (setA P (s, a)) ≤ ENNReal.ofReal P.Bsv := by
    intro a
    rcases le_or_gt ‖a‖ P.aAb with ha | ha
    · rw [setA_of_le ha]
      have hI' : InvB P θ ub ((sξ s, ss s, a, sk s, sdead s, sh s, sθ s) : PState Θ E) :=
        ⟨hc.1.θ_eq, hc.1.k_le, hc.1.s_le, hc.1.ξ_le⟩
      have hal' : sdead ((sξ s, ss s, a, sk s, sdead s, sh s, sθ s) : PState Θ E) = false := hal
      have ha' : ‖sa ((sξ s, ss s, a, sk s, sdead s, sh s, sθ s) : PState Θ E)‖ ≤ P.aAb := ha
      simp only [hbill1, hal', hI', ha', and_self, Bool.false_eq_true, ↓reduceIte, le_refl]
    · rw [setA_of_lt ha]
      have hd' : sdead (abortRec s (sξ s, ss s, a, 0)) = true := rfl
      simp only [hbill1, hd', ↓reduceIte]
      exact zero_le
  have hJc := invB_J_cen hv hF hc.1
  calc St.ecostF O b (cen P s) + ∫⁻ a, bill1 (setA P (s, a)) ∂(St.olawF O (cen P s))
      ≤ ENNReal.ofReal (P.B0 + P.B1 * J (cen P s)) + ENNReal.ofReal P.Bsv := by
        gcongr
        · exact hStB (cen P s) hJc
        · calc ∫⁻ a, bill1 (setA P (s, a)) ∂(St.olawF O (cen P s))
              ≤ ∫⁻ _, ENNReal.ofReal P.Bsv ∂(St.olawF O (cen P s)) := lintegral_mono hpt
            _ = ENNReal.ofReal P.Bsv := by rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (P.B0 + P.B1 * P.Ymax ^ 2 + P.Bsv) +
          ENNReal.ofReal (2 * P.B1 / (P.cA * P.K ^ 2)) * ENNReal.ofReal (psiH P J ub s) := by
        have hpsi0 := psiH_nonneg hv hF s
        have hB := hv.B1_pos
        have hg0 : 0 ≤ 2 * P.B1 / (P.cA * P.K ^ 2) := by have := hv.cAK_pos; positivity
        rw [← ENNReal.ofReal_mul hg0, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add]
        · refine ENNReal.ofReal_le_ofReal ?_
          have hJy : J (cen P s) ≤ 2 * J (sξ s) + P.Ymax ^ 2 := by
            have := hF.J_le_two (sξ s) (cen P s)
            have h4 : ‖cen P s - sξ s‖ ^ 2 ≤ P.Ymax ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (invB_cen_le hv hF hc.1) 2
            linarith
          have hJξ := J_xi_le_psiH hv hF s
          have e : 2 * P.B1 / (P.cA * P.K ^ 2) * psiH P J ub s = 2 * P.B1 * (psiH P J ub s / (P.cA * P.K ^ 2)) := by
            ring
          nlinarith
        · have := hv.B0_nonneg; have := hv.Bsv_nonneg; positivity
        · exact mul_nonneg hg0 hpsi0
        · have := hv.B0_nonneg; have := hF.nonneg (cen P s); positivity
        · exact hv.Bsv_nonneg

end BcoDim.PRun
