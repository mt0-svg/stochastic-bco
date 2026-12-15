/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Persp.RunHyp
public import BcoDim.Persp.RunLevel

/-!
# Lemma "A run at level j" and Lemma "Levels of a run" at the solve's parameters, against a random oracle

The field forms of BcoDim/Persp/Run.lean and BcoDim/Persp/RunLevel.lean: `psRunF_of : PSRunHypSpecF → ... →
PSRunSpecF` and `psRunLevelF_of : PSRunSpecF → PSRunHypSpecF → ... → PSRunLevelSpecF`. The proofs are those of the
N3 run, Lemma "Mean square of a run", Lemma "Exit of a run" and LEVEL of the abstract run (generic in the step input) applied at the step input
`(W, θ₊, θ₋)` with the one law `N(0, I) ⊗ O.P ⊗ O.P`; the run's measurability comes from `psRunF_measurable`, with no
continuity of the mean.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp

/-- **Lemma "A run at level j"** at the solve's parameters. -/
theorem psRunF_of (hRH : PSRunHypSpecF) (hpos : PSParamPosSpec) (hms : PSMSCondSpec) (hex : PSExitCondSpec) :
    PSRunSpecF := by
  intro E F _ _ _ _ _ _ _ _ _ _ P O φ b fs i j hP hR hd hH hO hj0 hj1
  obtain ⟨hC, hG, hX, hD, hB, -⟩ := psLevels P hP hR j hj0 hj1
  obtain ⟨xs, hxs, hRun⟩ := hRH E F P O φ b fs i j hP hd hH hO hC
  obtain ⟨hlam, hρ, hσ, hΔ, hV, hΓ, hΔ16, -, -, -, -, hj⟩ := hpos P hP
  obtain ⟨hε0, hε1, hη0, hηω, hηV⟩ := hj j
  have hm : ‖i.1‖ < P.CE := lt_of_le_of_lt hH.m_le hP.Cm_lt
  have h0 := psCut_zero_mem hP hm i.2.1
  obtain ⟨hlp, hexp, hcond⟩ := hex P j hP hG hX hD
  -- the exit
  have hexit := sadExit E (E × O.Θ × O.Θ) (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) (psProj P i)
    (psEstF P O i) (psM P φ i.2.2.1) (psGM P φ) P.pen (psDP P) P.B P.b P.ρ P.ω P.lam P.σ (P.η j) P.Δ0 i.2.2.2.1 xs
    (psLawsF O) P.β P.V P.Γ P.βM (1 + (P.ell : ℝ) ^ 2 * P.H1) (P.Nst j) (Real.log (4 * P.Δ0 ^ 2 / P.ε j))
    h0 hRun hG hΓ hV hlp hcond
  rw [hexp] at hexit
  refine ⟨?_, hexit⟩
  -- the mean square on the alive event
  have hmsq := sadMS E (E × O.Θ × O.Θ) (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) (psProj P i)
    (psEstF P O i) (psM P φ i.2.2.1) (psGM P φ) P.pen (psDP P) P.B P.b P.ρ P.ω P.lam P.σ (P.η j) P.Δ0 i.2.2.2.1 xs
    (psLawsF O) P.β P.V P.Γ P.βM (1 + (P.ell : ℝ) ^ 2 * P.H1) h0 hRun (P.Nst j)
  have hms' := hms P j hP hB
  -- the output error, pointwise
  obtain ⟨-, hstm⟩ := psRunF_measurable E F P O i j hP hm
  set U := Submodule.span ℝ {i.2.2.2.2} with hU
  have hv : psV P φ i = Uᗮ.starProjection xs.1 + U.starProjection i.2.2.2.1 := by
    unfold psV perspV perspOut
    rw [← hxs]
  have hD0 : sadNormSq U P.ρ P.σ (sadStart P.lam - xs) ≤ P.Δ0 ^ 2 := hRun.xs_start
  set dead : Set (ℕ → E × O.Θ × O.Θ) := {ξ | psLiveF P O i j ξ (P.Nst j) = 0} with hdead
  have hpt : ∀ ξ, ENNReal.ofReal (‖psRunOutF P O i j ξ - psV P φ i‖ ^ 2) ≤
      ENNReal.ofReal (psLiveF P O i j ξ (P.Nst j) *
        sadNormSq U P.ρ P.σ (psStateF P O i j ξ (P.Nst j) - xs)) +
      dead.indicator (fun _ => ENNReal.ofReal (P.Δ0 ^ 2)) ξ := by
    intro ξ
    have he := psRun_out_err U hρ.le hσ.le P.lam P.Δ0 i.2.2.2.1 xs (psStateF P O i j ξ (P.Nst j))
    rw [hv]
    change ENNReal.ofReal (‖sadOut U P.ρ P.lam P.σ P.Δ0 i.2.2.2.1 (psStateF P O i j ξ (P.Nst j)) -
      (Uᗮ.starProjection xs.1 + U.starProjection i.2.2.2.1)‖ ^ 2) ≤ _
    rcases sadLevel_live_cases (U := U) (ρ := P.ρ) (σ := P.σ) (lam := P.lam) (Δ0 := P.Δ0)
      (psStateF P O i j ξ (P.Nst j)) with ⟨h, _⟩ | ⟨h, _⟩
    · have hξ : ξ ∈ dead := h
      rw [Set.indicator_of_mem hξ]
      rw [h] at he
      simp only [zero_mul, sub_zero, one_mul, zero_add] at he
      have h1 : ‖sadOut U P.ρ P.lam P.σ P.Δ0 i.2.2.2.1 (psStateF P O i j ξ (P.Nst j)) -
          (Uᗮ.starProjection xs.1 + U.starProjection i.2.2.2.1)‖ ^ 2 ≤ P.Δ0 ^ 2 := he.trans hD0
      calc ENNReal.ofReal (‖sadOut U P.ρ P.lam P.σ P.Δ0 i.2.2.2.1 (psStateF P O i j ξ (P.Nst j)) -
            (Uᗮ.starProjection xs.1 + U.starProjection i.2.2.2.1)‖ ^ 2)
          ≤ ENNReal.ofReal (P.Δ0 ^ 2) := ENNReal.ofReal_le_ofReal h1
        _ ≤ _ := le_add_self
    · rw [h] at he
      simp only [one_mul, sub_self, zero_mul, add_zero] at he
      have h2 : psLiveF P O i j ξ (P.Nst j) = 1 := h
      rw [h2, one_mul]
      exact (ENNReal.ofReal_le_ofReal he).trans le_self_add
  have hfm : Measurable fun ξ : ℕ → E × O.Θ × O.Θ => ENNReal.ofReal (psLiveF P O i j ξ (P.Nst j) *
      sadNormSq U P.ρ P.σ (psStateF P O i j ξ (P.Nst j) - xs)) :=
    ENNReal.measurable_ofReal.comp (((hstm (P.Nst j)).2).mul
      ((continuous_sadNormSq U P.ρ P.σ).measurable.comp (((hstm (P.Nst j)).1).sub_const xs)))
  calc ∫⁻ ξ, ENNReal.ofReal (‖psRunOutF P O i j ξ - psV P φ i‖ ^ 2) ∂iLaw (psLawsF O)
      ≤ ∫⁻ ξ, (ENNReal.ofReal (psLiveF P O i j ξ (P.Nst j) *
          sadNormSq U P.ρ P.σ (psStateF P O i j ξ (P.Nst j) - xs)) +
          dead.indicator (fun _ => ENNReal.ofReal (P.Δ0 ^ 2)) ξ) ∂iLaw (psLawsF O) := lintegral_mono hpt
    _ = ∫⁻ ξ, ENNReal.ofReal (psLiveF P O i j ξ (P.Nst j) *
          sadNormSq U P.ρ P.σ (psStateF P O i j ξ (P.Nst j) - xs)) ∂iLaw (psLawsF O) +
        ∫⁻ ξ, dead.indicator (fun _ => ENNReal.ofReal (P.Δ0 ^ 2)) ξ ∂iLaw (psLawsF O) :=
          lintegral_add_left hfm _
    _ ≤ ENNReal.ofReal (3 * P.ε j / 4) + ENNReal.ofReal (P.Δ0 ^ 2) * ENNReal.ofReal (P.ε j / (4 * P.Δ0 ^ 2)) := by
          gcongr
          · exact hmsq.trans (ENNReal.ofReal_le_ofReal hms')
          · exact (lintegral_indicator_const_le _ _).trans (by gcongr; exact hexit)
    _ = ENNReal.ofReal (P.ε j) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          field_simp
          ring

/-- A state that is not alive stays so: `1{alive at n + 1} ≤ 1{alive at n}`. -/
theorem psLiveF_succ_le {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (P : PSParams)
    (O : ROracle E) (i : PSIn E F) (j : ℕ) (ξ : ℕ → E × O.Θ × O.Θ) (n : ℕ) :
    psLiveF P O i j ξ (n + 1) ≤ psLiveF P O i j ξ n := by
  unfold psLiveF
  rcases sadLevel_live_cases (U := Submodule.span ℝ {i.2.2.2.2}) (ρ := P.ρ) (σ := P.σ) (lam := P.lam)
    (Δ0 := P.Δ0) (psStateF P O i j ξ n) with ⟨h, hd⟩ | ⟨h, _⟩
  · have e : psStateF P O i j ξ (n + 1) = psStateF P O i j ξ n := by
      show psNextF P O i j (psStateF P O i j ξ n) (ξ n) = _
      unfold psNextF
      exact sadLevel_next_dead hd (ξ n)
    rw [e]
  · rw [h]
    exact sadLive_le_one _ _ _ _ _ _

/-- **Lemma "Levels of a run"** at the solve's parameters. -/
theorem psRunLevelF_of (hRun : PSRunSpecF) (hRH : PSRunHypSpecF) (hpos : PSParamPosSpec) (hdp : PSDPSpec)
    (hlc : PSLevelCondSpec) : PSRunLevelSpecF := by
  intro E F _ _ _ _ _ _ _ _ _ _ P O φ b fs i j hP hR hd hH hO hj0 hj1
  obtain ⟨hC, hG, -, -, -, hεK⟩ := psLevels P hP hR j hj0 hj1
  obtain ⟨xs, hxs, hRunH⟩ := hRH E F P O φ b fs i j hP hd hH hO hC
  obtain ⟨hlam, hρ, hσ, hΔ, hV, hΓ, hΔ16, -, -, -, -, hj⟩ := hpos P hP
  obtain ⟨hε0, hε1, hη0, hηω, hηV⟩ := hj j
  have hm : ‖i.1‖ < P.CE := lt_of_le_of_lt hH.m_le hP.Cm_lt
  have h0 := psCut_zero_mem hP hm i.2.1
  obtain ⟨-, hstm⟩ := psRunF_measurable E F P O i j hP hm
  have hexit := (hRun E F P O φ b fs i j hP hR hd hH hO hj0 hj1).2
  set N := P.Nst j with hN_def
  set Q := psLawsF O with hQ
  -- `E T ≥ N/2`
  have hint : ∀ n, Integrable (fun ξ => psLiveF P O i j ξ n) (iLaw Q) := fun n =>
    BcoDim.Lib.sadLevel_integrable (hstm n).2 1 fun ξ => by
      unfold psLiveF
      rcases sadLevel_live_cases (U := Submodule.span ℝ {i.2.2.2.2}) (ρ := P.ρ) (σ := P.σ) (lam := P.lam)
        (Δ0 := P.Δ0) (psStateF P O i j ξ n) with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hanti : ∀ ξ, ∀ n ≤ N, psLiveF P O i j ξ N ≤ psLiveF P O i j ξ n := fun ξ =>
    fun n hn => (antitone_nat_of_succ_le (psLiveF_succ_le P O i j ξ)) hn
  have hdeadm : MeasurableSet {ξ | psLiveF P O i j ξ N = 0} :=
    (hstm N).2 (measurableSet_singleton 0)
  have hliveN : ∀ ξ, psLiveF P O i j ξ N =
      1 - {ξ | psLiveF P O i j ξ N = 0}.indicator (fun _ => (1 : ℝ)) ξ := fun ξ => by
    rcases sadLevel_live_cases (U := Submodule.span ℝ {i.2.2.2.2}) (ρ := P.ρ) (σ := P.σ) (lam := P.lam)
      (Δ0 := P.Δ0) (psStateF P O i j ξ N) with ⟨h, _⟩ | ⟨h, _⟩
    · have h' : psLiveF P O i j ξ N = 0 := h
      have hξ : ξ ∈ {ξ | psLiveF P O i j ξ N = 0} := h'
      rw [Set.indicator_of_mem hξ, h']
      norm_num
    · have h' : psLiveF P O i j ξ N = 1 := h
      have hξ : ξ ∉ {ξ | psLiveF P O i j ξ N = 0} := by
        show ¬ psLiveF P O i j ξ N = 0
        rw [h']
        norm_num
      rw [Set.indicator_of_notMem hξ, h']
      norm_num
  have hEN : 1 - P.ε j / (4 * P.Δ0 ^ 2) ≤ ∫ ξ, psLiveF P O i j ξ N ∂iLaw Q := by
    have e : ∫ ξ, psLiveF P O i j ξ N ∂iLaw Q = 1 - (iLaw Q).real {ξ | psLiveF P O i j ξ N = 0} := by
      rw [integral_congr_ae (Filter.Eventually.of_forall hliveN), integral_sub (integrable_const 1)
        ((integrable_const (1 : ℝ)).indicator hdeadm), integral_const, probReal_univ, one_smul]
      rw [integral_indicator_const _ hdeadm, smul_eq_mul, mul_one]
    rw [e]
    have : (iLaw Q).real {ξ | psLiveF P O i j ξ N = 0} ≤ P.ε j / (4 * P.Δ0 ^ 2) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hexit
    linarith
  have hsmall : P.ε j / (4 * P.Δ0 ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hT : (N : ℝ) / 2 ≤ ∫ ξ, ∑ n ∈ Finset.range N, psLiveF P O i j ξ n ∂iLaw Q := by
    have h1 : ∫ ξ, (N : ℝ) * psLiveF P O i j ξ N ∂iLaw Q ≤ ∫ ξ, ∑ n ∈ Finset.range N, psLiveF P O i j ξ n ∂iLaw Q := by
      refine integral_mono ((hint N).const_mul _) (integrable_finsetSum _ fun n _ => hint n) fun ξ => ?_
      have h2 : ∑ n ∈ Finset.range N, psLiveF P O i j ξ N ≤ ∑ n ∈ Finset.range N, psLiveF P O i j ξ n :=
        Finset.sum_le_sum fun n hn => hanti ξ n (Finset.mem_range.1 hn).le
      simpa using h2
    rw [integral_const_mul] at h1
    have h3 : (N : ℝ) * (1 / 2) ≤ (N : ℝ) * ∫ ξ, psLiveF P O i j ξ N ∂iLaw Q :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  refine ⟨hT, ?_⟩
  -- Lemma "Levels of a run"
  have hlog : 1 ≤ Real.log (4 * P.Δ0 ^ 2 / P.ε j) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h1 := Real.exp_one_lt_three
    have h2 : 64 ≤ 4 * P.Δ0 ^ 2 / P.ε j := by
      rw [le_div_iff₀ hε0]
      nlinarith
    linarith
  have hNη : 1 / P.η j ≤ (N : ℝ) := by
    have h1 : Real.log (4 * P.Δ0 ^ 2 / P.ε j) / (P.ω * P.η j) ≤ (N : ℝ) := Nat.le_ceil _
    have h2 : 1 / P.η j ≤ Real.log (4 * P.Δ0 ^ 2 / P.ε j) / (P.ω * P.η j) := by
      rw [div_le_div_iff₀ hη0 (by have := hP.ω_pos; positivity)]
      have := hP.ω_le
      nlinarith
    linarith
  have hlev := sadLevel E (E × O.Θ × O.Θ) (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) (psProj P i)
    (psEstF P O i) (psM P φ i.2.2.1) (psGM P φ) P.pen (psDP P) P.B P.b P.ρ P.ω P.lam P.σ (P.η j) P.Δ0 i.2.2.2.1 xs
    Q P.β P.V P.Γ P.βM (1 + (P.ell : ℝ) ^ 2 * P.H1) N (2 + (P.ell : ℝ)) (P.ell : ℝ) h0 hRunH
    (psM_continuous hH) (psM_grad hP hH) hH.level_le hG hΓ.le (fun q hq => (hdp P hP q hq).1)
    (Nat.cast_nonneg _) (fun q hq => (hdp P hP q hq).2) hNη hT
  have hT0 : 0 ≤ ∫ ξ, ∑ n ∈ Finset.range N, psLiveF P O i j ξ n ∂iLaw Q := le_trans (by positivity) hT
  exact hlev.trans (mul_le_mul_of_nonneg_right (hlc P j hP hεK) hT0)

end BcoDim.Persp
