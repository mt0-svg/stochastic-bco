/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Run
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lemma "Levels of a run" at the solve's parameters

`psRunLevel_of : PSRunSpec → PSRunHypSpec → PSParamPosSpec → PSDPSpec → PSLevelCondSpec → PSRunLevelSpec`. A state
that is not alive is frozen, so `1{alive at n}` is nonincreasing in `n` and `T_j = Σ_{n<N_j} 1{alive at n} ≥
N_j 1{alive at N_j}`; with Lemma "A run at level j"'s exit bound `P(not alive at N_j) ≤ ε_j/(4Δ₀²) ≤ 1/2`, `E T_j ≥ N_j/2`. Then
`BcoDim.Lib.sadLevel` at `ℓ₁ = 2 + ℓ`, `ℓ₂ = ℓ` (`PSDPSpec`), with the kernel's continuity and gradient inequality
(`psM_continuous`, `psM_grad`), `M(0) ≤ B` from (S5), (G_j), and `1/η_j ≤ N_j` (as `log(4Δ₀²/ε_j) ≥ 1 ≥ ω`), gives
the level with the constant of `PSLevelCondSpec`, at most `4 + 3ℓZ₊`.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp

/-- A state that is not alive stays so: `1{alive at n + 1} ≤ 1{alive at n}`. -/
theorem psLive_succ_le {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (P : PSParams)
    (φ : E → ℝ) (i : PSIn E F) (j : ℕ) (ξ : ℕ → E × ℝ × ℝ) (n : ℕ) :
    psLive P φ i j ξ (n + 1) ≤ psLive P φ i j ξ n := by
  unfold psLive
  rcases sadLevel_live_cases (U := Submodule.span ℝ {i.2.2.2.2}) (ρ := P.ρ) (σ := P.σ) (lam := P.lam)
    (Δ0 := P.Δ0) (psState P φ i j ξ n) with ⟨h, hd⟩ | ⟨h, _⟩
  · have e : psState P φ i j ξ (n + 1) = psState P φ i j ξ n := by
      show psNext P φ i j (psState P φ i j ξ n) (ξ n) = _
      unfold psNext
      exact sadLevel_next_dead hd (ξ n)
    rw [e]
  · rw [h]
    exact sadLive_le_one _ _ _ _ _ _

/-- **Lemma "Levels of a run"** at the solve's parameters. -/
theorem psRunLevel_of (hRun : PSRunSpec) (hRH : PSRunHypSpec) (hpos : PSParamPosSpec) (hdp : PSDPSpec)
    (hlc : PSLevelCondSpec) : PSRunLevelSpec := by
  intro E F _ _ _ _ _ _ _ _ _ _ P φ b fs i j νA νB hP hR hd hH hνA hνB hj0 hj1
  obtain ⟨hC, hG, -, -, -, hεK⟩ := psLevels P hP hR j hj0 hj1
  obtain ⟨xs, hxs, hRunH⟩ := hRH E F P φ b fs i j νA νB hP hd hH hνA hνB hC
  obtain ⟨hlam, hρ, hσ, hΔ, hV, hΓ, hΔ16, -, -, -, -, hj⟩ := hpos P hP
  obtain ⟨hε0, hε1, hη0, hηω, hηV⟩ := hj j
  have hm : ‖i.1‖ < P.CE := lt_of_le_of_lt hH.m_le hP.Cm_lt
  have h0 := psCut_zero_mem hP hm i.2.1
  have hφc : Continuous φ := continuousOn_univ.1 (ConvexOn.continuousOn isOpen_univ hH.convex)
  obtain ⟨-, hstm⟩ := psRun_measurable E F P φ i j hP hφc hm
  have hexit := (hRun E F P φ b fs i j νA νB hP hR hd hH hνA hνB hj0 hj1).2
  set N := P.Nst j with hN_def
  set Q := psLaws (E := E) νA νB with hQ
  -- `E T ≥ N/2`
  have hint : ∀ n, Integrable (fun ξ => psLive P φ i j ξ n) (iLaw Q) := fun n =>
    BcoDim.Lib.sadLevel_integrable (hstm n).2 1 fun ξ => by
      unfold psLive
      rcases sadLevel_live_cases (U := Submodule.span ℝ {i.2.2.2.2}) (ρ := P.ρ) (σ := P.σ) (lam := P.lam)
        (Δ0 := P.Δ0) (psState P φ i j ξ n) with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hanti : ∀ ξ, ∀ n ≤ N, psLive P φ i j ξ N ≤ psLive P φ i j ξ n := fun ξ =>
    fun n hn => (antitone_nat_of_succ_le (psLive_succ_le P φ i j ξ)) hn
  have hdeadm : MeasurableSet {ξ | psLive P φ i j ξ N = 0} :=
    (hstm N).2 (measurableSet_singleton 0)
  have hliveN : ∀ ξ, psLive P φ i j ξ N =
      1 - {ξ | psLive P φ i j ξ N = 0}.indicator (fun _ => (1 : ℝ)) ξ := fun ξ => by
    rcases sadLevel_live_cases (U := Submodule.span ℝ {i.2.2.2.2}) (ρ := P.ρ) (σ := P.σ) (lam := P.lam)
      (Δ0 := P.Δ0) (psState P φ i j ξ N) with ⟨h, _⟩ | ⟨h, _⟩
    · have h' : psLive P φ i j ξ N = 0 := h
      have hξ : ξ ∈ {ξ | psLive P φ i j ξ N = 0} := h'
      rw [Set.indicator_of_mem hξ, h']
      norm_num
    · have h' : psLive P φ i j ξ N = 1 := h
      have hξ : ξ ∉ {ξ | psLive P φ i j ξ N = 0} := by
        show ¬ psLive P φ i j ξ N = 0
        rw [h']
        norm_num
      rw [Set.indicator_of_notMem hξ, h']
      norm_num
  have hEN : 1 - P.ε j / (4 * P.Δ0 ^ 2) ≤ ∫ ξ, psLive P φ i j ξ N ∂iLaw Q := by
    have e : ∫ ξ, psLive P φ i j ξ N ∂iLaw Q = 1 - (iLaw Q).real {ξ | psLive P φ i j ξ N = 0} := by
      rw [integral_congr_ae (Filter.Eventually.of_forall hliveN), integral_sub (integrable_const 1)
        ((integrable_const (1 : ℝ)).indicator hdeadm), integral_const, probReal_univ, one_smul]
      rw [integral_indicator_const _ hdeadm, smul_eq_mul, mul_one]
    rw [e]
    have : (iLaw Q).real {ξ | psLive P φ i j ξ N = 0} ≤ P.ε j / (4 * P.Δ0 ^ 2) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hexit
    linarith
  have hsmall : P.ε j / (4 * P.Δ0 ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hT : (N : ℝ) / 2 ≤ ∫ ξ, ∑ n ∈ Finset.range N, psLive P φ i j ξ n ∂iLaw Q := by
    have h1 : ∫ ξ, (N : ℝ) * psLive P φ i j ξ N ∂iLaw Q ≤ ∫ ξ, ∑ n ∈ Finset.range N, psLive P φ i j ξ n ∂iLaw Q := by
      refine integral_mono ((hint N).const_mul _) (integrable_finsetSum _ fun n _ => hint n) fun ξ => ?_
      have h2 : ∑ n ∈ Finset.range N, psLive P φ i j ξ N ≤ ∑ n ∈ Finset.range N, psLive P φ i j ξ n :=
        Finset.sum_le_sum fun n hn => hanti ξ n (Finset.mem_range.1 hn).le
      simpa using h2
    rw [integral_const_mul] at h1
    have h3 : (N : ℝ) * (1 / 2) ≤ (N : ℝ) * ∫ ξ, psLive P φ i j ξ N ∂iLaw Q :=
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
  have hlev := sadLevel E (E × ℝ × ℝ) (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) (psProj P i)
    (psEst P φ i) (psM P φ i.2.2.1) (psGM P φ) P.pen (psDP P) P.B P.b P.ρ P.ω P.lam P.σ (P.η j) P.Δ0 i.2.2.2.1 xs
    Q P.β P.V P.Γ P.βM (1 + (P.ell : ℝ) ^ 2 * P.H1) N (2 + (P.ell : ℝ)) (P.ell : ℝ) h0 hRunH
    (psM_continuous hH) (psM_grad hP hH) hH.level_le hG hΓ.le (fun q hq => (hdp P hP q hq).1)
    (Nat.cast_nonneg _) (fun q hq => (hdp P hP q hq).2) hNη hT
  have hT0 : 0 ≤ ∫ ξ, ∑ n ∈ Finset.range N, psLive P φ i j ξ n ∂iLaw Q := le_trans (by positivity) hT
  exact hlev.trans (mul_le_mul_of_nonneg_right (hlc P j hP hεK) hT0)

end BcoDim.Persp
