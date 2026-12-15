/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Spec.RunParams
public import BcoDim.Persp.Levels
public import BcoDim.Persp.SadExit
public import BcoDim.Persp.RunMeas
public import BcoDim.Persp.Kernel
public import BcoDim.Lib.StochApprox.Saddle.Level
public import Mathlib.Analysis.Convex.Continuous

/-!
# Lemma "A run at level j" at the solve's parameters

`psRun_of : PSRunHypSpec → PSParamPosSpec → PSMSCondSpec → PSExitCondSpec → PSRunSpec`. At a level
`j₀ ≤ j ≤ j₁` the conditions (C_j), (G_j), (X_j), (D_j), (B_j) hold (`psLevels`); the run meets `SadRunHyp` at a
saddle point `x⋆` whose `(p, z)` part is the minimiser of problem (1) (`PSRunHypSpec`). Lemma "Mean square of a run" at `N_j` gives
`E[1{alive} ‖x_N - x⋆‖²_𝓜] ≤ 3ε_j/4` (`PSMSCondSpec`), Lemma "Exit of a run" at `λ' = log(4Δ₀²/ε_j)` gives
`P(not alive at N_j) ≤ ε_j/(4Δ₀²)` (`PSExitCondSpec`). The output error is at most `‖x_N - x⋆‖²_𝓜` on the alive event
(`v_j - v = Π_V(p_N - p⋆)`) and `‖Π_V p⋆‖² ≤ ‖x₀ - x⋆‖²_𝓜 ≤ Δ₀²` off it (`v_j - v = -Π_V p⋆`), so
`E |v_j - v|² ≤ 3ε_j/4 + Δ₀² ε_j/(4Δ₀²) = ε_j`.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp

/-- The output error of a run: `‖v_N - v‖² ≤ 1_N ‖x_N - x⋆‖²_𝓜 + (1 - 1_N) ‖x₀ - x⋆‖²_𝓜`. -/
theorem psRun_out_err {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (U : Submodule ℝ E)
    [U.HasOrthogonalProjection] {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (lam Δ0 : ℝ) (a : E) (xs y : E × ℝ × ℝ) :
    ‖sadOut U ρ lam σ Δ0 a y - (Uᗮ.starProjection xs.1 + U.starProjection a)‖ ^ 2 ≤
      sadLive U ρ lam σ Δ0 y * sadNormSq U ρ σ (y - xs) +
        (1 - sadLive U ρ lam σ Δ0 y) * sadNormSq U ρ σ (sadStart lam - xs) := by
  have key : ∀ v : E × ℝ × ℝ, ‖Uᗮ.starProjection v.1‖ ^ 2 ≤ sadNormSq U ρ σ v := fun v => by
    unfold sadNormSq
    have := mul_nonneg hρ (sq_nonneg ‖U.starProjection v.1‖)
    have := mul_nonneg hσ (sq_nonneg v.2.2)
    nlinarith [sq_nonneg v.2.1]
  by_cases hal : sadNormSq U ρ σ (y - sadStart lam) ≤ (3 * Δ0) ^ 2
  · rw [sadLive_of_alive U hal]
    unfold sadOut
    simp only [hal, ↓reduceIte, one_mul, sub_self, zero_mul, add_zero]
    have e : Uᗮ.starProjection y.1 + U.starProjection a - (Uᗮ.starProjection xs.1 + U.starProjection a) =
        Uᗮ.starProjection (y - xs).1 := by
      rw [Prod.fst_sub, map_sub]
      abel
    rw [e]
    exact key _
  · rw [sadLive_of_dead U hal]
    unfold sadOut
    simp only [hal, ↓reduceIte, zero_mul, zero_add, sub_zero, one_mul]
    have e : U.starProjection a - (Uᗮ.starProjection xs.1 + U.starProjection a) =
        Uᗮ.starProjection (sadStart lam - xs).1 := by
      rw [Prod.fst_sub, map_sub]
      simp only [sadStart, map_zero]
      abel
    rw [e]
    exact key _

/-- `0` lies in the cut when `‖m‖ < C_E`. -/
theorem psCut_zero_mem {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {P : PSParams} (hP : P.Valid) {m : F} (hm : ‖m‖ < P.CE) (L : E →L[ℝ] F) :
    (0 : E) ∈ psCut P m L := by
  show ‖(0 : E)‖ ≤ P.CK * P.K ∧ ‖m + L (P.R • (0 : E))‖ ≤ P.CE
  refine ⟨?_, ?_⟩
  · rw [norm_zero]
    exact mul_nonneg (by linarith [hP.CK_ge]) (Nat.cast_nonneg _)
  · rw [smul_zero, map_zero, add_zero]
    exact hm.le

/-- **Lemma "A run at level j"** at the solve's parameters. -/
theorem psRun_of (hRH : PSRunHypSpec) (hpos : PSParamPosSpec) (hms : PSMSCondSpec) (hex : PSExitCondSpec) :
    PSRunSpec := by
  intro E F _ _ _ _ _ _ _ _ _ _ P φ b fs i j νA νB hP hR hd hH hνA hνB hj0 hj1
  obtain ⟨hC, hG, hX, hD, hB, -⟩ := psLevels P hP hR j hj0 hj1
  obtain ⟨xs, hxs, hRun⟩ := hRH E F P φ b fs i j νA νB hP hd hH hνA hνB hC
  obtain ⟨hlam, hρ, hσ, hΔ, hV, hΓ, hΔ16, -, -, -, -, hj⟩ := hpos P hP
  obtain ⟨hε0, hε1, hη0, hηω, hηV⟩ := hj j
  have hm : ‖i.1‖ < P.CE := lt_of_le_of_lt hH.m_le hP.Cm_lt
  have h0 := psCut_zero_mem hP hm i.2.1
  obtain ⟨hlp, hexp, hcond⟩ := hex P j hP hG hX hD
  -- the exit
  have hexit := sadExit E (E × ℝ × ℝ) (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) (psProj P i)
    (psEst P φ i) (psM P φ i.2.2.1) (psGM P φ) P.pen (psDP P) P.B P.b P.ρ P.ω P.lam P.σ (P.η j) P.Δ0 i.2.2.2.1 xs
    (psLaws νA νB) P.β P.V P.Γ P.βM (1 + (P.ell : ℝ) ^ 2 * P.H1) (P.Nst j) (Real.log (4 * P.Δ0 ^ 2 / P.ε j))
    h0 hRun hG hΓ hV hlp hcond
  rw [hexp] at hexit
  refine ⟨?_, hexit⟩
  -- the mean square on the alive event
  have hmsq := sadMS E (E × ℝ × ℝ) (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) (psProj P i)
    (psEst P φ i) (psM P φ i.2.2.1) (psGM P φ) P.pen (psDP P) P.B P.b P.ρ P.ω P.lam P.σ (P.η j) P.Δ0 i.2.2.2.1 xs
    (psLaws νA νB) P.β P.V P.Γ P.βM (1 + (P.ell : ℝ) ^ 2 * P.H1) h0 hRun (P.Nst j)
  have hms' := hms P j hP hB
  -- the output error, pointwise
  have hφc : Continuous φ := continuousOn_univ.1 (ConvexOn.continuousOn isOpen_univ hH.convex)
  obtain ⟨-, hstm⟩ := psRun_measurable E F P φ i j hP hφc hm
  set U := Submodule.span ℝ {i.2.2.2.2} with hU
  have hv : psV P φ i = Uᗮ.starProjection xs.1 + U.starProjection i.2.2.2.1 := by
    unfold psV perspV perspOut
    rw [← hxs]
  have hD0 : sadNormSq U P.ρ P.σ (sadStart P.lam - xs) ≤ P.Δ0 ^ 2 := hRun.xs_start
  set dead : Set (ℕ → E × ℝ × ℝ) := {ξ | psLive P φ i j ξ (P.Nst j) = 0} with hdead
  have hpt : ∀ ξ, ENNReal.ofReal (‖psRunOut P φ i j ξ - psV P φ i‖ ^ 2) ≤
      ENNReal.ofReal (psLive P φ i j ξ (P.Nst j) *
        sadNormSq U P.ρ P.σ (psState P φ i j ξ (P.Nst j) - xs)) +
      dead.indicator (fun _ => ENNReal.ofReal (P.Δ0 ^ 2)) ξ := by
    intro ξ
    have he := psRun_out_err U hρ.le hσ.le P.lam P.Δ0 i.2.2.2.1 xs (psState P φ i j ξ (P.Nst j))
    rw [hv]
    change ENNReal.ofReal (‖sadOut U P.ρ P.lam P.σ P.Δ0 i.2.2.2.1 (psState P φ i j ξ (P.Nst j)) -
      (Uᗮ.starProjection xs.1 + U.starProjection i.2.2.2.1)‖ ^ 2) ≤ _
    rcases sadLevel_live_cases (U := U) (ρ := P.ρ) (σ := P.σ) (lam := P.lam) (Δ0 := P.Δ0)
      (psState P φ i j ξ (P.Nst j)) with ⟨h, _⟩ | ⟨h, _⟩
    · have hξ : ξ ∈ dead := h
      rw [Set.indicator_of_mem hξ]
      rw [h] at he
      simp only [zero_mul, sub_zero, one_mul, zero_add] at he
      have h1 : ‖sadOut U P.ρ P.lam P.σ P.Δ0 i.2.2.2.1 (psState P φ i j ξ (P.Nst j)) -
          (Uᗮ.starProjection xs.1 + U.starProjection i.2.2.2.1)‖ ^ 2 ≤ P.Δ0 ^ 2 := he.trans hD0
      calc ENNReal.ofReal (‖sadOut U P.ρ P.lam P.σ P.Δ0 i.2.2.2.1 (psState P φ i j ξ (P.Nst j)) -
            (Uᗮ.starProjection xs.1 + U.starProjection i.2.2.2.1)‖ ^ 2)
          ≤ ENNReal.ofReal (P.Δ0 ^ 2) := ENNReal.ofReal_le_ofReal h1
        _ ≤ _ := le_add_self
    · rw [h] at he
      simp only [one_mul, sub_self, zero_mul, add_zero] at he
      have h2 : psLive P φ i j ξ (P.Nst j) = 1 := h
      rw [h2, one_mul]
      exact (ENNReal.ofReal_le_ofReal he).trans le_self_add
  have hfm : Measurable fun ξ : ℕ → E × ℝ × ℝ => ENNReal.ofReal (psLive P φ i j ξ (P.Nst j) *
      sadNormSq U P.ρ P.σ (psState P φ i j ξ (P.Nst j) - xs)) :=
    ENNReal.measurable_ofReal.comp (((hstm (P.Nst j)).2).mul
      ((continuous_sadNormSq U P.ρ P.σ).measurable.comp (((hstm (P.Nst j)).1).sub_const xs)))
  calc ∫⁻ ξ, ENNReal.ofReal (‖psRunOut P φ i j ξ - psV P φ i‖ ^ 2) ∂iLaw (psLaws νA νB)
      ≤ ∫⁻ ξ, (ENNReal.ofReal (psLive P φ i j ξ (P.Nst j) *
          sadNormSq U P.ρ P.σ (psState P φ i j ξ (P.Nst j) - xs)) +
          dead.indicator (fun _ => ENNReal.ofReal (P.Δ0 ^ 2)) ξ) ∂iLaw (psLaws νA νB) := lintegral_mono hpt
    _ = ∫⁻ ξ, ENNReal.ofReal (psLive P φ i j ξ (P.Nst j) *
          sadNormSq U P.ρ P.σ (psState P φ i j ξ (P.Nst j) - xs)) ∂iLaw (psLaws νA νB) +
        ∫⁻ ξ, dead.indicator (fun _ => ENNReal.ofReal (P.Δ0 ^ 2)) ξ ∂iLaw (psLaws νA νB) :=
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

end BcoDim.Persp
