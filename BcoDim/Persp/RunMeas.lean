/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Spec.Tele
public import BcoDim.Persp.ReadMeas
public import BcoDim.Lib.StochApprox.IChain
public import BcoDim.Lib.StochApprox.Saddle.RunMeas
public import BcoDim.Lib.StochApprox.Saddle.ProjLip

/-!
# A run of the solve is measurable in its inputs

The transition of the run is `sadNext` with the projection `psProj`, which is the exact projection on the cut
when `‖m‖ < C_E` and so continuous (the cut is closed and convex and contains `0`), and the read `psEst`, which is
measurable as `psReadObs` composed with the continuous oracle. The states are the iterates of a measurable
transition, and the output and the liveness are measurable functions of a state.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

open BcoDim.Lib

namespace BcoDim.Persp

/-- The standing hypotheses give `0 ≤ CK K`, `0 < ρ` and `0 < λ`. -/
theorem psRunMeas_aux_pos (P : PSParams) (hV : P.Valid) :
    0 ≤ P.CK * (P.K : ℝ) ∧ 0 < P.ρ ∧ 0 < P.lam := by
  have hK8 : (8 : ℝ) ≤ (P.K : ℝ) := by exact_mod_cast hV.K_ge
  have hKpos : (0 : ℝ) < (P.K : ℝ) := by linarith
  refine ⟨mul_nonneg (by linarith [hV.CK_ge]) hKpos.le, ?_, ?_⟩
  · unfold PSParams.ρ
    exact div_pos hV.cρ_pos (pow_pos hKpos 2)
  · unfold PSParams.lam
    exact div_pos one_pos hKpos

/-- The cut of a frame is convex. -/
theorem psRunMeas_aux_cut_convex (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (P : PSParams) (m : F) (L : E →L[ℝ] F) :
    Convex ℝ (psCut P m L) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · calc ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (P.CK * P.K) + b * (P.CK * P.K) := by gcongr; exacts [hx.1, hy.1]
      _ = P.CK * P.K := by rw [← add_mul, hab, one_mul]
  · have hm' : m = a • m + b • m := by rw [← add_smul, hab, one_smul]
    have e : m + L (P.R • (a • x + b • y)) = a • (m + L (P.R • x)) + b • (m + L (P.R • y)) := by
      calc m + L (P.R • (a • x + b • y))
            = m + (a • L (P.R • x) + b • L (P.R • y)) := by
              rw [smul_add, smul_comm P.R a x, smul_comm P.R b y, map_add, map_smul L a (P.R • x),
                map_smul L b (P.R • y)]
        _ = (a • m + b • m) + (a • L (P.R • x) + b • L (P.R • y)) := by rw [← hm']
        _ = _ := by module
    rw [e]
    calc ‖a • (m + L (P.R • x)) + b • (m + L (P.R • y))‖
        ≤ a * ‖m + L (P.R • x)‖ + b * ‖m + L (P.R • y)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * P.CE + b * P.CE := by gcongr; exacts [hx.2, hy.2]
      _ = P.CE := by rw [← add_mul, hab, one_mul]

/-- The cut of a frame is closed. -/
theorem psRunMeas_aux_cut_closed (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (P : PSParams) (m : F) (L : E →L[ℝ] F) :
    IsClosed (psCut P m L) := by
  have h1 : IsClosed {w : E | ‖w‖ ≤ P.CK * P.K} := isClosed_le continuous_norm continuous_const
  have h2 : IsClosed {w : E | ‖m + L (P.R • w)‖ ≤ P.CE} :=
    isClosed_le (continuous_const.add (L.continuous.comp (continuous_const_smul P.R))).norm continuous_const
  exact h1.inter h2

/-- The cut of a frame contains `0` when the centre lies strictly inside the physical radius. -/
theorem psRunMeas_aux_zero_mem (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (P : PSParams) (m : F) (L : E →L[ℝ] F)
    (hK0 : 0 ≤ P.CK * (P.K : ℝ)) (hm : ‖m‖ < P.CE) : (0 : E) ∈ psCut P m L := by
  refine ⟨?_, ?_⟩
  · rw [norm_zero]
    exact hK0
  · rw [smul_zero, map_zero, add_zero]
    exact hm.le

/-- The projection of a run is continuous when the centre lies strictly inside the physical radius. -/
theorem psRunMeas_aux_proj (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (P : PSParams)
    (i : PSIn E F) (hK0 : 0 ≤ P.CK * (P.K : ℝ)) (hρ : 0 < P.ρ) (hlam : 0 < P.lam) (hi : ‖i.1‖ < P.CE) :
    Measurable (psProj P i) := by
  have hc : Continuous (sadProj (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) P.ρ P.lam) :=
    BcoDim.Lib.sadProj_continuous E (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) P.ρ P.lam
      (psRunMeas_aux_cut_closed E F P i.1 i.2.1) (psRunMeas_aux_cut_convex E F P i.1 i.2.1)
      (psRunMeas_aux_zero_mem E F P i.1 i.2.1 hK0 hi) hρ hlam
  have heq : psProj P i = sadProj (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) P.ρ P.lam := by
    funext y
    unfold psProj
    simp only [hi, ↓reduceIte]
  rw [heq]
  exact hc.measurable

/-- The penalty `P(q) = q²/2 + q^ℓ` is measurable. -/
theorem psRunMeas_aux_pen (P : PSParams) : Measurable P.pen := by
  have hc : Continuous fun q : ℝ => q ^ 2 / 2 + q ^ P.ell := by fun_prop
  exact hc.measurable

/-- The derivative of the penalty is measurable. -/
theorem psRunMeas_aux_dP (P : PSParams) : Measurable (psDP P) := by
  have hc : Continuous fun q : ℝ => q + (P.ell : ℝ) * q ^ (P.ell - 1) := by fun_prop
  exact hc.measurable

/-- The read of a run is jointly measurable in the state and the step's input. -/
theorem psRunMeas_aux_est (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (P : PSParams)
    (φ : E → ℝ) (i : PSIn E F) (hφ : Continuous φ) :
    Measurable fun p : (E × ℝ × ℝ) × (E × ℝ × ℝ) => psEst P φ i p.1 p.2 := by
  have hF : Measurable fun q : (ℝ × E × E) × (E × ℝ × ℝ) =>
      psReadObs P q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2.1 q.2.2.2 := psReadObs_measurable E P
  have h1 : Measurable fun p : (E × ℝ × ℝ) × (E × ℝ × ℝ) => p.1.2.1 := by fun_prop
  have hinv : Measurable fun p : (E × ℝ × ℝ) × (E × ℝ × ℝ) => p.1.2.1⁻¹ := measurable_inv.comp h1
  have hw : Measurable fun p : (E × ℝ × ℝ) × (E × ℝ × ℝ) => p.1.2.1⁻¹ • p.1.1 :=
    hinv.smul (by fun_prop)
  have hW : Measurable fun p : (E × ℝ × ℝ) × (E × ℝ × ℝ) => p.2.1 := by fun_prop
  have hYp1 : Measurable fun p : (E × ℝ × ℝ) × (E × ℝ × ℝ) => p.2.2.1 := by fun_prop
  have hYm1 : Measurable fun p : (E × ℝ × ℝ) × (E × ℝ × ℝ) => p.2.2.2 := by fun_prop
  have hA : Measurable fun p : (E × ℝ × ℝ) × (E × ℝ × ℝ) =>
      P.R • (p.1.2.1⁻¹ • p.1.1) + (1 / 2 : ℝ) • p.2.1 :=
    (hw.const_smul P.R).add (hW.const_smul (1 / 2 : ℝ))
  have hB : Measurable fun p : (E × ℝ × ℝ) × (E × ℝ × ℝ) =>
      P.R • (p.1.2.1⁻¹ • p.1.1) - (1 / 2 : ℝ) • p.2.1 :=
    (hw.const_smul P.R).sub (hW.const_smul (1 / 2 : ℝ))
  have hφm : Measurable φ := hφ.measurable
  have hYp : Measurable fun p : (E × ℝ × ℝ) × (E × ℝ × ℝ) =>
      φ (P.R • (p.1.2.1⁻¹ • p.1.1) + (1 / 2 : ℝ) • p.2.1) + p.2.2.1 := by
    have h0 := (hφm.comp hA).add hYp1
    exact h0
  have hYm : Measurable fun p : (E × ℝ × ℝ) × (E × ℝ × ℝ) =>
      φ (P.R • (p.1.2.1⁻¹ • p.1.1) - (1 / 2 : ℝ) • p.2.1) + p.2.2.2 := by
    have h0 := (hφm.comp hB).add hYm1
    exact h0
  have hc1 : Measurable fun _ : (E × ℝ × ℝ) × (E × ℝ × ℝ) => i.2.2.1 := measurable_const
  have hc2 : Measurable fun _ : (E × ℝ × ℝ) × (E × ℝ × ℝ) => i.2.2.2.2 := measurable_const
  have hG : Measurable fun p : (E × ℝ × ℝ) × (E × ℝ × ℝ) =>
      ((i.2.2.1, i.2.2.2.2, p.1.2.1⁻¹ • p.1.1),
        (p.2.1, φ (P.R • (p.1.2.1⁻¹ • p.1.1) + (1 / 2 : ℝ) • p.2.1) + p.2.2.1,
          φ (P.R • (p.1.2.1⁻¹ • p.1.1) - (1 / 2 : ℝ) • p.2.1) + p.2.2.2)) := by
    have h0 := (hc1.prodMk (hc2.prodMk hw)).prodMk (hW.prodMk (hYp.prodMk hYm))
    exact h0
  have h0 := hF.comp hG
  exact h0

/-- The transition of a run is measurable in the state and the step's input. -/
theorem psRunMeas_aux_next (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (P : PSParams)
    (φ : E → ℝ) (i : PSIn E F) (j : ℕ) (hproj : Measurable (psProj P i))
    (hest : Measurable fun p : (E × ℝ × ℝ) × (E × ℝ × ℝ) => psEst P φ i p.1 p.2) :
    Measurable fun p : (E × ℝ × ℝ) × (E × ℝ × ℝ) => psNext P φ i j p.1 p.2 := by
  have h0 := BcoDim.Lib.measurable_sadNext (Submodule.span ℝ {i.2.2.2.2}) (est := psEst P φ i) hproj hest
    (psRunMeas_aux_pen P) (psRunMeas_aux_dP P) P.B P.b P.ρ P.ω P.lam P.σ (P.η j) P.Δ0 i.2.2.2.1
  exact h0

/-- The state of a run after `n` steps is measurable in the inputs. -/
theorem psRunMeas_aux_state (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (P : PSParams)
    (φ : E → ℝ) (i : PSIn E F) (j : ℕ)
    (hnext : Measurable fun p : (E × ℝ × ℝ) × (E × ℝ × ℝ) => psNext P φ i j p.1 p.2) (n : ℕ) :
    Measurable fun ξ : ℕ → E × ℝ × ℝ => psState P φ i j ξ n := by
  have hc : Measurable fun ξ : ℕ → E × ℝ × ℝ => ((BcoDim.Lib.sadStart P.lam : E × ℝ × ℝ), ξ) :=
    measurable_const.prodMk measurable_id
  have h0 := (BcoDim.Lib.iChain_measurable (E × ℝ × ℝ) (E × ℝ × ℝ) (psNext P φ i j) hnext n).comp hc
  exact h0

/-- A run of the solve at a level is measurable in its inputs: its output, its states and its liveness. -/
theorem psRun_measurable : PSRunMeasSpec := by
  intro E F _ _ _ _ _ _ _ _ _ _ P φ i j hV hφ hi
  obtain ⟨hK0, hρ, hlam⟩ := psRunMeas_aux_pos P hV
  have hproj : Measurable (psProj P i) := psRunMeas_aux_proj E F P i hK0 hρ hlam hi
  have hest : Measurable fun p : (E × ℝ × ℝ) × (E × ℝ × ℝ) => psEst P φ i p.1 p.2 :=
    psRunMeas_aux_est E F P φ i hφ
  have hnext := psRunMeas_aux_next E F P φ i j hproj hest
  refine ⟨?_, fun n => ⟨psRunMeas_aux_state E F P φ i j hnext n, ?_⟩⟩
  · have h0 := (BcoDim.Lib.measurable_sadOut (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.lam P.σ P.Δ0 i.2.2.2.1).comp
      (psRunMeas_aux_state E F P φ i j hnext (P.Nst j))
    exact h0
  · have h0 := (BcoDim.Lib.measurable_sadLive (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.lam P.σ P.Δ0).comp
      (psRunMeas_aux_state E F P φ i j hnext n)
    exact h0

end BcoDim.Persp
