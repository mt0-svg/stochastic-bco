/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.RunLevel
public import BcoDim.Solve.OracleGauss

/-!
# The bill of the reads of one run

`psRunBill_of : PSRunLevelSpec → PSRunHypSpec → PSParamPosSpec → PSDPSpec → PSRunBillSpec`. A read at `w` plays
`R w ± W/2`, each billed at most `φ - f⋆` (S2); in mean over the direction both plays cost `F_{1/2}(R w) - f⋆`
(`W ↦ -W` preserves the Gaussian), and `F_{1/2}(R w) - f⋆ = h (M(w) - B) + h B + f_ref - f⋆ ≤ h (M(w) - B) +
h (γ_max + β_B)` by (S5) and (S6). So the bill of a run is at most `2h E Σ_{n<N} 1_n (M(w_n) - B + γ_max + β_B)`, and
Lemma "Levels of a run" bounds it by `2h (β_B + γ_max + 4 + 3ℓZ₊) E T`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A play at `y + W/2` is billed at most `F_{1/2}(y) - f⋆` in mean over the direction. -/
theorem psBill_play {P : PSParams} {φ : E → ℝ} {b : E → ℝ≥0∞} {fs : ℝ} {i : PSIn E F}
    (hH : PSHyp P φ b fs i) (y : E) :
    ∫⁻ W, b (y + (1 / 2 : ℝ) • W) ∂stdGaussian E ≤ ENNReal.ofReal (Count.smoothed φ (1 / 2) y - fs) := by
  have hL : 0 ≤ 5 / 2 * ‖i.2.1‖ := by positivity
  have hi := Stage.integrable_comp_affine hL (psKernel_lip hH) y (1 / 2)
  calc ∫⁻ W, b (y + (1 / 2 : ℝ) • W) ∂stdGaussian E
      ≤ ∫⁻ W, ENNReal.ofReal (φ (y + (1 / 2 : ℝ) • W) - fs) ∂stdGaussian E :=
        lintegral_mono fun W => hH.bill _
    _ = ENNReal.ofReal (∫ W, (φ (y + (1 / 2 : ℝ) • W) - fs) ∂stdGaussian E) :=
        (ofReal_integral_eq_lintegral_ofReal (hi.sub (integrable_const fs))
          (Filter.Eventually.of_forall fun W => by
            have := hH.ge (y + (1 / 2 : ℝ) • W)
            show 0 ≤ φ (y + (1 / 2 : ℝ) • W) - fs
            linarith)).symm
    _ = ENNReal.ofReal (Count.smoothed φ (1 / 2) y - fs) := by
        rw [integral_sub hi (integrable_const fs), integral_const, probReal_univ, one_smul]
        rfl

/-- A play at `y - W/2` is billed at most `F_{1/2}(y) - f⋆` in mean over the direction. -/
theorem psBill_play_neg {P : PSParams} {φ : E → ℝ} {b : E → ℝ≥0∞} {fs : ℝ} {i : PSIn E F}
    (hH : PSHyp P φ b fs i) (y : E) :
    ∫⁻ W, b (y - (1 / 2 : ℝ) • W) ∂stdGaussian E ≤ ENNReal.ofReal (Count.smoothed φ (1 / 2) y - fs) := by
  have e := Solve.lintegral_comp_neg_stdGaussian (F := E) (fun W => b (y + (1 / 2 : ℝ) • W))
  simp only [smul_neg, ← sub_eq_add_neg] at e
  rw [e]
  exact psBill_play hH y

/-- The two plays of a step cost at most `2 (F_{1/2}(y) - f⋆)` in mean over the step's input. -/
theorem psBill_step {P : PSParams} {φ : E → ℝ} {b : E → ℝ≥0∞} {fs : ℝ} {i : PSIn E F}
    (hH : PSHyp P φ b fs i) (hb : Measurable b) (ν ν' : ProbabilityMeasure ℝ) (y : E) :
    ∫⁻ u, (b (y + (1 / 2 : ℝ) • u.1) + b (y - (1 / 2 : ℝ) • u.1)) ∂psStepLaw (E := E) ν ν' ≤
      ENNReal.ofReal (2 * (Count.smoothed φ (1 / 2) y - fs)) := by
  have hm1 : Measurable fun W : E => b (y + (1 / 2 : ℝ) • W) := hb.comp (by fun_prop)
  have hm2 : Measurable fun W : E => b (y - (1 / 2 : ℝ) • W) := hb.comp (by fun_prop)
  have hm : Measurable fun W : E => b (y + (1 / 2 : ℝ) • W) + b (y - (1 / 2 : ℝ) • W) := hm1.add hm2
  unfold psStepLaw
  have hmf : Measurable fun u : E × ℝ × ℝ => b (y + (1 / 2 : ℝ) • u.1) + b (y - (1 / 2 : ℝ) • u.1) :=
    hm.comp measurable_fst
  rw [lintegral_prod _ hmf.aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]
  rw [lintegral_add_left hm1]
  have h0 : 0 ≤ Count.smoothed φ (1 / 2) y - fs := by
    have := Count.smoothed_lower (L := 5 / 2 * ‖i.2.1‖) (by positivity) (psKernel_lip hH) hH.ge (1 / 2) y
    linarith
  rw [two_mul, ENNReal.ofReal_add h0 h0]
  exact add_le_add (psBill_play hH y) (psBill_play_neg hH y)

omit [BorelSpace E] in
/-- `F_{1/2}(R w) - f⋆ ≤ h (M(w) - B + γ_max + β_B)`. -/
theorem psBill_level {P : PSParams} {φ : E → ℝ} {b : E → ℝ≥0∞} {fs : ℝ} {i : PSIn E F} (hP : P.Valid)
    (hH : PSHyp P φ b fs i) (w : E) :
    Count.smoothed φ (1 / 2) (P.R • w) - fs ≤ P.h * (psM P φ i.2.2.1 w - P.B + P.γmax + P.βB) := by
  have hh := hP.h_pos
  have h1 := hH.level_ge
  have h2 := hH.anchor
  unfold psM at h1 ⊢
  rw [smul_zero] at h1
  have e1 : P.h * ((Count.smoothed φ (1 / 2) (P.R • w) - i.2.2.1) / P.h) =
      Count.smoothed φ (1 / 2) (P.R • w) - i.2.2.1 := by field_simp
  have e2 : P.h * ((Count.smoothed φ (1 / 2) 0 - i.2.2.1) / P.h) = Count.smoothed φ (1 / 2) 0 - i.2.2.1 := by
    field_simp
  have h3 := mul_le_mul_of_nonneg_left h1 hh.le
  rw [mul_add, e2] at h3
  nlinarith

/-- The bill of the reads of one run. -/
theorem psRunBill_of (hRL : PSRunLevelSpec) (hRH : PSRunHypSpec) (hpos : PSParamPosSpec) (hdp : PSDPSpec) :
    PSRunBillSpec := by
  intro E F _ _ _ _ _ _ _ _ _ _ P φ b fs i j νA νB hP hR hd hb hH hνA hνB hj0 hj1
  obtain ⟨hC, -, -, -, -, -⟩ := psLevels P hP hR j hj0 hj1
  obtain ⟨xs, -, hRunH⟩ := hRH E F P φ b fs i j νA νB hP hd hH hνA hνB hC
  obtain ⟨hlam, hρ, hσ, hΔ, hV, hΓ, -, -, -, -, -, -⟩ := hpos P hP
  obtain ⟨hT, hlev⟩ := hRL E F P φ b fs i j νA νB hP hR hd hH hνA hνB hj0 hj1
  obtain ⟨Hr, hHr⟩ := hRunH.read_bdd
  have hh := hP.h_pos
  have hm : ‖i.1‖ < P.CE := lt_of_le_of_lt hH.m_le hP.Cm_lt
  have h0 := psCut_zero_mem hP hm i.2.1
  set N := P.Nst j with hN_def
  set Q := psLaws (E := E) νA νB with hQ_def
  set U := Submodule.span ℝ {i.2.2.2.2} with hU_def
  have hGm : Measurable fun p : (E × ℝ × ℝ) × (E × ℝ × ℝ) => psNext P φ i j p.1 p.2 :=
    measurable_sadNext U hRunH.proj_meas hRunH.est_meas hRunH.P_meas hRunH.dP_meas P.B P.b P.ρ P.ω P.lam P.σ
      (P.η j) P.Δ0 i.2.2.2.1
  have hXm : ∀ n, Measurable fun ξ : ℕ → E × ℝ × ℝ => psState P φ i j ξ n := fun n => by
    have h1 := (iChain_measurable (E × ℝ × ℝ) (E × ℝ × ℝ) (psNext P φ i j) hGm n).comp
      (measurable_const.prodMk measurable_id : Measurable fun ξ : ℕ → E × ℝ × ℝ => (sadStart P.lam, ξ))
    exact h1
  have hpath : ∀ n ξ, ((psState P φ i j ξ n).1, (psState P φ i j ξ n).2.1) ∈ perspCone (psCut P i.1 i.2.1) P.lam ∧
      (psState P φ i j ξ n).2.2 ∈ Set.Icc (0 : ℝ) 2 := fun n ξ =>
    sadPath E (E × ℝ × ℝ) U (psCut P i.1 i.2.1) (psProj P i) (psEst P φ i) (psM P φ i.2.2.1) (psGM P φ) P.pen
      (psDP P) P.B P.b P.ρ P.ω P.lam P.σ (P.η j) P.Δ0 i.2.2.2.1 xs Q P.β P.V P.Γ P.βM
      (1 + (P.ell : ℝ) ^ 2 * P.H1) h0 hRunH ξ n
  have hw : Measurable fun x : E × ℝ × ℝ => x.2.1⁻¹ • x.1 :=
    (measurable_inv.comp (by fun_prop : Measurable fun x : E × ℝ × ℝ => x.2.1)).smul measurable_fst
  have hlv := measurable_sadLive U P.ρ P.lam P.σ P.Δ0 (E := E)
  -- the step function of the bill
  set H : (E × ℝ × ℝ) × (E × ℝ × ℝ) → ℝ≥0∞ := fun p => ENNReal.ofReal (sadLive U P.ρ P.lam P.σ P.Δ0 p.1) *
    (b (P.R • (p.1.2.1⁻¹ • p.1.1) + (1 / 2 : ℝ) • p.2.1) + b (P.R • (p.1.2.1⁻¹ • p.1.1) - (1 / 2 : ℝ) • p.2.1))
    with hH_def
  have hRw : Measurable fun p : (E × ℝ × ℝ) × (E × ℝ × ℝ) => P.R • (p.1.2.1⁻¹ • p.1.1) :=
    (hw.comp measurable_fst).const_smul P.R
  have hW : Measurable fun p : (E × ℝ × ℝ) × (E × ℝ × ℝ) => (1 / 2 : ℝ) • p.2.1 :=
    (measurable_fst.comp measurable_snd).const_smul _
  have hHm : Measurable H := (ENNReal.measurable_ofReal.comp (hlv.comp measurable_fst)).mul
    ((hb.comp (hRw.add hW)).add (hb.comp (hRw.sub hW)))
  -- the real bound of a step
  set g : ℕ → (ℕ → E × ℝ × ℝ) → ℝ := fun n ξ => 2 * P.h * (psLive P φ i j ξ n *
    (psM P φ i.2.2.1 ((psState P φ i j ξ n).2.1⁻¹ • (psState P φ i j ξ n).1) - P.B) +
      (P.γmax + P.βB) * psLive P φ i j ξ n) with hg_def
  have hbd := fun n ξ => sadLevel_bounds hRunH (psM_grad hP hH) hH.level_le hΓ.le
    (fun q hq => (hdp P hP q hq).1) (Nat.cast_nonneg P.ell) (fun q hq => (hdp P hP q hq).2) Hr hHr le_rfl
    (hpath n ξ).1 (hpath n ξ).2
  have hgm : ∀ n, Measurable (g n) := fun n =>
    measurable_const.mul ((((hlv.comp (hXm n))).mul ((((psM_continuous hH).measurable.comp hw).comp
      (hXm n)).sub_const P.B)).add (measurable_const.mul (hlv.comp (hXm n))))
  have hgi : ∀ n, Integrable (g n) (iLaw Q) := fun n =>
    BcoDim.Lib.sadLevel_integrable (hgm n) (2 * P.h * ((|Hr| + |P.βM|) + |P.γmax + P.βB| * 1)) fun ξ => by
      have h1 := (hbd n ξ).2.1
      have h2 := (hbd n ξ).1
      simp only [hg_def]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * P.h)]
      gcongr
      refine (abs_add_le _ _).trans (add_le_add h1 ?_)
      rw [abs_mul]
      gcongr
      exact h2
  have hgpt : ∀ n ξ, ∫⁻ u, H (psState P φ i j ξ n, u) ∂(Q n : Measure (E × ℝ × ℝ)) ≤ ENNReal.ofReal (g n ξ) := by
    intro n ξ
    set x := psState P φ i j ξ n with hx
    have hlv0 : 0 ≤ psLive P φ i j ξ n := sadLive_nonneg _ _ _ _ _ _
    have hm1 : Measurable fun u : E × ℝ × ℝ => b (P.R • (x.2.1⁻¹ • x.1) + (1 / 2 : ℝ) • u.1) +
        b (P.R • (x.2.1⁻¹ • x.1) - (1 / 2 : ℝ) • u.1) :=
      (hb.comp (by fun_prop)).add (hb.comp (by fun_prop))
    simp only [hH_def]
    rw [lintegral_const_mul _ hm1]
    have hs := psBill_step hH hb (νA n) (νB n) (P.R • (x.2.1⁻¹ • x.1))
    have hl := psBill_level hP hH (x.2.1⁻¹ • x.1)
    have h0' : 0 ≤ Count.smoothed φ (1 / 2) (P.R • (x.2.1⁻¹ • x.1)) - fs := by
      have := Count.smoothed_lower (L := 5 / 2 * ‖i.2.1‖) (by positivity) (psKernel_lip hH) hH.ge (1 / 2)
        (P.R • (x.2.1⁻¹ • x.1))
      linarith
    calc ENNReal.ofReal (sadLive U P.ρ P.lam P.σ P.Δ0 x) * ∫⁻ u, (b (P.R • (x.2.1⁻¹ • x.1) + (1 / 2 : ℝ) • u.1) +
          b (P.R • (x.2.1⁻¹ • x.1) - (1 / 2 : ℝ) • u.1)) ∂(Q n : Measure (E × ℝ × ℝ))
        ≤ ENNReal.ofReal (sadLive U P.ρ P.lam P.σ P.Δ0 x) *
          ENNReal.ofReal (2 * (Count.smoothed φ (1 / 2) (P.R • (x.2.1⁻¹ • x.1)) - fs)) := by
          gcongr
          exact hs
      _ = ENNReal.ofReal (psLive P φ i j ξ n * (2 * (Count.smoothed φ (1 / 2) (P.R • (x.2.1⁻¹ • x.1)) - fs))) :=
          (ENNReal.ofReal_mul hlv0).symm
      _ ≤ ENNReal.ofReal (g n ξ) := by
          apply ENNReal.ofReal_le_ofReal
          simp only [hg_def]
          have := mul_le_mul_of_nonneg_left hl hlv0
          nlinarith
  have hg0 : ∀ n ξ, 0 ≤ g n ξ := fun n ξ => by
    have hlv0 : 0 ≤ psLive P φ i j ξ n := sadLive_nonneg _ _ _ _ _ _
    have hl := psBill_level hP hH ((psState P φ i j ξ n).2.1⁻¹ • (psState P φ i j ξ n).1)
    have h0' := Count.smoothed_lower (L := 5 / 2 * ‖i.2.1‖) (by positivity) (psKernel_lip hH) hH.ge (1 / 2)
      (P.R • ((psState P φ i j ξ n).2.1⁻¹ • (psState P φ i j ξ n).1))
    have := mul_le_mul_of_nonneg_left hl hlv0
    simp only [hg_def]
    nlinarith
  have hstep : ∀ n, ∫⁻ ξ, H (psState P φ i j ξ n, ξ n) ∂iLaw Q ≤ ENNReal.ofReal (∫ ξ, g n ξ ∂iLaw Q) := by
    intro n
    have hs : ∫⁻ ξ, H (psState P φ i j ξ n, ξ n) ∂iLaw Q =
        ∫⁻ ξ, ∫⁻ u, H (psState P φ i j ξ n, u) ∂(Q n : Measure (E × ℝ × ℝ)) ∂iLaw Q :=
      lintegral_iChain_step (E × ℝ × ℝ) (E × ℝ × ℝ) (psNext P φ i j) Q H hGm hHm (sadStart P.lam) n
    rw [hs]
    calc ∫⁻ ξ, ∫⁻ u, H (psState P φ i j ξ n, u) ∂(Q n : Measure (E × ℝ × ℝ)) ∂iLaw Q
        ≤ ∫⁻ ξ, ENNReal.ofReal (g n ξ) ∂iLaw Q := lintegral_mono fun ξ => hgpt n ξ
      _ = ENNReal.ofReal (∫ ξ, g n ξ ∂iLaw Q) :=
          (ofReal_integral_eq_lintegral_ofReal (hgi n) (Filter.Eventually.of_forall (hg0 n))).symm
  -- the sum over the steps
  have hHn : ∀ n, Measurable fun ξ : ℕ → E × ℝ × ℝ => H (psState P φ i j ξ n, ξ n) := fun n =>
    hHm.comp ((hXm n).prodMk (measurable_pi_apply n))
  have e1 : ∫⁻ ξ, psRunBill P φ b i j ξ ∂iLaw Q =
      ∑ n ∈ Finset.range N, ∫⁻ ξ, H (psState P φ i j ξ n, ξ n) ∂iLaw Q :=
    lintegral_finsetSum _ fun n _ => hHn n
  rw [e1]
  have e2 : ∑ n ∈ Finset.range N, ∫ ξ, g n ξ ∂iLaw Q = ∫ ξ, ∑ n ∈ Finset.range N, g n ξ ∂iLaw Q :=
    (integral_finsetSum _ fun n _ => hgi n).symm
  have hint := fun n => (hgi n)
  have hlvi : ∀ n, Integrable (fun ξ => psLive P φ i j ξ n) (iLaw Q) := fun n =>
    BcoDim.Lib.sadLevel_integrable (hlv.comp (hXm n)) 1 fun ξ => (hbd n ξ).1
  have hMi : ∀ n, Integrable (fun ξ => psLive P φ i j ξ n *
      (psM P φ i.2.2.1 ((psState P φ i j ξ n).2.1⁻¹ • (psState P φ i j ξ n).1) - P.B)) (iLaw Q) := fun n =>
    BcoDim.Lib.sadLevel_integrable ((hlv.comp (hXm n)).mul ((((psM_continuous hH).measurable.comp hw).comp
      (hXm n)).sub_const P.B)) _ fun ξ => (hbd n ξ).2.1
  have e3 : ∫ ξ, ∑ n ∈ Finset.range N, g n ξ ∂iLaw Q =
      2 * P.h * (∫ ξ, ∑ n ∈ Finset.range N, psLive P φ i j ξ n *
        (psM P φ i.2.2.1 ((psState P φ i j ξ n).2.1⁻¹ • (psState P φ i j ξ n).1) - P.B) ∂iLaw Q +
        (P.γmax + P.βB) * ∫ ξ, ∑ n ∈ Finset.range N, psLive P φ i j ξ n ∂iLaw Q) := by
    have e : ∀ ξ, ∑ n ∈ Finset.range N, g n ξ = 2 * P.h * (∑ n ∈ Finset.range N, psLive P φ i j ξ n *
        (psM P φ i.2.2.1 ((psState P φ i j ξ n).2.1⁻¹ • (psState P φ i j ξ n).1) - P.B) +
        (P.γmax + P.βB) * ∑ n ∈ Finset.range N, psLive P φ i j ξ n) := fun ξ => by
      simp only [hg_def]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_const_mul,
      integral_add (integrable_finsetSum _ fun n _ => hMi n)
        ((integrable_finsetSum _ fun n _ => hlvi n).const_mul _), integral_const_mul]
  calc ∑ n ∈ Finset.range N, ∫⁻ ξ, H (psState P φ i j ξ n, ξ n) ∂iLaw Q
      ≤ ∑ n ∈ Finset.range N, ENNReal.ofReal (∫ ξ, g n ξ ∂iLaw Q) := Finset.sum_le_sum fun n _ => hstep n
    _ = ENNReal.ofReal (∑ n ∈ Finset.range N, ∫ ξ, g n ξ ∂iLaw Q) :=
        (ENNReal.ofReal_sum_of_nonneg fun n _ => integral_nonneg (hg0 n)).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [e2, e3]
        have hT0 : 0 ≤ ∫ ξ, ∑ n ∈ Finset.range N, psLive P φ i j ξ n ∂iLaw Q := le_trans (by positivity) hT
        unfold PSParams.rate
        have h2 := mul_le_mul_of_nonneg_left hlev (by positivity : (0 : ℝ) ≤ 2 * P.h)
        nlinarith

end BcoDim.Persp
