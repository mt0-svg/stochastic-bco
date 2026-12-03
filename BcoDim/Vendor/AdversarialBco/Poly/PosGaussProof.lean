/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
Ported from adversarial-bco, https://github.com/mt0-svg/adversarial-bco, commit 12ea203c8d15d60c1bd81ac7d4e89d227705ea24, file AdversarialBco/Poly/PosGaussProof.lean.
-/
module

public import BcoDim.Vendor.AdversarialBco.Poly.PosGauss
public import BcoDim.Vendor.AdversarialBco.Body.Basic
public import BcoDim.Vendor.AdversarialBco.Body.Smooth
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

/-!
# The Gaussian position lemma and the certificate proposition: proofs

Proofs of the interface statements of `BcoDim/Vendor/AdversarialBco/Poly/PosGauss.lean`. The leaves, then
the certificate proposition (a) (from the bathtub bound, integration by parts and the a.e. gauge derivative bounds),
the Gaussian position lemma (a minimiser from the existence of a minimum, `k = κ` by scaling, `b = 0` and `Q = (κ/d) I`
from the first order conditions), the radii bound, and the assemblies.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal Pointwise Topology
open Filter

/-! ## Leaves -/

theorem BcoDim.Vendor.AdversarialBco.Poly.gauss_abs_cont (d : ℕ) : stdGaussian (EuclideanSpace ℝ (Fin d)) ≪ volume := by
  have hvol : (gaussianReal 0 1 : Measure ℝ) ≪ volume :=
    gaussianReal_absolutelyContinuous 0 (by norm_num)
  have hpi : (Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)) ≪
      (Measure.pi (fun _ : Fin d ↦ volume)) := by
    induction' d with d ih
    · -- d = 0: Fin 0 is empty
      have h_empty_gauss : (Measure.pi (fun _ : Fin 0 ↦ gaussianReal 0 1)) = Measure.dirac 0 :=
        MeasureTheory.Measure.pi_of_empty _ _
      have h_empty_vol : (Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ))) = Measure.dirac 0 :=
        MeasureTheory.Measure.pi_of_empty _ _
      rw [h_empty_gauss, h_empty_vol]
    · -- d = d+1: use finSuccEquiv' to relate Fin (d+1) to Option (Fin d)
      let e : Fin (d+1) ≃ Option (Fin d) := finSuccEquiv' 0
      -- First prove the result for Option (Fin d) using pi_map_piOptionEquivProd
      have hpi_option : (Measure.pi (fun i : Option (Fin d) ↦ gaussianReal 0 1)) ≪
          (Measure.pi (fun i : Option (Fin d) ↦ (volume : Measure ℝ))) := by
        have h_prod : ((Measure.pi (fun i : Fin d ↦ gaussianReal 0 1)).prod (gaussianReal 0 1)) ≪
            ((Measure.pi (fun i : Fin d ↦ (volume : Measure ℝ))).prod (volume : Measure ℝ)) :=
          MeasureTheory.Measure.AbsolutelyContinuous.prod ih hvol
        have hmeas_symm : Measurable ((MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin d) ↦ ℝ)).symm :
          ((i : Fin d) → ℝ) × ℝ → (i : Option (Fin d)) → ℝ) :=
          (MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin d) ↦ ℝ)).symm.measurable
        have h_mapped := MeasureTheory.Measure.AbsolutelyContinuous.map h_prod hmeas_symm
        -- h_mapped : map ... (prod ...) ≪ map ... (prod ...)
        -- pi_map_piOptionEquivProd says: map ... (prod ...) = Measure.pi ...
        -- So we rewrite h_mapped using these equalities
        simpa [MeasureTheory.Measure.pi_map_piOptionEquivProd (fun i : Option (Fin d) ↦ gaussianReal 0 1),
          MeasureTheory.Measure.pi_map_piOptionEquivProd (fun i : Option (Fin d) ↦ (volume : Measure ℝ))]
          using h_mapped
      -- Now transport from Option (Fin d) to Fin (d+1) using measurePreserving_piCongrLeft
      -- e.symm : Option (Fin d) ≃ Fin (d+1)
      have hmp_gauss := MeasureTheory.measurePreserving_piCongrLeft
        (μ := fun (_ : Fin (d+1)) ↦ gaussianReal 0 1) e.symm
      have hmp_vol := MeasureTheory.measurePreserving_piCongrLeft
        (μ := fun (_ : Fin (d+1)) ↦ (volume : Measure ℝ)) e.symm
      have hmeas : Measurable (MeasurableEquiv.piCongrLeft (fun _ : Fin (d+1) ↦ ℝ) e.symm) :=
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (d+1) ↦ ℝ) e.symm).measurable
      -- Apply AbsolutelyContinuous.map
      have h_mapped := MeasureTheory.Measure.AbsolutelyContinuous.map hpi_option hmeas
      -- Rewrite using hmp_gauss.map_eq and hmp_vol.map_eq
      rw [hmp_gauss.map_eq, hmp_vol.map_eq] at h_mapped
      exact h_mapped
  calc
    stdGaussian (EuclideanSpace ℝ (Fin d)) = (Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)).map (WithLp.toLp 2) := by
      rw [ProbabilityTheory.map_pi_eq_stdGaussian]
    _ ≪ (Measure.pi (fun _ : Fin d ↦ volume)).map (WithLp.toLp 2) :=
      MeasureTheory.Measure.AbsolutelyContinuous.map hpi (WithLp.measurable_toLp 2 (Fin d → ℝ))
    _ = (volume : Measure (Fin d → ℝ)).map (WithLp.toLp 2) := by rw [MeasureTheory.volume_pi]
    _ = volume := (PiLp.volume_preserving_toLp (Fin d)).map_eq

theorem BcoDim.Vendor.AdversarialBco.Poly.gauss_ae_diff (d : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ≥0)
    (hF : LipschitzWith L F) : ∀ᵐ g ∂(stdGaussian (EuclideanSpace ℝ (Fin d))), DifferentiableAt ℝ F g := by
  have h_vol : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), DifferentiableAt ℝ F x :=
    hF.ae_differentiableAt (μ := volume)
  exact (BcoDim.Vendor.AdversarialBco.Poly.gauss_abs_cont d).ae_le h_vol

theorem BcoDim.Vendor.AdversarialBco.Poly.convex_squeeze {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (Fn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℕ → ℝ) (hFn : ∀ n, ConvexOn ℝ Set.univ (Fn n))
    (hε : Filter.Tendsto ε Filter.atTop (nhds 0)) (hclose : ∀ n y, |Fn n y - F y| ≤ ε n)
    (x : EuclideanSpace ℝ (Fin d)) (hFx : DifferentiableAt ℝ F x) (hFnx : ∀ n, DifferentiableAt ℝ (Fn n) x)
    (v : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun n => fderiv ℝ (Fn n) x v) Filter.atTop (nhds (fderiv ℝ F x v)) := by
  set D := fderiv ℝ F x v with hD
  have hFx_has : HasFDerivAt F (fderiv ℝ F x) x := hFx.hasFDerivAt
  -- define the 1D restriction g(s) = F(x + s•v)
  set g : ℝ → ℝ := fun s => F (x + s • v) with hg
  have hg_diff : HasDerivAt g D 0 := by
    have hφ_deriv : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
      have h_id : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id 0
      have h_smul : HasDerivAt (fun s : ℝ => s • v) v 0 := by
        simpa [one_smul] using HasDerivAt.smul_const h_id v
      simpa [add_comm] using (hasDerivAt_const_add_iff x).mpr h_smul
    have h_comp : HasFDerivAt (g : ℝ → ℝ)
        ((fderiv ℝ F x).comp ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v))) 0 := by
      have : g = F ∘ (fun s : ℝ => x + s • v) := by
        ext s; rfl
      rw [this]
      have hφ_fderiv : HasFDerivAt (fun s : ℝ => x + s • v)
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v) 0 := by
        have h := hφ_deriv.hasFDerivAt
        simpa [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton] using h
      have hFx_has' : HasFDerivAt F (fderiv ℝ F x) ((fun s : ℝ => x + s • v) 0) := by
        simpa using hFx_has
      exact HasFDerivAt.comp 0 hFx_has' hφ_fderiv
    rw [hasFDerivAt_iff_hasDerivAt] at h_comp
    simpa [D, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self] using h_comp
  -- For each n, define gn(s) = Fn n (x + s • v) and show it's convex and differentiable at 0
  have hgn_diff (n : ℕ) : HasDerivAt (fun s : ℝ => Fn n (x + s • v)) (fderiv ℝ (Fn n) x v) 0 := by
    have hFnx_has : HasFDerivAt (Fn n) (fderiv ℝ (Fn n) x) x := (hFnx n).hasFDerivAt
    have hφ_fderiv : HasFDerivAt (fun s : ℝ => x + s • v)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v) 0 := by
      have hφ_deriv : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
        have h_id : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id 0
        have h_smul : HasDerivAt (fun s : ℝ => s • v) v 0 := by
          simpa [one_smul] using HasDerivAt.smul_const h_id v
        simpa [add_comm] using (hasDerivAt_const_add_iff x).mpr h_smul
      have h := hφ_deriv.hasFDerivAt
      simpa [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton] using h
    have hFnx_has' : HasFDerivAt (Fn n) (fderiv ℝ (Fn n) x) ((fun s : ℝ => x + s • v) 0) := by
      simpa using hFnx_has
    have h_comp := HasFDerivAt.comp 0 hFnx_has' hφ_fderiv
    rw [hasFDerivAt_iff_hasDerivAt] at h_comp
    convert h_comp using 1
    · ext s; rfl
    · simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self]
  have hgn_convex (n : ℕ) : ConvexOn ℝ Set.univ (fun s : ℝ => Fn n (x + s • v)) := by
    let φ : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v).toAffineMap + AffineMap.const ℝ _ x
    have hφ_def : (φ : ℝ → EuclideanSpace ℝ (Fin d)) = fun s => x + s • v := by
      ext s
      simp [φ, ContinuousAffineMap.add_apply, AffineMap.const_apply,
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self, add_comm]
    have h_convex_comp : ConvexOn ℝ (φ ⁻¹' Set.univ) (Fn n ∘ φ) :=
      (hFn n).comp_affineMap φ
    have h_preimage : φ ⁻¹' Set.univ = Set.univ := by simp
    rw [h_preimage] at h_convex_comp
    have : (Fn n ∘ φ) = (fun s : ℝ => Fn n (x + s • v)) := by
      rw [hφ_def]
      rfl
    simpa [this] using h_convex_comp
  -- Now prove the main limit
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hδ4 : 0 < δ / 4 := by linarith
  -- From HasDerivAt g D 0, the slope (g(s)-g(0))/s → D as s → 0
  have h_slope_tendsto : Filter.Tendsto (fun s : ℝ => slope g 0 s) (nhdsWithin 0 {0}ᶜ) (𝓝 D) :=
    hg_diff.tendsto_slope
  -- For the left difference quotient, define g_neg(s) = F(x - s•v) = g(-s)
  -- Then g_neg'(0) = -D, so slope g_neg 0 s → -D as s → 0
  set g_neg : ℝ → ℝ := fun s => F (x - s • v) with hg_neg
  have hg_neg_diff : HasDerivAt g_neg (-D) 0 := by
    -- g_neg = g ∘ (fun s => -s)
    have h_neg_deriv : HasDerivAt (fun s : ℝ => -s) (-1) 0 := by
      simpa using hasDerivAt_neg 0
    have hg_neg_eq : g_neg = g ∘ (fun s : ℝ => -s) := by
      ext s
      simp [hg_neg, hg, sub_eq_add_neg]
    rw [hg_neg_eq]
    -- g_neg'(0) = g'(g(0)) * (-1) = D * (-1) = -D
    -- Use HasDerivAt.comp
    have h_comp : HasDerivAt (g ∘ (fun s : ℝ => -s)) ((D : ℝ) * (-1)) 0 :=
      HasDerivAt.comp 0 (by simpa using hg_diff) h_neg_deriv
    simpa [mul_comm, hD] using h_comp
  have h_slope_tendsto_neg : Filter.Tendsto (fun s : ℝ => slope g_neg 0 s) (𝓝[≠] 0) (𝓝 (-D)) :=
    hg_neg_diff.tendsto_slope
  -- Now we have:
  -- slope g 0 s = (F(x+s•v) - F x) / s → D as s → 0
  -- slope g_neg 0 s = (F(x-s•v) - F x) / s → -D as s → 0
  -- So (F x - F(x-s•v))/s = -slope g_neg 0 s → D as s → 0

  -- Use the metric epsilon-delta characterization of the limit
  have h_slope_metric := (Metric.tendsto_nhdsWithin_nhds.mp h_slope_tendsto) (δ/4) (by linarith)
  have h_slope_neg_metric := (Metric.tendsto_nhdsWithin_nhds.mp h_slope_tendsto_neg) (δ/4) (by linarith)

  -- h_slope_metric : ∃ δ₁ > 0, ∀ x ∈ {0}ᶜ, dist x 0 < δ₁ → dist (slope g 0 x) D < δ/4
  -- h_slope_neg_metric : ∃ δ₂ > 0, ∀ x ∈ {0}ᶜ, dist x 0 < δ₂ → dist (slope g_neg 0 x) (-D) < δ/4

  rcases h_slope_metric with ⟨δ₁, hδ₁_pos, hδ₁⟩
  rcases h_slope_neg_metric with ⟨δ₂, hδ₂_pos, hδ₂⟩

  -- Choose s > 0 smaller than both δ₁ and δ₂
  set s := min (δ₁ / 2) (δ₂ / 2) with hs_def
  have hs_pos : s > 0 := by
    rw [hs_def]
    have hmin : 0 < min (δ₁ / 2) (δ₂ / 2) := by
      exact lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos)
    exact hmin
  have hs_lt_δ₁ : s < δ₁ := by
    rw [hs_def]
    calc
      min (δ₁ / 2) (δ₂ / 2) ≤ δ₁ / 2 := min_le_left _ _
      _ < δ₁ := by linarith
  have hs_lt_δ₂ : s < δ₂ := by
    rw [hs_def]
    calc
      min (δ₁ / 2) (δ₂ / 2) ≤ δ₂ / 2 := min_le_right _ _
      _ < δ₂ := by linarith

  -- Now s > 0 and s < δ₁, s < δ₂, so we can apply the metric bounds
  have h_slope_bound : dist (slope g 0 s) D < δ/4 := by
    apply hδ₁ (by
      -- s ∈ {0}ᶜ because s > 0
      simp [hs_pos.ne.symm])
    -- dist s 0 < δ₁
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
    exact hs_lt_δ₁

  have h_slope_neg_bound : dist (slope g_neg 0 s) (-D) < δ/4 := by
    apply hδ₂ (by
      simp [hs_pos.ne.symm])
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
    exact hs_lt_δ₂

  -- Now we have:
  -- |slope g 0 s - D| < δ/4
  -- |slope g_neg 0 s + D| < δ/4 (since dist (slope g_neg 0 s) (-D) = |slope g_neg 0 s + D|)

  -- From h_slope_bound, we get slope g 0 s ∈ (D - δ/4, D + δ/4)
  have h_slope_range : slope g 0 s ∈ Set.Ioo (D - δ/4) (D + δ/4) := by
    rw [Real.dist_eq] at h_slope_bound
    have h_abs : |slope g 0 s - D| < δ/4 := h_slope_bound
    rcases abs_lt.mp h_abs with ⟨h1, h2⟩
    constructor <;> linarith

  -- Similarly for slope g_neg 0 s
  have h_slope_neg_range : slope g_neg 0 s ∈ Set.Ioo (-D - δ/4) (-D + δ/4) := by
    rw [Real.dist_eq] at h_slope_neg_bound
    have h_abs : |slope g_neg 0 s - (-D)| < δ/4 := h_slope_neg_bound
    rcases abs_lt.mp h_abs with ⟨h1, h2⟩
    constructor <;> linarith

  -- Now we have s > 0 such that both slope bounds hold.
  -- From the slope bounds, we can derive bounds on Dn.

  -- For each n, we have from convexity:
  -- Dn ≤ (Fn n (x + s • v) - Fn n x) / s
  -- Dn ≥ (Fn n x - Fn n (x - s • v)) / s

  -- And from hclose:
  -- |Fn n (x + s • v) - F (x + s • v)| ≤ ε n
  -- |Fn n x - F x| ≤ ε n
  -- |Fn n (x - s • v) - F (x - s • v)| ≤ ε n

  -- So:
  -- (Fn n (x + s • v) - Fn n x) / s ≤ (F (x + s • v) - F x) / s + 2 ε n / s
  -- (Fn n x - Fn n (x - s • v)) / s ≥ (F x - F (x - s • v)) / s - 2 ε n / s

  -- And:
  -- slope g 0 s = (F (x + s • v) - F x) / s
  -- slope g_neg 0 s = (F (x - s • v) - F x) / s
  -- So (F x - F (x - s • v)) / s = -slope g_neg 0 s

  -- Therefore:
  -- Dn ≤ slope g 0 s + 2 ε n / s < D + δ/4 + 2 ε n / s
  -- Dn ≥ -slope g_neg 0 s - 2 ε n / s > D - δ/4 - 2 ε n / s

  -- Now choose N large enough so that 2 ε n / s < δ/4 for n ≥ N
  have hε_bound : Filter.Tendsto (fun n : ℕ => ε n / s) Filter.atTop (𝓝 0) := by
    -- Since ε n → 0 and s > 0, ε n / s → 0
    have := hε
    -- hε : Tendsto ε atTop (𝓝 0)
    -- Divide by s
    simpa [div_eq_mul_inv] using hε.div_const s

  -- Now we have s > 0 with the slope bounds.
  -- For each n, we prove |Dn - D| < δ using the convexity bounds.

  -- First, establish the convexity bounds for any n
  have h_upper (n : ℕ) : fderiv ℝ (Fn n) x v ≤ slope g 0 s + 2 * ε n / s := by
    -- From convexity: Dn ≤ (Fn n (x + s • v) - Fn n x) / s
    have h_conv := (hgn_convex n).le_slope_of_hasDerivAt (by simp) (by simp) hs_pos (hgn_diff n)
    rw [slope_def_field] at h_conv
    simp at h_conv
    -- h_conv : fderiv ℝ (Fn n) x v ≤ (Fn n (x + s • v) - Fn n x) / s
    -- From hclose: Fn n (x + s • v) ≤ F (x + s • v) + ε n
    -- From hclose: Fn n x ≥ F x - ε n
    have hclose1 : Fn n (x + s • v) ≤ F (x + s • v) + ε n := by
      have h := hclose n (x + s • v)
      rcases abs_le.mp h with ⟨h1, h2⟩
      linarith
    have hclose2 : F x - ε n ≤ Fn n x := by
      have h := hclose n x
      rcases abs_le.mp h with ⟨h1, h2⟩
      linarith
    -- So (Fn n (x + s • v) - Fn n x) / s ≤ ((F (x + s • v) + ε n) - (F x - ε n)) / s
    -- = (F (x + s • v) - F x) / s + 2 * ε n / s = slope g 0 s + 2 * ε n / s
    have h_div : (Fn n (x + s • v) - Fn n x) / s ≤ ((F (x + s • v) + ε n) - (F x - ε n)) / s := by
      -- Since s > 0, division preserves the inequality
      exact div_le_div_of_nonneg_right (sub_le_sub hclose1 hclose2) (by linarith)
    -- Now compute the RHS
    have h_rhs : ((F (x + s • v) + ε n) - (F x - ε n)) / s = slope g 0 s + 2 * ε n / s := by
      rw [slope_def_field]
      simp [hg]
      ring
    rw [h_rhs] at h_div
    linarith

  have h_lower (n : ℕ) : -slope g_neg 0 s - 2 * ε n / s ≤ fderiv ℝ (Fn n) x v := by
    -- From convexity: (Fn n x - Fn n (x - s • v)) / s ≤ Dn
    have h_neg_s : -s < 0 := by linarith
    have h_conv := (hgn_convex n).slope_le_of_hasDerivAt (by simp) (by simp) h_neg_s (hgn_diff n)
    rw [slope_def_field] at h_conv
    simp [neg_smul] at h_conv
    -- h_conv : (Fn n x + -Fn n (x + -(s • v))) / s ≤ fderiv ℝ (Fn n) x v
    -- Convert to subtraction form
    have h_conv' : (Fn n x - Fn n (x - s • v)) / s ≤ fderiv ℝ (Fn n) x v := by
      -- The two sides are equal by sub_eq_add_neg
      simpa [sub_eq_add_neg] using h_conv
    -- Now use h_conv'
    -- From hclose: Fn n x ≥ F x - ε n
    -- From hclose: Fn n (x - s • v) ≤ F (x - s • v) + ε n
    have hclose1 : F x - ε n ≤ Fn n x := by
      have h := hclose n x
      rcases abs_le.mp h with ⟨h1, h2⟩
      linarith
    have hclose2 : Fn n (x - s • v) ≤ F (x - s • v) + ε n := by
      have h := hclose n (x - s • v)
      rcases abs_le.mp h with ⟨h1, h2⟩
      linarith
    -- So (Fn n x - Fn n (x - s • v)) / s ≥ ((F x - ε n) - (F (x - s • v) + ε n)) / s
    -- = (F x - F (x - s • v)) / s - 2 * ε n / s = -slope g_neg 0 s - 2 * ε n / s
    have h_div : ((F x - ε n) - (F (x - s • v) + ε n)) / s ≤ (Fn n x - Fn n (x - s • v)) / s := by
      -- Since s > 0, division preserves the inequality
      exact div_le_div_of_nonneg_right (sub_le_sub hclose1 hclose2) (by linarith)
    -- Now compute the LHS
    have h_lhs : ((F x - ε n) - (F (x - s • v) + ε n)) / s = -slope g_neg 0 s - 2 * ε n / s := by
      rw [slope_def_field]
      simp [hg_neg, hg, sub_eq_add_neg]
      ring
    rw [h_lhs] at h_div
    linarith

  -- Now we have:
  -- slope g_neg 0 s - 2 * ε n / s ≤ Dn ≤ slope g 0 s + 2 * ε n / s

  -- From the slope bounds:
  -- slope g 0 s < D + δ/4
  -- slope g_neg 0 s > -D - δ/4 (since it's in Ioo (-D-δ/4) (-D+δ/4))

  have h_slope_lt : slope g 0 s < D + δ/4 := by
    rcases h_slope_range with ⟨hlo, hhi⟩
    exact hhi

  have h_slope_gt : -D - δ/4 < slope g_neg 0 s := by
    rcases h_slope_neg_range with ⟨hlo, hhi⟩
    exact hlo

  -- Now for any n, we have:
  -- Dn ≤ slope g 0 s + 2 * ε n / s < D + δ/4 + 2 * ε n / s
  -- Dn ≥ slope g_neg 0 s - 2 * ε n / s > -D - δ/4 - 2 * ε n / s

  -- Choose N large enough so that 2 * ε n / s < δ/4 for n ≥ N
  have hε_tendsto : Filter.Tendsto (fun n : ℕ => 2 * ε n / s) Filter.atTop (𝓝 0) := by
    -- Since ε n → 0, 2 * ε n / s → 0
    -- hε : Tendsto ε atTop (𝓝 0)
    -- Multiply by 2/s (which is a constant)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hε.const_mul (2 / s)

  -- Now use the metric epsilon-delta for hε_tendsto
  have hε_metric := (Metric.tendsto_atTop.mp hε_tendsto) (δ/4) (by linarith)
  -- hε_metric : ∃ N, ∀ n ≥ N, dist (2 * ε n / s) 0 < δ/4
  -- i.e., |2 * ε n / s| < δ/4, i.e., 2 * ε n / s < δ/4 (since ε n ≥ 0? not necessarily, but we can use absolute value)

  rcases hε_metric with ⟨N, hN⟩

  -- Now we need to show: for all n ≥ N, |fderiv ℝ (Fn n) x v - D| < δ
  -- Actually, the goal is already rewritten using Metric.tendsto_atTop, so we need:
  -- ∃ N, ∀ n ≥ N, dist (fderiv ℝ (Fn n) x v) D < δ

  refine ⟨N, ?_⟩
  intro n hn

  -- For n ≥ N, we have |2 * ε n / s| < δ/4
  have hε_bound : |2 * ε n / s| < δ/4 := by
    -- From hN: dist (2 * ε n / s) 0 < δ/4
    have h := hN n hn
    -- h : dist (2 * ε n / s) 0 < δ/4
    rw [Real.dist_eq, sub_zero] at h
    -- h : |2 * ε n / s| < δ/4
    exact h

  -- Since 2 * ε n / s may be negative, we use absolute value
  have hε_bound' : 2 * ε n / s < δ/4 := by
    have : |2 * ε n / s| < δ/4 := hε_bound
    linarith [abs_lt.mp this]

  -- Now combine the bounds
  have h_upper_bound : fderiv ℝ (Fn n) x v < D + δ/2 := by
    -- Dn ≤ slope g 0 s + 2 * ε n / s < D + δ/4 + δ/4 = D + δ/2
    have h := h_upper n
    have h_slope_bound' : slope g 0 s < D + δ/4 := h_slope_lt
    have : fderiv ℝ (Fn n) x v < D + δ/4 + 2 * ε n / s := by linarith
    have : D + δ/4 + 2 * ε n / s < D + δ/4 + δ/4 := by linarith
    linarith

  have h_lower_bound : D - δ/2 < fderiv ℝ (Fn n) x v := by
    -- h_lower n : -slope g_neg 0 s - 2 * ε n / s ≤ Dn
    -- h_slope_neg_range gives: slope g_neg 0 s < -D + δ/4
    -- So -slope g_neg 0 s > D - δ/4
    -- Thus Dn ≥ -slope g_neg 0 s - 2 * ε n / s > D - δ/4 - 2 * ε n / s > D - δ/4 - δ/4 = D - δ/2
    have h_low := h_lower n
    have h_slope_hi : slope g_neg 0 s < -D + δ/4 := by
      rcases h_slope_neg_range with ⟨hlo, hhi⟩
      exact hhi
    have h_neg_slope : D - δ/4 < -slope g_neg 0 s := by linarith
    have h_ε_bound : 2 * ε n / s < δ/4 := by
      -- From hε_bound: |2 * ε n / s| < δ/4
      -- So 2 * ε n / s < δ/4
      have : |2 * ε n / s| < δ/4 := hε_bound
      rcases abs_lt.mp this with ⟨hlo', hhi'⟩
      exact hhi'
    linarith

  -- Then |Dn - D| < δ/2 < δ
  rw [Real.dist_eq]
  have h_abs : |fderiv ℝ (Fn n) x v - D| < δ := by
    -- We have D - δ/2 < Dn < D + δ/2
    -- So |Dn - D| < δ/2 < δ
    have h_lt : -(δ/2) < fderiv ℝ (Fn n) x v - D ∧ fderiv ℝ (Fn n) x v - D < δ/2 := by
      constructor
      · linarith
      · linarith
    rcases h_lt with ⟨hlo, hhi⟩
    rw [abs_lt]
    constructor <;> linarith
  exact h_abs

namespace BcoDim.Vendor.AdversarialBco.Poly

/- Helper lemma: `gaussianPDFReal 0 1` equals the standard Gaussian density. -/

/- Helper lemma: integrability of `exp(s*x) * phi x` on ℝ w.r.t. volume,
   derived from `integrable_exp_mul_gaussianReal` and the fact that
   `gaussianReal 0 1` has density `phi`. -/

/- Integrability of `phi` and `x * phi` on ℝ (for splitting integrals). -/

end BcoDim.Vendor.AdversarialBco.Poly

theorem BcoDim.Vendor.AdversarialBco.Poly.integrable_of_lipschitz {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ≥0)
    (hF : LipschitzWith L F) : Integrable F (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have h_meas : AEStronglyMeasurable F (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    hF.continuous.aestronglyMeasurable
  have h_bound : ∀ x, |F x| ≤ |F 0| + (L : ℝ) * ‖x‖ := by
    intro x
    have h := hF.dist_le_mul x 0
    rw [Real.dist_eq, dist_zero_right] at h
    calc
      |F x| = |(F x - F 0) + F 0| := by rw [sub_add_cancel]
      _ ≤ |F x - F 0| + |F 0| := abs_add_le _ _
      _ ≤ ((L : ℝ) * ‖x‖) + |F 0| := by nlinarith
      _ = |F 0| + (L : ℝ) * ‖x‖ := add_comm _ _
  have h_int_norm : Integrable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    IsGaussian.integrable_id.norm
  have h_int_bound : Integrable (fun x : EuclideanSpace ℝ (Fin d) => |F 0| + (L : ℝ) * ‖x‖)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    refine (integrable_const (|F 0|)).add ?_
    exact h_int_norm.const_mul (L : ℝ)
  refine Integrable.mono' h_int_bound h_meas ?_
  filter_upwards [] with x
  simpa [Real.dist_eq] using h_bound x

theorem BcoDim.Vendor.AdversarialBco.Poly.integrable_moments {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ≥0)
    (hF : LipschitzWith L F) (v w : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun g => ⟪v, g⟫ * F g) (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
      Integrable (fun g => (⟪v, g⟫ * ⟪w, g⟫ - ⟪v, w⟫) * F g) (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
      Integrable (fun g => F g • g) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hF_cont : Continuous F := hF.continuous
  have hF_ae : AEStronglyMeasurable F μ := hF_cont.aestronglyMeasurable

  -- Bound on |F g| from Lipschitz
  have hF_bound (g : EuclideanSpace ℝ (Fin d)) : |F g| ≤ |F 0| + (L : ℝ) * ‖g‖ := by
    have h := hF.dist_le_mul 0 g
    rw [dist_eq_norm, dist_eq_norm] at h
    rw [norm_sub_rev] at h
    have h_zero_sub : ‖0 - g‖ = ‖g‖ := by simp
    rw [h_zero_sub] at h
    -- h : ‖F g - F 0‖ ≤ (L : ℝ) * ‖g‖
    have h_abs : |F g| ≤ |F 0| + |F g - F 0| := by
      calc
        |F g| = |(F g - F 0) + F 0| := by ring_nf
        _ ≤ |F g - F 0| + |F 0| := abs_add_le _ _
        _ = |F 0| + |F g - F 0| := add_comm _ _
    have h_abs_sub : |F g - F 0| = ‖F g - F 0‖ := by simp
    rw [h_abs_sub] at h_abs
    linarith

  -- Cauchy-Schwarz: |⟪v, g⟫| ≤ ‖v‖ * ‖g‖
  have h_cauchy_schwarz (g : EuclideanSpace ℝ (Fin d)) : |⟪v, g⟫| ≤ ‖v‖ * ‖g‖ := by
    calc
      |⟪v, g⟫| = |inner ℝ v g| := rfl
      _ ≤ ‖v‖ * ‖g‖ := abs_real_inner_le_norm _ _

  have h_cauchy_schwarz_w (g : EuclideanSpace ℝ (Fin d)) : |⟪w, g⟫| ≤ ‖w‖ * ‖g‖ := by
    calc
      |⟪w, g⟫| = |inner ℝ w g| := rfl
      _ ≤ ‖w‖ * ‖g‖ := abs_real_inner_le_norm _ _

  -- Helper: integrability of ‖g‖^k for any positive integer k
  have h_int_norm_pow (k : ℕ) (hk : k ≠ 0) : Integrable (fun g : EuclideanSpace ℝ (Fin d) => ‖g‖ ^ k) μ := by
    have hk_top : (k : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top k
    have h_mem : MemLp id ((k : ℕ) : ENNReal) μ := by
      have := IsGaussian.memLp_id μ (k : ENNReal) hk_top
      simpa using this
    exact MemLp.integrable_norm_pow h_mem hk

  -- Get integrability for k = 1, 2, 3
  have h_int_norm : Integrable (fun g : EuclideanSpace ℝ (Fin d) => ‖g‖) μ := by
    simpa using h_int_norm_pow 1 (by norm_num)

  have h_int_norm_sq : Integrable (fun g : EuclideanSpace ℝ (Fin d) => ‖g‖ ^ 2) μ := by
    simpa using h_int_norm_pow 2 (by norm_num)

  have h_int_norm_cube : Integrable (fun g : EuclideanSpace ℝ (Fin d) => ‖g‖ ^ 3) μ := by
    simpa using h_int_norm_pow 3 (by norm_num)

  -- Now prove the three integrabilities

  -- First: Integrable (fun g => ⟪v, g⟫ * F g) μ
  have h1 : Integrable (fun g => ⟪v, g⟫ * F g) μ := by
    -- Bound: |⟪v, g⟫ * F g| ≤ ‖v‖ * |F 0| * ‖g‖ + ‖v‖ * L * ‖g‖^2
    let bound (g : EuclideanSpace ℝ (Fin d)) : ℝ := ‖v‖ * |F 0| * ‖g‖ + ‖v‖ * (L : ℝ) * ‖g‖ ^ 2
    have h_bound_int : Integrable bound μ := by
      dsimp [bound]
      refine Integrable.add ?_ ?_
      · -- ‖v‖ * |F 0| * ‖g‖
        have : (fun g : EuclideanSpace ℝ (Fin d) => ‖v‖ * |F 0| * ‖g‖) =
               (fun g => (|F 0| * ‖v‖) * ‖g‖) := by
          ext g; ring
        rw [this]
        exact h_int_norm.const_mul (|F 0| * ‖v‖)
      · -- ‖v‖ * L * ‖g‖^2
        have : (fun g : EuclideanSpace ℝ (Fin d) => ‖v‖ * (L : ℝ) * ‖g‖ ^ 2) =
               (fun g => ((L : ℝ) * ‖v‖) * (‖g‖ ^ 2)) := by
          ext g; ring
        rw [this]
        exact h_int_norm_sq.const_mul ((L : ℝ) * ‖v‖)
    have h_meas : AEStronglyMeasurable (fun g => ⟪v, g⟫ * F g) μ := by
      have h_cont : Continuous (fun g : EuclideanSpace ℝ (Fin d) => ⟪v, g⟫ * F g) := by
        exact (continuous_const.inner continuous_id).mul hF_cont
      exact h_cont.aestronglyMeasurable
    have h_bound : ∀ᵐ g ∂μ, ‖(fun g => ⟪v, g⟫ * F g) g‖ ≤ bound g := by
      filter_upwards [] with g
      rw [Real.norm_eq_abs, abs_mul]
      have h_nonneg_inner : 0 ≤ |⟪v, g⟫| := abs_nonneg _
      have h_nonneg_Fg : 0 ≤ |F g| := abs_nonneg _
      have h_nonneg_v : 0 ≤ ‖v‖ := norm_nonneg _
      have h_nonneg_g : 0 ≤ ‖g‖ := norm_nonneg _
      have h_nonneg_F0 : 0 ≤ |F 0| := abs_nonneg _
      have h_nonneg_L : 0 ≤ (L : ℝ) := NNReal.coe_nonneg _
      calc
        |⟪v, g⟫| * |F g| ≤ (‖v‖ * ‖g‖) * |F g| := by
          apply mul_le_mul_of_nonneg_right (h_cauchy_schwarz g) h_nonneg_Fg
        _ ≤ (‖v‖ * ‖g‖) * (|F 0| + (L : ℝ) * ‖g‖) := by
          apply mul_le_mul_of_nonneg_left (hF_bound g) ?_
          nlinarith
        _ = ‖v‖ * |F 0| * ‖g‖ + ‖v‖ * (L : ℝ) * ‖g‖ ^ 2 := by ring
    exact Integrable.mono' h_bound_int h_meas h_bound

  -- Second: Integrable (fun g => (⟪v, g⟫ * ⟪w, g⟫ - ⟪v, w⟫) * F g) μ
  have h2 : Integrable (fun g => (⟪v, g⟫ * ⟪w, g⟫ - ⟪v, w⟫) * F g) μ := by
    -- Bound: |(⟪v, g⟫ * ⟪w, g⟫ - ⟪v, w⟫) * F g|
    -- ≤ (‖v‖*‖w‖*‖g‖^2 + ‖v‖*‖w‖) * (|F 0| + L*‖g‖)
    let bound (g : EuclideanSpace ℝ (Fin d)) : ℝ :=
      ‖v‖ * ‖w‖ * |F 0| * ‖g‖ ^ 2 + ‖v‖ * ‖w‖ * (L : ℝ) * ‖g‖ ^ 3 + ‖v‖ * ‖w‖ * |F 0| + ‖v‖ * ‖w‖ * (L : ℝ) * ‖g‖
    have h_bound_int : Integrable bound μ := by
      dsimp [bound]
      refine Integrable.add (Integrable.add (Integrable.add ?_ ?_) ?_) ?_
      · exact h_int_norm_sq.const_mul (‖v‖ * ‖w‖ * |F 0|)
      · exact h_int_norm_cube.const_mul (‖v‖ * ‖w‖ * (L : ℝ))
      · exact integrable_const _
      · exact h_int_norm.const_mul (‖v‖ * ‖w‖ * (L : ℝ))
    have h_meas : AEStronglyMeasurable (fun g => (⟪v, g⟫ * ⟪w, g⟫ - ⟪v, w⟫) * F g) μ := by
      have h_cont : Continuous (fun g : EuclideanSpace ℝ (Fin d) => (⟪v, g⟫ * ⟪w, g⟫ - ⟪v, w⟫) * F g) := by
        refine ((continuous_const.inner continuous_id).mul (continuous_const.inner continuous_id)
          |>.sub continuous_const) |>.mul hF_cont
      exact h_cont.aestronglyMeasurable
    have h_bound : ∀ᵐ g ∂μ, ‖(fun g => (⟪v, g⟫ * ⟪w, g⟫ - ⟪v, w⟫) * F g) g‖ ≤ bound g := by
      filter_upwards [] with g
      rw [Real.norm_eq_abs, abs_mul]
      -- |(⟪v, g⟫ * ⟪w, g⟫ - ⟪v, w⟫) * F g| = |⟪v, g⟫ * ⟪w, g⟫ - ⟪v, w⟫| * |F g|
      have h_inner_prod : |⟪v, g⟫ * ⟪w, g⟫ - ⟪v, w⟫| ≤ ‖v‖ * ‖w‖ * ‖g‖ ^ 2 + ‖v‖ * ‖w‖ := by
        have h_nonneg_vw : 0 ≤ ‖v‖ * ‖w‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        have h_nonneg_g2 : 0 ≤ ‖g‖ ^ 2 := by positivity
        have h_nonneg_inner_vw : 0 ≤ |⟪v, w⟫| := abs_nonneg _
        have h_nonneg_inner_vg : 0 ≤ |⟪v, g⟫| := abs_nonneg _
        have h_nonneg_inner_wg : 0 ≤ |⟪w, g⟫| := abs_nonneg _
        have h_nonneg_vg : 0 ≤ ‖v‖ * ‖g‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        have h_nonneg_wg : 0 ≤ ‖w‖ * ‖g‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        calc
          |⟪v, g⟫ * ⟪w, g⟫ - ⟪v, w⟫| ≤ |⟪v, g⟫ * ⟪w, g⟫| + |⟪v, w⟫| := abs_sub _ _
          _ = |⟪v, g⟫| * |⟪w, g⟫| + |⟪v, w⟫| := by rw [abs_mul]
          _ ≤ (‖v‖ * ‖g‖) * (‖w‖ * ‖g‖) + |⟪v, w⟫| := by
            have hprod : |⟪v, g⟫| * |⟪w, g⟫| ≤ (‖v‖ * ‖g‖) * (‖w‖ * ‖g‖) :=
              mul_le_mul (h_cauchy_schwarz g) (h_cauchy_schwarz_w g) h_nonneg_inner_wg h_nonneg_vg
            nlinarith
          _ = (‖v‖ * ‖w‖) * (‖g‖ * ‖g‖) + |⟪v, w⟫| := by ring
          _ = (‖v‖ * ‖w‖) * (‖g‖ ^ 2) + |⟪v, w⟫| := by ring
          _ ≤ ‖v‖ * ‖w‖ * ‖g‖ ^ 2 + ‖v‖ * ‖w‖ := by
            have h_inner_vw : |⟪v, w⟫| ≤ ‖v‖ * ‖w‖ := abs_real_inner_le_norm _ _
            nlinarith
      have h_nonneg_inner_prod : 0 ≤ |⟪v, g⟫ * ⟪w, g⟫ - ⟪v, w⟫| := abs_nonneg _
      have h_nonneg_Fg : 0 ≤ |F g| := abs_nonneg _
      have h_nonneg_F0 : 0 ≤ |F 0| := abs_nonneg _
      have h_nonneg_L : 0 ≤ (L : ℝ) := NNReal.coe_nonneg _
      have h_nonneg_g : 0 ≤ ‖g‖ := norm_nonneg _
      calc
        |⟪v, g⟫ * ⟪w, g⟫ - ⟪v, w⟫| * |F g| ≤ (‖v‖ * ‖w‖ * ‖g‖ ^ 2 + ‖v‖ * ‖w‖) * (|F 0| + (L : ℝ) * ‖g‖) := by
          apply mul_le_mul h_inner_prod (hF_bound g) h_nonneg_Fg ?_
          nlinarith
        _ = ‖v‖ * ‖w‖ * |F 0| * ‖g‖ ^ 2 + ‖v‖ * ‖w‖ * (L : ℝ) * ‖g‖ ^ 3 + ‖v‖ * ‖w‖ * |F 0| + ‖v‖ * ‖w‖ * (L : ℝ) * ‖g‖ := by ring
    exact Integrable.mono' h_bound_int h_meas h_bound

  -- Third: Integrable (fun g => F g • g) μ
  have h3 : Integrable (fun g => F g • g) μ := by
    -- Bound: ‖F g • g‖ = |F g| * ‖g‖ ≤ (|F 0| + L*‖g‖) * ‖g‖ = |F 0|*‖g‖ + L*‖g‖^2
    let bound (g : EuclideanSpace ℝ (Fin d)) : ℝ := |F 0| * ‖g‖ + (L : ℝ) * ‖g‖ ^ 2
    have h_bound_int : Integrable bound μ := by
      dsimp [bound]
      refine Integrable.add ?_ ?_
      · exact h_int_norm.const_mul (|F 0|)
      · exact h_int_norm_sq.const_mul (L : ℝ)
    have h_meas : AEStronglyMeasurable (fun g => F g • g) μ := by
      have h_cont : Continuous (fun g : EuclideanSpace ℝ (Fin d) => F g • g) := by
        exact hF_cont.smul continuous_id
      exact h_cont.aestronglyMeasurable
    have h_bound : ∀ᵐ g ∂μ, ‖(fun g => F g • g) g‖ ≤ bound g := by
      filter_upwards [] with g
      show ‖F g • g‖ ≤ bound g
      rw [norm_smul, Real.norm_eq_abs]
      -- Now goal: |F g| * ‖g‖ ≤ bound g
      have h_nonneg_Fg : 0 ≤ |F g| := abs_nonneg _
      have h_nonneg_g : 0 ≤ ‖g‖ := norm_nonneg _
      have h_nonneg_F0 : 0 ≤ |F 0| := abs_nonneg _
      have h_nonneg_L : 0 ≤ (L : ℝ) := NNReal.coe_nonneg _
      calc
        |F g| * ‖g‖ ≤ (|F 0| + (L : ℝ) * ‖g‖) * ‖g‖ := by
          apply mul_le_mul_of_nonneg_right (hF_bound g) h_nonneg_g
        _ = |F 0| * ‖g‖ + (L : ℝ) * ‖g‖ ^ 2 := by ring
    exact Integrable.mono' h_bound_int h_meas h_bound

  exact ⟨h1, h2, h3⟩



theorem BcoDim.Vendor.AdversarialBco.Poly.ibp_lip1 {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ≥0)
    (hFL : LipschitzWith L F) (hFc : ConvexOn ℝ Set.univ F) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ g, ⟪v, g⟫ * F g ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∫ g, fderiv ℝ F g v ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hIntNorm : Integrable (fun (g : EuclideanSpace ℝ (Fin d)) => ‖g‖) μ :=
    (IsGaussian.integrable_id (μ := μ)).norm
  have hIntNormSq : Integrable (fun (g : EuclideanSpace ℝ (Fin d)) => ‖g‖ ^ 2) μ := by
    have hMem : MemLp (fun (g : EuclideanSpace ℝ (Fin d)) => g) 2 μ :=
      IsGaussian.memLp_two_id (μ := μ)
    have hAE : AEStronglyMeasurable (fun (g : EuclideanSpace ℝ (Fin d)) => g) μ :=
      (IsGaussian.integrable_id (μ := μ)).aestronglyMeasurable
    have := (MeasureTheory.memLp_two_iff_integrable_sq_norm hAE).mp hMem
    simpa using this
  have hεpos : ∀ n : ℕ, 0 < (1 : ℝ) / ((n : ℝ) + 1) := by
    intro n
    have hpos : 0 < (n : ℝ) + 1 := by
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
      linarith
    exact div_pos (by norm_num) hpos
  have hSmooth : ∀ n : ℕ, ∃ (Fn : EuclideanSpace ℝ (Fin d) → ℝ),
    ContDiff ℝ 2 Fn ∧ ConvexOn ℝ Set.univ Fn ∧ LipschitzWith L Fn ∧
    (∃ M : ℝ≥0, LipschitzWith M (fderiv ℝ Fn)) ∧ ∀ x, |Fn x - F x| ≤ (1 : ℝ) / ((n : ℝ) + 1) := by
    intro n
    exact BcoDim.Vendor.AdversarialBco.Body.smooth_convex F L hFL hFc ((1 : ℝ) / ((n : ℝ) + 1)) (hεpos n)
  choose Fn hFn using hSmooth
  have hLipFn : ∀ n, LipschitzWith L (Fn n) := fun n => (hFn n).2.2.1
  set A := (|F 0| + 1 + (L : ℝ)) with hAdef
  have hStein : ∀ n, ∫ g, ⟪v, g⟫ * Fn n g ∂μ = ∫ g, (fderiv ℝ (Fn n) g) v ∂μ := by
    intro n
    rcases hFn n with ⟨hContDiff, hConv, hLip, ⟨M, hM⟩, hClose⟩
    have hDiff : ∀ g, HasFDerivAt (Fn n) (fderiv ℝ (Fn n) g) g := by
      intro g
      have hContDiffAt : ContDiffAt ℝ 2 (Fn n) g := hContDiff.contDiffAt
      have hDiffAt : DifferentiableAt ℝ (Fn n) g :=
        hContDiffAt.differentiableAt (by norm_num)
      exact hDiffAt.hasFDerivAt
    have hBound : ∀ g, |Fn n g| ≤ A * Real.exp (1 * ‖g‖) := by
      intro g
      have hFbound : |F g| ≤ |F 0| + (L : ℝ) * ‖g‖ := by
        have h := hFL.dist_le_mul 0 g
        have h' : |F 0 - F g| ≤ (L : ℝ) * ‖0 - g‖ := by
          simpa [dist_eq_norm] using h
        calc
          |F g| = |(F g - F 0) + F 0| := by ring
          _ ≤ |F g - F 0| + |F 0| := abs_add_le _ _
          _ = |F 0 - F g| + |F 0| := by rw [abs_sub_comm]
          _ ≤ (L : ℝ) * ‖0 - g‖ + |F 0| := by nlinarith
          _ = (L : ℝ) * ‖g‖ + |F 0| := by simp
          _ = |F 0| + (L : ℝ) * ‖g‖ := add_comm _ _
      have hCloseG := hClose g
      have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
        have hpos : 1 ≤ (n : ℝ) + 1 := by
          have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
          linarith
        exact (div_le_one (by linarith)).mpr hpos
      calc
        |Fn n g| ≤ |F g| + |Fn n g - F g| := by
          have h := abs_sub_abs_le_abs_sub (Fn n g) (F g)
          linarith
        _ ≤ (|F 0| + (L : ℝ) * ‖g‖) + ((1 : ℝ) / ((n : ℝ) + 1)) := by nlinarith
        _ ≤ |F 0| + (L : ℝ) * ‖g‖ + 1 := by nlinarith
        _ = |F 0| + 1 + (L : ℝ) * ‖g‖ := by ring
        _ ≤ (|F 0| + 1) * Real.exp ‖g‖ + (L : ℝ) * Real.exp ‖g‖ := by
          have hexp : 1 ≤ Real.exp ‖g‖ := Real.one_le_exp (norm_nonneg _)
          have h1 : |F 0| + 1 ≤ (|F 0| + 1) * Real.exp ‖g‖ := by
            have hpos : 0 ≤ |F 0| + 1 := by positivity
            nlinarith
          have h2 : (L : ℝ) * ‖g‖ ≤ (L : ℝ) * Real.exp ‖g‖ :=
            mul_le_mul_of_nonneg_left (by
              have h := Real.add_one_le_exp ‖g‖
              linarith) (NNReal.coe_nonneg _)
          nlinarith
        _ = (|F 0| + 1 + (L : ℝ)) * Real.exp ‖g‖ := by ring
        _ = A * Real.exp ‖g‖ := rfl
        _ = A * Real.exp (1 * ‖g‖) := by ring
    have hBound' : ∀ g, ‖fderiv ℝ (Fn n) g‖ ≤ A * Real.exp (1 * ‖g‖) := by
      intro g
      have hNorm : ‖fderiv ℝ (Fn n) g‖ ≤ (L : ℝ) := norm_fderiv_le_of_lipschitz ℝ hLip
      have hA : (L : ℝ) ≤ A := by
        have hF0 : 0 ≤ |F 0| := abs_nonneg _
        nlinarith
      have hExpOne : 1 ≤ Real.exp (1 * ‖g‖) :=
        Real.one_le_exp (by nlinarith [norm_nonneg g])
      nlinarith
    exact BcoDim.Vendor.AdversarialBco.Body.stein_dir (Fn n) (fderiv ℝ (Fn n)) hDiff A 1 hBound hBound' v
  -- left side via dominated convergence
  have hLeftConv : Tendsto (fun n : ℕ => ∫ g, ⟪v, g⟫ * Fn n g ∂μ) atTop (nhds (∫ g, ⟪v, g⟫ * F g ∂μ)) := by
    set F_n := fun (n : ℕ) (g : EuclideanSpace ℝ (Fin d)) => ⟪v, g⟫ * Fn n g with hF_n
    set f := fun (g : EuclideanSpace ℝ (Fin d)) => ⟪v, g⟫ * F g with hf
    set bound := fun (g : EuclideanSpace ℝ (Fin d)) => ‖v‖ * ‖g‖ * (|F 0| + 1 + (L : ℝ) * ‖g‖) with hbound
    have hF_meas : ∀ n, AEStronglyMeasurable (F_n n) μ := by
      intro n
      have hCont : Continuous (Fn n) := (hFn n).1.continuous
      have hInner : Continuous (fun g : EuclideanSpace ℝ (Fin d) => ⟪v, g⟫) :=
        continuous_inner.comp (Continuous.prodMk continuous_const continuous_id)
      exact (hInner.mul hCont).aestronglyMeasurable
    have hBound_int : Integrable bound μ := by
      dsimp [bound]
      have h1 : Integrable (fun g => (‖v‖ * (|F 0| + 1)) * ‖g‖) μ :=
        hIntNorm.const_mul (‖v‖ * (|F 0| + 1))
      have h2 : Integrable (fun g => (‖v‖ * (L : ℝ)) * (‖g‖ ^ 2)) μ :=
        hIntNormSq.const_mul (‖v‖ * (L : ℝ))
      have h_eq : (fun g : EuclideanSpace ℝ (Fin d) => ‖v‖ * ‖g‖ * (|F 0| + 1 + (L : ℝ) * ‖g‖)) =
                 (fun g => (‖v‖ * (|F 0| + 1)) * ‖g‖ + (‖v‖ * (L : ℝ)) * (‖g‖ ^ 2)) := by
        ext g; ring
      rw [h_eq]
      exact h1.add h2
    have hBound_le : ∀ n, ∀ᵐ g ∂μ, ‖F_n n g‖ ≤ bound g := by
      intro n
      filter_upwards with g
      dsimp [F_n, bound]
      have hInner : |⟪v, g⟫| ≤ ‖v‖ * ‖g‖ := abs_real_inner_le_norm _ _
      have hCloseG : |Fn n g - F g| ≤ (1 : ℝ) / ((n : ℝ) + 1) := (hFn n).2.2.2.2 g
      have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
        have hpos : 1 ≤ (n : ℝ) + 1 := by
          have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
          linarith
        exact (div_le_one (by linarith)).mpr hpos
      calc
        ‖⟪v, g⟫ * Fn n g‖ = |⟪v, g⟫| * |Fn n g| := by simp [norm_mul]
        _ ≤ (‖v‖ * ‖g‖) * |Fn n g| := mul_le_mul_of_nonneg_right hInner (abs_nonneg _)
        _ ≤ (‖v‖ * ‖g‖) * (|F g| + |Fn n g - F g|) := by
          have hpos : 0 ≤ ‖v‖ * ‖g‖ := by positivity
          have h_tri : |Fn n g| ≤ |F g| + |Fn n g - F g| := by
            have h := abs_sub_abs_le_abs_sub (Fn n g) (F g)
            linarith
          nlinarith
        _ = (‖v‖ * ‖g‖) * |F g| + (‖v‖ * ‖g‖) * |Fn n g - F g| := by ring
        _ ≤ (‖v‖ * ‖g‖) * (|F 0| + (L : ℝ) * ‖g‖) + (‖v‖ * ‖g‖) * ((1 : ℝ) / ((n : ℝ) + 1)) := by
          have hFbound : |F g| ≤ |F 0| + (L : ℝ) * ‖g‖ := by
            have h := hFL.dist_le_mul 0 g
            have h' : |F 0 - F g| ≤ (L : ℝ) * ‖0 - g‖ := by
              simpa [dist_eq_norm] using h
            calc
              |F g| = |(F g - F 0) + F 0| := by ring
              _ ≤ |F g - F 0| + |F 0| := abs_add_le _ _
              _ = |F 0 - F g| + |F 0| := by rw [abs_sub_comm]
              _ ≤ (L : ℝ) * ‖0 - g‖ + |F 0| := by nlinarith
              _ = (L : ℝ) * ‖g‖ + |F 0| := by simp
              _ = |F 0| + (L : ℝ) * ‖g‖ := add_comm _ _
          have hpos : 0 ≤ ‖v‖ * ‖g‖ := by positivity
          nlinarith
        _ ≤ (‖v‖ * ‖g‖) * (|F 0| + (L : ℝ) * ‖g‖) + (‖v‖ * ‖g‖) * 1 := by
          have hpos : 0 ≤ ‖v‖ * ‖g‖ := by positivity
          nlinarith
        _ = ‖v‖ * ‖g‖ * (|F 0| + 1 + (L : ℝ) * ‖g‖) := by ring
    have hPointwise : ∀ᵐ g ∂μ, Tendsto (fun n : ℕ => F_n n g) atTop (nhds (f g)) := by
      filter_upwards with g
      dsimp [F_n, f]
      have hFnTendsto : Tendsto (fun n : ℕ => Fn n g) atTop (nhds (F g)) := by
        have hClose : Tendsto (fun n : ℕ => |Fn n g - F g|) atTop (nhds 0) := by
          have hεTendsto : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) := by
            have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
            -- h : Tendsto (fun n => 1 / (↑(n+1) : ℝ)) atTop (nhds 0)
            exact h
          apply tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds) hεTendsto
            (fun n => by positivity) (fun n => (hFn n).2.2.2.2 g)
        rw [Metric.tendsto_nhds] at hClose ⊢
        intro ε hε
        have hClose' := hClose ε hε
        filter_upwards [hClose'] with n hn
        simpa [Real.dist_eq] using hn
      have hInner : Tendsto (fun n : ℕ => ⟪v, g⟫ * Fn n g) atTop (nhds (⟪v, g⟫ * F g)) :=
        Tendsto.const_mul (⟪v, g⟫) hFnTendsto
      simpa [mul_comm] using hInner
    exact MeasureTheory.tendsto_integral_of_dominated_convergence
      bound hF_meas hBound_int hBound_le hPointwise
  -- right side via dominated convergence
  have hRightConv : Tendsto (fun n : ℕ => ∫ g, (fderiv ℝ (Fn n) g) v ∂μ) atTop (nhds (∫ g, (fderiv ℝ F g) v ∂μ)) := by
    set F_n := fun (n : ℕ) (g : EuclideanSpace ℝ (Fin d)) => (fderiv ℝ (Fn n) g) v with hF_n
    have hF_meas : ∀ n, AEStronglyMeasurable (F_n n) μ := by
      intro n
      have hContFderiv : Continuous (fderiv ℝ (Fn n)) :=
        (hFn n).1.continuous_fderiv (by norm_num)
      have hEvalCont : Continuous (fun (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) => L v) :=
        ContinuousEvalConst.continuous_eval_const v
      exact (hEvalCont.comp hContFderiv).aestronglyMeasurable
    have hBound_int : Integrable (fun _ : EuclideanSpace ℝ (Fin d) => (L : ℝ) * ‖v‖) μ :=
      MeasureTheory.integrable_const _
    have hBound_le : ∀ n, ∀ᵐ g ∂μ, ‖F_n n g‖ ≤ (L : ℝ) * ‖v‖ := by
      intro n
      filter_upwards with g
      dsimp [F_n]
      calc
        ‖(fderiv ℝ (Fn n) g) v‖ ≤ ‖fderiv ℝ (Fn n) g‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm (fderiv ℝ (Fn n) g) v
        _ ≤ (L : ℝ) * ‖v‖ := by
          have hNorm : ‖fderiv ℝ (Fn n) g‖ ≤ (L : ℝ) := norm_fderiv_le_of_lipschitz ℝ (hLipFn n)
          have hpos : 0 ≤ ‖v‖ := norm_nonneg _
          nlinarith
    have hPointwise : ∀ᵐ g ∂μ, Tendsto (fun n : ℕ => F_n n g) atTop (nhds ((fderiv ℝ F g) v)) := by
      have hDiffF : ∀ᵐ g ∂μ, DifferentiableAt ℝ F g :=
        BcoDim.Vendor.AdversarialBco.Poly.gauss_ae_diff d F L hFL
      have hDiffFn : ∀ n g, DifferentiableAt ℝ (Fn n) g := by
        intro n g
        have hContDiff : ContDiff ℝ 2 (Fn n) := (hFn n).1
        have hContDiffAt : ContDiffAt ℝ 2 (Fn n) g := hContDiff.contDiffAt
        exact hContDiffAt.differentiableAt (by norm_num)
      have hClose : ∀ n y, |Fn n y - F y| ≤ (1 : ℝ) / ((n : ℝ) + 1) := fun n => (hFn n).2.2.2.2
      have hεTendsto : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) := by
        have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        exact h
      filter_upwards [hDiffF] with g hg
      dsimp [F_n]
      exact BcoDim.Vendor.AdversarialBco.Poly.convex_squeeze F Fn (fun n => (1 : ℝ) / ((n : ℝ) + 1))
        (fun n => (hFn n).2.1) hεTendsto hClose g hg (hDiffFn · g) v
    exact MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ => (L : ℝ) * ‖v‖) hF_meas hBound_int hBound_le hPointwise
  -- conclude
  have hSeqEq : (fun n : ℕ => ∫ g, ⟪v, g⟫ * Fn n g ∂μ) = (fun n : ℕ => ∫ g, (fderiv ℝ (Fn n) g) v ∂μ) := by
    ext n; exact hStein n
  have hRightConv' : Tendsto (fun n : ℕ => ∫ g, ⟪v, g⟫ * Fn n g ∂μ) atTop (nhds (∫ g, (fderiv ℝ F g) v ∂μ)) := by
    simpa [hSeqEq] using hRightConv
  exact tendsto_nhds_unique hLeftConv hRightConv'

theorem BcoDim.Vendor.AdversarialBco.Poly.ibp_lip2 {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ≥0)
    (hFL : LipschitzWith L F) (hFc : ConvexOn ℝ Set.univ F) (v w : EuclideanSpace ℝ (Fin d)) :
    ∫ g, (⟪v, g⟫ * ⟪w, g⟫ - ⟪v, w⟫) * F g ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∫ g, ⟪v, g⟫ * fderiv ℝ F g w ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  set μ := stdGaussian (EuclideanSpace ℝ (Fin d)) with hμ
  have hIntNorm : Integrable (fun g : EuclideanSpace ℝ (Fin d) => ‖g‖) μ :=
    (IsGaussian.integrable_id (μ := μ)).norm
  have hεpos : ∀ n : ℕ, 0 < (1 : ℝ) / ((n : ℝ) + 1) := fun n => by positivity
  have hε1 : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hεT : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  choose Fn hFn using fun n : ℕ => BcoDim.Vendor.AdversarialBco.Body.smooth_convex F L hFL hFc _ (hεpos n)
  have hLipFn : ∀ n, LipschitzWith L (Fn n) := fun n => (hFn n).2.2.1
  have hClose : ∀ n y, |Fn n y - F y| ≤ (1 : ℝ) / ((n : ℝ) + 1) := fun n => (hFn n).2.2.2.2
  have hDiffFn : ∀ n g, HasFDerivAt (Fn n) (fderiv ℝ (Fn n) g) g := fun n g =>
    ((hFn n).1.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
  have hFbd : ∀ g, |F g| ≤ |F 0| + (L : ℝ) * ‖g‖ := fun g => by
    have h := hFL.dist_le_mul g 0
    rw [Real.dist_eq, dist_zero_right] at h
    have := abs_sub_abs_le_abs_sub (F g) (F 0)
    linarith
  set A := |F 0| + 1 + (L : ℝ) with hA
  have hA0 : 0 ≤ |F 0| := abs_nonneg _
  have hL0 : (0 : ℝ) ≤ L := L.coe_nonneg
  have hApos : 0 ≤ A := by positivity
  have hgexp : ∀ g : EuclideanSpace ℝ (Fin d), ‖g‖ ≤ Real.exp ‖g‖ := fun g => by
    linarith [Real.add_one_le_exp ‖g‖]
  have hexp1 : ∀ g : EuclideanSpace ℝ (Fin d), 1 ≤ Real.exp ‖g‖ := fun g => Real.one_le_exp (norm_nonneg _)
  have hFnbd : ∀ n g, |Fn n g| ≤ A * Real.exp ‖g‖ := fun n g => by
    have h1 := abs_sub_abs_le_abs_sub (Fn n g) (F g)
    have h2 := hClose n g
    have h3 := hε1 n
    have h4 := hFbd g
    nlinarith [mul_le_mul_of_nonneg_left (hgexp g) hL0,
      mul_le_mul_of_nonneg_left (hexp1 g) (by positivity : (0 : ℝ) ≤ |F 0| + 1)]
  have hStein : ∀ n, ∫ g, (⟪v, g⟫ * ⟪w, g⟫ - ⟪v, w⟫) * Fn n g ∂μ = ∫ g, ⟪v, g⟫ * fderiv ℝ (Fn n) g w ∂μ := by
    intro n
    have hΦ : ∀ g, HasFDerivAt (fun g => ⟪v, g⟫ * Fn n g)
        (⟪v, g⟫ • fderiv ℝ (Fn n) g + Fn n g • innerSL ℝ v) g := fun g =>
      ((innerSL ℝ v).hasFDerivAt).mul (hDiffFn n g)
    have hee : ∀ g : EuclideanSpace ℝ (Fin d), Real.exp ‖g‖ * Real.exp ‖g‖ = Real.exp (2 * ‖g‖) := fun g => by
      rw [← Real.exp_add]
      ring_nf
    have hb : ∀ g, |⟪v, g⟫ * Fn n g| ≤ (2 * ‖v‖ * A) * Real.exp (2 * ‖g‖) := fun g => by
      rw [abs_mul, ← hee]
      have h1 : |⟪v, g⟫| ≤ ‖v‖ * Real.exp ‖g‖ :=
        (abs_real_inner_le_norm v g).trans (mul_le_mul_of_nonneg_left (hgexp g) (norm_nonneg _))
      have h2 := mul_le_mul h1 (hFnbd n g) (abs_nonneg _) (by positivity)
      have h0 : 0 ≤ ‖v‖ * A * (Real.exp ‖g‖ * Real.exp ‖g‖) := by positivity
      nlinarith [h2, h0]
    have hb' : ∀ g, ‖⟪v, g⟫ • fderiv ℝ (Fn n) g + Fn n g • innerSL ℝ v‖ ≤
        (2 * ‖v‖ * A) * Real.exp (2 * ‖g‖) := fun g => by
      have hN : ‖fderiv ℝ (Fn n) g‖ ≤ L := norm_fderiv_le_of_lipschitz ℝ (hLipFn n)
      have h1 : |⟪v, g⟫| ≤ ‖v‖ * Real.exp ‖g‖ :=
        (abs_real_inner_le_norm v g).trans (mul_le_mul_of_nonneg_left (hgexp g) (norm_nonneg _))
      have hLA : (L : ℝ) ≤ A := by linarith
      have hnorm : ‖⟪v, g⟫ • fderiv ℝ (Fn n) g + Fn n g • innerSL ℝ v‖ ≤
          |⟪v, g⟫| * ‖fderiv ℝ (Fn n) g‖ + |Fn n g| * ‖v‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, innerSL_apply_norm]
      rw [← hee]
      have e1 := mul_le_mul h1 hN (norm_nonneg _) (by positivity)
      have e2 := mul_le_mul_of_nonneg_right (hFnbd n g) (norm_nonneg v)
      have e3 : ‖v‖ * Real.exp ‖g‖ * L ≤ ‖v‖ * A * (Real.exp ‖g‖ * Real.exp ‖g‖) := by
        have := mul_le_mul hLA (hexp1 g) zero_le_one hApos
        have h0 : 0 ≤ ‖v‖ * Real.exp ‖g‖ := by positivity
        nlinarith [mul_le_mul_of_nonneg_left this h0]
      have e4 : A * Real.exp ‖g‖ * ‖v‖ ≤ ‖v‖ * A * (Real.exp ‖g‖ * Real.exp ‖g‖) := by
        have h0 : 0 ≤ ‖v‖ * A * Real.exp ‖g‖ := by positivity
        nlinarith [mul_le_mul_of_nonneg_left (hexp1 g) h0]
      linarith
    have hS := BcoDim.Vendor.AdversarialBco.Body.stein_dir (fun g => ⟪v, g⟫ * Fn n g) _ hΦ (2 * ‖v‖ * A) 2 hb hb' w
    simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul] at hS
    have iFn : Integrable (Fn n) μ := BcoDim.Vendor.AdversarialBco.Poly.integrable_of_lipschitz _ L (hLipFn n)
    have iM := (BcoDim.Vendor.AdversarialBco.Poly.integrable_moments (Fn n) L (hLipFn n) v w).2.1
    have iD : Integrable (fun g => ⟪v, g⟫ * fderiv ℝ (Fn n) g w) μ := by
      refine Integrable.mono' (hIntNorm.const_mul (‖v‖ * (L * ‖w‖))) ?_ (Eventually.of_forall fun g => ?_)
      · exact ((continuous_const.inner continuous_id).mul
          (((hFn n).1.continuous_fderiv (by norm_num)).clm_apply continuous_const)).aestronglyMeasurable
      · rw [norm_mul, Real.norm_eq_abs]
        have hN : ‖fderiv ℝ (Fn n) g w‖ ≤ L * ‖w‖ :=
          ((fderiv ℝ (Fn n) g).le_opNorm w).trans
            (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ (hLipFn n)) (norm_nonneg _))
        have := mul_le_mul (abs_real_inner_le_norm v g) hN (norm_nonneg _) (by positivity)
        linarith
    have e1 : ∫ g, ⟪w, g⟫ * (⟪v, g⟫ * Fn n g) ∂μ =
        ∫ g, (⟪v, g⟫ * ⟪w, g⟫ - ⟪v, w⟫) * Fn n g ∂μ + ⟪v, w⟫ * ∫ g, Fn n g ∂μ := by
      rw [← integral_const_mul, ← integral_add iM (iFn.const_mul _)]
      congr 1
      funext g
      ring
    have e2 : ∫ g, (⟪v, g⟫ * fderiv ℝ (Fn n) g w + Fn n g * ⟪v, w⟫) ∂μ =
        ∫ g, ⟪v, g⟫ * fderiv ℝ (Fn n) g w ∂μ + ⟪v, w⟫ * ∫ g, Fn n g ∂μ := by
      rw [integral_add iD (iFn.mul_const _), integral_mul_const]
      ring
    linarith [hS, e1, e2]
  have iMF := (BcoDim.Vendor.AdversarialBco.Poly.integrable_moments F L hFL v w).2.1
  have iH : Integrable (fun g : EuclideanSpace ℝ (Fin d) => ⟪v, g⟫ * ⟪w, g⟫ - ⟪v, w⟫) μ := by
    have := (BcoDim.Vendor.AdversarialBco.Poly.integrable_moments (fun _ => (1 : ℝ)) 0 (LipschitzWith.const 1) v w).2.1
    simpa using this
  have hLeft : Tendsto (fun n : ℕ => ∫ g, (⟪v, g⟫ * ⟪w, g⟫ - ⟪v, w⟫) * Fn n g ∂μ) atTop
      (nhds (∫ g, (⟪v, g⟫ * ⟪w, g⟫ - ⟪v, w⟫) * F g ∂μ)) := by
    have hbd : ∀ n : ℕ, ‖∫ g, (⟪v, g⟫ * ⟪w, g⟫ - ⟪v, w⟫) * Fn n g ∂μ - ∫ g, (⟪v, g⟫ * ⟪w, g⟫ - ⟪v, w⟫) * F g ∂μ‖ ≤
        (1 : ℝ) / ((n : ℝ) + 1) * ∫ g, ‖⟪v, g⟫ * ⟪w, g⟫ - ⟪v, w⟫‖ ∂μ := by
      intro n
      have iMn := (BcoDim.Vendor.AdversarialBco.Poly.integrable_moments (Fn n) L (hLipFn n) v w).2.1
      rw [← integral_sub iMn iMF, ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (integral_mono (iMn.sub iMF).norm (iH.norm.const_mul _) fun g => ?_)
      dsimp only
      rw [← mul_sub, norm_mul, mul_comm (1 / _), Real.norm_eq_abs (Fn n g - F g)]
      exact mul_le_mul_of_nonneg_left (hClose n g) (norm_nonneg _)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) hbd ?_
    simpa using hεT.mul_const (∫ g, ‖⟪v, g⟫ * ⟪w, g⟫ - ⟪v, w⟫‖ ∂μ)
  have hRight : Tendsto (fun n : ℕ => ∫ g, ⟪v, g⟫ * fderiv ℝ (Fn n) g w ∂μ) atTop
      (nhds (∫ g, ⟪v, g⟫ * fderiv ℝ F g w ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun g => (‖v‖ * (L * ‖w‖)) * ‖g‖) (fun n => ?_)
      (hIntNorm.const_mul _) (fun n => Eventually.of_forall fun g => ?_) ?_
    · exact ((continuous_const.inner continuous_id).mul
        (((hFn n).1.continuous_fderiv (by norm_num)).clm_apply continuous_const)).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs]
      have hN : ‖fderiv ℝ (Fn n) g w‖ ≤ L * ‖w‖ :=
        ((fderiv ℝ (Fn n) g).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ (hLipFn n)) (norm_nonneg _))
      have := mul_le_mul (abs_real_inner_le_norm v g) hN (norm_nonneg _) (by positivity)
      linarith
    · filter_upwards [BcoDim.Vendor.AdversarialBco.Poly.gauss_ae_diff d F L hFL] with g hg
      exact (BcoDim.Vendor.AdversarialBco.Poly.convex_squeeze F Fn _ (fun n => (hFn n).2.1) hεT hClose g hg
        (fun n => (hDiffFn n g).differentiableAt) w).const_mul _
  have hRight' : Tendsto (fun n : ℕ => ∫ g, (⟪v, g⟫ * ⟪w, g⟫ - ⟪v, w⟫) * Fn n g ∂μ) atTop
      (nhds (∫ g, ⟪v, g⟫ * fderiv ℝ F g w ∂μ)) := by
    simpa only [hStein] using hRight
  exact tendsto_nhds_unique hLeft hRight'


/-! ## The certificate proposition (a), the Gaussian position lemma and the assemblies -/

namespace BcoDim.Vendor.AdversarialBco.Poly

/-! ## The statements of `BcoDim/Vendor/AdversarialBco/Poly/PosGauss.lean` -/

theorem ibpLip : IbpLip := fun _ F L hL hc v w => ⟨ibp_lip1 F L hL hc v, ibp_lip2 F L hL hc v w⟩

end BcoDim.Vendor.AdversarialBco.Poly
