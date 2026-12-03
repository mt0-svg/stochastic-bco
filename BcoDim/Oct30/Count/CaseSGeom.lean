/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.TopHyp
public import BcoDim.Oct30.Count.HingeFrame

@[expose] public section

/-!
# Lemma 7.7 of the paper, Case S: the squeezed coordinates and the read map

At a parameter `θ = (fr₁, λ_t, fr)` of the top octave and a
direction `g` of the first frame. Write `fr₁ = (m₁, A₁, S₁)`, `fr = (m⋆, L⋆, S⋆)`, `r_z = 1.1 D₁` (`sRz`) and `N` the
gauge of `E''` about `m₁` (`ellGauge`).

* The direction of the second frame `g⋆ = (S₁ L⋆)ᵀ g` (`sDir`), so that the lead of the point `m⋆ + L⋆ y` is `⟪g⋆, y⟫`
  when `⟪g, z⋆⟫ = 0`, and the squeeze `B_g` (`sB`) of Lemma 7.4 of the paper.
* The loss of the inner octaves in the squeezed coordinates `y'`: `Ψ = hingeSq F κ₂ G D g⋆` (`sPsi`), with
  `F(y) = E₂(m⋆ + L⋆ y)` (`sF`), and its scale `c_ψ = c_E + (5/2 · 2^{1/2})⁻¹` (`sC`), so that `Ψ/c_ψ` is
  `(5/2) 2^{1/2} D^{-1/2}`-Lipschitz (`C_L = 2^{1/2}`).
* The read map: with `u = m⋆ + L⋆ B_g y' - m₁` (`sU`) and `ρ = max(1, N(u))` (`sRho`), the point `z = S₁(ρ⁻¹ u)`
  (`sZ`) of the first frame, the radial projection of `u` into `E''` read in the first frame. A read of `Ψ` at `y'` is
  the read of the loss `φ = topLoss f θ` of the top octave at `z` plus the known term `c_E β(ρ) + α (τ_h - ⟪g⋆, B_g y'⟫)₊`
  (`sH`): `Ψ(y') = φ(z) + sH(y')` (`sPsi_eq`, from `A₁ S₁ = I`).
* Every read point is in `E''`, so `φ(z) ≤ f(x°) + 2 h₁ + 11` (`topLoss_sZ_le_crude`), which bills a play off the good
  events crudely; `φ(z) ≤ Ψ(y')` (`topLoss_sZ_le`); `|z| ≤ 2^{1/2} r_z` (`norm_sZ_le`) and the lead of `z` is
  `ρ⁻¹ ⟪g⋆, B_g y'⟫` (`inner_sZ`).
* `HingeHyp` for `F` from `FaLeaderHyp` (`sF_hingeHyp`): the cloud value bound of Lemma 4.8 of the paper and
  `Frame2PathOK`.
* Measurability of `z` and of the known term in `((θ, g), y')`.
-/

open MeasureTheory Real
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Oct30.Count

open Anchor

variable {D : ℕ}

/-! ### The definitions -/

/-- The gauge radius of the second frame, `r_z = 1.1 D₁`. -/
noncomputable def sRz (k : LGConst) (D : ℕ) (G : ℝ) : ℝ := 1.1 * topD1 k D G

/-- The direction of the second frame, `g⋆ = (S₁ L⋆)ᵀ g`. -/
noncomputable def sDir (θ : TopParam D) (g : Euc D) : Euc D :=
  ContinuousLinearMap.adjoint (θ.1.2.2.comp θ.2.2.2.1) g

/-- The squeeze `B_g` of Lemma 7.4 of the paper along `g⋆`. -/
noncomputable def sB (G : ℝ) (θ : TopParam D) (g : Euc D) : Euc D →L[ℝ] Euc D :=
  sqz (sDir θ g) (hingeB (topKappa2 D) G D (sDir θ g))

/-- The displacement from `m₁` of the point of `y'`: `u = m⋆ + L⋆ B_g y' - m₁`. -/
noncomputable def sU (G : ℝ) (θ : TopParam D) (g y : Euc D) : Euc D :=
  θ.2.2.1 + θ.2.2.2.1 (sB G θ g y) - θ.1.1

/-- `ρ = max(1, N(u))`. -/
noncomputable def sRho (k : LGConst) (G : ℝ) (θ : TopParam D) (g y : Euc D) : ℝ :=
  max 1 (ellGauge (sRz k D G) θ.1.2.2 (sU G θ g y))

/-- The read point in the first frame, `z = S₁(ρ⁻¹ u)`. -/
noncomputable def sZ (k : LGConst) (G : ℝ) (θ : TopParam D) (g y : Euc D) : Euc D :=
  θ.1.2.2 ((sRho k G θ g y)⁻¹ • sU G θ g y)

/-- The hinge of Lemma 7.4 of the paper at `B_g y'`, `α (τ_h - ⟪g⋆, B_g y'⟫)₊`. -/
noncomputable def sHinge (G : ℝ) (θ : TopParam D) (g y : Euc D) : ℝ :=
  320 * topKappa2 D * max (0.95 * (3 * G / 80) - ⟪sDir θ g, sB G θ g y⟫) 0

/-- The known part of a read, `c_E β(ρ) + α (τ_h - ⟪g⋆, B_g y'⟫)₊`. -/
noncomputable def sH (k : LGConst) (G : ℝ) (θ : TopParam D) (g y : Euc D) : ℝ :=
  frameCE * betaR (sRho k G θ g y) + sHinge G θ g y

/-- The loss of the second frame in its coordinates, `F(y) = E₂(m⋆ + L⋆ y)`. -/
noncomputable def sF (k : LGConst) (G : ℝ) (f : Euc D → ℝ) (θ : TopParam D) (y : Euc D) : ℝ :=
  ellExt (sRz k D G) θ.1 f (θ.2.2.1 + θ.2.2.2.1 y)

/-- The loss of the inner octaves in the squeezed coordinates, `Ψ(y') = ψ_g(B_g y')`. -/
noncomputable def sPsi (k : LGConst) (G : ℝ) (f : Euc D → ℝ) (θ : TopParam D) (g : Euc D) : Euc D → ℝ :=
  hingeSq (sF k G f θ) (topKappa2 D) G D (sDir θ g)

/-- The scale `c_ψ = c_E + (5/2 · 2^{1/2})⁻¹` of the inner loss. -/
noncomputable def sC : ℝ := frameCE + 1 / (5 / 2 * √2)

lemma frameCE_pos : 0 < frameCE := by unfold frameCE; positivity

lemma sC_pos : 0 < sC := by have := frameCE_pos; unfold sC; positivity

lemma one_le_frameCE : 1 ≤ frameCE := by
  have h := Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)
  rw [Real.sqrt_one] at h
  unfold frameCE
  linarith

lemma one_le_sC : 1 ≤ sC := by
  have h := one_le_frameCE
  have : 0 ≤ 1 / (5 / 2 * √(2 : ℝ)) := by positivity
  unfold sC
  linarith

lemma topKappa2_nonneg : 0 ≤ topKappa2 D := Real.rpow_nonneg (Nat.cast_nonneg D) _

/-! ### The read: `Ψ(y') = φ(z) + known` -/

section Read

variable {k : LGConst} {G : ℝ} {f : Euc D → ℝ} {θ : TopParam D} {g y : Euc D}

lemma one_le_sRho : 1 ≤ sRho k G θ g y := le_max_left _ _

lemma sRho_pos : 0 < sRho k G θ g y := zero_lt_one.trans_le one_le_sRho

lemma sH_nonneg : 0 ≤ sH k G θ g y := by
  have h1 : 0 ≤ betaR (sRho k G θ g y) := by
    have h := one_le_sRho (k := k) (G := G) (θ := θ) (g := g) (y := y)
    unfold betaR
    have : 0 ≤ (sRho k G θ g y - 1) ^ 2 / (2 * sRho k G θ g y) := by
      have := sRho_pos (k := k) (G := G) (θ := θ) (g := g) (y := y)
      positivity
    linarith
  have h2 : 0 ≤ sHinge G θ g y := by
    unfold sHinge
    have := topKappa2_nonneg (D := D)
    have := le_max_right (0.95 * (3 * G / 80) - ⟪sDir θ g, sB G θ g y⟫) 0
    positivity
  unfold sH
  have := frameCE_pos
  positivity

/-- **The read.** `Ψ(y') = φ(z) + c_E β(ρ) + α (τ_h - ⟪g⋆, B_g y'⟫)₊`, from `A₁ S₁ = I`. -/
lemma sPsi_eq (hAS : ∀ z, θ.1.2.1 (θ.1.2.2 z) = z) (y : Euc D) :
    sPsi k G f θ g y = topLoss f θ (sZ k G θ g y) + sH k G θ g y := by
  unfold sPsi hingeSq hingeψ sF sZ sH sHinge sRho topLoss ellExt
  rw [hAS]
  unfold sU sB
  ring

lemma inv_comp_of_hyp {C : ℝ} {a : ℕ} {xo : Euc D} (H : FaLeaderHyp k C a G f xo θ) (z : Euc D) :
    θ.1.2.1 (θ.1.2.2 z) = z := by
  have h := congrArg (fun T : L D => T z) H.inv.2
  simpa using h

/-- A read of `φ` through the map is at most the read of `Ψ`. -/
lemma topLoss_sZ_le (hAS : ∀ z, θ.1.2.1 (θ.1.2.2 z) = z) (y : Euc D) :
    topLoss f θ (sZ k G θ g y) ≤ sPsi k G f θ g y := by
  rw [sPsi_eq hAS]
  have := sH_nonneg (k := k) (G := G) (θ := θ) (g := g) (y := y)
  linarith

/-! ### The gauge of `E''` -/

lemma ellGauge_sq (r : ℝ) (S : L D) (u : Euc D) :
    ellGauge r S u ^ 2 = ‖u‖ ^ 2 / 18 + ‖S u‖ ^ 2 / (2 * r ^ 2) := by
  rw [ellGauge, Real.sq_sqrt (by positivity)]

lemma norm_le_ellGauge (r : ℝ) (S : L D) (u : Euc D) : ‖u‖ ≤ √18 * ellGauge r S u := by
  have h := ellGauge_sq r S u
  have h0 : 0 ≤ ellGauge r S u := Real.sqrt_nonneg _
  have hX : 0 ≤ ‖S u‖ ^ 2 / (2 * r ^ 2) := by positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg u) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num), h]
  linarith

lemma norm_S_le_ellGauge {r : ℝ} (hr : 0 < r) (S : L D) (u : Euc D) : ‖S u‖ ≤ √2 * r * ellGauge r S u := by
  have h := ellGauge_sq r S u
  have h0 : 0 ≤ ellGauge r S u := Real.sqrt_nonneg _
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), h]
  have hr2 : 0 < 2 * r ^ 2 := by positivity
  have hX : 0 ≤ ‖u‖ ^ 2 / 18 := by positivity
  have e : 2 * r ^ 2 * (‖S u‖ ^ 2 / (2 * r ^ 2)) = ‖S u‖ ^ 2 := by field_simp
  nlinarith

/-- The projected displacement has norm at most `18^{1/2}`. -/
lemma norm_rho_inv_sU_le : ‖(sRho k G θ g y)⁻¹ • sU G θ g y‖ ≤ √18 := by
  have hρ := sRho_pos (k := k) (G := G) (θ := θ) (g := g) (y := y)
  have hN : ellGauge (sRz k D G) θ.1.2.2 (sU G θ g y) ≤ sRho k G θ g y := le_max_right _ _
  have h := norm_le_ellGauge (sRz k D G) θ.1.2.2 (sU G θ g y)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le), inv_mul_le_iff₀ hρ]
  have : √18 * ellGauge (sRz k D G) θ.1.2.2 (sU G θ g y) ≤ √18 * sRho k G θ g y :=
    mul_le_mul_of_nonneg_left hN (Real.sqrt_nonneg _)
  linarith

/-- **The norm of the answer.** `|z| ≤ 2^{1/2} r_z`. -/
lemma norm_sZ_le (hr : 0 < sRz k D G) : ‖sZ k G θ g y‖ ≤ √2 * sRz k D G := by
  have hρ := sRho_pos (k := k) (G := G) (θ := θ) (g := g) (y := y)
  have hN : ellGauge (sRz k D G) θ.1.2.2 (sU G θ g y) ≤ sRho k G θ g y := le_max_right _ _
  have h := norm_S_le_ellGauge hr θ.1.2.2 (sU G θ g y)
  unfold sZ
  rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le), inv_mul_le_iff₀ hρ]
  have : √2 * sRz k D G * ellGauge (sRz k D G) θ.1.2.2 (sU G θ g y) ≤ √2 * sRz k D G * sRho k G θ g y :=
    mul_le_mul_of_nonneg_left hN (by positivity)
  linarith

/-- **The lead of the answer.** For `g` orthogonal to `z⋆ = S₁(m⋆ - m₁)`, `⟪g, z⟫ = ρ⁻¹ ⟪g⋆, B_g y'⟫`. -/
lemma inner_sZ (hg : g ∈ topDir θ) :
    ⟪g, sZ k G θ g y⟫ = (sRho k G θ g y)⁻¹ * ⟪sDir θ g, sB G θ g y⟫ := by
  have hg' : ⟪g, θ.1.2.2 (θ.2.2.1 - θ.1.1)⟫ = 0 := by
    rw [real_inner_comm]; exact hg
  have hu : sU G θ g y = (θ.2.2.1 - θ.1.1) + θ.2.2.2.1 (sB G θ g y) := by unfold sU; abel
  unfold sZ
  rw [map_smul, real_inner_smul_right, hu, map_add, inner_add_right, hg', zero_add, sDir,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply]

end Read

/-! ### The events of the frames -/

section Hyp

variable {k : LGConst} {C : ℝ} {a : ℕ} {G : ℝ} {f : Euc D → ℝ} {xo : Euc D} {θ : TopParam D}

/-- **The crude bill.** Every read point lies in `E''`, so `φ(z) ≤ f(x°) + 2 h₁ + 11`. -/
lemma topLoss_sZ_le_crude (hf : f ∈ LossB D) (H : FaLeaderHyp k C a G f xo θ) (g y : Euc D) :
    topLoss f θ (sZ k G θ g y) ≤ f xo + 2 * topH1 D G + 11 := by
  have hAS := inv_comp_of_hyp H
  have hpt : topLoss f θ (sZ k G θ g y) = ext f (θ.1.1 + (sRho k G θ g y)⁻¹ • sU G θ g y) := by
    unfold topLoss sZ; rw [hAS]
  have hl := ext_lip hf (θ.1.1 + (sRho k G θ g y)⁻¹ • sU G θ g y) θ.1.1
  rw [add_sub_cancel_left] at hl
  have hn := norm_rho_inv_sU_le (k := k) (G := G) (θ := θ) (g := g) (y := y)
  have hm := ext_m1_le_mean (θ := θ) hf
  have hmean := H.mean
  have h18 : √(18 : ℝ) ≤ 4.25 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [hpt]
  have := (abs_le.1 hl).2
  nlinarith

/-- `f(x°) ≤ φ(z)` at every point. -/
lemma fxo_le_topLoss (hf : f ∈ LossB D) (hxo : xo ∈ Metric.closedBall (0 : Euc D) 1)
    (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) (z : Euc D) : f xo ≤ topLoss f θ z :=
  fxo_le_ext hf hxo hmin _

lemma sRz_pos (hk : k.Valid) (hD : 1 ≤ D) : 0 < sRz k D G := by
  have := topD1_pos hk hD G
  unfold sRz
  positivity

/-- `E₂(m⋆ + L⋆ y) = c_E e₂(R(m⋆ - m₁) + R L⋆ y)`, `R = f2Equiv S₁ r_z`. -/
lemma sF_eq (y : Euc D) :
    sF k G f θ y = f2cE * ext (f2Loss f θ.1.1 (f2Equiv θ.1.2.2 (sRz k D G)))
      (f2Equiv θ.1.2.2 (sRz k D G) (θ.2.2.1 - θ.1.1) + f2Equiv θ.1.2.2 (sRz k D G) (θ.2.2.2.1 y)) := by
  unfold sF
  rw [ellExt_eq (R := f2Equiv θ.1.2.2 (sRz k D G)) (ellGauge_eq _ _), ← map_add]
  congr 3
  abel

/-- **The hypotheses of Lemma 7.4 of the paper** on the events of the two frames: `F` convex, `c_E (5/2) (2/D)^{1/2}`-
Lipschitz, of cloud value at most `f(x°) + 5 κ₂ G`. -/
theorem sF_hingeHyp (hf : f ∈ LossB D) (H : FaLeaderHyp k C a G f xo θ) (hG : 0 < G) :
    HingeHyp (sF k G f θ) (frameCE * (5 / 2) * √(2 / D)) (f xo) (topKappa2 D) G where
  convex := by
    set R := f2Equiv θ.1.2.2 (sRz k D G)
    have hR : ∀ z, ‖R z‖ ^ 2 = ‖z‖ ^ 2 / 18 + ‖θ.1.2.2 z‖ ^ 2 / (2 * sRz k D G ^ 2) :=
      f2Equiv_norm_sq θ.1.2.2 (sRz k D G)
    have hc := (ext_convex_lipschitz (f2Loss_mem (m1 := θ.1.1) hf hR)).1
    have h1 := ((hc.translate_right (R (θ.2.2.1 - θ.1.1))).comp_linearMap
      (((R : Euc D →L[ℝ] Euc D).comp θ.2.2.2.1 : Euc D →L[ℝ] Euc D) : Euc D →ₗ[ℝ] Euc D)).smul f2cE_pos.le
    refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
    have h2 := h1.2 (Set.mem_univ x) (Set.mem_univ y) hs ht hst
    simp only [sF_eq, R] at h2 ⊢
    simpa [smul_eq_mul] using h2
  lip_nonneg := by have := frameCE_pos; positivity
  lip := fun x y => by
    set R := f2Equiv θ.1.2.2 (sRz k D G)
    have hR : ∀ z, ‖R z‖ ^ 2 = ‖z‖ ^ 2 / 18 + ‖θ.1.2.2 z‖ ^ 2 / (2 * sRz k D G ^ 2) :=
      f2Equiv_norm_sq θ.1.2.2 (sRz k D G)
    have hl := ext_lip (f2Loss_mem (m1 := θ.1.1) hf hR) (R (θ.2.2.1 - θ.1.1) + R (θ.2.2.2.1 x))
      (R (θ.2.2.1 - θ.1.1) + R (θ.2.2.2.1 y))
    rw [add_sub_add_left_eq_sub, ← map_sub, ← map_sub] at hl
    have hg := H.path2.2.2 (x - y)
    rw [ellGauge_eq] at hg
    have hc0 := f2cE_pos
    rw [sF_eq, sF_eq, ← mul_sub, abs_mul, abs_of_pos hc0, frameCE_eq]
    calc f2cE * |_| ≤ f2cE * (5 / 2 * ‖R (θ.2.2.2.1 (x - y))‖) := mul_le_mul_of_nonneg_left hl hc0.le
      _ ≤ f2cE * (5 / 2 * (√(2 / D) * ‖x - y‖)) := by gcongr; exact hg
      _ = f2cE * (5 / 2) * √(2 / D) * ‖x - y‖ := by ring
  cloud := by
    have h := H.frame2.1
    have e : 2 * frameCE * topH2 D G = 5 * topKappa2 D * G := by
      unfold topH2; field_simp [frameCE_pos.ne']
    rw [e] at h
    unfold sF sRz
    linarith
  κ_nonneg := topKappa2_nonneg
  G_pos := hG

end Hyp

/-! ### Measurability in `((θ, g), y')` -/

section Meas

lemma continuous_dirMap : Continuous fun q : (L D × L D) × Euc D => ContinuousLinearMap.adjoint (q.1.1.comp q.1.2) q.2 :=
  (ContinuousLinearMap.adjoint.continuous.comp (continuous_fst.fst.clm_comp continuous_fst.snd)).clm_apply
    continuous_snd

lemma measurable_sDir : Measurable fun p : TopParam D × Euc D => sDir p.1 p.2 := by
  have h1 : Measurable fun p : TopParam D × Euc D => ((p.1.1.2.2, p.1.2.2.2.1), p.2) :=
    (measurable_fst.fst.snd.snd.prodMk measurable_fst.snd.snd.snd.fst).prodMk measurable_snd
  have h := continuous_dirMap.measurable.comp h1
  exact h

lemma measurable_clmApply : Measurable fun q : L D × Euc D => q.1 q.2 :=
  (continuous_fst.clm_apply continuous_snd).measurable

lemma measurable_sB (G : ℝ) : Measurable fun p : (TopParam D × Euc D) × Euc D => sB G p.1.1 p.1.2 p.2 := by
  have hv : Measurable fun p : (TopParam D × Euc D) × Euc D => sDir p.1.1 p.1.2 :=
    measurable_sDir.comp measurable_fst
  have hu : Measurable fun p : (TopParam D × Euc D) × Euc D => unitDir (sDir p.1.1 p.1.2) := by
    unfold unitDir
    exact hv.norm.inv.smul hv
  have hb : Measurable fun p : (TopParam D × Euc D) × Euc D => hingeB (topKappa2 D) G D (sDir p.1.1 p.1.2) := by
    unfold hingeB
    exact measurable_const.min (measurable_const.div (measurable_const.mul hv.norm))
  have e : (fun p : (TopParam D × Euc D) × Euc D => sB G p.1.1 p.1.2 p.2) = fun p =>
      p.2 - ((1 - hingeB (topKappa2 D) G D (sDir p.1.1 p.1.2)) * ⟪unitDir (sDir p.1.1 p.1.2), p.2⟫) •
        unitDir (sDir p.1.1 p.1.2) := by
    funext p
    rw [sB, sqz_apply]
  rw [e]
  exact measurable_snd.sub (((measurable_const.sub hb).mul (hu.inner measurable_snd)).smul hu)

lemma measurable_sU (G : ℝ) : Measurable fun p : (TopParam D × Euc D) × Euc D => sU G p.1.1 p.1.2 p.2 := by
  have hp : Measurable fun p : (TopParam D × Euc D) × Euc D => (p.1.1.2.2.2.1, sB G p.1.1 p.1.2 p.2) :=
    measurable_fst.fst.snd.snd.snd.fst.prodMk (measurable_sB G)
  have hL : Measurable fun p : (TopParam D × Euc D) × Euc D => p.1.1.2.2.2.1 (sB G p.1.1 p.1.2 p.2) :=
    measurable_clmApply.comp hp
  have hm : Measurable fun p : (TopParam D × Euc D) × Euc D => p.1.1.2.2.1 + p.1.1.2.2.2.1 (sB G p.1.1 p.1.2 p.2) -
      p.1.1.1.1 := (measurable_fst.fst.snd.snd.fst.add hL).sub measurable_fst.fst.fst.fst
  exact hm

lemma continuous_ellGauge (r : ℝ) : Continuous fun q : L D × Euc D => ellGauge r q.1 q.2 := by
  unfold ellGauge
  exact (((continuous_snd.norm.pow 2).div_const _).add
    (((continuous_fst.clm_apply continuous_snd).norm.pow 2).div_const _)).sqrt

lemma measurable_sRho (k : LGConst) (G : ℝ) :
    Measurable fun p : (TopParam D × Euc D) × Euc D => sRho k G p.1.1 p.1.2 p.2 := by
  have hp : Measurable fun p : (TopParam D × Euc D) × Euc D => (p.1.1.1.2.2, sU G p.1.1 p.1.2 p.2) :=
    measurable_fst.fst.fst.snd.snd.prodMk (measurable_sU G)
  have hN := (continuous_ellGauge (D := D) (sRz k D G)).measurable.comp hp
  have h := Measurable.max (measurable_const (a := (1 : ℝ))) hN
  exact h

/-- The read map is measurable in `((θ, g), y')`. -/
lemma measurable_sZ (k : LGConst) (G : ℝ) :
    Measurable fun p : (TopParam D × Euc D) × Euc D => sZ k G p.1.1 p.1.2 p.2 := by
  have hv : Measurable fun p : (TopParam D × Euc D) × Euc D => (sRho k G p.1.1 p.1.2 p.2)⁻¹ • sU G p.1.1 p.1.2 p.2 :=
    (measurable_sRho k G).inv.smul (measurable_sU G)
  have hp : Measurable fun p : (TopParam D × Euc D) × Euc D =>
      (p.1.1.1.2.2, (sRho k G p.1.1 p.1.2 p.2)⁻¹ • sU G p.1.1 p.1.2 p.2) :=
    measurable_fst.fst.fst.snd.snd.prodMk hv
  have h : Measurable fun p : (TopParam D × Euc D) × Euc D =>
      p.1.1.1.2.2 ((sRho k G p.1.1 p.1.2 p.2)⁻¹ • sU G p.1.1 p.1.2 p.2) := measurable_clmApply.comp hp
  exact h

/-- The known term is measurable in `((θ, g), y')`. -/
lemma measurable_sH (k : LGConst) (G : ℝ) :
    Measurable fun p : (TopParam D × Euc D) × Euc D => sH k G p.1.1 p.1.2 p.2 := by
  have h := measurable_sRho (D := D) k G
  have hβ : Measurable fun p : (TopParam D × Euc D) × Euc D => betaR (sRho k G p.1.1 p.1.2 p.2) := by
    unfold betaR
    exact (measurable_const.mul (h.sub measurable_const)).add
      (((h.sub measurable_const).pow_const 2).div (measurable_const.mul h))
  have hi : Measurable fun p : (TopParam D × Euc D) × Euc D => ⟪sDir p.1.1 p.1.2, sB G p.1.1 p.1.2 p.2⟫ :=
    (measurable_sDir.comp measurable_fst).inner (measurable_sB G)
  have hs : Measurable fun p : (TopParam D × Euc D) × Euc D =>
      frameCE * betaR (sRho k G p.1.1 p.1.2 p.2) +
        320 * topKappa2 D * max (0.95 * (3 * G / 80) - ⟪sDir p.1.1 p.1.2, sB G p.1.1 p.1.2 p.2⟫) 0 :=
    (measurable_const.mul hβ).add (measurable_const.mul ((measurable_const.sub hi).max measurable_const))
  exact hs

end Meas

end BcoDim.Oct30.Count
