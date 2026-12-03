/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.CaseSGeom
public import BcoDim.Oct30.Count.BBLeaderH

@[expose] public section

/-!
# Lemma 7.7 of the paper, Case S: the frame of the inner octaves

Lemma 7.4 of the paper on the events of the two frames, and
the frame (F1) to (F4) of the inner octaves for the loss `ψ = Ψ/c_ψ` in the squeezed coordinates (`sStageFrame`,
whether or not a comparator exists; `sOctFrame`, when the comparator `u` of the top octave leads by more than `τ₁`),
and the facts Lemma 7.6 of the paper reads at the comparator. All statements are at one parameter `θ` of the events
`FaLeaderHyp` and one direction `g` orthogonal to `z⋆`.

* The comparator. When `⟪g, u⟫ > τ₁`, `t = τ₁/⟪g, u⟫` (`cT`), `u'' = m₁ + A₁(t u)` (`cPt`), a point of the segment from
  `m₁` to `x°`, lies in `E''` (`ellGauge_cPt_le`), has `e(u'') ≤ f(x°) + 2 h₁` (`ext_cPt_le`); its coordinates
  `y'' = S⋆(u'' - m⋆)` (`cY`) in the second frame have lead `⟪g⋆, y''⟫ = τ₁` (`inner_sDir_cY`) and norm at most
  `1.01 D⋆` (`norm_cY_le`). Item 3 of Lemma 7.4 of the paper gives `v = (1 - s) B_g⁻¹ y''` (`cV`).
* Lemma 7.6 of the paper at `v`: `Ψ = bbPsi` (`sPsi_eq_bbPsi`), `|A v| ≤ 2.1` (`norm_A_cV_le`), first lead
  `⟪b_g g⋆, v⟫ = (1 - s) τ₁` (`inner_gt_cV`).
* The far body `K = {|y'| ≤ ρ, Ψ(y') ≤ f(x°) + b}` (`sKout`): convex, holding the origin, of Gaussian width at most
  `ρ/D⋆ (W + D⋆)` with `W` the width of Lemma 4.8 of the paper (`sKout_width`).
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Oct30.Count

open Anchor

/-! ### Jensen for the smoothed loss -/

section Smooth

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

lemma le_smoothed_of_convex {φ : E → ℝ} (hc : ConvexOn ℝ Set.univ φ) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (s : ℝ) (x : E) : φ x ≤ smoothed φ s x := by
  have hid : Integrable (fun w : E => w) (stdGaussian E) := IsGaussian.integrable_id
  have hsm : Integrable (fun w : E => s • w) (stdGaussian E) := hid.smul s
  have hi : Integrable (fun w : E => x + s • w) (stdGaussian E) := (integrable_const x).add hsm
  have h := hc.map_integral_le (f := fun w : E => x + s • w) (μ := stdGaussian E)
    (Stage.continuous_of_lip hlip).continuousOn isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _) hi
    (Stage.integrable_comp_affine hL hlip x s)
  have e : ∫ w, (x + s • w) ∂stdGaussian E = x := by
    rw [integral_add (integrable_const x) hsm, integral_smul, integral_id_stdGaussian]
    simp
  rw [e] at h
  exact h

omit [BorelSpace E] in
lemma smoothed_div (φ : E → ℝ) (c s : ℝ) (x : E) :
    smoothed (fun y => φ y / c) s x = smoothed φ s x / c := by
  unfold smoothed
  exact integral_div c _

end Smooth

variable {D : ℕ}

/-! ### The gauge is a norm -/

lemma ellGauge_add (r : ℝ) (S : L D) (x y : Euc D) : ellGauge r S (x + y) ≤ ellGauge r S x + ellGauge r S y := by
  rw [ellGauge_eq, ellGauge_eq, ellGauge_eq, map_add]
  exact norm_add_le _ _

lemma ellGauge_neg (r : ℝ) (S : L D) (x : Euc D) : ellGauge r S (-x) = ellGauge r S x := by
  rw [ellGauge_eq, ellGauge_eq, map_neg, norm_neg]

/-! ### The definitions of the comparator -/

/-- The ratio `t = τ₁/⟪g, u⟫`. -/
noncomputable def cT (G : ℝ) (xo : Euc D) (θ : TopParam D) (g : Euc D) : ℝ := 3 * G / 80 / ⟪g, topComp xo θ⟫

/-- The point `u'' = m₁ + A₁ (t u)`. -/
noncomputable def cPt (G : ℝ) (xo : Euc D) (θ : TopParam D) (g : Euc D) : Euc D :=
  θ.1.1 + θ.1.2.1 (cT G xo θ g • topComp xo θ)

/-- Its coordinates in the second frame, `y'' = S⋆(u'' - m⋆)`. -/
noncomputable def cY (G : ℝ) (xo : Euc D) (θ : TopParam D) (g : Euc D) : Euc D :=
  θ.2.2.2.2 (cPt G xo θ g - θ.2.2.1)

/-- The comparator of the inner octaves, `v = (1 - s) B_g⁻¹ y''`. -/
noncomputable def cV (G s : ℝ) (xo : Euc D) (θ : TopParam D) (g : Euc D) : Euc D :=
  (1 - s) • sqz (sDir θ g) (hingeB (topKappa2 D) G D (sDir θ g))⁻¹ (cY G xo θ g)

/-- The depth of the second frame, `D⋆`. -/
noncomputable def topDS (k : LGConst) (D : ℕ) (G : ℝ) : ℝ := (anchorPar k D (anchorHorizon k D (topH2 D G))).D1

lemma topDS_nonneg (k : LGConst) (D : ℕ) (G : ℝ) : 0 ≤ topDS k D G := Real.sqrt_nonneg _

/-- The far body of an inner octave, `{|y'| ≤ ρ, Ψ(y') ≤ l}`. -/
def sKout (k : LGConst) (G : ℝ) (f : Euc D → ℝ) (θ : TopParam D) (g : Euc D) (ρ l : ℝ) : Set (Euc D) :=
  {y | ‖y‖ ≤ ρ ∧ sPsi k G f θ g y ≤ l}

section Comp

variable {k : LGConst} {C : ℝ} {a : ℕ} {G : ℝ} {f : Euc D → ℝ} {xo : Euc D} {θ : TopParam D} {g : Euc D}

lemma path2_SL (H : FaLeaderHyp k C a G f xo θ) (y : Euc D) : θ.2.2.2.2 (θ.2.2.2.1 y) = y := by
  have h := congrArg (fun T : L D => T y) H.path2.1
  simpa using h

lemma path2_LS (H : FaLeaderHyp k C a G f xo θ) (y : Euc D) : θ.2.2.2.1 (θ.2.2.2.2 y) = y := by
  have h := congrArg (fun T : L D => T y) H.path2.2.1
  simpa using h

lemma inv_SA (H : FaLeaderHyp k C a G f xo θ) (y : Euc D) : θ.1.2.2 (θ.1.2.1 y) = y := by
  have h := congrArg (fun T : L D => T y) H.inv.1
  simpa using h

variable (hu : 3 * G / 80 < ⟪g, topComp xo θ⟫) (hG : 0 < G)
include hu hG

lemma cT_pos : 0 < cT G xo θ g := by
  have : 0 < 3 * G / 80 := by positivity
  exact div_pos this (this.trans hu)

lemma cT_le_one : cT G xo θ g ≤ 1 := by
  have : 0 < 3 * G / 80 := by positivity
  exact (div_le_one (this.trans hu)).2 hu.le

omit hu hG in
/-- `u'' = (1 - s') m₁ + s' x°` with `s' = t (1 - 1/κ) ∈ [0, 1]`. -/
lemma cPt_eq (H : FaLeaderHyp k C a G f xo θ) :
    cPt G xo θ g = (1 - cT G xo θ g * (1 - 1 / topKappa D)) • θ.1.1 + (cT G xo θ g * (1 - 1 / topKappa D)) • xo := by
  unfold cPt
  rw [map_smul, A1_topComp H, smul_smul, smul_sub]
  module

omit hu hG in
lemma cPt_sub (H : FaLeaderHyp k C a G f xo θ) :
    cPt G xo θ g - θ.1.1 = (cT G xo θ g * (1 - 1 / topKappa D)) • (xo - θ.1.1) := by
  rw [cPt_eq H]
  module

/-- The lead of `y''` in the second frame is `τ₁`. -/
lemma inner_sDir_cY (H : FaLeaderHyp k C a G f xo θ) (hg : g ∈ topDir θ) :
    ⟪sDir θ g, cY G xo θ g⟫ = 3 * G / 80 := by
  have hg' : ⟪g, θ.1.2.2 (θ.2.2.1 - θ.1.1)⟫ = 0 := by rw [real_inner_comm]; exact hg
  have hne : ⟪g, topComp xo θ⟫ ≠ 0 := (lt_trans (by positivity) hu).ne'
  have e : cPt G xo θ g - θ.2.2.1 = θ.1.2.1 (cT G xo θ g • topComp xo θ) - (θ.2.2.1 - θ.1.1) := by
    unfold cPt; abel
  unfold sDir cY
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply, path2_LS H, e, map_sub,
    inv_SA H, inner_sub_right, hg', sub_zero, real_inner_smul_right, cT]
  field_simp

end Comp

section CompBounds

variable {k : LGConst} {C : ℝ} {a : ℕ} {G : ℝ} {f : Euc D → ℝ} {xo : Euc D} {θ : TopParam D} {g : Euc D}
  (hf : f ∈ LossB D) (hxo : xo ∈ Metric.closedBall (0 : Euc D) 1)
  (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) (H : FaLeaderHyp k C a G f xo θ)
  (hG : 0 < G) (hκ : 1 ≤ topKappa D) (hu : 3 * G / 80 < ⟪g, topComp xo θ⟫)

include hu hG hκ in
lemma cS_mem :
    0 ≤ cT G xo θ g * (1 - 1 / topKappa D) ∧ cT G xo θ g * (1 - 1 / topKappa D) ≤ 1 := by
  obtain ⟨h0, h1⟩ := one_sub_inv_mem hκ
  have ht0 := (cT_pos hu hG).le
  have ht1 := cT_le_one hu hG
  refine ⟨mul_nonneg ht0 h0, ?_⟩
  calc cT G xo θ g * (1 - 1 / topKappa D) ≤ 1 * 1 := mul_le_mul ht1 h1 h0 zero_le_one
    _ = 1 := one_mul 1

include hf hxo hmin H hG hκ hu in
/-- `u''` lies in `E''`: `N(u'' - m₁) ≤ 1` (`h₁ ≤ 1`, `D₁ > 0`). -/
lemma ellGauge_cPt_le (hk : k.Valid) (hD : 1 ≤ D) (hh1 : topH1 D G ≤ 1) :
    ellGauge (sRz k D G) θ.1.2.2 (cPt G xo θ g - θ.1.1) ≤ 1 := by
  obtain ⟨hs0, hs1⟩ := cS_mem hG hκ hu
  set s := cT G xo θ g * (1 - 1 / topKappa D)
  have hD1 := topD1_pos hk hD G
  have hm := norm_m1_le hf hmin H hG
  have hx : ‖xo‖ ≤ 1 := mem_closedBall_zero_iff.1 hxo
  have hw : ‖xo - θ.1.1‖ ≤ 3 := (norm_sub_le _ _).trans (by linarith)
  have hSw := H.depth
  rw [cPt_sub H]
  have hsq := ellGauge_sq (sRz k D G) θ.1.2.2 (s • (xo - θ.1.1))
  rw [map_smul, norm_smul, norm_smul, Real.norm_of_nonneg hs0] at hsq
  have h1 : (s * ‖xo - θ.1.1‖) ^ 2 ≤ 9 := by
    have := mul_le_mul hs1 hw (norm_nonneg _) zero_le_one
    nlinarith [mul_nonneg hs0 (norm_nonneg (xo - θ.1.1))]
  have h2 : (s * ‖θ.1.2.2 (xo - θ.1.1)‖) ^ 2 ≤ topD1 k D G ^ 2 := by
    have := mul_le_mul hs1 hSw (norm_nonneg _) zero_le_one
    nlinarith [mul_nonneg hs0 (norm_nonneg (θ.1.2.2 (xo - θ.1.1)))]
  have hr : sRz k D G ^ 2 = 1.21 * topD1 k D G ^ 2 := by unfold sRz; ring
  have h3 : (s * ‖θ.1.2.2 (xo - θ.1.1)‖) ^ 2 / (2 * sRz k D G ^ 2) ≤ 1 / 2.42 := by
    rw [hr, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h4 : ellGauge (sRz k D G) θ.1.2.2 (s • (xo - θ.1.1)) ^ 2 ≤ 1 := by
    rw [hsq]
    have : (s * ‖xo - θ.1.1‖) ^ 2 / 18 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by norm_num)]; linarith
    have : (1 : ℝ) / 2 + 1 / 2.42 ≤ 1 := by norm_num
    linarith
  have h0 : 0 ≤ ellGauge (sRz k D G) θ.1.2.2 (s • (xo - θ.1.1)) := Real.sqrt_nonneg _
  nlinarith

include hf hxo hmin H hG hκ hu in
/-- `e(u'') ≤ f(x°) + 2 h₁`: `u''` is on the segment from `m₁` to `x°`. -/
lemma ext_cPt_le : ext f (cPt G xo θ g) ≤ f xo + 2 * topH1 D G := by
  obtain ⟨hs0, hs1⟩ := cS_mem hG hκ hu
  rw [cPt_eq H]
  set s := cT G xo θ g * (1 - 1 / topKappa D)
  have hc := (LossB.ext_convex hf).2 (Set.mem_univ θ.1.1) (Set.mem_univ xo) (by linarith : 0 ≤ 1 - s) hs0
    (by ring : 1 - s + s = 1)
  have hxe : ext f xo = f xo := LossB.ext_eq_of_mem hf hxo
  have hm := ext_m1_le_mean (θ := θ) hf
  have hmean := H.mean
  have hfm := fxo_le_ext hf hxo hmin θ.1.1
  simp only [smul_eq_mul] at hc
  rw [hxe] at hc
  nlinarith

include hf hxo hmin H hG hκ hu in
/-- `F(y'') = e(u'') ≤ f(x°) + 2 h₁`. -/
lemma sF_cY_le (hk : k.Valid) (hD : 1 ≤ D) (hh1 : topH1 D G ≤ 1) :
    sF k G f θ (cY G xo θ g) ≤ f xo + 2 * topH1 D G := by
  have hN := ellGauge_cPt_le hf hxo hmin H hG hκ hu hk hD hh1
  have e : sF k G f θ (cY G xo θ g) = ext f (cPt G xo θ g) := by
    unfold sF cY
    rw [path2_LS H, add_sub_cancel, ellExt, max_eq_left hN, inv_one, one_smul, add_sub_cancel]
    simp [betaR]
  rw [e]
  exact ext_cPt_le hf hxo hmin H hG hκ hu

include H hG hκ hu in
/-- `|y''| ≤ 1.01 D⋆`, from the depth bound of Lemma 4.8 of the paper and `ρ₁ ≤ 1/100`. -/
lemma norm_cY_le : ‖cY G xo θ g‖ ≤ 1.01 * topDS k D G := by
  obtain ⟨hs0, hs1⟩ := cS_mem hG hκ hu
  set s := cT G xo θ g * (1 - 1 / topKappa D)
  have h1 := H.frame2.2.2.1
  have h2 := H.frame2.2.2.2.1
  have hρ := H.rho
  have hDS := topDS_nonneg k D G
  have hsq : √(1 + frame2Rho k (topH2 D G) f xo θ.1.1) ≤ 1.01 := by
    calc √(1 + frame2Rho k (topH2 D G) f xo θ.1.1) ≤ √1.01 := Real.sqrt_le_sqrt (by linarith)
      _ ≤ 1.01 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have e : cY G xo θ g = (1 - s) • θ.2.2.2.2 (θ.1.1 - θ.2.2.1) + s • θ.2.2.2.2 (xo - θ.2.2.1) := by
    unfold cY
    rw [cPt_eq H, ← map_smul, ← map_smul, ← map_add]
    congr 1
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s), Real.norm_of_nonneg hs0]
  have a1 : ‖θ.2.2.2.2 (θ.1.1 - θ.2.2.1)‖ ≤ 1.01 * topDS k D G := by
    refine h2.trans ?_
    unfold topDS
    exact mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
  have a2 : ‖θ.2.2.2.2 (xo - θ.2.2.1)‖ ≤ 1.01 * topDS k D G := by
    refine h1.trans ?_
    unfold topDS
    have := topDS_nonneg k D G
    unfold topDS at this
    linarith
  have b1 := mul_le_mul_of_nonneg_left a1 (by linarith : (0 : ℝ) ≤ 1 - s)
  have b2 := mul_le_mul_of_nonneg_left a2 hs0
  linarith

include hf hxo hmin H hG hκ hu in
/-- **Lemma 7.4 of the paper at the comparator.** For `0 ≤ s ≤ 1`, `E Ψ(v + s W) ≤ f(x°) + 2 h₁ + 29 s κ₂ G` and
`|v| ≤ 1.01 D⋆ + C_w`. -/
theorem cV_spec (hk : k.Valid) (hD : 1 ≤ D) (hh1 : topH1 D G ≤ 1) (hg : g ∈ topDir θ) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) :
    smoothed (sPsi k G f θ g) s (cV G s xo θ g) ≤ f xo + 2 * topH1 D G + 29 * s * topKappa2 D * G ∧
      ‖cV G s xo θ g‖ ≤ 1.01 * topDS k D G + hingeCw (topKappa2 D) G D := by
  have HH := sF_hingeHyp hf H hG
  have hn : 0 < D := hD
  have h := hingeSq_comparator HH hn (h1 := 2 * topH1 D G) (by have := topH1_nonneg (D := D) hG; linarith)
    (sF_cY_le hf hxo hmin H hG hκ hu hk hD hh1) (inner_sDir_cY hu hG H hg) hs0 hs1
  refine ⟨h.1, h.2.trans ?_⟩
  have := norm_cY_le H hG hκ hu
  linarith

end CompBounds

/-! ### Lemma 7.6 of the paper at the comparator -/

section BBH

variable {k : LGConst} {C : ℝ} {a : ℕ} {G : ℝ} {f : Euc D → ℝ} {xo : Euc D} {θ : TopParam D} {g : Euc D}

/-- `Ψ = bbPsi` with `e₂ = ext ε`, `w⋆ = R(m⋆ - m₁)`, `A = R L⋆ B_g`, `g̃ = b_g g⋆`. -/
lemma sPsi_eq_bbPsi :
    sPsi k G f θ g = bbPsi (ext (f2Loss f θ.1.1 (f2Equiv θ.1.2.2 (sRz k D G)))) f2cE
      (f2Equiv θ.1.2.2 (sRz k D G) (θ.2.2.1 - θ.1.1))
      ((f2Equiv θ.1.2.2 (sRz k D G) : Euc D →L[ℝ] Euc D).comp (θ.2.2.2.1.comp (sB G θ g))) (topKappa2 D) G
      (hingeB (topKappa2 D) G D (sDir θ g) • sDir θ g) := by
  funext y
  rw [sPsi, hingeSq_eq, bbPsi, hingeψ]
  congr 1
  rw [show sqz (sDir θ g) (hingeB (topKappa2 D) G D (sDir θ g)) y = sB G θ g y from rfl, sF_eq]
  rfl

variable (hu : 3 * G / 80 < ⟪g, topComp xo θ⟫) (hG : 0 < G) (H : FaLeaderHyp k C a G f xo θ)
  (hg : g ∈ topDir θ)
include hu hG H hg

lemma hingeB_sDir_pos : 0 < hingeB (topKappa2 D) G D (sDir θ g) := by
  have hl := inner_sDir_cY hu hG H hg
  have hne : sDir θ g ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at hl
    have : 0 < 3 * G / 80 := by positivity
    linarith
  have hn : 0 < ‖sDir θ g‖ := norm_pos_iff.2 hne
  have hC := hingeCw_pos (topKappa2 D) G D
  unfold hingeB
  exact lt_min zero_lt_one (by positivity)

lemma sB_cV (s : ℝ) : sB G θ g (cV G s xo θ g) = (1 - s) • cY G xo θ g := by
  have hb := (hingeB_sDir_pos hu hG H hg).ne'
  unfold cV sB
  rw [map_smul, sqz_sqz_inv _ hb]

/-- The first lead at the comparator: `⟪b_g g⋆, v⟫ = (1 - s) τ₁`. -/
lemma inner_gt_cV (s : ℝ) :
    ⟪hingeB (topKappa2 D) G D (sDir θ g) • sDir θ g, cV G s xo θ g⟫ = (1 - s) * (3 * G / 80) := by
  have hb := (hingeB_sDir_pos hu hG H hg).ne'
  unfold cV
  rw [real_inner_smul_right, real_inner_smul_left, inner_sqz_right, real_inner_smul_left,
    inner_sDir_cY hu hG H hg]
  field_simp

include hu hG H hg in
/-- `|A v| ≤ 2.1` with `A = R L⋆ B_g`: `A v = (1 - s) R(u'' - m⋆)`, `N(u'' - m₁) ≤ 1`, `N(m⋆ - m₁) ≤ 1.1`. -/
lemma norm_A_cV_le (hf : f ∈ LossB D) (hxo : xo ∈ Metric.closedBall (0 : Euc D) 1)
    (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) (hκ : 1 ≤ topKappa D) (hk : k.Valid) (hD : 1 ≤ D)
    (hh1 : topH1 D G ≤ 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖(f2Equiv θ.1.2.2 (sRz k D G) : Euc D →L[ℝ] Euc D) (θ.2.2.2.1 (sB G θ g (cV G s xo θ g)))‖ ≤ 2.1 := by
  have hN1 := ellGauge_cPt_le hf hxo hmin H hG hκ hu hk hD hh1
  have hN2 := H.frame2.2.1
  have e1 : θ.2.2.2.1 (cY G xo θ g) = (cPt G xo θ g - θ.1.1) + -(θ.2.2.1 - θ.1.1) := by
    unfold cY; rw [path2_LS H]; abel
  have hle : ellGauge (sRz k D G) θ.1.2.2 (θ.2.2.2.1 (cY G xo θ g)) ≤ 2.1 := by
    rw [e1]
    refine (ellGauge_add _ _ _ _).trans ?_
    rw [ellGauge_neg]
    unfold sRz at hN1 ⊢
    linarith
  rw [sB_cV hu hG H hg, map_smul, ContinuousLinearEquiv.coe_coe, map_smul, norm_smul,
    Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s)]
  rw [ellGauge_eq] at hle
  have hn := norm_nonneg ((f2Equiv θ.1.2.2 (sRz k D G)) (θ.2.2.2.1 (cY G xo θ g)))
  nlinarith

end BBH

/-! ### The far body and the frame -/

section Frame

variable {k : LGConst} {C : ℝ} {a : ℕ} {G : ℝ} {f : Euc D → ℝ} {xo : Euc D} {θ : TopParam D} {g : Euc D}

/-- The cut of `F` at depth `D⋆` is the cut of Lemma 4.8 of the paper, read in the second frame. -/
lemma sCut_eq (H : FaLeaderHyp k C a G f xo θ) (l : ℝ) :
    {y : Euc D | ‖y‖ ≤ topDS k D G ∧ sF k G f θ y ≤ l} =
      cutFrame (anchorPar k D (anchorHorizon k D (topH2 D G))) (ellExt (sRz k D G) θ.1 f) l
        ⟨θ.2.2.1, θ.2.2.2.1, θ.2.2.2.2, 0⟩ := by
  ext u
  simp only [cutFrame, Set.mem_ofPred_eq, Set.mem_image, Set.mem_inter_iff]
  constructor
  · rintro ⟨hu, hF⟩
    refine ⟨θ.2.2.1 + θ.2.2.2.1 u, ⟨hF, ?_⟩, ?_⟩
    · rw [add_sub_cancel_left, path2_SL H]; exact hu
    · rw [add_sub_cancel_left, path2_SL H]
  · rintro ⟨x, ⟨hx, hD⟩, rfl⟩
    refine ⟨hD, ?_⟩
    unfold sF
    rw [path2_LS H, add_sub_cancel]
    exact hx

/-- The cut of Lemma 4.8 of the paper in the second frame's coordinates. -/
lemma sCut_width (H : FaLeaderHyp k C a G f xo θ) {b : ℝ} (hb : 0 ≤ b) :
    gaussianWidth {y : Euc D | ‖y‖ ≤ topDS k D G ∧ sF k G f θ y ≤ f xo + b} (gam D) ≤
      C * log (2 * D / topH2 D G) ^ a * (b / (frameCE * topH2 D G) + 1) * D := by
  rw [sCut_eq H]
  have h := H.frame2.2.2.2.2 (f xo + b) (by linarith)
  rw [add_sub_cancel_left] at h
  exact h

/-- **Lemma 7.4 of the paper, the width,** on the events of the two frames: the far body
`{|y'| ≤ ρ, Ψ ≤ f(x°) + b}` is convex, holds the origin, and has Gaussian width at most
`ρ/D⋆ (W + D⋆)`, `W = C log^a(2D/h₂)(b/(c_E h₂) + 1) D`. -/
theorem sKout_spec (hf : f ∈ LossB D) (H : FaLeaderHyp k C a G f xo θ) (hG : 0 < G) {b ρ : ℝ}
    (hb : 16.4 * topKappa2 D * G ≤ b) (hDS : 0 < topDS k D G) (hρ : topDS k D G ≤ ρ) :
    Convex ℝ (sKout k G f θ g ρ (f xo + b)) ∧ (0 : Euc D) ∈ sKout k G f θ g ρ (f xo + b) ∧
      gaussianWidth (sKout k G f θ g ρ (f xo + b)) (gam D) ≤
        ρ / topDS k D G * (C * log (2 * D / topH2 D G) ^ a * (b / (frameCE * topH2 D G) + 1) * D + topDS k D G) := by
  have HH := sF_hingeHyp hf H hG
  have hκ := topKappa2_nonneg (D := D)
  have hb0 : 0 ≤ b := le_trans (by positivity) hb
  have h0 : hingeSq (sF k G f θ) (topKappa2 D) G D (sDir θ g) 0 ≤ f xo + b := by
    have := hingeSq_zero HH D (sDir θ g)
    linarith
  exact hingeSq_width HH D (sDir θ g) hDS hρ h0 (sCut_width H hb0)

/-- `Ψ` is convex. -/
lemma sPsi_convex (hf : f ∈ LossB D) (H : FaLeaderHyp k C a G f xo θ) (hG : 0 < G) :
    ConvexOn ℝ Set.univ (sPsi k G f θ g) :=
  hingeSq_convex (sF_hingeHyp hf H hG) D (sDir θ g)

/-- `Ψ` is `(c_E (5/2)(2/D)^{1/2} + D^{-1/2})`-Lipschitz. -/
lemma sPsi_lip (hf : f ∈ LossB D) (H : FaLeaderHyp k C a G f xo θ) (hG : 0 < G) (hD : 1 ≤ D) (x y : Euc D) :
    |sPsi k G f θ g x - sPsi k G f θ g y| ≤ (frameCE * (5 / 2) * √(2 / D) + 1 / √D) * ‖x - y‖ :=
  hingeSq_lip (sF_hingeHyp hf H hG) hD (sDir θ g) x y

/-- `Ψ ≥ f(x°)`. -/
lemma fxo_le_sPsi (hf : f ∈ LossB D) (hxo : xo ∈ Metric.closedBall (0 : Euc D) 1)
    (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) (H : FaLeaderHyp k C a G f xo θ) (y : Euc D) :
    f xo ≤ sPsi k G f θ g y := by
  rw [sPsi_eq (inv_comp_of_hyp H)]
  have h1 := fxo_le_topLoss (θ := θ) hf hxo hmin (sZ k G θ g y)
  have h2 := sH_nonneg (k := k) (G := G) (θ := θ) (g := g) (y := y)
  linarith

/-- The Lipschitz constant of `ψ = Ψ/c_ψ` is `(5/2) 2^{1/2} D^{-1/2}`. -/
lemma sPsi_lip_scale (hD : 1 ≤ D) :
    (frameCE * (5 / 2) * √(2 / D) + 1 / √D) / sC = 5 / 2 * √2 / √D := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hs : √(2 / (D : ℝ)) = √2 / √D := Real.sqrt_div' 2 hD0.le
  have hsD : 0 < √(D : ℝ) := Real.sqrt_pos.2 hD0
  have h2 : 0 < √(2 : ℝ) := by positivity
  have hc := sC_pos
  rw [hs, div_eq_iff hc.ne']
  unfold sC
  field_simp

end Frame

end BcoDim.Oct30.Count
