/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.Frame2Sqrt
public import BcoDim.Oct30.Interfaces.Count.FaLeader
public import BcoDim.Oct30.Model.Near.Step

@[expose] public section

/-!
# The events of the two frames at one parameter of the top octave

The deterministic facts that Cases N and S of Lemma 7.7 of the paper read from `FaLeaderHyp`:

* the gauge of `E''` through `R = f2Equiv S₁ r` (`ellGauge_eq`) and `E₂(x) = c_E e₂(R(x - m₁))`, `e₂ = ext ε`
  (`ellExt_eq`), used by Lemma 4.8 of the paper and by the inner loss of Case S;
* the level and the first frame: `e(m₁) ≤ λ_t - 3.5 h₁` (`ext_m1_le_lam`), `λ_t - f(x°) ≤ 6.5 h₁`
  (`lam_sub_fxo_le`), `|m₁| ≤ 1 + h₁` (`norm_m1_le`), the comparator `u` (`A1_topComp`, `norm_topComp_le`,
  `norm_A1_topComp_le`) and the segment from the origin to `u` (`ext_seg_le`).
-/

open MeasureTheory Real
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Oct30.Count

open Anchor

/-! ### The gauge of `E''` and the extension `E₂` -/

section Gauge

variable {d : ℕ}

lemma frameCE_eq : frameCE = f2cE := by unfold frameCE f2cE; ring

lemma ellGauge_eq (r : ℝ) (S1 : L d) (y : Euc d) : ellGauge r S1 y = ‖f2Equiv S1 r y‖ := by
  rw [ellGauge, ← f2Equiv_norm_sq, Real.sqrt_sq (norm_nonneg _)]

variable {r : ℝ} {f : Euc d → ℝ} {fr₁ : LinkFrame d} {R : Euc d ≃L[ℝ] Euc d}

/-- `E₂(x) = c_E e₂(R(x - m₁))`, `e₂ = ext ε`, for every `R` with `N(y) = |R y|`. -/
lemma ellExt_eq (hN : ∀ y, ellGauge r fr₁.2.2 y = ‖R y‖) (x : Euc d) :
    ellExt r fr₁ f x = f2cE * ext (f2Loss f fr₁.1 R) (R (x - fr₁.1)) := by
  have hT : R.symm (retr (R (x - fr₁.1))) = (max 1 ‖R (x - fr₁.1)‖)⁻¹ • (x - fr₁.1) := by
    rw [retr, map_smul, ContinuousLinearEquiv.symm_apply_apply]
  rw [show ext (f2Loss f fr₁.1 R) (R (x - fr₁.1)) =
      f2Loss f fr₁.1 R (retr (R (x - fr₁.1))) + betaR (max 1 ‖R (x - fr₁.1)‖) from rfl, f2Loss, hT, ellExt,
    hN, frameCE_eq, mul_add, mul_div_cancel₀ _ f2cE_pos.ne']

end Gauge

variable {D : ℕ}

/-! ### The events of the frames at one parameter -/

section Hyp

variable {k : LGConst} {C : ℝ} {a : ℕ} {G : ℝ} {f : Euc D → ℝ} {xo : Euc D} {θ : TopParam D}

lemma fxo_le_ext (hf : f ∈ LossB D) (hxo : xo ∈ Metric.closedBall (0 : Euc D) 1)
    (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) (x : Euc D) : f xo ≤ ext f x := by
  rw [← minB_eq_of_min hxo hmin]
  exact LossB.minB_le_ext hf x

lemma ext_m1_le_mean (hf : f ∈ LossB D) :
    ext f θ.1.1 ≤ ∫ w, ext f (θ.1.1 + θ.1.2.1 w) ∂(gam D) :=
  le_integral_cloud (by norm_num) (ext_convex_lipschitz hf).1 (ext_lip hf) θ.1.1 θ.1.2.1

lemma topH1_nonneg (hG : 0 < G) : 0 ≤ topH1 D G := by
  unfold topH1 topKappa
  have : 0 ≤ (D : ℝ) ^ (1 / 15 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg D) _
  positivity

/-- `e(m₁) ≤ λ_t - 3.5 h₁`. -/
lemma ext_m1_le_lam (hf : f ∈ LossB D) (H : FaLeaderHyp k C a G f xo θ) :
    ext f θ.1.1 ≤ θ.2.1 - 3.5 * topH1 D G := by
  have h1 := ext_m1_le_mean (θ := θ) hf
  have h2 := H.level.1
  linarith

/-- `λ_t - f(x°) ≤ 6.5 h₁`. -/
lemma lam_sub_fxo_le (H : FaLeaderHyp k C a G f xo θ) : θ.2.1 - f xo ≤ 6.5 * topH1 D G := by
  have h1 := H.level.2
  have h2 := H.mean
  linarith

/-- `|m₁| ≤ 1 + h₁`. -/
lemma norm_m1_le (hf : f ∈ LossB D)
    (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) (H : FaLeaderHyp k C a G f xo θ) (hG : 0 < G) :
    ‖θ.1.1‖ ≤ 1 + topH1 D G := by
  have hJ := ext_m1_le_mean (θ := θ) hf
  have h1 := H.mean
  have hh := topH1_nonneg (D := D) hG
  rcases le_or_gt ‖θ.1.1‖ 1 with hm | hm
  · linarith
  · have h4 := (radialExtFacts D f hf).2.2.2 θ.1.1 hm.le
    have hge := hmin (retr θ.1.1) (retr_mem θ.1.1)
    linarith

/-- `A₁ u = (1 - 1/κ)(x° - m₁)`. -/
lemma A1_topComp (H : FaLeaderHyp k C a G f xo θ) :
    θ.1.2.1 (topComp xo θ) = (1 - 1 / topKappa D) • (xo - θ.1.1) := by
  have h := congrArg (fun F : L D => F (xo - θ.1.1)) H.inv.2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
  rw [topComp, map_smul, h]

lemma one_sub_inv_mem (hκ : 1 ≤ topKappa D) : 0 ≤ 1 - 1 / topKappa D ∧ 1 - 1 / topKappa D ≤ 1 := by
  have hk0 : 0 < topKappa D := lt_of_lt_of_le one_pos hκ
  have h1 : 1 / topKappa D ≤ 1 := by rw [div_le_one hk0]; exact hκ
  have h2 : 0 ≤ 1 / topKappa D := by positivity
  constructor <;> linarith

/-- `|u| ≤ D₁`. -/
lemma norm_topComp_le (H : FaLeaderHyp k C a G f xo θ) (hκ : 1 ≤ topKappa D) :
    ‖topComp xo θ‖ ≤ topD1 k D G := by
  obtain ⟨h0, h1⟩ := one_sub_inv_mem hκ
  rw [topComp, norm_smul, Real.norm_of_nonneg h0]
  have hd := H.depth
  have hn := norm_nonneg (θ.1.2.2 (xo - θ.1.1))
  nlinarith

/-- `|A₁ u| ≤ 3` when `h₁ ≤ 1`. -/
lemma norm_A1_topComp_le (hf : f ∈ LossB D) (hxo : xo ∈ Metric.closedBall (0 : Euc D) 1)
    (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) (H : FaLeaderHyp k C a G f xo θ) (hG : 0 < G)
    (hκ : 1 ≤ topKappa D) (hh1 : topH1 D G ≤ 1) : ‖θ.1.2.1 (topComp xo θ)‖ ≤ 3 := by
  obtain ⟨h0, h1⟩ := one_sub_inv_mem hκ
  rw [A1_topComp H, norm_smul, Real.norm_of_nonneg h0]
  have hm := norm_m1_le hf hmin H hG
  have hx : ‖xo‖ ≤ 1 := mem_closedBall_zero_iff.1 hxo
  have hs : ‖xo - θ.1.1‖ ≤ 3 := (norm_sub_le _ _).trans (by linarith)
  have hn := norm_nonneg (xo - θ.1.1)
  nlinarith

/-- On the segment from the origin to `u`, `e(m₁ + A₁ (t u)) ≤ λ_t`. -/
lemma ext_seg_le (hf : f ∈ LossB D) (hxo : xo ∈ Metric.closedBall (0 : Euc D) 1)
    (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) (H : FaLeaderHyp k C a G f xo θ) (hG : 0 < G)
    (hκ : 1 ≤ topKappa D) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ext f (θ.1.1 + θ.1.2.1 (t • topComp xo θ)) ≤ θ.2.1 := by
  obtain ⟨h0, h1⟩ := one_sub_inv_mem hκ
  set s := t * (1 - 1 / topKappa D) with hs
  have hs0 : 0 ≤ s := mul_nonneg ht0 h0
  have hs1 : s ≤ 1 := by
    calc s ≤ 1 * 1 := mul_le_mul ht1 h1 h0 zero_le_one
      _ = 1 := one_mul 1
  have hpt : θ.1.1 + θ.1.2.1 (t • topComp xo θ) = (1 - s) • θ.1.1 + s • xo := by
    rw [map_smul, A1_topComp H, smul_smul, smul_sub, hs]
    module
  rw [hpt]
  have hc := (LossB.ext_convex hf).2 (Set.mem_univ θ.1.1) (Set.mem_univ xo) (by linarith : 0 ≤ 1 - s) hs0
    (by ring : 1 - s + s = 1)
  have hxe : ext f xo = f xo := LossB.ext_eq_of_mem hf hxo
  have hm := ext_m1_le_lam hf H
  have hh := topH1_nonneg (D := D) hG
  have hfm := fxo_le_ext hf hxo hmin θ.1.1
  simp only [smul_eq_mul] at hc
  rw [hxe] at hc
  nlinarith

end Hyp

/-! ### The depth is positive -/

lemma topD1_pos {k : LGConst} (hk : k.Valid) {D : ℕ} (hD : 1 ≤ D) (G : ℝ) : 0 < topD1 k D G := by
  set p := anchorPar k D (anchorHorizon k D (topH1 D G)) with hp
  have hm : 6 ≤ p.k.m := hk.R3
  have hcP : (2 : ℝ) ^ p.k.m ≤ p.cP := by
    unfold LGPar.cP
    exact pow_le_pow_left₀ (by norm_num) ((le_max_left _ _).trans (le_max_left _ _)) _
  have h2 : (1 : ℝ) < 2 ^ p.k.m := one_lt_pow₀ (by norm_num) (by omega)
  have hLP : 0 < p.LP := Real.log_pos (h2.trans_le hcP)
  have hCF : 1 ≤ p.k.CF := hk.pos.2.2
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hF : 0 < p.Fmax := by
    unfold LGPar.Fmax
    have : 0 < (D : ℝ) ^ 2 := by positivity
    positivity
  show 0 < √(2 * p.Fmax)
  exact Real.sqrt_pos.2 (by positivity)

end BcoDim.Oct30.Count
