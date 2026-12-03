/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.CaseSFrame

@[expose] public section

/-!
# Lemma 7.7 of the paper, Case S: the inner frame in the units of `ψ`, the checks between octaves, the answer

On one path, at one parameter `θ` of the events `FaLeaderHyp` and one
direction `g` orthogonal to `z⋆`. The loss of the inner octaves is `ψ = Ψ/c_ψ` (`sLoss`), its lower bound
`ψ⋆ = f(x°)/c_ψ`.

* (F1) for `ψ`: convex, `(5/2) 2^{1/2} D^{-1/2}`-Lipschitz, at least `ψ⋆` (`sLoss_convex`, `sLoss_lip`, `sLoss_lower`).
* (F2) for `ψ` at the accuracy `G'/c_ψ`, when `2 h₁ + 29 s κ₂ G ≤ G'/40` (`sLoss_comp_val`); the comparator lies in
  the far body (`cV_mem_sKout`).
* (F3), the value of the start: at the origin `E Ψ(s W) ≤ f(x°) + 29 κ₂ G` (`sPsi_start_zero`); at a checked output
  `Y` with `Ψ(Y) ≤ f(x°) + a`, `E Ψ((1 - s) Y + s W) ≤ f(x°) + a + 29 s κ₂ G` (`sPsi_start_le`); the depth
  `|(1 - s) Y - v| ≤ |Y| + |v|` (`norm_start_sub_le`).
* The level: `f(x°) + 3.5 h₁ ≤ λ_t ≤ f(x°) + 6.5 h₁` (`fxo_add_le_lam`, `lam_sub_fxo_le`).
* (e) The answer `z(Ŷ)` of a point with `Ψ(Ŷ) ≤ f(x°) + ε`: `φ(z) ≤ f(x°) + ε`, `ρ ≤ 1 + ε/(2 c_E)`, the lead
  `⟪g⋆, B_g Ŷ⟫ ≥ τ_h - ε/(320 κ₂)` (`sAnswer`), and, for `ε ≤ κ₂ G/40` and `κ₂ G ≤ 1`, the lead
  `⟪g, z⟫ > τ₁ - τ₀/8 = 11 G/320` of the top octave (`sAnswer_lead`).
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Oct30.Count

open Anchor

/-! ### Convexity towards the cloud for the smoothed loss -/

section Smooth

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

lemma integrable_of_lip {φ : E → ℝ} {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) :
    Integrable φ (stdGaussian E) := by
  have h := Stage.integrable_comp_affine hL hlip 0 1
  simpa using h

/-- `E φ((1 - s) y + s W) ≤ (1 - s) φ(y) + s E φ(W)` for convex Lipschitz `φ` and `0 ≤ s ≤ 1`. -/
lemma smoothed_shrink_le {φ : E → ℝ} (hc : ConvexOn ℝ Set.univ φ) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (y : E) :
    smoothed φ s ((1 - s) • y) ≤ (1 - s) * φ y + s * ∫ w, φ w ∂stdGaussian E := by
  have hi1 := Stage.integrable_comp_affine hL hlip ((1 - s) • y) s
  have hi2 : Integrable (fun w => (1 - s) * φ y + s * φ w) (stdGaussian E) :=
    (integrable_const _).add ((integrable_of_lip hL hlip).const_mul s)
  have hpt : ∀ w, φ ((1 - s) • y + s • w) ≤ (1 - s) * φ y + s * φ w := fun w =>
    hc.2 (Set.mem_univ y) (Set.mem_univ w) (by linarith) hs0 (by ring)
  unfold smoothed
  calc ∫ w, φ ((1 - s) • y + s • w) ∂stdGaussian E ≤ ∫ w, ((1 - s) * φ y + s * φ w) ∂stdGaussian E :=
        integral_mono hi1 hi2 hpt
    _ = (1 - s) * φ y + s * ∫ w, φ w ∂stdGaussian E := by
        rw [integral_add (integrable_const _) ((integrable_of_lip hL hlip).const_mul s), integral_const,
          integral_const_mul]
        simp

end Smooth

variable {D : ℕ}

/-- The loss of the inner octaves, `ψ = Ψ/c_ψ`. -/
noncomputable def sLoss (k : LGConst) (G : ℝ) (f : Euc D → ℝ) (θ : TopParam D) (g : Euc D) (y : Euc D) : ℝ :=
  sPsi k G f θ g y / sC

section Frame

variable {k : LGConst} {C : ℝ} {a : ℕ} {G : ℝ} {f : Euc D → ℝ} {xo : Euc D} {θ : TopParam D} {g : Euc D}
  (hf : f ∈ LossB D) (H : FaLeaderHyp k C a G f xo θ) (hG : 0 < G)

lemma sPsi_lip_nonneg : (0 : ℝ) ≤ frameCE * (5 / 2) * √(2 / D) + 1 / √D :=
  add_nonneg (mul_nonneg (mul_nonneg frameCE_pos.le (by norm_num)) (Real.sqrt_nonneg _)) (by positivity)

include hf H hG

/-- (F1) for `ψ`: convex. -/
lemma sLoss_convex : ConvexOn ℝ Set.univ (sLoss k G f θ g) := by
  have h := (sPsi_convex (g := g) hf H hG).smul (inv_nonneg.2 sC_pos.le)
  refine ⟨h.1, fun x _ y _ a b ha hb hab => ?_⟩
  have := h.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at this
  unfold sLoss
  rw [div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul]
  exact this

/-- (F1) for `ψ`: `(5/2) 2^{1/2} D^{-1/2}`-Lipschitz. -/
lemma sLoss_lip (hD : 1 ≤ D) (x y : Euc D) :
    |sLoss k G f θ g x - sLoss k G f θ g y| ≤ 5 / 2 * √2 / √D * ‖x - y‖ := by
  have hc := sC_pos
  have h := sPsi_lip (g := g) hf H hG hD x y
  unfold sLoss
  rw [← sub_div, abs_div, abs_of_pos hc, div_le_iff₀ hc, ← sPsi_lip_scale hD]
  calc |sPsi k G f θ g x - sPsi k G f θ g y| ≤ (frameCE * (5 / 2) * √(2 / D) + 1 / √D) * ‖x - y‖ := h
    _ = (frameCE * (5 / 2) * √(2 / D) + 1 / √D) / sC * ‖x - y‖ * sC := by field_simp

omit hG in
/-- (F1) for `ψ`: at least `ψ⋆ = f(x°)/c_ψ`. -/
lemma sLoss_lower (hxo : xo ∈ Metric.closedBall (0 : Euc D) 1)
    (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) (y : Euc D) :
    f xo / sC ≤ sLoss k G f θ g y :=
  div_le_div_of_nonneg_right (fxo_le_sPsi hf hxo hmin H y) sC_pos.le

/-- (F3) at the origin: `E Ψ(s W) ≤ f(x°) + 29 κ₂ G`. -/
lemma sPsi_start_zero (hD : 1 ≤ D) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    smoothed (sPsi k G f θ g) s 0 ≤ f xo + 29 * topKappa2 D * G := by
  have HH := sF_hingeHyp hf H hG
  have h := smoothed_shrink_le (sPsi_convex (g := g) hf H hG) sPsi_lip_nonneg (sPsi_lip hf H hG hD) hs0 hs1 0
  rw [smul_zero] at h
  have h0 := hingeSq_zero HH D (sDir θ g)
  have hl := hingeSq_level HH D (sDir θ g)
  have hκ := topKappa2_nonneg (D := D)
  have e : sPsi k G f θ g = hingeSq (sF k G f θ) (topKappa2 D) G D (sDir θ g) := rfl
  rw [e] at h ⊢
  have h1 := mul_le_mul_of_nonneg_left h0 (by linarith : (0 : ℝ) ≤ 1 - s)
  have h2 := mul_le_mul_of_nonneg_left hl hs0
  nlinarith [mul_nonneg hκ hG.le]

/-- (F3) at a checked output: if `Ψ(Y) ≤ f(x°) + a` with `a ≥ 0`, then `E Ψ((1 - s) Y + s W) ≤ f(x°) + a + 29 s κ₂ G`. -/
lemma sPsi_start_le (hD : 1 ≤ D) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {Y : Euc D} {a' : ℝ} (ha : 0 ≤ a')
    (hY : sPsi k G f θ g Y ≤ f xo + a') :
    smoothed (sPsi k G f θ g) s ((1 - s) • Y) ≤ f xo + a' + 29 * s * topKappa2 D * G := by
  have HH := sF_hingeHyp hf H hG
  have h := smoothed_shrink_le (sPsi_convex (g := g) hf H hG) sPsi_lip_nonneg (sPsi_lip hf H hG hD) hs0 hs1 Y
  have hl := hingeSq_level HH D (sDir θ g)
  have e : sPsi k G f θ g = hingeSq (sF k G f θ) (topKappa2 D) G D (sDir θ g) := rfl
  rw [e] at h hY ⊢
  have h1 := mul_le_mul_of_nonneg_left hY (by linarith : (0 : ℝ) ≤ 1 - s)
  have h2 := mul_le_mul_of_nonneg_left hl hs0
  nlinarith

end Frame

/-! ### The comparator in the units of `ψ` -/

section Comp

variable {k : LGConst} {C : ℝ} {a : ℕ} {G : ℝ} {f : Euc D → ℝ} {xo : Euc D} {θ : TopParam D} {g : Euc D}
  (hf : f ∈ LossB D) (hxo : xo ∈ Metric.closedBall (0 : Euc D) 1)
  (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) (H : FaLeaderHyp k C a G f xo θ)
  (hG : 0 < G) (hκ : 1 ≤ topKappa D) (hu : 3 * G / 80 < ⟪g, topComp xo θ⟫)

include hf hxo hmin H hG hκ hu

/-- (F2) for `ψ` at the accuracy `G'/c_ψ`: `E ψ(v + s W) ≤ ψ⋆ + (G'/c_ψ)/40` when `2 h₁ + 29 s κ₂ G ≤ G'/40`. -/
lemma sLoss_comp_val (hk : k.Valid) (hD : 1 ≤ D) (hh1 : topH1 D G ≤ 1) (hg : g ∈ topDir θ) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) {G' : ℝ} (hG' : 2 * topH1 D G + 29 * s * topKappa2 D * G ≤ G' / 40) :
    smoothed (sLoss k G f θ g) s (cV G s xo θ g) ≤ f xo / sC + G' / sC / 40 := by
  have h := (cV_spec hf hxo hmin H hG hκ hu hk hD hh1 hg hs0 hs1).1
  have hc := sC_pos
  have e : sLoss k G f θ g = fun y => sPsi k G f θ g y / sC := rfl
  rw [e, smoothed_div, div_le_iff₀ hc]
  have : (f xo / sC + G' / sC / 40) * sC = f xo + G' / 40 := by field_simp
  rw [this]
  linarith

/-- The comparator lies in the far body `{|y'| ≤ ρ, Ψ ≤ f(x°) + b}` when `|v| ≤ ρ` and `2 h₁ + 29 s κ₂ G ≤ b`. -/
lemma cV_mem_sKout (hk : k.Valid) (hD : 1 ≤ D) (hh1 : topH1 D G ≤ 1) (hg : g ∈ topDir θ) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) {ρ b : ℝ} (hρ : 1.01 * topDS k D G + hingeCw (topKappa2 D) G D ≤ ρ)
    (hb : 2 * topH1 D G + 29 * s * topKappa2 D * G ≤ b) :
    cV G s xo θ g ∈ sKout k G f θ g ρ (f xo + b) := by
  have h := cV_spec hf hxo hmin H hG hκ hu hk hD hh1 hg hs0 hs1
  have hJ := le_smoothed_of_convex (sPsi_convex (g := g) hf H hG) sPsi_lip_nonneg (sPsi_lip hf H hG hD) s
    (cV G s xo θ g)
  exact ⟨h.2.trans hρ, by linarith [h.1]⟩

end Comp

/-! ### The level and the depth of a start -/

section Level

variable {k : LGConst} {C : ℝ} {a : ℕ} {G : ℝ} {f : Euc D → ℝ} {xo : Euc D} {θ : TopParam D}

/-- `f(x°) + 3.5 h₁ ≤ λ_t`. -/
lemma fxo_add_le_lam (hf : f ∈ LossB D) (hxo : xo ∈ Metric.closedBall (0 : Euc D) 1)
    (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) (H : FaLeaderHyp k C a G f xo θ) :
    f xo + 3.5 * topH1 D G ≤ θ.2.1 := by
  have h1 := ext_m1_le_lam hf H
  have h2 := fxo_le_ext hf hxo hmin θ.1.1
  linarith

end Level

lemma norm_start_sub_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (Y v : Euc D) :
    ‖(1 - s) • Y - v‖ ≤ ‖Y‖ + ‖v‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s)]
  have := norm_nonneg Y
  nlinarith

/-! ### The answer -/

section Answer

variable {k : LGConst} {C : ℝ} {a : ℕ} {G : ℝ} {f : Euc D → ℝ} {xo : Euc D} {θ : TopParam D} {g : Euc D}
  (hf : f ∈ LossB D) (hxo : xo ∈ Metric.closedBall (0 : Euc D) 1)
  (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) (H : FaLeaderHyp k C a G f xo θ)

include hf hxo hmin H

/-- **(e)** A point with `Ψ(Y) ≤ f(x°) + ε`: `φ(z) ≤ f(x°) + ε`, `ρ ≤ 1 + ε/(2 c_E)` and
`320 κ₂ (τ_h - ⟪g⋆, B_g Y⟫) ≤ ε`. -/
theorem sAnswer {Y : Euc D} {ε : ℝ} (hY : sPsi k G f θ g Y ≤ f xo + ε) :
    topLoss f θ (sZ k G θ g Y) ≤ f xo + ε ∧ sRho k G θ g Y ≤ 1 + ε / (2 * frameCE) ∧
      320 * topKappa2 D * (0.95 * (3 * G / 80) - ⟪sDir θ g, sB G θ g Y⟫) ≤ ε := by
  rw [sPsi_eq (inv_comp_of_hyp H)] at hY
  have hφ := fxo_le_topLoss (θ := θ) hf hxo hmin (sZ k G θ g Y)
  have hc := frameCE_pos
  have hρ1 := one_le_sRho (k := k) (G := G) (θ := θ) (g := g) (y := Y)
  have hρ0 := sRho_pos (k := k) (G := G) (θ := θ) (g := g) (y := Y)
  have hβ : 2 * (sRho k G θ g Y - 1) ≤ betaR (sRho k G θ g Y) := by
    unfold betaR
    have : 0 ≤ (sRho k G θ g Y - 1) ^ 2 / (2 * sRho k G θ g Y) := by positivity
    linarith
  have hhinge : 0 ≤ sHinge G θ g Y := by
    unfold sHinge
    have := topKappa2_nonneg (D := D)
    have := le_max_right (0.95 * (3 * G / 80) - ⟪sDir θ g, sB G θ g Y⟫) 0
    positivity
  have hβ0 : 0 ≤ betaR (sRho k G θ g Y) := le_trans (by linarith) hβ
  have hsH : sH k G θ g Y = frameCE * betaR (sRho k G θ g Y) + sHinge G θ g Y := rfl
  rw [hsH] at hY
  have hcb : 0 ≤ frameCE * betaR (sRho k G θ g Y) := mul_nonneg hc.le hβ0
  refine ⟨by linarith, ?_, ?_⟩
  · have h1 : frameCE * (2 * (sRho k G θ g Y - 1)) ≤ ε := by
      have := mul_le_mul_of_nonneg_left hβ hc.le
      linarith
    have h3 : sRho k G θ g Y - 1 ≤ ε / (2 * frameCE) := by
      rw [le_div_iff₀ (mul_pos two_pos frameCE_pos)]
      nlinarith
    linarith
  · have h2 : sHinge G θ g Y ≤ ε := by linarith
    unfold sHinge at h2
    have := topKappa2_nonneg (D := D)
    have hm := le_max_left (0.95 * (3 * G / 80) - ⟪sDir θ g, sB G θ g Y⟫) 0
    nlinarith [mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 320 * topKappa2 D)]

/-- **(e)** The lead of the answer: if `Ψ(Y) ≤ f(x°) + ε` with `ε ≤ κ₂ G/40`, `0 < G` and `κ₂ G ≤ 1`, then
`⟪g, z(Y)⟫ > τ₁ - τ₀/8 = 11 G/320`. -/
theorem sAnswer_lead (hG : 0 < G) (hκ2 : 0 < topKappa2 D) (hκG : topKappa2 D * G ≤ 1) (hg : g ∈ topDir θ)
    {Y : Euc D} {ε : ℝ} (hε : ε ≤ topKappa2 D * G / 40) (hY : sPsi k G f θ g Y ≤ f xo + ε) :
    11 * G / 320 < ⟪g, sZ k G θ g Y⟫ := by
  obtain ⟨-, hρ, hl⟩ := sAnswer hf hxo hmin H hY
  rw [inner_sZ hg]
  have hc := one_le_frameCE
  have hρ0 := sRho_pos (k := k) (G := G) (θ := θ) (g := g) (y := Y)
  set ρ := sRho k G θ g Y
  set l := ⟪sDir θ g, sB G θ g Y⟫
  -- the lead before the projection: `l ≥ τ_h - ε/(320 κ₂) ≥ 455 G/12800`
  have hl1 : 455 * G / 12800 ≤ l := by
    have h1 : 320 * topKappa2 D * (0.95 * (3 * G / 80) - l) ≤ topKappa2 D * G / 40 := hl.trans hε
    have h2 : 320 * (0.95 * (3 * G / 80) - l) ≤ G / 40 := by
      have e : topKappa2 D * G / 40 = topKappa2 D * (G / 40) := by ring
      have h1' : topKappa2 D * (320 * (0.95 * (3 * G / 80) - l)) ≤ topKappa2 D * (G / 40) := by
        rw [← e]; linarith
      exact le_of_mul_le_mul_left h1' hκ2
    linarith
  -- `ρ ≤ 1 + 1/80`
  have hρ2 : ρ ≤ 1 + 1 / 80 := by
    refine hρ.trans ?_
    have : ε / (2 * frameCE) ≤ 1 / 80 := by
      rw [div_le_iff₀ (mul_pos two_pos frameCE_pos)]
      nlinarith
    linarith
  rw [inv_mul_eq_div, lt_div_iff₀ hρ0]
  nlinarith [mul_le_mul_of_nonneg_left hρ2 hG.le]

end Answer

end BcoDim.Oct30.Count
