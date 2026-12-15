/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.BridgeStage
public import BcoDim.PMain.CutPS

/-!
# Bridge d: the count's frame from the free energy, link 1 and Lemma "The cut"

The count's frame `PSFrame` at the scaled free energy `J = JS S φ f⋆` with gradient `gJS S φ`, the comparator
`ū = u/R`, `u = (1 - s) S₁(x° - m₀)`, the start `ξ₀ = x₀/R`, `x₀ = (1 - s) S₁(retr c - m₀)`, and the set
`S = {w ∈ cut : M(w) ≤ B + 1}` of the solve's cut and kernel:

* `jS_upper`, `jS_lower`: `J` is convex and `1`-smooth with gradient `gJS`, from the convexity and smoothness of
  Lemma 4.2 of the paper (`Φ` convex and `1/γ`-smooth with gradient `-m/γ`) at `γ = R²/G`: `R/(γ G) = 1/R` and `R²/(γ G) = 1`.
* `psFrame_at`: on link 1's checks and good event at the level `h/2` (from the centre `retr c` with
  `f(retr c) ≤ f⋆ + G` and `ρ ≤ 1`) and on the reference value's good event: `J(ū) ≤ (s h + G/50)/G`
  (`f̂(u) - f⋆ ≤ s h` by smoothing along the anchor's cloud, `Φ ≤ f̂ + G/50`), `J(ξ₀) ≤ (G + s h + G/50)/G`,
  `‖ū‖ ≤ D₁/R ≤ K`, `‖ξ₀ - ū‖ ≤ (2^{1/2} + 1) D₁/R ≤ c_{ξ₀} K` (link 1's (1b)), `S ⊆ K B₂` (the cut's radius
  `C_K K` with `C_K = 1`) and `ū/2 ∈ S` (Lemma "The cut" (c)).

Junk values: `R⁻¹` with `R > 0` and the divisions by `G > 0` (the stage's regime).
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace BcoDim.PMain

open BcoDim.Lib.Bandit BcoDim.Count BcoDim.Main BcoDim.Persp BcoDim.PRun

section Generic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

omit [BorelSpace E] in
/-- `J` is `1`-smooth with gradient `gJS`. -/
theorem jS_upper (S : StageParams) (hR : RegimeCore S.toOctParams) {φ : E → ℝ} {ψs : ℝ}
    (hS : SmoothPhiAt S.toOctParams (smoothed φ S.s) ψs) (x x' : E) :
    JS S φ ψs x' ≤ JS S φ ψs x + ⟪gJS S φ x, x' - x⟫ + 1 / 2 * ‖x' - x‖ ^ 2 := by
  have hRp := hR.pos_R
  have hG := hR.pos_G
  have h := hS.firstOrder.descent (S.R • x) (S.R • x')
  set m := gibbsMean (smoothed φ S.s) S.ν S.γ (S.R • x)
  set a := ⟪m, x' - x⟫
  set q := ‖x' - x‖ ^ 2
  have e1 : S.R • x' - S.R • x = S.R • (x' - x) := (smul_sub _ _ _).symm
  rw [e1, real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
  have hγ : S.γ = S.R ^ 2 / S.G := rfl
  have e2 : -(1 / S.γ) * (S.R * a) = -(S.G / S.R) * a := by rw [hγ]; field_simp
  have e3 : 1 / S.γ / 2 * (S.R ^ 2 * q) = S.G / 2 * q := by rw [hγ]; field_simp
  rw [e2, e3] at h
  have hg : ⟪gJS S φ x, x' - x⟫ = -(S.R⁻¹) * a := by rw [gJS, real_inner_smul_left]
  rw [hg]
  unfold JS
  have e4 : (freeEnergy (smoothed φ S.s) S.ν S.γ (S.R • x) - ψs) / S.G + -S.R⁻¹ * a + 1 / 2 * q =
      (freeEnergy (smoothed φ S.s) S.ν S.γ (S.R • x) - ψs + -(S.G / S.R) * a + S.G / 2 * q) / S.G := by
    field_simp
  rw [e4]
  exact div_le_div_of_nonneg_right (by linarith) hG.le

omit [BorelSpace E] in
/-- `J` is convex with gradient `gJS`. -/
theorem jS_lower (S : StageParams) (hR : RegimeCore S.toOctParams) {φ : E → ℝ} {ψs : ℝ}
    (hS : SmoothPhiAt S.toOctParams (smoothed φ S.s) ψs) (x x' : E) :
    JS S φ ψs x + ⟪gJS S φ x, x' - x⟫ ≤ JS S φ ψs x' := by
  have hRp := hR.pos_R
  have hG := hR.pos_G
  have h := hS.firstOrder.convex (S.R • x) (S.R • x')
  set m := gibbsMean (smoothed φ S.s) S.ν S.γ (S.R • x)
  set a := ⟪m, x' - x⟫
  have e1 : S.R • x' - S.R • x = S.R • (x' - x) := (smul_sub _ _ _).symm
  rw [e1, real_inner_smul_left, real_inner_smul_right] at h
  have hγ : S.γ = S.R ^ 2 / S.G := rfl
  have e2 : -(1 / S.γ) * (S.R * a) = -(S.G / S.R) * a := by rw [hγ]; field_simp
  rw [e2] at h
  have hg : ⟪gJS S φ x, x' - x⟫ = -(S.R⁻¹) * a := by rw [gJS, real_inner_smul_left]
  rw [hg]
  unfold JS
  have e4 : (freeEnergy (smoothed φ S.s) S.ν S.γ (S.R • x) - ψs) / S.G + -S.R⁻¹ * a =
      (freeEnergy (smoothed φ S.s) S.ν S.γ (S.R • x) - ψs + -(S.G / S.R) * a) / S.G := by
    field_simp
  rw [e4]
  exact div_le_div_of_nonneg_right (by linarith) hG.le

omit [BorelSpace E] in
/-- `J ≥ 0`. -/
theorem jS_nonneg (S : StageParams) (hR : RegimeCore S.toOctParams) {φ : E → ℝ} {ψs : ℝ}
    (hS : SmoothPhiAt S.toOctParams (smoothed φ S.s) ψs) (x : E) : 0 ≤ JS S φ ψs x :=
  div_nonneg (sub_nonneg.2 (hS.lower _)) hR.pos_G.le

omit [BorelSpace E] in
/-- `J(x/R) ≤ (f̂(x) + G/50 - f⋆)/G`. -/
theorem jS_le_smoothed (S : StageParams) (hR : RegimeCore S.toOctParams) {φ : E → ℝ} {ψs : ℝ}
    (hS : SmoothPhiAt S.toOctParams (smoothed φ S.s) ψs) (x : E) :
    JS S φ ψs (S.R⁻¹ • x) ≤ (smoothed φ S.s x + S.G / 50 - ψs) / S.G := by
  unfold JS
  rw [smul_smul, mul_inv_cancel₀ hR.pos_R.ne', one_smul]
  exact div_le_div_of_nonneg_right (by linarith [hS.le_add x]) hR.pos_G.le

end Generic

variable {n : ℕ} {f : Euc n → ℝ} {fr : LinkFrame n}

/-- **Bridge d: the count's frame** at a good frame and a good reference value. -/
theorem psFrame_at (C : PRun.PSParams) (S : StageParams) (P : Persp.PSParams) (hR : RegimeCore S.toOctParams)
    {xo : Euc n} (hS : SmoothPhiAt S.toOctParams (smoothed (frameLoss f fr) S.s) (f xo)) (hC : CutConsts P) (hh : 0 < P.h)
    (hh1 : P.h ≤ 4 / 5) (hRR : P.R = S.R) (hCK : P.CK = 1) (hK : (P.K : ℝ) = C.K) (hf : f ∈ LossB n)
    (hxo : f xo = minB f) (hxoB : ‖xo‖ ≤ 1) {k : Anchor.LGConst} (hok : LinkFrameOK k (P.h / 2) fr)
    {Cw : ℝ} {aw : ℕ} {c : Euc n} (hgood : Link1Good k Cw aw (P.h / 2) f xo (retr c) fr)
    (hc : f (retr c) ≤ f xo + S.G) (hρ : linkRho k (P.h / 2) f xo (retr c) ≤ 1) {fref : ℝ}
    (href : |fref - smoothed (frameLoss f fr) (1 / 2) 0| ≤ P.h / 4)
    (hD1 : (Anchor.anchorPar k n (Anchor.anchorHorizon k n (P.h / 2))).D1 ≤ C.K * S.R)
    (hJub : S.s * P.h + S.G / 50 ≤ C.Jub * S.G) (hJxi0 : S.G + S.s * P.h + S.G / 50 ≤ C.Jxi0 * S.G)
    (hcxi0 : 1 + √2 ≤ C.cxi0) :
    PSFrame C (JS S (frameLoss f fr) (f xo)) (gJS S (frameLoss f fr))
      {w | w ∈ psCut P fr.1 fr.2.1 ∧ psM P (frameLoss f fr) fref w ≤ P.B + 1}
      (S.R⁻¹ • compPS S.s fr xo) (S.R⁻¹ • startPS S.s fr c) := by
  have hRp := hR.pos_R
  have hG := hR.pos_G
  have hs0 : 0 ≤ S.s := hR.pos_s.le
  have hs1 : S.s ≤ 1 := hR.s_le
  set D1 := (Anchor.anchorPar k n (Anchor.anchorHorizon k n (P.h / 2))).D1 with hD1def
  obtain ⟨hF1, -⟩ := cutPS_anchor hf hok hgood
  have hcl : ∫ w, ext f (fr.1 + fr.2.1 w) ∂(ProbabilityTheory.stdGaussian (Euc n)) ≤ f xo + P.h := by
    rw [← smoothed_one_zero_eq]
    exact hF1
  have hxoe : ext f xo = f xo := LossB.ext_eq_of_mem hf (by simpa using hxoB)
  have hu0 : ‖fr.2.2 (xo - fr.1)‖ ≤ D1 := hgood.2.1
  have hv0 : ‖fr.2.2 (retr c - fr.1)‖ ≤ √2 * D1 := by
    have h1 : ‖fr.2.2 (retr c - fr.1)‖ ≤ √(1 + linkRho k (P.h / 2) f xo (retr c)) * D1 := hgood.2.2.1
    have h2 : √(1 + linkRho k (P.h / 2) f xo (retr c)) ≤ √2 := Real.sqrt_le_sqrt (by linarith)
    have hD0 : 0 ≤ D1 := (norm_nonneg _).trans hu0
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hD0)
  have hKR : D1 / S.R ≤ C.K := by rw [div_le_iff₀ hRp]; exact hD1
  have hnu : ‖S.R⁻¹ • compPS S.s fr xo‖ ≤ C.K := by
    rw [compPS, smul_smul, norm_smul, Real.norm_of_nonneg (by have := inv_pos.2 hRp; nlinarith)]
    calc S.R⁻¹ * (1 - S.s) * ‖fr.2.2 (xo - fr.1)‖ ≤ S.R⁻¹ * 1 * D1 := by
          gcongr
          linarith
      _ = D1 / S.R := by ring
      _ ≤ C.K := hKR
  refine
    { upper := jS_upper S hR hS, lower := jS_lower S hR hS, nonneg := jS_nonneg S hR hS, Jub := ?_, Jxi0 := ?_,
      ub_le := hnu, xi0_ub := ?_, S_le := ?_, half_mem := ?_ }
  · -- `J(ū) ≤ J_ū`
    refine (jS_le_smoothed S hR hS _).trans ?_
    have hsm := smoothed_frameLoss_le hf hok hs0 hs1 xo
    rw [hxoe] at hsm
    have h1 : smoothed (frameLoss f fr) S.s (compPS S.s fr xo) ≤ f xo + S.s * P.h := by
      refine hsm.trans ?_
      nlinarith
    rw [div_le_iff₀ hG]
    linarith
  · -- `J(ξ₀) ≤ J_{ξ₀}`
    refine (jS_le_smoothed S hR hS _).trans ?_
    have hsm := smoothed_frameLoss_le hf hok hs0 hs1 (retr c)
    have hre : ext f (retr c) = f (retr c) := LossB.ext_eq_of_mem hf (retr_mem c)
    rw [hre] at hsm
    have h1 : smoothed (frameLoss f fr) S.s (startPS S.s fr c) ≤ f xo + S.G + S.s * P.h := by
      refine hsm.trans ?_
      nlinarith
    rw [div_le_iff₀ hG]
    linarith
  · -- `‖ξ₀ - ū‖ ≤ c_{ξ₀} K`
    rw [← smul_sub, startPS, compPS, ← smul_sub, ← map_sub, smul_smul, norm_smul,
      Real.norm_of_nonneg (by have := inv_pos.2 hRp; nlinarith)]
    have e : retr c - fr.1 - (xo - fr.1) = (retr c - fr.1) - (xo - fr.1) := rfl
    have hd : ‖fr.2.2 (retr c - fr.1 - (xo - fr.1))‖ ≤ √2 * D1 + D1 := by
      rw [map_sub]
      exact (norm_sub_le _ _).trans (add_le_add hv0 hu0)
    have hK0 : 0 ≤ C.K := (norm_nonneg _).trans hnu
    have hs2 : √2 * D1 + D1 = (1 + √2) * D1 := by ring
    calc S.R⁻¹ * (1 - S.s) * ‖fr.2.2 (retr c - fr.1 - (xo - fr.1))‖ ≤ S.R⁻¹ * 1 * ((1 + √2) * D1) := by
          gcongr
          · linarith
          · rw [← hs2]; exact hd
      _ = (1 + √2) * (D1 / S.R) := by ring
      _ ≤ (1 + √2) * C.K := by gcongr
      _ ≤ C.cxi0 * C.K := mul_le_mul_of_nonneg_right hcxi0 hK0
  · intro w hw
    have h1 := hw.1.1
    rw [hCK, one_mul, hK] at h1
    exact h1
  · have hub' : ‖P.R⁻¹ • compPS S.s fr xo‖ ≤ P.CK * P.K := by rw [hCK, one_mul, hK, hRR]; exact hnu
    obtain ⟨h1, h2⟩ := cut_half P hC hh hh1 (hRR ▸ hRp) hf hxo hxoB hok hgood href hs0 hs1 hub'
    rw [hRR] at h1 h2
    exact ⟨h1, by linarith⟩

end BcoDim.PMain
