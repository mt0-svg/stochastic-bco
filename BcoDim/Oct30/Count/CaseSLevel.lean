/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.CaseSOctave
public import BcoDim.Oct30.Count.LevelLoop

@[expose] public section

/-!
# Lemma 7.7 of the paper, Case S: a level

Level `j` of Case S is the retry loop `levMach` (LevelLoop.lean) of the octave of
level `j` (`sOctM`, CaseSOctave.lean): up to `M` tries from the start `x₀`, a candidate of norm above `ρ` discarded,
the others tested by the geometric value test (`geomVP`) of `ψ(Y) - λ_t/c_ψ` between `lo = 0.85 G''_{j+1}` and
`hi = G''_{j+1}`, with `G''_i = G'_i/c_ψ`. Under every noise of N3:

* `sLev_badInN`: whatever the start, an accepted output has `ψ - λ_t/c_ψ ≥ hi` or norm above `ρ` with probability
  at most `M δ_c`, `δ_c = 2 (L_c + 1) e^{-m_c/2}`;
* `sLev_stopN`: when `u` leads by more than `τ₁`, from a start within `(1 + √2) D_j` of `v = cV` at smoothed value
  `ψ⋆ + 1.025 G''_j`, with `ρ ≥ D_0 + 4.75 D_j + (200 a)^{1/2} R_1` and `0 < a ≤ 2/5`, the loop stops with
  probability at most `q^M + 2 M δ_c`, `q = K p_st + N_tot δ_L + 0.34/a`;
* `sLev_ecostN`: whether or not `u` leads, from a start at smoothed value `ψ⋆ + 1.2 G''_j`, its bill in the
  currency `ψ - ψ⋆` is at most `M (octCostB + geomCt)`;
* the starts: `sStart_zero` (the origin, at smoothed value `ψ⋆ + 1.025 G''_0`), `sStart_next` (an output with
  `ψ(Y) - λ_t/c_ψ < G''_{j+1}` starts level `j + 1` from `(1 - s) Y` at smoothed value `ψ⋆ + 1.025 G''_{j+1}`),
  `sStart_dist` (within `(1 + √2) D_{j+1}` of `v` when `|Y| ≤ ρ` and `ρ + D_0 ≤ (1 + √2) D_{j+1}`).
-/

open MeasureTheory Real
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Oct30.Count

open Anchor

variable {D : ℕ}

/-- The numbers of a level: those of its octave, the radius `ρ` of the candidates kept, the geometric test
(`wc`, `mc`, `Lc`) and the number of tries `M`. -/
structure SLevPar (D : ℕ) extends SOctPar D where
  ρ : ℝ
  wc : ℝ
  mc : ℝ
  Lc : ℕ
  M : ℕ

/-- The level of the tests, `λ_t/c_ψ`. -/
noncomputable def sLam (p : SPar D) : ℝ := p.1.2.1 / sC

lemma measurable_sLam : Measurable (sLam (D := D)) := measurable_fst.snd.fst.div_const _

/-- The test of level `j`: geometric, between `0.85 G''_{j+1}` and `G''_{j+1}`. -/
noncomputable def sVP (D : ℕ) (G : ℝ) (Q : SLevPar D) (j : ℕ) : VTestPar :=
  geomVP (0.85 * (sGj D G (j + 1) / sC)) (sGj D G (j + 1) / sC) Q.wc Q.mc Q.Lc

/-- **Level `j`**, from `((θ, g), x₀)` to a flag and a point. -/
noncomputable def sLevM (k : LGConst) (C : ℝ) (a : ℕ) (G : ℝ) (Q : SLevPar D) (j : ℕ)
    (hτ : 0 < (sP k C a D G j).τ0) : Machine (Euc D) (SPar D × Euc D) (Bool × Euc D) :=
  levMach (sOctM k C a G Q.toSOctPar j hτ) measurable_sLam Q.ρ (sVP D G Q j) Q.M

/-- The bad event of the test of a level, `2 (L_c + 1) e^{-m_c/2}`. -/
noncomputable def sDc (Q : SLevPar D) : ℝ≥0∞ := 2 * (Q.Lc + 1) * ENNReal.ofReal (exp (-Q.mc / 2))

/-- The bill of one geometric test, uniform in the point read (the right side of `geomVP_bill_le`). -/
noncomputable def geomCt (lo w0 m : ℝ) (L : ℕ) (c bmax : ℝ) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal ((m / w0 ^ 2 + 1) * max bmax 0 + 4 / 3 * m * (lo + c) * ((2 : ℝ) ^ L) ^ 2 / w0 ^ 2 +
      8 * m * 2 ^ L / w0 + L * (lo + c) + 4 * w0) +
    ENNReal.ofReal (m * ((2 : ℝ) ^ (L + 1)) ^ 2 / (3 * w0 ^ 2) + (L + 1)) * ENNReal.ofReal (max bmax 0) * δ

/-- The bill of one test of level `j`: the gap `(λ_t - f(x°))/c_ψ` and the cap
`16.4 κ₂ G/c_ψ + (5/2) 2^{1/2} D^{-1/2} ρ` of the bill of a kept candidate. -/
noncomputable def sLCt (D : ℕ) (G : ℝ) (Q : SLevPar D) (j : ℕ) (θ : TopParam D) (fs : ℝ) : ℝ≥0∞ :=
  geomCt (0.85 * (sGj D G (j + 1) / sC)) Q.wc Q.mc Q.Lc ((θ.2.1 - fs) / sC)
    (16.4 * topKappa2 D * G / sC + 5 / 2 * √2 / √(D : ℝ) * Q.ρ) (sDc Q)

/-! ### The starts -/

section Start

variable {k : LGConst} {C : ℝ} {a : ℕ} {G : ℝ} {f : Euc D → ℝ} {xo : Euc D} {θ : TopParam D} {g : Euc D}
  (hf : f ∈ LossB D) (hxo : xo ∈ Metric.closedBall (0 : Euc D) 1)
  (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) (H : FaLeaderHyp k C a G f xo θ)
  (hG : 0 < G) (hD : 1 ≤ D) (HN : CaseSNum D G)

include hf H hG hD HN in
/-- The origin starts level `0` at smoothed value `ψ⋆ + 1.025 G''_0`. -/
lemma sStart_zero : smoothed (sLoss k G f θ g) sS 0 ≤ f xo / sC + 1.025 * (sGj D G 0 / sC) := by
  have h := sPsi_start_zero hf H hG hD (g := g) sS_pos.le sS_le_one
  have hc := sC_bounds
  have hc0 : sC ≠ 0 := sC_pos.ne'
  have hκ := HN.kappa2
  have e : sLoss k G f θ g = fun y => sPsi k G f θ g y / sC := rfl
  have e0 : sGj D G 0 = 29 * topKappa2 D * G := by unfold sGj; simp
  rw [e, smoothed_div, div_le_iff₀ (by linarith)]
  have : (f xo / sC + 1.025 * (sGj D G 0 / sC)) * sC = f xo + 1.025 * sGj D G 0 := by field_simp
  rw [this, e0]
  nlinarith [mul_pos hκ hG]

include hf hxo hmin H hG hD HN in
/-- An output with `ψ(Y) - λ_t/c_ψ < G''_{j+1}` starts level `j + 1` from `(1 - s) Y` at smoothed value
`ψ⋆ + 1.025 G''_{j+1}`. -/
lemma sStart_next {j : ℕ} (hj : j + 1 ≤ 11) {Y : Euc D}
    (hY : sLoss k G f θ g Y - sLam (θ, g) < sGj D G (j + 1) / sC) :
    smoothed (sLoss k G f θ g) sS ((1 - sS) • Y) ≤ f xo / sC + 1.025 * (sGj D G (j + 1) / sC) := by
  have hc := sC_bounds
  have hc0 : sC ≠ 0 := sC_pos.ne'
  have hl1 := fxo_add_le_lam hf hxo hmin H
  have hl2 := lam_sub_fxo_le H
  have hh1 := topH1_nonneg (D := D) hG
  have hst := HN.start (j + 1) hj
  have hGj' : 0 < sGj D G (j + 1) := by
    have := HN.kappa2
    unfold sGj
    positivity
  have e : sLoss k G f θ g = fun y => sPsi k G f θ g y / sC := rfl
  have hY' : sPsi k G f θ g Y ≤ f xo + (θ.2.1 - f xo + sGj D G (j + 1)) := by
    have h1 : sLoss k G f θ g Y - sLam (θ, g) = (sPsi k G f θ g Y - θ.2.1) / sC := by
      show sPsi k G f θ g Y / sC - θ.2.1 / sC = _
      ring
    rw [h1, div_lt_div_iff_of_pos_right sC_pos] at hY
    linarith
  have h := sPsi_start_le hf H hG hD (g := g) sS_pos.le sS_le_one (by linarith) hY'
  rw [e, smoothed_div, div_le_iff₀ (by linarith)]
  have : (f xo / sC + 1.025 * (sGj D G (j + 1) / sC)) * sC = f xo + 1.025 * sGj D G (j + 1) := by field_simp
  rw [this]
  linarith

include hf hxo hmin H hG hD HN in
/-- The start `(1 - s) Y` of level `j + 1` is within `(1 + √2) D_{j+1}` of `v = cV` when `|Y| ≤ ρ`,
`ρ + D_0 ≤ (1 + √2) D_{j+1}` and `u` leads. -/
lemma sStart_dist (hk : k.Valid) (hu : 3 * G / 80 < ⟪g, topComp xo θ⟫) (hg : g ∈ topDir θ) {Y : Euc D} {ρ : ℝ}
    (hY : ‖Y‖ ≤ ρ) {j : ℕ} (hρ : ρ + sD0 k D G ≤ (1 + √2) * sDj k D G (j + 1)) :
    ‖(1 - sS) • Y - cV G sS xo θ g‖ ≤ (1 + √2) * sDj k D G (j + 1) := by
  have hcv := (cV_spec hf hxo hmin H hG HN.kappa hu hk hD HN.h1 hg sS_pos.le sS_le_one).2
  have h := norm_start_sub_le sS_pos.le sS_le_one Y (cV G sS xo θ g)
  unfold sD0 at hρ
  linarith

include hf hxo hmin H hG hD HN in
/-- The origin is within `(1 + √2) D_0` of `v = cV` when `u` leads. -/
lemma sStart_dist_zero (hk : k.Valid) (hu : 3 * G / 80 < ⟪g, topComp xo θ⟫) (hg : g ∈ topDir θ) :
    ‖(0 : Euc D) - cV G sS xo θ g‖ ≤ (1 + √2) * sDj k D G 0 := by
  have hcv := (cV_spec hf hxo hmin H hG HN.kappa hu hk hD HN.h1 hg sS_pos.le sS_le_one).2
  rw [zero_sub, norm_neg]
  have e : sDj k D G 0 = 1.01 * topDS k D G + hingeCw (topKappa2 D) G D := by unfold sDj sD0; simp
  rw [e]
  have h0 : 0 ≤ 1.01 * topDS k D G + hingeCw (topKappa2 D) G D := (norm_nonneg _).trans hcv
  have : 0 ≤ √(2 : ℝ) * (1.01 * topDS k D G + hingeCw (topKappa2 D) G D) := by positivity
  linarith

end Start

/-! ### The level -/

section Level

variable {k : LGConst} {C : ℝ} {a : ℕ} {G : ℝ} {f : Euc D → ℝ} {xo : Euc D} {θ : TopParam D} {g : Euc D}
  (hf : f ∈ LossB D) (hxo : xo ∈ Metric.closedBall (0 : Euc D) 1)
  (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) (H : FaLeaderHyp k C a G f xo θ)
  (hG : 0 < G) (hD : 1 ≤ D) (HN : CaseSNum D G) (hk : k.Valid) {j : ℕ} (hj : j ≤ 11)
  (hSm : LemmaSmoothPhi) (Q : SLevPar D) (hR : Regime (sP k C a D G j)) {pst : ℝ}
  (hSt : ∀ (φ : Euc D → ℝ) (ψs : ℝ) (Kout : Set (Euc D)), StageFrame (sP k C a D G j) φ ψs Kout →
    StageSpecN (sP k C a D G j) pst φ ψs Kout Q.St)
  (hT : 1 ≤ Q.T)
  (hB : ∀ Φ ∈ LossB D, ∀ N ∈ noiseN3, Q.B.elvalN N (physOracle Φ) (physBill Φ) Q.T () ≤
    ENNReal.ofReal (topKappa3 D * (sGj D G j / sC) / (80 * bbC f2cE) * Q.T))
  (hw0 : 0 < Q.w0) (hm : 0 < Q.m) (hwL : 2 * (Q.w0 / 2 ^ Q.Lt) ≤ topKappa3 D * (sGj D G j / sC) / sC) {δL : ℝ}
  (hδL : (1 / 4 : ℝ) ^ Q.R + 6 * Q.R * ((Q.Lt + 1) * exp (-Q.m / 2)) ≤ δL)
  (hwc0 : 0 < Q.wc) (hmc : 0 < Q.mc) (hwc : 2 * (Q.wc / 2 ^ Q.Lc) ≤ 0.15 * (sGj D G (j + 1) / sC))

lemma sVP_hL (h : 2 * (Q.wc / 2 ^ Q.Lc) ≤ 0.15 * (sGj D G (j + 1) / sC)) :
    (sVP D G Q j).lo ≤ (sVP D G Q j).hi - 2 * (sVP D G Q j).w (sVP D G Q j).L :=
  geomVP_hL (by linarith)

include hf H hG hD hwc0 hmc hwc in
/-- **The bad answers of level `j`**, whatever the start: an accepted output has `ψ - λ_t/c_ψ ≥ G''_{j+1}` or norm
above `ρ` with probability at most `M δ_c`. -/
theorem sLev_badInN (hτ : 0 < (sP k C a D G j).τ0) (x0 : Euc D) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (sLevM k C a G Q j hτ).olawN N (sLoss k G f θ g) ((θ, g), x0)
        {o | o.1 = true ∧ (sGj D G (j + 1) / sC ≤ sLoss k G f θ g o.2 - sLam (θ, g) ∨ Q.ρ < ‖o.2‖)} ≤
      Q.M * sDc Q :=
  levMach_badInN _ measurable_sLam Q.ρ (sVP D G Q j) Q.M (measurable_sLoss hf H hG hD)
    (fun i _ => geomVP_n_ne hmc hwc0 i) (sVP_hL Q hwc) (fun _ hN' => geomVP_not_good_le hmc hwc0 hN')
    ((θ, g), x0) hN

include hf hxo hmin H hG hD HN hk hj hSm hR hSt hT hB hw0 hm hwL hδL hwc0 hmc hwc in
/-- **The stops of level `j`** when `u` leads by more than `τ₁`, from a start within `(1 + √2) D_j` of `v = cV` at
smoothed value `ψ⋆ + 1.025 G''_j`: at most `q^M + 2 M δ_c`, `q = K p_st + N_tot δ_L + 0.34/a`. -/
theorem sLev_stopN (hu : 3 * G / 80 < ⟪g, topComp xo θ⟫) (hg : g ∈ topDir θ) {x0 : Euc D}
    (hx0d : ‖x0 - cV G sS xo θ g‖ ≤ (1 + √2) * sDj k D G j)
    (hx0v : smoothed (sLoss k G f θ g) sS x0 ≤ f xo / sC + 1.025 * (sGj D G j / sC))
    (hτ : 0 < (sP k C a D G j).τ0) {a' : ℝ} (ha : 0 < a') (ha4 : a' ≤ 2 / 5)
    (hρ : sD0 k D G + (4.75 * sDj k D G j + √(200 * a') * sR1 k C a D G) ≤ Q.ρ)
    (hq : (sP k C a D G j).K * ENNReal.ofReal pst + (sP k C a D G j).Ntot * ENNReal.ofReal δL +
      ENNReal.ofReal (0.34 / a') ≤ 1) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (sLevM k C a G Q j hτ).olawN N (sLoss k G f θ g) ((θ, g), x0) {o | o.1 = false} ≤
      ((sP k C a D G j).K * ENNReal.ofReal pst + (sP k C a D G j).Ntot * ENNReal.ofReal δL +
        ENNReal.ofReal (0.34 / a')) ^ Q.M + 2 * Q.M * sDc Q := by
  have hc := sC_bounds
  have hl1 := fxo_add_le_lam hf hxo hmin H
  have hh1 := topH1_nonneg (D := D) hG
  have hGj := sGpp_pos HN hG j
  have hs : sGj D G (j + 1) / sC = sGj D G j / sC / 2 := by rw [sGj_succ]; ring
  have hcv := (cV_spec hf hxo hmin H hG HN.kappa hu hk hD HN.h1 hg sS_pos.le sS_le_one).2
  have hsub : {Y : Euc D | ¬ (‖Y‖ ≤ Q.ρ ∧ sLoss k G f θ g Y - sLam (θ, g) < (sVP D G Q j).lo)} ⊆
      {Y | a' * (sGj D G j / sC) < sLoss k G f θ g Y - f xo / sC ∨
        4.75 * sDj k D G j + √(200 * a') * sR1 k C a D G < ‖Y - cV G sS xo θ g‖} := by
    intro Y hY
    by_contra hc'
    simp only [Set.mem_ofPred_eq, not_or, not_lt] at hc'
    obtain ⟨hv, hd⟩ := hc'
    refine hY ⟨?_, ?_⟩
    · have := norm_le_norm_add_norm_sub' Y (cV G sS xo θ g)
      unfold sD0 at hρ
      linarith
    · show sLoss k G f θ g Y - sLam (θ, g) < 0.85 * (sGj D G (j + 1) / sC)
      have hlam : f xo / sC ≤ sLam (θ, g) := by
        show f xo / sC ≤ θ.2.1 / sC
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      have : a' * (sGj D G j / sC) ≤ 2 / 5 * (sGj D G j / sC) := mul_le_mul_of_nonneg_right ha4 hGj.le
      rw [hs]
      linarith
  refine levMach_stopN _ measurable_sLam Q.ρ (sVP D G Q j) Q.M (measurable_sLoss hf H hG hD)
    (fun i _ => geomVP_n_ne hmc hwc0 i) (sVP_hL Q hwc) (fun _ hN' => geomVP_not_good_le hmc hwc0 hN')
    ((θ, g), x0) hq (fun N' hN' => ?_) hN
  refine (measure_mono hsub).trans ?_
  exact sOct_tailN hf hxo hmin H hG hD HN hk hj hSm Q.toSOctPar hR hSt hT hB hw0 hm hwL hδL HN.kappa hu hg hx0d
    hx0v hτ ha hN'

include hf hxo hmin H hG hD HN hk hj hSm hR hSt hT hB hw0 hm hwL hδL hwc0 hmc in
/-- **The bill of level `j`**, whether or not `u` leads, from a start at smoothed value `ψ⋆ + 1.2 G''_j`, in the
currency `ψ - ψ⋆`. -/
theorem sLev_ecostN {x0 : Euc D} (hx0v : smoothed (sLoss k G f θ g) sS x0 ≤ f xo / sC + 1.2 * (sGj D G j / sC))
    (hτ : 0 < (sP k C a D G j).τ0) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (sLevM k C a G Q j hτ).ecostN N (sLoss k G f θ g) (octBill (sLoss k G f θ g) (f xo / sC)) ((θ, g), x0) ≤
      Q.M * (octCostB (sP k C a D G j) pst δL
          (sOCo k G Q.toSOctPar j θ (f xo) (topKappa3 D * (sGj D G j / sC) / (80 * bbC f2cE))) +
        sLCt D G Q j θ (f xo)) := by
  have hc := sC_bounds
  have hl1 := fxo_add_le_lam hf hxo hmin H
  have hh1 := topH1_nonneg (D := D) hG
  have hGj := sGpp_pos HN hG (j + 1)
  have hℓ : Measurable (sLoss k G f θ g) := measurable_sLoss hf H hG hD
  have hb : Measurable (octBill (sLoss k G f θ g) (f xo / sC)) := ENNReal.measurable_ofReal.comp (hℓ.sub_const _)
  refine levMach_ecostN _ measurable_sLam Q.ρ (sVP D G Q j) Q.M hℓ hb (fun i _ => geomVP_n_ne hmc hwc0 i)
    (fun _ hN' => geomVP_not_good_le hmc hwc0 hN') ((θ, g), x0)
    (fun N' hN' => sOct_ecostN hf hxo hmin H hG hD HN hk hj hSm Q.toSOctPar hR hSt hT hB hw0 hm hwL hδL hx0v hτ hN')
    (fun y hy => ?_) hN
  have hΨ0 : sPsi k G f θ g 0 ≤ f xo + 16.4 * topKappa2 D * G := by
    have := hingeSq_zero (sF_hingeHyp hf H hG) D (sDir θ g)
    unfold sPsi
    linarith
  have hlip := sLoss_lip hf H hG hD (g := g) y 0
  rw [sub_zero] at hlip
  have hL0 : 0 ≤ 5 / 2 * √2 / √(D : ℝ) := by positivity
  have hxb : sLoss k G f θ g y - f xo / sC ≤ 16.4 * topKappa2 D * G / sC + 5 / 2 * √2 / √(D : ℝ) * Q.ρ := by
    have hψ0 : sLoss k G f θ g 0 ≤ (f xo + 16.4 * topKappa2 D * G) / sC :=
      div_le_div_of_nonneg_right hΨ0 (by linarith)
    have h2 : 5 / 2 * √2 / √(D : ℝ) * ‖y‖ ≤ 5 / 2 * √2 / √(D : ℝ) * Q.ρ := mul_le_mul_of_nonneg_left hy hL0
    have h3 : (f xo + 16.4 * topKappa2 D * G) / sC = f xo / sC + 16.4 * topKappa2 D * G / sC := by ring
    have h4 := (abs_le.1 hlip).2
    linarith
  have hxv : sLoss k G f θ g y - f xo / sC ≤ sLoss k G f θ g y - sLam (θ, g) + (θ.2.1 - f xo) / sC := by
    show _ ≤ sLoss k G f θ g y - θ.2.1 / sC + (θ.2.1 - f xo) / sC
    exact le_of_eq (by ring)
  have hc0 : 0 ≤ 0.85 * (sGj D G (j + 1) / sC) + (θ.2.1 - f xo) / sC := by
    have : 0 ≤ (θ.2.1 - f xo) / sC := div_nonneg (by linarith) (by linarith)
    linarith
  exact geomVP_bill_le hmc.le hwc0 hxv hxb hc0 _

end Level

end BcoDim.Oct30.Count
