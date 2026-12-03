/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.CaseSOracle
public import BcoDim.Oct30.Count.OctTail
public import BcoDim.Oct30.Count.OctFreeParam
public import BcoDim.Oct30.Count.SmoothedFacts

@[expose] public section

/-!
# Lemma 7.7 of the paper, Case S: the octave of a level

The octave of level `j` is Theorem 6.3 of the paper
(`octFP`, OctFParam.lean) at `P'_j` (`sP`) for the loss `ψ = Ψ/c_ψ` (`sLoss`), with the stage `St` of the level read
through the parameter (`sStP`) and the oracle of Lemma 7.6 of the paper (`sOJ`); its parameter is `((θ, g),
(w₀, x₀))`. Under every noise of N3:

* `sOct_tailN`: when `u` leads by more than `τ₁`, from a start `x₀` within `(1 + √2) D_j` of `v = cV` at smoothed
  value `ψ⋆ + 1.025 G'_j/c_ψ`, the output `Y` has `ψ(Y) - ψ⋆ > a G'_j/c_ψ` or `|Y - v| > 4.75 D_j + (200 a)^{1/2} R_1`
  with probability at most `K p_st + N_tot δ_L + 0.34/a` (`octFP_tailN`, the frame `sOctFrame`, Lemma 5.2 of the
  paper at the smoothed loss, the threshold oracle `sOrc_threshold` at `v = cV`);
* `sOct_ecostN`: whether or not `u` leads, from a start at smoothed value `ψ⋆ + 1.2 G'_j/c_ψ`, its bill in the
  currency `ψ - ψ⋆` is at most `sOctB` (`octFP_ecost_freeN`, the stage frame `sStageFrame`, the oracle at `v = 0`
  and its bill `sOrc_ecostN`).
-/

open MeasureTheory Real
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Oct30.Count

open Anchor

variable {D : ℕ}

/-- The numbers of the octave of a level: its stage `St`, the black box `B` of Lemma 7.6 of the paper and its
horizon `T`, the geometric test of Lemma 7.6 of the paper (`w0`, `m`, `Lt`) and its repetitions `R`. -/
structure SOctPar (D : ℕ) where
  St : Machine (Euc D) (Euc D) (Euc D)
  B : Machine (Euc D) Unit (Euc D)
  T : ℕ
  w0 : ℝ
  m : ℝ
  Lt : ℕ
  R : ℕ

/-- The stage of a level, read through the parameter `((θ, g), x)`. -/
noncomputable def sStP (St : Machine (Euc D) (Euc D) (Euc D)) : Machine (Euc D) (SPar D × Euc D) (Euc D) :=
  St.comap Prod.snd measurable_snd

lemma sP_tau0_pos {k : LGConst} {C : ℝ} {a : ℕ} {G : ℝ} (HN : CaseSNum D G) (hG : 0 < G) (j : ℕ) :
    0 < (sP k C a D G j).τ0 := by
  have := sGpp_pos HN hG j
  show 0 < sGj D G j / sC / 40
  positivity

/-- **The octave of level `j`**, from `((θ, g), (w₀, x₀))` to its output. -/
noncomputable def sOctM (k : LGConst) (C : ℝ) (a : ℕ) (G : ℝ) (Q : SOctPar D) (j : ℕ)
    (hτ : 0 < (sP k C a D G j).τ0) : Machine (Euc D) (SPar D × (Euc D × Euc D)) (Euc D) :=
  (octFP (sP k C a D G j) (sStP Q.St) (sOJ k G Q.B Q.T j Q.w0 Q.m Q.Lt Q.R) hτ).toMachine

/-- The bill of one call of the oracle of level `j` (`sOrc_ecostN`), at the regret `ε` of the black box. -/
noncomputable def sOCo (k : LGConst) (G : ℝ) (Q : SOctPar D) (j : ℕ) (θ : TopParam D) (fs ε : ℝ) : ℝ≥0∞ :=
  Q.R * (ENNReal.ofReal (bbC f2cE / sC * (ε * Q.T)) +
    Q.T * ENNReal.ofReal ((12 * topKappa3 D * (sGj D G j / sC) + sOGap D G θ fs) / sC) +
    sOCt D (sGj D G j / sC) Q.w0 Q.m Q.Lt (sOGap D G θ fs / sC) (sOBmax D G (sDj k D G j)))

/-- The bill of an octave whether or not a comparator exists (`octFP_ecost_freeN`), for the bill `co` of a call of
its oracle. -/
noncomputable def octCostB (P : OctParams) (pst δL : ℝ) (co : ℝ≥0∞) : ℝ≥0∞ :=
  P.K * ((stagePlaysN P : ℝ≥0∞) * ENNReal.ofReal (6 * P.G)) +
    P.K * ((stagePlaysN P : ℝ≥0∞) * ENNReal.ofReal (P.G * (1.22 + 843 * (P.D / P.R) ^ 2))) *
      min 1 (P.K * ENNReal.ofReal pst + P.Ntot * ENNReal.ofReal δL) +
    P.Ntot * co + ENNReal.ofReal (2.8 * P.G * finT P) +
    ENNReal.ofReal (P.G * finT P * (2.42 + 82 * (P.D / P.R) ^ 2)) *
      min 1 (P.K * ENNReal.ofReal pst + P.Ntot * ENNReal.ofReal δL)

section Oct

variable {k : LGConst} {C : ℝ} {a : ℕ} {G : ℝ} {f : Euc D → ℝ} {xo : Euc D} {θ : TopParam D} {g : Euc D}
  (hf : f ∈ LossB D) (hxo : xo ∈ Metric.closedBall (0 : Euc D) 1)
  (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) (H : FaLeaderHyp k C a G f xo θ)
  (hG : 0 < G) (hD : 1 ≤ D) (HN : CaseSNum D G) (hk : k.Valid) {j : ℕ} (hj : j ≤ 11)
  (hSm : LemmaSmoothPhi) (Q : SOctPar D) (hR : Regime (sP k C a D G j)) {pst : ℝ}
  (hSt : ∀ (φ : Euc D → ℝ) (ψs : ℝ) (Kout : Set (Euc D)), StageFrame (sP k C a D G j) φ ψs Kout →
    StageSpecN (sP k C a D G j) pst φ ψs Kout Q.St)
  (hT : 1 ≤ Q.T)
  (hB : ∀ Φ ∈ LossB D, ∀ N ∈ noiseN3, Q.B.elvalN N (physOracle Φ) (physBill Φ) Q.T () ≤
    ENNReal.ofReal (topKappa3 D * (sGj D G j / sC) / (80 * bbC f2cE) * Q.T))
  (hw0 : 0 < Q.w0) (hm : 0 < Q.m) (hwL : 2 * (Q.w0 / 2 ^ Q.Lt) ≤ topKappa3 D * (sGj D G j / sC) / sC) {δL : ℝ}
  (hδL : (1 / 4 : ℝ) ^ Q.R + 6 * Q.R * ((Q.Lt + 1) * exp (-Q.m / 2)) ≤ δL)

include hSm hR in
lemma sOct_smooth (SF : StageFrame (sP k C a D G j) (sLoss k G f θ g) (f xo / sC) (sKoutJ k G f θ g j)) :
    SmoothPhiAt (sP k C a D G j) (smoothed (sLoss k G f θ g) (sP k C a D G j).s) (f xo / sC) := by
  have hCL := hR.CL_pos
  exact smoothPhiAt_of (by positivity) SF.lip hSm hR SF.dim rfl SF.convex SF.lower

include hf hxo hmin H hG hD HN hk hj hSm hR hSt hT hB hw0 hm hwL hδL in
/-- **The output of the octave of level `j`** when `u` leads: value above `a G'_j/c_ψ` or distance to `v = cV`
above `4.75 D_j + (200 a)^{1/2} R_1` with probability at most `K p_st + N_tot δ_L + 0.34/a`. -/
theorem sOct_tailN (hκ : 1 ≤ topKappa D) (hu : 3 * G / 80 < ⟪g, topComp xo θ⟫) (hg : g ∈ topDir θ)
    {x0 : Euc D} (hx0d : ‖x0 - cV G sS xo θ g‖ ≤ (1 + √2) * sDj k D G j)
    (hx0v : smoothed (sLoss k G f θ g) sS x0 ≤ f xo / sC + 1.025 * (sGj D G j / sC))
    (hτ : 0 < (sP k C a D G j).τ0) {a' : ℝ} (ha : 0 < a') {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (sOctM k C a G Q j hτ).olawN N (sLoss k G f θ g) ((θ, g), (x0, x0))
        {Y | a' * (sGj D G j / sC) < sLoss k G f θ g Y - f xo / sC ∨
          4.75 * sDj k D G j + √(200 * a') * sR1 k C a D G < ‖Y - cV G sS xo θ g‖} ≤
      (sP k C a D G j).K * ENNReal.ofReal pst + (sP k C a D G j).Ntot * ENNReal.ofReal δL +
        ENNReal.ofReal (0.34 / a') := by
  have SF := sOctFrame hf hxo hmin H hG hD HN hk (C := C) (a := a) hκ hu hg hj hx0d hx0v
  have hO : ThresholdOracleN (sP k C a D G j) 2 δL (sLoss k G f θ g) (cV G sS xo θ g) (sKoutJ k G f θ g j)
      Set.univ (sOrc k G Q.B Q.T j Q.w0 Q.m Q.Lt Q.R θ g) :=
    sOrc_threshold hf hxo hmin H hG hD HN hk hj Q.B Q.T Q.Lt Q.R hT hB hw0 hm hwL hδL Set.univ
      (Or.inr ⟨rfl, hu, hg⟩)
  have Hy : OctHypN (sP k C a D G j) (sLoss k G f θ g) (f xo / sC) (cV G sS xo θ g) x0 x0 (sKoutJ k G f θ g j)
      Set.univ pst δL ((sStP Q.St).comap (Prod.mk (θ, g)) measurable_prodMk_left)
      ((sOJ k G Q.B Q.T j Q.w0 Q.m Q.Lt Q.R).comap (Prod.mk (θ, g)) measurable_prodMk_left) :=
    ⟨hR, SF, sOct_smooth hSm hR SF.toStageFrame, hSt _ _ _ SF.toStageFrame, hO,
      fun _ _ _ => Set.mem_univ _⟩
  exact octFP_tailN hτ (sStP Q.St) (sOJ k G Q.B Q.T j Q.w0 Q.m Q.Lt Q.R) (θ, g) Hy hN ha

include hf hxo hmin H hG hD HN hk hj hSm hR hSt hT hB hw0 hm hwL hδL in
/-- **The bill of the octave of level `j`**, whether or not `u` leads, from a start at smoothed value
`ψ⋆ + 1.2 G'_j/c_ψ`. -/
theorem sOct_ecostN {x0 : Euc D} (hx0v : smoothed (sLoss k G f θ g) sS x0 ≤ f xo / sC + 1.2 * (sGj D G j / sC))
    (hτ : 0 < (sP k C a D G j).τ0) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (sOctM k C a G Q j hτ).ecostN N (sLoss k G f θ g) (octBill (sLoss k G f θ g) (f xo / sC)) ((θ, g), (x0, x0)) ≤
      octCostB (sP k C a D G j) pst δL
        (sOCo k G Q j θ (f xo) (topKappa3 D * (sGj D G j / sC) / (80 * bbC f2cE))) := by
  have SF := sStageFrame hf hxo hmin H hG hD HN hk (C := C) (a := a) (g := g) hj
  have hO : ThresholdOracleN (sP k C a D G j) 2 δL (sLoss k G f θ g) 0 (sKoutJ k G f θ g j)
      Set.univ (sOrc k G Q.B Q.T j Q.w0 Q.m Q.Lt Q.R θ g) :=
    sOrc_threshold hf hxo hmin H hG hD HN hk hj Q.B Q.T Q.Lt Q.R hT hB hw0 hm hwL hδL Set.univ (Or.inl rfl)
  have Hy : OctHyp0N (sP k C a D G j) (sLoss k G f θ g) (f xo / sC) x0 x0 (sKoutJ k G f θ g j)
      Set.univ pst δL ((sStP Q.St).comap (Prod.mk (θ, g)) measurable_prodMk_left)
      ((sOJ k G Q.B Q.T j Q.w0 Q.m Q.Lt Q.R).comap (Prod.mk (θ, g)) measurable_prodMk_left) :=
    ⟨hR, SF.dim, SF.convex, SF.lip, SF.lower, hx0v, sOct_smooth hSm hR SF, hSt _ _ _ SF, hO,
      fun _ _ _ => Set.mem_univ _⟩
  have hOc : ∀ Nz ∈ noiseN3, ∀ g' : Euc D, (sOJ k G Q.B Q.T j Q.w0 Q.m Q.Lt Q.R).ecostN Nz (sLoss k G f θ g)
      (octBill (sLoss k G f θ g) (f xo / sC)) ((θ, g), g') ≤
        sOCo k G Q j θ (f xo) (topKappa3 D * (sGj D G j / sC) / (80 * bbC f2cE)) := by
    intro Nz hNz g'
    have h := sOrc_ecostN hf hxo hmin H hG hD HN hk (j := j) (g := g) Q.B Q.T Q.Lt Q.R hB hw0 hm g' hNz
    unfold sOrc at h
    rw [Machine.ecostN_comap] at h
    exact h
  exact octFP_ecost_freeN hτ (θ, g) Hy hOc hN

end Oct

end BcoDim.Oct30.Count
