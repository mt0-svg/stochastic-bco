/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.CaseSParam
public import BcoDim.Oct30.Count.CaseSCheck
public import BcoDim.Oct30.Interfaces.Stage.BatchUla

@[expose] public section

/-!
# Lemma 7.7 of the paper, Case S: the frame of an inner octave

Inner octave `j ≤ 11` runs Theorem 6.3 of the paper at `P'_j` (`sP`) on `ψ = Ψ/c_ψ`
(`sLoss`) with `ψ⋆ = f(x°)/c_ψ`, the far body `K_out^j = {|y'| ≤ 3 D_j, Ψ(y') ≤ λ' + 2 κ₃ G'_j/c_ψ}` (`sKoutJ`),
`λ' = λ_t + 1.2 G'_0` the level of the sub-leaders (Lemma 7.6 of the paper).

* `sStageFrame`: the stage frame (`StageFrame`) of octave `j`, whether or not `u`
  leads: (F1), `0 ∈ K_out^j ⊆ 3 D_j B`, and the padding (F4) through `sR1_padding`.
* `sOctFrame`: when `u` leads by more than `τ₁`, the frame (F1) to (F4) at the comparator `v = cV` for every start
  `x₀` with `|x₀ - v| ≤ (1 + √2) D_j` and `E ψ(x₀ + s W) ≤ ψ⋆ + 1.025 G'_j/c_ψ`.
-/

open MeasureTheory Real
open scoped RealInnerProductSpace

namespace BcoDim.Oct30.Count

open Anchor

variable {D : ℕ}

/-- The level of the far body of inner octave `j`, `λ' + 2 κ₃ G'_j/c_ψ` with `λ' = λ_t + 1.2 G'_0`. -/
noncomputable def sLevJ (D : ℕ) (G : ℝ) (θ : TopParam D) (j : ℕ) : ℝ :=
  θ.2.1 + 1.2 * sGj D G 0 + 2 * topKappa3 D * (sGj D G j / sC)

/-- The far body of inner octave `j`, `{|y'| ≤ 3 D_j, Ψ(y') ≤ λ' + 2 κ₃ G'_j/c_ψ}`. -/
noncomputable def sKoutJ (k : LGConst) (G : ℝ) (f : Euc D → ℝ) (θ : TopParam D) (g : Euc D) (j : ℕ) :
    Set (Euc D) :=
  sKout k G f θ g (3 * sDj k D G j) (sLevJ D G θ j)

section Frame

variable {k : LGConst} {C : ℝ} {a : ℕ} {G : ℝ} {f : Euc D → ℝ} {xo : Euc D} {θ : TopParam D} {g : Euc D}
  (hf : f ∈ LossB D) (hxo : xo ∈ Metric.closedBall (0 : Euc D) 1)
  (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) (H : FaLeaderHyp k C a G f xo θ)
  (hG : 0 < G) (hD : 1 ≤ D) (HN : CaseSNum D G) (hk : k.Valid) {j : ℕ}

include hf hxo hmin H hG HN in
/-- The band of octave `j` above `f(x°)`: `16.4 κ₂ G` and `2 h₁ + 29 s κ₂ G` below it, `b̄` above it. -/
lemma sLevJ_band :
    16.4 * topKappa2 D * G ≤ sLevJ D G θ j - f xo ∧
      2 * topH1 D G + 29 * sS * topKappa2 D * G ≤ sLevJ D G θ j - f xo ∧
      sLevJ D G θ j - f xo ≤ sBbar D G := by
  have hl1 := fxo_add_le_lam hf hxo hmin H
  have hl2 := lam_sub_fxo_le H
  have hh1 := topH1_nonneg (D := D) hG
  have hz := HN.lam_zero
  have hc := HN.lam_comp
  have hsC := sC_bounds
  have hκ3 : 0 ≤ topKappa3 D := by unfold topKappa3; positivity
  have hGj0 : 0 ≤ sGj D G j / sC := by
    have := HN.kappa2
    unfold sGj
    exact div_nonneg (by positivity) (by linarith)
  have hjj : sGj D G j / sC ≤ sGj D G 0 / sC := by
    have := HN.kappa2
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    unfold sGj
    rw [pow_zero, div_one]
    exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  have hb3 : 0 ≤ 2 * topKappa3 D * (sGj D G j / sC) := by positivity
  unfold sLevJ sBbar
  refine ⟨by linarith, by linarith, ?_⟩
  have : 2 * topKappa3 D * (sGj D G j / sC) ≤ 2 * topKappa3 D * (sGj D G 0 / sC) :=
    mul_le_mul_of_nonneg_left hjj (by positivity)
  linarith

lemma sLevJ_eq : sLevJ D G θ j = f xo + (sLevJ D G θ j - f xo) := by ring

include hf hxo hmin H hG hD HN hk in
/-- **The stage frame of inner octave `j`**, whether or not `u` leads. -/
theorem sStageFrame (hj : j ≤ 11) :
    StageFrame (sP k C a D G j) (sLoss k G f θ g) (f xo / sC) (sKoutJ k G f θ g j) := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hk2 := HN.k2
  have hκ2 := HN.kappa2
  have hκG : topKappa2 D * G ≤ 1 := by linarith
  have hG1 : G ≤ 1 := by
    have h1 : 1 ≤ topKappa2 D := by unfold topKappa2; exact Real.one_le_rpow hD1 (by norm_num)
    nlinarith
  obtain ⟨hb1, -, hb3⟩ := sLevJ_band hf hxo hmin H hG HN (j := j)
  have hDS := (topDS_bounds hD hG hG1 k hk hκG).1
  have hDS0 : 0 < topDS k D G := lt_of_lt_of_le (by linarith) hDS
  obtain ⟨h01, -⟩ := sD0_bounds hD hG hG1 hκG hk (k := k)
  have hD00 : 0 ≤ sD0 k D G := by linarith
  have hj0 : sD0 k D G ≤ sDj k D G j := by
    have := sDj_mono k D G (Nat.zero_le j) hD00
    unfold sDj at this ⊢
    simpa using this
  have hρ : topDS k D G ≤ 3 * sDj k D G j := by linarith
  have hS := sKout_spec (g := g) hf H hG hb1 hDS0 hρ
  rw [← sLevJ_eq] at hS
  obtain ⟨-, h0, hw⟩ := hS
  have hball : sKoutJ k G f θ g j ⊆ Metric.closedBall 0 (3 * sDj k D G j) := fun y hy => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hy.1
  have hb0 : 0 ≤ sLevJ D G θ j - f xo := le_trans (by positivity) hb1
  refine ⟨?_, sLoss_convex hf H hG, ?_, sLoss_lower hf H hxo hmin, h0, hball,
    Metric.isBounded_closedBall.subset hball, ?_⟩
  · show Module.finrank ℝ (Euc D) = D
    exact finrank_euclideanSpace_fin
  · intro x y
    show |sLoss k G f θ g x - sLoss k G f θ g y| ≤ 5 / 2 * √2 / √(D : ℝ) * ‖x - y‖
    exact sLoss_lip hf H hG hD x y
  · show sCpad * (gaussianWidth (sKoutJ k G f θ g j) (gam D) + sDj k D G j * √(2 * log 128)) /
      √(sC0 (√2) (sR1 k C a D G) (sGj D G j / sC) D * D) ≤ sR1 k C a D G
    exact sR1_padding hD hG hG1 hκG hk hj hb0 hb3 (sC0_ge _ _ _ _) hw

include hf hxo hmin H hG hD HN hk in
/-- **The frame of inner octave `j`** at the comparator `v = cV`, when `u` leads by more than `τ₁`. -/
theorem sOctFrame (hκ : 1 ≤ topKappa D) (hu : 3 * G / 80 < ⟪g, topComp xo θ⟫) (hg : g ∈ topDir θ) (hj : j ≤ 11)
    {x0 : Euc D} (hx0d : ‖x0 - cV G sS xo θ g‖ ≤ (1 + √2) * sDj k D G j)
    (hx0v : smoothed (sLoss k G f θ g) sS x0 ≤ f xo / sC + 1.025 * (sGj D G j / sC)) :
    OctFrame (sP k C a D G j) (sLoss k G f θ g) (f xo / sC) (cV G sS xo θ g) x0 (sKoutJ k G f θ g j) := by
  have SF := sStageFrame hf hxo hmin H hG hD HN hk (C := C) (a := a) (g := g) hj
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hk2 := HN.k2
  have hκ2 := HN.kappa2
  have hκG : topKappa2 D * G ≤ 1 := by linarith
  have hG1 : G ≤ 1 := by
    have h1 : 1 ≤ topKappa2 D := by unfold topKappa2; exact Real.one_le_rpow hD1 (by norm_num)
    nlinarith
  have hh1 := HN.h1
  obtain ⟨hb1, hb2, -⟩ := sLevJ_band hf hxo hmin H hG HN (j := j)
  have hDS := (topDS_bounds hD hG hG1 k hk hκG).1
  obtain ⟨h01, -⟩ := sD0_bounds hD hG hG1 hκG hk (k := k)
  have hD00 : 0 ≤ sD0 k D G := by linarith
  have hj0 : sD0 k D G ≤ sDj k D G j := by
    have := sDj_mono k D G (Nat.zero_le j) hD00
    unfold sDj at this ⊢
    simpa using this
  have hcv := (cV_spec hf hxo hmin H hG hκ hu hk hD hh1 hg sS_pos.le sS_le_one).2
  have hcv' : 1.01 * topDS k D G + hingeCw (topKappa2 D) G D ≤ 3 * sDj k D G j := by
    unfold sD0 at hj0 hD00
    linarith
  have hmem := cV_mem_sKout hf hxo hmin H hG hκ hu hk hD hh1 hg sS_pos.le sS_le_one hcv' hb2
  rw [← sLevJ_eq] at hmem
  refine ⟨SF.dim, SF.convex, SF.lip, SF.lower, ?_, ?_, hx0d, hx0v, ?_, SF.kout_zero, hmem, SF.kout_ball,
    SF.kout_bdd, SF.padding⟩
  · show ‖cV G sS xo θ g‖ ≤ sDj k D G j
    unfold sD0 at hj0
    linarith
  · show smoothed (sLoss k G f θ g) sS (cV G sS xo θ g) ≤ f xo / sC + sGj D G j / sC / 40
    exact sLoss_comp_val hf hxo hmin H hG hκ hu hk hD hh1 hg sS_pos.le sS_le_one (HN.comp j hj)
  · have hS := sKout_spec (g := g) hf H hG hb1 (lt_of_lt_of_le (by linarith) hDS)
      (by linarith : topDS k D G ≤ 3 * sDj k D G j)
    rw [← sLevJ_eq] at hS
    exact hS.1

end Frame

end BcoDim.Oct30.Count
