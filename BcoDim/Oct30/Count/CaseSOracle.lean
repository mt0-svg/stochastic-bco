/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.CaseSOctFrame
public import BcoDim.Oct30.Count.GeomTest
public import BcoDim.Oct30.Count.BBLeader

@[expose] public section

/-!
# Lemma 7.7 of the paper, Case S: Lemma 7.6 as the oracle of an inner octave

Lemma 7.6 of the paper, at inner octave `j` (the depth `D_d = D_j`, the accuracy
`G'' = G'_j/c_ψ` of `P'_j`, the level `λ' = λ_t + 1.2 G'_0`), as one machine `sOracle` of `bbLeader`
(Count/BBLeader.lean) with the parameter `((θ, g), g')`: the top parameter, the direction `g` of the outer leader (which
fixes the squeezed coordinates and `Ψ`), and the direction `g'` of the octave. The machine plays the octave's loss
`ψ = Ψ/c_ψ` (`sLoss`); the black box `B` sees `φ' = c_φ⁻¹(Ψ(y) - λ' + α'(τ₁' - ⟪g', y⟫)₊)` at `y = M'^{-1/2} q`
(`sOracle_loss`), a read of `ψ` scaled by `r = c_ψ/c_φ` with the known terms added and a Gaussian of variance
`1 - r²`; a candidate is kept in `{|y| ≤ 2 D_d, ⟪g', y⟫ > τ₁' - τ₀'/8}` and tested by the geometric value test of
`ψ - λ'/c_ψ` between `κ₃ G''/c_ψ` and `2 κ₃ G''/c_ψ`.

`sOrc` is the machine of the direction `g'` at the parameter `(θ, g)`.

* `sOracle_good`: when `u` leads and `⟪g', v⟫ > τ₁'` at `v = cV`, a play of excess at most `4 ε` gives a kept
  candidate below the lower level of the test;
* `sOrc_bound`: on every path a returned point has `|y| ≤ 2 D_d` and lead above `τ₁ - τ₀/8`;
* `sOrc_badN`: under every noise of N3 a returned point leaves `K_out^j` with probability at most `R δ`,
  `δ = 2 (L + 1) exp(-m/2)`, whether or not `u` leads;
* `sOrc_stopN`: when `u` leads by more than `τ₁` and `⟪g', v⟫ > τ₁'` at `v = cV`, it stops with probability at
  most `4^{-R} + 2 R δ`, for a black box of mean regret at most `ε = κ₃ G''/(80 c_φ)` over its first `T` plays;
* `sOrc_threshold`: the threshold oracle `ThresholdOracleN` of `P'_j` at `v = 0`, and at `v = cV` when `u` leads;
* `sOrc_ecostN`: its bill in the octave's currency `ψ - ψ⋆`, at every direction, under every noise of N3.
-/

open MeasureTheory Real
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Oct30.Count

open Anchor

variable {D : ℕ}

/-! ### The machine -/

/-- The parameter of the inner procedures of Case S: the top parameter and the direction `g`. -/
abbrev SPar (D : ℕ) := TopParam D × Euc D

/-- `M'^{-1/2}` at `((θ, g), g')` for the depth `D_d`. -/
noncomputable def sOR (k : LGConst) (G Dd : ℝ) (p : SPar D × Euc D) (q : Euc D) : Euc D :=
  hRinv Dd (topKappa2 D) (topKappa3 D) (sA k G p.1.1 p.1.2) p.2 (sGt G p.1.1 p.1.2) q

lemma measurable_sOR (k : LGConst) (G Dd : ℝ) :
    Measurable fun p : (SPar D × Euc D) × Euc D => sOR k G Dd p.1 p.2 := by
  have h11 : Measurable fun p : (SPar D × Euc D) × Euc D => p.1.1 := measurable_fst.fst
  have h12 : Measurable fun p : (SPar D × Euc D) × Euc D => p.1.2 := measurable_fst.snd
  have hA := (measurable_sA (D := D) k G).comp h11
  have hg := (measurable_sGt (D := D) G).comp h11
  have h1 := (hA.prodMk (h12.prodMk hg)).prodMk measurable_snd
  have h := (measurable_hRinv_apply (d := D) Dd (topKappa2 D) (topKappa3 D)).comp h1
  exact h

/-- The known part of a read, in the units of `ψ`: `(-λ' + α' (τ₁' - ⟪g', y⟫)₊)/c_ψ`, `λ' = λ_t + λ₀`. -/
noncomputable def sOHk (Gpp lam0 : ℝ) (p : SPar D × Euc D) (y : Euc D) : ℝ :=
  (-(p.1.1.2.1 + lam0) + 320 * topKappa3 D * max (3 * Gpp / 80 - ⟪p.2, y⟫) 0) / sC

lemma measurable_sOHk (Gpp lam0 : ℝ) :
    Measurable fun p : (SPar D × Euc D) × Euc D => sOHk Gpp lam0 p.1 p.2 := by
  have hi : Measurable fun p : (SPar D × Euc D) × Euc D => ⟪p.1.2, p.2⟫ := measurable_fst.snd.inner measurable_snd
  have hl : Measurable fun p : (SPar D × Euc D) × Euc D => p.1.1.1.2.1 := measurable_fst.fst.fst.snd.fst
  exact ((hl.add_const lam0).neg.add (measurable_const.mul ((measurable_const.sub hi).max measurable_const))).div_const _

/-- The level of the test, `λ'/c_ψ`. -/
noncomputable def sOLam (lam0 : ℝ) (p : SPar D × Euc D) : ℝ := (p.1.1.2.1 + lam0) / sC

lemma measurable_sOLam (lam0 : ℝ) : Measurable (sOLam (D := D) lam0) :=
  (measurable_fst.fst.snd.fst.add_const lam0).div_const _

/-- The candidates kept: `|y| ≤ 2 D_d`, `⟪g', y⟫ > τ₁' - τ₀'/8`. -/
def sOLead (Dd Gpp : ℝ) (p : SPar D × Euc D) : Set (Euc D) :=
  {y | ‖y‖ ≤ 2 * Dd ∧ 3 * Gpp / 80 - Gpp / 40 / 8 < ⟪p.2, y⟫}

lemma measurableSet_sOLead (Dd Gpp : ℝ) :
    MeasurableSet {p : (SPar D × Euc D) × Euc D | p.2 ∈ sOLead Dd Gpp p.1} := by
  have hi : Measurable fun p : (SPar D × Euc D) × Euc D => ⟪p.1.2, p.2⟫ := measurable_fst.snd.inner measurable_snd
  exact (measurableSet_le measurable_snd.norm measurable_const).inter (measurableSet_lt measurable_const hi)

/-- The scale of a read, `r = c_ψ/c_φ`. -/
noncomputable def sOr : ℝ := sC / bbC f2cE

/-- The added noise, `σ = (1 - r²)^{1/2}`. -/
noncomputable def sOσ : ℝ := √(1 - sOr ^ 2)

/-- The value test of the sub-leader: `ψ - λ'/c_ψ` between `κ₃ G''/c_ψ` and `2 κ₃ G''/c_ψ`, geometric levels. -/
noncomputable def sOVP (D : ℕ) (Gpp w0 m : ℝ) (Lt : ℕ) : VTestPar :=
  geomVP (topKappa3 D * Gpp / sC) (2 * topKappa3 D * Gpp / sC) w0 m Lt

/-- **Lemma 7.6 of the paper** as a machine, from `((θ, g), g')` to a flag and a point. -/
noncomputable def sOracle (k : LGConst) (G : ℝ) (B : Machine (Euc D) Unit (Euc D)) (T : ℕ) (Dd Gpp lam0 w0 m : ℝ)
    (Lt R : ℕ) : Machine (Euc D) (SPar D × Euc D) (Bool × Euc D) :=
  bbLeader B T (measurable_sOR k G Dd) (measurable_sOHk Gpp lam0) sOr sOσ (sOVP D Gpp w0 m Lt)
    (measurable_sOLam lam0) (measurableSet_sOLead Dd Gpp) R

lemma sOracle_bound (k : LGConst) (G : ℝ) (B : Machine (Euc D) Unit (Euc D)) (T : ℕ) (Dd Gpp lam0 w0 m : ℝ)
    (Lt R : ℕ) : (sOracle k G B T Dd Gpp lam0 w0 m Lt R).bound = R * (T + (sOVP D Gpp w0 m Lt).N) :=
  bbLeader_bound B T (measurable_sOR k G Dd) (measurable_sOHk Gpp lam0) sOr sOσ (sOVP D Gpp w0 m Lt)
    (measurable_sOLam lam0) (measurableSet_sOLead Dd Gpp) R

/-! ### The numbers -/

lemma bbC_f2cE_bounds : 112.8 ≤ bbC f2cE ∧ bbC f2cE ≤ 113 := by
  obtain ⟨h1, h2⟩ := frameCE_bounds
  rw [← frameCE_eq]
  unfold bbC
  constructor <;> linarith

lemma sOr_pos : 0 < sOr := by
  have := sC_bounds
  have := bbC_f2cE_bounds
  unfold sOr
  exact div_pos (by linarith) (by linarith)

lemma sOr_le : sOr ≤ 1 / 10 := by
  have := sC_bounds
  have := bbC_f2cE_bounds
  unfold sOr
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma sOr_mix : sOr ^ 2 + sOσ ^ 2 = 1 := by
  have h0 := sOr_pos
  have h1 := sOr_le
  unfold sOσ
  rw [Real.sq_sqrt (by nlinarith)]
  ring

/-! ### The oracle at one parameter -/

lemma runOut_comap' {X ι ι' α : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace ι']
    [MeasurableSpace α] (M : Machine X ι α) {h : ι' → ι} (hh : Measurable h) (ℓ : X → ℝ) (i : ι') (ω : M.Ω)
    (z : ℕ → ℝ) : runOut (M.comap h hh) ℓ i ω z = runOut M ℓ (h i) ω z := by
  unfold runOut Machine.final
  rw [Machine.traj_comap]

section Oracle

variable {k : LGConst} {C : ℝ} {a : ℕ} {G : ℝ} {f : Euc D → ℝ} {xo : Euc D} {θ : TopParam D} {g : Euc D}

/-- The loss the black box sees is `φ'` of Lemma 7.6 of the paper for `Ψ`. -/
lemma sOracle_loss (Dd Gpp lam0 : ℝ) (g' : Euc D) :
    bbLoss (sLoss k G f θ g) (sOR k G Dd) (sOHk Gpp lam0) sOr ((θ, g), g') =
      bbPhi (sPsi k G f θ g) f2cE (θ.2.1 + lam0) (topKappa3 D) Gpp g'
        (hRinv Dd (topKappa2 D) (topKappa3 D) (sA k G θ g) g' (sGt G θ g)) := by
  have hc : sC ≠ 0 := by have := sC_bounds; linarith
  have hb : bbC f2cE ≠ 0 := by have := bbC_f2cE_bounds; linarith
  funext q
  unfold bbLoss bbPhi sOHk sLoss sOr sOR
  field_simp
  ring

lemma measurable_sLoss (hf : f ∈ LossB D) (H : FaLeaderHyp k C a G f xo θ) (hG : 0 < G) (hD : 1 ≤ D) :
    Measurable (sLoss k G f θ g) := by
  have h : LipschitzWith ⟨5 / 2 * √2 / √(D : ℝ), by positivity⟩ (sLoss k G f θ g) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, dist_eq_norm]
      exact sLoss_lip hf H hG hD x y
  exact h.continuous.measurable

/-- The loss of the black box is in `LossB D`. -/
lemma sOracle_lossB (hf : f ∈ LossB D) (hD : 1 ≤ D) {Dd : ℝ} (hDd : 0 < Dd) (Gpp lam0 : ℝ) (g' : Euc D) :
    bbLoss (sLoss k G f θ g) (sOR k G Dd) (sOHk Gpp lam0) sOr ((θ, g), g') ∈ LossB D := by
  rw [sOracle_loss, sPsi_eq_bbPsi']
  have HB := sBBHyp (k := k) (G := G) hf hD θ g hDd g'
  refine ⟨(HB.bbPhi_convex (sWs k G θ) G (θ.2.1 + lam0) Gpp).subset (Set.subset_univ _) (convex_closedBall 0 1),
    LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun q₁ q₂ => ?_)⟩
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
  exact HB.bbPhi_lip (sWs k G θ) G (θ.2.1 + lam0) Gpp q₁ q₂

variable (hf : f ∈ LossB D) (hxo : xo ∈ Metric.closedBall (0 : Euc D) 1)
  (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) (H : FaLeaderHyp k C a G f xo θ)
  (hG : 0 < G) (hD : 1 ≤ D) (HN : CaseSNum D G) (hk : k.Valid) {j : ℕ} (hj : j ≤ 11)

/-- The numbers of the sub-leader of octave `j`: `D_d = D_j`, `G'' = G'_j/c_ψ`, `λ₀ = 1.2 G'_0`. -/
noncomputable abbrev sOJ (k : LGConst) (G : ℝ) (B : Machine (Euc D) Unit (Euc D)) (T : ℕ) (j : ℕ) (w0 m : ℝ)
    (Lt R : ℕ) : Machine (Euc D) (SPar D × Euc D) (Bool × Euc D) :=
  sOracle k G B T (sDj k D G j) (sGj D G j / sC) (1.2 * sGj D G 0) w0 m Lt R

include hG hD HN hk in
lemma sDj_ge (j : ℕ) : 1.01 * topDS k D G + hingeCw (topKappa2 D) G D ≤ sDj k D G j ∧ 0 < sDj k D G j := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hk2 := HN.k2
  have hκ2 := HN.kappa2
  have hκG : topKappa2 D * G ≤ 1 := by linarith
  have hG1 : G ≤ 1 := by
    have h1 : 1 ≤ topKappa2 D := by unfold topKappa2; exact Real.one_le_rpow hD1 (by norm_num)
    nlinarith
  have hDS := (topDS_bounds hD hG hG1 k hk hκG).1
  obtain ⟨h01, -⟩ := sD0_bounds hD hG hG1 hκG hk (k := k)
  have hD00 : 0 ≤ sD0 k D G := by linarith
  have hj0 : sD0 k D G ≤ sDj k D G j := by
    have := sDj_mono k D G (Nat.zero_le j) hD00
    unfold sDj at this ⊢
    simpa using this
  unfold sD0 at hj0 h01
  constructor <;> linarith

include HN in
lemma sGpp_pos (hG : 0 < G) (j : ℕ) : 0 < sGj D G j / sC := by
  have := HN.kappa2
  have := sC_bounds
  unfold sGj
  exact div_pos (by positivity) (by linarith)

include hf hxo hmin H hG hD HN hk hj in
/-- **A good candidate**: when `u` leads by more than `τ₁` and `⟪g', v⟫ > τ₁'` at `v = cV`, every `q` of excess at
most `4 ε`, `ε = κ₃ G''/(80 c_φ)`, gives a kept candidate with `ψ - λ'/c_ψ` below the lower level of the test. -/
theorem sOracle_good (hu : 3 * G / 80 < ⟪g, topComp xo θ⟫) (hg : g ∈ topDir θ) (g' : Euc D)
    (hlead : 3 * (sGj D G j / sC) / 80 < ⟪g', cV G sS xo θ g⟫) (w0 m : ℝ) (Lt : ℕ) (q : Euc D)
    (hq : excess (bbLoss (sLoss k G f θ g) (sOR k G (sDj k D G j)) (sOHk (sGj D G j / sC) (1.2 * sGj D G 0)) sOr
      ((θ, g), g')) q ≤ 4 * (topKappa3 D * (sGj D G j / sC) / (80 * bbC f2cE))) :
    sOR k G (sDj k D G j) ((θ, g), g') (retr q) ∈ sOLead (sDj k D G j) (sGj D G j / sC) ((θ, g), g') ∧
      sLoss k G f θ g (sOR k G (sDj k D G j) ((θ, g), g') (retr q)) - sOLam (1.2 * sGj D G 0) ((θ, g), g') <
        (sOVP D (sGj D G j / sC) w0 m Lt).lo := by
  set Gpp := sGj D G j / sC with hGpp
  set Dd := sDj k D G j with hDd
  set lam := θ.2.1 + 1.2 * sGj D G 0 with hlam
  obtain ⟨hDdge, hDd0⟩ := sDj_ge hG hD HN hk (k := k) j
  have hGpp0 : 0 < Gpp := sGpp_pos HN hG j
  have hκ3 : 0 < topKappa3 D := topKappa3_pos hD
  have hc := sC_bounds
  have hcφ := bbC_f2cE_bounds
  have HB := sBBHyp (k := k) (G := G) hf hD θ g hDd0 g'
  set Φ := bbLoss (sLoss k G f θ g) (sOR k G Dd) (sOHk Gpp (1.2 * sGj D G 0)) sOr ((θ, g), g') with hΦ
  have hΦB : Φ ∈ LossB D := sOracle_lossB hf hD hDd0 Gpp (1.2 * sGj D G 0) g'
  have hΦe : Φ = bbPhi (sPsi k G f θ g) f2cE lam (topKappa3 D) Gpp g'
      (hRinv Dd (topKappa2 D) (topKappa3 D) (sA k G θ g) g' (sGt G θ g)) := sOracle_loss Dd Gpp _ g'
  -- the levels
  have hl1 := fxo_add_le_lam hf hxo hmin H
  have hl2 := lam_sub_fxo_le H
  have hz := HN.lam_zero
  have hcmp := HN.lam_comp
  have hband := HN.lam_band j hj
  have hh1 := topH1_nonneg (D := D) hG
  -- the comparator
  obtain ⟨q₀, hq₀, hneg⟩ := sBB_neg hf hxo hmin H hG HN.kappa hk hD HN.h1 hu hg sS_pos.le sS_le_one hDdge hGpp0
    (lam := lam) (by linarith) (by linarith) hlead (HN.k3 j hj) HN.k2
  have hmin0 : minB Φ ≤ 0 := by
    have h := LossB.minB_le hΦB (x := q₀) (by rw [Metric.mem_closedBall, dist_zero_right]; exact hq₀)
    have hq0 : Φ q₀ < 0 := by rw [hΦe]; exact hneg
    linarith
  -- the accepted value
  have hq' : bbC f2cE * bbPhi (sPsi k G f θ g) f2cE lam (topKappa3 D) Gpp g'
      (hRinv Dd (topKappa2 D) (topKappa3 D) (sA k G θ g) g' (sGt G θ g)) (retr q) ≤ topKappa3 D * Gpp / 20 := by
    have h := hq
    unfold excess at h
    rw [← hΦe]
    have hcp : 0 < bbC f2cE := by linarith
    have h80 : 4 * (topKappa3 D * Gpp / (80 * bbC f2cE)) * bbC f2cE = topKappa3 D * Gpp / 20 := by
      field_simp
      ring
    nlinarith
  have hlow : ∀ y, f xo ≤ sPsi k G f θ g y := fun y => fxo_le_sPsi hf hxo hmin H y
  have hlamb : lam ≤ f xo + topKappa3 D * Gpp / 20 := by rw [hlam]; linarith
  rw [sPsi_eq_bbPsi'] at hq' hlow
  obtain ⟨hlead', hval⟩ := HB.bbPhi_accept _ hlow hlamb hq'
  rw [← sPsi_eq_bbPsi'] at hval
  set y := hRinv Dd (topKappa2 D) (topKappa3 D) (sA k G θ g) g' (sGt G θ g) (retr q) with hy
  have hyR : sOR k G Dd ((θ, g), g') (retr q) = y := rfl
  rw [hyR]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have h1 := HB.norm_Rinv_le (retr q)
    have h2 := norm_retr_le q
    have h3 : 2 * Dd * ‖retr q‖ ≤ 2 * Dd * 1 := by gcongr
    linarith
  · show 3 * Gpp / 80 - Gpp / 40 / 8 < ⟪g', y⟫
    linarith
  · show sLoss k G f θ g y - (θ.2.1 + 1.2 * sGj D G 0) / sC < topKappa3 D * Gpp / sC
    unfold sLoss
    rw [← sub_div, div_lt_div_iff_of_pos_right (by linarith)]
    have : 0 < topKappa3 D * Gpp := by positivity
    linarith

include hG hD HN hk in
/-- A kept candidate below the upper level of the test is in the far body `K_out^j`. -/
lemma sOLead_kout (g' : Euc D) (w0 m : ℝ) (Lt : ℕ) {y : Euc D}
    (hy : y ∈ sOLead (sDj k D G j) (sGj D G j / sC) ((θ, g), g'))
    (hv : sLoss k G f θ g y - sOLam (1.2 * sGj D G 0) ((θ, g), g') < (sOVP D (sGj D G j / sC) w0 m Lt).hi) :
    y ∈ sKoutJ k G f θ g j := by
  obtain ⟨-, hDd0⟩ := sDj_ge hG hD HN hk (k := k) j
  have hc := sC_bounds
  have hy1 : ‖y‖ ≤ 2 * sDj k D G j := hy.1
  have hv' : sPsi k G f θ g y / sC - (θ.2.1 + 1.2 * sGj D G 0) / sC <
      2 * topKappa3 D * (sGj D G j / sC) / sC := hv
  rw [← sub_div, div_lt_div_iff_of_pos_right (by linarith)] at hv'
  show ‖y‖ ≤ 3 * sDj k D G j ∧ sPsi k G f θ g y ≤ sLevJ D G θ j
  unfold sLevJ
  constructor <;> linarith

end Oracle

/-! ### The threshold oracle of an inner octave -/

/-- The oracle of inner octave `j` at the parameter `(θ, g)` of the outer leader, a machine of the direction `g'`. -/
noncomputable def sOrc (k : LGConst) (G : ℝ) (B : Machine (Euc D) Unit (Euc D)) (T j : ℕ) (w0 m : ℝ) (Lt R : ℕ)
    (θ : TopParam D) (g : Euc D) : Machine (Euc D) (Euc D) (Bool × Euc D) :=
  (sOJ k G B T j w0 m Lt R).comap (fun g' => ((θ, g), g')) (measurable_const.prodMk measurable_id)

lemma runOut_sOrc (k : LGConst) (G : ℝ) (B : Machine (Euc D) Unit (Euc D)) (T j : ℕ) (w0 m : ℝ) (Lt R : ℕ)
    (θ : TopParam D) (g : Euc D) (ℓ : Euc D → ℝ) (g' : Euc D) (ω : (sOrc k G B T j w0 m Lt R θ g).Ω)
    (z : ℕ → ℝ) :
    runOut (sOrc k G B T j w0 m Lt R θ g) ℓ g' ω z = runOut (sOJ k G B T j w0 m Lt R) ℓ ((θ, g), g') ω z :=
  runOut_comap' (sOJ k G B T j w0 m Lt R) (measurable_const.prodMk measurable_id) ℓ g' ω z

/-- `4^{-R} + 3 R δ ≤ δ_L` in `ℝ≥0∞` from its real form, for `δ ≤ 2 e`. -/
lemma sFail_combo (R : ℕ) {e δL : ℝ} (he : 0 ≤ e) (h : (1 / 4 : ℝ) ^ R + 6 * R * e ≤ δL) {δ : ℝ≥0∞}
    (hδ : δ ≤ 2 * ENNReal.ofReal e) : (R : ℝ≥0∞) * δ + ((1 / 4) ^ R + 2 * R * δ) ≤ ENNReal.ofReal δL := by
  have h1 : (R : ℝ≥0∞) * δ + ((1 / 4) ^ R + 2 * R * δ) ≤
      (R : ℝ≥0∞) * (2 * ENNReal.ofReal e) + ((1 / 4) ^ R + 2 * R * (2 * ENNReal.ofReal e)) := by
    gcongr
  have h2 : (R : ℝ≥0∞) * (2 * ENNReal.ofReal e) + ((1 / 4) ^ R + 2 * R * (2 * ENNReal.ofReal e)) =
      ENNReal.ofReal ((1 / 4 : ℝ) ^ R + 6 * R * e) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast,
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    ring
  rw [h2] at h1
  exact h1.trans (ENNReal.ofReal_le_ofReal h)

/-- The bad event of the geometric test, `2 (L + 1) e^{-m/2} = 2 ((L + 1) e^{-m/2})`. -/
lemma sDelta_eq (m : ℝ) (Lt : ℕ) :
    2 * ((Lt : ℝ≥0∞) + 1) * ENNReal.ofReal (exp (-m / 2)) = 2 * ENNReal.ofReal ((Lt + 1) * exp (-m / 2)) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_natCast,
    ENNReal.ofReal_one, mul_assoc]

/-- The gap `λ' - f(x°)` of the level of the sub-leaders, `λ' = λ_t + 1.2 G'_0`. -/
noncomputable def sOGap (D : ℕ) (G : ℝ) (θ : TopParam D) (fs : ℝ) : ℝ := θ.2.1 + 1.2 * sGj D G 0 - fs

/-- The cap of the bill of a kept candidate, `16.4 κ₂ G/c_ψ + (5/2) 2^{1/2} D^{-1/2}·2 D_d`. -/
noncomputable def sOBmax (D : ℕ) (G Dd : ℝ) : ℝ := 16.4 * topKappa2 D * G / sC + 5 / 2 * √2 / √(D : ℝ) * (2 * Dd)

/-- The bill of one geometric test of the sub-leader, uniform in the point read (`geomVP_bill_le` at
`lo = κ₃ G''/c_ψ`, the gap `c` and the cap `b_max`, with `δ = 2 (L + 1) e^{-m/2}`). -/
noncomputable def sOCt (D : ℕ) (Gpp w0 m : ℝ) (Lt : ℕ) (c bmax : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((m / w0 ^ 2 + 1) * max bmax 0 + 4 / 3 * m * (topKappa3 D * Gpp / sC + c) * ((2 : ℝ) ^ Lt) ^ 2 /
      w0 ^ 2 + 8 * m * 2 ^ Lt / w0 + Lt * (topKappa3 D * Gpp / sC + c) + 4 * w0) +
    ENNReal.ofReal (m * ((2 : ℝ) ^ (Lt + 1)) ^ 2 / (3 * w0 ^ 2) + (Lt + 1)) * ENNReal.ofReal (max bmax 0) *
      (2 * (Lt + 1) * ENNReal.ofReal (exp (-m / 2)))

section Threshold

variable {k : LGConst} {C : ℝ} {a : ℕ} {G : ℝ} {f : Euc D → ℝ} {xo : Euc D} {θ : TopParam D} {g : Euc D}
  (hf : f ∈ LossB D) (hxo : xo ∈ Metric.closedBall (0 : Euc D) 1)
  (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) (H : FaLeaderHyp k C a G f xo θ)
  (hG : 0 < G) (hD : 1 ≤ D) (HN : CaseSNum D G) (hk : k.Valid) {j : ℕ} (hj : j ≤ 11)
  (B : Machine (Euc D) Unit (Euc D)) (T : ℕ) {w0 m : ℝ} (Lt R : ℕ)

/-- **The paths**: a returned point has `|y| ≤ 2 D_j` and lead above `τ₁ - τ₀/8` of `P'_j`. -/
theorem sOrc_bound (g' : Euc D) (ω : (sOrc k G B T j w0 m Lt R θ g).Ω) (z : ℕ → ℝ)
    (h : (runOut (sOrc k G B T j w0 m Lt R θ g) (sLoss k G f θ g) g' ω z).1 = true) :
    ‖(runOut (sOrc k G B T j w0 m Lt R θ g) (sLoss k G f θ g) g' ω z).2‖ ≤ 2 * (sP k C a D G j).D ∧
      (sP k C a D G j).τ1 - (sP k C a D G j).τ0 / 8 <
        ⟪g', (runOut (sOrc k G B T j w0 m Lt R θ g) (sLoss k G f θ g) g' ω z).2⟫ := by
  rw [runOut_sOrc] at h ⊢
  have hl := bbLeader_returned B T (measurable_sOR k G (sDj k D G j))
    (measurable_sOHk (sGj D G j / sC) (1.2 * sGj D G 0)) sOr sOσ (sOVP D (sGj D G j / sC) w0 m Lt)
    (measurable_sOLam (1.2 * sGj D G 0)) (measurableSet_sOLead (sDj k D G j) (sGj D G j / sC)) R ((θ, g), g') ω z h
  exact ⟨hl.1, hl.2⟩

include hf H hG hD HN hk in
/-- **The bad answers**: under every noise of N3 a returned point leaves `K_out^j` with probability at most `R δ`,
`δ = 2 (L + 1) e^{-m/2}`, whether or not `u` leads. -/
theorem sOrc_badN (hw0 : 0 < w0) (hm : 0 < m) (hwL : 2 * (w0 / 2 ^ Lt) ≤ topKappa3 D * (sGj D G j / sC) / sC)
    (g' : Euc D) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (sOrc k G B T j w0 m Lt R θ g).olawN N (sLoss k G f θ g) g' {o | o.1 = true ∧ o.2 ∉ sKoutJ k G f θ g j} ≤
      R * (2 * (Lt + 1) * ENNReal.ofReal (exp (-m / 2))) := by
  set VP := sOVP D (sGj D G j / sC) w0 m Lt with hVP
  set lead := sOLead (sDj k D G j) (sGj D G j / sC) (D := D) with hlead
  set lam := sOLam (D := D) (1.2 * sGj D G 0) with hlam
  have hL : VP.lo ≤ VP.hi - 2 * VP.w VP.L := by
    refine geomVP_hL ?_
    have e : 2 * topKappa3 D * (sGj D G j / sC) / sC - topKappa3 D * (sGj D G j / sC) / sC =
        topKappa3 D * (sGj D G j / sC) / sC := by ring
    rw [e]
    exact hwL
  have hsub : {o : Bool × Euc D | o.1 = true ∧ o.2 ∉ sKoutJ k G f θ g j} ⊆
      accIn ({y : Euc D | VP.hi ≤ sLoss k G f θ g y - lam ((θ, g), g')} ∪ (lead ((θ, g), g'))ᶜ) := by
    rintro o ⟨ho1, ho2⟩
    refine ⟨ho1, ?_⟩
    by_cases hl : o.2 ∈ lead ((θ, g), g')
    · left
      by_contra hc
      exact ho2 (sOLead_kout hG hD HN hk g' w0 m Lt hl (lt_of_not_ge hc))
    · right
      exact hl
  unfold sOrc
  rw [Machine.olawN_comap]
  refine (measure_mono hsub).trans ?_
  exact bbLeader_badInN B T (measurable_sOR k G (sDj k D G j))
    (measurable_sOHk (sGj D G j / sC) (1.2 * sGj D G 0)) sOr sOσ VP
    (measurable_sOLam (1.2 * sGj D G 0)) (measurableSet_sOLead (sDj k D G j) (sGj D G j / sC))
    (measurable_sLoss hf H hG hD) (fun i _ => geomVP_n_ne hm hw0 i) hL
    (fun N' hN' => geomVP_not_good_le hm hw0 hN') R ((θ, g), g') hN

include hf hxo hmin H hG hD HN hk hj in
/-- **The stops**: when `u` leads by more than `τ₁` and `⟪g', v⟫ > τ₁'` at `v = cV`, for a black box of mean regret
at most `ε = κ₃ G''/(80 c_φ)` over its first `T` plays on every loss of `LossB` under every noise of N3, the oracle
stops with probability at most `4^{-R} + 2 R δ`. -/
theorem sOrc_stopN (hu : 3 * G / 80 < ⟪g, topComp xo θ⟫) (hg : g ∈ topDir θ) (hT : 1 ≤ T)
    (hB : ∀ Φ ∈ LossB D, ∀ N ∈ noiseN3, B.elvalN N (physOracle Φ) (physBill Φ) T () ≤
      ENNReal.ofReal (topKappa3 D * (sGj D G j / sC) / (80 * bbC f2cE) * T))
    (hw0 : 0 < w0) (hm : 0 < m) (hwL : 2 * (w0 / 2 ^ Lt) ≤ topKappa3 D * (sGj D G j / sC) / sC) (g' : Euc D)
    (hlead : 3 * (sGj D G j / sC) / 80 < ⟪g', cV G sS xo θ g⟫) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (sOrc k G B T j w0 m Lt R θ g).olawN N (sLoss k G f θ g) g' {o | o.1 = false} ≤
      (1 / 4) ^ R + 2 * R * (2 * (Lt + 1) * ENNReal.ofReal (exp (-m / 2))) := by
  set VP := sOVP D (sGj D G j / sC) w0 m Lt with hVP
  have hL : VP.lo ≤ VP.hi - 2 * VP.w VP.L := by
    refine geomVP_hL ?_
    have e : 2 * topKappa3 D * (sGj D G j / sC) / sC - topKappa3 D * (sGj D G j / sC) / sC =
        topKappa3 D * (sGj D G j / sC) / sC := by ring
    rw [e]
    exact hwL
  obtain ⟨-, hDd0⟩ := sDj_ge hG hD HN hk (k := k) j
  have hΦ := sOracle_lossB (k := k) (G := G) (θ := θ) (g := g) hf hD hDd0 (sGj D G j / sC) (1.2 * sGj D G 0) g'
  have hε : 0 < topKappa3 D * (sGj D G j / sC) / (80 * bbC f2cE) := by
    have := topKappa3_pos hD
    have := sGpp_pos HN hG j
    have := bbC_f2cE_bounds
    exact div_pos (by positivity) (by linarith)
  unfold sOrc
  rw [Machine.olawN_comap]
  exact bbLeader_stopN B T (measurable_sOR k G (sDj k D G j))
    (measurable_sOHk (sGj D G j / sC) (1.2 * sGj D G 0)) sOr sOσ VP
    (measurable_sOLam (1.2 * sGj D G 0)) (measurableSet_sOLead (sDj k D G j) (sGj D G j / sC))
    (measurable_sLoss hf H hG hD) (fun i _ => geomVP_n_ne hm hw0 i) hL sOr_mix.le hT hε
    (fun N' hN' => geomVP_not_good_le hm hw0 hN') R ((θ, g), g') hΦ (fun N' hN' => hB _ hΦ N' hN')
    (fun q hq => sOracle_good hf hxo hmin H hG hD HN hk hj hu hg g' hlead w0 m Lt q hq) hN

include hf hxo hmin H hG hD HN hk hj in
/-- **Lemma 7.6 of the paper as the threshold oracle of inner octave `j`** under the noise class of Lemma 2.1
of the paper (`ThresholdOracleN`, `c_p = 2`), at the comparator `v = 0`, and at `v = cV` when `u` leads by
more than `τ₁`. -/
theorem sOrc_threshold (hT : 1 ≤ T)
    (hB : ∀ Φ ∈ LossB D, ∀ N ∈ noiseN3, B.elvalN N (physOracle Φ) (physBill Φ) T () ≤
      ENNReal.ofReal (topKappa3 D * (sGj D G j / sC) / (80 * bbC f2cE) * T))
    (hw0 : 0 < w0) (hm : 0 < m) (hwL : 2 * (w0 / 2 ^ Lt) ≤ topKappa3 D * (sGj D G j / sC) / sC) {δL : ℝ}
    (hδL : (1 / 4 : ℝ) ^ R + 6 * R * ((Lt + 1) * exp (-m / 2)) ≤ δL) (Dir : Set (Euc D)) {v : Euc D}
    (hv : v = 0 ∨ (v = cV G sS xo θ g ∧ 3 * G / 80 < ⟪g, topComp xo θ⟫ ∧ g ∈ topDir θ)) :
    ThresholdOracleN (sP k C a D G j) 2 δL (sLoss k G f θ g) v (sKoutJ k G f θ g j) Dir
      (sOrc k G B T j w0 m Lt R θ g) := by
  refine ⟨fun g' ω z h => sOrc_bound B T Lt R g' ω z h, fun N hN g' _ => ?_⟩
  set O := sOrc k G B T j w0 m Lt R θ g with hO
  set ψ := sLoss k G f θ g with hψ
  set Kout := sKoutJ k G f θ g j with hKout
  set δ := 2 * ((Lt : ℝ≥0∞) + 1) * ENNReal.ofReal (exp (-m / 2)) with hδ
  have he : 0 ≤ ((Lt : ℝ) + 1) * exp (-m / 2) := by positivity
  have hδe : δ ≤ 2 * ENNReal.ofReal ((Lt + 1) * exp (-m / 2)) := (sDelta_eq m Lt).le
  have hbad : O.olawN N ψ g' {o | o.1 = true ∧ o.2 ∉ Kout} ≤ R * δ :=
    sOrc_badN hf H hG hD HN hk B T Lt R hw0 hm hwL g' hN
  have hτ : (sP k C a D G j).τ1 = 3 * (sGj D G j / sC) / 80 := rfl
  by_cases hlead : ⟪g', v⟫ ≤ (sP k C a D G j).τ1
  · have hsub : {o | ¬ OracleGood (sP k C a D G j) v Kout g' o} ⊆ {o | o.1 = true ∧ o.2 ∉ Kout} := by
      intro o ho
      rcases Bool.eq_false_or_eq_true o.1 with h1 | h1
      · exact ⟨h1, fun h2 => ho ⟨fun _ => h2, fun h3 => absurd (h1.symm.trans h3) (by decide)⟩⟩
      · exact absurd ⟨fun h2 => absurd (h1.symm.trans h2) (by decide), fun _ => hlead⟩ ho
    refine (measure_mono hsub).trans (hbad.trans ?_)
    exact le_self_add.trans (sFail_combo R he hδL hδe)
  · have hlt : 3 * (sGj D G j / sC) / 80 < ⟪g', v⟫ := by rw [← hτ]; exact lt_of_not_ge hlead
    have hv' : v = cV G sS xo θ g ∧ 3 * G / 80 < ⟪g, topComp xo θ⟫ ∧ g ∈ topDir θ := by
      rcases hv with h0 | h0
      · exfalso
        rw [h0, inner_zero_right] at hlt
        have := sGpp_pos HN hG j
        linarith
      · exact h0
    obtain ⟨rfl, hu, hg⟩ := hv'
    have hsub : {o | ¬ OracleGood (sP k C a D G j) (cV G sS xo θ g) Kout g' o} ⊆
        {o | o.1 = true ∧ o.2 ∉ Kout} ∪ {o : Bool × Euc D | o.1 = false} := by
      intro o ho
      rcases Bool.eq_false_or_eq_true o.1 with h1 | h1
      · left
        exact ⟨h1, fun h2 => ho ⟨fun _ => h2, fun h3 => absurd (h1.symm.trans h3) (by decide)⟩⟩
      · right
        exact h1
    have hstop := sOrc_stopN hf hxo hmin H hG hD HN hk hj B T Lt R hu hg hT hB hw0 hm hwL g' hlt hN
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add hbad hstop).trans ?_
    exact sFail_combo R he hδL hδe

include hf hxo hmin H hG hD HN hk in
/-- **The bill** of the oracle of inner octave `j` in the octave's currency `ψ - ψ⋆`, at every direction `g'` and
under every noise of N3: at most `R` times the bill `(c_φ/c_ψ) ε T + T (12 κ₃ G'' + λ' - f(x°))/c_ψ` of the first `T`
plays of a black box of mean regret at most `ε` (Lemma 7.6 of the paper) plus the bill `sOCt` of one geometric test,
uniform in the point read (`geomVP_bill_le`). -/
theorem sOrc_ecostN {ε : ℝ}
    (hB : ∀ Φ ∈ LossB D, ∀ N ∈ noiseN3, B.elvalN N (physOracle Φ) (physBill Φ) T () ≤ ENNReal.ofReal (ε * T))
    (hw0 : 0 < w0) (hm : 0 < m) (g' : Euc D) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (sOrc k G B T j w0 m Lt R θ g).ecostN N (sLoss k G f θ g) (octBill (sLoss k G f θ g) (f xo / sC)) g' ≤
      R * (ENNReal.ofReal (bbC f2cE / sC * (ε * T)) +
        T * ENNReal.ofReal ((12 * topKappa3 D * (sGj D G j / sC) + sOGap D G θ (f xo)) / sC) +
        sOCt D (sGj D G j / sC) w0 m Lt (sOGap D G θ (f xo) / sC) (sOBmax D G (sDj k D G j))) := by
  set Gpp := sGj D G j / sC with hGpp
  set Dd := sDj k D G j with hDd
  set ψ := sLoss k G f θ g with hψ
  set VP := sOVP D Gpp w0 m Lt with hVP
  set c0 := (12 * topKappa3 D * Gpp + sOGap D G θ (f xo)) / sC with hc0
  have hgap : sOGap D G θ (f xo) = θ.2.1 + 1.2 * sGj D G 0 - f xo := rfl
  obtain ⟨-, hDd0⟩ := sDj_ge hG hD HN hk (k := k) j
  have hGpp0 : 0 < Gpp := sGpp_pos HN hG j
  have hκ3 : 0 < topKappa3 D := topKappa3_pos hD
  have hc := sC_bounds
  have hcφ := bbC_f2cE_bounds
  have hl1 := fxo_add_le_lam hf hxo hmin H
  have hh1 := topH1_nonneg (D := D) hG
  have hz := HN.lam_zero
  have hκ2 := HN.kappa2
  have hℓ : Measurable ψ := measurable_sLoss hf H hG hD
  have hb : Measurable (octBill ψ (f xo / sC)) := ENNReal.measurable_ofReal.comp (hℓ.sub_const _)
  have HB := sBBHyp (k := k) (G := G) hf hD θ g hDd0 g'
  have hΦB := sOracle_lossB (k := k) (G := G) (θ := θ) (g := g) hf hD hDd0 Gpp (1.2 * sGj D G 0) g'
  set Φ := bbLoss ψ (sOR k G Dd) (sOHk Gpp (1.2 * sGj D G 0)) sOr ((θ, g), g') with hΦ
  have hΦe : Φ = bbPhi (sPsi k G f θ g) f2cE (θ.2.1 + 1.2 * sGj D G 0) (topKappa3 D) Gpp g'
      (hRinv Dd (topKappa2 D) (topKappa3 D) (sA k G θ g) g' (sGt G θ g)) := sOracle_loss Dd Gpp _ g'
  have hΨ0' : sPsi k G f θ g 0 ≤ f xo + 16.4 * topKappa2 D * G := by
    have := hingeSq_zero (sF_hingeHyp hf H hG) D (sDir θ g)
    unfold sPsi
    linarith
  have hΨ0 : bbPsi (sE2 k G f θ) f2cE (sWs k G θ) (sA k G θ g) (topKappa2 D) G (sGt G θ g) 0 <
      θ.2.1 + 1.2 * sGj D G 0 := by
    rw [← sPsi_eq_bbPsi']
    linarith
  -- the bill of a play of the black box
  have hplay : ∀ q, octBill ψ (f xo / sC) (sOR k G Dd ((θ, g), g') (retr q)) ≤
      ENNReal.ofReal (bbC f2cE / sC) * physBill Φ q + ENNReal.ofReal c0 := by
    intro q
    have h1 := HB.bbPsi_sub_le (sWs k G θ) (fs := f xo) hGpp0.le hΨ0 (retr q)
    rw [← sPsi_eq_bbPsi', ← hΦe] at h1
    have h0 : minB Φ ≤ Φ 0 := LossB.minB_le hΦB (by rw [Metric.mem_closedBall, dist_self]; norm_num)
    have hle : ψ (sOR k G Dd ((θ, g), g') (retr q)) - f xo / sC ≤ bbC f2cE / sC * (Φ (retr q) - minB Φ) + c0 := by
      have e1 : ψ (sOR k G Dd ((θ, g), g') (retr q)) - f xo / sC =
          (sPsi k G f θ g (hRinv Dd (topKappa2 D) (topKappa3 D) (sA k G θ g) g' (sGt G θ g) (retr q)) - f xo) /
            sC := by
        rw [hψ]
        unfold sLoss sOR
        ring
      have e2 : bbC f2cE / sC * (Φ (retr q) - minB Φ) + c0 =
          (bbC f2cE * (Φ (retr q) - minB Φ) + 12 * topKappa3 D * Gpp + sOGap D G θ (f xo)) / sC := by
        rw [hc0]
        ring
      rw [e1, e2]
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      have : bbC f2cE * (Φ (retr q) - Φ 0) ≤ bbC f2cE * (Φ (retr q) - minB Φ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      rw [hgap]
      linarith
    unfold octBill physBill excess
    calc ENNReal.ofReal (ψ (sOR k G Dd ((θ, g), g') (retr q)) - f xo / sC)
        ≤ ENNReal.ofReal (bbC f2cE / sC * (Φ (retr q) - minB Φ) + c0) := ENNReal.ofReal_le_ofReal hle
      _ ≤ ENNReal.ofReal (bbC f2cE / sC * (Φ (retr q) - minB Φ)) + ENNReal.ofReal c0 := ENNReal.ofReal_add_le
      _ = ENNReal.ofReal (bbC f2cE / sC) * ENNReal.ofReal (Φ (retr q) - minB Φ) + ENNReal.ofReal c0 := by
        rw [ENNReal.ofReal_mul (div_nonneg (by linarith) (by linarith))]
  have hBA : ∀ N ∈ noiseN3, B.elvalN N (physOracle Φ)
      (fun q => octBill ψ (f xo / sC) (sOR k G Dd ((θ, g), g') (retr q))) T () ≤
        ENNReal.ofReal (bbC f2cE / sC * (ε * T)) + T * ENNReal.ofReal c0 := by
    intro N' hN'
    refine (elvalN_le_of_bill_le B ENNReal.ofReal_ne_top hplay N' T ()).trans ?_
    gcongr ?_ + _
    by_cases hεT : 0 ≤ ε * T
    · rw [ENNReal.ofReal_mul (div_nonneg (by linarith) (by linarith))]
      exact mul_le_mul_of_nonneg_left (hB Φ hΦB N' hN') zero_le
    · have h0 : ENNReal.ofReal (ε * T) = 0 := ENNReal.ofReal_of_nonpos (le_of_not_ge hεT)
      have h1 := hB Φ hΦB N' hN'
      rw [h0, nonpos_iff_eq_zero] at h1
      rw [h1, mul_zero]
      exact zero_le
  -- the bill of a test
  have hCt : ∀ y ∈ sOLead Dd Gpp ((θ, g), g'), ∑ i ∈ Finset.range (VP.L + 1), (VP.n i : ℝ≥0∞) *
        (if VP.Band i (ψ y - sOLam (1.2 * sGj D G 0) ((θ, g), g')) then octBill ψ (f xo / sC) y else 0) +
      VP.N * octBill ψ (f xo / sC) y * (2 * (Lt + 1) * ENNReal.ofReal (exp (-m / 2))) ≤
        sOCt D Gpp w0 m Lt (sOGap D G θ (f xo) / sC) (sOBmax D G Dd) := by
    intro y hy
    have hy1 : ‖y‖ ≤ 2 * Dd := hy.1
    have hlip := sLoss_lip hf H hG hD (g := g) y 0
    rw [sub_zero] at hlip
    have hψ0 : ψ 0 ≤ (f xo + 16.4 * topKappa2 D * G) / sC := by
      rw [hψ]
      unfold sLoss
      exact div_le_div_of_nonneg_right hΨ0' (by linarith)
    have hL0 : 0 ≤ 5 / 2 * √2 / √(D : ℝ) := by positivity
    have hxb : ψ y - f xo / sC ≤ sOBmax D G Dd := by
      have h2 : 5 / 2 * √2 / √(D : ℝ) * ‖y‖ ≤ 5 / 2 * √2 / √(D : ℝ) * (2 * Dd) :=
        mul_le_mul_of_nonneg_left hy1 hL0
      have h3 : (f xo + 16.4 * topKappa2 D * G) / sC = f xo / sC + 16.4 * topKappa2 D * G / sC := by ring
      have h4 := (abs_le.1 hlip).2
      unfold sOBmax
      linarith
    have hxv : ψ y - f xo / sC ≤ ψ y - sOLam (1.2 * sGj D G 0) ((θ, g), g') + sOGap D G θ (f xo) / sC := by
      unfold sOLam
      rw [hgap]
      ring_nf
      exact le_rfl
    have hc0' : 0 ≤ topKappa3 D * Gpp / sC + sOGap D G θ (f xo) / sC := by
      rw [hgap]
      have : 0 ≤ θ.2.1 + 1.2 * sGj D G 0 - f xo := by nlinarith
      have : 0 ≤ topKappa3 D * Gpp / sC := div_nonneg (by positivity) (by linarith)
      have : 0 ≤ (θ.2.1 + 1.2 * sGj D G 0 - f xo) / sC := div_nonneg (by assumption) (by linarith)
      linarith
    exact geomVP_bill_le hm.le hw0 hxv hxb hc0' _
  unfold sOrc
  rw [Machine.ecostN_comap]
  exact bbLeader_ecostN B T (measurable_sOR k G Dd) (measurable_sOHk Gpp (1.2 * sGj D G 0)) sOr sOσ VP
    (measurable_sOLam (1.2 * sGj D G 0)) (measurableSet_sOLead Dd Gpp) hℓ hb (fun i _ => geomVP_n_ne hm hw0 i)
    sOr_mix.le (fun N' hN' => geomVP_not_good_le hm hw0 hN') R ((θ, g), g') hBA hCt hN

end Threshold

end BcoDim.Oct30.Count
