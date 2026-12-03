/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.LeaderN
public import BcoDim.Oct30.Count.TopHyp
public import BcoDim.Oct30.Interfaces.Count.FaLeader
public import BcoDim.Oct30.Count.BBLeader
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

@[expose] public section

/-!
# Lemma 7.7 of the paper, Case N: the black-box leader at fixed numbers

Case N of Lemma 7.7 of the paper is Lemma 7.2 of the paper at the
top octave. This file builds its machine `nOracle` from a black box `B`, a horizon `T`, a number `n₀` of reads of the
value test and a number `R` of repetitions, and proves, at every parameter `θ` of the events `FaLeaderHyp` and under
explicit conditions on the numbers:

* the threshold oracle (F5) with `c_p = 2` on every set of directions;
* at every direction, the bill is at most `R (15 ε T + 13 κ₂ G T + 28 n₀)` when `B` has mean regret
  at most `ε = κ₂ G/1200` over its first `T` plays on every loss of `LossB D`;
* `nOracle_thresholdN`, `nOracle_ecostN`: the same under every noise of the class N3 (`ThresholdOracleN`), when `B`
  has that mean regret under every noise of the class.

The parameter of the machine is `(θ, g)`: the first frame `(m₁, A₁, S₁)`, the level `λ_t`, the second frame, and the
direction `g`. The leader runs `B` on `φ(q) = (e(m₁ + A₁ y) - λ_t + α (τ₁ - ⟪g, y⟫)₊)/15` at `y = M^{-1/2} q`,
`M = 3/D_d² I + A₁ᵀA₁/27 + α² g gᵀ`, `D_d = 3 D₁`, `α = 320 κ₂` (Count/LeaderN.lean), keeps a candidate
`y = M^{-1/2} q̄` in `lead = {‖y‖ ≤ 2 D₁, ‖A₁ y‖ ≤ √27, ⟪g, y⟫ > τ₁ - τ₀/8}` (every candidate satisfies the first two
on every path), and tests `e(m₁ + A₁ y) - λ_t` between `κ₂ G` and `2 κ₂ G` by one level of `n₀` reads. The bound
`‖A₁ y‖ ≤ √27` on `lead` bounds the bill of a test read by `14` without a bound on the depth `D₁`.
-/

open MeasureTheory Real
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Oct30.Count

open Anchor

variable {D : ℕ}

/-! ### The machine -/

/-- The parameter of the leader of Case N: that of the top octave and the direction. -/
abbrev NPar (D : ℕ) := TopParam D × Euc D

/-- `M^{-1/2}` at the parameter `(θ, g)`, for the metric of `A₁` and `g`. -/
noncomputable def nR (Dd α : ℝ) (p : NPar D) (q : Euc D) : Euc D := nRinv Dd α p.1.1.2.1 p.2 q

lemma measurable_nR (Dd α : ℝ) : Measurable fun p : NPar D × Euc D => nR Dd α p.1 p.2 := by
  have h1 : Measurable fun p : NPar D × Euc D => ((p.1.1.1.2.1, p.1.2), p.2) :=
    (measurable_fst.fst.fst.snd.fst.prodMk measurable_fst.snd).prodMk measurable_snd
  have h := (measurable_nRinv_apply (d := D) Dd α).comp h1
  exact h

/-- The known part of the read: `-λ_t + α (τ₁ - ⟪g, y⟫)₊`. -/
noncomputable def nHk (α τ1 : ℝ) (p : NPar D) (y : Euc D) : ℝ := -p.1.2.1 + α * max (τ1 - ⟪p.2, y⟫) 0

lemma measurable_nHk (α τ1 : ℝ) : Measurable fun p : NPar D × Euc D => nHk α τ1 p.1 p.2 := by
  have hi : Measurable fun p : NPar D × Euc D => ⟪p.1.2, p.2⟫ := measurable_fst.snd.inner measurable_snd
  have hl : Measurable fun p : NPar D × Euc D => p.1.1.2.1 := measurable_fst.fst.snd.fst
  have hm : Measurable fun p : NPar D × Euc D => α * max (τ1 - ⟪p.1.2, p.2⟫) 0 :=
    measurable_const.mul ((measurable_const.sub hi).max measurable_const)
  exact hl.neg.add hm

/-- The level `λ_t`. -/
def nLam (p : NPar D) : ℝ := p.1.2.1

lemma measurable_nLam : Measurable (nLam (D := D)) := measurable_fst.snd.fst

/-- The candidates kept: `|y| ≤ 2 D₁`, `|A₁ y| ≤ √27`, `⟪g, y⟫ > τ₁ - τ₀/8`. -/
def nLead (D1 τ0 τ1 : ℝ) (p : NPar D) : Set (Euc D) :=
  {z | ‖z‖ ≤ 2 * D1 ∧ ‖p.1.1.2.1 z‖ ≤ √27 ∧ τ1 - τ0 / 8 < ⟪p.2, z⟫}

lemma measurableSet_nLead (D1 τ0 τ1 : ℝ) :
    MeasurableSet {p : NPar D × Euc D | p.2 ∈ nLead D1 τ0 τ1 p.1} := by
  have hA : Measurable fun p : NPar D × Euc D => p.1.1.1.2.1 p.2 := by
    have hc : Continuous fun q : L D × Euc D => q.1 q.2 := continuous_fst.clm_apply continuous_snd
    have hp : Measurable fun p : NPar D × Euc D => (p.1.1.1.2.1, p.2) :=
      measurable_fst.fst.fst.snd.fst.prodMk measurable_snd
    exact hc.measurable.comp hp
  have hi : Measurable fun p : NPar D × Euc D => ⟪p.1.2, p.2⟫ := measurable_fst.snd.inner measurable_snd
  exact (measurableSet_le measurable_snd.norm measurable_const).inter
    ((measurableSet_le hA.norm measurable_const).inter (measurableSet_lt measurable_const hi))

/-- The value test: one level of `n₀` reads, half-width `w/2`, levels `w` and `2 w`. -/
noncomputable def nVP (w : ℝ) (n0 : ℕ) : VTestPar where
  L := 0
  n := fun _ => n0
  w := fun _ => w / 2
  lo := w
  hi := 2 * w

/-- **The leader of Case N**, from `(θ, g)` to a flag and a point. -/
noncomputable def nOracle (B : Machine (Euc D) Unit (Euc D)) (T : ℕ) (D1 κ₂ G : ℝ) (n0 R : ℕ) :
    Machine (Euc D) (NPar D) (Bool × Euc D) :=
  bbLeader B T (measurable_nR (3 * D1) (320 * κ₂)) (measurable_nHk (320 * κ₂) (3 * G / 80)) (1 / 15)
    √(224 / 225) (nVP (κ₂ * G) n0) measurable_nLam (measurableSet_nLead D1 (G / 40) (3 * G / 80)) R

lemma nOracle_bound (B : Machine (Euc D) Unit (Euc D)) (T : ℕ) (D1 κ₂ G : ℝ) (n0 R : ℕ) :
    (nOracle B T D1 κ₂ G n0 R).bound = R * (T + n0) := by
  have h := bbLeader_bound B T (measurable_nR (3 * D1) (320 * κ₂)) (measurable_nHk (320 * κ₂) (3 * G / 80))
    (1 / 15) √(224 / 225) (nVP (κ₂ * G) n0) measurable_nLam (measurableSet_nLead D1 (G / 40) (3 * G / 80)) R
  rw [nOracle, h]
  rfl

/-! ### The oracle at one parameter -/

lemma runOut_comap {X ι ι' α : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace ι']
    [MeasurableSpace α] (M : Machine X ι α) {h : ι' → ι} (hh : Measurable h) (ℓ : X → ℝ) (i : ι') (ω : M.Ω)
    (z : ℕ → ℝ) : runOut (M.comap h hh) ℓ i ω z = runOut M ℓ (h i) ω z := by
  unfold runOut Machine.final
  rw [Machine.traj_comap]

lemma measurable_topLoss {f : Euc D → ℝ} (hf : f ∈ LossB D) (θ : TopParam D) : Measurable (topLoss f θ) :=
  ((LossB.ext_lipschitz hf).continuous.comp (continuous_const.add θ.1.2.1.continuous)).measurable

lemma ofReal_bill_combo (R T n0 : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (R : ℝ≥0∞) * ((15 * ENNReal.ofReal x + T * ENNReal.ofReal y) + ENNReal.ofReal (28 * n0)) =
      ENNReal.ofReal (R * (15 * x + T * y + 28 * n0)) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg R), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 15),
    ENNReal.ofReal_mul (Nat.cast_nonneg T), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 28)]
  simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]

lemma ofReal_fail_combo (R : ℕ) {e δL : ℝ} (he : 0 ≤ e) (h : (1 / 4 : ℝ) ^ R + 6 * R * e ≤ δL) {δ : ℝ≥0∞}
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

/-- The numbers of Case N. -/
structure NNum (k : LGConst) (D : ℕ) (G : ℝ) : Prop where
  G_pos : 0 < G
  D1_pos : 0 < topD1 k D G
  kappa_ge : 1 ≤ topKappa D
  kappa2_pos : 0 < topKappa2 D
  h1_le : topH1 D G ≤ 1
  hinge : (12 * (topKappa2 D * G)) ^ 2 ≤ 1 / 3
  window : 6.5 * topH1 D G ≤ topKappa2 D * G / 20

section Oracle

variable {k : LGConst} {C : ℝ} {a : ℕ} {G : ℝ} {f : Euc D → ℝ} {xo : Euc D} {θ : TopParam D}

lemma NNum.band_le (hN : NNum k D G) : topKappa2 D * G ≤ 1 / 12 := by
  have h := hN.hinge
  have h0 : 0 ≤ topKappa2 D * G := mul_nonneg hN.kappa2_pos.le hN.G_pos.le
  nlinarith

/-- The loss the black box sees at `(θ, g)` is `nPhi`. -/
lemma nOracle_loss (Dd α τ1 : ℝ) (g : Euc D) :
    bbLoss (topLoss f θ) (nR Dd α) (nHk α τ1) (1 / 15) (θ, g) =
      nPhi (ext f) θ.1.1 θ.1.2.1 θ.2.1 α τ1 g (nRinv Dd α θ.1.2.1 g) := rfl

lemma hmix_n : (1 / 15 : ℝ) ^ 2 + √(224 / 225) ^ 2 = 1 := by
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

lemma three_div_sqrt_three_le : 3 / √3 ≤ 2 := by
  have h : (3 / 2 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma sqrt27_le : √27 ≤ 26 / 5 := by
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

/-- A good candidate: when `u` leads by more than `τ₁`, every `q` of excess at most `4 ε` gives a kept candidate
with `e - λ_t` below the lower level `κ₂ G` of the test. -/
theorem nOracle_good (hN : NNum k D G) (hf : f ∈ LossB D) (hxo : xo ∈ Metric.closedBall (0 : Euc D) 1)
    (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) (H : FaLeaderHyp k C a G f xo θ) (g : Euc D)
    (hlead : 3 * G / 80 < ⟪g, topComp xo θ⟫) (q : Euc D)
    (hq : excess (bbLoss (topLoss f θ) (nR (3 * topD1 k D G) (320 * topKappa2 D)) (nHk (320 * topKappa2 D)
      (3 * G / 80)) (1 / 15) (θ, g)) q ≤ 4 * (topKappa2 D * G / 1200)) :
    nR (3 * topD1 k D G) (320 * topKappa2 D) (θ, g) (retr q) ∈
        nLead (topD1 k D G) (G / 40) (3 * G / 80) (θ, g) ∧
      topLoss f θ (nR (3 * topD1 k D G) (320 * topKappa2 D) (θ, g) (retr q)) - nLam (θ, g) <
        topKappa2 D * G := by
  set D1 := topD1 k D G with hD1
  set κ₂ := topKappa2 D with hκ₂
  have hG := hN.G_pos
  have hκ₂0 := hN.kappa2_pos
  have hDd : 0 < 3 * D1 := by have := hN.D1_pos; positivity
  have hα : 0 ≤ 320 * κ₂ := by positivity
  set Φ := nPhi (ext f) θ.1.1 θ.1.2.1 θ.2.1 (320 * κ₂) (3 * G / 80) g (nRinv (3 * D1) (320 * κ₂) θ.1.2.1 g) with hΦ
  have hΦB : Φ ∈ LossB D := nPhi_mem_lossB hDd (LossB.ext_convex hf) (LossB.ext_lipschitz hf) hα
  -- the comparator point
  have hv := norm_topComp_le H hN.kappa_ge
  have hAv := norm_A1_topComp_le hf hxo hmin H hG hN.kappa_ge hN.h1_le
  have hτ : 0 < 3 * G / 80 := by positivity
  have hg0 : 0 < ⟪g, topComp xo θ⟫ := hτ.trans hlead
  have ht1 : 3 * G / 80 / ⟪g, topComp xo θ⟫ ≤ 1 := by rw [div_le_one hg0]; exact hlead.le
  have hval := ext_seg_le hf hxo hmin H hG hN.kappa_ge (div_nonneg hτ.le hg0.le) ht1
  have hατ : (320 * κ₂ * (3 * G / 80)) ^ 2 ≤ 1 / 3 := by
    have e : 320 * κ₂ * (3 * G / 80) = 12 * (κ₂ * G) := by ring
    rw [e]; exact hN.hinge
  obtain ⟨q₀, hq₀, hneg⟩ := nPhi_comparator (e := ext f) (m := θ.1.1) (A := θ.1.2.1) (lam := θ.2.1) hDd hτ
    (v := topComp xo θ) (by rw [show 3 * D1 / 3 = D1 by ring]; exact hv) hAv hlead hατ hval
  have hmin0 : minB Φ ≤ 0 := (LossB.minB_le hΦB hq₀).trans hneg
  -- the accepted value
  have hq' : 15 * Φ (retr q) ≤ κ₂ * G / 20 := by
    have h := hq
    rw [nOracle_loss] at h
    unfold excess at h
    linarith
  have hlam : θ.2.1 - f xo ≤ κ₂ * G / 20 := (lam_sub_fxo_le H).trans hN.window
  obtain ⟨hh, he⟩ := nPhi_accept (fxo_le_ext hf hxo hmin) hlam hα _ hq'
  set y := nRinv (3 * D1) (320 * κ₂) θ.1.2.1 g (retr q) with hy
  have hr := norm_retr_le q
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · show ‖y‖ ≤ 2 * D1
    have h1 := norm_nRinv_le hDd (α := 320 * κ₂) θ.1.2.1 g (retr q)
    have h2 : 3 * D1 / √3 * ‖retr q‖ ≤ 3 * D1 / √3 * 1 := by gcongr
    have h3 : 3 * D1 / √3 = 3 / √3 * D1 := by ring
    have h4 := three_div_sqrt_three_le
    have h5 := hN.D1_pos
    nlinarith
  · show ‖θ.1.2.1 y‖ ≤ √27
    have h1 := norm_A_nRinv_le hDd (α := 320 * κ₂) θ.1.2.1 g (retr q)
    have h2 : √27 * ‖retr q‖ ≤ √27 * 1 := by gcongr
    linarith
  · show 3 * G / 80 - G / 40 / 8 < ⟪g, y⟫
    by_contra hc0
    have hc := not_lt.1 hc0
    have h1 : κ₂ * G ≤ 320 * κ₂ * (3 * G / 80 - ⟪g, y⟫) := by nlinarith
    nlinarith
  · show ext f (θ.1.1 + θ.1.2.1 y) - θ.2.1 < κ₂ * G
    have : 0 < κ₂ * G := by positivity
    linarith

/-- The bill of a read at a kept candidate is at most `14`. -/
lemma nLead_bill_le (hN : NNum k D G) (hf : f ∈ LossB D) (H : FaLeaderHyp k C a G f xo θ) (g y : Euc D)
    (hy : y ∈ nLead (topD1 k D G) (G / 40) (3 * G / 80) (θ, g)) : topLoss f θ y - f xo ≤ 14 := by
  have h1 := ext_lip hf (θ.1.1 + θ.1.2.1 y) θ.1.1
  rw [add_sub_cancel_left] at h1
  have h2 : ‖θ.1.2.1 y‖ ≤ √27 := hy.2.1
  have h3 := ext_m1_le_lam hf H
  have h4 := (lam_sub_fxo_le H).trans hN.window
  have h5 := hN.band_le
  have h6 := sqrt27_le
  have h7 := topH1_nonneg (D := D) hN.G_pos
  have h8 := (abs_le.1 h1).2
  show ext f (θ.1.1 + θ.1.2.1 y) - f xo ≤ 14
  linarith

/-! ### Under the class N3 -/

/-- **Case N, the threshold oracle** (F5) with `c_p = 2` under every noise of the class N3, at every parameter of the
events, on every set of directions, when `B` has mean regret at most `κ₂ G/1200` over its first `T` plays on every
loss of `LossB D` under every noise of the class. -/
theorem nOracle_thresholdN (hN : NNum k D G) (hf : f ∈ LossB D) (hxo : xo ∈ Metric.closedBall (0 : Euc D) 1)
    (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) (H : FaLeaderHyp k C a G f xo θ)
    (B : Machine (Euc D) Unit (Euc D)) {T : ℕ} (hT : 1 ≤ T)
    (hB : ∀ φ ∈ LossB D, ∀ Nz ∈ noiseN3, B.elvalN Nz (physOracle φ) (physBill φ) T () ≤
      ENNReal.ofReal (topKappa2 D * G / 1200 * T))
    {n0 : ℕ} (hn0 : n0 ≠ 0) (R : ℕ) {δL : ℝ}
    (hδ : (1 / 4 : ℝ) ^ R + 6 * R * exp (-(n0 * (topKappa2 D * G / 2) ^ 2) / 2) ≤ δL)
    (P : OctParams) (hPG : P.G = G) (hPD : P.D = topD1 k D G) (Dir : Set (Euc D)) :
    ThresholdOracleN P 2 δL (topLoss f θ) (topComp xo θ) (topKout k G f θ) Dir
      ((nOracle B T (topD1 k D G) (topKappa2 D) G n0 R).comap (Prod.mk θ) measurable_prodMk_left) := by
  set D1 := topD1 k D G with hD1
  set κ₂ := topKappa2 D with hκ₂
  have hG := hN.G_pos
  have hκ₂0 := hN.kappa2_pos
  have hℓ := measurable_topLoss hf θ
  have hn : ∀ j ≤ (nVP (κ₂ * G) n0).L, (nVP (κ₂ * G) n0).n j ≠ 0 := fun _ _ => hn0
  have hL : (nVP (κ₂ * G) n0).lo ≤ (nVP (κ₂ * G) n0).hi - 2 * (nVP (κ₂ * G) n0).w (nVP (κ₂ * G) n0).L := by
    show κ₂ * G ≤ 2 * (κ₂ * G) - 2 * (κ₂ * G / 2)
    linarith
  set δ := 2 * ENNReal.ofReal (exp (-(n0 * (κ₂ * G / 2) ^ 2) / 2)) with hδdef
  have hnoise : ∀ Nz ∈ noiseN3, noiseOf Nz {z | ¬ (nVP (κ₂ * G) n0).Good z} ≤ δ := by
    intro Nz hNz
    have h := (nVP (κ₂ * G) n0).noiseOf_not_good_le hNz hn (fun _ _ => by
      show 0 ≤ κ₂ * G / 2
      positivity)
    rw [show (nVP (κ₂ * G) n0).L = 0 from rfl, zero_add, Finset.sum_range_one] at h
    exact h
  refine ⟨fun g ω z hz => ?_, fun Nz hNz g _ => ?_⟩
  · rw [runOut_comap] at hz ⊢
    have hl := bbLeader_returned B T (measurable_nR (3 * D1) (320 * κ₂)) (measurable_nHk (320 * κ₂) (3 * G / 80))
      (1 / 15) √(224 / 225) (nVP (κ₂ * G) n0) measurable_nLam (measurableSet_nLead D1 (G / 40) (3 * G / 80)) R
      (θ, g) ω z hz
    refine ⟨by rw [hPD]; exact hl.1, ?_⟩
    simp only [OctParams.τ1, OctParams.τ0, hPG]
    exact hl.2.2
  · rw [Machine.olawN_comap]
    set ℓ := topLoss f θ with hℓdef
    set Bad := accIn ({y : Euc D | (nVP (κ₂ * G) n0).hi ≤ ℓ y - nLam (θ, g)} ∪
      (nLead D1 (G / 40) (3 * G / 80) (θ, g))ᶜ) with hBad
    have hbad : (nOracle B T D1 κ₂ G n0 R).olawN Nz ℓ (θ, g) Bad ≤ R * δ :=
      bbLeader_badInN B T (measurable_nR (3 * D1) (320 * κ₂)) (measurable_nHk (320 * κ₂) (3 * G / 80))
        (1 / 15) √(224 / 225) (nVP (κ₂ * G) n0) measurable_nLam (measurableSet_nLead D1 (G / 40) (3 * G / 80))
        hℓ hn hL hnoise R (θ, g) hNz
    have hKout : {o : Bool × Euc D | o.1 = true ∧ o.2 ∉ topKout k G f θ} ⊆ Bad := by
      rintro o ⟨ho1, ho2⟩
      refine ⟨ho1, ?_⟩
      by_cases hl : o.2 ∈ nLead D1 (G / 40) (3 * G / 80) (θ, g)
      · left
        show 2 * (κ₂ * G) ≤ ℓ o.2 - θ.2.1
        have hn2 : ‖o.2‖ ≤ 3 * D1 := by have := hN.D1_pos; linarith [hl.1]
        by_contra hc
        exact ho2 ⟨hn2, by
          show ℓ o.2 ≤ θ.2.1 + 2 * κ₂ * G
          linarith⟩
      · right
        exact hl
    have he0 : 0 ≤ exp (-(n0 * (κ₂ * G / 2) ^ 2) / 2) := (exp_pos _).le
    have hτ : P.τ1 = 3 * G / 80 := by simp only [OctParams.τ1, hPG]
    by_cases hlead : ⟪g, topComp xo θ⟫ ≤ 3 * G / 80
    · have hsub : {o | ¬ OracleGood P (topComp xo θ) (topKout k G f θ) g o} ⊆ Bad := by
        intro o ho
        apply hKout
        by_contra hc
        apply ho
        refine ⟨fun h1 => ?_, fun _ => hτ ▸ hlead⟩
        by_contra h2
        exact hc ⟨h1, h2⟩
      refine (measure_mono hsub).trans (hbad.trans ?_)
      exact le_self_add.trans (ofReal_fail_combo R he0 hδ le_rfl)
    · have hlt : 3 * G / 80 < ⟪g, topComp xo θ⟫ := lt_of_not_ge hlead
      have hsub : {o | ¬ OracleGood P (topComp xo θ) (topKout k G f θ) g o} ⊆
          Bad ∪ {o : Bool × Euc D | o.1 = false} := by
        intro o ho
        rcases Bool.eq_false_or_eq_true o.1 with h1 | h1
        · left
          apply hKout
          refine ⟨h1, fun h2 => ho ⟨fun _ => h2, fun h3 => absurd (h1.symm.trans h3) (by decide)⟩⟩
        · right
          exact h1
      have hDd : 0 < 3 * D1 := by have := hN.D1_pos; positivity
      have hα : 0 ≤ 320 * κ₂ := by positivity
      have hΦB : bbLoss ℓ (nR (3 * D1) (320 * κ₂)) (nHk (320 * κ₂) (3 * G / 80)) (1 / 15) (θ, g) ∈ LossB D := by
        rw [nOracle_loss]
        exact nPhi_mem_lossB hDd (LossB.ext_convex hf) (LossB.ext_lipschitz hf) hα
      have hstop := bbLeader_stopN B T (measurable_nR (3 * D1) (320 * κ₂)) (measurable_nHk (320 * κ₂) (3 * G / 80))
        (1 / 15) √(224 / 225) (nVP (κ₂ * G) n0) measurable_nLam (measurableSet_nLead D1 (G / 40) (3 * G / 80))
        hℓ hn hL hmix_n.le hT (ε := κ₂ * G / 1200) (by positivity) hnoise R (θ, g) hΦB (hB _ hΦB)
        (fun q hq => nOracle_good hN hf hxo hmin H g hlt q hq) hNz
      calc (nOracle B T D1 κ₂ G n0 R).olawN Nz ℓ (θ, g) {o | ¬ OracleGood P (topComp xo θ) (topKout k G f θ) g o}
          ≤ (nOracle B T D1 κ₂ G n0 R).olawN Nz ℓ (θ, g) Bad +
              (nOracle B T D1 κ₂ G n0 R).olawN Nz ℓ (θ, g) {o : Bool × Euc D | o.1 = false} :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ R * δ + ((1 / 4) ^ R + 2 * R * δ) := add_le_add hbad hstop
        _ ≤ ENNReal.ofReal δL := ofReal_fail_combo R he0 hδ le_rfl

/-- **Case N, the bill** under every noise of the class N3, at every parameter of the events and every direction: at
most `R (15 ε T + 13 κ₂ G T + 28 n₀)` with `ε = κ₂ G/1200`. -/
theorem nOracle_ecostN (hN : NNum k D G) (hf : f ∈ LossB D) (H : FaLeaderHyp k C a G f xo θ)
    (B : Machine (Euc D) Unit (Euc D)) {T : ℕ}
    (hB : ∀ φ ∈ LossB D, ∀ Nz ∈ noiseN3, B.elvalN Nz (physOracle φ) (physBill φ) T () ≤
      ENNReal.ofReal (topKappa2 D * G / 1200 * T))
    {n0 : ℕ} (hn0 : n0 ≠ 0) (R : ℕ) (g : Euc D) {Nz : NoiseSeq} (hNz : Nz ∈ noiseN3) :
    (nOracle B T (topD1 k D G) (topKappa2 D) G n0 R).ecostN Nz (topLoss f θ) (octBill (topLoss f θ) (f xo))
        (θ, g) ≤
      ENNReal.ofReal (R * (15 * (topKappa2 D * G / 1200 * T) + T * (13 * (topKappa2 D * G)) + 28 * n0)) := by
  set D1 := topD1 k D G with hD1
  set κ₂ := topKappa2 D with hκ₂
  have hG := hN.G_pos
  have hκ₂0 := hN.kappa2_pos
  have hℓ := measurable_topLoss hf θ
  have hb : Measurable (octBill (topLoss f θ) (f xo)) := ENNReal.measurable_ofReal.comp (hℓ.sub measurable_const)
  have hn : ∀ j ≤ (nVP (κ₂ * G) n0).L, (nVP (κ₂ * G) n0).n j ≠ 0 := fun _ _ => hn0
  have hDd : 0 < 3 * D1 := by have := hN.D1_pos; positivity
  have hα : 0 ≤ 320 * κ₂ := by positivity
  set ℓ := topLoss f θ with hℓdef
  have hΦB : bbLoss ℓ (nR (3 * D1) (320 * κ₂)) (nHk (320 * κ₂) (3 * G / 80)) (1 / 15) (θ, g) ∈ LossB D := by
    rw [nOracle_loss]
    exact nPhi_mem_lossB hDd (LossB.ext_convex hf) (LossB.ext_lipschitz hf) hα
  -- one test, the bad event of the test bounded by `1`
  have hCt : ∀ y ∈ nLead D1 (G / 40) (3 * G / 80) (θ, g), ∑ j ∈ Finset.range ((nVP (κ₂ * G) n0).L + 1),
      ((nVP (κ₂ * G) n0).n j : ℝ≥0∞) * (if (nVP (κ₂ * G) n0).Band j (ℓ y - nLam (θ, g)) then
        octBill ℓ (f xo) y else 0) +
      (nVP (κ₂ * G) n0).N * octBill ℓ (f xo) y * 1 ≤ ENNReal.ofReal (28 * n0) := by
    intro y hy
    have hby : octBill ℓ (f xo) y ≤ ENNReal.ofReal 14 := ENNReal.ofReal_le_ofReal (nLead_bill_le hN hf H g y hy)
    have hband : (nVP (κ₂ * G) n0).Band 0 (ℓ y - nLam (θ, g)) := Or.inl rfl
    rw [show (nVP (κ₂ * G) n0).L = 0 from rfl, zero_add, Finset.sum_range_one, ite_eq_left hband]
    have hN0 : (nVP (κ₂ * G) n0).N = n0 := by simp [VTestPar.N, VTestPar.start, nVP]
    rw [hN0]
    calc ((nVP (κ₂ * G) n0).n 0 : ℝ≥0∞) * octBill ℓ (f xo) y + (n0 : ℝ≥0∞) * octBill ℓ (f xo) y * 1
        ≤ (n0 : ℝ≥0∞) * ENNReal.ofReal 14 + n0 * ENNReal.ofReal 14 * 1 := by
          gcongr
          exact le_of_eq rfl
      _ = ENNReal.ofReal (28 * n0) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
          simp only [ENNReal.ofReal_ofNat]
          ring
  -- one attempt
  set Φ := bbLoss ℓ (nR (3 * D1) (320 * κ₂)) (nHk (320 * κ₂) (3 * G / 80)) (1 / 15) (θ, g) with hΦ
  have hbill : ∀ q, octBill ℓ (f xo) (nR (3 * D1) (320 * κ₂) (θ, g) (retr q)) ≤
      15 * physBill Φ q + ENNReal.ofReal (13 * (κ₂ * G)) := by
    intro q
    obtain ⟨q₀, hq₀, hq₀e⟩ := LossB.exists_minimizer hΦB
    have h0 : Φ q₀ ≤ Φ 0 := hq₀e ▸ LossB.minB_le hΦB (Metric.mem_closedBall_self zero_le_one)
    rw [hΦ, nOracle_loss] at h0
    have hτ : (0 : ℝ) ≤ 3 * G / 80 := by positivity
    have hb1 := nPhi_bill (fs := f xo) hα (nRinv (3 * D1) (320 * κ₂) θ.1.2.1 g) (retr q) q₀ h0
    have hz := nPhi_zero (e := ext f) (m := θ.1.1) (A := θ.1.2.1) (lam := θ.2.1) (α := 320 * κ₂) (g := g) hτ
      (nRinv (3 * D1) (320 * κ₂) θ.1.2.1 g)
    have hm := ext_m1_le_lam hf H
    have h1 := topH1_nonneg (D := D) hG
    have hlam := (lam_sub_fxo_le H).trans hN.window
    have hexc : excess Φ q = Φ (retr q) - Φ q₀ := by unfold excess; rw [hq₀e]
    have e12 : 320 * κ₂ * (3 * G / 80) = 12 * (κ₂ * G) := by ring
    have hval : ℓ (nR (3 * D1) (320 * κ₂) (θ, g) (retr q)) - f xo ≤ 15 * excess Φ q + 13 * (κ₂ * G) := by
      rw [hexc, hΦ, nOracle_loss]
      show ext f (θ.1.1 + θ.1.2.1 (nRinv (3 * D1) (320 * κ₂) θ.1.2.1 g (retr q))) - f xo ≤ _
      have hκG : 0 ≤ κ₂ * G := by positivity
      linarith
    have hex0 : 0 ≤ excess Φ q := LossB.excess_nonneg hΦB q
    calc octBill ℓ (f xo) (nR (3 * D1) (320 * κ₂) (θ, g) (retr q))
        ≤ ENNReal.ofReal (15 * excess Φ q + 13 * (κ₂ * G)) := ENNReal.ofReal_le_ofReal hval
      _ ≤ ENNReal.ofReal (15 * excess Φ q) + ENNReal.ofReal (13 * (κ₂ * G)) := ENNReal.ofReal_add_le
      _ = 15 * physBill Φ q + ENNReal.ofReal (13 * (κ₂ * G)) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          rfl
  have hBA : ∀ Nz' ∈ noiseN3, B.elvalN Nz' (physOracle Φ)
      (fun q => octBill ℓ (f xo) (nR (3 * D1) (320 * κ₂) (θ, g) (retr q))) T () ≤
        15 * ENNReal.ofReal (κ₂ * G / 1200 * T) + T * ENNReal.ofReal (13 * (κ₂ * G)) := fun Nz' hNz' =>
    (elvalN_le_of_bill_le B (ℓ := physOracle Φ) (c := 15) (by simp) hbill Nz' T ()).trans
      (by gcongr; exact hB Φ hΦB Nz' hNz')
  have hecost := bbLeader_ecostN B T (measurable_nR (3 * D1) (320 * κ₂)) (measurable_nHk (320 * κ₂) (3 * G / 80))
    (1 / 15) √(224 / 225) (nVP (κ₂ * G) n0) measurable_nLam (measurableSet_nLead D1 (G / 40) (3 * G / 80))
    hℓ hb hn hmix_n.le (δ := 1) (fun _ _ => prob_le_one) R (θ, g) hBA hCt hNz
  have hκG : 0 ≤ κ₂ * G := by positivity
  exact hecost.trans_eq (ofReal_bill_combo R T n0 (by positivity) (by positivity))

end Oracle

end BcoDim.Oct30.Count
