/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.CaseSChain

@[expose] public section

/-!
# Lemma 7.7 of the paper, Case S: the top

The attempt of the top (`sTopAtt`) is the chain of
the twelve levels (`sChainM`, CaseSChain.lean) run inside one parametric simulation at `(θ, g)`: a play `y'` of the
chain is the play `z(y') = sZ` of the top, its read is `c_ψ^{-1} (φ(z) + h(y'))` with the known term `h = sH`, plus a
fresh Gaussian of variance `1 - c_ψ^{-2}`, so the chain sees `ψ = Ψ/c_ψ` (`sPsi_eq`) under a noise of the class N3;
its answer is `z(Ŷ)` if the chain ended with its flag up, else the origin (`sAns`). The top (`sTopM`) is the leader
core over these attempts: `R` attempts, a candidate kept when `|z| ≤ 2 D₁` and `⟪g, z⟫ > 11 G/320 = τ₁ - τ₀/8`, then
tested by the geometric value test of `φ(z) - λ_t` between `κ₂ G` and `2 κ₂ G`. Under every noise of N3:

* `sTop_threshold`: it is a threshold oracle of the top octave (`ThresholdOracleN P 2 δ_L` at `u = topComp`, the far
  body `topKout`, the directions `topDir`), when the failures of the twelve levels sum to at most `1/4`;
* `sTop_ecostN`: whatever the direction, its bill is at most `R (BA + Ct)`, `BA` the bill of the chain
  (`sChain_ecostN` with the crude cap `2 h₁ + 11` of a read of `φ`), `Ct` the bill of one test (`geomCt`).
-/

open MeasureTheory Real
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Oct30.Count

open BcoDim.Oct30 BcoDim.Oct30.Machine Anchor

variable {D : ℕ}

/-- The answer of the chain: `z(Ŷ)` if its flag is up, else the origin. -/
noncomputable def sAns (k : LGConst) (G : ℝ) (p : SPar D) (o : Bool × Euc D) : Euc D :=
  if o.1 = true then sZ k G p.1 p.2 o.2 else 0

lemma measurable_sAns (k : LGConst) (G : ℝ) :
    Measurable fun p : SPar D × (Bool × Euc D) => sAns k G p.1 p.2 := by
  unfold sAns
  exact Measurable.ite ((measurableSet_singleton true).preimage measurable_snd.fst)
    ((measurable_sZ k G).comp (measurable_fst.prodMk measurable_snd.snd)) measurable_const

lemma sC_mix : sC⁻¹ ^ 2 + √(1 - sC⁻¹ ^ 2) ^ 2 = 1 := by
  have h1 : sC⁻¹ ≤ 1 := inv_le_one_of_one_le₀ one_le_sC
  have h0 : 0 ≤ sC⁻¹ := inv_nonneg.2 sC_pos.le
  have h2 : sC⁻¹ ^ 2 ≤ 1 := by nlinarith
  rw [Real.sq_sqrt (by linarith)]
  ring

/-- **The attempt of the top**: the chain of the twelve levels simulated at `(θ, g)`, and its answer. -/
noncomputable def sTopAtt (k : LGConst) (C : ℝ) (a : ℕ) (G : ℝ) (Q : ℕ → SLevPar D)
    (hτ : ∀ j, 0 < (sP k C a D G j).τ0) : PMachine (SPar D) (Euc D) Unit (Euc D) :=
  PMachine.simulate
    (PMachine.ofInput ((sChainM k C a G Q hτ 11).comap (fun p : SPar D × Unit => p.1) measurable_fst))
    (A := fun p y => sZ k G p.1 p.2 y) (measurable_sZ k G) (h := fun p y => sH k G p.1 p.2 y) (measurable_sH k G)
    (r := fun _ => sC⁻¹) measurable_const (σ := fun _ => √(1 - sC⁻¹ ^ 2)) measurable_const
    (g := sAns k G) (measurable_sAns k G)

/-- The candidates kept by the top: `|z| ≤ 2 D₁` and `⟪g, z⟫ > 11 G/320`. -/
def sTopLead (k : LGConst) (G : ℝ) (p : SPar D) : Set (Euc D) :=
  {z | ‖z‖ ≤ 2 * topD1 k D G ∧ 11 * G / 320 < ⟪p.2, z⟫}

lemma measurableSet_sTopLead (k : LGConst) (G : ℝ) :
    MeasurableSet {p : SPar D × Euc D | p.2 ∈ sTopLead k G p.1} := by
  have h1 : Measurable fun p : SPar D × Euc D => ‖p.2‖ := measurable_snd.norm
  have h2 : Measurable fun p : SPar D × Euc D => ⟪p.1.2, p.2⟫ := measurable_fst.snd.inner measurable_snd
  exact (measurableSet_le h1 (measurable_const (a := 2 * topD1 k D G))).inter
    (measurableSet_lt (measurable_const (a := 11 * G / 320)) h2)

/-- The level of the test of the top, `λ_t`. -/
def sTopLam (p : SPar D) : ℝ := p.1.2.1

lemma measurable_sTopLam : Measurable (sTopLam (D := D)) := measurable_fst.snd.fst

/-- The numbers of the top: the levels `Q`, the geometric test (`w0`, `m`, `L`) and the repetitions `R`. -/
structure STopPar (D : ℕ) where
  Q : ℕ → SLevPar D
  w0 : ℝ
  m : ℝ
  L : ℕ
  R : ℕ

/-- The test of the top: geometric, between `κ₂ G` and `2 κ₂ G`. -/
noncomputable def sTopVP (D : ℕ) (G : ℝ) (S : STopPar D) : VTestPar :=
  geomVP (topKappa2 D * G) (2 * topKappa2 D * G) S.w0 S.m S.L

/-- **The machine of Case S** of Lemma 7.7 of the paper, from `(θ, g)` to a flag and a point. -/
noncomputable def sTopM (k : LGConst) (C : ℝ) (a : ℕ) (G : ℝ) (S : STopPar D)
    (hτ : ∀ j, 0 < (sP k C a D G j).τ0) : Machine (Euc D) (TopParam D × Euc D) (Bool × Euc D) :=
  leaderMach (sTopAtt k C a G S.Q hτ) (bbTest (sTopVP D G S) measurable_sTopLam (measurableSet_sTopLead k G))
    (measurableSet_sTopLead k G) 0 S.R

/-- The bill of one test of the top: the gap `λ_t - f(x°)` and the cap `2 h₁ + (5/2) (2/D)^{1/2} 2 D₁`. -/
noncomputable def sTopCt (k : LGConst) (G : ℝ) (S : STopPar D) (θ : TopParam D) (fs : ℝ) : ℝ≥0∞ :=
  geomCt (topKappa2 D * G) S.w0 S.m S.L (θ.2.1 - fs)
    (2 * topH1 D G + 5 / 2 * (√(2 / D) * (2 * topD1 k D G))) (2 * (S.L + 1) * ENNReal.ofReal (exp (-S.m / 2)))

section Top

variable {k : LGConst} {C : ℝ} {a : ℕ} {G : ℝ} {f : Euc D → ℝ} {xo : Euc D} {θ : TopParam D}
  (hf : f ∈ LossB D) (hxo : xo ∈ Metric.closedBall (0 : Euc D) 1)
  (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) (H : FaLeaderHyp k C a G f xo θ)
  (hG : 0 < G) (hD : 1 ≤ D) (HN : CaseSNum D G) (hk : k.Valid) (hSm : LemmaSmoothPhi)

lemma measurable_topLoss' (hf : f ∈ LossB D) (θ : TopParam D) : Measurable (topLoss f θ) :=
  ((LossB.ext_lipschitz hf).continuous.comp (continuous_const.add θ.1.2.1.continuous)).measurable

include H in
/-- The first frame stretches by at most `(2/D)^{1/2}`. -/
lemma norm_A1_le (z : Euc D) : ‖θ.1.2.1 z‖ ≤ √(2 / D) * ‖z‖ := by
  have h1 : ‖ContinuousLinearMap.adjoint θ.1.2.1‖ ≤ √(2 / D) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    have hsq : ‖ContinuousLinearMap.adjoint θ.1.2.1 x‖ ^ 2 ≤ (√(2 / D) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact H.stop x
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  have h2 : ‖ContinuousLinearMap.adjoint θ.1.2.1‖ = ‖θ.1.2.1‖ :=
    LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint θ.1.2.1
  calc ‖θ.1.2.1 z‖ ≤ ‖θ.1.2.1‖ * ‖z‖ := θ.1.2.1.le_opNorm z
    _ ≤ √(2 / D) * ‖z‖ := by rw [← h2]; gcongr

include hf H in
/-- A point of norm at most `ρ` has `φ(z) ≤ f(x°) + 2 h₁ + (5/2) (2/D)^{1/2} ρ`. -/
lemma topLoss_le_ball {z : Euc D} {ρ : ℝ} (hz : ‖z‖ ≤ ρ) :
    topLoss f θ z - f xo ≤ 2 * topH1 D G + 5 / 2 * (√(2 / D) * ρ) := by
  have hl := ext_lip hf (θ.1.1 + θ.1.2.1 z) θ.1.1
  rw [add_sub_cancel_left] at hl
  have hm := ext_m1_le_mean (θ := θ) hf
  have hmean := H.mean
  have hA := norm_A1_le H z
  have hA' : √(2 / D) * ‖z‖ ≤ √(2 / D) * ρ := mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _)
  have := (abs_le.1 hl).2
  unfold topLoss
  nlinarith

include H in
/-- The chain sees `ψ = Ψ/c_ψ`. -/
lemma sSimLoss (g : Euc D) :
    (fun q => sC⁻¹ * (topLoss f θ (sZ k G θ g q) + sH k G θ g q)) = sLoss k G f θ g := by
  funext q
  unfold sLoss
  rw [sPsi_eq (inv_comp_of_hyp H)]
  field_simp

include hf H in
lemma sTopAtt_olawN (Q : ℕ → SLevPar D) (hτ : ∀ j, 0 < (sP k C a D G j).τ0) (g : Euc D) (N : NoiseSeq) :
    ((sTopAtt k C a G Q hτ).freeze (θ, g)).olawN N (topLoss f θ) () =
      ((sChainM k C a G Q hτ 11).olawN (complSeq sC⁻¹ √(1 - sC⁻¹ ^ 2) N) (sLoss k G f θ g) (θ, g)).map
        (sAns k G (θ, g)) := by
  rw [← PMachine.olawN_toMachine]
  unfold sTopAtt
  rw [PMachine.olawN_simulate _ _ _ _ _ _ (measurable_topLoss' hf θ) N (θ, g) (), PMachine.freeze_ofInput,
    olawN_comap, olawN_comap]
  simp only [sSimLoss H]

include hf H in
lemma sTopAtt_ecostN (Q : ℕ → SLevPar D) (hτ : ∀ j, 0 < (sP k C a D G j).τ0) (g : Euc D) (N : NoiseSeq)
    {b : Euc D → ℝ≥0∞} (hb : Measurable b) :
    ((sTopAtt k C a G Q hτ).freeze (θ, g)).ecostN N (topLoss f θ) b () =
      (sChainM k C a G Q hτ 11).ecostN (complSeq sC⁻¹ √(1 - sC⁻¹ ^ 2) N) (sLoss k G f θ g)
        (fun q => b (sZ k G θ g q)) (θ, g) := by
  rw [← PMachine.ecostN_toMachine]
  unfold sTopAtt
  rw [PMachine.ecostN_simulate _ _ _ _ _ _ (measurable_topLoss' hf θ) hb N (θ, g) (), PMachine.freeze_ofInput,
    ecostN_comap, ecostN_comap]
  simp only [sSimLoss H]

include hf hxo hmin H hG hD HN hk in
/-- A good output of the last level answers a kept candidate below the low level `κ₂ G` of the test of the top. -/
lemma sAns_good {g : Euc D} (hg : g ∈ topDir θ) {Q : SLevPar D} {o : Bool × Euc D}
    (ho : o ∈ sGood k G f θ g Q 11) :
    sAns k G (θ, g) o ∈ sTopLead k G (θ, g) ∧ topLoss f θ (sAns k G (θ, g) o) - θ.2.1 < topKappa2 D * G := by
  obtain ⟨ho1, hv, -⟩ := ho
  have hA : sAns k G (θ, g) o = sZ k G θ g o.2 := by unfold sAns; rw [ite_eq_left ho1]
  rw [hA]
  rw [show (11 : ℕ) + 1 = 12 from rfl] at hv
  have hc := sC_bounds
  have hl1 := fxo_add_le_lam hf hxo hmin H
  have hl2 := lam_sub_fxo_le H
  have hh1 := topH1_nonneg (D := D) hG
  have hans := HN.answer
  have hκG : 0 < topKappa2 D * G := mul_pos HN.kappa2 hG
  have hY : sPsi k G f θ g o.2 ≤ f xo + topKappa2 D * G / 40 := by
    have h1 : sLoss k G f θ g o.2 - sLam (θ, g) = (sPsi k G f θ g o.2 - θ.2.1) / sC := by
      show sPsi k G f θ g o.2 / sC - θ.2.1 / sC = _
      ring
    rw [h1, div_lt_div_iff_of_pos_right sC_pos] at hv
    linarith
  obtain ⟨hφ, -, -⟩ := sAnswer hf hxo hmin H hY
  have hlead := sAnswer_lead hf hxo hmin H hG HN.kappa2 (by linarith [HN.k2]) hg le_rfl hY
  have hn := norm_sZ_le (k := k) (G := G) (θ := θ) (g := g) (y := o.2) (sRz_pos hk hD)
  have hD1 := topD1_pos hk hD G
  have hs := sqrt_two_bounds
  refine ⟨⟨?_, hlead⟩, by linarith⟩
  unfold sRz at hn
  nlinarith

include hf hxo hmin H hG hD HN hk hSm in
/-- **Case S is a threshold oracle** of the top octave under the class N3, when the failures of the twelve levels
sum to at most `1/4` and `4^{-R} + 6 R (L + 1) e^{-m/2} ≤ δ_L`. -/
theorem sTop_threshold (S : STopPar D) (hτ : ∀ j, 0 < (sP k C a D G j).τ0) {pst δL : ℕ → ℝ} {a' : ℝ}
    (ha : 0 < a') (ha4 : a' ≤ 2 / 5) (hOK : ∀ j ≤ 11, SLevOK k C a G (S.Q j) j (pst j) (δL j) a')
    (hnext : ∀ j < 11, (S.Q j).ρ + sD0 k D G ≤ (1 + √2) * sDj k D G (j + 1))
    (hfail : ∑ j ∈ Finset.range 12, sLevFail k C a G (S.Q j) j (pst j) (δL j) a' ≤ 1 / 4)
    (hw0 : 0 < S.w0) (hm : 0 < S.m) (hwL : 2 * (S.w0 / 2 ^ S.L) ≤ topKappa2 D * G) {δLt : ℝ}
    (hδ : (1 / 4 : ℝ) ^ S.R + 6 * S.R * ((S.L + 1) * exp (-S.m / 2)) ≤ δLt)
    (P : OctParams) (hPG : P.G = G) (hPD : P.D = topD1 k D G) :
    ThresholdOracleN P 2 δLt (topLoss f θ) (topComp xo θ) (topKout k G f θ) (topDir θ)
      ((sTopM k C a G S hτ).comap (Prod.mk θ) measurable_prodMk_left) := by
  have hℓ := measurable_topLoss' hf θ
  have hn : ∀ i ≤ (sTopVP D G S).L, (sTopVP D G S).n i ≠ 0 := fun i _ => geomVP_n_ne hm hw0 i
  have hL : (sTopVP D G S).lo ≤ (sTopVP D G S).hi - 2 * (sTopVP D G S).w (sTopVP D G S).L :=
    geomVP_hL (by linarith)
  have hδn : ∀ Nz ∈ noiseN3, noiseOf Nz {z | ¬ (sTopVP D G S).Good z} ≤
      2 * (S.L + 1) * ENNReal.ofReal (exp (-S.m / 2)) := fun Nz hNz => geomVP_not_good_le hm hw0 hNz
  have hτ1 : P.τ1 = 3 * G / 80 := by simp only [OctParams.τ1, hPG]
  refine ⟨fun g ω z hz => ?_, fun N hN g hg => ?_⟩
  · rw [runOut_comap'] at hz ⊢
    have hl := leaderMach_returned (sTopAtt k C a G S.Q hτ)
      (bbTest (sTopVP D G S) measurable_sTopLam (measurableSet_sTopLead k G)) (measurableSet_sTopLead k G) (θ, g)
      0 S.R ω z hz
    refine ⟨by rw [hPD]; exact hl.1, ?_⟩
    have h2 : 11 * G / 320 < ⟪g, (runOut (sTopM k C a G S hτ) (topLoss f θ) (θ, g) ω z).2⟫ := hl.2
    simp only [OctParams.τ1, OctParams.τ0, hPG]
    linarith
  · rw [Machine.olawN_comap]
    have hsl := PMachine.measurableSet_slice (measurableSet_sTopLead (D := D) k G) (θ, g)
    have hB : MeasurableSet ({y : Euc D | (sTopVP D G S).hi ≤ topLoss f θ y - sTopLam (θ, g)} ∪
        (sTopLead k G (θ, g))ᶜ) :=
      (measurableSet_le measurable_const (hℓ.sub measurable_const)).union hsl.compl
    have hbad : (sTopM k C a G S hτ).olawN N (topLoss f θ) (θ, g)
        (accIn ({y | (sTopVP D G S).hi ≤ topLoss f θ y - sTopLam (θ, g)} ∪ (sTopLead k G (θ, g))ᶜ)) ≤
          S.R * (2 * (S.L + 1) * ENNReal.ofReal (exp (-S.m / 2))) := by
      rw [sTopM, leaderMach_olawN]
      refine leaderOut_olawN_bad _ _ hsl hℓ hB (fun N' hN' y => ?_) 0 S.R hN
      rw [freeze_bbTest]
      exact lrTest_olawN_bad hsl _ hℓ (hℓ.sub measurable_const)
        (testSpecN_bbVTest (sTopVP D G S) measurable_sTopLam hℓ hn hL hδn (θ, g)) hN' y
    have hKout : {o : Bool × Euc D | o.1 = true ∧ o.2 ∉ topKout k G f θ} ⊆
        accIn ({y | (sTopVP D G S).hi ≤ topLoss f θ y - sTopLam (θ, g)} ∪ (sTopLead k G (θ, g))ᶜ) := by
      rintro o ⟨ho1, ho2⟩
      refine ⟨ho1, ?_⟩
      by_cases hl : o.2 ∈ sTopLead k G (θ, g)
      · left
        show 2 * topKappa2 D * G ≤ topLoss f θ o.2 - θ.2.1
        have hD1 := topD1_pos hk hD G
        have hl1 : ‖o.2‖ ≤ 2 * topD1 k D G := hl.1
        by_contra hc
        exact ho2 ⟨by linarith, by
          show topLoss f θ o.2 ≤ θ.2.1 + 2 * topKappa2 D * G
          linarith⟩
      · right
        exact hl
    have he0 : 0 ≤ ((S.L : ℝ) + 1) * exp (-S.m / 2) := by positivity
    have hδe : 2 * ((S.L : ℝ≥0∞) + 1) * ENNReal.ofReal (exp (-S.m / 2)) ≤
        2 * ENNReal.ofReal ((S.L + 1) * exp (-S.m / 2)) := (sDelta_eq S.m S.L).le
    by_cases hlead : ⟪g, topComp xo θ⟫ ≤ 3 * G / 80
    · have hsub : {o | ¬ OracleGood P (topComp xo θ) (topKout k G f θ) g o} ⊆
          accIn ({y | (sTopVP D G S).hi ≤ topLoss f θ y - sTopLam (θ, g)} ∪ (sTopLead k G (θ, g))ᶜ) := by
        intro o ho
        apply hKout
        by_contra hc
        apply ho
        refine ⟨fun h1 => ?_, fun _ => hτ1 ▸ hlead⟩
        by_contra h2
        exact hc ⟨h1, h2⟩
      refine (measure_mono hsub).trans (hbad.trans ?_)
      exact le_self_add.trans (sFail_combo S.R he0 hδ hδe)
    · have hlt : 3 * G / 80 < ⟪g, topComp xo θ⟫ := lt_of_not_ge hlead
      have hsub : {o | ¬ OracleGood P (topComp xo θ) (topKout k G f θ) g o} ⊆
          accIn ({y | (sTopVP D G S).hi ≤ topLoss f θ y - sTopLam (θ, g)} ∪ (sTopLead k G (θ, g))ᶜ) ∪
            {o : Bool × Euc D | o.1 = false} := by
        intro o ho
        rcases Bool.eq_false_or_eq_true o.1 with h1 | h1
        · left
          apply hKout
          refine ⟨h1, fun h2 => ho ⟨fun _ => h2, fun h3 => absurd (h1.symm.trans h3) (by decide)⟩⟩
        · right
          exact h1
      have hGd : MeasurableSet {y : Euc D | y ∈ sTopLead k G (θ, g) ∧
          topLoss f θ y - sTopLam (θ, g) < (sTopVP D G S).lo} :=
        hsl.inter (measurableSet_lt (hℓ.sub measurable_const) measurable_const)
      have hAm : Measurable (sAns k G (θ, g)) := (measurable_sAns k G).comp measurable_prodMk_left
      have hstop : (sTopM k C a G S hτ).olawN N (topLoss f θ) (θ, g) {o | o.1 = false} ≤
          (1 / 4) ^ S.R + 2 * S.R * (2 * (S.L + 1) * ENNReal.ofReal (exp (-S.m / 2))) := by
        rw [sTopM, leaderMach_olawN]
        refine leaderOut_olawN_stop _ _ hsl hℓ hB hGd Set.subset_union_right (fun N' hN' y => ?_)
          (fun N' hN' y hy => ?_) (fun N' hN' => ?_) 0 S.R hN
        · rw [freeze_bbTest]
          exact lrTest_olawN_bad hsl _ hℓ (hℓ.sub measurable_const)
            (testSpecN_bbVTest (sTopVP D G S) measurable_sTopLam hℓ hn hL hδn (θ, g)) hN' y
        · rw [freeze_bbTest]
          exact lrTest_olawN_reject hsl _ hℓ (testSpecN_bbVTest (sTopVP D G S) measurable_sTopLam hℓ hn hL hδn (θ, g))
            hN' hy.1 hy.2
        · rw [sTopAtt_olawN hf H S.Q hτ g N', Measure.map_apply hAm hGd.compl]
          have hN'' : complSeq sC⁻¹ √(1 - sC⁻¹ ^ 2) N' ∈ noiseN3 := complSeq_mem_noiseN3 hN' sC_mix.le
          have hsub2 : sAns k G (θ, g) ⁻¹' {y : Euc D | y ∈ sTopLead k G (θ, g) ∧
              topLoss f θ y - sTopLam (θ, g) < (sTopVP D G S).lo}ᶜ ⊆ (sGood k G f θ g (S.Q 11) 11)ᶜ := by
            intro o ho hgood
            exact ho (sAns_good hf hxo hmin H hG hD HN hk hg hgood)
          exact (measure_mono hsub2).trans
            ((sChain_failN hf hxo hmin H hG hD HN hk hSm hτ ha ha4 hlt hg 11 le_rfl hOK hnext hN'').trans hfail)
      calc (sTopM k C a G S hτ).olawN N (topLoss f θ) (θ, g)
            {o | ¬ OracleGood P (topComp xo θ) (topKout k G f θ) g o}
          ≤ (sTopM k C a G S hτ).olawN N (topLoss f θ) (θ, g)
              (accIn ({y | (sTopVP D G S).hi ≤ topLoss f θ y - sTopLam (θ, g)} ∪ (sTopLead k G (θ, g))ᶜ)) +
            (sTopM k C a G S hτ).olawN N (topLoss f θ) (θ, g) {o : Bool × Euc D | o.1 = false} :=
          (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ S.R * (2 * (S.L + 1) * ENNReal.ofReal (exp (-S.m / 2))) +
            ((1 / 4) ^ S.R + 2 * S.R * (2 * (S.L + 1) * ENNReal.ofReal (exp (-S.m / 2)))) := add_le_add hbad hstop
        _ ≤ ENNReal.ofReal δLt := sFail_combo S.R he0 hδ hδe

include hf hxo hmin H hG hD HN hk hSm in
/-- **The bill of Case S** under the class N3, at every parameter of the events and every direction: at most
`R (BA + Ct)`, `BA` the bill of the chain with the cap `2 h₁ + 11` of a read of `φ`, `Ct` the bill of one test. -/
theorem sTop_ecostN (S : STopPar D) (hτ : ∀ j, 0 < (sP k C a D G j).τ0) {pst δL : ℕ → ℝ} {a' : ℝ}
    (hOK : ∀ j ≤ 11, SLevOK k C a G (S.Q j) j (pst j) (δL j) a') (hw0 : 0 < S.w0) (hm : 0 < S.m) (g : Euc D)
    {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (sTopM k C a G S hτ).ecostN N (topLoss f θ) (octBill (topLoss f θ) (f xo)) (θ, g) ≤
      S.R * ((∑ j ∈ Finset.range (11 + 1), ENNReal.ofReal sC * sLevCost k C a G (S.Q j) j θ (f xo) (pst j) (δL j) +
          ∑ j ∈ Finset.range 11, (sLevM k C a G (S.Q (j + 1)) (j + 1) (hτ (j + 1))).bound *
            ENNReal.ofReal (2 * topH1 D G + 11) * ((S.Q j).M * sDc (S.Q j))) +
        sTopCt k G S θ (f xo)) := by
  have hℓ := measurable_topLoss' hf θ
  have hb : Measurable (octBill (topLoss f θ) (f xo)) := ENNReal.measurable_ofReal.comp (hℓ.sub measurable_const)
  have hn : ∀ i ≤ (sTopVP D G S).L, (sTopVP D G S).n i ≠ 0 := fun i _ => geomVP_n_ne hm hw0 i
  rw [sTopM, leaderMach_ecostN]
  refine leaderOut_ecostN _ _ _ hℓ hb (fun N' hN' => lrAttempt_ecostN_le _ _ hℓ hb (fun N'' hN'' => ?_)
    (fun N'' hN'' y => ?_) hN') 0 S.R hN
  · rw [sTopAtt_ecostN hf H S.Q hτ g N'' hb]
    have hN3 : complSeq sC⁻¹ √(1 - sC⁻¹ ^ 2) N'' ∈ noiseN3 := complSeq_mem_noiseN3 hN'' sC_mix.le
    have hZ : Measurable (sZ k G θ g) :=
      (measurable_sZ k G).comp (measurable_prodMk_left : Measurable (Prod.mk (θ, g) : Euc D → SPar D × Euc D))
    have hbz : Measurable fun q => octBill (topLoss f θ) (f xo) (sZ k G θ g q) := hb.comp hZ
    refine sChain_ecostN hf hxo hmin H hG hD HN hk hSm hτ 11 le_rfl hOK hbz (fun q => ?_) (fun q => ?_) hN3
    · have h1 := topLoss_sZ_le (k := k) (G := G) (f := f) (g := g) (inv_comp_of_hyp H) q
      have hc := sC_bounds
      unfold octBill
      rw [← ENNReal.ofReal_mul (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hc0 : sC ≠ 0 := sC_pos.ne'
      have e : sC * (sLoss k G f θ g q - f xo / sC) = sPsi k G f θ g q - f xo := by
        unfold sLoss
        field_simp
      linarith
    · have h2 := topLoss_sZ_le_crude hf H g q
      unfold octBill
      exact ENNReal.ofReal_le_ofReal (by linarith)
  · refine (bbTest_ecostN_le (sTopVP D G S) measurable_sTopLam (measurableSet_sTopLead k G) hℓ hb hn
      (fun Nz hNz => geomVP_not_good_le hm hw0 hNz) hN'' (θ, g) y).trans ?_
    by_cases hy : y ∈ sTopLead k G (θ, g)
    · rw [Set.indicator_of_mem hy]
      have hxb := topLoss_le_ball hf H hy.1
      have hl1 := fxo_add_le_lam hf hxo hmin H
      have hh1 := topH1_nonneg (D := D) hG
      have hxv : topLoss f θ y - f xo ≤ topLoss f θ y - sTopLam (θ, g) + (θ.2.1 - f xo) := by
        show _ ≤ topLoss f θ y - θ.2.1 + (θ.2.1 - f xo)
        exact le_of_eq (by ring)
      have hc0 : 0 ≤ topKappa2 D * G + (θ.2.1 - f xo) := by
        have := mul_pos HN.kappa2 hG
        linarith
      exact geomVP_bill_le hm.le hw0 hxv hxb hc0 _
    · rw [Set.indicator_of_notMem hy]
      exact zero_le

end Top

end BcoDim.Oct30.Count
