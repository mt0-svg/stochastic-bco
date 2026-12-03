/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.CaseSLevel

@[expose] public section

/-!
# Lemma 7.7 of the paper, Case S: the chain of levels

The levels `0, 1, …, J` of Case S run one after the other at the parameter `(θ, g)`
(`sChainM`): level `0` from the origin, level `j + 1` from `(1 - s) Y` for the output `Y` of level `j` if level `j`
accepted it, else the chain stops with the flag down (`sStepM`). Under every noise of N3, for `J ≤ 11` and levels
whose numbers satisfy `SLevOK`:

* `sChain_failN`: when `u` leads by more than `τ₁`, the chain ends outside the good set of level `J` (flag up,
  `ψ(Y) - λ_t/c_ψ < G''_{J+1}`, `|Y| ≤ ρ_J`) with probability at most the sum over the levels of
  `q^M + 3 M δ_c` (`sLevFail`);
* `sChain_badN`: whatever the direction, it ends with the flag up and `ψ(Y) - λ_t/c_ψ ≥ G''_{J+1}` or `|Y| > ρ_J`
  with probability at most `M_J δ_{c,J}`;
* `sChain_ecostN`: whatever the direction, for a bill `b ≤ c_ψ (ψ - ψ⋆)` capped by `cap`, its bill is at most the sum
  over the levels of `c_ψ` times the bill of a level from a good start (`sLevCost`), plus, for each level after the
  first, `cap` times its number of plays times the probability `M δ_c` that the level before it accepted a bad
  output.
-/

open MeasureTheory Real
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Oct30.Count

open BcoDim.Oct30 BcoDim.Oct30.Machine Anchor

/-- A bill capped by `c` costs at most `c` times the bound on the plays. -/
lemma ecostN_le_bound_mul {X ι α : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace α]
    (M : Machine X ι α) {N : NoiseSeq} {ℓ : X → ℝ} {b : X → ℝ≥0∞} {c : ℝ≥0∞} (hb : ∀ x, b x ≤ c) (i : ι) :
    M.ecostN N ℓ b i ≤ M.bound * c := by
  unfold ecostN
  have h : ∀ p : M.Ω × (ℕ → ℝ), M.cost ℓ b (M.init i p.1) p.2 ≤ M.bound * c := by
    intro p
    unfold cost
    calc _ ≤ ∑ _t ∈ Finset.range M.bound, c := by
          refine Finset.sum_le_sum fun t _ => ?_
          by_cases h : M.traj ℓ (M.init i p.1) p.2 t ∈ M.haltᶜ
          · rw [Set.indicator_of_mem h]
            exact hb _
          · rw [Set.indicator_of_notMem h]
            exact zero_le
      _ = M.bound * c := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ∫⁻ p, M.cost ℓ b (M.init i p.1) p.2 ∂M.PN N ≤ ∫⁻ _, (M.bound * c : ℝ≥0∞) ∂M.PN N := lintegral_mono h
    _ = M.bound * c := by rw [lintegral_const, measure_univ, mul_one]

variable {D : ℕ}

lemma measurableSet_sUp : MeasurableSet {p : SPar D × (Bool × Euc D) | p.2.1 = true} :=
  (measurableSet_singleton true).preimage measurable_snd.fst

/-- The step to a level: from `((θ, g), (b, Y))`, the level from `(1 - s) Y` if the flag `b` is up, else the stop
`(false, Y)`. -/
noncomputable def sStepM (Lv : Machine (Euc D) (SPar D × Euc D) (Bool × Euc D)) :
    Machine (Euc D) (SPar D × (Bool × Euc D)) (Bool × Euc D) :=
  condM (Lv.comap (fun p : SPar D × (Bool × Euc D) => (p.1, (1 - sS) • p.2.2))
      (measurable_fst.prodMk ((continuous_const_smul (1 - sS)).measurable.comp measurable_snd.snd)))
    (Machine.pure (fun p : SPar D × (Bool × Euc D) => (false, p.2.2)) (measurable_const.prodMk measurable_snd.snd))
    measurableSet_sUp

section Step

variable (Lv : Machine (Euc D) (SPar D × Euc D) (Bool × Euc D)) {ℓ : Euc D → ℝ} (hℓ : Measurable ℓ)
  {b : Euc D → ℝ≥0∞} (N : NoiseSeq) {p : SPar D × (Bool × Euc D)}

include hℓ in
lemma sStepM_olawN_up (hp : p.2.1 = true) :
    (sStepM Lv).olawN N ℓ p = Lv.olawN N ℓ (p.1, (1 - sS) • p.2.2) := by
  have hp' : p ∈ {p : SPar D × (Bool × Euc D) | p.2.1 = true} := hp
  rw [sStepM, olawN_condM_of_mem _ _ measurableSet_sUp hℓ N hp', olawN_comap]

include hℓ in
lemma sStepM_olawN_down (hp : ¬ p.2.1 = true) : (sStepM Lv).olawN N ℓ p = Measure.dirac (false, p.2.2) := by
  have hp' : p ∉ {p : SPar D × (Bool × Euc D) | p.2.1 = true} := hp
  rw [sStepM, olawN_condM_of_not_mem _ _ measurableSet_sUp hℓ N hp', olawN_pure]

include hℓ in
lemma sStepM_ecostN_up (hb : Measurable b) (hp : p.2.1 = true) :
    (sStepM Lv).ecostN N ℓ b p = Lv.ecostN N ℓ b (p.1, (1 - sS) • p.2.2) := by
  have hp' : p ∈ {p : SPar D × (Bool × Euc D) | p.2.1 = true} := hp
  rw [sStepM, ecostN_condM_of_mem _ _ measurableSet_sUp hℓ hb N hp', ecostN_comap]

include hℓ in
lemma sStepM_ecostN_down (hb : Measurable b) (hp : ¬ p.2.1 = true) : (sStepM Lv).ecostN N ℓ b p = 0 := by
  have hp' : p ∉ {p : SPar D × (Bool × Euc D) | p.2.1 = true} := hp
  rw [sStepM, ecostN_condM_of_not_mem _ _ measurableSet_sUp hℓ hb N hp', ecostN_pure]

end Step

/-- **The chain of levels `0` to `J`** at the parameter `(θ, g)`. -/
noncomputable def sChainM (k : LGConst) (C : ℝ) (a : ℕ) (G : ℝ) (Q : ℕ → SLevPar D)
    (hτ : ∀ j, 0 < (sP k C a D G j).τ0) : ℕ → Machine (Euc D) (SPar D) (Bool × Euc D)
  | 0 => (sLevM k C a G (Q 0) 0 (hτ 0)).comap (fun p => (p, 0)) (measurable_id.prodMk measurable_const)
  | j + 1 => Machine.bind (sChainM k C a G Q hτ j) (sStepM (sLevM k C a G (Q (j + 1)) (j + 1) (hτ (j + 1))))

/-- The conditions on the numbers of level `j`, for the stage error `p_st`, the oracle error `δ_L` and the Markov
level `a`. -/
structure SLevOK (k : LGConst) (C : ℝ) (a : ℕ) (G : ℝ) (Q : SLevPar D) (j : ℕ) (pst δL a' : ℝ) : Prop where
  regime : Regime (sP k C a D G j)
  stage : ∀ (φ : Euc D → ℝ) (ψs : ℝ) (Kout : Set (Euc D)), StageFrame (sP k C a D G j) φ ψs Kout →
    StageSpecN (sP k C a D G j) pst φ ψs Kout Q.St
  hT : 1 ≤ Q.T
  hB : ∀ Φ ∈ LossB D, ∀ N ∈ noiseN3, Q.B.elvalN N (physOracle Φ) (physBill Φ) Q.T () ≤
    ENNReal.ofReal (topKappa3 D * (sGj D G j / sC) / (80 * bbC f2cE) * Q.T)
  hw0 : 0 < Q.w0
  hm : 0 < Q.m
  hwL : 2 * (Q.w0 / 2 ^ Q.Lt) ≤ topKappa3 D * (sGj D G j / sC) / sC
  hδL : (1 / 4 : ℝ) ^ Q.R + 6 * Q.R * ((Q.Lt + 1) * exp (-Q.m / 2)) ≤ δL
  hwc0 : 0 < Q.wc
  hmc : 0 < Q.mc
  hwc : 2 * (Q.wc / 2 ^ Q.Lc) ≤ 0.15 * (sGj D G (j + 1) / sC)
  hρ : sD0 k D G + (4.75 * sDj k D G j + √(200 * a') * sR1 k C a D G) ≤ Q.ρ
  hq : (sP k C a D G j).K * ENNReal.ofReal pst + (sP k C a D G j).Ntot * ENNReal.ofReal δL +
    ENNReal.ofReal (0.34 / a') ≤ 1

/-- The failure of level `j` from a good start, `q^M + 3 M δ_c`. -/
noncomputable def sLevFail (k : LGConst) (C : ℝ) (a : ℕ) (G : ℝ) (Q : SLevPar D) (j : ℕ) (pst δL a' : ℝ) :
    ℝ≥0∞ :=
  ((sP k C a D G j).K * ENNReal.ofReal pst + (sP k C a D G j).Ntot * ENNReal.ofReal δL +
    ENNReal.ofReal (0.34 / a')) ^ Q.M + 2 * Q.M * sDc Q + Q.M * sDc Q

/-- The bill of level `j` from a good start, in the currency `ψ - ψ⋆`. -/
noncomputable def sLevCost (k : LGConst) (C : ℝ) (a : ℕ) (G : ℝ) (Q : SLevPar D) (j : ℕ) (θ : TopParam D)
    (fs pst δL : ℝ) : ℝ≥0∞ :=
  Q.M * (octCostB (sP k C a D G j) pst δL
      (sOCo k G Q.toSOctPar j θ fs (topKappa3 D * (sGj D G j / sC) / (80 * bbC f2cE))) + sLCt D G Q j θ fs)

/-- The good outputs of level `j`: flag up, `ψ(Y) - λ_t/c_ψ < G''_{j+1}`, `|Y| ≤ ρ`. -/
def sGood (k : LGConst) (G : ℝ) (f : Euc D → ℝ) (θ : TopParam D) (g : Euc D) (Q : SLevPar D) (j : ℕ) :
    Set (Bool × Euc D) :=
  {o | o.1 = true ∧ sLoss k G f θ g o.2 - sLam (θ, g) < sGj D G (j + 1) / sC ∧ ‖o.2‖ ≤ Q.ρ}

/-- The bad outputs of level `j`: flag up, `ψ(Y) - λ_t/c_ψ ≥ G''_{j+1}` or `|Y| > ρ`. -/
def sBadIn (k : LGConst) (G : ℝ) (f : Euc D → ℝ) (θ : TopParam D) (g : Euc D) (Q : SLevPar D) (j : ℕ) :
    Set (Bool × Euc D) :=
  {o | o.1 = true ∧ (sGj D G (j + 1) / sC ≤ sLoss k G f θ g o.2 - sLam (θ, g) ∨ Q.ρ < ‖o.2‖)}

section Chain

variable {k : LGConst} {C : ℝ} {a : ℕ} {G : ℝ} {f : Euc D → ℝ} {xo : Euc D} {θ : TopParam D} {g : Euc D}
  (hf : f ∈ LossB D) (hxo : xo ∈ Metric.closedBall (0 : Euc D) 1)
  (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) (H : FaLeaderHyp k C a G f xo θ)
  (hG : 0 < G) (hD : 1 ≤ D) (HN : CaseSNum D G) (hk : k.Valid) (hSm : LemmaSmoothPhi)

lemma measurableSet_sGood (hℓ : Measurable (sLoss k G f θ g)) (Q : SLevPar D) (j : ℕ) :
    MeasurableSet (sGood k G f θ g Q j) :=
  ((measurableSet_singleton true).preimage measurable_fst).inter
    ((measurableSet_lt ((hℓ.comp measurable_snd).sub_const _) measurable_const).inter
      (measurableSet_le measurable_snd.norm measurable_const))

lemma measurableSet_sBadIn (hℓ : Measurable (sLoss k G f θ g)) (Q : SLevPar D) (j : ℕ) :
    MeasurableSet (sBadIn k G f θ g Q j) :=
  ((measurableSet_singleton true).preimage measurable_fst).inter
    ((measurableSet_le measurable_const ((hℓ.comp measurable_snd).sub_const _)).union
      (measurableSet_lt measurable_const measurable_snd.norm))

include hf hxo hmin H hG hD HN hk hSm in
/-- **The failure of level `j`** when `u` leads, from a start within `(1 + √2) D_j` of `v = cV` at smoothed value
`ψ⋆ + 1.025 G''_j`: it ends outside its good set with probability at most `q^M + 3 M δ_c`. -/
theorem sLev_failN {Q : SLevPar D} {j : ℕ} (hj : j ≤ 11) {pst δL a' : ℝ} (hO : SLevOK k C a G Q j pst δL a')
    (hu : 3 * G / 80 < ⟪g, topComp xo θ⟫) (hg : g ∈ topDir θ) {x0 : Euc D}
    (hx0d : ‖x0 - cV G sS xo θ g‖ ≤ (1 + √2) * sDj k D G j)
    (hx0v : smoothed (sLoss k G f θ g) sS x0 ≤ f xo / sC + 1.025 * (sGj D G j / sC))
    (hτ : 0 < (sP k C a D G j).τ0) (ha : 0 < a') (ha4 : a' ≤ 2 / 5) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (sLevM k C a G Q j hτ).olawN N (sLoss k G f θ g) ((θ, g), x0) (sGood k G f θ g Q j)ᶜ ≤
      sLevFail k C a G Q j pst δL a' := by
  have hsub : (sGood k G f θ g Q j)ᶜ ⊆ {o | o.1 = false} ∪ sBadIn k G f θ g Q j := by
    intro o ho
    by_cases h1 : o.1 = true
    · refine Or.inr ⟨h1, ?_⟩
      by_contra h
      exact ho ⟨h1, not_le.1 fun h' => h (Or.inl h'), not_lt.1 fun h' => h (Or.inr h')⟩
    · exact Or.inl (Bool.eq_false_iff.2 h1)
  have hS := sLev_stopN hf hxo hmin H hG hD HN hk hj hSm Q hO.regime hO.stage hO.hT hO.hB hO.hw0 hO.hm hO.hwL
    hO.hδL hO.hwc0 hO.hmc hO.hwc hu hg hx0d hx0v hτ ha ha4 hO.hρ hO.hq hN
  have hB := sLev_badInN (θ := θ) (g := g) hf H hG hD Q hO.hwc0 hO.hmc hO.hwc hτ x0 hN
  calc _ ≤ (sLevM k C a G Q j hτ).olawN N (sLoss k G f θ g) ((θ, g), x0)
        ({o | o.1 = false} ∪ sBadIn k G f θ g Q j) := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add hS hB

variable {Q : ℕ → SLevPar D} (hτ : ∀ j, 0 < (sP k C a D G j).τ0)

include hf H hG hD in
/-- **The bad outputs of the chain**, whatever the direction: flag up and `ψ(Y) - λ_t/c_ψ ≥ G''_{J+1}` or
`|Y| > ρ_J` with probability at most `M_J δ_{c,J}`. -/
theorem sChain_badN (J : ℕ) (hc : 0 < (Q J).wc ∧ 0 < (Q J).mc ∧
      2 * ((Q J).wc / 2 ^ (Q J).Lc) ≤ 0.15 * (sGj D G (J + 1) / sC)) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (sChainM k C a G Q hτ J).olawN N (sLoss k G f θ g) (θ, g) (sBadIn k G f θ g (Q J) J) ≤
      (Q J).M * sDc (Q J) := by
  have hℓ : Measurable (sLoss k G f θ g) := measurable_sLoss hf H hG hD
  cases J with
  | zero =>
    rw [sChainM, olawN_comap]
    exact sLev_badInN hf H hG hD (Q 0) hc.1 hc.2.1 hc.2.2 (hτ 0) 0 hN
  | succ J =>
    rw [sChainM]
    refine (olawN_bind_apply_le _ _ shiftClosed_noiseN3 hℓ (θ, g) (measurableSet_sBadIn hℓ _ _)
      (g := fun _ => ((Q (J + 1)).M : ℝ≥0∞) * sDc (Q (J + 1))) measurable_const (fun N' hN' y => ?_) hN).trans ?_
    · by_cases hy : y.1 = true
      · rw [sStepM_olawN_up _ hℓ N' (p := ((θ, g), y)) hy]
        exact sLev_badInN hf H hG hD (Q (J + 1)) hc.1 hc.2.1 hc.2.2 (hτ (J + 1)) _ hN'
      · rw [sStepM_olawN_down _ hℓ N' (p := ((θ, g), y)) hy,
          Measure.dirac_apply' _ (measurableSet_sBadIn hℓ _ _), Set.indicator_of_notMem]
        · exact zero_le
        · intro h
          exact Bool.false_ne_true h.1
    · rw [lintegral_const, measure_univ, mul_one]

include hf hxo hmin H hG hD HN hk hSm in
/-- **The failure of the chain** when `u` leads by more than `τ₁`: it ends outside the good set of level `J` with
probability at most the sum over the levels `j ≤ J` of `q_j^{M_j} + 3 M_j δ_{c,j}`. -/
theorem sChain_failN {pst δL : ℕ → ℝ} {a' : ℝ} (ha : 0 < a') (ha4 : a' ≤ 2 / 5)
    (hu : 3 * G / 80 < ⟪g, topComp xo θ⟫) (hg : g ∈ topDir θ) (J : ℕ) (hJ : J ≤ 11)
    (hOK : ∀ j ≤ J, SLevOK k C a G (Q j) j (pst j) (δL j) a')
    (hnext : ∀ j < J, (Q j).ρ + sD0 k D G ≤ (1 + √2) * sDj k D G (j + 1)) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (sChainM k C a G Q hτ J).olawN N (sLoss k G f θ g) (θ, g) (sGood k G f θ g (Q J) J)ᶜ ≤
      ∑ j ∈ Finset.range (J + 1), sLevFail k C a G (Q j) j (pst j) (δL j) a' := by
  have hℓ : Measurable (sLoss k G f θ g) := measurable_sLoss hf H hG hD
  induction J generalizing N with
  | zero =>
    rw [sChainM, olawN_comap]
    simp only [zero_add, Finset.sum_range_one]
    exact sLev_failN hf hxo hmin H hG hD HN hk hSm (Nat.zero_le 11) (hOK 0 le_rfl) hu hg
      (sStart_dist_zero hf hxo hmin H hG hD HN hk hu hg) (sStart_zero hf H hG hD HN) (hτ 0) ha ha4 hN
  | succ J ih =>
    rw [sChainM]
    have hGd := measurableSet_sGood hℓ (Q J) J
    refine (olawN_bind_apply_le _ _ shiftClosed_noiseN3 hℓ (θ, g) (measurableSet_sGood hℓ _ _).compl
      (g := fun y => (sGood k G f θ g (Q J) J)ᶜ.indicator 1 y + sLevFail k C a G (Q (J + 1)) (J + 1) (pst (J + 1))
        (δL (J + 1)) a') ((measurable_one.indicator hGd.compl).add measurable_const) (fun N' hN' y => ?_)
      hN).trans ?_
    · by_cases hy : y ∈ sGood k G f θ g (Q J) J
      · rw [sStepM_olawN_up _ hℓ N' (p := ((θ, g), y)) hy.1, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hy), zero_add]
        exact sLev_failN hf hxo hmin H hG hD HN hk hSm hJ (hOK (J + 1) le_rfl) hu hg
          (sStart_dist hf hxo hmin H hG hD HN hk hu hg hy.2.2 (hnext J (Nat.lt_succ_self J)))
          (sStart_next hf hxo hmin H hG hD HN hJ hy.2.1) (hτ (J + 1)) ha ha4 hN'
      · rw [Set.indicator_of_mem hy, Pi.one_apply]
        exact prob_le_one.trans le_self_add
    · rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_indicator_one hGd.compl, Finset.sum_range_succ]
      gcongr
      exact ih (by omega) (fun j hj => hOK j (by omega)) (fun j hj => hnext j (by omega)) hN

include hf hxo hmin H hG hD HN hk hSm in
/-- **The bill of the chain**, whether or not `u` leads, for a bill `b ≤ c_ψ (ψ - ψ⋆)` capped by `cap`: the sum over
the levels `j ≤ J` of `c_ψ` times the bill of level `j` from a good start, plus, for each `j < J`, `cap` times the
plays of level `j + 1` times `M_j δ_{c,j}`. -/
theorem sChain_ecostN {pst δL : ℕ → ℝ} {a' : ℝ} (J : ℕ) (hJ : J ≤ 11)
    (hOK : ∀ j ≤ J, SLevOK k C a G (Q j) j (pst j) (δL j) a') {b : Euc D → ℝ≥0∞} (hb : Measurable b)
    (hb1 : ∀ y, b y ≤ ENNReal.ofReal sC * octBill (sLoss k G f θ g) (f xo / sC) y) {cap : ℝ≥0∞}
    (hb2 : ∀ y, b y ≤ cap) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (sChainM k C a G Q hτ J).ecostN N (sLoss k G f θ g) b (θ, g) ≤
      ∑ j ∈ Finset.range (J + 1), ENNReal.ofReal sC * sLevCost k C a G (Q j) j θ (f xo) (pst j) (δL j) +
        ∑ j ∈ Finset.range J, (sLevM k C a G (Q (j + 1)) (j + 1) (hτ (j + 1))).bound * cap *
          ((Q j).M * sDc (Q j)) := by
  have hℓ : Measurable (sLoss k G f θ g) := measurable_sLoss hf H hG hD
  have hsC : ENNReal.ofReal sC ≠ ⊤ := ENNReal.ofReal_ne_top
  have hlev : ∀ j ≤ J, ∀ x0 : Euc D, smoothed (sLoss k G f θ g) sS x0 ≤ f xo / sC + 1.2 * (sGj D G j / sC) →
      ∀ N' ∈ noiseN3, (sLevM k C a G (Q j) j (hτ j)).ecostN N' (sLoss k G f θ g) b ((θ, g), x0) ≤
        ENNReal.ofReal sC * sLevCost k C a G (Q j) j θ (f xo) (pst j) (δL j) := by
    intro j hj x0 hx0 N' hN'
    have hO := hOK j hj
    refine (ecostN_mono_bill hb1 _).trans ?_
    rw [ecostN_const_mul_bill hsC]
    gcongr
    exact sLev_ecostN hf hxo hmin H hG hD HN hk (hj.trans hJ) hSm (Q j) hO.regime hO.stage hO.hT hO.hB hO.hw0
      hO.hm hO.hwL hO.hδL hO.hwc0 hO.hmc hx0 (hτ j) hN'
  induction J generalizing N with
  | zero =>
    rw [sChainM, ecostN_comap]
    simp only [zero_add, Finset.sum_range_one, Finset.sum_range_zero, add_zero]
    refine hlev 0 le_rfl 0 ?_ N hN
    have h := sStart_zero hf H hG hD HN (θ := θ) (g := g)
    have := sGpp_pos HN hG 0
    linarith
  | succ J ih =>
    rw [sChainM]
    have hB := measurableSet_sBadIn hℓ (Q J) J
    refine (ecostN_bind_le _ _ shiftClosed_noiseN3 hℓ hb (θ, g)
      (g := fun y => (sBadIn k G f θ g (Q J) J).indicator
          (fun _ => ((sLevM k C a G (Q (J + 1)) (J + 1) (hτ (J + 1))).bound : ℝ≥0∞) * cap) y +
        ENNReal.ofReal sC * sLevCost k C a G (Q (J + 1)) (J + 1) θ (f xo) (pst (J + 1)) (δL (J + 1)))
      ((measurable_const.indicator hB).add measurable_const) (fun N' hN' y => ?_) hN).trans ?_
    · by_cases hy : y.1 = true
      · rw [sStepM_ecostN_up _ hℓ N' (p := ((θ, g), y)) hb hy]
        by_cases hbad : y ∈ sBadIn k G f θ g (Q J) J
        · rw [Set.indicator_of_mem hbad]
          exact (ecostN_le_bound_mul _ hb2 _).trans le_self_add
        · rw [Set.indicator_of_notMem hbad, zero_add]
          have hy1 : y.1 = true := hy
          have hv : sLoss k G f θ g y.2 - sLam (θ, g) < sGj D G (J + 1) / sC := by
            by_contra h
            exact hbad ⟨hy1, Or.inl (not_lt.1 h)⟩
          have hs := sStart_next hf hxo hmin H hG hD HN hJ hv
          have hpos := sGpp_pos HN hG (J + 1)
          exact hlev (J + 1) le_rfl _ (by linarith) N' hN'
      · rw [sStepM_ecostN_down _ hℓ N' (p := ((θ, g), y)) hb hy]
        exact zero_le
    · rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_indicator_const hB]
      have hbad := sChain_badN (g := g) hf H hG hD hτ J
        ⟨(hOK J (by omega)).hwc0, (hOK J (by omega)).hmc, (hOK J (by omega)).hwc⟩ hN
      have hih := ih (by omega) (fun j hj => hOK j (by omega)) hN (fun j hj => hlev j (by omega))
      calc _ ≤ (∑ j ∈ Finset.range (J + 1), ENNReal.ofReal sC * sLevCost k C a G (Q j) j θ (f xo) (pst j) (δL j) +
              ∑ j ∈ Finset.range J, (sLevM k C a G (Q (j + 1)) (j + 1) (hτ (j + 1))).bound * cap *
                ((Q j).M * sDc (Q j))) +
            ((sLevM k C a G (Q (J + 1)) (J + 1) (hτ (J + 1))).bound * cap * ((Q J).M * sDc (Q J)) +
              ENNReal.ofReal sC * sLevCost k C a G (Q (J + 1)) (J + 1) θ (f xo) (pst (J + 1)) (δL (J + 1))) := by
            gcongr
        _ = _ := by
            simp only [Finset.sum_range_succ]
            ring

end Chain

end BcoDim.Oct30.Count
