/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Learner.Mod

@[expose] public section

/-!
# Lemma 4.3 of the paper: the expected physical regret of the anchor's learner

The run of `A(1/2, d^{1/2})` on `φ = (2/5) e`, `e = ext f`, with noise `(2/5) Z`, plays `X_t` and is billed
`c(X_t) = f(retr X_t) - f(x_o)`. Three facts on the cost:
* `0 ≤ c(x) ≤ 2`, both points lying in the unit ball, where `f` is `1`-Lipschitz (`cost_le_two`);
* `c(x) ≤ (5/2)(φ(x) - φ(x_o))`, since `e ≥ f ∘ retr` (`le_ext`, the radial term `β ≥ 0`) and `e(x_o) = f(x_o)`
  (`cost_le_phi`);
* `x_o` minimises `φ` on `ℝ^d` (`anchorLoss_min`), so `ρ_{x_o} = 0` and Theorem 4.2 of the paper applies at `v = x_o`.
The mean cost of round `t` given the past is `g(s_t) = E_W c(μ_t + A_t W)` (the freezing lemma,
`integral_frozen_eq`), and `g(s) ≤ 2`, `g(s) ≤ (5/2)(F(s) - φ(x_o))`. On the event of Theorem 4.2 of the paper, item 2
at `t = T` gives `η Σ_{t<T} (F_t - φ(x_o)) < F_max`, so `Σ_t g(s_t) ≤ (5/2) F_max/η`; off it `Σ_t g(s_t) ≤ 2T`, on an
event of probability at most `6/T`. In expectation, `E Σ_t c(X_t) ≤ (5/2) F_max/η + 2T · 6/T`.
-/

open MeasureTheory ProbabilityTheory Real Finset Metric
open scoped RealInnerProductSpace ENNReal NNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Anchor

open BcoDim.Width

variable {d : ℕ}

/-! ## The retraction and the radial extension -/

theorem norm_retr_le_one (x : Euc d) : ‖retr x‖ ≤ 1 := by
  have hm : 0 < max 1 ‖x‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [retr, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hm.le), inv_mul_le_iff₀ hm, mul_one]
  exact le_max_right _ _

theorem retr_mem_ball (x : Euc d) : retr x ∈ closedBall (0 : Euc d) 1 :=
  mem_closedBall_zero_iff.2 (norm_retr_le_one x)

theorem continuous_retr_map : Continuous (retr : Euc d → Euc d) :=
  ((continuous_const.max continuous_norm).inv₀ fun _ => ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _))).smul
    continuous_id

/-- `f(retr x) ≤ e(x)`: the radial term `β(max 1 |x|)` is nonnegative. -/
theorem le_ext (f : Euc d → ℝ) (x : Euc d) : f (retr x) ≤ ext f x := by
  unfold Bandit.ext betaR
  have h1 : 1 ≤ max 1 ‖x‖ := le_max_left _ _
  have h2 : 0 ≤ (max 1 ‖x‖ - 1) ^ 2 / (2 * max 1 ‖x‖) := div_nonneg (sq_nonneg _) (by linarith)
  linarith

/-- `e = f` on the unit ball. -/
theorem ext_of_norm_le (f : Euc d → ℝ) {x : Euc d} (hx : ‖x‖ ≤ 1) : ext f x = f x := by
  have hm : max 1 ‖x‖ = 1 := max_eq_left hx
  norm_num [Bandit.ext, retr, betaR, hm]

/-- The play of a state as a continuous function of the tuple of the state and the randomness of the round. -/
theorem continuous_play_tup : Continuous (fun a : Tup d × (Euc d × ℝ) => (ofTup a.1).play a.2.1) := by
  simp only [LGState.play, ofTup]
  exact continuous_fst.fst.add (continuous_fst.snd.fst.clm_apply continuous_snd.fst)

/-! ## The loss the learner reads -/

section Loss

variable {f : Euc d → ℝ}

theorem anchorLoss_convex (hR : RadialExtFacts) (hf : f ∈ LossB d) : ConvexOn ℝ Set.univ (anchorLoss f) := by
  have h := ConvexOn.smul (by norm_num : (0 : ℝ) ≤ 2 / 5) (hR d f hf).2.1
  unfold anchorLoss
  simpa only [smul_eq_mul] using h

theorem anchorLoss_lip (hR : RadialExtFacts) (hf : f ∈ LossB d) : LipschitzWith 1 (anchorLoss f) := by
  have h := (hR d f hf).2.2.1
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h1 := h.dist_le_mul x y
  have e : ((5 / 2 : ℝ≥0) : ℝ) = 5 / 2 := by rw [NNReal.coe_div]; norm_num
  rw [e, Real.dist_eq] at h1
  simp only [anchorLoss, Real.dist_eq, NNReal.coe_one, one_mul]
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
  linarith

variable {xo : Euc d} (hxo : xo ∈ closedBall (0 : Euc d) 1)
  (hmin : ∀ x ∈ closedBall (0 : Euc d) 1, f xo ≤ f x)
include hxo hmin

/-- `x_o` minimises `φ = (2/5) e` on `ℝ^d`. -/
theorem anchorLoss_min (x : Euc d) : anchorLoss f xo ≤ anchorLoss f x := by
  have h1 := le_ext f x
  have h2 := hmin _ (retr_mem_ball x)
  have h3 := ext_of_norm_le f (mem_closedBall_zero_iff.1 hxo)
  simp only [anchorLoss]
  rw [h3]
  linarith

omit hmin in
/-- The cost of a play is at most `2`. -/
theorem cost_le_two (hf : f ∈ LossB d) (x : Euc d) : f (retr x) - f xo ≤ 2 := by
  have h := hf.2.dist_le_mul (retr x) (retr_mem_ball x) xo hxo
  rw [Real.dist_eq, NNReal.coe_one, one_mul] at h
  have h2 : dist (retr x) xo ≤ 2 := by
    calc dist (retr x) xo ≤ ‖retr x‖ + ‖xo‖ := dist_le_norm_add_norm _ _
      _ ≤ 1 + 1 := add_le_add (norm_retr_le_one x) (mem_closedBall_zero_iff.1 hxo)
      _ = 2 := by norm_num
  linarith [le_abs_self (f (retr x) - f xo)]

omit hxo in
theorem cost_nonneg (x : Euc d) : 0 ≤ f (retr x) - f xo := sub_nonneg.2 (hmin _ (retr_mem_ball x))

omit hmin in
/-- The cost of a play is at most `(5/2)(φ(x) - φ(x_o))`. -/
theorem cost_le_phi (x : Euc d) : f (retr x) - f xo ≤ 5 / 2 * (anchorLoss f x - anchorLoss f xo) := by
  have h1 := le_ext f x
  have h3 := ext_of_norm_le f (mem_closedBall_zero_iff.1 hxo)
  simp only [anchorLoss]
  rw [h3]
  linarith

/-- The mean cost of a cloud is at most `2` and at most `(5/2)(F(s) - φ(x_o))`. -/
theorem cloudCost_le (hR : RadialExtFacts) (hf : f ∈ LossB d) (s : LGState d) :
    Integrable (fun w => f (retr (s.play w)) - f xo) (gam d) ∧
    ∫ w, (f (retr (s.play w)) - f xo) ∂(gam d) ≤ 2 ∧
    ∫ w, (f (retr (s.play w)) - f xo) ∂(gam d) ≤ 5 / 2 * (cloudMean (anchorLoss f) s - anchorLoss f xo) := by
  have hc : Continuous fun x : Euc d => f (retr x) - f xo :=
    (hf.2.continuousOn.comp_continuous continuous_retr_map retr_mem_ball).sub continuous_const
  have hp : Continuous fun w : Euc d => s.play w := by
    simp only [LGState.play]
    fun_prop
  have hint : Integrable (fun w => f (retr (s.play w)) - f xo) (gam d) :=
    Integrable.of_bound (hc.comp hp).aestronglyMeasurable 2 (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [cost_nonneg hmin (s.play w)], cost_le_two hxo hf _⟩)
  have hφi : Integrable (fun w => anchorLoss f (s.play w)) (gam d) :=
    integrable_lip_play (anchorLoss_lip hR hf) s.mu s.A
  refine ⟨hint, ?_, ?_⟩
  · calc ∫ w, (f (retr (s.play w)) - f xo) ∂(gam d) ≤ ∫ _w, (2 : ℝ) ∂(gam d) :=
          integral_mono hint (integrable_const _) fun w => cost_le_two hxo hf _
      _ = 2 := by simp only [integral_const, probReal_univ, one_smul]
  · calc ∫ w, (f (retr (s.play w)) - f xo) ∂(gam d)
        ≤ ∫ w, 5 / 2 * (anchorLoss f (s.play w) - anchorLoss f xo) ∂(gam d) :=
          integral_mono hint ((hφi.sub (integrable_const _)).const_mul _) fun w => cost_le_phi hxo _
      _ = 5 / 2 * (cloudMean (anchorLoss f) s - anchorLoss f xo) := by
          rw [integral_const_mul, integral_sub hφi (integrable_const _), integral_const, probReal_univ, one_smul]
          rfl

end Loss

/-! ## The freezing identity -/

/-- For a bounded function of the past and of the randomness of round `t`, measurable for `F t ⊗ B`: both it and
its frozen mean are integrable, and they have the same integral. -/
theorem integral_frozen_eq {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω) (t : ℕ)
    {g : Ω × (Euc d × ℝ) → ℝ} (hg : Measurable[(G.F t).prod inferInstance] g) {B : ℝ} (hB : ∀ x, |g x| ≤ B) :
    Integrable (fun ω => g (ω, LGSettingWN.U G t ω)) G.P ∧
      Integrable (fun ω => ∫ q, g (ω, q) ∂(nuN d (G.N t))) G.P ∧
      ∫ ω, g (ω, LGSettingWN.U G t ω) ∂G.P = ∫ ω, ∫ q, g (ω, q) ∂(nuN d (G.N t)) ∂G.P := by
  have := G.isProb
  have hgU : Measurable[G.F (t + 1)] (fun ω => g (ω, LGSettingWN.U G t ω)) :=
    measurable_frozen_vec (F := G.F) (LGSettingWN.measurable_U G t) hg
  have hint : Integrable (fun ω => g (ω, LGSettingWN.U G t ω)) G.P :=
    Integrable.of_bound (hgU.mono (G.F.le _) le_rfl).aestronglyMeasurable B
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hB _)
  have hfr := Conc.condExp_freeze (G.F.le t) ((LGSettingWN.measurable_U G t).mono (G.F.le (t + 1)) le_rfl)
    (LGSettingWN.indep_U G t) hg.stronglyMeasurable hint
  have hgi : Integrable (fun ω => ∫ u, g (ω, u) ∂(G.P.map (LGSettingWN.U G t))) G.P :=
    integrable_condExp.congr hfr
  rw [LGSettingWN.map_U] at hgi hfr
  refine ⟨hint, hgi, ?_⟩
  rw [← integral_condExp (G.F.le t), integral_congr_ae hfr]

/-! ## Lemma 4.3 of the paper -/

/-- **Lemma 4.3 of the paper**, on explicit hypotheses. -/
theorem reg_core (hR : RadialExtFacts) {k : LGConst} (hk : k.Valid) {T : ℕ} (hd : 1 ≤ d) (hT : 2 ≤ T)
    (hs : (anchorPar k d T).SizeOK) {f : Euc d → ℝ} (hf : f ∈ LossB d) {xo : Euc d}
    (hxo : xo ∈ closedBall (0 : Euc d) 1) (hmin : ∀ x ∈ closedBall (0 : Euc d) 1, f xo ≤ f x)
    {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω) :
    Integrable (fun ω => ∑ t ∈ range T,
      (f (retr ((anchorPar k d T).runPlay (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω) t)) - f xo)) G.P ∧
    ∫ ω, ∑ t ∈ range T,
      (f (retr ((anchorPar k d T).runPlay (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω) t)) - f xo) ∂G.P
      ≤ (5 / 2) * ((anchorPar k d T).Fmax / (anchorPar k d T).eta) + 12 := by
  have hb : Blk k d T := blk_of_p1Step p1Step hk hd hT hs
  have := G.isProb
  have heta := hb.eta_pos
  have hF := hb.Fmax_pos
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have hφL := anchorLoss_lip hR hf
  have hxo1 : ‖xo‖ ≤ 1 := mem_closedBall_zero_iff.1 hxo
  have hxod : ‖xo‖ ≤ √(d : ℝ) := hxo1.trans (Real.one_le_sqrt.2 (by exact_mod_cast hd))
  have hrho : ∀ x, (anchorPar k d T).eta * T * (anchorLoss f xo - anchorLoss f x) ≤
      9.9 * (anchorPar k d T).Fmax := by
    intro x
    have h1 : anchorLoss f xo - anchorLoss f x ≤ 0 := sub_nonpos.2 (anchorLoss_min hxo hmin x)
    have h2 : 0 ≤ (anchorPar k d T).eta * T := by positivity
    exact (mul_nonpos_of_nonneg_of_nonpos h2 h1).trans (by linarith)
  have hmod := theoremMODN k hk d T hd hT hs (anchorLoss f) (anchorLoss_convex hR hf) hφL xo hxod hrho (2 / 5)
    (by norm_num) (by norm_num) Ω G
  set bad := {ω | ¬ ModGood (anchorPar k d T) (anchorLoss f) (2 / 5) xo (G.wseq ω) (G.zseq ω)} with hbad
  set B' := toMeasurable G.P bad with hB'
  have hB'm : MeasurableSet B' := measurableSet_toMeasurable _ _
  have hPB : G.P.real B' ≤ 6 / T := by
    rw [measureReal_def, hB', measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hmod
  -- the cost of round `t`, frozen
  set g : ℕ → Ω × (Euc d × ℝ) → ℝ := fun t x =>
    f (retr (((anchorPar k d T).run (anchorLoss f) (2 / 5) (G.wseq x.1) (G.zseq x.1) t).play x.2.1)) - f xo
    with hg
  have hc : Continuous fun x : Euc d => f (retr x) - f xo :=
    (hf.2.continuousOn.comp_continuous continuous_retr_map retr_mem_ball).sub continuous_const
  have hgm : ∀ t, Measurable[(G.F t).prod inferInstance] (g t) := by
    intro t
    have hst := runMeasN k d T (anchorLoss f) hφL.continuous (2 / 5) Ω G t
    have hΦ : Measurable (fun a : Tup d × (Euc d × ℝ) => f (retr ((ofTup a.1).play a.2.1)) - f xo) :=
      (hc.comp continuous_play_tup).measurable
    exact measurable_frozen_state hst hΦ
  have hgB : ∀ t x, |g t x| ≤ 2 := fun t x => by
    rw [abs_le]
    exact ⟨by linarith [cost_nonneg hmin (((anchorPar k d T).run (anchorLoss f) (2 / 5) (G.wseq x.1)
      (G.zseq x.1) t).play x.2.1)], cost_le_two hxo hf _⟩
  have hfr := fun t => integral_frozen_eq G t (hgm t) (hgB t)
  have hterm : ∀ t, (fun ω => f (retr ((anchorPar k d T).runPlay (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω) t))
      - f xo) = fun ω => g t (ω, LGSettingWN.U G t ω) := fun t => rfl
  -- the frozen mean of round `t` as a mean over the cloud
  have hmean : ∀ t ω, ∫ q, g t (ω, q) ∂(nuN d (G.N t)) =
      ∫ w, (f (retr (((anchorPar k d T).run (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω) t).play w)) - f xo)
        ∂(gam d) := fun t ω =>
    integral_nu_fstN (G.N t) (fun w => f (retr (((anchorPar k d T).run (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω)
      t).play w)) - f xo)
  have hint_sum : Integrable (fun ω => ∑ t ∈ range T,
      (f (retr ((anchorPar k d T).runPlay (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω) t)) - f xo)) G.P :=
    integrable_finsetSum _ fun t _ => by rw [hterm t]; exact (hfr t).1
  refine ⟨hint_sum, ?_⟩
  -- the pathwise bound on the frozen means
  have hpath : ∀ ω, ∑ t ∈ range T, ∫ q, g t (ω, q) ∂(nuN d (G.N t)) ≤
      (5 / 2) * ((anchorPar k d T).Fmax / (anchorPar k d T).eta) + 2 * T * B'.indicator 1 ω := by
    intro ω
    have hFe : 0 ≤ (5 / 2) * ((anchorPar k d T).Fmax / (anchorPar k d T).eta) := by positivity
    by_cases hω : ω ∈ B'
    · have hi : B'.indicator (1 : Ω → ℝ) ω = 1 := by simp [Set.indicator, hω]
      rw [hi]
      calc ∑ t ∈ range T, ∫ q, g t (ω, q) ∂(nuN d (G.N t)) ≤ ∑ _t ∈ range T, (2 : ℝ) := by
            refine sum_le_sum fun t _ => ?_
            rw [hmean]
            exact (cloudCost_le hxo hmin hR hf _).2.1
        _ = 2 * T := by rw [sum_const, card_range, nsmul_eq_mul]; ring
        _ ≤ _ := by linarith
    · have hi : B'.indicator (1 : Ω → ℝ) ω = 0 := by simp [Set.indicator, hω]
      rw [hi, mul_zero, add_zero]
      have hgood : ModGood (anchorPar k d T) (anchorLoss f) (2 / 5) xo (G.wseq ω) (G.zseq ω) := by
        by_contra h
        exact hω (subset_toMeasurable _ _ h)
      have h3 := hgood.2.2 T le_rfl
      have hpot : 0 ≤ pot ((anchorPar k d T).run (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω) T) xo := by
        unfold pot
        positivity
      have hsumF : ∑ r ∈ range T, (cloudMean (anchorLoss f)
          ((anchorPar k d T).run (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω) r) - anchorLoss f xo) ≤
          (anchorPar k d T).Fmax / (anchorPar k d T).eta := by
        rw [le_div_iff₀ heta]
        linarith
      calc ∑ t ∈ range T, ∫ q, g t (ω, q) ∂(nuN d (G.N t))
          ≤ ∑ t ∈ range T, 5 / 2 * (cloudMean (anchorLoss f)
              ((anchorPar k d T).run (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω) t) - anchorLoss f xo) := by
            refine sum_le_sum fun t _ => ?_
            rw [hmean]
            exact (cloudCost_le hxo hmin hR hf _).2.2
        _ = 5 / 2 * ∑ t ∈ range T, (cloudMean (anchorLoss f)
              ((anchorPar k d T).run (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω) t) - anchorLoss f xo) := by
            rw [mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hsumF (by norm_num)
  have hind : Integrable (fun ω => 2 * (T : ℝ) * B'.indicator (1 : Ω → ℝ) ω) G.P :=
    ((integrable_const (1 : ℝ)).indicator hB'm).const_mul _
  have hbd_int : Integrable (fun ω => (5 / 2) * ((anchorPar k d T).Fmax / (anchorPar k d T).eta) +
      2 * T * B'.indicator 1 ω) G.P :=
    (integrable_const _).add hind
  calc ∫ ω, ∑ t ∈ range T,
        (f (retr ((anchorPar k d T).runPlay (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω) t)) - f xo) ∂G.P
      = ∑ t ∈ range T, ∫ ω, g t (ω, LGSettingWN.U G t ω) ∂G.P := by
        rw [integral_finsetSum _ fun t _ => by rw [hterm t]; exact (hfr t).1]
        rfl
    _ = ∑ t ∈ range T, ∫ ω, ∫ q, g t (ω, q) ∂(nuN d (G.N t)) ∂G.P := sum_congr rfl fun t _ => (hfr t).2.2
    _ = ∫ ω, ∑ t ∈ range T, ∫ q, g t (ω, q) ∂(nuN d (G.N t)) ∂G.P :=
        (integral_finsetSum _ fun t _ => (hfr t).2.1).symm
    _ ≤ ∫ ω, ((5 / 2) * ((anchorPar k d T).Fmax / (anchorPar k d T).eta) + 2 * T * B'.indicator 1 ω) ∂G.P :=
        integral_mono (integrable_finsetSum _ fun t _ => (hfr t).2.1) hbd_int hpath
    _ = (5 / 2) * ((anchorPar k d T).Fmax / (anchorPar k d T).eta) + 2 * T * G.P.real B' := by
        rw [integral_add (integrable_const _) hind,
          integral_const, probReal_univ, one_smul, integral_const_mul, integral_indicator_one hB'm]
    _ ≤ (5 / 2) * ((anchorPar k d T).Fmax / (anchorPar k d T).eta) + 2 * T * (6 / T) := by
        have := mul_le_mul_of_nonneg_left hPB (by positivity : (0 : ℝ) ≤ 2 * T)
        linarith
    _ = (5 / 2) * ((anchorPar k d T).Fmax / (anchorPar k d T).eta) + 12 := by
        field_simp
        ring

/-- **Lemma 4.3 of the paper** under the noise class N3 (`LemmaREGTN`). -/
theorem lemmaREGTN : LemmaREGTN :=
  fun hR _k hk _d _T hd hT hs _f hf _xo hxo hmin _Ω _ G => reg_core hR hk hd hT hs hf hxo hmin G

end BcoDim.Anchor
