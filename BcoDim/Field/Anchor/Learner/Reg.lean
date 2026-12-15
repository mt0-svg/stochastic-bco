/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Learner.Reg
public import BcoDim.Field.Anchor.Learner.Mod

@[expose] public section

/-!
# Lemma 3.4 of the paper under a field noise

`lemmaREGTN` of `BcoDim/Anchor/Learner/Reg.lean` on a setting under a field noise (`LGSettingF`). The freezing identity
(`integral_frozen_eqF`) reads the mean of round `t` given the past through the noise law of the round at the sample
point (`LGSettingF.condExp_freezeF`); the cost of round `t` depends on the noise only through the played point, so its
frozen mean is a mean over the cloud (`integral_nu_fstF`), and the proof is that of the N3 file with
`theoremMODF` in place of `theoremMODN`.
-/

open MeasureTheory ProbabilityTheory Real Finset Metric
open scoped RealInnerProductSpace ENNReal NNReal

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Probability

namespace BcoDim.Anchor

open BcoDim.Width

variable {d : ℕ}


/-! ## The freezing identity -/

/-- For a bounded function of the past and of the randomness of round `t`, measurable for `F t ⊗ B`: both it and
its frozen mean are integrable, and they have the same integral. -/
theorem integral_frozen_eqF {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω) (t : ℕ)
    {g : Ω × (Euc d × ℝ) → ℝ} (hg : Measurable[(G.F t).prod inferInstance] g) {B : ℝ} (hB : ∀ x, |g x| ≤ B) :
    Integrable (fun ω => g (ω, G.U t ω)) G.P ∧
      Integrable (fun ω => ∫ q, g (ω, q) ∂(nuF d (G.lawAt t ω))) G.P ∧
      ∫ ω, g (ω, G.U t ω) ∂G.P = ∫ ω, ∫ q, g (ω, q) ∂(nuF d (G.lawAt t ω)) ∂G.P := by
  have := G.isProb
  have hgU : Measurable[G.F (t + 1)] (fun ω => g (ω, G.U t ω)) :=
    measurable_frozen_vec (F := G.F) (G.measurable_U t) hg
  have hint : Integrable (fun ω => g (ω, G.U t ω)) G.P :=
    Integrable.of_bound (hgU.mono (G.F.le _) le_rfl).aestronglyMeasurable B
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hB _)
  have hfr := G.condExp_freezeF t hg.stronglyMeasurable hint
  have hgi : Integrable (fun ω => ∫ q, g (ω, q) ∂(nuF d (G.lawAt t ω))) G.P :=
    integrable_condExp.congr hfr
  refine ⟨hint, hgi, ?_⟩
  rw [← integral_condExp (G.F.le t), integral_congr_ae hfr]

/-! ## Lemma 3.4 of the paper -/

/-- **Lemma 3.4 of the paper**, on explicit hypotheses. -/
theorem reg_coreF (hR : RadialExtFacts) {k : LGConst} (hk : k.Valid) {T : ℕ} (hd : 1 ≤ d) (hT : 2 ≤ T)
    (hs : (anchorPar k d T).SizeOK) {f : Euc d → ℝ} (hf : f ∈ LossB d) {xo : Euc d}
    (hxo : xo ∈ closedBall (0 : Euc d) 1) (hmin : ∀ x ∈ closedBall (0 : Euc d) 1, f xo ≤ f x)
    {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω) :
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
  have hmod := theoremMODF k hk d T hd hT hs (anchorLoss f) (anchorLoss_convex hR hf) hφL xo hxod hrho (2 / 5)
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
    have hst := runMeasF k d T (anchorLoss f) hφL.continuous (2 / 5) Ω G t
    have hΦ : Measurable (fun a : Tup d × (Euc d × ℝ) => f (retr ((ofTup a.1).play a.2.1)) - f xo) :=
      (hc.comp continuous_play_tup).measurable
    exact measurable_frozen_state hst hΦ
  have hgB : ∀ t x, |g t x| ≤ 2 := fun t x => by
    rw [abs_le]
    exact ⟨by linarith [cost_nonneg hmin (((anchorPar k d T).run (anchorLoss f) (2 / 5) (G.wseq x.1)
      (G.zseq x.1) t).play x.2.1)], cost_le_two hxo hf _⟩
  have hfr := fun t => integral_frozen_eqF G t (hgm t) (hgB t)
  have hterm : ∀ t, (fun ω => f (retr ((anchorPar k d T).runPlay (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω) t))
      - f xo) = fun ω => g t (ω, G.U t ω) := fun t => rfl
  -- the frozen mean of round `t` as a mean over the cloud
  have hplay : ∀ s : LGState d, Continuous fun w => f (retr (s.play w)) - f xo := fun s =>
    hc.comp (continuous_const.add (ContinuousLinearMap.continuous _))
  have hmean : ∀ t ω, ∫ q, g t (ω, q) ∂(nuF d (G.lawAt t ω)) =
      ∫ w, (f (retr (((anchorPar k d T).run (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω) t).play w)) - f xo)
        ∂(gam d) := fun t ω =>
    integral_nu_fstF (G.lawAt t ω) (g := fun w => f (retr (((anchorPar k d T).run (anchorLoss f) (2 / 5) (G.wseq ω)
      (G.zseq ω) t).play w)) - f xo) (hplay _).aestronglyMeasurable
  have hint_sum : Integrable (fun ω => ∑ t ∈ range T,
      (f (retr ((anchorPar k d T).runPlay (anchorLoss f) (2 / 5) (G.wseq ω) (G.zseq ω) t)) - f xo)) G.P :=
    integrable_finsetSum _ fun t _ => by rw [hterm t]; exact (hfr t).1
  refine ⟨hint_sum, ?_⟩
  -- the pathwise bound on the frozen means
  have hpath : ∀ ω, ∑ t ∈ range T, ∫ q, g t (ω, q) ∂(nuF d (G.lawAt t ω)) ≤
      (5 / 2) * ((anchorPar k d T).Fmax / (anchorPar k d T).eta) + 2 * T * B'.indicator 1 ω := by
    intro ω
    have hFe : 0 ≤ (5 / 2) * ((anchorPar k d T).Fmax / (anchorPar k d T).eta) := by positivity
    by_cases hω : ω ∈ B'
    · have hi : B'.indicator (1 : Ω → ℝ) ω = 1 := by simp [Set.indicator, hω]
      rw [hi]
      calc ∑ t ∈ range T, ∫ q, g t (ω, q) ∂(nuF d (G.lawAt t ω)) ≤ ∑ _t ∈ range T, (2 : ℝ) := by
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
      calc ∑ t ∈ range T, ∫ q, g t (ω, q) ∂(nuF d (G.lawAt t ω))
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
      = ∑ t ∈ range T, ∫ ω, g t (ω, G.U t ω) ∂G.P := by
        rw [integral_finsetSum _ fun t _ => by rw [hterm t]; exact (hfr t).1]
        rfl
    _ = ∑ t ∈ range T, ∫ ω, ∫ q, g t (ω, q) ∂(nuF d (G.lawAt t ω)) ∂G.P := sum_congr rfl fun t _ => (hfr t).2.2
    _ = ∫ ω, ∑ t ∈ range T, ∫ q, g t (ω, q) ∂(nuF d (G.lawAt t ω)) ∂G.P :=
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

/-- **Lemma 3.4 of the paper** under a field noise (`LemmaREGTF`). -/
theorem lemmaREGTF : LemmaREGTF :=
  fun hR _k hk _d _T hd hT hs _f hf _xo hxo hmin _Ω _ G => reg_coreF hR hk hd hT hs hf hxo hmin G

end BcoDim.Anchor
