/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Anchor.Machine
public import BcoDim.Field.Anchor.Learner.Reg
public import BcoDim.Field.Spec.Anchor
public import BcoDim.Anchor.Learner.Exists
public import BcoDim.Lib.Bandit.Field.Noise

@[expose] public section

/-!
# The anchor alone for random losses

`octaveBound_anchorAloneN` of `BcoDim/Anchor/Alone.lean` for losses drawn at random: the stage `Alone.machine`, run
against the oracle of a random loss `R`, bounds the field octave price, `Q^F_D(G) ≤ C D³ log⁸(2D/G)` (`anchorAloneF`).

Against `R.oracle` the read of a play `x` in a round of parameter `θ` is `R.obs θ x = R.mean (retr x) + R.noise θ x`,
so the read passed to the anchor is `aRead x (R.obs θ x) = anchorLoss R.mean x + (2/5) R.noise θ x`: before it halts
the machine's state is the run of the anchor on `anchorLoss R.mean` against the field `R.noise`
(`Alone.trajF_machine`), that is the run with the realised noise (`run_fieldZ`). On the setting of the paths
(`pathSetting`, whose law is that of a run of the machine), Lemma 3.4 of the paper under a field noise (`lemmaREGTF`)
bounds the expected bill (`Alone.ecostF_machine_le`), and Markov's inequality gives the success of the stage
(`Alone.olawF_machine`). The arithmetic is `Alone.anchorAlone_arith` of the N3 file.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Anchor

namespace BcoDim

namespace Alone

variable {D : ℕ}

section Run

variable (p : LGPar D) (T : ℕ) (R : RandLoss D)

/-- Before the halt, the machine's state against a random loss is the round, the seed, the anchor's run on
`anchorLoss R.mean` against the field `R.noise`, and the sum of the played points. -/
lemma trajF_machine (c : Euc D) (w : ℕ → Euc D) (θ : ℕ → R.oracle.Θ) :
    ∀ t ≤ T, (machine p T).trajF R.oracle ((machine p T).init c w) θ t =
      (t, (w, (toTup (fieldRun p (anchorLoss R.mean) (2 / 5) R.noise w θ t),
        ∑ u ∈ range t, retr ((fieldRun p (anchorLoss R.mean) (2 / 5) R.noise w θ u).play (w u)))))
  | 0, _ => by
    rw [Finset.sum_range_zero]
    rfl
  | t + 1, ht => by
    have ih := trajF_machine c w θ t (by omega)
    have hnm : (machine p T).trajF R.oracle ((machine p T).init c w) θ t ∉ (machine p T).halt := by
      rw [ih]
      show ¬ T ≤ t
      omega
    rw [Machine.trajF_succ_of_not_mem hnm, ih]
    have hy : aRead ((fieldRun p (anchorLoss R.mean) (2 / 5) R.noise w θ t).play (w t))
        (R.obs (θ t) ((fieldRun p (anchorLoss R.mean) (2 / 5) R.noise w θ t).play (w t))) =
        anchorLoss R.mean ((fieldRun p (anchorLoss R.mean) (2 / 5) R.noise w θ t).play (w t)) +
          2 / 5 * R.noise (θ t) ((fieldRun p (anchorLoss R.mean) (2 / 5) R.noise w θ t).play (w t)) := by
      unfold aRead RandLoss.noise physOracle anchorLoss Bandit.ext
      ring
    show ((t + 1, (w, (toTup (p.step t (fieldRun p (anchorLoss R.mean) (2 / 5) R.noise w θ t) (w t)
        (aRead ((fieldRun p (anchorLoss R.mean) (2 / 5) R.noise w θ t).play (w t))
          (R.obs (θ t) ((fieldRun p (anchorLoss R.mean) (2 / 5) R.noise w θ t).play (w t))))),
        ∑ u ∈ range t, retr ((fieldRun p (anchorLoss R.mean) (2 / 5) R.noise w θ u).play (w u)) +
          retr ((fieldRun p (anchorLoss R.mean) (2 / 5) R.noise w θ t).play (w t))))) : AState D) = _
    rw [hy, Finset.sum_range_succ]
    rfl

/-- The bill of a run against a random loss is the regret of the anchor's `T` plays against the field. -/
lemma costF_machine (c : Euc D) (w : ℕ → Euc D) (θ : ℕ → R.oracle.Θ) :
    (machine p T).costF R.oracle (physBill R.mean) (machine p T).bound ((machine p T).init c w) θ =
      ENNReal.ofReal (∑ t ∈ range T,
        excess R.mean ((fieldRun p (anchorLoss R.mean) (2 / 5) R.noise w θ t).play (w t))) := by
  rw [show (machine p T).bound = T from rfl]
  unfold Machine.costF
  rw [ENNReal.ofReal_sum_of_nonneg fun t _ => LossB.excess_nonneg R.mean_mem _]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htT : t < T := Finset.mem_range.1 ht
  rw [trajF_machine p T R c w θ t htT.le,
    Set.indicator_of_mem (show _ ∈ (machine p T).haltᶜ from fun h => (show ¬ T ≤ t by omega) h)]
  rfl

/-- The output of a run against a random loss is the mean of the `T` played points. -/
lemma out_trajF_machine (c : Euc D) (w : ℕ → Euc D) (θ : ℕ → R.oracle.Θ) :
    (machine p T).out ((machine p T).trajF R.oracle ((machine p T).init c w) θ (machine p T).bound) =
      (T : ℝ)⁻¹ • ∑ u ∈ range T, retr ((fieldRun p (anchorLoss R.mean) (2 / 5) R.noise w θ u).play (w u)) := by
  rw [show (machine p T).bound = T from rfl, trajF_machine p T R c w θ T le_rfl]

end Run

variable {k : LGConst} {T : ℕ}

/-- Lemma 3.4 of the paper read on a law `P` of the exploration vectors `Wq` and the noise `Zq`: the expected regret
of the anchor's `T` plays on `anchorLoss f` with the noise `(2/5) Zq` is at most the bound `B` of that lemma. -/
lemma lintegral_regret_le_ofG {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Wq : Ω → ℕ → Euc D}
    {Zq : Ω → ℕ → ℝ} {f : Euc D → ℝ} (hf : f ∈ LossB D) {B : ℝ}
    (hreg : ∀ xo ∈ Metric.closedBall (0 : Euc D) 1, (∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) →
      Integrable (fun ω => ∑ t ∈ range T,
        (f (retr ((anchorPar k D T).runPlay (anchorLoss f) (2 / 5) (Wq ω) (Zq ω) t)) - f xo)) P ∧
      ∫ ω, ∑ t ∈ range T, (f (retr ((anchorPar k D T).runPlay (anchorLoss f) (2 / 5) (Wq ω) (Zq ω) t)) - f xo) ∂P
        ≤ B) :
    ∫⁻ ω, ENNReal.ofReal (∑ t ∈ range T,
      excess f ((anchorPar k D T).runPlay (anchorLoss f) (2 / 5) (Wq ω) (Zq ω) t)) ∂P ≤ ENNReal.ofReal B := by
  obtain ⟨xo, hxo, hxo'⟩ := LossB.exists_minimizer hf
  have hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x := fun x hx => hxo' ▸ LossB.minB_le hf hx
  obtain ⟨hI, hB⟩ := hreg xo hxo hmin
  have hnn : 0 ≤ᵐ[P] fun ω => ∑ t ∈ range T,
      (f (retr ((anchorPar k D T).runPlay (anchorLoss f) (2 / 5) (Wq ω) (Zq ω) t)) - f xo) :=
    ae_of_all _ fun ω => Finset.sum_nonneg fun t _ => sub_nonneg.2 (hmin _ (retr_mem _))
  calc ∫⁻ ω, ENNReal.ofReal (∑ t ∈ range T,
        excess f ((anchorPar k D T).runPlay (anchorLoss f) (2 / 5) (Wq ω) (Zq ω) t)) ∂P
      = ∫⁻ ω, ENNReal.ofReal (∑ t ∈ range T,
          (f (retr ((anchorPar k D T).runPlay (anchorLoss f) (2 / 5) (Wq ω) (Zq ω) t)) - f xo)) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [hxo']
        rfl
    _ = ENNReal.ofReal (∫ ω, ∑ t ∈ range T,
          (f (retr ((anchorPar k D T).runPlay (anchorLoss f) (2 / 5) (Wq ω) (Zq ω) t)) - f xo) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hI hnn).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hB

/-- Lemma 3.4 of the paper under a field noise bounds the expected bill of the stage against a random loss by
`(5/2) F_max/η + 12`. -/
lemma ecostF_machine_le (hR : LemmaREGTF) (hk : k.Valid) (hD : 1 ≤ D) (hT : 2 ≤ T)
    (hS : (anchorPar k D T).SizeOK) (R : RandLoss D) (c : Euc D) :
    (machine (anchorPar k D T) T).ecostF R.oracle (physBill R.mean) c ≤
      ENNReal.ofReal ((5 / 2) * ((anchorPar k D T).Fmax / (anchorPar k D T).eta) + 12) := by
  have hφ : Continuous (anchorLoss R.mean) := (anchorLoss_lip radialExtFacts R.mean_mem).continuous
  have hsub : ∀ x, HasSubgaussianMGF (fun a => R.noise a x) 1 R.P := fun x =>
    hasSubgaussianMGF_mono (R.hasSubgaussianMGF_noise x) (by rw [← NNReal.coe_le_coe]; norm_num)
  have h := lintegral_regret_le_ofG (k := k) (T := T)
    (P := (pathSetting (anchorPar k D T) hφ (2 / 5) R.P R.measurable_noise hsub).P)
    (Wq := (pathSetting (anchorPar k D T) hφ (2 / 5) R.P R.measurable_noise hsub).wseq)
    (Zq := (pathSetting (anchorPar k D T) hφ (2 / 5) R.P R.measurable_noise hsub).zseq) R.mean_mem
    fun xo hxo hmin => hR radialExtFacts k hk D T hD hT hS R.mean R.mean_mem xo hxo hmin _
      (pathSetting (anchorPar k D T) hφ (2 / 5) R.P R.measurable_noise hsub)
  refine le_trans (le_of_eq ?_) h
  unfold Machine.ecostF
  refine lintegral_congr fun ω => ?_
  rw [costF_machine (anchorPar k D T) T R c ω.1 ω.2]
  refine congrArg ENNReal.ofReal (Finset.sum_congr rfl fun t _ => ?_)
  exact congrArg (excess R.mean) (runPlay_fieldZ (anchorPar k D T) (anchorLoss R.mean) (2 / 5) R.noise ω.1 ω.2 t).symm

/-- The stage meets the octave task against a random loss once its expected bill is at most
`(5/2) F_max/η + 12 ≤ T G/8`. -/
lemma olawF_machine (hT : 2 ≤ T) {G : ℝ} (hG : 0 < G)
    (hB : (5 / 2) * ((anchorPar k D T).Fmax / (anchorPar k D T).eta) + 12 ≤ T * G / 8)
    (R : RandLoss D) (c : Euc D)
    (hE : (machine (anchorPar k D T) T).ecostF R.oracle (physBill R.mean) c ≤
      ENNReal.ofReal ((5 / 2) * ((anchorPar k D T).Fmax / (anchorPar k D T).eta) + 12)) :
    3 / 4 ≤ (machine (anchorPar k D T) T).olawF R.oracle c {y | excess R.mean y ≤ G / 2} := by
  have hf := R.mean_mem
  have hℓ := LossB.measurable_physOracle hf
  have hb := LossB.measurable_physBill hf
  have hexc : Measurable (excess R.mean) := hℓ.sub_const _
  have hA : MeasurableSet {y : Euc D | excess R.mean y ≤ G / 2} := measurableSet_le hexc measurable_const
  have hT0 : 0 < T := by omega
  have hT0' : (0 : ℝ) < T := by exact_mod_cast hT0
  have hTG : 0 < (T : ℝ) * G / 2 := by positivity
  have hcm : Measurable fun q : (machine (anchorPar k D T) T).Ω × (ℕ → R.oracle.Θ) =>
      (machine (anchorPar k D T) T).costF R.oracle (physBill R.mean) (machine (anchorPar k D T) T).bound
        ((machine (anchorPar k D T) T).init c q.1) q.2 :=
    (Machine.measurable_costF hb _).comp
      (((machine (anchorPar k D T) T).measurable_init_left c).prodMap measurable_id)
  have hsub : (fun q : (machine (anchorPar k D T) T).Ω × (ℕ → R.oracle.Θ) => (machine (anchorPar k D T) T).out
      ((machine (anchorPar k D T) T).trajF R.oracle ((machine (anchorPar k D T) T).init c q.1) q.2
        (machine (anchorPar k D T) T).bound)) ⁻¹' {y | excess R.mean y ≤ G / 2}ᶜ ⊆
      {q | ENNReal.ofReal (T * G / 2) ≤ (machine (anchorPar k D T) T).costF R.oracle (physBill R.mean)
        (machine (anchorPar k D T) T).bound ((machine (anchorPar k D T) T).init c q.1) q.2} := by
    intro q hq
    rw [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, out_trajF_machine] at hq
    rw [Set.mem_ofPred_eq, costF_machine]
    have h1 := lt_of_lt_of_le hq (excess_avg_le hf hT0 _)
    rw [lt_div_iff₀ hT0'] at h1
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hmk := mul_meas_ge_le_lintegral₀ (μ := (machine (anchorPar k D T) T).PF R.oracle) hcm.aemeasurable
    (ENNReal.ofReal (T * G / 2))
  have hq : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hbad : (machine (anchorPar k D T) T).olawF R.oracle c {y | excess R.mean y ≤ G / 2}ᶜ ≤ 1 / 4 := by
    rw [Machine.olawF, Measure.map_apply ((machine (anchorPar k D T) T).measurable_out_finalF c) hA.compl]
    have h1 : ENNReal.ofReal (T * G / 2) * (machine (anchorPar k D T) T).PF R.oracle
        ((fun q : (machine (anchorPar k D T) T).Ω × (ℕ → R.oracle.Θ) => (machine (anchorPar k D T) T).out
          ((machine (anchorPar k D T) T).trajF R.oracle ((machine (anchorPar k D T) T).init c q.1) q.2
            (machine (anchorPar k D T) T).bound)) ⁻¹' {y | excess R.mean y ≤ G / 2}ᶜ) ≤
          ENNReal.ofReal (T * G / 2) * (1 / 4) := by
      calc _ ≤ ENNReal.ofReal (T * G / 2) * (machine (anchorPar k D T) T).PF R.oracle
            {q | ENNReal.ofReal (T * G / 2) ≤ (machine (anchorPar k D T) T).costF R.oracle (physBill R.mean)
              (machine (anchorPar k D T) T).bound ((machine (anchorPar k D T) T).init c q.1) q.2} :=
            mul_le_mul_right (measure_mono hsub) _
        _ ≤ _ := hmk
        _ = (machine (anchorPar k D T) T).ecostF R.oracle (physBill R.mean) c := rfl
        _ ≤ _ := hE
        _ ≤ ENNReal.ofReal (T * G / 2 * (1 / 4)) := ENNReal.ofReal_le_ofReal (by linarith)
        _ = _ := by rw [ENNReal.ofReal_mul hTG.le, ← hq]
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hTG).ne' ENNReal.ofReal_ne_top).1 h1
  have hc := prob_compl_eq_one_sub (μ := (machine (anchorPar k D T) T).olawF R.oracle c) hA.compl
  rw [compl_compl] at hc
  rw [hc]
  refine ENNReal.le_sub_of_add_le_right (measure_ne_top _ _) ?_
  calc (3 / 4 : ℝ≥0∞) + _ ≤ 3 / 4 + 1 / 4 := add_le_add le_rfl hbad
    _ = 1 := by
      rw [ENNReal.div_add_div_same, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
        ENNReal.div_self (by norm_num) (by norm_num)]

end Alone

open Alone in
/-- **The anchor alone for random losses**: the field octave price is at most
`(4⁹ C_hor + 13/log⁸ 2) D³ log⁸(2D/G)` for every `D ≥ 1` and `0 < G ≤ 1`, the stage being chosen before the loss. -/
theorem anchorAloneF : AnchorAloneF := by
  obtain ⟨k, hk, hS, hH⟩ := existsValid
  refine ⟨4 ^ 9 * k.Chor + 13 / log 2 ^ 8, fun D hD G hG hG1 => ?_⟩
  obtain ⟨hT2, hB, hprice⟩ := anchorAlone_arith hH hD hG hG1
  set T := anchorHorizon k D (G / 8) with hTdef
  have hsucc : OctaveSucceedsF D G (machine (anchorPar k D T) T) :=
    OctaveSucceedsF.of_three_quarters fun R c _ =>
      olawF_machine hT2 hG hB R c (ecostF_machine_le lemmaREGTF hk hD hT2 (hS D T hD hT2) R c)
  exact (octavePriceF_le_of_stage hG.le hsucc fun R c _ =>
    ecostF_machine_le lemmaREGTF hk hD hT2 (hS D T hD hT2) R c).trans (ENNReal.ofReal_le_ofReal hprice)

end BcoDim
