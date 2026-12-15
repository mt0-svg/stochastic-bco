/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Link1.Run
public import BcoDim.Field.Anchor.Alone

@[expose] public section

/-!
# Link 1, first phase, against a random loss

The record machine `recMachine` of `BcoDim/Link1/Run.lean` run against the oracle of a random loss `R`. Before it
halts its state is the anchor's run on `anchorLoss R.mean` with the realised noise `fieldZ` of the field `R.noise`
(`trajF_recMachine`), so the law of its output is the image of the setting of the paths `randSetting p R` by the record
of the run (`olawF_recMachine`), and Lemma 3.4 of the paper under a field noise bounds its expected bill
(`ecostF_recMachine_le`).
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim

open Anchor

namespace Link1

variable {D : ℕ}

/-- The anchor's loss on the mean of a random loss is continuous. -/
lemma continuous_anchorLoss_mean (R : RandLoss D) : Continuous (anchorLoss R.mean) :=
  (anchorLoss_lip radialExtFacts R.mean_mem).continuous

/-- The noise of a random loss at a point is `1`-subgaussian. -/
lemma noise_subG_one (R : RandLoss D) (x : Euc D) : HasSubgaussianMGF (fun a => R.noise a x) 1 R.P :=
  hasSubgaussianMGF_mono (R.hasSubgaussianMGF_noise x) (by rw [← NNReal.coe_le_coe]; norm_num)

/-- The setting of the paths of the anchor `p` against a random loss `R`: the law of a run of its machines. -/
noncomputable def randSetting (p : LGPar D) (R : RandLoss D) : LGSettingF D ((ℕ → Euc D) × (ℕ → R.Θ)) :=
  pathSetting p (continuous_anchorLoss_mean R) (2 / 5) R.P R.measurable_noise (noise_subG_one R)

lemma randSetting_wseq (p : LGPar D) (R : RandLoss D) (ω : (ℕ → Euc D) × (ℕ → R.Θ)) :
    (randSetting p R).wseq ω = ω.1 := rfl

lemma randSetting_zseq (p : LGPar D) (R : RandLoss D) (ω : (ℕ → Euc D) × (ℕ → R.Θ)) :
    (randSetting p R).zseq ω = fieldZ p (anchorLoss R.mean) (2 / 5) R.noise ω.1 ω.2 := rfl

section Run

variable (p : LGPar D) (T : ℕ) (R : RandLoss D)

/-- Before the halt, the record machine's state against a random loss is the round, the seed, the anchor's run on
`anchorLoss R.mean` with the realised noise, and the record of the rounds before. -/
lemma trajF_recMachine (c : Euc D) (w : ℕ → Euc D) (θ : ℕ → R.oracle.Θ) :
    ∀ t ≤ T, (recMachine p T).trajF R.oracle ((recMachine p T).init c w) θ t =
      (t, (w, (Alone.toTup (p.run (anchorLoss R.mean) (2 / 5) w (fieldZ p (anchorLoss R.mean) (2 / 5) R.noise w θ) t),
        recOf p R.mean w (fieldZ p (anchorLoss R.mean) (2 / 5) R.noise w θ) t)))
  | 0, _ => by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun u => ?_)))
    simp only [recOf, not_lt_zero, ↓reduceIte]
    rfl
  | t + 1, ht => by
    have ih := trajF_recMachine c w θ t (by omega)
    have hnm : (recMachine p T).trajF R.oracle ((recMachine p T).init c w) θ t ∉ (recMachine p T).halt := by
      rw [ih]
      show ¬ T ≤ t
      omega
    rw [Machine.trajF_succ_of_not_mem hnm, ih]
    set zF := fieldZ p (anchorLoss R.mean) (2 / 5) R.noise w θ with hzF
    have hy : Alone.aRead (p.runPlay (anchorLoss R.mean) (2 / 5) w zF t)
        (R.obs (θ t) (p.runPlay (anchorLoss R.mean) (2 / 5) w zF t)) =
        anchorLoss R.mean (p.runPlay (anchorLoss R.mean) (2 / 5) w zF t) +
          2 / 5 * R.noise (θ t) (p.runPlay (anchorLoss R.mean) (2 / 5) w zF t) := by
      unfold Alone.aRead RandLoss.noise physOracle anchorLoss Bandit.ext
      ring
    have hz : R.noise (θ t) (p.runPlay (anchorLoss R.mean) (2 / 5) w zF t) = zF t :=
      congrArg (R.noise (θ t)) (runPlay_fieldZ p (anchorLoss R.mean) (2 / 5) R.noise w θ t)
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (funext fun u => ?_)))
    · show Alone.toTup (p.step t (p.run (anchorLoss R.mean) (2 / 5) w zF t) (w t)
          (Alone.aRead (p.runPlay (anchorLoss R.mean) (2 / 5) w zF t)
            (R.obs (θ t) (p.runPlay (anchorLoss R.mean) (2 / 5) w zF t)))) = _
      rw [hy, hz]
      rfl
    · show Function.update (recOf p R.mean w zF t) t (Alone.toTup (p.run (anchorLoss R.mean) (2 / 5) w zF t)) u =
        recOf p R.mean w zF (t + 1) u
      unfold recOf
      rcases lt_trichotomy u t with hu | rfl | hu
      · simp only [Function.update_of_ne hu.ne, hu, show u < t + 1 by omega, ↓reduceIte]
      · simp only [Function.update_self, show u < u + 1 by omega, ↓reduceIte]
      · simp only [Function.update_of_ne (show u ≠ t by omega), show ¬ u < t by omega,
          show ¬ u < t + 1 by omega, ↓reduceIte]

/-- The output of a run against a random loss is the record of the `T` rounds. -/
lemma out_trajF_recMachine (c : Euc D) (w : ℕ → Euc D) (θ : ℕ → R.oracle.Θ) :
    (recMachine p T).out ((recMachine p T).trajF R.oracle ((recMachine p T).init c w) θ (recMachine p T).bound) =
      recOf p R.mean w (fieldZ p (anchorLoss R.mean) (2 / 5) R.noise w θ) T := by
  rw [show (recMachine p T).bound = T from rfl, trajF_recMachine p T R c w θ T le_rfl]

/-- The bill of a run against a random loss is the regret of the anchor's `T` plays. -/
lemma costF_recMachine (c : Euc D) (w : ℕ → Euc D) (θ : ℕ → R.oracle.Θ) :
    (recMachine p T).costF R.oracle (physBill R.mean) (recMachine p T).bound ((recMachine p T).init c w) θ =
      ENNReal.ofReal (∑ t ∈ range T,
        excess R.mean (p.runPlay (anchorLoss R.mean) (2 / 5) w (fieldZ p (anchorLoss R.mean) (2 / 5) R.noise w θ) t)) := by
  rw [show (recMachine p T).bound = T from rfl]
  unfold Machine.costF
  rw [ENNReal.ofReal_sum_of_nonneg fun t _ => LossB.excess_nonneg R.mean_mem _]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htT : t < T := Finset.mem_range.1 ht
  rw [trajF_recMachine p T R c w θ t htT.le,
    Set.indicator_of_mem (show _ ∈ (recMachine p T).haltᶜ from fun h => (show ¬ T ≤ t by omega) h)]
  rfl

/-- The law of the output against a random loss: the image of the setting of the paths by the record of the run. -/
lemma olawF_recMachine (c : Euc D) :
    (recMachine p T).olawF R.oracle c =
      (randSetting p R).P.map fun ω => recOf p R.mean ((randSetting p R).wseq ω) ((randSetting p R).zseq ω) T := by
  unfold Machine.olawF Machine.PF
  congr 1
  funext ω
  exact out_trajF_recMachine p T R c ω.1 ω.2

end Run

variable {k : LGConst} {T : ℕ}

/-- Lemma 3.4 of the paper under a field noise bounds the expected bill of the first phase against a random loss by
`(5/2) F_max/η + 12`. -/
lemma ecostF_recMachine_le (hR : LemmaREGTF) (hk : k.Valid) (hD : 1 ≤ D) (hT : 2 ≤ T)
    (hS : (anchorPar k D T).SizeOK) (R : RandLoss D) (c : Euc D) :
    (recMachine (anchorPar k D T) T).ecostF R.oracle (physBill R.mean) c ≤
      ENNReal.ofReal ((5 / 2) * ((anchorPar k D T).Fmax / (anchorPar k D T).eta) + 12) := by
  have h := Alone.lintegral_regret_le_ofG (k := k) (T := T) (P := (randSetting (anchorPar k D T) R).P)
    (Wq := (randSetting (anchorPar k D T) R).wseq) (Zq := (randSetting (anchorPar k D T) R).zseq) R.mean_mem
    fun xo hxo hmin => hR radialExtFacts k hk D T hD hT hS R.mean R.mean_mem xo hxo hmin _
      (randSetting (anchorPar k D T) R)
  refine le_trans (le_of_eq ?_) h
  unfold Machine.ecostF
  exact lintegral_congr fun ω => costF_recMachine (anchorPar k D T) T R c ω.1 ω.2

end Link1

end BcoDim
