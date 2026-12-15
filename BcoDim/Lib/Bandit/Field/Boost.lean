/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Boost
public import BcoDim.Lib.Bandit.Field.PickBest
public import BcoDim.Lib.Bandit.Field.Octave
public import BcoDim.Lib.Bandit.Field.Class

@[expose] public section

/-!
# The boosted stage at one scale, for random losses

The field form of Boost.lean: one scale of the online policy of Lemma A.1 and Proposition 2.6 of the paper, with the
losses drawn at random (Field/Model.lean). A random loss `R : RandLoss D` takes the place of the loss `f` and of the
noise sequence `N`; its mean `R.mean` is the loss of the excess, and its oracle `R.oracle` the observations of the
rounds. The octave task is `OctaveSucceedsF` (Field/Octave.lean), its price `octavePriceF`.

The noise-free declarations (`scrL`, `boostPar`, `boostPar_n_ne`, `boostPar_w_nonneg`, `boostPar_scr_le`, `boostStage`,
and the lemmas on `scrL`) are those of Boost.lean.

* `boostPar_noise_leF`: the bad event of the screen at scale `G` has probability at most `(36/G) e^{-m/4}` at every
  pair of plays, against every random loss (the Hoeffding bound of `ScreenPar.seqLaw_not_goodF_le_exp`).
* `exists_stage_of_octavePrice_leF`: a stage that meets the octave task and costs at most `(X + 1) / G` from every
  admissible centre, when `octavePriceF D G ≤ X`.
* `olaw_bad_le_four_fifthsF`: a stage that meets the octave task fails with probability at most `4/5`.
* `boostStage_specF`: the boosted stage at scale `G`, its bill and the confidence of its output, for every random loss.
-/

open MeasureTheory ProbabilityTheory Real

namespace BcoDim.Lib.Bandit

variable {D : ℕ}

/-- The bad event of the screen at scale `G` against a random loss, at every pair of plays. -/
theorem boostPar_noise_leF {G : ℝ} (hG : 0 < G) (hG1 : G ≤ 1) {m : ℕ} (hm : 1 ≤ m) (R : RandLoss D) (a b : Euc D) :
    R.oracle.seqLaw {θ | ¬ (boostPar G m).GoodF (physOracle R.mean) a b θ} ≤
      ENNReal.ofReal (36 / G * exp (-(m : ℝ) / 4)) := by
  have hterm : ∀ k, (((boostPar G m).n k : ℕ) : ℝ) * (boostPar G m).w k ^ 2 = m := by
    intro k
    have h : ((1 / 2 : ℝ) ^ k) ^ 2 * 4 ^ k = 1 := by
      rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num
    simp only [boostPar]
    push_cast
    linear_combination (m : ℝ) * h
  have hbig : ∀ k ≤ (boostPar G m).L, 1 ≤ (((boostPar G m).n k : ℕ) : ℝ) * (boostPar G m).w k ^ 2 := by
    intro k _
    rw [hterm k]
    exact_mod_cast hm
  refine (ScreenPar.seqLaw_not_goodF_le_exp (boostPar G m) R.oracle_centred (boostPar_n_ne hm)
    (boostPar_w_nonneg G m) hbig a b).trans ?_
  rw [Finset.sum_congr rfl fun k _ => by rw [hterm k], Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have he : 0 ≤ exp (-(m : ℝ) / 4) := (exp_pos _).le
  rw [show (((boostPar G m).L + 1 : ℕ) : ENNReal) * (2 * ENNReal.ofReal (exp (-(m : ℝ) / 4))) =
      ENNReal.ofReal (((boostPar G m).L + 1 : ℕ) * (2 * exp (-(m : ℝ) / 4))) by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat]]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (((boostPar G m).L + 1 : ℕ) : ℝ) * (2 * exp (-(m : ℝ) / 4)) ≤ 18 / G * (2 * exp (-(m : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_right (succ_scrL_le hG hG1) (by positivity)
    _ = 36 / G * exp (-(m : ℝ) / 4) := by ring

/-- A stage that meets the octave task at scale `G` for random losses and costs at most `(X + 1) / G` from every
admissible centre, for every random loss, when `octavePriceF D G ≤ X`. -/
theorem exists_stage_of_octavePrice_leF {G X : ℝ} (hG : 0 < G) (hX : 0 ≤ X)
    (h : octavePriceF D G ≤ ENNReal.ofReal X) :
    ∃ S : Stage D, OctaveSucceedsF D G S ∧ ∀ R : RandLoss D, ∀ c : Euc D, excess R.mean c ≤ G →
      S.ecostF R.oracle (physBill R.mean) c ≤ ENNReal.ofReal ((X + 1) / G) := by
  have hlt : octavePriceF D G < ENNReal.ofReal (X + 1) :=
    h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  unfold octavePriceF at hlt
  obtain ⟨S, hS⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hsucc, hS⟩ := iInf_lt_iff.1 hS
  refine ⟨S, hsucc, fun R c hc => ?_⟩
  have hle : ENNReal.ofReal G * S.ecostF R.oracle (physBill R.mean) c ≤ ENNReal.ofReal (X + 1) := by
    refine le_trans ?_ hS.le
    unfold stagePriceF
    exact le_iSup₂_of_le R c (le_iSup_of_le hc le_rfl)
  rw [ENNReal.ofReal_div_of_pos hG, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hG).ne')
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hle

/-- A stage that meets the octave task for random losses fails with probability at most `4/5` from every centre of
excess at most `G`, for every random loss. -/
lemma olaw_bad_le_four_fifthsF {S : Stage D} {G : ℝ} (hS : OctaveSucceedsF D G S) (R : RandLoss D) {c : Euc D}
    (hc : excess R.mean c ≤ G) :
    S.olawF R.oracle c {y | excess R.mean y ≤ G / 2}ᶜ ≤ 4 / 5 := by
  have hA : MeasurableSet {y : Euc D | excess R.mean y ≤ G / 2} :=
    measurableSet_le (measurable_excess R.mean_mem) measurable_const
  rw [prob_compl_eq_one_sub hA]
  calc 1 - S.olawF R.oracle c {y | excess R.mean y ≤ G / 2} ≤ 1 - 1 / 5 :=
        tsub_le_tsub_left (hS R c hc) 1
    _ ≤ 4 / 5 := by
      rw [tsub_le_iff_right, ENNReal.div_add_div_same, show (4 : ENNReal) + 1 = 5 by norm_num,
        ENNReal.div_self (by norm_num) (by norm_num)]

/-- The boosted stage at scale `G`, its bill and the confidence of its output, against a random loss `R`: from every
centre of excess at most `G`, the expected bill is at most `M ((X + 1) + 3168 m) / G` and the output has excess above
`3G/4` with probability at most `M (36/G) e^{-m/4} + (4/5)^M`. -/
theorem boostStage_specF {S : Stage D} {G X : ℝ} (hG : 0 < G) (hG1 : G ≤ 1) (hsucc : OctaveSucceedsF D G S)
    (hcost : ∀ R : RandLoss D, ∀ c : Euc D, excess R.mean c ≤ G →
      S.ecostF R.oracle (physBill R.mean) c ≤ ENNReal.ofReal ((X + 1) / G))
    (hX : 0 ≤ X) {m : ℕ} (hm : 1 ≤ m) (hδ : 36 / G * exp (-(m : ℝ) / 4) ≤ G) (M : ℕ) (R : RandLoss D)
    {c : Euc D} (hc : excess R.mean c ≤ G) :
    (boostStage S G m M).ecostF R.oracle (physBill R.mean) c ≤
        ENNReal.ofReal (M * ((X + 1 + 3168 * m) / G)) ∧
      (boostStage S G m M).olawF R.oracle c {y | excess R.mean y ≤ 3 / 4 * G}ᶜ ≤
        ENNReal.ofReal (M * (36 / G * exp (-(m : ℝ) / 4)) + (4 / 5) ^ M) := by
  have hθ : (boostPar G m).θ = G := rfl
  have hn := boostPar_n_ne (G := G) hm
  have hw := boostPar_w_nonneg G m
  have hnoise : ∀ a b : Euc D, R.oracle.seqLaw {θ | ¬ (boostPar G m).GoodF (physOracle R.mean) a b θ} ≤
      ENNReal.ofReal (36 / G * exp (-(m : ℝ) / 4)) :=
    fun a b => boostPar_noise_leF hG hG1 hm R a b
  constructor
  · refine (pickBest_ecost_leF R (boostPar G m) hθ.le hG.le hn hw S M hc hnoise (hcost R c hc)).trans ?_
    have hscr := boostPar_scr_le hG hG1 m (δ := ENNReal.ofReal (36 / G * exp (-(m : ℝ) / 4)))
      (ENNReal.ofReal_le_ofReal hδ)
    calc _ ≤ (M : ENNReal) * (ENNReal.ofReal ((X + 1) / G) + ENNReal.ofReal (3168 * m / G)) :=
          mul_le_mul' le_rfl (add_le_add le_rfl hscr)
      _ = ENNReal.ofReal (M * ((X + 1 + 3168 * m) / G)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  · have hwL : 0 ≤ (boostPar G m).w (boostPar G m).L := hw _ le_rfl
    have hsub : {y | excess R.mean y ≤ 3 / 4 * G}ᶜ ⊆
        {y | excess R.mean y ≤ G / 2 + 2 * (boostPar G m).w (boostPar G m).L}ᶜ := by
      intro y hy hy'
      apply hy
      have h := half_pow_scrL_le hG
      simp only [Set.mem_ofPred_eq, boostPar] at hy' ⊢
      linarith
    refine (measure_mono hsub).trans ((pickBest_olaw_badF R (boostPar G m) hθ hG.le hn hwL S M c hnoise
      (olaw_bad_le_four_fifthsF hsucc R hc)).trans ?_)
    refine le_of_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (p := (M : ℝ)) (Nat.cast_nonneg M),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
      show ENNReal.ofReal (4 / 5) = 4 / 5 by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]

end BcoDim.Lib.Bandit
