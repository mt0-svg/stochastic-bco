/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Near.Stage
public import BcoDim.Lib.Bandit.Field.Near.Potential
public import BcoDim.Lib.Bandit.Field.Octave
public import BcoDim.Lib.Bandit.Field.Calculus
public import BcoDim.Lib.Bandit.Field.Model

@[expose] public section

/-!
# The near stage against a random oracle: the octave price is at most `2·10⁷ D²/G²`

Field port of Near/Stage.lean. The near stage (`nearStage`, `nearN`, `nearPar`, `nearPar_facts`, `smooth_min_le` of the N3
file) reads no noise in its definition; its statements against a random loss `R : RandLoss D` (the oracle `R.oracle`,
the mean `R.mean`) replace the N3 statements against a noise sequence of the class N3:

* `Machine.olawF_iter_counter`: a counter that every run raises by one is raised by `m` over `m` runs, against every oracle;
* `nearStep_counterF`, `nearStage_ecostF`, `nearStage_olawF`: the counter of an iteration, the bill and the output law of
  the stage;
* `nearStage_boundsF`: the bill and the mean excess of the stage, from the potential of `nearStep_potentialF`;
* `nearStage_specF`: the stage meets the octave task, and its bill is at most `2·10⁷ D²/G²` over `G`;
* `octavePriceF_le_near`: the octave price for random losses is at most `2·10⁷ D²/G²`.
-/

open MeasureTheory ProbabilityTheory Metric
open scoped NNReal

namespace BcoDim.Lib.Bandit

namespace Machine

variable {X : Type} [MeasurableSpace X] [Inhabited X] {Y : Type} [MeasurableSpace Y]
  (R : Machine X Y Y)

/-- A counter that every run raises by one almost surely, against every random oracle, is raised by `m` over `m` runs,
almost surely, against every oracle. -/
theorem olawF_iter_counter {κ : Y → ℕ} (hκ : Measurable κ)
    (hR : ∀ (O : ROracle X) (y : Y), R.olawF O y {y' | κ y' ≠ κ y + 1} = 0) :
    ∀ (m : ℕ) (O : ROracle X) (y : Y), (iter R m).olawF O y {y' | κ y' ≠ κ y + m} = 0 := by
  have hA : ∀ n : ℕ, MeasurableSet {y' : Y | κ y' ≠ n} := fun n => (hκ (measurableSet_singleton n)).compl
  intro m
  induction m with
  | zero =>
    intro O y
    rw [olawF_iter_zero, Measure.dirac_apply' _ (hA _)]
    simp
  | succ m ih =>
    intro O y
    have hg : Measurable ({y' : Y | κ y' ≠ κ y + 1}.indicator (1 : Y → ENNReal)) :=
      measurable_one.indicator (hA _)
    have h2 : ∀ y', (iter R m).olawF O y' {y'' | κ y'' ≠ κ y + (m + 1)} ≤
        {y' : Y | κ y' ≠ κ y + 1}.indicator 1 y' := by
      intro y'
      by_cases h : κ y' = κ y + 1
      · have hs : {y'' | κ y'' ≠ κ y + (m + 1)} = {y'' | κ y'' ≠ κ y' + m} := by
          ext y''
          simp only [Set.mem_ofPred_eq, h]
          constructor <;> intro h' <;> omega
        rw [hs, ih O y']
        exact zero_le
      · rw [Set.indicator_of_mem (show y' ∈ {y' : Y | κ y' ≠ κ y + 1} from h)]
        exact prob_le_one
    refine le_antisymm ?_ zero_le
    calc (iter R (m + 1)).olawF O y {y' | κ y' ≠ κ y + (m + 1)}
        ≤ ∫⁻ y', {y' : Y | κ y' ≠ κ y + 1}.indicator 1 y' ∂(R.olawF O y) :=
          olawF_andThen_apply_le R (iter R m) y (hA _) hg h2
      _ = 0 := by rw [lintegral_indicator_one (hA _)]; exact hR O y

end Machine

variable {D : ℕ}

/-- An iteration raises the counter by one, against every random oracle. -/
lemma nearStep_counterF (P : NearPar) (O : ROracle (Euc D)) (s : NState D) :
    (nearStep P).olawF O s {s' | s'.2.2 ≠ s.2.2 + 1} = 0 := by
  have hκ : Measurable fun s' : NState D => s'.2.2 := measurable_snd.comp measurable_snd
  have hA : MeasurableSet {s' : NState D | s'.2.2 ≠ s.2.2 + 1} :=
    (hκ (measurableSet_singleton (s.2.2 + 1))).compl
  rw [← lintegral_indicator_one hA]
  unfold nearStep
  rw [Machine.lintegral_olawF_fixedRead _ _ _ _ s (measurable_one.indicator hA)]
  calc _ = ∫⁻ _ω, ∫⁻ _θ, (0 : ENNReal) ∂O.seqLaw ∂(gaussW D) :=
        lintegral_congr fun ω => lintegral_congr fun θ =>
          Set.indicator_of_notMem (by simp [NearPar.upd]) _
    _ = 0 := by simp

section Stage

variable (P : NearPar) (N : ℕ)

lemma nearStage_ecostF (R : RandLoss D) (c : Euc D) :
    (nearStage P N).ecostF R.oracle (physBill R.mean) c =
      (Machine.iter (nearStep P) N).ecostF R.oracle (physBill R.mean) ((0 : Euc D), (0 : Euc D), 0) := by
  unfold nearStage
  rw [Machine.ecostF_pure_andThen (LossB.measurable_physBill R.mean_mem),
    Machine.ecostF_andThen_pure (LossB.measurable_physBill R.mean_mem)]

lemma nearStage_olawF (R : RandLoss D) (c : Euc D) :
    (nearStage P N).olawF R.oracle c =
      ((Machine.iter (nearStep P) N).olawF R.oracle ((0 : Euc D), (0 : Euc D), 0)).map
        (fun s : NState D => s.2.1) := by
  have hfst : Measurable fun s : NState D => s.2.1 := measurable_fst.comp measurable_snd
  ext A hA
  unfold nearStage
  rw [Machine.olawF_pure_andThen _ _ _ hA, Machine.olawF_andThen_pure _ _ _ hA, Measure.map_apply hfst hA]

/-- The bill and the mean excess of the near stage under a random loss `R`, from the potential summed over the
iterations. -/
theorem nearStage_boundsF (hm : 1 ≤ P.m) (hσ : 0 < P.σ) (hη : 0 < P.η) (R : RandLoss D) (c : Euc D) :
    ENNReal.ofReal (P.η / (2 * P.m)) * (nearStage P N).ecostF R.oracle (physBill R.mean) c ≤
        ENNReal.ofReal (1 + N * (P.η ^ 2 * P.B2 D + 2 * P.η * P.eps D)) ∧
      ENNReal.ofReal (P.η * N) * ∫⁻ y, ENNReal.ofReal (excess R.mean y) ∂((nearStage P N).olawF R.oracle c) ≤
        ENNReal.ofReal (1 + N * (P.η ^ 2 * P.B2 D + 2 * P.η * P.eps D)) := by
  obtain ⟨x₀, hx₀, hfx₀⟩ := LossB.exists_minimizer R.mean_mem
  have hf := R.mean_mem
  have hb := LossB.measurable_physBill hf
  have he := LossB.ext_lipschitz hf
  have hc := LossB.ext_convex hf
  have hΦ : Measurable fun s' => ENNReal.ofReal (nearPot P R.mean x₀ s') :=
    ENNReal.measurable_ofReal.comp (measurable_nearPot P hf x₀)
  have hpot := Machine.iter_potentialF (nearStep P) hb hΦ ENNReal.ofReal_ne_top _
    (fun s => nearStep_potentialF P R hm hσ hη.le hx₀ hfx₀ s) N ((0 : Euc D), (0 : Euc D), 0)
  have hB2 : 0 ≤ P.B2 D := by unfold NearPar.B2; positivity
  have heps : 0 ≤ P.eps D := by unfold NearPar.eps; have := hσ.le; positivity
  have hc' : 0 ≤ P.η ^ 2 * P.B2 D + 2 * P.η * P.eps D :=
    add_nonneg (mul_nonneg (sq_nonneg _) hB2) (mul_nonneg (mul_nonneg zero_le_two hη.le) heps)
  have h0 : nearPot P R.mean x₀ ((0 : Euc D), (0 : Euc D), 0) = ‖x₀‖ ^ 2 := by
    unfold nearPot; simp
  have hR : ENNReal.ofReal (nearPot P R.mean x₀ ((0 : Euc D), (0 : Euc D), 0)) +
      (N : ENNReal) * ENNReal.ofReal (P.η ^ 2 * P.B2 D + 2 * P.η * P.eps D) ≤
      ENNReal.ofReal (1 + N * (P.η ^ 2 * P.B2 D + 2 * P.η * P.eps D)) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), h0,
      ← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hc')]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := mem_closedBall_zero_iff.1 hx₀
    have h2 : ‖x₀‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x₀]
    linarith
  refine ⟨?_, ?_⟩
  · rw [nearStage_ecostF P N R c]
    exact le_trans le_self_add (hpot.trans hR)
  · have hexc : Measurable (excess R.mean) := (LossB.measurable_physOracle hf).sub_const _
    have hexcE : Measurable fun y : Euc D => ENNReal.ofReal (excess R.mean y) :=
      ENNReal.measurable_ofReal.comp hexc
    have hfst : Measurable fun s : NState D => s.2.1 := measurable_fst.comp measurable_snd
    have hcomp : Measurable fun s : NState D => ENNReal.ofReal (excess R.mean s.2.1) := hexcE.comp hfst
    rw [nearStage_olawF P N R c, lintegral_map hexcE hfst, ← lintegral_const_mul _ hcomp]
    have hcount := Machine.olawF_iter_counter (nearStep P) (κ := fun s : NState D => s.2.2)
      (measurable_snd.comp measurable_snd) (fun O s => nearStep_counterF P O s) N R.oracle
      ((0 : Euc D), (0 : Euc D), 0)
    have hae : ∀ᵐ s ∂((Machine.iter (nearStep P) N).olawF R.oracle ((0 : Euc D), (0 : Euc D), 0)),
        s.2.2 = N := by
      rw [ae_iff]; simpa only [ne_eq, zero_add] using hcount
    refine le_trans ?_ ((le_add_left le_rfl).trans (hpot.trans hR))
    refine lintegral_mono_ae (hae.mono fun s hs => ?_)
    have hηN : 0 ≤ P.η * N := mul_nonneg hη.le (Nat.cast_nonneg _)
    rw [← ENNReal.ofReal_mul hηN]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold nearPot
    rw [hs]
    have h1 := excess_le_ext (f := R.mean) s.2.1
    have h2 := le_smooth he hc P.σ s.2.1
    have h3 := smooth_min_le P hf hσ hx₀ hfx₀
    have h4 : excess R.mean s.2.1 ≤ smooth (ext R.mean) P.σ s.2.1 - smooth (ext R.mean) P.σ x₀ + P.eps D := by
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hηN
    linarith [sq_nonneg ‖s.1 - x₀‖]

end Stage

/-! ### The parameters at scale `G` and the octave price -/

/-- The near stage meets the octave task at scale `G` against every random loss, and `G` times its bill is at most
`2·10⁷ D²/G²`. -/
theorem nearStage_specF {G : ℝ} (hD : 1 ≤ D) (hG : 0 < G) (hG1 : G ≤ 1) :
    OctaveSucceedsF D G (nearStage (nearPar D G) (nearN D G)) ∧
      ∀ R : RandLoss D, ∀ c : Euc D, ENNReal.ofReal G *
        (nearStage (nearPar D G) (nearN D G)).ecostF R.oracle (physBill R.mean) c ≤
          ENNReal.ofReal (20000000 * D ^ 2 / G ^ 2) := by
  obtain ⟨hm1, hσ, hη, hN1, hR, hmG, hNG⟩ := nearPar_facts hD hG hG1
  have hN0 : (0 : ℝ) < nearN D G := by exact_mod_cast hN1
  have hηN0 : 0 < (nearPar D G).η * nearN D G := mul_pos hη hN0
  refine ⟨OctaveSucceedsF.of_three_quarters fun R c _ => ?_, fun R c => ?_⟩
  · obtain ⟨-, hE⟩ := nearStage_boundsF (nearPar D G) (nearN D G) hm1 hσ hη R c
    have hexc : Measurable (excess R.mean) := (LossB.measurable_physOracle R.mean_mem).sub_const _
    have hexcE : Measurable fun y : Euc D => ENNReal.ofReal (excess R.mean y) :=
      ENNReal.measurable_ofReal.comp hexc
    have hI : ∫⁻ y, ENNReal.ofReal (excess R.mean y)
        ∂((nearStage (nearPar D G) (nearN D G)).olawF R.oracle c) ≤ ENNReal.ofReal (3 * G / 32) := by
      rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hηN0).ne' ENNReal.ofReal_ne_top,
        ← ENNReal.ofReal_mul hηN0.le]
      exact hE.trans (ENNReal.ofReal_le_ofReal hR)
    have hA : MeasurableSet {y : Euc D | excess R.mean y ≤ G / 2} := measurableSet_le hexc measurable_const
    have hbad : (nearStage (nearPar D G) (nearN D G)).olawF R.oracle c {y | excess R.mean y ≤ G / 2}ᶜ ≤ 1 / 4 := by
      have hsub : {y | excess R.mean y ≤ G / 2}ᶜ ⊆
          {y | ENNReal.ofReal (G / 2) ≤ ENNReal.ofReal (excess R.mean y)} := by
        intro y hy
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hy ⊢
        exact ENNReal.ofReal_le_ofReal hy.le
      have hmk := mul_meas_ge_le_lintegral₀
        (μ := (nearStage (nearPar D G) (nearN D G)).olawF R.oracle c) hexcE.aemeasurable
        (ENNReal.ofReal (G / 2))
      have hq : (1 / 4 : ENNReal) = ENNReal.ofReal (1 / 4) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      have h1 : ENNReal.ofReal (G / 2) *
          (nearStage (nearPar D G) (nearN D G)).olawF R.oracle c {y | excess R.mean y ≤ G / 2}ᶜ ≤
          ENNReal.ofReal (G / 2) * (1 / 4) := by
        calc _ ≤ ENNReal.ofReal (G / 2) * (nearStage (nearPar D G) (nearN D G)).olawF R.oracle c
              {y | ENNReal.ofReal (G / 2) ≤ ENNReal.ofReal (excess R.mean y)} :=
                mul_le_mul_right (measure_mono hsub) _
          _ ≤ _ := hmk
          _ ≤ ENNReal.ofReal (3 * G / 32) := hI
          _ ≤ _ := by
            rw [hq, ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal (by linarith)
      exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).1 h1
    have hc := prob_compl_eq_one_sub (μ := (nearStage (nearPar D G) (nearN D G)).olawF R.oracle c) hA.compl
    rw [compl_compl] at hc
    rw [hc]
    refine ENNReal.le_sub_of_add_le_right (measure_ne_top _ _) ?_
    calc (3 / 4 : ENNReal) + _ ≤ 3 / 4 + 1 / 4 := add_le_add le_rfl hbad
      _ = 1 := by
        rw [ENNReal.div_add_div_same, show (3 : ENNReal) + 1 = 4 by norm_num,
          ENNReal.div_self (by norm_num) (by norm_num)]
  · obtain ⟨hC, -⟩ := nearStage_boundsF (nearPar D G) (nearN D G) hm1 hσ hη R c
    have hm0 : (0 : ℝ) < (nearPar D G).m := by exact_mod_cast hm1
    have ha : 0 < (nearPar D G).η / (2 * (nearPar D G).m) := div_pos hη (by positivity)
    have hE : (nearStage (nearPar D G) (nearN D G)).ecostF R.oracle (physBill R.mean) c ≤
        ENNReal.ofReal (3 * (nearPar D G).m * nearN D G * G / 16) := by
      rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 ha).ne' ENNReal.ofReal_ne_top,
        ← ENNReal.ofReal_mul ha.le]
      refine hC.trans (ENNReal.ofReal_le_ofReal (hR.trans (le_of_eq ?_)))
      field_simp; ring
    calc ENNReal.ofReal G * (nearStage (nearPar D G) (nearN D G)).ecostF R.oracle (physBill R.mean) c
        ≤ ENNReal.ofReal G * ENNReal.ofReal (3 * (nearPar D G).m * nearN D G * G / 16) :=
          mul_le_mul_right hE _
      _ = ENNReal.ofReal (G * (3 * (nearPar D G).m * nearN D G * G / 16)) := (ENNReal.ofReal_mul hG.le).symm
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [le_div_iff₀ (by positivity)]
        have e : G * (3 * (nearPar D G).m * nearN D G * G / 16) * G ^ 2 =
            3 / 16 * (((nearPar D G).m * G ^ 2) * (nearN D G * G ^ 2)) := by ring
        have hprod : ((nearPar D G).m * G ^ 2) * ((nearN D G : ℝ) * G ^ 2) ≤ 513 * (204800 * D ^ 2) :=
          mul_le_mul hmG hNG (by positivity) (by norm_num)
        rw [e]
        nlinarith [hprod, sq_nonneg (D : ℝ)]

/-- The octave price for random losses is at most `2·10⁷ D²/G²` at every scale `0 < G ≤ 1`. -/
theorem octavePriceF_le_near {G : ℝ} (hD : 1 ≤ D) (hG : 0 < G) (hG1 : G ≤ 1) :
    octavePriceF D G ≤ ENNReal.ofReal (20000000 * D ^ 2 / G ^ 2) := by
  obtain ⟨hS, hP⟩ := nearStage_specF hD hG hG1
  unfold octavePriceF
  refine (iInf₂_le (nearStage (nearPar D G) (nearN D G)) hS).trans ?_
  unfold stagePriceF
  exact iSup_le fun R => iSup_le fun c => iSup_le fun _ => hP R c

end BcoDim.Lib.Bandit
