/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Near.Potential
public import BcoDim.Lib.Bandit.Field.Near.Iter
public import BcoDim.Lib.Bandit.Field.Class
public import BcoDim.Lib.Bandit.Field.Model
public import BcoDim.Lib.Bandit.Field.Calculus

@[expose] public section

/-!
# The potential of the near stage against a random oracle

Field port of `nearStep_potential` (Near/Potential.lean). The noise of an iteration is read through the parameters of
the oracle `O` (`NearPar.integral_noise_stepF`, `NearPar.integrable_noise_stepF` of Field/Near/Iter.lean) in place of the
noise sequence of the class N3, and the step is averaged over the parameter sequence `O.seqLaw` with the fixed-schedule
law `Machine.lintegral_olawF_fixedRead`.

* `nearStep_potentialO`: the potential for an oracle `O` centred at `physOracle f` with proxy `1/4`, `f ∈ LossB D`;
* `nearStep_potentialF`: the same for a random loss `R`, at its mean `R.mean` and its oracle `R.oracle`.

The noise-free declarations of Near/Potential.lean (`sq_diff_le`, `gauss_step`, `smooth_lipschitz`, `eps`, `B2`, `nearPot`,
`measurable_nearPot`, ...) are used by name.
-/

open MeasureTheory ProbabilityTheory Metric
open scoped RealInnerProductSpace NNReal

namespace BcoDim.Lib.Bandit

variable {D : ℕ}

section PotentialO

variable (P : NearPar) {f : Euc D → ℝ} (hf : f ∈ LossB D)
include hf

/-- One iteration of the near stage against a random oracle `O` centred at `physOracle f` with proxy `1/4`: the
potential plus `η/(2m)` times the bill rises by at most `η² B² + 2 η ε` in expectation. -/
theorem nearStep_potentialO {O : ROracle (Euc D)} (h : O.Centred (physOracle f) (1 / 4))
    (hm : 1 ≤ P.m) (hσ : 0 < P.σ) (hη : 0 ≤ P.η) {x₀ : Euc D} (hx₀ : x₀ ∈ closedBall (0 : Euc D) 1)
    (hfx₀ : f x₀ = minB f) (s : NState D) :
    ENNReal.ofReal (P.η / (2 * P.m)) * (nearStep P).ecostF O (physBill f) s +
      ∫⁻ s', ENNReal.ofReal (nearPot P f x₀ s') ∂((nearStep P).olawF O s) ≤
      ENNReal.ofReal (nearPot P f x₀ s) + ENNReal.ofReal (P.η ^ 2 * P.B2 D + 2 * P.η * P.eps D) := by
  have he := LossB.ext_lipschitz hf
  have hc := LossB.ext_convex hf
  have hx₀' : ‖x₀‖ ≤ 1 := by rwa [mem_closedBall_zero_iff] at hx₀
  have hm' : (0 : ℝ) < P.m := by exact_mod_cast hm
  -- facts on the smoothing
  have hlow : ∀ u, minB f ≤ smooth (ext f) P.σ u := fun u =>
    (LossB.minB_le_ext hf u).trans (le_smooth he hc P.σ u)
  have hx₀h : smooth (ext f) P.σ x₀ ≤ minB f + P.eps D := by
    have h1 := smooth_le he P.σ hσ.le x₀
    rw [coe_five_halves, LossB.ext_eq_of_mem hf hx₀, hfx₀] at h1
    unfold NearPar.eps; linarith
  have hgap : ∀ u, 0 ≤ smooth (ext f) P.σ u - smooth (ext f) P.σ x₀ + P.eps D := fun u => by
    linarith [hlow u]
  have heps : 0 ≤ P.eps D := by unfold NearPar.eps; positivity
  have hB2 : 0 ≤ P.B2 D := by unfold NearPar.B2; positivity
  have hpot0 : ∀ s', 0 ≤ nearPot P f x₀ s' := fun s' =>
    add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hη (Nat.cast_nonneg _)) (hgap _))
  have hΦ : Measurable fun s' => ENNReal.ofReal (nearPot P f x₀ s') :=
    ENNReal.measurable_ofReal.comp (measurable_nearPot P hf x₀)
  -- the bill
  have hA : ENNReal.ofReal (P.η / (2 * P.m)) * (nearStep P).ecostF O (physBill f) s ≤
      ENNReal.ofReal (P.η * (smooth (ext f) P.σ s.1 - minB f)) := by
    calc _ ≤ ENNReal.ofReal (P.η / (2 * P.m)) * ENNReal.ofReal (2 * P.m * (smooth (ext f) P.σ s.1 - minB f)) := by
          gcongr; exact nearStep_ecost_leF P hf hm O s
      _ = _ := by
          rw [← ENNReal.ofReal_mul (div_nonneg hη (by positivity))]
          congr 1
          calc P.η / (2 * P.m) * (2 * P.m * (smooth (ext f) P.σ s.1 - minB f)) =
              P.η * (smooth (ext f) P.σ s.1 - minB f) * ((2 * P.m) / (2 * P.m)) := by ring
            _ = _ := by rw [div_self (by positivity), mul_one]
  -- the new mean
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = P.η * ((s.2.2 : ℝ) + 1) * (smooth (ext f) P.σ
      (((s.2.2 : ℝ) / (s.2.2 + 1)) • s.2.1 + (1 / ((s.2.2 : ℝ) + 1)) • s.1) - smooth (ext f) P.σ x₀ + P.eps D) :=
    ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc_def]; exact mul_nonneg (mul_nonneg hη (by positivity)) (hgap _)
  -- the step averaged over the noise: the noise-free part F and the noisy step G
  obtain ⟨F, hF⟩ : ∃ F : Euc D → ℝ, ∀ w, F w =
      ‖(s.1 - x₀) - (P.η / (2 * P.σ) * (ext f (s.1 + P.σ • w) - ext f (s.1 - P.σ • w))) • w‖ ^ 2 +
        (P.η / (2 * P.σ)) ^ 2 * (2 / (P.m : ℝ)) * ‖w‖ ^ 2 := ⟨_, fun w => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Euc D → (ℕ → O.Θ) → ℝ, ∀ (w : Euc D) (θ : ℕ → O.Θ), G w θ =
      ‖(s.1 - x₀) - (P.η / (2 * P.σ) * (ext f (s.1 + P.σ • w) - ext f (s.1 - P.σ • w) +
        P.nz (fun u => O.ev (θ u) (P.pt u (s, w)) - physOracle f (P.pt u (s, w))))) • w‖ ^ 2 + c :=
    ⟨_, fun w θ => rfl⟩
  have hF0 : ∀ w, 0 ≤ F w := fun w => by rw [hF w]; positivity
  obtain ⟨hFi, hFb⟩ := gauss_step he hc hσ hη P.m s.1 x₀
  have hFi' : Integrable F (gaussW D) := by rw [funext hF]; exact hFi
  have hFb' : ∫ w, F w ∂(gaussW D) ≤
      ‖s.1 - x₀‖ ^ 2 - 2 * P.η * (smooth (ext f) P.σ s.1 - smooth (ext f) P.σ x₀) + P.η ^ 2 * P.B2 D := by
    rw [coe_five_halves] at hFb
    simp_rw [hF]
    unfold NearPar.B2
    exact hFb
  have hnoise : ∀ w, ∫⁻ θ, ENNReal.ofReal (G w θ) ∂O.seqLaw ≤ ENNReal.ofReal (F w + c) := fun w => by
    have hi : Integrable (fun θ : ℕ → O.Θ => ‖(s.1 - x₀) - (P.η / (2 * P.σ) *
        (ext f (s.1 + P.σ • w) - ext f (s.1 - P.σ • w) +
          P.nz (fun u => O.ev (θ u) (P.pt u (s, w)) - physOracle f (P.pt u (s, w))))) • w‖ ^ 2 + c) O.seqLaw :=
      P.integrable_noise_stepF h (fun u => P.pt u (s, w)) (s.1 - x₀) w (P.η / (2 * P.σ))
        (ext f (s.1 + P.σ • w) - ext f (s.1 - P.σ • w)) c
    have hX : Integrable (fun θ : ℕ → O.Θ => ‖(s.1 - x₀) - (P.η / (2 * P.σ) *
        (ext f (s.1 + P.σ • w) - ext f (s.1 - P.σ • w) +
          P.nz (fun u => O.ev (θ u) (P.pt u (s, w)) - physOracle f (P.pt u (s, w))))) • w‖ ^ 2) O.seqLaw := by
      simpa only [add_zero] using P.integrable_noise_stepF h (fun u => P.pt u (s, w)) (s.1 - x₀) w
        (P.η / (2 * P.σ)) (ext f (s.1 + P.σ • w) - ext f (s.1 - P.σ • w)) 0
    simp_rw [hG]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun θ => add_nonneg (sq_nonneg _) hc0),
      integral_add hX (integrable_const c), integral_const, probReal_univ, one_smul, hF]
    exact ENNReal.ofReal_le_ofReal (add_le_add
      (P.integral_noise_stepF h (fun u => P.pt u (s, w)) hm (s.1 - x₀) w (P.η / (2 * P.σ))
        (ext f (s.1 + P.σ • w) - ext f (s.1 - P.σ • w))) le_rfl)
  -- one step against the potential
  have hpt : ∀ (w : Euc D) (θ : ℕ → O.Θ), nearPot P f x₀
      (P.upd (s, w) (fixedHistF O (fun t => P.pt t) (2 * P.m) (s, w) θ)) ≤ G w θ := by
    intro w θ
    rw [hG w θ, hc_def]
    unfold nearPot NearPar.upd
    dsimp only
    rw [P.grad_histF hm f O (s, w) θ]
    dsimp only
    rw [Nat.cast_succ]
    generalize P.nz (fun u => O.ev (θ u) (P.pt u (s, w)) - physOracle f (P.pt u (s, w))) = z
    have hr := retr_dist_sq_le
      (s.1 - P.η • (((ext f (s.1 + P.σ • w) - ext f (s.1 - P.σ • w) + z) / (2 * P.σ)) • w)) hx₀'
    have hsplit : s.1 - P.η • (((ext f (s.1 + P.σ • w) - ext f (s.1 - P.σ • w) + z) / (2 * P.σ)) • w) - x₀ =
        (s.1 - x₀) - (P.η / (2 * P.σ) * (ext f (s.1 + P.σ • w) - ext f (s.1 - P.σ • w) + z)) • w := by
      module
    rw [hsplit] at hr
    linarith
  have hB : ∫⁻ s', ENNReal.ofReal (nearPot P f x₀ s') ∂((nearStep P).olawF O s) ≤
      ENNReal.ofReal (‖s.1 - x₀‖ ^ 2 - 2 * P.η * (smooth (ext f) P.σ s.1 - smooth (ext f) P.σ x₀) +
        P.η ^ 2 * P.B2 D + c) := by
    unfold nearStep
    rw [Machine.lintegral_olawF_fixedRead _ _ _ _ s hΦ]
    have hFc : Integrable (fun w => F w + c) (gaussW D) := hFi'.add (integrable_const c)
    calc _ ≤ ∫⁻ w, ∫⁻ θ, ENNReal.ofReal (G w θ) ∂O.seqLaw ∂(gaussW D) :=
          lintegral_mono fun w => lintegral_mono fun θ => ENNReal.ofReal_le_ofReal (hpt w θ)
      _ ≤ ∫⁻ w, ENNReal.ofReal (F w + c) ∂(gaussW D) := lintegral_mono hnoise
      _ = ENNReal.ofReal (∫ w, (F w + c) ∂(gaussW D)) :=
          (ofReal_integral_eq_lintegral_ofReal hFc
            (Filter.Eventually.of_forall fun w => add_nonneg (hF0 w) hc0)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          rw [integral_add hFi' (integrable_const c), integral_const, probReal_univ, one_smul]
          linarith)
  -- convexity along the means
  have hk1 : (0 : ℝ) < (s.2.2 : ℝ) + 1 := by positivity
  have hcv : ((s.2.2 : ℝ) + 1) *
      smooth (ext f) P.σ (((s.2.2 : ℝ) / (s.2.2 + 1)) • s.2.1 + (1 / ((s.2.2 : ℝ) + 1)) • s.1) ≤
      s.2.2 * smooth (ext f) P.σ s.2.1 + smooth (ext f) P.σ s.1 := by
    have h1 := (smooth_convex he hc P.σ).2 (Set.mem_univ s.2.1) (Set.mem_univ s.1)
      (show (0 : ℝ) ≤ (s.2.2 : ℝ) / (s.2.2 + 1) by positivity)
      (show (0 : ℝ) ≤ 1 / ((s.2.2 : ℝ) + 1) by positivity) (by rw [← add_div, div_self hk1.ne'])
    simp only [smul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hk1.le
    have h3 : ((s.2.2 : ℝ) + 1) * ((s.2.2 : ℝ) / (s.2.2 + 1) * smooth (ext f) P.σ s.2.1 +
        1 / ((s.2.2 : ℝ) + 1) * smooth (ext f) P.σ s.1) =
        s.2.2 * smooth (ext f) P.σ s.2.1 + smooth (ext f) P.σ s.1 := by
      field_simp
    linarith
  have hA0 : 0 ≤ P.η * (smooth (ext f) P.σ s.1 - minB f) := mul_nonneg hη (sub_nonneg.2 (hlow _))
  have hB0 : 0 ≤ ‖s.1 - x₀‖ ^ 2 - 2 * P.η * (smooth (ext f) P.σ s.1 - smooth (ext f) P.σ x₀) +
      P.η ^ 2 * P.B2 D + c := by
    have := integral_nonneg (μ := gaussW D) (f := F) (fun w => hF0 w)
    linarith
  calc _ ≤ ENNReal.ofReal (P.η * (smooth (ext f) P.σ s.1 - minB f)) +
        ENNReal.ofReal (‖s.1 - x₀‖ ^ 2 - 2 * P.η * (smooth (ext f) P.σ s.1 - smooth (ext f) P.σ x₀) +
          P.η ^ 2 * P.B2 D + c) := add_le_add hA hB
    _ = ENNReal.ofReal (P.η * (smooth (ext f) P.σ s.1 - minB f) +
        (‖s.1 - x₀‖ ^ 2 - 2 * P.η * (smooth (ext f) P.σ s.1 - smooth (ext f) P.σ x₀) +
          P.η ^ 2 * P.B2 D + c)) := (ENNReal.ofReal_add hA0 hB0).symm
    _ ≤ ENNReal.ofReal (nearPot P f x₀ s + (P.η ^ 2 * P.B2 D + 2 * P.η * P.eps D)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        unfold nearPot
        rw [hc_def]
        have k1 := mul_le_mul_of_nonneg_left hcv hη
        have k2 := mul_le_mul_of_nonneg_left hx₀h hη
        linarith
    _ = _ := ENNReal.ofReal_add (hpot0 s)
        (add_nonneg (mul_nonneg (sq_nonneg _) hB2) (mul_nonneg (mul_nonneg zero_le_two hη) heps))

end PotentialO

section PotentialF

variable (P : NearPar)

/-- One iteration of the near stage against a random loss `R`: the potential plus `η/(2m)` times the bill rises by at
most `η² B² + 2 η ε` in expectation, the noise read through the parameters of the oracle `R.oracle` of the loss. -/
theorem nearStep_potentialF (R : RandLoss D) (hm : 1 ≤ P.m) (hσ : 0 < P.σ) (hη : 0 ≤ P.η) {x₀ : Euc D}
    (hx₀ : x₀ ∈ closedBall (0 : Euc D) 1) (hfx₀ : R.mean x₀ = minB R.mean) (s : NState D) :
    ENNReal.ofReal (P.η / (2 * P.m)) * (nearStep P).ecostF R.oracle (physBill R.mean) s +
      ∫⁻ s', ENNReal.ofReal (nearPot P R.mean x₀ s') ∂((nearStep P).olawF R.oracle s) ≤
      ENNReal.ofReal (nearPot P R.mean x₀ s) + ENNReal.ofReal (P.η ^ 2 * P.B2 D + 2 * P.η * P.eps D) :=
  nearStep_potentialO P R.mean_mem R.oracle_centred hm hσ hη hx₀ hfx₀ s

end PotentialF

end BcoDim.Lib.Bandit
