/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Near.Iter

@[expose] public section

/-!
# The potential of the near stage rises by `η² B² + 2 η ε` per iteration

For a convex `K`-Lipschitz `e` and its Gaussian smoothing `h = smooth e σ`, with `τ = η/(2σ)` and
`α(W) = e(y + σW) - e(y - σW)`, averaging over `W ~ N(0, I_D)` (`gauss_step`):

`E (‖y - x - τ α(W) W‖² + τ² (2/m) ‖W‖²) ≤ ‖y - x‖² - 2η (h y - h x) + η² (K² (D² + 2D) + D/(2 m σ²))`,

since `E α(W) ⟪W, y - x⟫ = 2 E e(y + σW) ⟪W, y - x⟫ ≥ 2σ (h y - h x)` (the symmetry `W ↦ -W` and Stein's
first-order condition `smooth_sub_ge`), `α(W)² ≤ 4 K² σ² ‖W‖²` and `E ‖W‖⁴ = D² + 2D`.

For `f ∈ LossB D`, `e = ext f` (`K = 5/2`), a minimiser `x°` of `f` on the ball and `ε = (5/2) σ √D`, the potential

`Φ(y, ȳ, k) = ‖y - x°‖² + η k (h ȳ - h x° + ε)`

satisfies `(η/(2m)) bill + E Φ(next) ≤ Φ + η² B² + 2ηε` with `B² = (5/2)² (D² + 2D) + D/(2 m σ²)`
(`nearStep_potential`): the projection does not move away from `x°`, `(k+1) h(ȳ') ≤ k h(ȳ) + h(y)` by convexity, the
bill is at most `2m (h y - min f)`, and `h x° ≤ min f + ε`. The step is projected SGD on the Gaussian smoothing with
the two-point estimate of Nesterov and Spokoiny (Found. Comput. Math. 17 (2017)).
-/

open MeasureTheory ProbabilityTheory Metric
open scoped RealInnerProductSpace NNReal

namespace BcoDim.Lib.Bandit

variable {D : ℕ}

section Gauss

variable {e : Euc D → ℝ} {K : ℝ≥0} (he : LipschitzWith K e)
include he

lemma sq_diff_le (y : Euc D) (σ : ℝ) (w : Euc D) :
    (e (y + σ • w) - e (y - σ • w)) ^ 2 ≤ 4 * (K : ℝ) ^ 2 * σ ^ 2 * ‖w‖ ^ 2 := by
  have h := he.dist_le_mul (y + σ • w) (y - σ • w)
  have hd : (y + σ • w) - (y - σ • w) = (2 * σ) • w := by module
  rw [Real.dist_eq, dist_eq_norm, hd, norm_smul, Real.norm_eq_abs] at h
  have h2 : (e (y + σ • w) - e (y - σ • w)) ^ 2 ≤ ((K : ℝ) * (|2 * σ| * ‖w‖)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  calc _ ≤ _ := h2
    _ = _ := by rw [mul_pow, mul_pow, sq_abs]; ring

lemma integrable_shift_sub_mul_inner (y : Euc D) (σ : ℝ) (u : Euc D) :
    Integrable (fun w => e (y - σ • w) * ⟪w, u⟫) (gaussW D) := by
  simp_rw [sub_smul_eq_add_neg]; exact integrable_shift_mul_inner he y (-σ) u

/-- `E α(W) ⟪W, u⟫ = 2 E e(y + σW) ⟪W, u⟫`, by the symmetry `W ↦ -W`. -/
lemma integral_diff_mul_inner (y : Euc D) (σ : ℝ) (u : Euc D) :
    ∫ w, (e (y + σ • w) - e (y - σ • w)) * ⟪w, u⟫ ∂(gaussW D) =
      2 * ∫ w, e (y + σ • w) * ⟪w, u⟫ ∂(gaussW D) := by
  have hneg : ∫ w, e (y - σ • w) * ⟪w, u⟫ ∂(gaussW D) = -∫ w, e (y + σ • w) * ⟪w, u⟫ ∂(gaussW D) := by
    have h := integral_neg_gaussW (D := D) fun w => e (y + σ • w) * ⟪w, u⟫
    simp only [smul_neg, ← sub_eq_add_neg, inner_neg_left, mul_neg, integral_neg] at h
    linarith
  have hi : Integrable (fun w => e (y + σ • w) * ⟪w, u⟫ - e (y - σ • w) * ⟪w, u⟫) (gaussW D) :=
    (integrable_shift_mul_inner he y σ u).sub (integrable_shift_sub_mul_inner he y σ u)
  simp_rw [sub_mul]
  rw [integral_sub (integrable_shift_mul_inner he y σ u) (integrable_shift_sub_mul_inner he y σ u), hneg]
  ring

/-- The smoothing of a `K`-Lipschitz function is `K`-Lipschitz. -/
lemma smooth_lipschitz (σ : ℝ) : LipschitzWith K (smooth e σ) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  unfold smooth
  rw [Real.dist_eq, ← integral_sub (integrable_shift he x σ) (integrable_shift he y σ)]
  calc |∫ w, e (x + σ • w) - e (y + σ • w) ∂(gaussW D)| ≤ ∫ w, |e (x + σ • w) - e (y + σ • w)| ∂(gaussW D) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _w, (K : ℝ) * dist x y ∂(gaussW D) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => abs_nonneg _) (integrable_const _)
          (Filter.Eventually.of_forall fun w => ?_)
        have h := he.dist_le_mul (x + σ • w) (y + σ • w)
        rwa [Real.dist_eq, dist_add_right] at h
    _ = K * dist x y := by rw [integral_const, probReal_univ, one_smul]

/-- The squared distance of a step averaged over the direction `W`. -/
theorem gauss_step (hc : ConvexOn ℝ Set.univ e) {σ η : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) (m : ℕ) (y x : Euc D) :
    Integrable (fun w => ‖(y - x) - (η / (2 * σ) * (e (y + σ • w) - e (y - σ • w))) • w‖ ^ 2 +
        (η / (2 * σ)) ^ 2 * (2 / (m : ℝ)) * ‖w‖ ^ 2) (gaussW D) ∧
    ∫ w, (‖(y - x) - (η / (2 * σ) * (e (y + σ • w) - e (y - σ • w))) • w‖ ^ 2 +
        (η / (2 * σ)) ^ 2 * (2 / (m : ℝ)) * ‖w‖ ^ 2) ∂(gaussW D) ≤
      ‖y - x‖ ^ 2 - 2 * η * (smooth e σ y - smooth e σ x) +
        η ^ 2 * ((K : ℝ) ^ 2 * ((D : ℝ) ^ 2 + 2 * D) + D / (2 * m * σ ^ 2)) := by
  obtain ⟨A, hA⟩ : ∃ A : Euc D → ℝ, ∀ w, A w = (e (y + σ • w) - e (y - σ • w)) * ⟪w, y - x⟫ :=
    ⟨_, fun w => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Euc D → ℝ, ∀ w, Q w = (e (y + σ • w) - e (y - σ • w)) ^ 2 * ‖w‖ ^ 2 :=
    ⟨_, fun w => rfl⟩
  have hpt : ∀ w, ‖(y - x) - (η / (2 * σ) * (e (y + σ • w) - e (y - σ • w))) • w‖ ^ 2 +
      (η / (2 * σ)) ^ 2 * (2 / (m : ℝ)) * ‖w‖ ^ 2 =
      ‖y - x‖ ^ 2 - 2 * (η / (2 * σ)) * A w + (η / (2 * σ)) ^ 2 * Q w +
        (η / (2 * σ)) ^ 2 * (2 / (m : ℝ)) * ‖w‖ ^ 2 := fun w => by
    rw [hA w, hQ w, norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm]
    ring
  simp_rw [hpt]
  have hc2 : Continuous fun w : Euc D => e (y - σ • w) :=
    he.continuous.comp (continuous_const.sub (continuous_id.const_smul σ))
  have iA : Integrable A (gaussW D) := by
    refine ((integrable_shift_mul_inner he y σ (y - x)).sub (integrable_shift_sub_mul_inner he y σ (y - x))).congr
      (Filter.Eventually.of_forall fun w => ?_)
    simp only [Pi.sub_apply]; rw [hA w]; ring
  have hQle : ∀ w, Q w ≤ 4 * (K : ℝ) ^ 2 * σ ^ 2 * ‖w‖ ^ 4 := fun w => by
    rw [hQ w]
    calc _ ≤ 4 * (K : ℝ) ^ 2 * σ ^ 2 * ‖w‖ ^ 2 * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (sq_diff_le he y σ w) (by positivity)
      _ = _ := by ring
  have hQ0 : ∀ w, 0 ≤ Q w := fun w => by rw [hQ w]; positivity
  have i4 : Integrable (fun w : Euc D => 4 * (K : ℝ) ^ 2 * σ ^ 2 * ‖w‖ ^ 4) (gaussW D) :=
    (integrable_norm_pow_gaussW 4).const_mul _
  have iQ : Integrable Q (gaussW D) := by
    refine i4.mono' ?_ (Filter.Eventually.of_forall fun w => ?_)
    · rw [funext hQ]
      exact (((continuous_shift he y σ).sub hc2).pow 2 |>.mul (continuous_norm.pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (hQ0 w)]; exact hQle w
  have i2 : Integrable (fun w : Euc D => ‖w‖ ^ 2) (gaussW D) := integrable_norm_pow_gaussW 2
  have ia : Integrable (fun w => ‖y - x‖ ^ 2 - 2 * (η / (2 * σ)) * A w) (gaussW D) :=
    (integrable_const _).sub (iA.const_mul _)
  have ib : Integrable (fun w => ‖y - x‖ ^ 2 - 2 * (η / (2 * σ)) * A w + (η / (2 * σ)) ^ 2 * Q w) (gaussW D) :=
    ia.add (iQ.const_mul _)
  have ic : Integrable (fun w => (η / (2 * σ)) ^ 2 * (2 / (m : ℝ)) * ‖w‖ ^ 2) (gaussW D) := i2.const_mul _
  refine ⟨ib.add ic, ?_⟩
  rw [integral_add ib ic, integral_add ia (iQ.const_mul _), integral_sub (integrable_const _) (iA.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_norm_sq]
  have hAint : ∫ w, A w ∂(gaussW D) = 2 * ∫ w, e (y + σ • w) * ⟪w, y - x⟫ ∂(gaussW D) := by
    simp_rw [hA]; exact integral_diff_mul_inner he y σ (y - x)
  have hstein := smooth_sub_ge he hc σ hσ x y
  have hxy : ∀ w, e (y + σ • w) * ⟪w, x - y⟫ = -(e (y + σ • w) * ⟪w, y - x⟫) := fun w => by
    rw [← neg_sub y x, inner_neg_right, mul_neg]
  simp_rw [hxy, integral_neg, mul_neg] at hstein
  have hI : σ * (smooth e σ y - smooth e σ x) ≤ ∫ w, e (y + σ • w) * ⟪w, y - x⟫ ∂(gaussW D) := by
    have h1 : smooth e σ y - smooth e σ x ≤ σ⁻¹ * ∫ w, e (y + σ • w) * ⟪w, y - x⟫ ∂(gaussW D) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hσ.le
    rwa [← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul] at h2
  have hQint : ∫ w, Q w ∂(gaussW D) ≤ 4 * (K : ℝ) ^ 2 * σ ^ 2 * ((D : ℝ) ^ 2 + 2 * D) := by
    rw [← integral_norm_four, ← integral_const_mul]
    exact integral_mono iQ i4 hQle
  rw [hAint]
  have hτσ : η / (2 * σ) * σ = η / 2 := by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hσ.ne']
  have hτ0 : 0 ≤ η / (2 * σ) := div_nonneg hη (mul_pos two_pos hσ).le
  have h1 : 2 * η * (smooth e σ y - smooth e σ x) ≤
      2 * (η / (2 * σ)) * (2 * ∫ w, e (y + σ • w) * ⟪w, y - x⟫ ∂(gaussW D)) := by
    have := mul_le_mul_of_nonneg_left hI (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hτ0)
    have h4 : 4 * (η / (2 * σ)) * (σ * (smooth e σ y - smooth e σ x)) =
        2 * η * (smooth e σ y - smooth e σ x) := by
      linear_combination (4 * (smooth e σ y - smooth e σ x)) * hτσ
    linarith
  have h2 : (η / (2 * σ)) ^ 2 * ∫ w, Q w ∂(gaussW D) ≤ η ^ 2 * ((K : ℝ) ^ 2 * ((D : ℝ) ^ 2 + 2 * D)) := by
    have := mul_le_mul_of_nonneg_left hQint (sq_nonneg (η / (2 * σ)))
    have h5 : (η / (2 * σ)) ^ 2 * σ ^ 2 = (η / 2) ^ 2 := by rw [← mul_pow, hτσ]
    have h4 : (η / (2 * σ)) ^ 2 * (4 * (K : ℝ) ^ 2 * σ ^ 2 * ((D : ℝ) ^ 2 + 2 * D)) =
        η ^ 2 * ((K : ℝ) ^ 2 * ((D : ℝ) ^ 2 + 2 * D)) := by
      linear_combination (4 * (K : ℝ) ^ 2 * ((D : ℝ) ^ 2 + 2 * D)) * h5
    linarith
  have h3 : (η / (2 * σ)) ^ 2 * (2 / (m : ℝ)) * D = η ^ 2 * (D / (2 * m * σ ^ 2)) := by ring
  linarith

end Gauss

/-! ### The potential -/

namespace NearPar

/-- The smoothing error `ε = (5/2) σ √D`. -/
noncomputable def eps (P : NearPar) (D : ℕ) : ℝ := 5 / 2 * P.σ * Real.sqrt D

/-- The second moment bound `B² = (5/2)² (D² + 2D) + D/(2 m σ²)` of the estimate. -/
noncomputable def B2 (P : NearPar) (D : ℕ) : ℝ := (5 / 2) ^ 2 * ((D : ℝ) ^ 2 + 2 * D) + D / (2 * P.m * P.σ ^ 2)

end NearPar

/-- The potential `‖y - x°‖² + η k (h ȳ - h x° + ε)` of the state `(y, ȳ, k)`. -/
noncomputable def nearPot (P : NearPar) (f : Euc D → ℝ) (x₀ : Euc D) (s : NState D) : ℝ :=
  ‖s.1 - x₀‖ ^ 2 + P.η * s.2.2 * (smooth (ext f) P.σ s.2.1 - smooth (ext f) P.σ x₀ + P.eps D)

section Potential

variable (P : NearPar) {f : Euc D → ℝ} (hf : f ∈ LossB D)
include hf

lemma measurable_nearPot (x₀ : Euc D) : Measurable (nearPot P f x₀) := by
  have hh : Continuous (smooth (ext f) P.σ) := (smooth_lipschitz (LossB.ext_lipschitz hf) P.σ).continuous
  have hk : Measurable fun s : NState D => (s.2.2 : ℝ) :=
    measurable_from_nat.comp (measurable_snd.comp measurable_snd)
  have h1 : Measurable fun s : NState D => ‖s.1 - x₀‖ ^ 2 :=
    (continuous_norm.pow 2).measurable.comp (measurable_fst.sub_const x₀)
  have h2 : Measurable fun s : NState D => smooth (ext f) P.σ s.2.1 :=
    hh.measurable.comp (measurable_fst.comp measurable_snd)
  exact h1.add ((measurable_const.mul hk).mul ((h2.sub_const _).add_const _))

/-- One iteration of the near stage: the potential plus `η/(2m)` times the bill rises by at most
`η² B² + 2 η ε` in expectation, under every noise sequence of the class N3. -/
theorem nearStep_potential (hm : 1 ≤ P.m) (hσ : 0 < P.σ) (hη : 0 ≤ P.η) {x₀ : Euc D}
    (hx₀ : x₀ ∈ closedBall (0 : Euc D) 1) (hfx₀ : f x₀ = minB f) {N : NoiseSeq} (hN : N ∈ noiseN3)
    (s : NState D) :
    ENNReal.ofReal (P.η / (2 * P.m)) * (nearStep P).ecostN N (physOracle f) (physBill f) s +
      ∫⁻ s', ENNReal.ofReal (nearPot P f x₀ s') ∂((nearStep P).olawN N (physOracle f) s) ≤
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
  have hA : ENNReal.ofReal (P.η / (2 * P.m)) * (nearStep P).ecostN N (physOracle f) (physBill f) s ≤
      ENNReal.ofReal (P.η * (smooth (ext f) P.σ s.1 - minB f)) := by
    calc _ ≤ ENNReal.ofReal (P.η / (2 * P.m)) * ENNReal.ofReal (2 * P.m * (smooth (ext f) P.σ s.1 - minB f)) := by
          gcongr; exact nearStep_ecost_le P hf hm N s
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
  -- the step averaged over the noise
  obtain ⟨F, hF⟩ : ∃ F : Euc D → ℝ, ∀ w, F w =
      ‖(s.1 - x₀) - (P.η / (2 * P.σ) * (ext f (s.1 + P.σ • w) - ext f (s.1 - P.σ • w))) • w‖ ^ 2 +
        (P.η / (2 * P.σ)) ^ 2 * (2 / (P.m : ℝ)) * ‖w‖ ^ 2 := ⟨_, fun w => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Euc D → (ℕ → ℝ) → ℝ, ∀ w z, G w z =
      ‖(s.1 - x₀) - (P.η / (2 * P.σ) * (ext f (s.1 + P.σ • w) - ext f (s.1 - P.σ • w) + P.nz z)) • w‖ ^ 2 + c :=
    ⟨_, fun w z => rfl⟩
  have hF0 : ∀ w, 0 ≤ F w := fun w => by rw [hF w]; positivity
  obtain ⟨hFi, hFb⟩ := gauss_step he hc hσ hη P.m s.1 x₀
  have hFi' : Integrable F (gaussW D) := by rw [funext hF]; exact hFi
  have hFb' : ∫ w, F w ∂(gaussW D) ≤
      ‖s.1 - x₀‖ ^ 2 - 2 * P.η * (smooth (ext f) P.σ s.1 - smooth (ext f) P.σ x₀) + P.η ^ 2 * P.B2 D := by
    rw [coe_five_halves] at hFb
    simp_rw [hF]
    unfold NearPar.B2
    exact hFb
  have hnoise : ∀ w, ∫⁻ z, ENNReal.ofReal (G w z) ∂noiseOf N ≤ ENNReal.ofReal (F w + c) := fun w => by
    have hi := P.integrable_noise_step hN (s.1 - x₀) w (P.η / (2 * P.σ))
      (ext f (s.1 + P.σ • w) - ext f (s.1 - P.σ • w)) c
    have hX : Integrable (fun z => ‖(s.1 - x₀) - (P.η / (2 * P.σ) *
        (ext f (s.1 + P.σ • w) - ext f (s.1 - P.σ • w) + P.nz z)) • w‖ ^ 2) (noiseOf N) := by
      simpa only [add_zero] using P.integrable_noise_step hN (s.1 - x₀) w (P.η / (2 * P.σ))
        (ext f (s.1 + P.σ • w) - ext f (s.1 - P.σ • w)) 0
    simp_rw [hG]
    rw [← ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall fun z => add_nonneg (sq_nonneg _) hc0),
      integral_add hX (integrable_const c), integral_const, probReal_univ, one_smul, hF]
    exact ENNReal.ofReal_le_ofReal (add_le_add (P.integral_noise_step hN hm _ _ _ _) le_rfl)
  -- one step against the potential
  have hpt : ∀ w z, nearPot P f x₀
      (P.upd (s, w) (fixedHist (physOracle f) (fun t => P.pt t) (2 * P.m) (s, w) z)) ≤ G w z := by
    intro w z
    have hr := retr_dist_sq_le
      (s.1 - P.η • (((ext f (s.1 + P.σ • w) - ext f (s.1 - P.σ • w) + P.nz z) / (2 * P.σ)) • w)) hx₀'
    have hsplit : s.1 - P.η • (((ext f (s.1 + P.σ • w) - ext f (s.1 - P.σ • w) + P.nz z) / (2 * P.σ)) • w) - x₀ =
        (s.1 - x₀) - (P.η / (2 * P.σ) * (ext f (s.1 + P.σ • w) - ext f (s.1 - P.σ • w) + P.nz z)) • w := by
      module
    rw [hsplit] at hr
    rw [hG w z, hc_def]
    unfold nearPot NearPar.upd
    dsimp only
    rw [P.grad_hist hm f (s, w) z]
    dsimp only
    rw [Nat.cast_succ]
    linarith
  have hB : ∫⁻ s', ENNReal.ofReal (nearPot P f x₀ s') ∂((nearStep P).olawN N (physOracle f) s) ≤
      ENNReal.ofReal (‖s.1 - x₀‖ ^ 2 - 2 * P.η * (smooth (ext f) P.σ s.1 - smooth (ext f) P.σ x₀) +
        P.η ^ 2 * P.B2 D + c) := by
    unfold nearStep
    rw [Machine.lintegral_olawN_fixedRead _ _ _ _ (LossB.measurable_physOracle hf) s hΦ]
    have hFc : Integrable (fun w => F w + c) (gaussW D) := hFi'.add (integrable_const c)
    calc _ ≤ ∫⁻ w, ∫⁻ z, ENNReal.ofReal (G w z) ∂noiseOf N ∂(gaussW D) :=
          lintegral_mono fun w => lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hpt w z)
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

end Potential

end BcoDim.Lib.Bandit
