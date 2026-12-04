/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.Run
public import BcoDim.Width.Bern

@[expose] public section

/-!
# One round of Lemma C.2 of the paper in a direction

For a direction `x` and the state `s` before round `t`, the relative step of the quadratic form of the precision is
`y = κ λ D (⟨W, S x⟩²/‖S x‖² - 1)` (`yInc`), so that `‖S' x‖² = ‖S x‖² (1 + y)` on the run
(`Blk.norm_run_succ_S_sq_eq_mul`) and `‖S x‖² y = κ ⟨x, H x⟩` (`norm_sq_mul_yInc`). Step 1 of the paper:

* (a) `|y| ≤ ȳ` (`Blk.abs_yInc_le_ybar`);
* (b) `E exp(|y|/(5 κ λ D_max)) ≤ 2` (`Blk.lintegral_exp_abs_yInc_le`), from `|y| ≤ κλD_max (⟨W, u⟩² + 1)`, `‖u‖ ≤ 1`;
* (c) `E y ≥ -κλ/(dn)` on a stable cloud of round `t ≥ 1` (`Blk.integral_yInc_ge`), by (bias-b) and `H̄ ⪰ 0`; and
  the identity `‖S x‖² E y = W ⟨x, H̄ x⟩ - κ ⟨x, E₂ x⟩` (`Blk.norm_sq_mul_integral_yInc`) that Step 4 reads;
* (d) `E|y| ≤ 0.97 κ λ D_max` (`Blk.integral_abs_yInc_le`), by `E|G² - 1| ≤ 0.97`;
* (e) `log(1 + y) ≥ y - y²` for `|y| ≤ 1/4` (`sub_sq_le_log_one_add`; the paper's `|y| ≤ 1/2` is not needed, since
  `ȳ ≤ 1/4`).

And the measurability of `y` in the tuple of the state and the randomness of the round, and of the stable set
`StabAB ∧ StabC` of states.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Width

open BcoDim.Anchor

variable {d : ℕ}

/-- The relative step of `|x|²_P` in round `t`: `y = κ λ D (⟨w, S x⟩²/‖S x‖² - 1)`. -/
noncomputable def yInc (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ) (s : LGState d) (x w : Euc d) (z : ℝ) : ℝ :=
  kap p * p.lam * rdD p φ σ t s w z * (⟪w, s.S x⟫ ^ 2 / ‖s.S x‖ ^ 2 - 1)

theorem yInc_round_zero (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (s : LGState d) (x w : Euc d) (z : ℝ) :
    yInc p φ σ 0 s x w z = 0 := by
  simp [yInc, rdD, dtrunc_zero]

/-- `‖S x‖² y = κ ⟨x, H x⟩`. -/
theorem norm_sq_mul_yInc (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ) (s : LGState d) (x w : Euc d) (z : ℝ) :
    ‖s.S x‖ ^ 2 * yInc p φ σ t s x w z = kap p * ⟪x, rdH p φ σ t s w z x⟫ := by
  rw [inner_rdH, real_inner_self_eq_norm_sq]
  by_cases h : ‖s.S x‖ = 0
  · have h0 : s.S x = 0 := norm_eq_zero.1 h
    simp [yInc, h0]
  · simp only [yInc]
    field_simp

theorem sq_inner_div_norm_sq_le (w v : Euc d) : ⟪w, v⟫ ^ 2 / ‖v‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  by_cases h : ‖v‖ = 0
  · rw [h]
    simp
  · rw [div_le_iff₀ (by positivity)]
    have h2 : |⟪w, v⟫| ^ 2 ≤ (‖w‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm w v) 2
    rwa [sq_abs, mul_pow] at h2

theorem sq_inner_div_norm_sq_nonneg (w v : Euc d) : 0 ≤ ⟪w, v⟫ ^ 2 / ‖v‖ ^ 2 := by positivity

/-- The unit direction `u = S x/‖S x‖` (`0` if `S x = 0`). -/
noncomputable def unitDir (v : Euc d) : Euc d := (‖v‖)⁻¹ • v

theorem norm_unitDir_le (v : Euc d) : ‖unitDir v‖ ≤ 1 := by
  rw [unitDir, norm_smul, norm_inv, norm_norm]
  by_cases h : ‖v‖ = 0
  · rw [h]; simp
  · rw [inv_mul_cancel₀ h]

theorem norm_unitDir_of_ne (v : Euc d) (hv : v ≠ 0) : ‖unitDir v‖ = 1 := by
  rw [unitDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

theorem sq_inner_unitDir (w v : Euc d) : ⟪w, unitDir v⟫ ^ 2 = ⟪w, v⟫ ^ 2 / ‖v‖ ^ 2 := by
  rw [unitDir, inner_smul_right, mul_pow, inv_pow, div_eq_inv_mul]

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

/-- On the run, `‖S_{t+1} x‖² = ‖S_t x‖² (1 + y_t)`. -/
theorem norm_run_succ_S_sq_eq_mul (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) (t : ℕ) (x : Euc d) :
    ‖((anchorPar k d n).run φ σ w z (t + 1)).S x‖ ^ 2 = ‖((anchorPar k d n).run φ σ w z t).S x‖ ^ 2 *
      (1 + yInc (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) x (w t) (z t)) := by
  rw [hb.norm_run_succ_S_sq]
  set s := (anchorPar k d n).run φ σ w z t
  by_cases h : ‖s.S x‖ = 0
  · have h0 : s.S x = 0 := norm_eq_zero.1 h
    simp [h0]
  · simp only [yInc]
    field_simp

/-- Step 1 (a): `|y| ≤ ȳ`. -/
theorem abs_yInc_le_ybar (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ) (s : LGState d) (x w : Euc d) (z : ℝ) :
    |yInc (anchorPar k d n) φ σ t s x w z| ≤ (anchorPar k d n).ybar := by
  set p := anchorPar k d n
  have hk := hb.kap_pos
  have hl := hb.lam_pos
  have hD := hb.Dmax_pos
  have hW := hb.Wmax_pos
  simp only [LGPar.ybar, ← kap_eq_LGPar_kap]
  set D := rdD p φ σ t s w z
  by_cases h0 : D = 0
  · simp only [yInc]
    rw [show rdD p φ σ t s w z = 0 from h0]
    simp only [mul_zero, zero_mul, abs_zero]
    positivity
  · have hw : ‖w‖ ≤ p.Wmax := norm_le_Wmax_of_rdD p h0
    have hDle : |D| ≤ p.Dmax := abs_rdD_le p hD.le φ σ t s w z
    have hr0 := sq_inner_div_norm_sq_nonneg w (s.S x)
    have hr1 := sq_inner_div_norm_sq_le w (s.S x)
    have hw2 : ‖w‖ ^ 2 ≤ p.Wmax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
    have habs : |⟪w, s.S x⟫ ^ 2 / ‖s.S x‖ ^ 2 - 1| ≤ p.Wmax ^ 2 + 1 := by
      rw [abs_le]; constructor <;> linarith
    simp only [yInc]
    rw [abs_mul, abs_mul, abs_of_pos (mul_pos hk hl)]
    calc kap p * p.lam * |D| * |⟪w, s.S x⟫ ^ 2 / ‖s.S x‖ ^ 2 - 1| ≤
        kap p * p.lam * p.Dmax * (p.Wmax ^ 2 + 1) := by gcongr

/-- `|y| ≤ κ λ D_max (⟨w, u⟩² + 1)`, `u = S x/‖S x‖`. -/
theorem abs_yInc_le_proj (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ) (s : LGState d) (x w : Euc d) (z : ℝ) :
    |yInc (anchorPar k d n) φ σ t s x w z| ≤
      kap (anchorPar k d n) * (anchorPar k d n).lam * (anchorPar k d n).Dmax * (⟪w, unitDir (s.S x)⟫ ^ 2 + 1) := by
  set p := anchorPar k d n
  have hk := hb.kap_pos
  have hl := hb.lam_pos
  have hD := hb.Dmax_pos
  have hDle : |rdD p φ σ t s w z| ≤ p.Dmax := abs_rdD_le p hD.le φ σ t s w z
  have hr0 := sq_inner_div_norm_sq_nonneg w (s.S x)
  have habs : |⟪w, s.S x⟫ ^ 2 / ‖s.S x‖ ^ 2 - 1| ≤ ⟪w, unitDir (s.S x)⟫ ^ 2 + 1 := by
    rw [sq_inner_unitDir, abs_le]; constructor <;> linarith
  simp only [yInc]
  rw [abs_mul, abs_mul, abs_of_pos (mul_pos hk hl)]
  gcongr

/-- `|y| ≤ κ λ D_max |⟨w, u⟩² - 1|`, `u = S x/‖S x‖`. -/
theorem abs_yInc_le_proj' (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ) (s : LGState d) (x w : Euc d) (z : ℝ) :
    |yInc (anchorPar k d n) φ σ t s x w z| ≤
      kap (anchorPar k d n) * (anchorPar k d n).lam * (anchorPar k d n).Dmax * |⟪w, unitDir (s.S x)⟫ ^ 2 - 1| := by
  set p := anchorPar k d n
  have hk := hb.kap_pos
  have hl := hb.lam_pos
  have hD := hb.Dmax_pos
  have hDle : |rdD p φ σ t s w z| ≤ p.Dmax := abs_rdD_le p hD.le φ σ t s w z
  simp only [yInc]
  rw [abs_mul, abs_mul, abs_of_pos (mul_pos hk hl), sq_inner_unitDir]
  gcongr

/-- Step 1 (b): `E exp(|y|/(5 κ λ D_max)) ≤ 2`. -/
theorem lintegral_exp_abs_yInc_le (φ : Euc d → ℝ) (σ : ℝ) (ν₀ : ProbabilityMeasure ℝ) (t : ℕ) (s : LGState d)
    (x : Euc d) :
    ∫⁻ q, ENNReal.ofReal (exp (|yInc (anchorPar k d n) φ σ t s x q.1 q.2| /
        (5 * (kap (anchorPar k d n) * (anchorPar k d n).lam * (anchorPar k d n).Dmax)))) ∂(nuN d ν₀) ≤ 2 := by
  set p := anchorPar k d n
  set c := kap p * p.lam * p.Dmax
  have hc : 0 < c := mul_pos (mul_pos hb.kap_pos hb.lam_pos) hb.Dmax_pos
  set u := unitDir (s.S x)
  have hu := norm_unitDir_le (s.S x)
  have hpt : ∀ q : Euc d × ℝ, ENNReal.ofReal (exp (|yInc p φ σ t s x q.1 q.2| / (5 * c))) ≤
      ENNReal.ofReal (exp ((⟪q.1, u⟫ ^ 2 + 1) / 5)) := by
    intro q
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := hb.abs_yInc_le_proj φ σ t s x q.1 q.2
    nlinarith
  have hF : Measurable fun g : ℝ => ENNReal.ofReal (exp ((g ^ 2 + 1) / 5)) := by fun_prop
  calc _ ≤ ∫⁻ q : Euc d × ℝ, ENNReal.ofReal (exp ((⟪q.1, u⟫ ^ 2 + 1) / 5)) ∂(nuN d ν₀) := lintegral_mono hpt
    _ = ∫⁻ w, ENNReal.ofReal (exp ((⟪w, u⟫ ^ 2 + 1) / 5)) ∂(gam d) :=
        lintegral_nu_fstN ν₀ (F := fun w => ENNReal.ofReal (exp ((⟪w, u⟫ ^ 2 + 1) / 5))) (by fun_prop)
    _ = ∫⁻ g, ENNReal.ofReal (exp (((‖u‖ * g) ^ 2 + 1) / 5)) ∂(gaussianReal 0 1) :=
        lintegral_inner_gam (F := fun g => ENNReal.ofReal (exp ((g ^ 2 + 1) / 5))) hF u
    _ = ENNReal.ofReal (∫ g, exp ((‖u‖ ^ 2 * g ^ 2 + 1) / 5) ∂(gaussianReal 0 1)) := by
        rw [ofReal_integral_eq_lintegral_ofReal
          (integrable_exp_sq_add_one_div_five ‖u‖ (by rwa [abs_norm]))
          (Filter.Eventually.of_forall fun _ => (exp_pos _).le)]
        congr 1
        ext g
        rw [mul_pow]
    _ ≤ ENNReal.ofReal 2 :=
        ENNReal.ofReal_le_ofReal (integral_exp_sq_add_one_div_five_le ‖u‖ (by rwa [abs_norm]))
    _ = 2 := by simp

/-- Step 1 (d): `E|y| ≤ 0.97 κ λ D_max` when `S x ≠ 0`. -/
theorem integral_abs_yInc_le (φ : Euc d → ℝ) (σ : ℝ) (ν₀ : ProbabilityMeasure ℝ) (t : ℕ) (s : LGState d) (x : Euc d)
    (hx : s.S x ≠ 0) :
    ∫ q, |yInc (anchorPar k d n) φ σ t s x q.1 q.2| ∂(nuN d ν₀) ≤
      0.97 * (kap (anchorPar k d n) * (anchorPar k d n).lam * (anchorPar k d n).Dmax) := by
  set p := anchorPar k d n
  set c := kap p * p.lam * p.Dmax
  have hc : 0 < c := mul_pos (mul_pos hb.kap_pos hb.lam_pos) hb.Dmax_pos
  set u := unitDir (s.S x)
  have hu : ‖u‖ = 1 := norm_unitDir_of_ne _ hx
  have hFm : Measurable fun g : ℝ => |g ^ 2 - 1| := by fun_prop
  have hint_g : Integrable (fun w : Euc d => |⟪w, u⟫ ^ 2 - 1|) (gam d) := by
    refine integrable_inner_gam_comp hFm u ?_
    simp only [hu, one_mul]
    have hsq : Integrable (fun g : ℝ => g ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
    exact (hsq.sub (integrable_const 1)).abs
  have hint : Integrable (fun q : Euc d × ℝ => c * |⟪q.1, u⟫ ^ 2 - 1|) (nuN d ν₀) :=
    (hint_g.comp_fst (ν₀ : Measure ℝ)).const_mul c
  calc ∫ q, |yInc p φ σ t s x q.1 q.2| ∂(nuN d ν₀) ≤ ∫ q : Euc d × ℝ, c * |⟪q.1, u⟫ ^ 2 - 1| ∂(nuN d ν₀) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) hint
          (Filter.Eventually.of_forall fun q => hb.abs_yInc_le_proj' φ σ t s x q.1 q.2)
    _ = c * ∫ w, |⟪w, u⟫ ^ 2 - 1| ∂(gam d) := by
        rw [integral_const_mul]
        congr 1
        rw [integral_fun_fst (fun w : Euc d => |⟪w, u⟫ ^ 2 - 1|)]
        simp
    _ = c * ∫ g, |g ^ 2 - 1| ∂(gaussianReal 0 1) := by
        rw [integral_inner_gam_comp hFm u, hu]
        simp
    _ ≤ c * 0.97 := mul_le_mul_of_nonneg_left integral_abs_sq_sub_one_gaussianReal_le hc.le
    _ = 0.97 * c := by ring

end Blk

/-! ## The mean of the step -/

/-- The read `D` of a frozen state is a measurable function of the randomness of the round. -/
theorem measurable_rdD (p : LGPar d) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (t : ℕ) (s : LGState d) :
    Measurable (fun q : Euc d × ℝ => rdD p φ σ t s q.1 q.2) := by
  have hy : Continuous (fun q : Euc d × ℝ => φ (s.play q.1) + σ * q.2) := by
    simp only [LGState.play]; fun_prop
  unfold rdD LGPar.dtrunc
  by_cases ht : t = 0
  · simp [ht]
  · simp only [ht, ↓reduceIte]
    refine Measurable.ite ?_ (hy.sub continuous_const).measurable measurable_const
    rw [Set.ofPred_and]
    exact (measurableSet_le (hy.sub continuous_const).abs.measurable measurable_const).inter
      (measurableSet_le continuous_fst.norm.measurable measurable_const)

/-- The read `H` as a function of the randomness of the round is measurable. -/
theorem measurable_rdH (p : LGPar d) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (t : ℕ) (s : LGState d) :
    Measurable (fun q : Euc d × ℝ => rdH p φ σ t s q.1 q.2) := by
  have hD : Measurable (fun q : Euc d × ℝ => rdD p φ σ t s q.1 q.2) :=
    measurable_rdD p hφ σ t s
  have hc : Continuous (fun q : Euc d × ℝ => (ContinuousLinearMap.adjoint s.S).comp
      ((InnerProductSpace.rankOne ℝ q.1 q.1 - ContinuousLinearMap.id ℝ (Euc d)).comp s.S)) := by
    refine continuous_clm_apply.2 fun y => ?_
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply,
      InnerProductSpace.rankOne_apply, ContinuousLinearMap.id_apply]
    fun_prop
  exact (measurable_const.mul hD).smul hc.measurable

/-- `‖H‖ ≤ λ D_max ‖S‖² (‖w‖² + 1)`. -/
theorem norm_rdH_le (p : LGPar d) (hD : 0 ≤ p.Dmax) (hl : 0 ≤ p.lam) (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ)
    (s : LGState d) (w : Euc d) (z : ℝ) :
    ‖rdH p φ σ t s w z‖ ≤ p.lam * p.Dmax * ‖s.S‖ ^ 2 * (‖w‖ ^ 2 + 1) := by
  have hDle := abs_rdD_le p hD φ σ t s w z
  rw [rdH, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hl]
  have h1 : ‖(ContinuousLinearMap.adjoint s.S).comp
      ((InnerProductSpace.rankOne ℝ w w - ContinuousLinearMap.id ℝ (Euc d)).comp s.S)‖ ≤
      ‖s.S‖ * ((‖w‖ * ‖w‖ + 1) * ‖s.S‖) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) (norm_nonneg _)
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    rw [InnerProductSpace.norm_rankOne]
    gcongr
    exact ContinuousLinearMap.norm_id_le
  calc p.lam * |rdD p φ σ t s w z| * ‖(ContinuousLinearMap.adjoint s.S).comp
        ((InnerProductSpace.rankOne ℝ w w - ContinuousLinearMap.id ℝ (Euc d)).comp s.S)‖ ≤
      p.lam * p.Dmax * (‖s.S‖ * ((‖w‖ * ‖w‖ + 1) * ‖s.S‖)) := by gcongr
    _ = p.lam * p.Dmax * ‖s.S‖ ^ 2 * (‖w‖ ^ 2 + 1) := by ring

theorem integrable_rdH (p : LGPar d) (hD : 0 ≤ p.Dmax) (hl : 0 ≤ p.lam) {φ : Euc d → ℝ} (hφ : Continuous φ)
    (σ : ℝ) (ν₀ : ProbabilityMeasure ℝ) (t : ℕ) (s : LGState d) :
    Integrable (fun q : Euc d × ℝ => rdH p φ σ t s q.1 q.2) (nuN d ν₀) := by
  have hb : Integrable (fun q : Euc d × ℝ => p.lam * p.Dmax * ‖s.S‖ ^ 2 * (‖q.1‖ ^ 2 + 1)) (nuN d ν₀) := by
    have h := ((integrable_norm_pow_gam (d := d) 2).add (integrable_const 1)).comp_fst (ν₀ : Measure ℝ)
    exact h.const_mul _
  refine hb.mono' (measurable_rdH p hφ σ t s).aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => norm_rdH_le p hD hl φ σ t s q.1 q.2)

/-- `E ⟨x, H x⟩ = ⟨x, Ĥ x⟩`. -/
theorem integral_inner_rdH (p : LGPar d) (hD : 0 ≤ p.Dmax) (hl : 0 ≤ p.lam) {φ : Euc d → ℝ} (hφ : Continuous φ)
    (σ : ℝ) (ν₀ : ProbabilityMeasure ℝ) (t : ℕ) (s : LGState d) (x : Euc d) :
    ∫ q, ⟪x, rdH p φ σ t s q.1 q.2 x⟫ ∂(nuN d ν₀) = ⟪x, meanHN p φ σ ν₀ t s x⟫ := by
  have hI := integrable_rdH p hD hl hφ σ ν₀ t s
  rw [meanHN, ContinuousLinearMap.integral_apply hI, ← integral_inner (hI.apply_continuousLinearMap x)]

/-- `E y = κ ⟨x, Ĥ x⟩/‖S x‖²`. -/
theorem integral_yInc_eq (p : LGPar d) (hD : 0 ≤ p.Dmax) (hl : 0 ≤ p.lam) {φ : Euc d → ℝ} (hφ : Continuous φ)
    (σ : ℝ) (ν₀ : ProbabilityMeasure ℝ) (t : ℕ) (s : LGState d) (x : Euc d) (hx : s.S x ≠ 0) :
    ∫ q, yInc p φ σ t s x q.1 q.2 ∂(nuN d ν₀) = kap p * ⟪x, meanHN p φ σ ν₀ t s x⟫ / ‖s.S x‖ ^ 2 := by
  have hn : ‖s.S x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  have hpt : ∀ q : Euc d × ℝ, yInc p φ σ t s x q.1 q.2 = kap p / ‖s.S x‖ ^ 2 * ⟪x, rdH p φ σ t s q.1 q.2 x⟫ := by
    intro q
    rw [div_mul_eq_mul_div, ← norm_sq_mul_yInc, mul_div_cancel_left₀ _ hn]
  simp_rw [hpt]
  rw [integral_const_mul, integral_inner_rdH p hD hl hφ σ ν₀ t s x]
  ring

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

/-- The identity of Step 4: `‖S x‖² E y = W ⟨x, H̄ x⟩ - κ ⟨x, E₂ x⟩`. -/
theorem norm_sq_mul_integral_yInc {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (ν₀ : ProbabilityMeasure ℝ) (t : ℕ)
    (s : LGState d) (x : Euc d) (hx : s.S x ≠ 0) :
    ‖s.S x‖ ^ 2 * ∫ q, yInc (anchorPar k d n) φ σ t s x q.1 q.2 ∂(nuN d ν₀) =
      (anchorPar k d n).wRead * ⟪x, cloudHess φ s x⟫ -
        kap (anchorPar k d n) * ⟪x, biasHN (anchorPar k d n) φ σ ν₀ t s x⟫ := by
  have hn : ‖s.S x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  rw [integral_yInc_eq _ hb.Dmax_pos.le hb.lam_pos.le hφ σ ν₀ t s x hx, mul_div_cancel₀ _ hn, wRead_eq]
  have hm : meanHN (anchorPar k d n) φ σ ν₀ t s = (anchorPar k d n).lam • cloudHess φ s -
      biasHN (anchorPar k d n) φ σ ν₀ t s := by
    rw [biasHN]; abel
  rw [hm]
  simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, inner_sub_right,
    inner_smul_right]
  ring

/-- Step 1 (c): on a stable cloud of round `t ≥ 1`, `E y ≥ -κ λ/(d n)`. -/
theorem integral_yInc_ge (hCF : CloudFacts) (hBB : BiasBN) {φ : Euc d → ℝ} (hφc : ConvexOn ℝ Set.univ φ)
    (hφL : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {ν₀ : ProbabilityMeasure ℝ} (hν : ν₀ ∈ subG1Laws)
    {t : ℕ} (ht : 1 ≤ t) {s : LGState d}
    (hSA : ∀ x, s.S (s.A x) = x) (hAB : (anchorPar k d n).StabAB s) (hC : (anchorPar k d n).StabC φ s)
    (x : Euc d) (hx : s.S x ≠ 0) :
    -(kap (anchorPar k d n) * (anchorPar k d n).lam / (d * n)) ≤
      ∫ q, yInc (anchorPar k d n) φ σ t s x q.1 q.2 ∂(nuN d ν₀) := by
  set p := anchorPar k d n
  have hn : 0 < ‖s.S x‖ ^ 2 := by positivity
  have hcont : Continuous φ := hφL.continuous
  have hH : 0 ≤ ⟪x, cloudHess φ s x⟫ := (hCF d φ hφc hφL s hSA).1 x
  have hB := hBB k hb.valid d n hb.one_le_d hb.two_le_n hb.size φ hφc hφL σ hσ0 hσ1 ν₀ hν t ht s hSA hAB hC x
  have hrate : biasHRate p ≤ p.lam / (d * n) := by
    simp only [biasHRate]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hE : ⟪x, biasHN p φ σ ν₀ t s x⟫ ≤ ‖s.S x‖ ^ 2 * (p.lam / (d * n)) :=
    (le_abs_self _).trans (hB.trans (mul_le_mul_of_nonneg_left hrate hn.le))
  have hid := hb.norm_sq_mul_integral_yInc hcont σ ν₀ t s x hx
  rw [wRead_eq] at hid
  have hk := hb.kap_pos
  have hl := hb.lam_pos
  have h1 : ‖s.S x‖ ^ 2 * (-(kap p * p.lam / (d * n))) ≤ ‖s.S x‖ ^ 2 * ∫ q, yInc p φ σ t s x q.1 q.2 ∂(nuN d ν₀) := by
    rw [hid]
    have : kap p * ⟪x, biasHN p φ σ ν₀ t s x⟫ ≤ kap p * (‖s.S x‖ ^ 2 * (p.lam / (d * n))) :=
      mul_le_mul_of_nonneg_left hE hk.le
    have h2 : 0 ≤ kap p * p.lam * ⟪x, cloudHess φ s x⟫ := mul_nonneg (mul_nonneg hk.le hl.le) hH
    have h3 : ‖s.S x‖ ^ 2 * (-(kap p * p.lam / (d * n))) = -(kap p * (‖s.S x‖ ^ 2 * (p.lam / (d * n)))) := by ring
    linarith
  exact le_of_mul_le_mul_left h1 hn

end Blk

/-! ## Step 1 (e) -/

/-- `log(1 + y) ≥ y - y²` for `|y| ≤ 1/4`. -/
theorem sub_sq_le_log_one_add {y : ℝ} (hy : |y| ≤ 1 / 4) : y - y ^ 2 ≤ log (1 + y) := by
  have h1 : |-y| < 1 := by rw [abs_neg]; linarith
  have h := abs_log_sub_add_sum_range_le h1 2
  simp only [sum_range_succ, sum_range_zero, zero_add, abs_neg] at h
  have hy0 : 0 ≤ |y| := abs_nonneg y
  have hden : 0 < 1 - |y| := by linarith
  have hcube : |y| ^ (2 + 1) / (1 - |y|) ≤ y ^ 2 / 3 := by
    rw [div_le_iff₀ hden, pow_succ, ← sq_abs y]
    nlinarith [sq_nonneg |y|]
  have h2 := (abs_le.1 (h.trans hcube)).1
  norm_num at h2
  nlinarith [sq_nonneg y]

/-- `exp(y - y²) ≤ 1 + y` for `|y| ≤ 1/4`. -/
theorem exp_sub_sq_le_one_add {y : ℝ} (hy : |y| ≤ 1 / 4) : exp (y - y ^ 2) ≤ 1 + y := by
  have hpos : 0 < 1 + y := by have := neg_abs_le y; linarith
  rw [← exp_log hpos]
  exact exp_le_exp.2 (sub_sq_le_log_one_add hy)

/-! ## Measurability -/

theorem measurable_yInc_tup (p : LGPar d) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (t : ℕ) (x : Euc d) :
    Measurable (fun a : Tup d × (Euc d × ℝ) => yInc p φ σ t (ofTup a.1) x a.2.1 a.2.2) := by
  have hD := measurable_rdD_tup p hφ σ t
  have hc1 : Continuous (fun a : Tup d × (Euc d × ℝ) => ⟪a.2.1, (ofTup a.1).S x⟫ ^ 2) := by
    simp only [ofTup]; fun_prop
  have hc2 : Continuous (fun a : Tup d × (Euc d × ℝ) => ‖(ofTup a.1).S x‖ ^ 2) := by
    simp only [ofTup]; fun_prop
  simp only [yInc]
  exact (measurable_const.mul hD).mul ((hc1.measurable.div hc2.measurable).sub measurable_const)

/-- The level of a cloud is a measurable function of the tuple of the state. -/
theorem measurable_cloudMean_tup {φ : Euc d → ℝ} (hφ : Continuous φ) :
    Measurable (fun a : Tup d => cloudMean φ (ofTup a)) := by
  have hc : Continuous (fun p : Tup d × Euc d => φ ((ofTup p.1).play p.2)) := by
    simp only [ofTup, LGState.play]; fun_prop
  exact (hc.measurable.stronglyMeasurable.integral_prod_right' (ν := gam d)).measurable

end BcoDim.Width
