/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.SandStep
public import BcoDim.Field.Anchor.Spec.P1

@[expose] public section

/-!
# The sandwich, one step, under a field noise

The moments of the relative step `y_t` of `|x|²_P` (`BcoDim/Width/SandStep.lean`) under a noise law `κ` of the round:
`y_t` reads the noise only through the truncated `D_t`, so its exponential moment and its absolute mean are bounds on
functions of the exploration vector, whose law under `nuF d κ` is `N(0, I)`; its mean is `κ ⟨x, Ĥ x⟩/‖S x‖²` with
`Ĥ = meanHF` and (bias-b) for noise laws (`Width.BiasBF`) bounds it below. The proofs are those of the N3 file.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Probability

namespace BcoDim.Width

open BcoDim.Anchor

variable {d : ℕ}

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

/-- Step 1 (b): `E exp(|y|/(5 κ λ D_max)) ≤ 2`. -/
theorem lintegral_exp_abs_yInc_leF (φ : Euc d → ℝ) (σ : ℝ) (κ : NoiseLaw (Euc d)) (t : ℕ) (s : LGState d)
    (x : Euc d) :
    ∫⁻ q, ENNReal.ofReal (exp (|yInc (anchorPar k d n) φ σ t s x q.1 q.2| /
        (5 * (kap (anchorPar k d n) * (anchorPar k d n).lam * (anchorPar k d n).Dmax)))) ∂(nuF d κ) ≤ 2 := by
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
  calc _ ≤ ∫⁻ q : Euc d × ℝ, ENNReal.ofReal (exp ((⟪q.1, u⟫ ^ 2 + 1) / 5)) ∂(nuF d κ) := lintegral_mono hpt
    _ = ∫⁻ w, ENNReal.ofReal (exp ((⟪w, u⟫ ^ 2 + 1) / 5)) ∂(gam d) :=
        κ.lintegral_mix_fst (gam d) (F := fun w => ENNReal.ofReal (exp ((⟪w, u⟫ ^ 2 + 1) / 5))) (by fun_prop)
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
theorem integral_abs_yInc_leF (φ : Euc d → ℝ) (σ : ℝ) (κ : NoiseLaw (Euc d)) (t : ℕ) (s : LGState d) (x : Euc d)
    (hx : s.S x ≠ 0) :
    ∫ q, |yInc (anchorPar k d n) φ σ t s x q.1 q.2| ∂(nuF d κ) ≤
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
  have hint : Integrable (fun q : Euc d × ℝ => c * |⟪q.1, u⟫ ^ 2 - 1|) (nuF d κ) :=
    (κ.integrable_mix_fst (gam d) hint_g).const_mul c
  calc ∫ q, |yInc p φ σ t s x q.1 q.2| ∂(nuF d κ) ≤ ∫ q : Euc d × ℝ, c * |⟪q.1, u⟫ ^ 2 - 1| ∂(nuF d κ) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) hint
          (Filter.Eventually.of_forall fun q => hb.abs_yInc_le_proj' φ σ t s x q.1 q.2)
    _ = c * ∫ w, |⟪w, u⟫ ^ 2 - 1| ∂(gam d) := by
        rw [integral_const_mul]
        congr 1
        exact κ.integral_mix_fst (gam d)
          (by fun_prop : Continuous fun w : Euc d => |⟪w, u⟫ ^ 2 - 1|).aestronglyMeasurable
    _ = c * ∫ g, |g ^ 2 - 1| ∂(gaussianReal 0 1) := by
        rw [integral_inner_gam_comp hFm u, hu]
        simp
    _ ≤ c * 0.97 := mul_le_mul_of_nonneg_left integral_abs_sq_sub_one_gaussianReal_le hc.le
    _ = 0.97 * c := by ring

end Blk


theorem integrable_rdHF (p : LGPar d) (hD : 0 ≤ p.Dmax) (hl : 0 ≤ p.lam) {φ : Euc d → ℝ} (hφ : Continuous φ)
    (σ : ℝ) (κ : NoiseLaw (Euc d)) (t : ℕ) (s : LGState d) :
    Integrable (fun q : Euc d × ℝ => rdH p φ σ t s q.1 q.2) (nuF d κ) := by
  have hb : Integrable (fun q : Euc d × ℝ => p.lam * p.Dmax * ‖s.S‖ ^ 2 * (‖q.1‖ ^ 2 + 1)) (nuF d κ) := by
    have h := κ.integrable_mix_fst (gam d) ((integrable_norm_pow_gam (d := d) 2).add (integrable_const 1))
    exact h.const_mul _
  refine hb.mono' (measurable_rdH p hφ σ t s).aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => norm_rdH_le p hD hl φ σ t s q.1 q.2)

/-- `E ⟨x, H x⟩ = ⟨x, Ĥ x⟩`. -/
theorem integral_inner_rdHF (p : LGPar d) (hD : 0 ≤ p.Dmax) (hl : 0 ≤ p.lam) {φ : Euc d → ℝ} (hφ : Continuous φ)
    (σ : ℝ) (κ : NoiseLaw (Euc d)) (t : ℕ) (s : LGState d) (x : Euc d) :
    ∫ q, ⟪x, rdH p φ σ t s q.1 q.2 x⟫ ∂(nuF d κ) = ⟪x, meanHF p φ σ κ t s x⟫ := by
  have hI := integrable_rdHF p hD hl hφ σ κ t s
  rw [meanHF, ContinuousLinearMap.integral_apply hI, ← integral_inner (hI.apply_continuousLinearMap x)]

/-- `E y = κ ⟨x, Ĥ x⟩/‖S x‖²`. -/
theorem integral_yInc_eqF (p : LGPar d) (hD : 0 ≤ p.Dmax) (hl : 0 ≤ p.lam) {φ : Euc d → ℝ} (hφ : Continuous φ)
    (σ : ℝ) (κ : NoiseLaw (Euc d)) (t : ℕ) (s : LGState d) (x : Euc d) (hx : s.S x ≠ 0) :
    ∫ q, yInc p φ σ t s x q.1 q.2 ∂(nuF d κ) = kap p * ⟪x, meanHF p φ σ κ t s x⟫ / ‖s.S x‖ ^ 2 := by
  have hn : ‖s.S x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  have hpt : ∀ q : Euc d × ℝ, yInc p φ σ t s x q.1 q.2 = kap p / ‖s.S x‖ ^ 2 * ⟪x, rdH p φ σ t s q.1 q.2 x⟫ := by
    intro q
    rw [div_mul_eq_mul_div, ← norm_sq_mul_yInc, mul_div_cancel_left₀ _ hn]
  simp_rw [hpt]
  rw [integral_const_mul, integral_inner_rdHF p hD hl hφ σ κ t s x]
  ring

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

/-- The identity of Step 4: `‖S x‖² E y = W ⟨x, H̄ x⟩ - κ ⟨x, E₂ x⟩`. -/
theorem norm_sq_mul_integral_yIncF {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (κ : NoiseLaw (Euc d)) (t : ℕ)
    (s : LGState d) (x : Euc d) (hx : s.S x ≠ 0) :
    ‖s.S x‖ ^ 2 * ∫ q, yInc (anchorPar k d n) φ σ t s x q.1 q.2 ∂(nuF d κ) =
      (anchorPar k d n).wRead * ⟪x, cloudHess φ s x⟫ -
        kap (anchorPar k d n) * ⟪x, biasHF (anchorPar k d n) φ σ κ t s x⟫ := by
  have hn : ‖s.S x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  rw [integral_yInc_eqF _ hb.Dmax_pos.le hb.lam_pos.le hφ σ κ t s x hx, mul_div_cancel₀ _ hn, wRead_eq]
  have hm : meanHF (anchorPar k d n) φ σ κ t s = (anchorPar k d n).lam • cloudHess φ s -
      biasHF (anchorPar k d n) φ σ κ t s := by
    rw [biasHF]; abel
  rw [hm]
  simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, inner_sub_right,
    inner_smul_right]
  ring

/-- Step 1 (c): on a stable cloud of round `t ≥ 1`, `E y ≥ -κ λ/(d n)`. -/
theorem integral_yInc_geF (hCF : CloudFacts) (hBB : BiasBF) {φ : Euc d → ℝ} (hφc : ConvexOn ℝ Set.univ φ)
    (hφL : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (κ : NoiseLaw (Euc d))
    {t : ℕ} (ht : 1 ≤ t) {s : LGState d}
    (hSA : ∀ x, s.S (s.A x) = x) (hAB : (anchorPar k d n).StabAB s) (hC : (anchorPar k d n).StabC φ s)
    (x : Euc d) (hx : s.S x ≠ 0) :
    -(kap (anchorPar k d n) * (anchorPar k d n).lam / (d * n)) ≤
      ∫ q, yInc (anchorPar k d n) φ σ t s x q.1 q.2 ∂(nuF d κ) := by
  set p := anchorPar k d n
  have hn : 0 < ‖s.S x‖ ^ 2 := by positivity
  have hcont : Continuous φ := hφL.continuous
  have hH : 0 ≤ ⟪x, cloudHess φ s x⟫ := (hCF d φ hφc hφL s hSA).1 x
  have hB := hBB k hb.valid d n hb.one_le_d hb.two_le_n hb.size φ hφc hφL σ hσ0 hσ1 κ t ht s hSA hAB hC x
  have hrate : biasHRate p ≤ p.lam / (d * n) := by
    simp only [biasHRate]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hE : ⟪x, biasHF p φ σ κ t s x⟫ ≤ ‖s.S x‖ ^ 2 * (p.lam / (d * n)) :=
    (le_abs_self _).trans (hB.trans (mul_le_mul_of_nonneg_left hrate hn.le))
  have hid := hb.norm_sq_mul_integral_yIncF hcont σ κ t s x hx
  rw [wRead_eq] at hid
  have hk := hb.kap_pos
  have hl := hb.lam_pos
  have h1 : ‖s.S x‖ ^ 2 * (-(kap p * p.lam / (d * n))) ≤ ‖s.S x‖ ^ 2 * ∫ q, yInc p φ σ t s x q.1 q.2 ∂(nuF d κ) := by
    rw [hid]
    have : kap p * ⟪x, biasHF p φ σ κ t s x⟫ ≤ kap p * (‖s.S x‖ ^ 2 * (p.lam / (d * n))) :=
      mul_le_mul_of_nonneg_left hE hk.le
    have h2 : 0 ≤ kap p * p.lam * ⟪x, cloudHess φ s x⟫ := mul_nonneg (mul_nonneg hk.le hl.le) hH
    have h3 : ‖s.S x‖ ^ 2 * (-(kap p * p.lam / (d * n))) = -(kap p * (‖s.S x‖ ^ 2 * (p.lam / (d * n)))) := by ring
    linarith
  exact le_of_mul_le_mul_left h1 hn

end Blk

end BcoDim.Width
