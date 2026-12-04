/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Learner.Bias
public import BcoDim.Width.MGF
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

@[expose] public section

/-!
# The ψ₁ bound of the linear part and the tail of the quadratic part

Proof of the potential bound and of the quadratic bound of Lattimore and György (arXiv 2302.05371), at the anchor's parameters
(`θ₀ = 1/2`, so `κ = η/8`). With `x = S(μ - v)` and `y = ⟪W, x⟫`, the linear part is `A_t(v) = D(-η y + (κλ/2)(y² - ‖x‖²))`
(`linA_eq`); with `|D| ≤ D_max`, `‖x‖² ≤ D₁² = 2F_max` and `λ F_max^{1/2} = c_λ L_P^{-1/2} ≤ 1/20`, it gives
`|A_t(v)|/α ≤ c₀ y² + a₀` with `2 c₀ ‖x‖² ≤ 1/4` and `a₀ ≤ 1/4`, and `E exp(c₀ y²) = (1 - 2c₀‖x‖²)^{-1/2}` (the law of
`y` is `N(0, ‖x‖²)`, `map_inner_gam`) closes `E exp(|A_t(v)|/α) ≤ e^{1/4} (4/3)^{1/2} ≤ 2`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace NNReal ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Anchor

variable {d : ℕ}

/-! ## The law of a direction -/

theorem map_inner_gam (x : Euc d) : (gam d).map (fun w => ⟪x, w⟫) = gaussianReal 0 (‖x‖₊ ^ 2) := by
  set Lu : StrongDual ℝ (Euc d) := innerSL ℝ x
  have hf : (fun w : Euc d => ⟪x, w⟫) = Lu := by
    funext w
    simp only [Lu, innerSL_apply_apply]
  rw [hf, IsGaussian.map_eq_gaussianReal Lu, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
    innerSL_apply_norm]
  congr 1
  ext
  simp [Real.coe_toNNReal _ (sq_nonneg _)]

/-- `E exp(c ⟪W, x⟫²) = (1 - 2c‖x‖²)^{-1/2}` for `2c‖x‖² < 1`. -/
theorem integral_exp_inner_sq_gam (x : Euc d) {c : ℝ} (hc : 2 * c * ‖x‖ ^ 2 < 1) :
    ∫ w, exp (c * ⟪w, x⟫ ^ 2) ∂(gam d) = (1 - 2 * (c * ‖x‖ ^ 2)) ^ (-(1 / 2 : ℝ)) := by
  have hmap2 : (gaussianReal 0 1).map (‖x‖ * ·) = gaussianReal 0 (‖x‖₊ ^ 2) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext; simp
  have e1 : ∫ w, exp (c * ⟪w, x⟫ ^ 2) ∂(gam d) = ∫ y, exp (c * y ^ 2) ∂((gam d).map (fun w => ⟪x, w⟫)) := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [real_inner_comm x w]
  have e2 : ∫ y, exp (c * y ^ 2) ∂((gaussianReal 0 1).map (‖x‖ * ·)) =
      ∫ g, exp ((c * ‖x‖ ^ 2) * g ^ 2) ∂(gaussianReal 0 1) := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp only
    ring_nf
  rw [e1, map_inner_gam, ← hmap2, e2, Width.integral_exp_mul_sq_gaussianReal (by linarith)]

theorem integrable_exp_inner_sq_gam (x : Euc d) {c : ℝ} (hc : 2 * c * ‖x‖ ^ 2 < 1) :
    Integrable (fun w => exp (c * ⟪w, x⟫ ^ 2)) (gam d) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_exp_inner_sq_gam x hc]
  exact (rpow_pos_of_pos (by linarith) _).ne'

/-! ## The linear part of the step -/

theorem kap_anchor (k : LGConst) (d n : ℕ) : Width.kap (anchorPar k d n) = (anchorPar k d n).eta / 8 := by
  show 1 / 2 * (anchorPar k d n).eta / 4 = (anchorPar k d n).eta / 8
  ring

theorem inner_rdG_left (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ) (s : LGState d) (w e : Euc d) (z : ℝ) :
    ⟪Width.rdG p φ σ t s w z, e⟫ = Width.rdD p φ σ t s w z * ⟪w, s.S e⟫ := by
  simp only [Width.rdG, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]

theorem inner_rdH_self (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ) (s : LGState d) (w e : Euc d) (z : ℝ) :
    ⟪e, Width.rdH p φ σ t s w z e⟫ =
      p.lam * Width.rdD p φ σ t s w z * (⟪w, s.S e⟫ * ⟪w, s.S e⟫ - ⟪s.S e, s.S e⟫) := by
  simp only [Width.rdH, smul_apply, ContinuousLinearMap.comp_apply, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, sub_apply, InnerProductSpace.rankOne_apply,
    ContinuousLinearMap.id_apply, inner_sub_right]
  rw [real_inner_comm (s.S e) w]

theorem linA_eq (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ) (s : LGState d) (v w : Euc d) (z : ℝ) :
    Width.linA p φ σ t s v w z = Width.rdD p φ σ t s w z *
      (-p.eta * ⟪w, s.S (s.mu - v)⟫ + Width.kap p / 2 * p.lam *
        (⟪w, s.S (s.mu - v)⟫ * ⟪w, s.S (s.mu - v)⟫ - ⟪s.S (s.mu - v), s.S (s.mu - v)⟫)) := by
  rw [Width.linA, inner_rdG_left, inner_rdH_self]
  ring

/-! ## (psi-A) -/

namespace LGPar

variable (p : LGPar d)

theorem eta_pos (hc : 0 < p.k.ceta) (hCD : 15 ≤ p.k.CD) (hdiam : 0 ≤ p.diam) (hd : 1 ≤ d) (hn : 1 ≤ p.n)
    (hm : 6 ≤ p.k.m) : 0 < p.eta := by
  have hD := p.two_le_Dmax hCD hdiam hm
  have hL := p.four_le_LP hm
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hn' : (0 : ℝ) < p.n := by exact_mod_cast hn
  unfold eta
  have h1 : 0 < √((d : ℝ) / p.n) := Real.sqrt_pos.mpr (div_pos hd' hn')
  have h2 : 0 < 1 / ((d : ℝ) * √p.LP) := by
    have : 0 < √p.LP := Real.sqrt_pos.mpr (by linarith)
    positivity
  have h3 : 0 < min (√((d : ℝ) / p.n)) (1 / ((d : ℝ) * √p.LP)) := lt_min h1 h2
  have h4 : 0 < p.k.ceta / p.Dmax := div_pos hc (by linarith)
  positivity

end LGPar

/-- **(psi-A)** of P1 when the noise of the round has a law of the class N3. -/
theorem psiAN : Width.PsiAN := by
  intro k hk d n hd hn hsz φ hc hφ σ hσ0 hσ1 ν₀ _hν t ht s hSA hstab v hv
  set p := anchorPar k d n with hp
  have hm : 6 ≤ p.k.m := hk.R3
  have hdiam : 0 ≤ p.diam := Real.sqrt_nonneg _
  have hD2 := p.two_le_Dmax hk.R2 hdiam hm
  have hL := p.four_le_LP hm
  have hF := p.Fmax_pos hk.pos.2.2 hd hm
  have hl0 : 0 < p.lam := p.lam_pos hk.pos.2.1 hk.pos.2.2 hd hm
  have he : 0 < p.eta := p.eta_pos hk.pos.1 hk.R2 hdiam hd (by show 1 ≤ n; omega) hm
  have h5 : p.k.clam ≤ 1 / 10 := hk.R5
  have h6 : 0 < p.k.clam := hk.pos.2.1
  set r := √p.Fmax with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hF
  have hr2 : r ^ 2 = p.Fmax := Real.sq_sqrt hF.le
  -- `λ r ≤ 1/20`
  have hlr : p.lam * r ≤ 1 / 20 := by
    have h1 : (p.lam * r) ^ 2 = p.k.clam ^ 2 / p.LP := by
      rw [mul_pow, hr2, p.lam_sq_mul_Fmax hk.pos.2.2 hd hm]
    have hc2 : p.k.clam ^ 2 ≤ (1 / 10) ^ 2 := pow_le_pow_left₀ h6.le h5 2
    have h2 : p.k.clam ^ 2 / p.LP ≤ (1 / 20) ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      norm_num at hc2 ⊢
      linarith
    have h3 : 0 ≤ p.lam * r := by positivity
    exact (pow_le_pow_iff_left₀ h3 (by norm_num) two_ne_zero).mp (h1 ▸ h2)
  -- the whitened displacement
  set x := s.S (s.mu - v) with hx
  have hx2 : ‖x‖ ^ 2 ≤ 2 * r ^ 2 := by
    have h1 : ‖x‖ ^ 2 ≤ p.D1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
    rwa [p.D1_sq hk.pos.2.2 hd hm, ← hr2] at h1
  set α := 6 * p.eta * p.Dmax * r with hα
  have hα0 : 0 < α := by positivity
  set c₀ := 1 / (20 * r ^ 2) + p.lam / (96 * r) with hc₀
  set a₀ := 5 / 36 + p.lam * r / 48 with ha₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  -- the pointwise bound
  have hpt : ∀ q : Euc d × ℝ, |Width.linA p φ σ t s v q.1 q.2| / α ≤ c₀ * ⟪q.1, x⟫ ^ 2 + a₀ := by
    intro q
    set y := ⟪q.1, x⟫ with hy
    have hD := abs_rdD_le p φ σ ht s (by linarith) q.1 q.2
    have hxx : ⟪x, x⟫ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
    rw [linA_eq, kap_anchor, ← hx, ← hy, hxx, abs_mul]
    have h0 : 0 ≤ p.eta / 8 / 2 * p.lam := by positivity
    have hab : |-p.eta * y + p.eta / 8 / 2 * p.lam * (y * y - ‖x‖ ^ 2)| ≤
        p.eta * |y| + p.eta * p.lam / 16 * (y ^ 2 + ‖x‖ ^ 2) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos he, abs_of_nonneg h0]
      have h1 : |y * y - ‖x‖ ^ 2| ≤ y ^ 2 + ‖x‖ ^ 2 := by
        refine (abs_sub _ _).trans ?_
        exact le_of_eq (by rw [abs_mul_self, abs_of_nonneg (sq_nonneg _)]; ring)
      have h2 := mul_le_mul_of_nonneg_left h1 h0
      have h3 : p.eta / 8 / 2 * p.lam * (y ^ 2 + ‖x‖ ^ 2) = p.eta * p.lam / 16 * (y ^ 2 + ‖x‖ ^ 2) := by ring
      linarith
    -- `|y| ≤ (a y² + 1/a)/2` with `a = 3/(5r)`
    have hy1 : |y| ≤ 3 / (10 * r) * y ^ 2 + 5 * r / 6 := by
      have h := mul_nonneg (by positivity : (0 : ℝ) ≤ 5 * r / 6) (sq_nonneg (3 / (5 * r) * |y| - 1))
      have e : 3 / (10 * r) * y ^ 2 + 5 * r / 6 - |y| = 5 * r / 6 * (3 / (5 * r) * |y| - 1) ^ 2 := by
        rw [← sq_abs y]
        field_simp
        ring
      linarith
    rw [div_le_iff₀ hα0]
    calc |Width.rdD p φ σ t s q.1 q.2| * |-p.eta * y + p.eta / 8 / 2 * p.lam * (y * y - ‖x‖ ^ 2)|
        ≤ p.Dmax * (p.eta * |y| + p.eta * p.lam / 16 * (y ^ 2 + ‖x‖ ^ 2)) :=
          mul_le_mul hD hab (abs_nonneg _) (by linarith)
      _ ≤ p.Dmax * (p.eta * (3 / (10 * r) * y ^ 2 + 5 * r / 6) + p.eta * p.lam / 16 * (y ^ 2 + 2 * r ^ 2)) := by
          gcongr
      _ = (c₀ * y ^ 2 + a₀) * α := by
          rw [hc₀, ha₀, hα]
          field_simp
          ring
  -- the Gaussian integral
  have hc2 : 2 * c₀ * ‖x‖ ^ 2 ≤ 1 / 4 := by
    have h1 : 2 * c₀ * ‖x‖ ^ 2 ≤ 2 * c₀ * (2 * r ^ 2) :=
      mul_le_mul_of_nonneg_left hx2 (by positivity)
    have h2 : 2 * c₀ * (2 * r ^ 2) = 1 / 5 + p.lam * r / 24 := by
      rw [hc₀]
      field_simp
      ring
    linarith
  have ha : a₀ ≤ 1 / 4 := by rw [ha₀]; linarith
  have hlt : 2 * c₀ * ‖x‖ ^ 2 < 1 := by linarith
  have hI := integrable_exp_inner_sq_gam x hlt
  have hJ := integral_exp_inner_sq_gam x hlt
  set X := (1 - 2 * (c₀ * ‖x‖ ^ 2)) ^ (-(1 / 2 : ℝ)) with hX
  have hb : 3 / 4 ≤ 1 - 2 * (c₀ * ‖x‖ ^ 2) := by linarith
  have hX0 : 0 < X := rpow_pos_of_pos (by linarith) _
  have hX2 : X ^ 2 ≤ 4 / 3 := by
    rw [hX, ← Real.rpow_mul_natCast (by linarith)]
    norm_num
    rw [Real.rpow_neg_one, inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hX1 : X ≤ 1.2 := by
    refine (pow_le_pow_iff_left₀ hX0.le (by norm_num) two_ne_zero).mp ?_
    norm_num
    linarith
  have hea : exp a₀ ≤ 1.29 := by
    have h1 : exp a₀ ≤ exp (1 / 4) := exp_le_exp.mpr ha
    have h2 : exp (1 / 4) ^ 4 = exp 1 := by
      simp only [pow_succ, pow_zero, one_mul, ← exp_add]
      norm_num
    have h4 : exp (1 / 4) ^ 4 ≤ (1.29 : ℝ) ^ 4 := by
      rw [h2]
      exact Real.exp_one_lt_d9.le.trans (by norm_num)
    have h5 : exp (1 / 4) ≤ 1.29 := (pow_le_pow_iff_left₀ (exp_pos _).le (by norm_num) (by norm_num)).mp h4
    linarith
  -- the lintegral over `ν` of a function of `W`
  have hmeas : Measurable fun q : Euc d × ℝ => ENNReal.ofReal (exp (c₀ * ⟪q.1, x⟫ ^ 2 + a₀)) := by
    fun_prop
  have hI' : Integrable (fun w => exp (c₀ * ⟪w, x⟫ ^ 2 + a₀)) (gam d) := by
    refine (hI.mul_const (exp a₀)).congr (Filter.Eventually.of_forall fun w => ?_)
    simp only [exp_add]
  have e : ∫ w, exp (c₀ * ⟪w, x⟫ ^ 2 + a₀) ∂(gam d) = X * exp a₀ := by
    simp only [exp_add]
    rw [integral_mul_const, hJ]
  calc ∫⁻ q, ENNReal.ofReal (exp (|Width.linA p φ σ t s v q.1 q.2| / α)) ∂(Width.nuN d ν₀)
      ≤ ∫⁻ q, ENNReal.ofReal (exp (c₀ * ⟪q.1, x⟫ ^ 2 + a₀)) ∂(Width.nuN d ν₀) :=
        lintegral_mono fun q => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (hpt q))
    _ = ∫⁻ w, ENNReal.ofReal (exp (c₀ * ⟪w, x⟫ ^ 2 + a₀)) ∂(gam d) := by
        rw [Width.nuN, lintegral_prod _ hmeas.aemeasurable]
        simp only [lintegral_const, measure_univ, mul_one]
    _ = ENNReal.ofReal (∫ w, exp (c₀ * ⟪w, x⟫ ^ 2 + a₀) ∂(gam d)) :=
        (ofReal_integral_eq_lintegral_ofReal hI' (Filter.Eventually.of_forall fun w => (exp_pos _).le)).symm
    _ ≤ 2 := by
        rw [e, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
        apply ENNReal.ofReal_le_ofReal
        calc X * exp a₀ ≤ 1.2 * 1.29 := mul_le_mul hX1 hea (exp_pos _).le (by norm_num)
          _ ≤ 2 := by norm_num


/-! ## (step): eq. sigmaHbound -/

namespace LGPar

variable (p : LGPar d)

theorem eta_mul_le (hc : 0 < p.k.ceta) (hD : 0 < p.Dmax) (hdL : 0 < (d : ℝ) * √p.LP) :
    p.eta * (p.Dmax * ((d : ℝ) * √p.LP)) ≤ p.k.ceta := by
  unfold eta
  have hmin : min (√((d : ℝ) / p.n)) (1 / ((d : ℝ) * √p.LP)) ≤ 1 / ((d : ℝ) * √p.LP) := min_le_right _ _
  have hmin0 : 0 ≤ min (√((d : ℝ) / p.n)) (1 / ((d : ℝ) * √p.LP)) :=
    le_min (Real.sqrt_nonneg _) (by positivity)
  calc p.k.ceta / p.Dmax * min (√((d : ℝ) / p.n)) (1 / ((d : ℝ) * √p.LP)) * (p.Dmax * ((d : ℝ) * √p.LP))
      ≤ p.k.ceta / p.Dmax * (1 / ((d : ℝ) * √p.LP)) * (p.Dmax * ((d : ℝ) * √p.LP)) := by gcongr
    _ = p.k.ceta := by
        have h0 : (d : ℝ) * √p.LP ≠ 0 := hdL.ne'
        field_simp
        exact div_self h0

theorem lam_mul_eq (hCF : 1 ≤ p.k.CF) (hd : 1 ≤ d) (hm : 6 ≤ p.k.m) :
    p.lam * (√p.k.CF * ((d : ℝ) * p.LP ^ 2)) = p.k.clam := by
  have hL := p.four_le_LP hm
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : √(p.Fmax * p.LP) = √p.k.CF * ((d : ℝ) * p.LP ^ 2) := by
    have e : p.Fmax * p.LP = p.k.CF * ((d : ℝ) * p.LP ^ 2) ^ 2 := by unfold Fmax; ring
    rw [e, Real.sqrt_mul (by linarith), Real.sqrt_sq (by positivity)]
  unfold lam
  rw [hs]
  have : 0 < √p.k.CF * ((d : ℝ) * p.LP ^ 2) := by
    have : 0 < √p.k.CF := Real.sqrt_pos.mpr (by linarith)
    positivity
  field_simp

theorem Wmax_sq (hm : 6 ≤ p.k.m) : p.Wmax ^ 2 = p.k.CW ^ 2 * ((d : ℝ) * p.LP) := by
  have hL := p.four_le_LP hm
  unfold Wmax
  rw [mul_pow, Real.sq_sqrt (by positivity)]

end LGPar

/-- **(step)** of P1, eq. sigmaHbound of arXiv 2302.05371: `(1/4) η λ D_max (1 + W_max²) ≤ 1/(2d)`. -/
theorem p1Step : Width.P1Step := by
  intro k hk d n hd hn hsz
  set p := anchorPar k d n with hp
  have hm : 6 ≤ p.k.m := hk.R3
  have hdiam : 0 ≤ p.diam := Real.sqrt_nonneg _
  have hD2 := p.two_le_Dmax hk.R2 hdiam hm
  have hL := p.four_le_LP hm
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hCF : 1 ≤ p.k.CF := hk.pos.2.2
  have hCW : 3 ≤ p.k.CW := hk.R1
  have hl0 : 0 < p.lam := p.lam_pos hk.pos.2.1 hCF hd hm
  have he : 0 < p.eta := p.eta_pos hk.pos.1 hk.R2 hdiam hd (by show 1 ≤ n; omega) hm
  set u := √p.LP with hu
  have hu2 : u ^ 2 = p.LP := Real.sq_sqrt (by linarith)
  have hu : 2 ≤ u := by
    rw [hu, show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hL
  have hsCF : 1 ≤ √p.k.CF := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hCF
  have ha := p.eta_mul_le hk.pos.1 (by linarith) (by positivity)
  have hb := p.lam_mul_eq hCF hd hm
  have hR6 : p.k.ceta * p.k.clam * p.k.CW ^ 2 ≤ √p.k.CF := hk.R6.1
  set Y := p.eta * p.lam * p.Dmax * p.k.CW ^ 2 * (d : ℝ) ^ 2 * p.LP with hY
  have hY0 : 0 ≤ Y := by positivity
  have hYe : Y * (√p.k.CF * u ^ 3) =
      (p.eta * (p.Dmax * ((d : ℝ) * u))) * (p.lam * (√p.k.CF * ((d : ℝ) * p.LP ^ 2))) * p.k.CW ^ 2 := by
    rw [hY, ← hu2]
    ring
  have hY1 : Y ≤ 1 := by
    have h1 : Y * (√p.k.CF * u ^ 3) ≤ √p.k.CF := by
      rw [hYe, hb]
      calc p.eta * (p.Dmax * ((d : ℝ) * u)) * p.k.clam * p.k.CW ^ 2
          ≤ p.k.ceta * p.k.clam * p.k.CW ^ 2 := by
            have : 0 ≤ p.k.clam := hk.pos.2.1.le
            gcongr
        _ ≤ √p.k.CF := hR6
    have h2 : √p.k.CF ≤ √p.k.CF * u ^ 3 := by
      have : (1 : ℝ) ≤ u ^ 3 := one_le_pow₀ (by linarith)
      nlinarith
    have h3 : Y * √p.k.CF ≤ 1 * √p.k.CF := by
      calc Y * √p.k.CF ≤ Y * (√p.k.CF * u ^ 3) := mul_le_mul_of_nonneg_left h2 hY0
        _ ≤ √p.k.CF := h1
        _ = 1 * √p.k.CF := (one_mul _).symm
    exact le_of_mul_le_mul_right h3 (by linarith)
  have hW : 1 + p.Wmax ^ 2 ≤ 2 * (p.k.CW ^ 2 * ((d : ℝ) * p.LP)) := by
    rw [p.Wmax_sq hm]
    have : 1 ≤ p.k.CW ^ 2 * ((d : ℝ) * p.LP) := by
      have h1 : (1 : ℝ) ≤ p.k.CW ^ 2 := by nlinarith
      have h2 : (1 : ℝ) ≤ (d : ℝ) * p.LP := by nlinarith
      exact one_le_mul_of_one_le_of_one_le h1 h2
    linarith
  have hX0 : 0 ≤ p.eta * p.lam * p.Dmax := by positivity
  calc 1 / 4 * p.eta * p.lam * p.Dmax * (1 + p.Wmax ^ 2)
      ≤ 1 / 4 * p.eta * p.lam * p.Dmax * (2 * (p.k.CW ^ 2 * ((d : ℝ) * p.LP))) := by gcongr
    _ = Y / (2 * d) := by rw [hY]; field_simp; ring
    _ ≤ 1 / (2 * d) := by gcongr

/-! ## (B-cond) -/

theorem adjA_adjS {A S : L d} (hSA : ∀ x, S (A x) = x) (w : Euc d) :
    ContinuousLinearMap.adjoint A (ContinuousLinearMap.adjoint S w) = w := by
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left, hSA]

theorem inner_rdH (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ) (s : LGState d) (w e f : Euc d) (z : ℝ) :
    ⟪e, Width.rdH p φ σ t s w z f⟫ =
      p.lam * Width.rdD p φ σ t s w z * (⟪w, s.S f⟫ * ⟪s.S e, w⟫ - ⟪s.S e, s.S f⟫) := by
  simp only [Width.rdH, smul_apply, ContinuousLinearMap.comp_apply, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, sub_apply, InnerProductSpace.rankOne_apply,
    ContinuousLinearMap.id_apply, inner_sub_right]

/-- With `S A = I` the read direction is `Σ g = D A W`, so
`B_t(v) = (η²/2) D² ‖W‖² - κηλ D² (‖W‖² - 1) ⟪x, W⟫ + (κη²/2) λ D³ (‖W‖² - 1) ‖W‖²`. -/
theorem quadB_eq (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ) (s : LGState d) (hSA : ∀ x, s.S (s.A x) = x)
    (v w : Euc d) (z : ℝ) :
    Width.quadB p φ σ t s v w z =
      p.eta ^ 2 / 2 * (Width.rdD p φ σ t s w z ^ 2 * ‖w‖ ^ 2) -
        Width.kap p * p.eta *
          (p.lam * Width.rdD p φ σ t s w z ^ 2 * (‖w‖ ^ 2 - 1) * ⟪s.S (s.mu - v), w⟫) +
        Width.kap p * p.eta ^ 2 / 2 *
          (p.lam * Width.rdD p φ σ t s w z ^ 3 * (‖w‖ ^ 2 - 1) * ‖w‖ ^ 2) := by
  have hSg : s.A (ContinuousLinearMap.adjoint s.A (Width.rdG p φ σ t s w z)) =
      Width.rdD p φ σ t s w z • s.A w := by
    rw [Width.rdG, map_smul, adjA_adjS hSA, map_smul]
  have hSf : s.S (Width.rdD p φ σ t s w z • s.A w) = Width.rdD p φ σ t s w z • w := by
    rw [map_smul, hSA]
  simp only [Width.quadB]
  rw [hSg, inner_rdG_left, inner_rdH, inner_rdH, hSf]
  simp only [real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_self_eq_norm_sq]
  ring


/-- The three terms of `B_t(v)` on the good event, in the variables `N = ‖W‖²`, `y = ⟪x, W⟫`, `dL = d L_P`: at most
`2`, `3/16` and `1/2` times `η² D_max² d L_P`. -/
theorem quadB_terms_le {η lam Dm D N y dL : ℝ} (he : 0 < η) (hl : 0 < lam) (hDa : |D| ≤ Dm)
    (hN0 : 0 ≤ N) (hN : N ≤ 4 * dL) (hdL : 1 ≤ dL) (hly : lam * |y| ≤ 3 / 10)
    (hstep : η * lam * |D| * (N + 1) ≤ 2) :
    η ^ 2 / 2 * (D ^ 2 * N) - η / 8 * η * (lam * D ^ 2 * (N - 1) * y) +
        η / 8 * η ^ 2 / 2 * (lam * D ^ 3 * (N - 1) * N) ≤ (2 + 3 / 16 + 1 / 2) * (η ^ 2 * Dm ^ 2 * dL) := by
  have hD2 : D ^ 2 ≤ Dm ^ 2 := by
    rw [← sq_abs D]
    exact pow_le_pow_left₀ (abs_nonneg _) hDa 2
  have hN1 : |N - 1| ≤ 5 * dL := by
    rw [abs_le]
    constructor <;> linarith
  have hDN : D ^ 2 * N ≤ Dm ^ 2 * (4 * dL) := mul_le_mul hD2 hN hN0 (sq_nonneg _)
  have t1 : η ^ 2 / 2 * (D ^ 2 * N) ≤ 2 * (η ^ 2 * Dm ^ 2 * dL) := by
    have := mul_le_mul_of_nonneg_left hDN (by positivity : (0 : ℝ) ≤ η ^ 2 / 2)
    linarith
  have t2 : -(η / 8 * η * (lam * D ^ 2 * (N - 1) * y)) ≤ 3 / 16 * (η ^ 2 * Dm ^ 2 * dL) := by
    have h3 : 0 ≤ η / 8 * η := by positivity
    have e : |lam * D ^ 2 * (N - 1) * y| = D ^ 2 * |N - 1| * (lam * |y|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hl, abs_of_nonneg (sq_nonneg D)]
      ring
    have h1 : |lam * D ^ 2 * (N - 1) * y| ≤ Dm ^ 2 * (5 * dL) * (3 / 10) := by
      rw [e]
      exact mul_le_mul (mul_le_mul hD2 hN1 (abs_nonneg _) (sq_nonneg _)) hly
        (mul_nonneg hl.le (abs_nonneg _)) (mul_nonneg (sq_nonneg _) (by linarith))
    have hneg : -(lam * D ^ 2 * (N - 1) * y) ≤ |lam * D ^ 2 * (N - 1) * y| :=
      (le_abs_self _).trans (abs_neg _).le
    have h4 := mul_le_mul_of_nonneg_left (hneg.trans h1) h3
    linarith
  have t3 : η / 8 * η ^ 2 / 2 * (lam * D ^ 3 * (N - 1) * N) ≤ 1 / 2 * (η ^ 2 * Dm ^ 2 * dL) := by
    have e : η / 8 * η ^ 2 / 2 * (lam * D ^ 3 * (N - 1) * N) =
        η ^ 2 / 16 * (D ^ 2 * N) * (η * lam * (D * (N - 1))) := by ring
    have a2 : |N - 1| ≤ N + 1 := by
      rw [abs_le]
      constructor <;> linarith
    have a1 : D * (N - 1) ≤ |D| * (N + 1) :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left a2 (abs_nonneg _))
    have h1 : η * lam * (D * (N - 1)) ≤ 2 := by
      have := mul_le_mul_of_nonneg_left a1 (mul_nonneg he.le hl.le)
      linarith
    have h3 : 0 ≤ η ^ 2 / 16 * (D ^ 2 * N) := mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) hN0)
    have h5 := mul_le_mul_of_nonneg_left h1 h3
    have h6 := mul_le_mul_of_nonneg_left hDN (by positivity : (0 : ℝ) ≤ η ^ 2 / 16)
    rw [e]
    linarith
  linarith

/-- `P(‖W‖² > 4 d L) ≤ e^{-L}` for `L ≥ 4`, from `gam_norm_tail` at `r = 2 (d L)^{1/2}`. -/
theorem gam_norm_sq_tail {L : ℝ} (hL : 4 ≤ L) (hd : 1 ≤ d) :
    (gam d).real {w | 4 * ((d : ℝ) * L) < ‖w‖ ^ 2} ≤ exp (-L) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set u := √L with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = L := Real.sq_sqrt (by linarith)
  have hu1 : 2 ≤ u := by
    rw [hu, show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hL
  have hsd : 1 ≤ √(d : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hd'
  have hsub : {w : Euc d | 4 * ((d : ℝ) * L) < ‖w‖ ^ 2} ⊆ {w | 2 * (√(d : ℝ) * u) ≤ ‖w‖} := by
    intro w hw
    have hw' : 4 * ((d : ℝ) * L) < ‖w‖ ^ 2 := hw
    have e : (2 * (√(d : ℝ) * u)) ^ 2 = 4 * ((d : ℝ) * L) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hu2]
      ring
    show 2 * (√(d : ℝ) * u) ≤ ‖w‖
    exact (pow_le_pow_iff_left₀ (mul_nonneg zero_le_two (mul_nonneg (Real.sqrt_nonneg _) hu0))
      (norm_nonneg _) two_ne_zero).mp (by rw [e]; exact hw'.le)
  have hr' : √(d : ℝ) ≤ 2 * (√(d : ℝ) * u) := by
    have := mul_le_mul_of_nonneg_left hu1 (Real.sqrt_nonneg (d : ℝ))
    linarith
  refine (measureReal_mono (μ := gam d) hsub).trans ((gam_norm_tail hr').trans ?_)
  have h1 : 2 * L ≤ (2 * (√(d : ℝ) * u) - √(d : ℝ)) ^ 2 := by
    have e : 2 * (√(d : ℝ) * u) - √(d : ℝ) = √(d : ℝ) * (2 * u - 1) := by ring
    rw [e, mul_pow, Real.sq_sqrt (by positivity), ← hu2]
    have h2 : 2 * u ^ 2 ≤ (2 * u - 1) ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right hd' (sq_nonneg (2 * u - 1))
    linarith
  exact exp_le_exp.mpr (by linarith)

/-- `P(⟪x, W⟫² > 4 L ‖x‖²) ≤ 2 e^{-2L}`, the sub-Gaussian tail of `⟪x, W⟫` (Lipschitz with constant `‖x‖`, mean
`0`). -/
theorem gam_inner_sq_tail (x : Euc d) {L : ℝ} (hL : 0 ≤ L) :
    (gam d).real {w | 4 * L * ‖x‖ ^ 2 < ⟪x, w⟫ ^ 2} ≤ 2 * exp (-(2 * L)) := by
  rcases eq_or_ne x 0 with hx0 | hx0
  · have h0 : {w : Euc d | 4 * L * ‖x‖ ^ 2 < ⟪x, w⟫ ^ 2} = ∅ := by
      ext w
      simp [hx0]
    rw [h0, measureReal_empty]
    positivity
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  set u := √L with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = L := Real.sq_sqrt hL
  have hlip : LipschitzWith ‖x‖₊ (fun w : Euc d => ⟪x, w⟫) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Real.dist_eq, ← inner_sub_right, dist_eq_norm, coe_nnNorm]
    exact abs_real_inner_le_norm _ _
  have hm0 : ∫ y, ⟪x, y⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 0 :=
    (integral_congr_ae (ae_of_all _ fun w => real_inner_comm w x)).trans (integral_inner_gam x)
  have hX := BcoDim.Vendor.AdversarialBco.Poly.GConc.hasSubgaussianMGF_sub_integral_of_lipschitz_sharp (k := d) hlip
  simp only [hm0, sub_zero] at hX
  have hsub : {w : Euc d | 4 * L * ‖x‖ ^ 2 < ⟪x, w⟫ ^ 2} ⊆ {w | 2 * u * ‖x‖ ≤ |⟪x, w⟫|} := by
    intro w hw
    have hw' : 4 * L * ‖x‖ ^ 2 < ⟪x, w⟫ ^ 2 := hw
    have e : (2 * u * ‖x‖) ^ 2 = 4 * L * ‖x‖ ^ 2 := by rw [mul_pow, mul_pow, hu2]; ring
    show 2 * u * ‖x‖ ≤ |⟪x, w⟫|
    exact (pow_le_pow_iff_left₀ (mul_nonneg (mul_nonneg zero_le_two hu0) (norm_nonneg _)) (abs_nonneg _)
      two_ne_zero).mp (by rw [sq_abs, e]; exact hw'.le)
  refine (measureReal_mono (μ := gam d) hsub).trans
    ((subG_abs_tail hX (mul_nonneg (mul_nonneg zero_le_two hu0) (norm_nonneg _))).trans (le_of_eq ?_))
  congr 2
  rw [NNReal.coe_pow, coe_nnNorm, mul_pow, mul_pow, hu2,
    div_eq_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 hxn))]
  ring

namespace LGPar

variable (p : LGPar d)

theorem cP_ge_pow (hn : 1 ≤ p.n) (hm : 6 ≤ p.k.m) : (p.n : ℝ) ^ 6 ≤ p.cP := by
  have hn' : (1 : ℝ) ≤ p.n := by exact_mod_cast hn
  unfold cP
  calc (p.n : ℝ) ^ 6 ≤ (p.n : ℝ) ^ p.k.m := pow_le_pow_right₀ hn' hm
    _ ≤ _ := pow_le_pow_left₀ (by linarith) (le_trans (le_max_right _ _) (le_max_left _ _)) _

/-- The two tails of (B-cond) against `n⁻²/2`: `e^{-L_P} = 1/c_P` and `2 e^{-2 L_P} = 2/c_P²`, with `c_P ≥ n⁶`. -/
theorem exp_LP_le (hn : 2 ≤ p.n) (hm : 6 ≤ p.k.m) :
    exp (-p.LP) ≤ 1 / (2 * (p.n : ℝ) ^ 2) ∧ 2 * exp (-(2 * p.LP)) ≤ 1 / (2 * (p.n : ℝ) ^ 2) := by
  have hn' : (2 : ℝ) ≤ p.n := by exact_mod_cast hn
  have hcP := p.cP_pos hm
  have hcPn := p.cP_ge_pow (by omega) hm
  have hn4 : (2 : ℝ) ^ 4 ≤ (p.n : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hn' 4
  have hn6 : 2 * (p.n : ℝ) ^ 2 ≤ p.cP := by
    have := mul_le_mul_of_nonneg_right hn4 (sq_nonneg (p.n : ℝ))
    nlinarith [sq_nonneg (p.n : ℝ)]
  have hexpL : exp (-p.LP) = 1 / p.cP := by rw [exp_neg, p.exp_LP hm, one_div]
  have hpos : (0 : ℝ) < 2 * (p.n : ℝ) ^ 2 := by nlinarith
  constructor
  · rw [hexpL]
    exact one_div_le_one_div_of_le hpos hn6
  · have h3 : 2 * (p.n : ℝ) ≤ p.cP := by nlinarith
    have h4 : 1 / p.cP ≤ 1 / (2 * (p.n : ℝ)) := one_div_le_one_div_of_le (by linarith) h3
    have h5 := pow_le_pow_left₀ (one_div_nonneg.mpr hcP.le) h4 2
    have e : 2 * exp (-(2 * p.LP)) = 2 * (1 / p.cP) ^ 2 := by
      rw [← hexpL, sq, ← exp_add]
      congr 2
      ring
    have e2 : 2 * (1 / (2 * (p.n : ℝ))) ^ 2 = 1 / (2 * (p.n : ℝ) ^ 2) := by ring
    rw [e, ← e2]
    linarith

/-- `λ |y| ≤ 3/10` when `y² ≤ 4 L_P ‖x‖²` and `‖x‖ ≤ D₁`: `λ F_max^{1/2} L_P^{1/2} = c_λ ≤ 1/10`. -/
theorem lam_abs_le (hc : 0 < p.k.clam) (h5 : p.k.clam ≤ 1 / 10) (hCF : 1 ≤ p.k.CF) (hd : 1 ≤ d)
    (hm : 6 ≤ p.k.m) {x : Euc d} (hx : ‖x‖ ≤ p.D1) {y : ℝ} (hy : y ^ 2 ≤ 4 * p.LP * ‖x‖ ^ 2) :
    p.lam * |y| ≤ 3 / 10 := by
  have hL := p.four_le_LP hm
  have hF := p.Fmax_pos hCF hd hm
  have hl0 : 0 < p.lam := p.lam_pos hc hCF hd hm
  set u := √p.LP with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = p.LP := Real.sq_sqrt (by linarith)
  set r := √p.Fmax with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hF
  have hr2 : r ^ 2 = p.Fmax := Real.sq_sqrt hF.le
  have hlru : p.lam * r * u ≤ p.k.clam := by
    have h1 : (p.lam * r * u) ^ 2 = p.k.clam ^ 2 := by
      rw [mul_pow, mul_pow, hr2, hu2, p.lam_sq_mul_Fmax hCF hd hm]
      exact div_mul_cancel₀ _ (show (0 : ℝ) < p.LP by linarith).ne'
    have h0 : 0 ≤ p.lam * r * u := mul_nonneg (mul_nonneg hl0.le hr0.le) hu0
    exact (pow_le_pow_iff_left₀ h0 hc.le two_ne_zero).mp h1.le
  have hx2 : ‖x‖ ^ 2 ≤ 2 * r ^ 2 := by
    have h1 : ‖x‖ ^ 2 ≤ p.D1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
    rwa [p.D1_sq hCF hd hm, ← hr2] at h1
  have hxr : ‖x‖ ≤ √2 * r := by
    have e : (√2 * r) ^ 2 = 2 * r ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hr0.le) two_ne_zero).mp
      (by rw [e]; exact hx2)
  have hs2 : √2 ≤ 3 / 2 := by
    rw [show (3 / 2 : ℝ) = √((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h1 : |y| ≤ 2 * u * ‖x‖ := by
    have e : (2 * u * ‖x‖) ^ 2 = 4 * p.LP * ‖x‖ ^ 2 := by rw [mul_pow, mul_pow, hu2]; ring
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (mul_nonneg (mul_nonneg zero_le_two hu0) (norm_nonneg _))
      two_ne_zero).mp (by rw [sq_abs, e]; exact hy)
  have h2 : 2 * u * ‖x‖ ≤ 2 * u * (√2 * r) := mul_le_mul_of_nonneg_left hxr (mul_nonneg zero_le_two hu0)
  have h0 : 0 ≤ p.lam * r * u := mul_nonneg (mul_nonneg hl0.le hr0.le) hu0
  calc p.lam * |y| ≤ p.lam * (2 * u * (√2 * r)) := mul_le_mul_of_nonneg_left (h1.trans h2) hl0.le
    _ = 2 * √2 * (p.lam * r * u) := by ring
    _ ≤ 2 * (3 / 2) * (1 / 10) := mul_le_mul (by linarith) (hlru.trans h5) h0 (by norm_num)
    _ = 3 / 10 := by norm_num

end LGPar

/-- **(B-cond)**: off the events `‖W‖² > 4 d L_P` and `⟪x, W⟫² > 4 L_P ‖x‖²`, each of
probability at most `n⁻²/2`, the three terms of `B_t(v)` sum to at most `(2 + 3/16 + 1/2) η² D_max² d L_P`, for any law
of the noise of the round (the events are on `W`). -/
theorem bCondN : Width.BCondN := by
  intro k hk d n hd hn hsz φ _hc _hφ σ _hσ0 _hσ1 ν₀ _hν t ht s hSA _hstab v hv
  set p := anchorPar k d n
  have hm : 6 ≤ p.k.m := hk.R3
  have hdiam : 0 ≤ p.diam := Real.sqrt_nonneg _
  have hD2 := p.two_le_Dmax hk.R2 hdiam hm
  have hL := p.four_le_LP hm
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hl0 : 0 < p.lam := p.lam_pos hk.pos.2.1 hk.pos.2.2 hd hm
  have he : 0 < p.eta := p.eta_pos hk.pos.1 hk.R2 hdiam hd (by show 1 ≤ n; omega) hm
  have hkap : Width.kap p = p.eta / 8 := kap_anchor k d n
  have hstep : 1 / 4 * p.eta * p.lam * p.Dmax * (1 + p.Wmax ^ 2) ≤ 1 / (2 * d) := p1Step k hk d n hd hn hsz
  have hdL : 1 ≤ (d : ℝ) * p.LP := one_le_mul_of_one_le_of_one_le hd' (by linarith)
  have hWN : 4 * ((d : ℝ) * p.LP) ≤ p.Wmax ^ 2 := by
    rw [p.Wmax_sq hm]
    have hCW : 3 ≤ p.k.CW := hk.R1
    have h9 : (4 : ℝ) ≤ p.k.CW ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right h9 (by linarith)
  have hd2 : 1 / (2 * (d : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hel : 0 ≤ p.eta * p.lam := mul_nonneg he.le hl0.le
  set x := s.S (s.mu - v) with hx
  have hgood : ∀ q : Euc d × ℝ, ‖q.1‖ ^ 2 ≤ 4 * ((d : ℝ) * p.LP) → ⟪x, q.1⟫ ^ 2 ≤ 4 * p.LP * ‖x‖ ^ 2 →
      Width.quadB p φ σ t s v q.1 q.2 ≤ (2 + 3 / 16 + 1 / 2) * (p.eta ^ 2 * p.Dmax ^ 2 * ((d : ℝ) * p.LP)) := by
    intro q hN hy
    have hDa := abs_rdD_le p φ σ ht s (by linarith) q.1 q.2
    have hly := p.lam_abs_le hk.pos.2.1 hk.R5 hk.pos.2.2 hd hm hv hy
    have hstep' : p.eta * p.lam * |Width.rdD p φ σ t s q.1 q.2| * (‖q.1‖ ^ 2 + 1) ≤ 2 := by
      have hmono := mul_le_mul (mul_le_mul_of_nonneg_left hDa hel)
        (show ‖q.1‖ ^ 2 + 1 ≤ 1 + p.Wmax ^ 2 by linarith) (by positivity) (mul_nonneg hel (by linarith))
      linarith
    rw [quadB_eq p φ σ t s hSA v q.1 q.2, hkap, ← hx]
    exact quadB_terms_le he hl0 hDa (sq_nonneg _) hN hdL hly hstep'
  have hE0 : 0 < p.eta ^ 2 * p.Dmax ^ 2 * ((d : ℝ) * p.LP) :=
    mul_pos (mul_pos (pow_pos he 2) (pow_pos (by linarith) 2)) (by linarith)
  have hsubq : {q : Euc d × ℝ | 31 * (d : ℝ) * p.eta ^ 2 * p.Dmax ^ 2 * p.LP ≤ Width.quadB p φ σ t s v q.1 q.2} ⊆
      ({w : Euc d | 4 * ((d : ℝ) * p.LP) < ‖w‖ ^ 2} ∪ {w | 4 * p.LP * ‖x‖ ^ 2 < ⟪x, w⟫ ^ 2}) ×ˢ
        (Set.univ : Set ℝ) := by
    intro q hq
    have hq' : 31 * (d : ℝ) * p.eta ^ 2 * p.Dmax ^ 2 * p.LP ≤ Width.quadB p φ σ t s v q.1 q.2 := hq
    refine Set.mem_prod.mpr ⟨?_, Set.mem_univ _⟩
    by_contra hc'
    rw [Set.mem_union, not_or] at hc'
    have h1 : ‖q.1‖ ^ 2 ≤ 4 * ((d : ℝ) * p.LP) := by
      by_contra h
      exact hc'.1 (not_le.mp h)
    have h2 : ⟪x, q.1⟫ ^ 2 ≤ 4 * p.LP * ‖x‖ ^ 2 := by
      by_contra h
      exact hc'.2 (not_le.mp h)
    have := hgood q h1 h2
    linarith
  have hcp : exp (-p.LP) ≤ 1 / (2 * (n : ℝ) ^ 2) ∧ 2 * exp (-(2 * p.LP)) ≤ 1 / (2 * (n : ℝ) ^ 2) :=
    p.exp_LP_le hn hm
  have hb1 := (gam_norm_sq_tail hL hd).trans hcp.1
  have hb2 := (gam_inner_sq_tail x (by linarith : (0 : ℝ) ≤ p.LP)).trans hcp.2
  have hb := measureReal_union_le (μ := gam d) {w : Euc d | 4 * ((d : ℝ) * p.LP) < ‖w‖ ^ 2}
    {w | 4 * p.LP * ‖x‖ ^ 2 < ⟪x, w⟫ ^ 2}
  have hhalf : 1 / (2 * (n : ℝ) ^ 2) + 1 / (2 * (n : ℝ) ^ 2) = 1 / (n : ℝ) ^ 2 := by ring
  calc _ ≤ Width.nuN d ν₀
        (({w : Euc d | 4 * ((d : ℝ) * p.LP) < ‖w‖ ^ 2} ∪ {w | 4 * p.LP * ‖x‖ ^ 2 < ⟪x, w⟫ ^ 2}) ×ˢ
          (Set.univ : Set ℝ)) := measure_mono hsubq
    _ = gam d ({w : Euc d | 4 * ((d : ℝ) * p.LP) < ‖w‖ ^ 2} ∪ {w | 4 * p.LP * ‖x‖ ^ 2 < ⟪x, w⟫ ^ 2}) := by
        rw [Width.nuN, Measure.prod_prod, measure_univ, mul_one]
    _ = ENNReal.ofReal ((gam d).real ({w : Euc d | 4 * ((d : ℝ) * p.LP) < ‖w‖ ^ 2} ∪
          {w | 4 * p.LP * ‖x‖ ^ 2 < ⟪x, w⟫ ^ 2})) := (ofReal_measureReal (μ := gam d)).symm
    _ ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) := ENNReal.ofReal_le_ofReal (by linarith)

end BcoDim.Anchor
