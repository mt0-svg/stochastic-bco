/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Learner.Cloud
public import BcoDim.Width.CSEvents
public import BcoDim.Anchor.Learner.PsiB

@[expose] public section

/-!
# The potential increment of Theorem 4.2 of the paper at a general comparator

The increment of the potential bound is `ξ_t(v) = A_t(v) - 2η D_t(‖W_t‖² - d)` (`xiA`): the linear part of the step of the
potential less its trace part, which Step 4 bounds through the log determinant (`Learner/LogDet.lean`), since
`2η D (‖W‖² - d) = (16/λ) c (‖W‖² - d)` with `c = κ λ D`, `κ = η/8`. On a stable cloud of round `t ≥ 1` holding `v`
at whitened depth `‖S(μ - v)‖² ≤ 2 (1 + 9.9) F_max`:

* the mean (`Blk.integral_xiA_le`): `E ξ ≤ -η (F - φ(v)) + 6η/n`, by the focus lemma at `v`, (bias-a) with (P-a), (bias-b)
  at `μ - v` and at the columns `A e_i` (the trace identity `λ E[D(‖W‖² - d)] = λ tr M - Σ_i ⟨A e_i, E₂ A e_i⟩`), and
  `H̄ ⪰ 0`;
* the `ψ₁` scale (`Blk.psi_xiA`): `E exp(|ξ|/α_ξ) ≤ 2`, `α_ξ = 6 (1 + 9.9) η D_max F_max^{1/2} + 16 η D_max d`
  (`alX`), from the ψ₁ bound of the linear part at depth `2 M F_max`, `M ≥ 1` (`Blk.psiA_gen`, the same proof with the depth scaled),
  the chi-square moment generating function `E exp(c ‖W‖²) = (1 - 2c)^{-d/2}` (`integral_exp_norm_sq_gam`), and the
  convexity of `exp` for a sum (`lintegral_exp_abs_add_le`).
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace ENNReal NNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Anchor

open BcoDim.Width

variable {d : ℕ}

/-! ## `ψ₁` tools -/

/-- The `ψ₁` scale of a sum: `E exp(|f + g|/(a + b)) ≤ 2` from `E exp(|f|/a) ≤ 2` and `E exp(|g|/b) ≤ 2`. -/
theorem lintegral_exp_abs_add_le {β : Type*} [MeasurableSpace β] {ν : Measure β} {f g : β → ℝ}
    (hf : Measurable f) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h1 : ∫⁻ x, ENNReal.ofReal (exp (|f x| / a)) ∂ν ≤ 2) (h2 : ∫⁻ x, ENNReal.ofReal (exp (|g x| / b)) ∂ν ≤ 2) :
    ∫⁻ x, ENNReal.ofReal (exp (|f x + g x| / (a + b))) ∂ν ≤ 2 := by
  have hab : 0 < a + b := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = a / (a + b) := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hθ1 : 0 ≤ 1 - θ := by
    rw [hθ, sub_nonneg, div_le_one hab]
    linarith
  have hpt : ∀ x, ENNReal.ofReal (exp (|f x + g x| / (a + b))) ≤
      ENNReal.ofReal θ * ENNReal.ofReal (exp (|f x| / a)) +
        ENNReal.ofReal (1 - θ) * ENNReal.ofReal (exp (|g x| / b)) := by
    intro x
    have hle : |f x + g x| / (a + b) ≤ θ * (|f x| / a) + (1 - θ) * (|g x| / b) := by
      have e1 : θ * (|f x| / a) = |f x| / (a + b) := by
        rw [hθ]
        field_simp
      have e2 : (1 - θ) * (|g x| / b) = |g x| / (a + b) := by
        rw [hθ]
        field_simp
        ring
      rw [e1, e2, ← add_div]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) hab.le
    have hc := convexOn_exp.2 (Set.mem_univ (|f x| / a)) (Set.mem_univ (|g x| / b)) hθ0 hθ1 (by ring)
    simp only [smul_eq_mul] at hc
    rw [← ENNReal.ofReal_mul hθ0, ← ENNReal.ofReal_mul hθ1,
      ← ENNReal.ofReal_add (mul_nonneg hθ0 (exp_pos _).le) (mul_nonneg hθ1 (exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal ((exp_le_exp.2 hle).trans hc)
  have hmf : Measurable fun x => ENNReal.ofReal θ * ENNReal.ofReal (exp (|f x| / a)) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp
      (measurable_exp.comp ((continuous_abs.measurable.comp hf).div_const a)))
  calc ∫⁻ x, ENNReal.ofReal (exp (|f x + g x| / (a + b))) ∂ν
      ≤ ∫⁻ x, (ENNReal.ofReal θ * ENNReal.ofReal (exp (|f x| / a)) +
          ENNReal.ofReal (1 - θ) * ENNReal.ofReal (exp (|g x| / b))) ∂ν := lintegral_mono hpt
    _ = ENNReal.ofReal θ * ∫⁻ x, ENNReal.ofReal (exp (|f x| / a)) ∂ν +
          ENNReal.ofReal (1 - θ) * ∫⁻ x, ENNReal.ofReal (exp (|g x| / b)) ∂ν := by
        rw [lintegral_add_left hmf, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal θ * 2 + ENNReal.ofReal (1 - θ) * 2 := by gcongr
    _ = 2 := by
        rw [← add_mul, ← ENNReal.ofReal_add hθ0 hθ1, show θ + (1 - θ) = 1 by ring, ENNReal.ofReal_one, one_mul]

/-- **The chi-square moment generating function**: `E exp(c ‖W‖²) = ((1 - 2c)^{-1/2})^d` for `c < 1/2`. -/
theorem integral_exp_norm_sq_gam {c : ℝ} (hc : c < 1 / 2) :
    ∫ w, exp (c * ‖w‖ ^ 2) ∂(gam d) = ((1 - 2 * c) ^ (-(1 / 2 : ℝ))) ^ d := by
  have hP : (Measure.pi fun _ : Fin d => gaussianReal 0 1).map (WithLp.toLp 2) = gam d := map_pi_eq_stdGaussian
  have hmeas : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → Euc d) := by fun_prop
  have hcont : Continuous fun w : Euc d => exp (c * ‖w‖ ^ 2) := by fun_prop
  rw [← hP, integral_map hmeas.aemeasurable hcont.aestronglyMeasurable]
  have e : ∀ x : Fin d → ℝ, exp (c * ‖(WithLp.toLp 2 x : Euc d)‖ ^ 2) = ∏ i, exp (c * x i ^ 2) := by
    intro x
    rw [EuclideanSpace.real_norm_sq_eq, mul_sum, exp_sum]
  simp_rw [e]
  rw [integral_fintype_prod_eq_pow (fun g : ℝ => exp (c * g ^ 2)), Width.integral_exp_mul_sq_gaussianReal hc,
    Fintype.card_fin]

theorem integrable_exp_norm_sq_gam {c : ℝ} (hc : c < 1 / 2) :
    Integrable (fun w => exp (c * ‖w‖ ^ 2)) (gam d) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_exp_norm_sq_gam hc]
  exact (pow_pos (rpow_pos_of_pos (by linarith) _) _).ne'

/-- `exp(1/2) ≤ 2`. -/
theorem exp_half_le_two : exp (1 / 2) ≤ 2 := by
  have h2 : exp (1 / 2) ^ 2 = exp 1 := by
    rw [sq, ← exp_add]
    norm_num
  have h4 : exp (1 / 2) ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [h2]
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  exact (pow_le_pow_iff_left₀ (exp_pos _).le (by norm_num) two_ne_zero).mp h4

/-- `((1 - 1/(4d))^{-1/2})^d ≤ e^{1/6}`. -/
theorem chi_mgf_le (hd : 1 ≤ d) : ((1 - 2 * (1 / (8 * (d : ℝ)))) ^ (-(1 / 2 : ℝ))) ^ d ≤ exp (1 / 6) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set u := 1 / (4 * (d : ℝ)) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 4 := by
    rw [hu, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have e : 1 - 2 * (1 / (8 * (d : ℝ))) = 1 - u := by
    rw [hu]
    field_simp
    ring
  rw [e, rpow_def_of_pos (by linarith), ← exp_natCast_mul]
  apply exp_le_exp.2
  have hlog : 1 - (1 - u)⁻¹ ≤ log (1 - u) := Real.one_sub_inv_le_log_of_pos (by linarith)
  have hu2 : (1 : ℝ) - u ≠ 0 := ne_of_gt (by linarith)
  have hinv : (1 - u)⁻¹ - 1 = u / (1 - u) := by
    field_simp
    ring
  have hdu : (d : ℝ) * u = 1 / 4 := by
    rw [hu]
    field_simp
  have h1 : -log (1 - u) ≤ u / (1 - u) := by linarith
  have h2 : u / (1 - u) ≤ 4 / 3 * u := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h3 : (d : ℝ) * (log (1 - u) * (-(1 / 2))) = (d : ℝ) / 2 * (-log (1 - u)) := by ring
  rw [h3]
  calc (d : ℝ) / 2 * (-log (1 - u)) ≤ (d : ℝ) / 2 * (4 / 3 * u) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = 2 / 3 * ((d : ℝ) * u) := by ring
    _ = 1 / 6 := by rw [hdu]; norm_num

/-! ## The increment of the potential bound -/

/-- The increment of the potential bound, `ξ_t(v) = A_t(v) - 2η D_t (‖W_t‖² - d)`. -/
noncomputable def xiA (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ) (s : LGState d) (v w : Euc d) (z : ℝ) : ℝ :=
  linA p φ σ t s v w z - 2 * p.eta * rdD p φ σ t s w z * (‖w‖ ^ 2 - d)

/-- The `ψ₁` scale of `ξ`, `α_ξ = 6 (1 + 9.9) η D_max F_max^{1/2} + 16 η D_max d`. -/
noncomputable def alX (p : LGPar d) : ℝ := 6 * (1 + 9.9) * p.eta * p.Dmax * √p.Fmax + 16 * p.eta * p.Dmax * d

theorem measurable_linA_q (p : LGPar d) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (t : ℕ) (s : LGState d)
    (v : Euc d) : Measurable (fun q : Euc d × ℝ => linA p φ σ t s v q.1 q.2) := by
  have h := (measurable_linA_tup p hφ σ t v).comp
    ((measurable_const (a := LGState.tup s)).prodMk (measurable_id (α := Euc d × ℝ)))
  simpa only [Function.comp_def, ofTup_tup, id_eq] using h

theorem measurable_xiA_tup (p : LGPar d) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (t : ℕ) (v : Euc d) :
    Measurable (fun a : Tup d × (Euc d × ℝ) => xiA p φ σ t (ofTup a.1) v a.2.1 a.2.2) := by
  have hD := measurable_rdD_tup p hφ σ t
  have hw : Continuous (fun a : Tup d × (Euc d × ℝ) => a.2.1) := by fun_prop
  unfold xiA
  exact (measurable_linA_tup p hφ σ t v).sub
    ((measurable_const.mul hD).mul ((hw.norm.measurable.pow_const 2).sub measurable_const))

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

/-- **(psi-A) at depth `2 M F_max`**, `M ≥ 1`: `E exp(|A_t(v)|/(6 M η D_max F_max^{1/2})) ≤ 2`. -/
theorem psiA_gen {M : ℝ} (hM : 1 ≤ M) (φ : Euc d → ℝ) (σ : ℝ) (ν₀ : ProbabilityMeasure ℝ) (t : ℕ)
    (s : LGState d) (v : Euc d) (hv : ‖s.S (s.mu - v)‖ ^ 2 ≤ 2 * M * (anchorPar k d n).Fmax) :
    ∫⁻ q, ENNReal.ofReal (exp (|linA (anchorPar k d n) φ σ t s v q.1 q.2| /
        (6 * M * (anchorPar k d n).eta * (anchorPar k d n).Dmax * √(anchorPar k d n).Fmax))) ∂(nuN d ν₀) ≤ 2 := by
  set p := anchorPar k d n with hp
  have hk := hb.valid
  have hm : 6 ≤ p.k.m := hk.R3
  have hd := hb.one_le_d
  have hD2 := p.two_le_Dmax hk.R2 (Real.sqrt_nonneg _) hm
  have hL := p.four_le_LP hm
  have hF : 0 < p.Fmax := hb.Fmax_pos
  have hl0 : 0 < p.lam := hb.lam_pos
  have he : 0 < p.eta := hb.eta_pos
  have h5 : p.k.clam ≤ 1 / 10 := hk.R5
  have h6 : 0 < p.k.clam := hk.pos.2.1
  have hM0 : 0 < M := by linarith
  set r := √p.Fmax with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hF
  have hr2 : r ^ 2 = p.Fmax := Real.sq_sqrt hF.le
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
  set x := s.S (s.mu - v) with hx
  have hx2 : ‖x‖ ^ 2 ≤ 2 * M * r ^ 2 := by rw [hr2]; exact hv
  set α := 6 * M * p.eta * p.Dmax * r with hα
  have hα0 : 0 < α := by positivity
  set c₀ := 1 / (20 * M * r ^ 2) + p.lam / (96 * M * r) with hc₀
  set a₀ := 5 / (36 * M) + p.lam * r / 48 with ha₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  have hpt : ∀ q : Euc d × ℝ, |linA p φ σ t s v q.1 q.2| / α ≤ c₀ * ⟪q.1, x⟫ ^ 2 + a₀ := by
    intro q
    set y := ⟪q.1, x⟫ with hy
    have hD := Width.abs_rdD_le p (by linarith) φ σ t s q.1 q.2
    have hxx : ⟪x, x⟫ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
    rw [Anchor.linA_eq, kap_anchor, ← hx, ← hy, hxx, abs_mul]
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
    have hy1 : |y| ≤ 3 / (10 * r) * y ^ 2 + 5 * r / 6 := by
      have h := mul_nonneg (by positivity : (0 : ℝ) ≤ 5 * r / 6) (sq_nonneg (3 / (5 * r) * |y| - 1))
      have e : 3 / (10 * r) * y ^ 2 + 5 * r / 6 - |y| = 5 * r / 6 * (3 / (5 * r) * |y| - 1) ^ 2 := by
        rw [← sq_abs y]
        field_simp
        ring
      linarith
    rw [div_le_iff₀ hα0]
    calc |rdD p φ σ t s q.1 q.2| * |-p.eta * y + p.eta / 8 / 2 * p.lam * (y * y - ‖x‖ ^ 2)|
        ≤ p.Dmax * (p.eta * |y| + p.eta * p.lam / 16 * (y ^ 2 + ‖x‖ ^ 2)) :=
          mul_le_mul hD hab (abs_nonneg _) (by linarith)
      _ ≤ p.Dmax * (p.eta * (3 / (10 * r) * y ^ 2 + 5 * r / 6) + p.eta * p.lam / 16 * (y ^ 2 + 2 * M * r ^ 2)) := by
          gcongr
      _ = (c₀ * y ^ 2 + a₀) * α := by
          rw [hc₀, ha₀, hα]
          field_simp
          ring
  have hc2 : 2 * c₀ * ‖x‖ ^ 2 ≤ 1 / 4 := by
    have h1 : 2 * c₀ * ‖x‖ ^ 2 ≤ 2 * c₀ * (2 * M * r ^ 2) :=
      mul_le_mul_of_nonneg_left hx2 (by positivity)
    have h2 : 2 * c₀ * (2 * M * r ^ 2) = 1 / 5 + p.lam * r / 24 := by
      rw [hc₀]
      field_simp
      ring
    linarith
  have ha : a₀ ≤ 1 / 4 := by
    have : 5 / (36 * M) ≤ 5 / 36 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    rw [ha₀]
    linarith
  have hlt : 2 * c₀ * ‖x‖ ^ 2 < 1 := by linarith
  have hI := integrable_exp_inner_sq_gam x hlt
  have hJ := integral_exp_inner_sq_gam x hlt
  set X := (1 - 2 * (c₀ * ‖x‖ ^ 2)) ^ (-(1 / 2 : ℝ)) with hX
  have hb' : 3 / 4 ≤ 1 - 2 * (c₀ * ‖x‖ ^ 2) := by linarith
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
  have hmeas : Measurable fun q : Euc d × ℝ => ENNReal.ofReal (exp (c₀ * ⟪q.1, x⟫ ^ 2 + a₀)) := by
    fun_prop
  have hI' : Integrable (fun w => exp (c₀ * ⟪w, x⟫ ^ 2 + a₀)) (gam d) := by
    refine (hI.mul_const (exp a₀)).congr (Filter.Eventually.of_forall fun w => ?_)
    simp only [exp_add]
  have e : ∫ w, exp (c₀ * ⟪w, x⟫ ^ 2 + a₀) ∂(gam d) = X * exp a₀ := by
    simp only [exp_add]
    rw [integral_mul_const, hJ]
  calc ∫⁻ q, ENNReal.ofReal (exp (|linA p φ σ t s v q.1 q.2| / α)) ∂(nuN d ν₀)
      ≤ ∫⁻ q, ENNReal.ofReal (exp (c₀ * ⟪q.1, x⟫ ^ 2 + a₀)) ∂(nuN d ν₀) :=
        lintegral_mono fun q => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (hpt q))
    _ = ∫⁻ w, ENNReal.ofReal (exp (c₀ * ⟪w, x⟫ ^ 2 + a₀)) ∂(gam d) := by
        rw [nuN, lintegral_prod _ hmeas.aemeasurable]
        simp only [lintegral_const, measure_univ, mul_one]
    _ = ENNReal.ofReal (∫ w, exp (c₀ * ⟪w, x⟫ ^ 2 + a₀) ∂(gam d)) :=
        (ofReal_integral_eq_lintegral_ofReal hI' (Filter.Eventually.of_forall fun w => (exp_pos _).le)).symm
    _ ≤ 2 := by
        rw [e, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
        apply ENNReal.ofReal_le_ofReal
        calc X * exp a₀ ≤ 1.2 * 1.29 := mul_le_mul hX1 hea (exp_pos _).le (by norm_num)
          _ ≤ 2 := by norm_num

omit hb in
/-- The `ψ₁` scale of the trace part: `E exp(|2η D(‖W‖² - d)|/(16 η D_max d)) ≤ 2`. -/
theorem psi_trace (p : LGPar d) (hD : 0 < p.Dmax) (he : 0 < p.eta) (hd : 1 ≤ d) (φ : Euc d → ℝ) (σ : ℝ)
    (ν₀ : ProbabilityMeasure ℝ)
    (t : ℕ) (s : LGState d) :
    ∫⁻ q, ENNReal.ofReal (exp (|2 * p.eta * rdD p φ σ t s q.1 q.2 * (‖q.1‖ ^ 2 - d)| /
      (16 * p.eta * p.Dmax * d))) ∂(nuN d ν₀) ≤ 2 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set c := 1 / (8 * (d : ℝ)) with hc
  have hc2 : c < 1 / 2 := by
    rw [hc, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hpt : ∀ q : Euc d × ℝ, ENNReal.ofReal (exp (|2 * p.eta * rdD p φ σ t s q.1 q.2 * (‖q.1‖ ^ 2 - d)| /
      (16 * p.eta * p.Dmax * d))) ≤ ENNReal.ofReal (exp (1 / 8) * exp (c * ‖q.1‖ ^ 2)) := by
    intro q
    apply ENNReal.ofReal_le_ofReal
    rw [← exp_add]
    apply exp_le_exp.2
    have hDq := Width.abs_rdD_le p hD.le φ σ t s q.1 q.2
    have hw0 : 0 ≤ ‖q.1‖ ^ 2 := sq_nonneg _
    have habs : |‖q.1‖ ^ 2 - d| ≤ ‖q.1‖ ^ 2 + d := by
      rw [abs_le]; constructor <;> linarith
    have h1 : |2 * p.eta * rdD p φ σ t s q.1 q.2 * (‖q.1‖ ^ 2 - d)| ≤ 2 * p.eta * p.Dmax * (‖q.1‖ ^ 2 + d) := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * p.eta)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hDq (by positivity)) habs (abs_nonneg _) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have e : (1 / 8 + c * ‖q.1‖ ^ 2) * (16 * p.eta * p.Dmax * d) = 2 * p.eta * p.Dmax * (‖q.1‖ ^ 2 + d) := by
      rw [hc]
      field_simp
      ring
    linarith
  have hmeas : Measurable fun w : Euc d => ENNReal.ofReal (exp (1 / 8) * exp (c * ‖w‖ ^ 2)) := by fun_prop
  have hI : Integrable (fun w : Euc d => exp (1 / 8) * exp (c * ‖w‖ ^ 2)) (gam d) :=
    (integrable_exp_norm_sq_gam hc2).const_mul _
  calc _ ≤ ∫⁻ q, ENNReal.ofReal (exp (1 / 8) * exp (c * ‖q.1‖ ^ 2)) ∂(nuN d ν₀) := lintegral_mono hpt
    _ = ∫⁻ w, ENNReal.ofReal (exp (1 / 8) * exp (c * ‖w‖ ^ 2)) ∂(gam d) := lintegral_nu_fstN ν₀ hmeas
    _ = ENNReal.ofReal (∫ w, exp (1 / 8) * exp (c * ‖w‖ ^ 2) ∂(gam d)) :=
        (ofReal_integral_eq_lintegral_ofReal hI
          (Filter.Eventually.of_forall fun w => (mul_pos (exp_pos _) (exp_pos _)).le)).symm
    _ ≤ 2 := by
        rw [integral_const_mul, integral_exp_norm_sq_gam hc2, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
        apply ENNReal.ofReal_le_ofReal
        have h1 := chi_mgf_le hd
        rw [← hc] at h1
        calc exp (1 / 8) * ((1 - 2 * c) ^ (-(1 / 2 : ℝ))) ^ d ≤ exp (1 / 8) * exp (1 / 6) :=
              mul_le_mul_of_nonneg_left h1 (exp_pos _).le
          _ = exp (7 / 24) := by rw [← exp_add]; norm_num
          _ ≤ exp (1 / 2) := exp_le_exp.2 (by norm_num)
          _ ≤ 2 := exp_half_le_two

/-- **The `ψ₁` scale of `ξ`**: on a cloud holding `v` at depth `‖S(μ - v)‖² ≤ 2 (1 + 9.9) F_max`,
`E exp(|ξ_t(v)|/α_ξ) ≤ 2`. -/
theorem psi_xiA {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (ν₀ : ProbabilityMeasure ℝ) (t : ℕ) (s : LGState d)
    (v : Euc d) (hv : ‖s.S (s.mu - v)‖ ^ 2 ≤ 2 * (1 + 9.9) * (anchorPar k d n).Fmax) :
    ∫⁻ q, ENNReal.ofReal (exp (|xiA (anchorPar k d n) φ σ t s v q.1 q.2| / alX (anchorPar k d n))) ∂(nuN d ν₀) ≤ 2 := by
  have h1 := psiA_gen hb (M := 1 + 9.9) (by norm_num) φ σ ν₀ t s v hv
  have h2 := psi_trace (anchorPar k d n) hb.Dmax_pos hb.eta_pos hb.one_le_d φ σ ν₀ t s
  have he := hb.eta_pos
  have hD := hb.Dmax_pos
  have hF := hb.Fmax_pos
  have hd := hb.d_pos
  have h2' : ∫⁻ q, ENNReal.ofReal (exp (|-(2 * (anchorPar k d n).eta * rdD (anchorPar k d n) φ σ t s q.1 q.2 *
      (‖q.1‖ ^ 2 - d))| / (16 * (anchorPar k d n).eta * (anchorPar k d n).Dmax * d))) ∂(nuN d ν₀) ≤ 2 := by
    simpa only [abs_neg] using h2
  have h := lintegral_exp_abs_add_le (measurable_linA_q (anchorPar k d n) hφ σ t s v)
    (by positivity) (by positivity) h1 h2'
  simpa only [xiA, alX, ← sub_eq_add_neg] using h

/-! ## The mean of `ξ` -/

omit hb in
/-- **The trace identity**: `λ D (‖w‖² - d) = Σ_i ⟨A e_i, H (A e_i)⟩` when `S A = I`. -/
theorem trace_rdH (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ) {s : LGState d} (hSA : ∀ x, s.S (s.A x) = x)
    (w : Euc d) (z : ℝ) :
    p.lam * rdD p φ σ t s w z * (‖w‖ ^ 2 - d) =
      ∑ i : Fin d, ⟪s.A (EuclideanSpace.single i 1), rdH p φ σ t s w z (s.A (EuclideanSpace.single i 1))⟫ := by
  simp only [inner_rdH_self, hSA]
  rw [← mul_sum, sum_sub_distrib]
  have h1 : ∑ i : Fin d, ⟪w, (EuclideanSpace.single i (1 : ℝ) : Euc d)⟫ *
      ⟪w, (EuclideanSpace.single i (1 : ℝ) : Euc d)⟫ = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine sum_congr rfl fun i _ => ?_
    rw [EuclideanSpace.inner_single_right]
    simp [sq]
  have h2 : ∑ i : Fin d, ⟪(EuclideanSpace.single i (1 : ℝ) : Euc d), (EuclideanSpace.single i (1 : ℝ) : Euc d)⟫ =
      d := by
    simp [EuclideanSpace.inner_single_left]
  rw [h1, h2]

omit hb in
theorem integrable_trace (p : LGPar d) (hD : 0 ≤ p.Dmax) (hl : 0 < p.lam) {φ : Euc d → ℝ} (hφ : Continuous φ)
    (σ : ℝ) (ν₀ : ProbabilityMeasure ℝ) (t : ℕ) {s : LGState d} (hSA : ∀ x, s.S (s.A x) = x) :
    Integrable (fun q : Euc d × ℝ => 2 * p.eta * rdD p φ σ t s q.1 q.2 * (‖q.1‖ ^ 2 - d)) (nuN d ν₀) ∧
    ∫ q, 2 * p.eta * rdD p φ σ t s q.1 q.2 * (‖q.1‖ ^ 2 - d) ∂(nuN d ν₀) =
      2 * p.eta / p.lam * ∑ i : Fin d,
        ⟪s.A (EuclideanSpace.single i 1), meanHN p φ σ ν₀ t s (s.A (EuclideanSpace.single i 1))⟫ := by
  have hH := Width.integrable_rdH p hD hl.le hφ σ ν₀ t s
  have hi : ∀ i : Fin d, Integrable (fun q : Euc d × ℝ => ⟪s.A (EuclideanSpace.single i 1),
      rdH p φ σ t s q.1 q.2 (s.A (EuclideanSpace.single i 1))⟫) (nuN d ν₀) := fun i =>
    (hH.apply_continuousLinearMap _).const_inner _
  have e : (fun q : Euc d × ℝ => 2 * p.eta * rdD p φ σ t s q.1 q.2 * (‖q.1‖ ^ 2 - d)) = fun q =>
      2 * p.eta / p.lam * ∑ i : Fin d, ⟪s.A (EuclideanSpace.single i 1),
        rdH p φ σ t s q.1 q.2 (s.A (EuclideanSpace.single i 1))⟫ := by
    funext q
    rw [← trace_rdH p φ σ t hSA q.1 q.2]
    field_simp
  rw [e]
  refine ⟨(integrable_finsetSum _ fun i _ => hi i).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
  congr 1
  exact sum_congr rfl fun i _ => Width.integral_inner_rdH p hD hl.le hφ σ ν₀ t s _

/-- **The mean of `ξ`** on a stable cloud of round `t ≥ 1` holding `v` at depth `2 (1 + 9.9) F_max`:
`E ξ_t(v) ≤ -η (F - φ(v)) + 6η/n`. -/
theorem integral_xiA_le (hBA : BiasAN) (hBB : BiasBN) (hFY : FocusY) (hCF : CloudFacts) {φ : Euc d → ℝ}
    (hφc : ConvexOn ℝ Set.univ φ) (hφL : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    {ν₀ : ProbabilityMeasure ℝ} (hν : ν₀ ∈ subG1Laws) {t : ℕ}
    (ht : 1 ≤ t) {s : LGState d} (hSA : ∀ x, s.S (s.A x) = x) (hAB : (anchorPar k d n).StabAB s)
    (hC : (anchorPar k d n).StabC φ s) {v : Euc d}
    (hv : ‖s.S (s.mu - v)‖ ^ 2 ≤ 2 * (1 + 9.9) * (anchorPar k d n).Fmax) :
    ∫ q, xiA (anchorPar k d n) φ σ t s v q.1 q.2 ∂(nuN d ν₀) ≤
      -(anchorPar k d n).eta * (cloudMean φ s - φ v) + 6 * (anchorPar k d n).eta / n := by
  set p := anchorPar k d n with hp
  have hφ : Continuous φ := hφL.continuous
  have hD : 0 < p.Dmax := hb.Dmax_pos
  have hl : 0 < p.lam := hb.lam_pos
  have he : 0 < p.eta := hb.eta_pos
  have hn : (0 : ℝ) < n := hb.n_pos
  have hF : 0 < p.Fmax := hb.Fmax_pos
  have hd : (0 : ℝ) < d := hb.d_pos
  have hkap : kap p = p.eta / 8 := Width.Blk.kap_eq
  have hlam1 : p.lam ≤ 1 / 100 :=
    p.lam_le hb.clam_pos hb.valid.R6.2 hb.valid.pos.2.2 hb.one_le_d hb.m_ge
  set x := s.S (s.mu - v) with hx
  -- the depth
  have hD1 : p.D1 ^ 2 = 2 * p.Fmax := p.D1_sq hb.valid.pos.2.2 hb.one_le_d hb.m_ge
  have hfoc : ‖x‖ ≤ 3.31 * p.D1 := by
    have h0 : 0 ≤ 3.31 * p.D1 := by have := hb.D1_pos; positivity
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) h0 two_ne_zero).mp ?_
    rw [mul_pow, hD1]
    nlinarith
  have hxs : ‖x‖ ≤ √(2 * (1 + 9.9) * p.Fmax) := Real.le_sqrt_of_sq_le hv
  -- focus lemma at `v`
  have hfocus := hFY k hb.valid d n hb.one_le_d hb.two_le_n hb.size φ hφc hφL s hSA hAB v hfoc
  rw [← hp] at hfocus
  -- (bias-a) with (P-a)
  have hA : |⟪s.mu - v, biasGN p φ σ ν₀ t s⟫| ≤ p.lam / n := by
    have h1 := hBA k hb.valid d n hb.one_le_d hb.two_le_n hb.size φ hφc hφL σ hσ0 hσ1 ν₀ hν t ht s hSA hAB hC (s.mu - v)
    have hPa : 6 * p.Dmax * √(2 * (1 + 9.9) * p.Fmax) * p.cP ^ (-(1 / 4 : ℝ)) ≤ p.lam / p.n := hb.size.Pa
    have hc : 0 ≤ 6 * p.Dmax * p.cP ^ (-(1 / 4 : ℝ)) := by
      have := hb.cP_pos
      positivity
    have h2 : 6 * p.Dmax * p.cP ^ (-(1 / 4 : ℝ)) * ‖x‖ ≤
        6 * p.Dmax * √(2 * (1 + 9.9) * p.Fmax) * p.cP ^ (-(1 / 4 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hxs hc
      linarith
    exact h1.trans (h2.trans hPa)
  -- (bias-b) at `μ - v`
  have hrate : biasHRate p ≤ p.lam / (2 * n * p.Fmax) := min_le_left _ _
  have hrate2 : biasHRate p ≤ p.lam / (d * n) := (min_le_right _ _).trans (min_le_left _ _)
  have hrate0 : 0 ≤ biasHRate p := by
    have hS : 0 < p.SigInvMax := hb.SigInvMax_pos
    unfold biasHRate
    positivity
  have hB : |⟪s.mu - v, biasHN p φ σ ν₀ t s (s.mu - v)⟫| ≤ 10.9 * p.lam / n := by
    have h1 := hBB k hb.valid d n hb.one_le_d hb.two_le_n hb.size φ hφc hφL σ hσ0 hσ1 ν₀ hν t ht s hSA hAB hC (s.mu - v)
    refine h1.trans ?_
    calc ‖x‖ ^ 2 * biasHRate p ≤ (2 * (1 + 9.9) * p.Fmax) * (p.lam / (2 * n * p.Fmax)) :=
          mul_le_mul hv hrate hrate0 (by positivity)
      _ = 10.9 * p.lam / n := by field_simp <;> ring
  -- the linear part
  have hlin := linAbar_le p σ ν₀ t s hD.le hl.le he.le hkap hφ v hfocus hA hB
  -- the curvature is nonnegative
  have hcurv : 0 ≤ ⟪s.mu - v, cloudHess φ s (s.mu - v)⟫ := (hCF d φ hφc hφL s hSA).1 (s.mu - v)
  -- the trace part
  obtain ⟨hTi, hTe⟩ := integrable_trace p hD.le hl hφ σ ν₀ t hSA
  have hmH : ∀ i : Fin d, ⟪s.A (EuclideanSpace.single i 1), meanHN p φ σ ν₀ t s (s.A (EuclideanSpace.single i 1))⟫ =
      p.lam * ⟪(EuclideanSpace.single i 1 : Euc d), cloudM φ s (EuclideanSpace.single i 1)⟫ -
        ⟪s.A (EuclideanSpace.single i 1), biasHN p φ σ ν₀ t s (s.A (EuclideanSpace.single i 1))⟫ := by
    intro i
    have e1 : meanHN p φ σ ν₀ t s = p.lam • cloudHess φ s - biasHN p φ σ ν₀ t s := by rw [biasHN]; abel
    rw [e1, sub_apply, smul_apply, inner_sub_right, real_inner_smul_right,
      inner_cloudM_eq hφL s hSA]
  have hbias : ∀ i : Fin d,
      ⟪s.A (EuclideanSpace.single i 1), biasHN p φ σ ν₀ t s (s.A (EuclideanSpace.single i 1))⟫ ≤ p.lam / (d * n) := by
    intro i
    have h1 := hBB k hb.valid d n hb.one_le_d hb.two_le_n hb.size φ hφc hφL σ hσ0 hσ1 ν₀ hν t ht s hSA hAB hC
      (s.A (EuclideanSpace.single i 1))
    rw [hSA, show ‖(EuclideanSpace.single i (1 : ℝ) : Euc d)‖ = 1 by simp, one_pow, one_mul] at h1
    exact (le_abs_self _).trans (h1.trans hrate2)
  have htr : 2 * p.eta * trL (cloudM φ s) - 2 * p.eta / n ≤
      ∫ q, 2 * p.eta * rdD p φ σ t s q.1 q.2 * (‖q.1‖ ^ 2 - d) ∂(nuN d ν₀) := by
    rw [hTe, sum_congr rfl fun i _ => hmH i, sum_sub_distrib, ← mul_sum]
    have hs : ∑ i : Fin d, ⟪s.A (EuclideanSpace.single i 1), biasHN p φ σ ν₀ t s (s.A (EuclideanSpace.single i 1))⟫ ≤
        d * (p.lam / (d * n)) := by
      calc _ ≤ ∑ _i : Fin d, p.lam / (d * n) := sum_le_sum fun i _ => hbias i
        _ = d * (p.lam / (d * n)) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have htrL : trL (cloudM φ s) = ∑ i : Fin d,
        ⟪(EuclideanSpace.single i 1 : Euc d), cloudM φ s (EuclideanSpace.single i 1)⟫ := rfl
    rw [← htrL]
    have e2 : 2 * p.eta / p.lam * (p.lam * trL (cloudM φ s)) = 2 * p.eta * trL (cloudM φ s) := by
      field_simp
    have e3 : 2 * p.eta / p.lam * (d * (p.lam / (d * n))) = 2 * p.eta / n := by
      field_simp
    have h3 := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 * p.eta / p.lam)
    rw [mul_sub, e2]
    linarith
  -- the mean of `ξ`
  have hLi := integrable_linA p σ ν₀ t s hD.le hl.le hφ v
  have hxi : ∫ q, xiA p φ σ t s v q.1 q.2 ∂(nuN d ν₀) = linAbar p φ σ ν₀ t s v -
      ∫ q, 2 * p.eta * rdD p φ σ t s q.1 q.2 * (‖q.1‖ ^ 2 - d) ∂(nuN d ν₀) := by
    rw [linAbar, ← integral_sub hLi hTi]
    rfl
  rw [hxi]
  have hg := hfocus
  have h4 : 0 ≤ p.lam / 8 * ⟪s.mu - v, cloudHess φ s (s.mu - v)⟫ := by positivity
  have h5 : p.eta / 2 * (cloudMean φ s - φ v - 2 * trL (cloudM φ s) - 2 / n) ≤
      p.eta / 2 * ⟪cloudGrad φ s, s.mu - v⟫ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h6 : kap p / 2 * (10.9 * p.lam / n) ≤ p.eta / n := by
    rw [hkap]
    have : p.eta / 8 / 2 * (10.9 * p.lam / n) = p.eta / n * (10.9 / 16 * p.lam) := by field_simp; ring
    rw [this]
    have h7 : 10.9 / 16 * p.lam ≤ 1 := by linarith
    calc p.eta / n * (10.9 / 16 * p.lam) ≤ p.eta / n * 1 := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = p.eta / n := mul_one _
  have h8 : p.eta * (p.lam / n) ≤ p.eta / n := by
    have : p.eta * (p.lam / n) = p.eta / n * p.lam := by ring
    rw [this]
    calc p.eta / n * p.lam ≤ p.eta / n * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = p.eta / n := mul_one _
  have e9 : p.eta / 2 * (2 / n) = p.eta / n := by ring
  have e10 : 6 * p.eta / n = 6 * (p.eta / n) := by ring
  have e11 : 2 * p.eta / n = 2 * (p.eta / n) := by ring
  linarith

end Blk

end BcoDim.Anchor
