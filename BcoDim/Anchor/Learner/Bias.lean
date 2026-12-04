/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Learner.Read
public import BcoDim.Anchor.Learner.FocusY
public import BcoDim.Lib.Bandit.N3.Class

@[expose] public section

/-!
# The truncation biases of the reads

The bias lemma of Lattimore and György (arXiv 2302.05371), at a stable cloud of round `t ≥ 1`. With
`Y = φ(μ + A W) + σ Z` and `T` the indicator of `|Y - Y_prev| ≤ D_max ∧ ‖W‖ ≤ W_max`, the conceptual part reads
`E[(Y - Y_prev) u(W)] = E[φ(μ + A W) u(W)]` for `E u(W) = 0` (`integral_nu_read_mulN`: the noise is centred and
independent of `W`), so both biases are `E[(1 - T)(Y - Y_prev) u(W)]` for `u = ⟪W, S v⟫` (gradient) and
`u = ⟪W, S v⟫² - ‖S v‖²` (Hessian). The tedious part (`bias_coreN`): on `StabAB`, `w ↦ φ(μ + A w)` is
`2^{1/2}`-Lipschitz, so the cut has probability at most `1/c_P` by (R1) to (R3) of `LGConst.Valid` and `E(Y - Y_prev)⁴ ≤ (6 D_max)⁴`
by `StabC`; then `|E[(1 - T)(Y - Y_prev) u]| ≤ 6 D_max c_P^{-1/4} (E u²)^{1/2}` (`abs_integral_tail_le`). Finally
`E⟪W, S v⟫² = ‖S v‖²`, `E(⟪W, S v⟫² - ‖S v‖²)² = 2‖S v‖⁴`, and (P-b) with `2^{1/2} ≤ d + 1`. All of it holds when the
noise of the round has any law `ν₀` of the class N3 (`biasAN`, `biasBN`), which enters only through its mean `0` and
the sub-Gaussian read of `Read.lean`; the Gaussian case is the instance at `ν₀ = N(0, 1)`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace NNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Anchor

variable {d : ℕ}

/-! ## Integrals over `ν` of functions of one coordinate -/

section Fst

variable (ν₀ : ProbabilityMeasure ℝ)

theorem integral_nu_fstN (g : Euc d → ℝ) : ∫ q, g q.1 ∂(Width.nuN d ν₀) = ∫ w, g w ∂(gam d) := by
  have h := integral_prod_mul (L := ℝ) (μ := gam d) (ν := (ν₀ : Measure ℝ)) g (fun _ => (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, one_smul] at h
  exact h

theorem integrable_nu_fstN {g : Euc d → ℝ} (hg : Integrable g (gam d)) :
    Integrable (fun q : Euc d × ℝ => g q.1) (Width.nuN d ν₀) := by
  have h := hg.mul_prod (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ => (1 : ℝ)) (ν₀ : Measure ℝ))
  simp only [mul_one] at h
  exact h

variable {ν₀}

theorem integral_nu_fst_mul_sndN (hν : ν₀ ∈ subG1Laws) (g : Euc d → ℝ) :
    ∫ q, g q.1 * q.2 ∂(Width.nuN d ν₀) = 0 := by
  have h := integral_prod_mul (L := ℝ) (μ := gam d) (ν := (ν₀ : Measure ℝ)) g (fun z => z)
  rw [integral_id_of_mem hν, mul_zero] at h
  exact h

theorem integrable_nu_fst_mul_sndN (hν : ν₀ ∈ subG1Laws) {g : Euc d → ℝ} (hg : Integrable g (gam d)) :
    Integrable (fun q : Euc d × ℝ => g q.1 * q.2) (Width.nuN d ν₀) :=
  hg.mul_prod ((show HasSubgaussianMGF id 1 (ν₀ : Measure ℝ) from hν).integrable :
    Integrable (fun z : ℝ => z) (ν₀ : Measure ℝ))

/-- The conceptual part of the bias lemma: for `E u(W) = 0` and a centred noise law `ν₀`,
`E[(φ(μ + A W) + σ Z - y₀) u(W)] = E[φ(μ + A W) u(W)]`. -/
theorem integral_nu_read_mulN (hν : ν₀ ∈ subG1Laws) {φ : Euc d → ℝ} (s : LGState d) (σ y₀ : ℝ)
    {u : Euc d → ℝ} (hu : Integrable u (gam d)) (hφu : Integrable (fun w => φ (s.play w) * u w) (gam d))
    (hu0 : ∫ w, u w ∂(gam d) = 0) :
    Integrable (fun q : Euc d × ℝ => (φ (s.play q.1) + σ * q.2 - y₀) * u q.1) (Width.nuN d ν₀) ∧
      ∫ q, (φ (s.play q.1) + σ * q.2 - y₀) * u q.1 ∂(Width.nuN d ν₀) = ∫ w, φ (s.play w) * u w ∂(gam d) := by
  have e : (fun q : Euc d × ℝ => (φ (s.play q.1) + σ * q.2 - y₀) * u q.1) =
      fun q => (φ (s.play q.1) * u q.1 + σ * (u q.1 * q.2)) - y₀ * u q.1 := by
    funext q
    ring
  have i1 : Integrable (fun q : Euc d × ℝ => φ (s.play q.1) * u q.1) (Width.nuN d ν₀) := integrable_nu_fstN ν₀ hφu
  have i2 : Integrable (fun q : Euc d × ℝ => σ * (u q.1 * q.2)) (Width.nuN d ν₀) :=
    (integrable_nu_fst_mul_sndN hν hu).const_mul σ
  have i3 : Integrable (fun q : Euc d × ℝ => y₀ * u q.1) (Width.nuN d ν₀) :=
    (integrable_nu_fstN ν₀ hu).const_mul y₀
  have i12 : Integrable (fun q : Euc d × ℝ => φ (s.play q.1) * u q.1 + σ * (u q.1 * q.2)) (Width.nuN d ν₀) :=
    i1.add i2
  refine ⟨by rw [e]; exact i12.sub i3, ?_⟩
  rw [e, integral_sub i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_nu_fstN ν₀ (fun w => φ (s.play w) * u w), integral_nu_fst_mul_sndN hν u, integral_nu_fstN ν₀ u, hu0]
  ring

end Fst

/-! ## The truncated difference -/

theorem rdD_eq (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) {t : ℕ} (ht : 1 ≤ t) (s : LGState d) (w : Euc d) (z : ℝ) :
    Width.rdD p φ σ t s w z = if |φ (s.play w) + σ * z - s.yprev| ≤ p.Dmax ∧ ‖w‖ ≤ p.Wmax then
      φ (s.play w) + σ * z - s.yprev else 0 := by
  unfold Width.rdD LGPar.dtrunc
  simp only [show t ≠ 0 by omega, ↓reduceIte]

theorem measurableSet_keep (p : LGPar d) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (s : LGState d) :
    MeasurableSet {q : Euc d × ℝ | |φ (s.play q.1) + σ * q.2 - s.yprev| ≤ p.Dmax ∧ ‖q.1‖ ≤ p.Wmax} := by
  have hc : Continuous fun q : Euc d × ℝ => |φ (s.play q.1) + σ * q.2 - s.yprev| := by
    unfold LGState.play
    fun_prop
  rw [Set.ofPred_and]
  exact (measurableSet_le hc.measurable measurable_const).inter
    (measurableSet_le (continuous_norm.comp continuous_fst).measurable measurable_const)

theorem measurable_rdD (p : LGPar d) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) {t : ℕ} (ht : 1 ≤ t)
    (s : LGState d) : Measurable (fun q : Euc d × ℝ => Width.rdD p φ σ t s q.1 q.2) := by
  simp only [rdD_eq p φ σ ht]
  have hY : Continuous fun q : Euc d × ℝ => φ (s.play q.1) + σ * q.2 - s.yprev := by
    unfold LGState.play
    fun_prop
  exact Measurable.ite (measurableSet_keep p hφ σ s) hY.measurable measurable_const

theorem abs_rdD_le (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) {t : ℕ} (ht : 1 ≤ t) (s : LGState d)
    (hD : 0 ≤ p.Dmax) (w : Euc d) (z : ℝ) : |Width.rdD p φ σ t s w z| ≤ p.Dmax := by
  rw [rdD_eq p φ σ ht]
  split_ifs with h
  · exact h.1
  · rw [abs_zero]; exact hD

/-- `|Y - Y_prev - D| ≤ 1_B |Y - Y_prev|` with `B` the cut. -/
theorem abs_sub_rdD_le (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) {t : ℕ} (ht : 1 ≤ t) (s : LGState d)
    (q : Euc d × ℝ) :
    |(φ (s.play q.1) + σ * q.2 - s.yprev) - Width.rdD p φ σ t s q.1 q.2| ≤
      {q : Euc d × ℝ | |φ (s.play q.1) + σ * q.2 - s.yprev| ≤ p.Dmax ∧ ‖q.1‖ ≤ p.Wmax}ᶜ.indicator 1 q *
        |φ (s.play q.1) + σ * q.2 - s.yprev| := by
  rw [rdD_eq p φ σ ht]
  split_ifs with h
  · rw [sub_self, abs_zero]
    exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (abs_nonneg _)
  · rw [sub_zero, Set.indicator_of_mem (by simpa using h), Pi.one_apply, one_mul]

/-! ## The parameter block of the anchor -/

namespace LGPar

variable (p : LGPar d)

theorem cP_pos (hm : 6 ≤ p.k.m) : 0 < p.cP := by linarith [p.cP_ge hm]

theorem exp_LP (hm : 6 ≤ p.k.m) : exp p.LP = p.cP := exp_log (p.cP_pos hm)

theorem Dmax_ge (hCD : 15 ≤ p.k.CD) (hdiam : 0 ≤ p.diam) : 15 * √p.LP ≤ p.Dmax := by
  unfold Dmax
  have h1 : 1 ≤ 1 + p.diam / d := by
    have : 0 ≤ p.diam / d := by positivity
    linarith
  have h2 : 0 ≤ √p.LP := sqrt_nonneg _
  have h3 : 15 ≤ p.k.CD * (1 + p.diam / d) := by nlinarith
  exact mul_le_mul_of_nonneg_right h3 h2

theorem Dmax_sq_ge (hCD : 15 ≤ p.k.CD) (hdiam : 0 ≤ p.diam) (hm : 6 ≤ p.k.m) : 225 * p.LP ≤ p.Dmax ^ 2 := by
  have h := p.Dmax_ge hCD hdiam
  have hL := p.four_le_LP hm
  have h0 : 0 ≤ 15 * √p.LP := by positivity
  have := pow_le_pow_left₀ h0 h 2
  rw [mul_pow, Real.sq_sqrt (by linarith)] at this
  linarith

theorem two_le_Dmax (hCD : 15 ≤ p.k.CD) (hdiam : 0 ≤ p.diam) (hm : 6 ≤ p.k.m) : 2 ≤ p.Dmax := by
  have h := p.Dmax_ge hCD hdiam
  have hL := p.four_le_LP hm
  have : 2 ≤ √p.LP := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hL
  linarith

theorem Wmax_sub_ge (hCW : 3 ≤ p.k.CW) (hd : 1 ≤ d) (hm : 6 ≤ p.k.m) :
    √(d : ℝ) ≤ p.Wmax ∧ 4 * p.LP ≤ (p.Wmax - √(d : ℝ)) ^ 2 := by
  have hL := p.four_le_LP hm
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 2 ≤ √p.LP := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hL
  have hsd : 1 ≤ √(d : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hd'
  have hW : p.Wmax = p.k.CW * (√(d : ℝ) * √p.LP) := by
    unfold Wmax
    rw [Real.sqrt_mul (by linarith)]
  -- `W_max - d^{1/2} ≥ 2 d^{1/2} L_P^{1/2} ≥ 2 L_P^{1/2}`
  have h1 : 2 * √p.LP ≤ p.Wmax - √(d : ℝ) := by
    rw [hW]
    have : √(d : ℝ) * √p.LP ≥ √p.LP := by nlinarith
    nlinarith
  have h2 : 0 ≤ 2 * √p.LP := by positivity
  refine ⟨by linarith, ?_⟩
  have := pow_le_pow_left₀ h2 h1 2
  rw [mul_pow, Real.sq_sqrt (by linarith)] at this
  linarith

/-- The cut has probability at most `1/c_P` at a proxy `c ≤ 3`. -/
theorem cut_le (hCD : 15 ≤ p.k.CD) (hCW : 3 ≤ p.k.CW) (hdiam : 0 ≤ p.diam) (hd : 1 ≤ d) (hm : 6 ≤ p.k.m)
    {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 3) :
    2 * exp (-(p.Dmax / 2) ^ 2 / (2 * c)) + exp (-(p.Wmax - √(d : ℝ)) ^ 2 / 2) ≤ 1 / p.cP := by
  have hL := p.four_le_LP hm
  have hD2 := p.Dmax_sq_ge hCD hdiam hm
  have hW := (p.Wmax_sub_ge hCW hd hm).2
  have e1 : exp (-(p.Dmax / 2) ^ 2 / (2 * c)) ≤ exp (-(2 * p.LP)) := by
    apply exp_le_exp.mpr
    rw [div_pow, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    nlinarith
  have e2 : exp (-(p.Wmax - √(d : ℝ)) ^ 2 / 2) ≤ exp (-(2 * p.LP)) := by
    apply exp_le_exp.mpr
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by norm_num)]
    linarith
  have e3 : 3 * exp (-(2 * p.LP)) ≤ exp (-p.LP) := by
    have h3 : (3 : ℝ) ≤ exp p.LP := by linarith [add_one_le_exp p.LP]
    have : exp (-(2 * p.LP)) * exp p.LP = exp (-p.LP) := by rw [← exp_add]; ring_nf
    rw [← this]
    exact mul_le_mul_of_nonneg_left h3 (exp_pos _).le |>.trans_eq' (by ring)
  have e4 : exp (-p.LP) = 1 / p.cP := by rw [exp_neg, p.exp_LP hm, one_div]
  linarith

theorem rpow_quarter_pow_four (hm : 6 ≤ p.k.m) : (p.cP ^ (-(1 / 4 : ℝ))) ^ 4 = 1 / p.cP := by
  rw [← Real.rpow_mul_natCast (p.cP_pos hm).le]
  norm_num [Real.rpow_neg_one]

end LGPar

/-! ## The bias of a read, from the cut and the fourth moment -/

/-- The core of the bias lemma: on a stable cloud of round `t ≥ 1` (`StabAB`, `StabC`), for `u` with `E u(W) = 0`,
`|E[φ(μ + A W) u(W)] - E[D u(W)]| ≤ 6 D_max c_P^{-1/4} b` whenever `E u(W)² ≤ b²`. -/
theorem bias_coreN (k : LGConst) (hk : k.Valid) {d n : ℕ} (hd : 1 ≤ d) {φ : Euc d → ℝ} (hφ : LipschitzWith 1 φ)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {ν₀ : ProbabilityMeasure ℝ} (hν : ν₀ ∈ subG1Laws) {t : ℕ}
    (ht : 1 ≤ t) (s : LGState d)
    (hstab : (anchorPar k d n).StabAB s) (hC : (anchorPar k d n).StabC φ s) {u : Euc d → ℝ}
    (hu : Integrable u (gam d)) (hu2 : Integrable (fun w => u w ^ 2) (gam d))
    (hφu : Integrable (fun w => φ (s.play w) * u w) (gam d)) (hu0 : ∫ w, u w ∂(gam d) = 0) {b : ℝ} (hb : 0 ≤ b)
    (hub : ∫ w, u w ^ 2 ∂(gam d) ≤ b ^ 2) :
    |∫ w, φ (s.play w) * u w ∂(gam d) -
        ∫ q, Width.rdD (anchorPar k d n) φ σ t s q.1 q.2 * u q.1 ∂(Width.nuN d ν₀)| ≤
      6 * (anchorPar k d n).Dmax * (anchorPar k d n).cP ^ (-(1 / 4 : ℝ)) * b := by
  set p := anchorPar k d n with hp
  have hm : 6 ≤ p.k.m := hk.R3
  have hCD : 15 ≤ p.k.CD := hk.R2
  have hCW : 3 ≤ p.k.CW := hk.R1
  have hdiam : 0 ≤ p.diam := Real.sqrt_nonneg _
  have hD2 := p.two_le_Dmax hCD hdiam hm
  have hcP := p.cP_pos hm
  -- `w ↦ φ(μ + A w)` is `2^{1/2}`-Lipschitz on `StabAB`
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsig : p.sig1 ≤ 1 := by
    show √(d : ℝ) / d ≤ 1
    rw [div_le_one (by positivity), Real.sqrt_le_left (by positivity)]
    nlinarith
  have hsig0 : 0 ≤ p.sig1 := by show 0 ≤ √(d : ℝ) / d; positivity
  have hAt : ‖ContinuousLinearMap.adjoint s.A‖ ≤ √2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    have h1 := hstab.1 x
    have h2 : 2 * p.sig1 ^ 2 * ‖x‖ ^ 2 ≤ (√2 * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have : p.sig1 ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ‖x‖]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp (h1.trans h2)
  have hA : ‖s.A‖₊ ≤ NNReal.sqrt 2 := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_sqrt, NNReal.coe_ofNat,
      ← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint s.A]
    exact hAt
  have hplay : LipschitzWith ‖s.A‖₊ (fun w : Euc d => s.mu + s.A w) := by
    have := ((isometry_add_left s.mu).lipschitzWith).comp s.A.lipschitzWith
    simpa [Function.comp_def] using this
  have hf : LipschitzWith (NNReal.sqrt 2) (fun w => φ (s.play w)) := by
    have := hφ.comp hplay
    simp only [one_mul] at this
    exact this.weaken hA
  have hcsq : ((NNReal.sqrt 2 : ℝ≥0) : ℝ) ^ 2 = 2 := by
    rw [Real.coe_sqrt, NNReal.coe_ofNat, Real.sq_sqrt (by norm_num)]
  -- the cut
  set B := {q : Euc d × ℝ | |φ (s.play q.1) + σ * q.2 - s.yprev| ≤ p.Dmax ∧ ‖q.1‖ ≤ p.Wmax}ᶜ with hBdef
  have hBm : MeasurableSet B := (measurableSet_keep p hφ.continuous σ s).compl
  have hC' : |∫ w, φ (s.play w) ∂(gam d) - s.yprev| ≤ p.Dmax / 2 := hC
  have hcut := cut_probN hf σ s.yprev p.Dmax p.Wmax (by linarith) (p.Wmax_sub_ge hCW hd hm).1 hC' hν
  rw [hcsq] at hcut
  have hPB : (Width.nuN d ν₀).real B ≤ 1 / p.cP := by
    refine le_trans (le_of_eq ?_) (hcut.trans (p.cut_le hCD hCW hdiam hd hm (c := 2 + σ ^ 2) (by positivity)
      (by nlinarith)))
    rfl
  -- the fourth moment
  obtain ⟨hD4i, hD4⟩ := read_fourth_leN hf σ s.yprev hν
  rw [hcsq] at hD4
  have hD4' : ∫ q, (φ (s.play q.1) + σ * q.2 - s.yprev) ^ 4 ∂(Width.nuN d ν₀) ≤ 1296 * p.Dmax ^ 4 := by
    refine hD4.trans ?_
    have he : exp ((2 + σ ^ 2) / 2) ≤ 8 := by
      have h1 : exp ((2 + σ ^ 2) / 2) ≤ exp 2 := exp_le_exp.mpr (by nlinarith)
      have h2 : exp 2 = exp 1 ^ 2 := by rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]; ring
      have h3 := Real.exp_one_lt_d9
      have h4 : exp 1 ^ 2 ≤ 2.7182818286 ^ 2 := pow_le_pow_left₀ (exp_pos 1).le h3.le 2
      linarith [show (2.7182818286 : ℝ) ^ 2 ≤ 8 by norm_num]
    have hm4 : (∫ w, φ (s.play w) ∂(gam d) - s.yprev) ^ 4 ≤ (p.Dmax / 2) ^ 4 := by
      rw [← Even.pow_abs ⟨2, rfl⟩]
      exact pow_le_pow_left₀ (abs_nonneg _) hC' 4
    have hD16 : 16 ≤ p.Dmax ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num) hD2 4
      norm_num at this
      linarith
    nlinarith
  -- the bound
  have hlift := integral_nu_read_mulN hν (φ := φ) s σ s.yprev hu hφu hu0
  have hrdu : Integrable (fun q : Euc d × ℝ => Width.rdD p φ σ t s q.1 q.2 * u q.1) (Width.nuN d ν₀) := by
    refine ((integrable_nu_fstN ν₀ hu).norm.const_mul p.Dmax).mono'
      ((measurable_rdD p hφ.continuous σ ht s).aestronglyMeasurable.mul
        (integrable_nu_fstN ν₀ hu).aestronglyMeasurable) (Filter.Eventually.of_forall fun q => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_rdD_le p φ σ ht s (by linarith) q.1 q.2) (abs_nonneg _)
  have hdiff : ∫ w, φ (s.play w) * u w ∂(gam d) -
      ∫ q, Width.rdD p φ σ t s q.1 q.2 * u q.1 ∂(Width.nuN d ν₀) =
      ∫ q, ((φ (s.play q.1) + σ * q.2 - s.yprev) - Width.rdD p φ σ t s q.1 q.2) * u q.1 ∂(Width.nuN d ν₀) := by
    rw [← hlift.2, ← integral_sub hlift.1 hrdu]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only
    ring
  rw [hdiff]
  have hYc : Continuous fun q : Euc d × ℝ => φ (s.play q.1) + σ * q.2 - s.yprev := by
    have := hφ.continuous
    unfold LGState.play
    fun_prop
  have hGm : AEStronglyMeasurable
      (fun q : Euc d × ℝ => (φ (s.play q.1) + σ * q.2 - s.yprev) - Width.rdD p φ σ t s q.1 q.2) (Width.nuN d ν₀) :=
    hYc.aestronglyMeasurable.sub (measurable_rdD p hφ.continuous σ ht s).aestronglyMeasurable
  have hK : 0 < 6 * p.Dmax * p.cP ^ (-(1 / 4 : ℝ)) := by
    have := Real.rpow_pos_of_pos hcP (-(1 / 4 : ℝ))
    positivity
  have hKB : (Width.nuN d ν₀).real B * ∫ q, (φ (s.play q.1) + σ * q.2 - s.yprev) ^ 4 ∂(Width.nuN d ν₀) ≤
      (6 * p.Dmax * p.cP ^ (-(1 / 4 : ℝ))) ^ 4 := by
    rw [mul_pow, mul_pow, p.rpow_quarter_pow_four hm]
    have h0 : 0 ≤ ∫ q, (φ (s.play q.1) + σ * q.2 - s.yprev) ^ 4 ∂(Width.nuN d ν₀) :=
      integral_nonneg fun q => by positivity
    calc (Width.nuN d ν₀).real B * ∫ q, (φ (s.play q.1) + σ * q.2 - s.yprev) ^ 4 ∂(Width.nuN d ν₀)
        ≤ 1 / p.cP * (1296 * p.Dmax ^ 4) := mul_le_mul hPB hD4' h0 (by positivity)
      _ = 6 ^ 4 * p.Dmax ^ 4 * (1 / p.cP) := by ring
  have hub' : ∫ q, u q.1 ^ 2 ∂(Width.nuN d ν₀) ≤ b ^ 2 := by
    rw [integral_nu_fstN ν₀ (fun w => u w ^ 2)]
    exact hub
  exact abs_integral_tail_le hBm hGm hD4i (integrable_nu_fstN ν₀ hu2) (abs_sub_rdD_le p φ σ ht s) hK hb hKB hub'


/-! ## (bias-a) and (bias-b) -/

theorem integrable_rdGN (p : LGPar d) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) {t : ℕ} (ht : 1 ≤ t)
    (s : LGState d) (hD : 0 ≤ p.Dmax) (ν₀ : ProbabilityMeasure ℝ) :
    Integrable (fun q : Euc d × ℝ => Width.rdG p φ σ t s q.1 q.2) (Width.nuN d ν₀) := by
  have hn : Integrable (fun q : Euc d × ℝ => ‖q.1‖) (Width.nuN d ν₀) :=
    integrable_nu_fstN ν₀ (by simpa using integrable_norm_pow_gam (d := d) 1)
  refine (hn.const_mul (p.Dmax * ‖ContinuousLinearMap.adjoint s.S‖)).mono'
    ((measurable_rdD p hφ σ ht s).aestronglyMeasurable.smul
      (by fun_prop : Continuous fun q : Euc d × ℝ => ContinuousLinearMap.adjoint s.S q.1).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun q => ?_)
  simp only [Width.rdG, norm_smul, Real.norm_eq_abs]
  have h1 := abs_rdD_le p φ σ ht s hD q.1 q.2
  have h2 := (ContinuousLinearMap.adjoint s.S).le_opNorm q.1
  calc |Width.rdD p φ σ t s q.1 q.2| * ‖ContinuousLinearMap.adjoint s.S q.1‖
      ≤ p.Dmax * (‖ContinuousLinearMap.adjoint s.S‖ * ‖q.1‖) := mul_le_mul h1 h2 (norm_nonneg _) hD
    _ = _ := by ring

/-- **(bias-a)** of P1 when the noise of the round has a law of the class N3. -/
theorem biasAN : Width.BiasAN := by
  intro k hk d n hd hn hsz φ hc hφ σ hσ0 hσ1 ν₀ hν t ht s hSA hstab hC v
  set p := anchorPar k d n with hp
  have hD : 0 ≤ p.Dmax := by linarith [p.two_le_Dmax hk.R2 (Real.sqrt_nonneg _) hk.R3]
  have hrdG := integrable_rdGN p hφ.continuous σ ht s hD ν₀
  have hφu : Integrable (fun w => φ (s.play w) * ⟪w, s.S v⟫) (gam d) := by
    have h := (integrable_cloud_vec hφ s (ContinuousLinearMap.id ℝ (Euc d))).inner_const (𝕜 := ℝ) (s.S v)
    refine h.congr (Filter.Eventually.of_forall fun w => ?_)
    simp only [ContinuousLinearMap.id_apply, real_inner_smul_left]
  have e1 : ⟪v, Width.biasGN p φ σ ν₀ t s⟫ = ∫ w, φ (s.play w) * ⟪w, s.S v⟫ ∂(gam d) -
      ∫ q, Width.rdD p φ σ t s q.1 q.2 * ⟪q.1, s.S v⟫ ∂(Width.nuN d ν₀) := by
    rw [Width.biasGN, inner_sub_right, real_inner_comm (cloudGrad φ s) v, inner_cloudGrad hφ, Width.meanGN,
      ← integral_inner hrdG]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [Width.rdG, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have hu2 : Integrable (fun w : Euc d => ⟪w, s.S v⟫ ^ 2) (gam d) := by
    simpa only [sq] using integrable_inner_mul_inner_gam (s.S v) (s.S v)
  have hub : ∫ w, ⟪w, s.S v⟫ ^ 2 ∂(gam d) ≤ ‖s.S v‖ ^ 2 := by
    simp only [sq]
    rw [integral_inner_mul_inner_gam, real_inner_self_eq_norm_mul_norm]
  rw [e1]
  exact bias_coreN k hk hd hφ hσ0 hσ1 hν ht s hstab hC (integrable_inner_gam (s.S v)) hu2 hφu
    (integral_inner_gam (s.S v)) (norm_nonneg _) hub

theorem integrable_rdHN (p : LGPar d) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) {t : ℕ} (ht : 1 ≤ t)
    (s : LGState d) (hD : 0 ≤ p.Dmax) (hl : 0 ≤ p.lam) (ν₀ : ProbabilityMeasure ℝ) :
    Integrable (fun q : Euc d × ℝ => Width.rdH p φ σ t s q.1 q.2) (Width.nuN d ν₀) := by
  set C := ‖ContinuousLinearMap.adjoint s.S‖ * ‖s.S‖
  have hn : Integrable (fun q : Euc d × ℝ => ‖q.1‖ ^ 2 + 1) (Width.nuN d ν₀) :=
    integrable_nu_fstN ν₀ ((integrable_norm_pow_gam (d := d) 2).add (integrable_const 1))
  have hM : Continuous fun q : Euc d × ℝ => (ContinuousLinearMap.adjoint s.S).comp
      ((InnerProductSpace.rankOne ℝ q.1 q.1 - ContinuousLinearMap.id ℝ (Euc d)).comp s.S) := by
    refine continuous_const.clm_comp ((Continuous.sub ?_ continuous_const).clm_comp continuous_const)
    rw [continuous_clm_apply]
    intro z
    simp only [InnerProductSpace.rankOne_apply]
    fun_prop
  refine (hn.const_mul (p.lam * p.Dmax * C)).mono'
    ((((measurable_rdD p hφ σ ht s).const_mul p.lam).aestronglyMeasurable).smul hM.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun q => ?_)
  have hR : ‖InnerProductSpace.rankOne ℝ q.1 q.1 - ContinuousLinearMap.id ℝ (Euc d)‖ ≤ ‖q.1‖ ^ 2 + 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [InnerProductSpace.norm_rankOne, sq]
    gcongr
    exact ContinuousLinearMap.norm_id_le
  have hop : ‖(ContinuousLinearMap.adjoint s.S).comp
      ((InnerProductSpace.rankOne ℝ q.1 q.1 - ContinuousLinearMap.id ℝ (Euc d)).comp s.S)‖ ≤
      C * (‖q.1‖ ^ 2 + 1) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖ContinuousLinearMap.adjoint s.S‖ *
          ‖(InnerProductSpace.rankOne ℝ q.1 q.1 - ContinuousLinearMap.id ℝ (Euc d)).comp s.S‖ ≤
        ‖ContinuousLinearMap.adjoint s.S‖ * ((‖q.1‖ ^ 2 + 1) * ‖s.S‖) := by
          gcongr
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
      _ = C * (‖q.1‖ ^ 2 + 1) := by ring
  have h1 := abs_rdD_le p φ σ ht s hD q.1 q.2
  simp only [Width.rdH, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hl]
  calc p.lam * |Width.rdD p φ σ t s q.1 q.2| * ‖(ContinuousLinearMap.adjoint s.S).comp
        ((InnerProductSpace.rankOne ℝ q.1 q.1 - ContinuousLinearMap.id ℝ (Euc d)).comp s.S)‖
      ≤ p.lam * p.Dmax * (C * (‖q.1‖ ^ 2 + 1)) := by
        gcongr
    _ = _ := by ring

/-- **(bias-b)** of P1 when the noise of the round has a law of the class N3. -/
theorem biasBN : Width.BiasBN := by
  intro k hk d n hd hn hsz φ hc hφ σ hσ0 hσ1 ν₀ hν t ht s hSA hstab hC v
  set p := anchorPar k d n with hp
  have hD : 0 ≤ p.Dmax := by linarith [p.two_le_Dmax hk.R2 (Real.sqrt_nonneg _) hk.R3]
  have hl0 : 0 < p.lam := p.lam_pos hk.pos.2.1 hk.pos.2.2 hd hk.R3
  have hrdH := integrable_rdHN p hφ.continuous σ ht s hD hl0.le ν₀
  set x := s.S v with hx
  set u : Euc d → ℝ := fun w => ⟪w, x⟫ * ⟪w, x⟫ - ⟪x, x⟫ with hu
  have hφu : Integrable (fun w => φ (s.play w) * u w) (gam d) := by
    have h := ((integrable_cloudHess_integrand hφ s).apply_continuousLinearMap v).const_inner (𝕜 := ℝ) v
    refine h.congr (Filter.Eventually.of_forall fun h => ?_)
    simp only [hu, hx, smul_apply, ContinuousLinearMap.comp_apply, real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right, sub_apply, InnerProductSpace.rankOne_apply,
      ContinuousLinearMap.id_apply, inner_sub_right, real_inner_smul_right]
    rw [real_inner_comm (s.S v) h]
  have e1 : ⟪v, Width.biasHN p φ σ ν₀ t s v⟫ = p.lam * (∫ w, φ (s.play w) * u w ∂(gam d) -
      ∫ q, Width.rdD p φ σ t s q.1 q.2 * u q.1 ∂(Width.nuN d ν₀)) := by
    have hH : ⟪v, Width.meanHN p φ σ ν₀ t s v⟫ =
        p.lam * ∫ q, Width.rdD p φ σ t s q.1 q.2 * u q.1 ∂(Width.nuN d ν₀) := by
      rw [Width.meanHN, ContinuousLinearMap.integral_apply hrdH, ← integral_inner (hrdH.apply_continuousLinearMap v),
        ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      simp only [hu, hx, Width.rdH, smul_apply, ContinuousLinearMap.comp_apply, real_inner_smul_right,
        ContinuousLinearMap.adjoint_inner_right, sub_apply, InnerProductSpace.rankOne_apply,
        ContinuousLinearMap.id_apply, inner_sub_right]
      rw [real_inner_comm (s.S v) q.1]
      ring
    have hG : ⟪v, cloudHess φ s v⟫ = ∫ w, φ (s.play w) * u w ∂(gam d) := inner_cloudHess hφ s v v
    rw [Width.biasHN, sub_apply, smul_apply, inner_sub_right,
      real_inner_smul_right, hG, hH]
    ring
  -- the moments of `u`
  have hi2 := integrable_inner_mul_inner_gam x x
  have hu1 : Integrable u (gam d) := hi2.sub (integrable_const _)
  have hi4 : Integrable (fun w : Euc d => ⟪w, x⟫ ^ 4) (gam d) := by
    refine ((integrable_norm_pow_gam (d := d) 4).const_mul (‖x‖ ^ 4)).mono'
      (by fun_prop) (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_pow, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm w x).trans_eq (mul_comm _ _)) 4
  have e2 : (fun w => u w ^ 2) = fun w => ⟪w, x⟫ ^ 4 + (-(2 * ⟪x, x⟫) * (⟪w, x⟫ * ⟪w, x⟫) + ⟪x, x⟫ ^ 2) := by
    funext w
    simp only [hu]
    ring
  have hu2 : Integrable (fun w => u w ^ 2) (gam d) := by
    rw [e2]
    exact hi4.add ((hi2.const_mul _).add (integrable_const _))
  have hu0 : ∫ w, u w ∂(gam d) = 0 := by
    simp only [hu]
    rw [integral_sub hi2 (integrable_const _), integral_inner_mul_inner_gam, integral_const, probReal_univ,
      one_smul, sub_self]
  have hub : ∫ w, u w ^ 2 ∂(gam d) ≤ (√2 * ‖x‖ ^ 2) ^ 2 := by
    have I3 : Integrable (fun w : Euc d => -(2 * ⟪x, x⟫) * (⟪w, x⟫ * ⟪w, x⟫)) (gam d) := hi2.const_mul _
    have I2 : Integrable (fun w : Euc d => -(2 * ⟪x, x⟫) * (⟪w, x⟫ * ⟪w, x⟫) + ⟪x, x⟫ ^ 2) (gam d) :=
      I3.add (integrable_const _)
    rw [e2, integral_add hi4 I2, integral_add I3 (integrable_const _), integral_const_mul,
      integral_inner_pow_four_gam, integral_inner_mul_inner_gam, integral_const, probReal_univ, one_smul,
      real_inner_self_eq_norm_sq, mul_pow, Real.sq_sqrt (by norm_num)]
    ring_nf
    rfl
  have core := bias_coreN k hk hd hφ hσ0 hσ1 hν ht s hstab hC hu1 hu2 hφu hu0 (by positivity) hub
  rw [e1, abs_mul, abs_of_pos hl0]
  have hPb := hsz.Pb
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs2 : √2 ≤ (d : ℝ) + 1 := by
    have : √2 ≤ 2 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hK : 0 ≤ 6 * p.Dmax * p.cP ^ (-(1 / 4 : ℝ)) := by
    have := Real.rpow_nonneg (p.cP_pos hk.R3).le (-(1 / 4 : ℝ))
    positivity
  have hx2 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
  calc p.lam * |∫ w, φ (s.play w) * u w ∂(gam d) - ∫ q, Width.rdD p φ σ t s q.1 q.2 * u q.1 ∂(Width.nuN d ν₀)|
      ≤ p.lam * (6 * p.Dmax * p.cP ^ (-(1 / 4 : ℝ)) * (√2 * ‖x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left core hl0.le
    _ ≤ p.lam * (6 * p.Dmax * p.cP ^ (-(1 / 4 : ℝ)) * (((d : ℝ) + 1) * ‖x‖ ^ 2)) := by
        gcongr
    _ = ‖x‖ ^ 2 * (6 * p.lam * p.Dmax * (d + 1) * p.cP ^ (-(1 / 4 : ℝ))) := by ring
    _ ≤ ‖x‖ ^ 2 * Width.biasHRate p := mul_le_mul_of_nonneg_left hPb hx2

end BcoDim.Anchor
