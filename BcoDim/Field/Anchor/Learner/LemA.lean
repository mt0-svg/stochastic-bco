/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Learner.LemA
public import BcoDim.Field.Width.CSRound
public import BcoDim.Field.Anchor.Learner.PsiB

@[expose] public section

/-!
# The potential increment at a general comparator under a field noise

`Blk.integral_xiA_le` and `Blk.psi_xiA` of `BcoDim/Anchor/Learner/LemA.lean` for a round whose noise is read through a
noise law `κ` (`nuF d κ`, the noise given the played point centred and `1`-subgaussian): the mean
`E ξ ≤ -η (F - φ(v)) + 6η/n` (`Blk.integral_xiA_leF`) and the `ψ₁` scale `E exp(|ξ|/α_ξ) ≤ 2` (`Blk.psi_xiAF`). Both
proofs are those of the N3 file: the bounds of the linear part and of the trace part depend on the noise through its
first marginal `gam d` and through the field forms (bias-a), (bias-b) and `Ā` of `Field/Anchor/Spec/P1.lean` and
`Field/Width/CSRound.lean`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace ENNReal NNReal

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Probability

namespace BcoDim.Anchor

open BcoDim.Width

variable {d : ℕ}

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

/-- **(psi-A) at depth `2 M F_max`**, `M ≥ 1`: `E exp(|A_t(v)|/(6 M η D_max F_max^{1/2})) ≤ 2`. -/
theorem psiA_genF {M : ℝ} (hM : 1 ≤ M) (φ : Euc d → ℝ) (σ : ℝ) (κ : NoiseLaw (Euc d)) (t : ℕ)
    (s : LGState d) (v : Euc d) (hv : ‖s.S (s.mu - v)‖ ^ 2 ≤ 2 * M * (anchorPar k d n).Fmax) :
    ∫⁻ q, ENNReal.ofReal (exp (|linA (anchorPar k d n) φ σ t s v q.1 q.2| /
        (6 * M * (anchorPar k d n).eta * (anchorPar k d n).Dmax * √(anchorPar k d n).Fmax))) ∂(nuF d κ) ≤ 2 := by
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
  have hI' : Integrable (fun w => exp (c₀ * ⟪w, x⟫ ^ 2 + a₀)) (gam d) := by
    refine (hI.mul_const (exp a₀)).congr (Filter.Eventually.of_forall fun w => ?_)
    simp only [exp_add]
  have e : ∫ w, exp (c₀ * ⟪w, x⟫ ^ 2 + a₀) ∂(gam d) = X * exp a₀ := by
    simp only [exp_add]
    rw [integral_mul_const, hJ]
  calc ∫⁻ q, ENNReal.ofReal (exp (|linA p φ σ t s v q.1 q.2| / α)) ∂(nuF d κ)
      ≤ ∫⁻ q, ENNReal.ofReal (exp (c₀ * ⟪q.1, x⟫ ^ 2 + a₀)) ∂(nuF d κ) :=
        lintegral_mono fun q => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (hpt q))
    _ = ∫⁻ w, ENNReal.ofReal (exp (c₀ * ⟪w, x⟫ ^ 2 + a₀)) ∂(gam d) :=
        κ.lintegral_mix_fst (gam d) (F := fun w => ENNReal.ofReal (exp (c₀ * ⟪w, x⟫ ^ 2 + a₀))) (by fun_prop)
    _ = ENNReal.ofReal (∫ w, exp (c₀ * ⟪w, x⟫ ^ 2 + a₀) ∂(gam d)) :=
        (ofReal_integral_eq_lintegral_ofReal hI' (Filter.Eventually.of_forall fun w => (exp_pos _).le)).symm
    _ ≤ 2 := by
        rw [e, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
        apply ENNReal.ofReal_le_ofReal
        calc X * exp a₀ ≤ 1.2 * 1.29 := mul_le_mul hX1 hea (exp_pos _).le (by norm_num)
          _ ≤ 2 := by norm_num

omit hb in
/-- The `ψ₁` scale of the trace part: `E exp(|2η D(‖W‖² - d)|/(16 η D_max d)) ≤ 2`. -/
theorem psi_traceF (p : LGPar d) (hD : 0 < p.Dmax) (he : 0 < p.eta) (hd : 1 ≤ d) (φ : Euc d → ℝ) (σ : ℝ)
    (κ : NoiseLaw (Euc d))
    (t : ℕ) (s : LGState d) :
    ∫⁻ q, ENNReal.ofReal (exp (|2 * p.eta * rdD p φ σ t s q.1 q.2 * (‖q.1‖ ^ 2 - d)| /
      (16 * p.eta * p.Dmax * d))) ∂(nuF d κ) ≤ 2 := by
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
  calc _ ≤ ∫⁻ q, ENNReal.ofReal (exp (1 / 8) * exp (c * ‖q.1‖ ^ 2)) ∂(nuF d κ) := lintegral_mono hpt
    _ = ∫⁻ w, ENNReal.ofReal (exp (1 / 8) * exp (c * ‖w‖ ^ 2)) ∂(gam d) := κ.lintegral_mix_fst (gam d) hmeas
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
theorem psi_xiAF {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (κ : NoiseLaw (Euc d)) (t : ℕ) (s : LGState d)
    (v : Euc d) (hv : ‖s.S (s.mu - v)‖ ^ 2 ≤ 2 * (1 + 9.9) * (anchorPar k d n).Fmax) :
    ∫⁻ q, ENNReal.ofReal (exp (|xiA (anchorPar k d n) φ σ t s v q.1 q.2| / alX (anchorPar k d n))) ∂(nuF d κ) ≤ 2 := by
  have h1 := psiA_genF hb (M := 1 + 9.9) (by norm_num) φ σ κ t s v hv
  have h2 := psi_traceF (anchorPar k d n) hb.Dmax_pos hb.eta_pos hb.one_le_d φ σ κ t s
  have he := hb.eta_pos
  have hD := hb.Dmax_pos
  have hF := hb.Fmax_pos
  have hd := hb.d_pos
  have h2' : ∫⁻ q, ENNReal.ofReal (exp (|-(2 * (anchorPar k d n).eta * rdD (anchorPar k d n) φ σ t s q.1 q.2 *
      (‖q.1‖ ^ 2 - d))| / (16 * (anchorPar k d n).eta * (anchorPar k d n).Dmax * d))) ∂(nuF d κ) ≤ 2 := by
    simpa only [abs_neg] using h2
  have h := lintegral_exp_abs_add_le (measurable_linA_q (anchorPar k d n) hφ σ t s v)
    (by positivity) (by positivity) h1 h2'
  simpa only [xiA, alX, ← sub_eq_add_neg] using h

/-! ## The mean of `ξ` -/


omit hb in
theorem integrable_traceF (p : LGPar d) (hD : 0 ≤ p.Dmax) (hl : 0 < p.lam) {φ : Euc d → ℝ} (hφ : Continuous φ)
    (σ : ℝ) (κ : NoiseLaw (Euc d)) (t : ℕ) {s : LGState d} (hSA : ∀ x, s.S (s.A x) = x) :
    Integrable (fun q : Euc d × ℝ => 2 * p.eta * rdD p φ σ t s q.1 q.2 * (‖q.1‖ ^ 2 - d)) (nuF d κ) ∧
    ∫ q, 2 * p.eta * rdD p φ σ t s q.1 q.2 * (‖q.1‖ ^ 2 - d) ∂(nuF d κ) =
      2 * p.eta / p.lam * ∑ i : Fin d,
        ⟪s.A (EuclideanSpace.single i 1), meanHF p φ σ κ t s (s.A (EuclideanSpace.single i 1))⟫ := by
  have hH := Width.integrable_rdHF p hD hl.le hφ σ κ t s
  have hi : ∀ i : Fin d, Integrable (fun q : Euc d × ℝ => ⟪s.A (EuclideanSpace.single i 1),
      rdH p φ σ t s q.1 q.2 (s.A (EuclideanSpace.single i 1))⟫) (nuF d κ) := fun i =>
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
  exact sum_congr rfl fun i _ => Width.integral_inner_rdHF p hD hl.le hφ σ κ t s _

/-- **The mean of `ξ`** on a stable cloud of round `t ≥ 1` holding `v` at depth `2 (1 + 9.9) F_max`:
`E ξ_t(v) ≤ -η (F - φ(v)) + 6η/n`. -/
theorem integral_xiA_leF (hBA : BiasAF) (hBB : BiasBF) (hFY : FocusY) (hCF : CloudFacts) {φ : Euc d → ℝ}
    (hφc : ConvexOn ℝ Set.univ φ) (hφL : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (κ : NoiseLaw (Euc d)) {t : ℕ}
    (ht : 1 ≤ t) {s : LGState d} (hSA : ∀ x, s.S (s.A x) = x) (hAB : (anchorPar k d n).StabAB s)
    (hC : (anchorPar k d n).StabC φ s) {v : Euc d}
    (hv : ‖s.S (s.mu - v)‖ ^ 2 ≤ 2 * (1 + 9.9) * (anchorPar k d n).Fmax) :
    ∫ q, xiA (anchorPar k d n) φ σ t s v q.1 q.2 ∂(nuF d κ) ≤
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
  have hA : |⟪s.mu - v, biasGF p φ σ κ t s⟫| ≤ p.lam / n := by
    have h1 := hBA k hb.valid d n hb.one_le_d hb.two_le_n hb.size φ hφc hφL σ hσ0 hσ1 κ t ht s hSA hAB hC (s.mu - v)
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
  have hB : |⟪s.mu - v, biasHF p φ σ κ t s (s.mu - v)⟫| ≤ 10.9 * p.lam / n := by
    have h1 := hBB k hb.valid d n hb.one_le_d hb.two_le_n hb.size φ hφc hφL σ hσ0 hσ1 κ t ht s hSA hAB hC (s.mu - v)
    refine h1.trans ?_
    calc ‖x‖ ^ 2 * biasHRate p ≤ (2 * (1 + 9.9) * p.Fmax) * (p.lam / (2 * n * p.Fmax)) :=
          mul_le_mul hv hrate hrate0 (by positivity)
      _ = 10.9 * p.lam / n := by field_simp; ring
  -- the linear part
  have hlin := linAbar_leF p σ κ t s hD.le hl.le he.le hkap hφ v hfocus hA hB
  -- the curvature is nonnegative
  have hcurv : 0 ≤ ⟪s.mu - v, cloudHess φ s (s.mu - v)⟫ := (hCF d φ hφc hφL s hSA).1 (s.mu - v)
  -- the trace part
  obtain ⟨hTi, hTe⟩ := integrable_traceF p hD.le hl hφ σ κ t hSA
  have hmH : ∀ i : Fin d, ⟪s.A (EuclideanSpace.single i 1), meanHF p φ σ κ t s (s.A (EuclideanSpace.single i 1))⟫ =
      p.lam * ⟪(EuclideanSpace.single i 1 : Euc d), cloudM φ s (EuclideanSpace.single i 1)⟫ -
        ⟪s.A (EuclideanSpace.single i 1), biasHF p φ σ κ t s (s.A (EuclideanSpace.single i 1))⟫ := by
    intro i
    have e1 : meanHF p φ σ κ t s = p.lam • cloudHess φ s - biasHF p φ σ κ t s := by rw [biasHF]; abel
    rw [e1, sub_apply, smul_apply, inner_sub_right, real_inner_smul_right,
      inner_cloudM_eq hφL s hSA]
  have hbias : ∀ i : Fin d,
      ⟪s.A (EuclideanSpace.single i 1), biasHF p φ σ κ t s (s.A (EuclideanSpace.single i 1))⟫ ≤ p.lam / (d * n) := by
    intro i
    have h1 := hBB k hb.valid d n hb.one_le_d hb.two_le_n hb.size φ hφc hφL σ hσ0 hσ1 κ t ht s hSA hAB hC
      (s.A (EuclideanSpace.single i 1))
    rw [hSA, show ‖(EuclideanSpace.single i (1 : ℝ) : Euc d)‖ = 1 by simp, one_pow, one_mul] at h1
    exact (le_abs_self _).trans (h1.trans hrate2)
  have htr : 2 * p.eta * trL (cloudM φ s) - 2 * p.eta / n ≤
      ∫ q, 2 * p.eta * rdD p φ σ t s q.1 q.2 * (‖q.1‖ ^ 2 - d) ∂(nuF d κ) := by
    rw [hTe, sum_congr rfl fun i _ => hmH i, sum_sub_distrib, ← mul_sum]
    have hs : ∑ i : Fin d, ⟪s.A (EuclideanSpace.single i 1), biasHF p φ σ κ t s (s.A (EuclideanSpace.single i 1))⟫ ≤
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
  have hLi := integrable_linAF p σ κ t s hD.le hl.le hφ v
  have hxi : ∫ q, xiA p φ σ t s v q.1 q.2 ∂(nuF d κ) = linAbarF p φ σ κ t s v -
      ∫ q, 2 * p.eta * rdD p φ σ t s q.1 q.2 * (‖q.1‖ ^ 2 - d) ∂(nuF d κ) := by
    rw [linAbarF, ← integral_sub hLi hTi]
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
