/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Learner.PsiB
public import BcoDim.Field.Anchor.Spec.P1

@[expose] public section

/-!
# (psi-A) and (B-cond) under a field noise

`psiAN` and `bCondN` of `BcoDim/Anchor/Learner/PsiB.lean` for a noise law `κ`: both bounds pass through functions of
the exploration vector alone (the read `D_t` is truncated at `D_max`), whose law under `nuF d κ` is `N(0, I)`
(`NoiseLaw.lintegral_mix_fst`, `NoiseLaw.mix_prod_univ`). The proofs are those of the N3 file.
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Probability

namespace BcoDim.Anchor

variable {d : ℕ}

/-- **(psi-A)** of P1 under a noise law. -/
theorem psiAF : Width.PsiAF := by
  intro k hk d n hd hn hsz φ hc hφ σ hσ0 hσ1 κ t ht s hSA hstab v hv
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
  calc ∫⁻ q, ENNReal.ofReal (exp (|Width.linA p φ σ t s v q.1 q.2| / α)) ∂(Width.nuF d κ)
      ≤ ∫⁻ q, ENNReal.ofReal (exp (c₀ * ⟪q.1, x⟫ ^ 2 + a₀)) ∂(Width.nuF d κ) :=
        lintegral_mono fun q => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (hpt q))
    _ = ∫⁻ w, ENNReal.ofReal (exp (c₀ * ⟪w, x⟫ ^ 2 + a₀)) ∂(gam d) := by
        exact κ.lintegral_mix_fst (gam d) (F := fun w => ENNReal.ofReal (exp (c₀ * ⟪w, x⟫ ^ 2 + a₀)))
          (by fun_prop)
    _ = ENNReal.ofReal (∫ w, exp (c₀ * ⟪w, x⟫ ^ 2 + a₀) ∂(gam d)) :=
        (ofReal_integral_eq_lintegral_ofReal hI' (Filter.Eventually.of_forall fun w => (exp_pos _).le)).symm
    _ ≤ 2 := by
        rw [e, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
        apply ENNReal.ofReal_le_ofReal
        calc X * exp a₀ ≤ 1.2 * 1.29 := mul_le_mul hX1 hea (exp_pos _).le (by norm_num)
          _ ≤ 2 := by norm_num


/-- **(B-cond)**: off the events `‖W‖² > 4 d L_P` and `⟪x, W⟫² > 4 L_P ‖x‖²`, each of
probability at most `n⁻²/2`, the three terms of `B_t(v)` sum to at most `(2 + 3/16 + 1/2) η² D_max² d L_P`, for any law
of the noise of the round (the events are on `W`). -/
theorem bCondF : Width.BCondF := by
  intro k hk d n hd hn hsz φ _hc _hφ σ _hσ0 _hσ1 κ t ht s hSA _hstab v hv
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
  calc _ ≤ Width.nuF d κ
        (({w : Euc d | 4 * ((d : ℝ) * p.LP) < ‖w‖ ^ 2} ∪ {w | 4 * p.LP * ‖x‖ ^ 2 < ⟪x, w⟫ ^ 2}) ×ˢ
          (Set.univ : Set ℝ)) := measure_mono hsubq
    _ = gam d ({w : Euc d | 4 * ((d : ℝ) * p.LP) < ‖w‖ ^ 2} ∪ {w | 4 * p.LP * ‖x‖ ^ 2 < ⟪x, w⟫ ^ 2}) := by
        refine κ.mix_prod_univ (gam d) ?_
        exact (measurableSet_lt measurable_const (continuous_norm.measurable.pow_const 2)).union
          (measurableSet_lt measurable_const ((measurable_const.inner measurable_id).pow_const 2))
    _ = ENNReal.ofReal ((gam d).real ({w : Euc d | 4 * ((d : ℝ) * p.LP) < ‖w‖ ^ 2} ∪
          {w | 4 * p.LP * ‖x‖ ^ 2 < ⟪x, w⟫ ^ 2})) := (ofReal_measureReal (μ := gam d)).symm
    _ ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) := ENNReal.ofReal_le_ofReal (by linarith)

end BcoDim.Anchor
