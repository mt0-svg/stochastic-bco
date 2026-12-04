/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Learner.Surrogate

@[expose] public section

/-!
# The Hessian lemma at a point, and the focus inequality of a cloud

The Hessian lemma of Lattimore and György (arXiv 2302.05371) at a point `v` in place of the
minimiser, in the split form of `BcoDim.Vendor.AdversarialBco.Poly.SIF.surr_sc`:
`s''(x)(u, u) ≤ 2 s''(y)(u, u) + K κ ‖u‖ ‖S u‖ P(log 2 - ‖c‖²/2 < ⟪c, g⟫)` with `κ = λ/((1 - λ)(1/2)^{1/2})` and
`c = κ S(x - y)`. Off the tail set `{T < ‖g'‖²}` of the surrogate's variable and for `κ² |v - μ|²_P ≤ q`, the
shift `c` has `‖c‖² ≤ q`, and the probability is at most `tailQ q = exp(-(log 2 - q/2)²/(2q))/2`
(`shift_tail_le`); on the tail set it is at most `1`, and the tail set carries at most
`8 · 2^{d/2} e^{-T/8}` of `E ‖g'‖²` (`BcoDim.Vendor.AdversarialBco.Poly.SIF.norm_sq_tail_integral`).

With Taylor's formula at `Z = μ + β A g'` towards `v` and items (b), (c), (d), (g) of the surrogate lemma (`Learner/Surrogate.lean`)
this gives the focus inequality `focus_core`: for `e` convex and `K`-Lipschitz, `‖x‖ ≤ σ ‖S x‖`,
`κ² β² T ≤ q`, `κ² |μ - v|²_P ≤ q`, `0 < q ≤ log 2`,
`E[e(μ + A h) ⟪h, S(μ - v)⟫] ≥ F - e(v) + (λ/8) |μ - v|²_{H̄} - (2 - λ) tr M - K κ σ (τ_q (ρ² + β² d) + E_T (ρ²/T + β²))`,
`ρ = |μ - v|_P`, `E_T = 8 · 2^{d/2} e^{-T/8}`. This is the chain of the potential bound of Lattimore and György without the reads,
and the focus lemma (`FocusY`) before the parameter block.

At `q = (log 2)²/L_P` the error is of order `c_P^{-1/2}` (`tailQ q ≤ (2 c_P)^{-1/2}`), where item (f) of the
surrogate lemma of Lattimore and György states `c_P^{-1}`; that item does not hold as printed.
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace NNReal

open BcoDim.Lib.Bandit

namespace BcoDim.Anchor

open BcoDim.Vendor.AdversarialBco.Poly BcoDim.Vendor.AdversarialBco.Poly.SIF

variable {d : ℕ}

/-! ## The constants of the split comparison -/

/-- `κ = λ/((1 - λ)(1/2)^{1/2})`, the constant of `surr_sc`. -/
noncomputable def kapS (lam : ℝ) : ℝ := lam / ((1 - lam) * √(1 / 2))

theorem kapS_nonneg {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) : 0 ≤ kapS lam := by
  unfold kapS
  have : 0 < 1 - lam := by linarith
  positivity

/-- The tail level at focus `q`: `exp(-(log 2 - q/2)²/(2q))/2`. -/
noncomputable def tailQ (q : ℝ) : ℝ := exp (-((log 2 - q / 2) ^ 2 / (2 * q))) / 2

theorem tailQ_nonneg (q : ℝ) : 0 ≤ tailQ q := by unfold tailQ; positivity

/-- The tail set `{T < ‖g‖²}` of the surrogate's variable. -/
def tailSet (T : ℝ) : Set (Euc d) := {g | T < ‖g‖ ^ 2}

theorem measurableSet_tailSet (T : ℝ) : MeasurableSet (tailSet (d := d) T) :=
  measurableSet_lt measurable_const (continuous_norm.pow 2).measurable

/-- The shift's probability at focus `q`: `‖c‖² ≤ q ≤ log 2` gives
`P(log 2 - ‖c‖²/2 < ⟪c, g⟫) ≤ tailQ q`. -/
theorem shift_tail_le (c : Euc d) {q : ℝ} (hq0 : 0 < q) (hq : q ≤ log 2) (hc : ‖c‖ ^ 2 ≤ q) :
    (gam d).real {g | log 2 - ‖c‖ ^ 2 / 2 < ⟪c, g⟫} ≤ tailQ q := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  by_cases hc0 : c = 0
  · subst hc0
    have hempty : {g : Euc d | log 2 - ‖(0 : Euc d)‖ ^ 2 / 2 < ⟪(0 : Euc d), g⟫} = ∅ := by
      ext g
      simp only [norm_zero, inner_zero_left, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      norm_num [hl2.le]
    rw [hempty, measureReal_empty]
    exact tailQ_nonneg q
  · have hx : 0 < ‖c‖ ^ 2 := by have := norm_pos_iff.2 hc0; positivity
    have hb : 0 ≤ log 2 - ‖c‖ ^ 2 / 2 := by linarith
    refine (inner_tail c _ hb).trans ?_
    unfold tailQ
    refine div_le_div_of_nonneg_right (exp_le_exp.2 (neg_le_neg ?_)) (by norm_num)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : 0 ≤ log 2 ^ 2 - q * ‖c‖ ^ 2 / 4 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hc) h4]

theorem norm_seg_le {a b : Euc d} {M : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖(1 - t) • a + t • b‖ ≤ M := by
  have h1 : 0 ≤ 1 - t := by linarith [ht.2]
  calc ‖(1 - t) • a + t • b‖ ≤ ‖(1 - t) • a‖ + ‖t • b‖ := norm_add_le _ _
    _ = (1 - t) * ‖a‖ + t * ‖b‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg ht.1]
    _ ≤ (1 - t) * M + t * M := add_le_add (mul_le_mul_of_nonneg_left ha h1) (mul_le_mul_of_nonneg_left hb ht.1)
    _ = M := by ring

/-! ## The Hessian lemma, pointwise -/

variable {e : Euc d → ℝ} {K : ℝ≥0} {A S : L d} {lam : ℝ}

/-- The probability of the shift is at most `tailQ q` off the tail set and `1` on it. -/
theorem shift_prob_le {q T : ℝ} (hq0 : 0 < q) (hq : q ≤ log 2) (c g' : Euc d)
    (hc : ‖g'‖ ^ 2 ≤ T → ‖c‖ ^ 2 ≤ q) :
    (gam d).real {g | log 2 - ‖c‖ ^ 2 / 2 < ⟪c, g⟫} ≤ tailQ q + (tailSet T).indicator 1 g' := by
  by_cases hB : g' ∈ tailSet T
  · rw [Set.indicator_of_mem hB, Pi.one_apply]
    have := tailQ_nonneg q
    have : (gam d).real {g | log 2 - ‖c‖ ^ 2 / 2 < ⟪c, g⟫} ≤ 1 := measureReal_le_one
    linarith
  · rw [Set.indicator_of_notMem hB, add_zero]
    exact shift_tail_le c hq0 hq (hc (not_lt.1 hB))

/-- Item (b) of the Hessian lemma, pointwise: `s''(μ + β A g')(w, w) ≤ 2 s''(μ)(w, w) + K κ ‖w‖ ‖S w‖ (τ_q + 1_{tail}(g'))`. -/
theorem hess2_b_pt (he : LipschitzWith K e) (hc : ConvexOn ℝ Set.univ e) (μ : Euc d)
    (hAS : ∀ x, A (S x) = x) (hSA : ∀ x, S (A x) = x) (h0 : 0 < lam) (h1 : lam < 1) {q T : ℝ}
    (hq0 : 0 < q) (hq : q ≤ log 2) (hT : kapS lam ^ 2 * betaS lam ^ 2 * T ≤ q) (w g' : Euc d) :
    fderiv ℝ (fderiv ℝ (df2Surr e μ A lam)) (μ + betaS lam • A g') w w ≤
      2 * fderiv ℝ (fderiv ℝ (df2Surr e μ A lam)) μ w w +
        K * kapS lam * (‖w‖ * ‖S w‖) * (tailQ q + (tailSet T).indicator 1 g') := by
  have hsc := surr_sc e K he hc μ A S hAS lam h0 h1 (μ + betaS lam • A g') μ w
  have hxy : S (μ + betaS lam • A g' - μ) = betaS lam • g' := by
    rw [add_sub_cancel_left, map_smul, hSA]
  have hk : lam / ((1 - lam) * √(1 / 2)) = kapS lam := rfl
  have hconst : lam * K * (‖w‖ * ‖S w‖) / ((1 - lam) * √(1 / 2)) = K * kapS lam * (‖w‖ * ‖S w‖) := by
    unfold kapS; ring
  rw [hxy, hk, smul_smul, hconst] at hsc
  have hprob := shift_prob_le (T := T) hq0 hq ((kapS lam * betaS lam) • g') g' (fun hB => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow]
    calc kapS lam ^ 2 * betaS lam ^ 2 * ‖g'‖ ^ 2 ≤ kapS lam ^ 2 * betaS lam ^ 2 * T := by gcongr
      _ ≤ q := hT)
  have hc0 : 0 ≤ K * kapS lam * (‖w‖ * ‖S w‖) := by
    have := kapS_nonneg h0 h1; positivity
  exact hsc.trans (add_le_add_right (mul_le_mul_of_nonneg_left hprob hc0) _)

/-- Item (a) of the Hessian lemma, pointwise along the segment from `Z = μ + β A g'` to `v`: with `u = v - Z`,
`s''(μ)(u, u) ≤ 2 s''(Z + t u)(u, u) + K κ ‖u‖ ‖S u‖ (τ_q + 1_{tail}(g'))`. -/
theorem hess2_a_pt (he : LipschitzWith K e) (hc : ConvexOn ℝ Set.univ e) (μ : Euc d)
    (hAS : ∀ x, A (S x) = x) (hSA : ∀ x, S (A x) = x) (h0 : 0 < lam) (h1 : lam < 1) {q T : ℝ}
    (hq0 : 0 < q) (hq : q ≤ log 2) (hT : kapS lam ^ 2 * betaS lam ^ 2 * T ≤ q) (v : Euc d)
    (hρ : kapS lam ^ 2 * ‖S (μ - v)‖ ^ 2 ≤ q) (g' : Euc d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    fderiv ℝ (fderiv ℝ (df2Surr e μ A lam)) μ (v - (μ + betaS lam • A g')) (v - (μ + betaS lam • A g')) ≤
      2 * fderiv ℝ (fderiv ℝ (df2Surr e μ A lam)) (μ + betaS lam • A g' + t • (v - (μ + betaS lam • A g')))
          (v - (μ + betaS lam • A g')) (v - (μ + betaS lam • A g')) +
        K * kapS lam * (‖v - (μ + betaS lam • A g')‖ * ‖S (v - (μ + betaS lam • A g'))‖) *
          (tailQ q + (tailSet T).indicator 1 g') := by
  set Z := μ + betaS lam • A g' with hZ
  set u := v - Z with hu
  have hsc := surr_sc e K he hc μ A S hAS lam h0 h1 μ (Z + t • u) u
  have hk : lam / ((1 - lam) * √(1 / 2)) = kapS lam := rfl
  have hconst : lam * K * (‖u‖ * ‖S u‖) / ((1 - lam) * √(1 / 2)) = K * kapS lam * (‖u‖ * ‖S u‖) := by
    unfold kapS; ring
  rw [hk, hconst] at hsc
  have hxy : S (μ - (Z + t • u)) = (1 - t) • (-(betaS lam • g')) + t • S (μ - v) := by
    simp only [hZ, hu, map_sub, map_add, map_smul, hSA]
    module
  have hb0 := betaS_nonneg lam
  set M := max (betaS lam * ‖g'‖) ‖S (μ - v)‖ with hM
  have hM1 : ‖-(betaS lam • g')‖ ≤ M := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hb0]; exact le_max_left _ _
  have hM2 : ‖S (μ - v)‖ ≤ M := le_max_right _ _
  have hseg := norm_seg_le hM1 hM2 ht
  rw [← hxy] at hseg
  have hprob := shift_prob_le (T := T) hq0 hq (kapS lam • S (μ - (Z + t • u))) g' (fun hB => by
    have hk0 := kapS_nonneg h0 h1
    have hM0 : 0 ≤ M := (norm_nonneg _).trans hM2
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    calc kapS lam ^ 2 * ‖S (μ - (Z + t • u))‖ ^ 2 ≤ kapS lam ^ 2 * M ^ 2 := by gcongr
      _ ≤ q := by
          rcases max_cases (betaS lam * ‖g'‖) ‖S (μ - v)‖ with h | h
          · rw [hM, h.1, mul_pow, ← mul_assoc]
            calc kapS lam ^ 2 * betaS lam ^ 2 * ‖g'‖ ^ 2 ≤ kapS lam ^ 2 * betaS lam ^ 2 * T := by gcongr
              _ ≤ q := hT
          · rw [hM, h.1]; exact hρ)
  have hc0 : 0 ≤ K * kapS lam * (‖u‖ * ‖S u‖) := by
    have := kapS_nonneg h0 h1; positivity
  exact hsc.trans (add_le_add_right (mul_le_mul_of_nonneg_left hprob hc0) _)

/-! ## The error of the focus inequality, as a function of the surrogate's variable -/

/-- `Err(g') = (2ρ² + 2β²‖g'‖²) τ + (2ρ²/T + 2β²) 1_{tail}(g') ‖g'‖²`. -/
noncomputable def errE (ρ2 β τ T : ℝ) (g' : Euc d) : ℝ :=
  (2 * ρ2 + 2 * β ^ 2 * ‖g'‖ ^ 2) * τ + (2 * ρ2 / T + 2 * β ^ 2) * (tailSet T).indicator (fun g => ‖g‖ ^ 2) g'

theorem integrable_errE (ρ2 β τ T : ℝ) : Integrable (errE (d := d) ρ2 β τ T) (gam d) := by
  have iN : Integrable (fun g' : Euc d => ‖g'‖ ^ 2) (gam d) := integrable_norm_pow_gam 2
  have iI : Integrable ((tailSet T).indicator (fun g : Euc d => ‖g‖ ^ 2)) (gam d) :=
    iN.indicator (measurableSet_tailSet T)
  exact (((integrable_const _).add (iN.const_mul _)).mul_const _).add (iI.const_mul _)

theorem integral_errE_le {ρ2 β τ T : ℝ} (hc : 0 ≤ 2 * ρ2 / T + 2 * β ^ 2) :
    ∫ g', errE (d := d) ρ2 β τ T g' ∂(gam d) ≤
      (2 * ρ2 + 2 * β ^ 2 * d) * τ + (2 * ρ2 / T + 2 * β ^ 2) * (8 * √2 ^ d * exp (-(T / 8))) := by
  have iN : Integrable (fun g' : Euc d => ‖g'‖ ^ 2) (gam d) := integrable_norm_pow_gam 2
  have iI : Integrable ((tailSet T).indicator (fun g : Euc d => ‖g‖ ^ 2)) (gam d) :=
    iN.indicator (measurableSet_tailSet T)
  have i1 : Integrable (fun g' : Euc d => (2 * ρ2 + 2 * β ^ 2 * ‖g'‖ ^ 2) * τ) (gam d) :=
    ((integrable_const _).add (iN.const_mul _)).mul_const _
  have i2 : Integrable (fun g' : Euc d => (2 * ρ2 / T + 2 * β ^ 2) * (tailSet T).indicator (fun g => ‖g‖ ^ 2) g')
      (gam d) := iI.const_mul _
  unfold errE
  rw [integral_add i1 i2, integral_mul_const, integral_add (integrable_const _) (iN.const_mul _), integral_const,
    integral_const_mul, integral_norm_sq_gam, integral_const_mul]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  have ht : ∫ g', (tailSet T).indicator (fun g : Euc d => ‖g‖ ^ 2) g' ∂(gam d) ≤ 8 * √2 ^ d * exp (-(T / 8)) :=
    norm_sq_tail_integral T
  linarith [mul_le_mul_of_nonneg_left ht hc]

/-- The linear part `g' ↦ H(w, A g') + H(A g', w)` of the expansion of `H(w + β A g', w + β A g')`. -/
noncomputable def hessLin (H : Euc d →L[ℝ] Euc d →L[ℝ] ℝ) (A : L d) (w : Euc d) : Euc d →L[ℝ] ℝ :=
  (H w).comp A + (ContinuousLinearMap.apply ℝ ℝ w).comp (H.comp A)

theorem hessLin_apply (H : Euc d →L[ℝ] Euc d →L[ℝ] ℝ) (A : L d) (w g : Euc d) :
    hessLin H A w g = H w (A g) + H (A g) w := rfl

/-! ## The focus inequality -/

/-- Taylor's formula at `Z = μ + β A g'` towards `v` with item (a) of the Hessian lemma, pointwise in `g'`. -/
theorem focus_pt (he : LipschitzWith K e) (hc : ConvexOn ℝ Set.univ e) (μ : Euc d)
    (hAS : ∀ x, A (S x) = x) (hSA : ∀ x, S (A x) = x) (h0 : 0 < lam) (h1 : lam < 1) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ : ∀ x, ‖x‖ ≤ σ * ‖S x‖) {q T : ℝ} (hq0 : 0 < q) (hq : q ≤ log 2) (hT0 : 0 < T)
    (hT : kapS lam ^ 2 * betaS lam ^ 2 * T ≤ q) (v : Euc d) (hρ : kapS lam ^ 2 * ‖S (μ - v)‖ ^ 2 ≤ q)
    (g' : Euc d) :
    df2Surr e μ A lam (μ + betaS lam • A g') +
        betaS lam / 4 * hessLin (fderiv ℝ (fderiv ℝ (df2Surr e μ A lam)) μ) A (μ - v) g' +
        (fderiv ℝ (fderiv ℝ (df2Surr e μ A lam)) μ (μ - v) (μ - v) / 4 - df2Surr e μ A lam v) -
        K * kapS lam * σ / 4 * errE (‖S (μ - v)‖ ^ 2) (betaS lam) (tailQ q) T g' ≤
      fderiv ℝ (df2Surr e μ A lam) (μ + betaS lam • A g') (betaS lam • A g') +
        fderiv ℝ (df2Surr e μ A lam) (μ + betaS lam • A g') (μ - v) := by
  have hs2 : ContDiff ℝ 2 (df2Surr e μ A lam) := surr_contDiff e K he μ A S hAS hSA lam h0 h1
  have hsc : ConvexOn ℝ Set.univ (df2Surr e μ A lam) := surr_convex e K he hc μ A lam h0
  have hb0 := betaS_nonneg lam
  set Z := μ + betaS lam • A g' with hZ
  set u := v - Z with hu
  set w := μ - v with hw
  set H := fderiv ℝ (fderiv ℝ (df2Surr e μ A lam)) μ with hH
  set ind := (tailSet T).indicator (1 : Euc d → ℝ) g' with hind
  have hm : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      H u u / 2 - K * kapS lam * (‖u‖ * ‖S u‖) * (tailQ q + ind) / 2 ≤
        fderiv ℝ (fderiv ℝ (df2Surr e μ A lam)) (Z + t • u) u u := by
    intro t ht
    have := hess2_a_pt he hc μ hAS hSA h0 h1 hq0 hq hT v hρ g' ht
    linarith
  have htay := taylor_lower (df2Surr e μ A lam) hs2 Z u _ hm
  rw [show Z + u = v by rw [hu]; abel] at htay
  have hu' : u = -(w + betaS lam • A g') := by rw [hu, hZ, hw]; abel
  have hlin : fderiv ℝ (df2Surr e μ A lam) Z (betaS lam • A g') + fderiv ℝ (df2Surr e μ A lam) Z w =
      -(fderiv ℝ (df2Surr e μ A lam) Z u) := by
    rw [← map_add, hu', map_neg, neg_neg, add_comm]
  have hHu : H w w + betaS lam * hessLin H A w g' ≤ H u u := by
    have hnn := hess_nonneg (df2Surr e μ A lam) hs2 hsc μ (A g')
    rw [hu', hessLin_apply]
    simp only [map_neg, map_add, map_smul, neg_apply, add_apply, smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg hb0 hb0) hnn]
  have herr : ‖u‖ * ‖S u‖ * (tailQ q + ind) ≤ σ * errE (‖S w‖ ^ 2) (betaS lam) (tailQ q) T g' := by
    have hSu : S u = -(S w + betaS lam • g') := by rw [hu', map_neg, map_add, map_smul, hSA]
    have hSu2 : ‖S u‖ ^ 2 ≤ 2 * ‖S w‖ ^ 2 + 2 * betaS lam ^ 2 * ‖g'‖ ^ 2 := by
      rw [hSu, norm_neg]
      have h := norm_add_le (S w) (betaS lam • g')
      rw [norm_smul, Real.norm_of_nonneg hb0] at h
      have h0' := norm_nonneg (S w + betaS lam • g')
      nlinarith [sq_nonneg (‖S w‖ - betaS lam * ‖g'‖), norm_nonneg (S w), norm_nonneg g']
    have huu : ‖u‖ * ‖S u‖ ≤ σ * ‖S u‖ ^ 2 := by
      have := hσ u
      nlinarith [norm_nonneg (S u)]
    have hτ := tailQ_nonneg q
    have hQ : σ * ‖S u‖ ^ 2 ≤ σ * (2 * ‖S w‖ ^ 2 + 2 * betaS lam ^ 2 * ‖g'‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hSu2 hσ0
    unfold errE
    by_cases hB : g' ∈ tailSet T
    · have hB' : T < ‖g'‖ ^ 2 := hB
      rw [hind, Set.indicator_of_mem hB, Set.indicator_of_mem hB, Pi.one_apply]
      have hk : 2 * ‖S w‖ ^ 2 ≤ 2 * ‖S w‖ ^ 2 / T * ‖g'‖ ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hT0]
        nlinarith [sq_nonneg ‖S w‖]
      have h1' : ‖u‖ * ‖S u‖ * (tailQ q + 1) ≤ σ * ‖S u‖ ^ 2 * (tailQ q + 1) :=
        mul_le_mul_of_nonneg_right huu (by linarith)
      have h2' : σ * ‖S u‖ ^ 2 * (tailQ q + 1) ≤
          σ * (2 * ‖S w‖ ^ 2 + 2 * betaS lam ^ 2 * ‖g'‖ ^ 2) * (tailQ q + 1) :=
        mul_le_mul_of_nonneg_right hQ (by linarith)
      have h3' : σ * (2 * ‖S w‖ ^ 2) ≤ σ * (2 * ‖S w‖ ^ 2 / T * ‖g'‖ ^ 2) := mul_le_mul_of_nonneg_left hk hσ0
      nlinarith
    · rw [hind, Set.indicator_of_notMem hB, Set.indicator_of_notMem hB, add_zero, mul_zero, add_zero]
      calc ‖u‖ * ‖S u‖ * tailQ q ≤ σ * ‖S u‖ ^ 2 * tailQ q := mul_le_mul_of_nonneg_right huu hτ
        _ ≤ σ * (2 * ‖S w‖ ^ 2 + 2 * betaS lam ^ 2 * ‖g'‖ ^ 2) * tailQ q := mul_le_mul_of_nonneg_right hQ hτ
        _ = σ * ((2 * ‖S w‖ ^ 2 + 2 * betaS lam ^ 2 * ‖g'‖ ^ 2) * tailQ q) := by ring
  have hK0 : 0 ≤ (K : ℝ) * kapS lam := mul_nonneg K.2 (kapS_nonneg h0 h1)
  have h3 := mul_le_mul_of_nonneg_left herr hK0
  rw [hlin]
  linarith

/-- Item (b) of the Hessian lemma integrated over `g'`, with item (d) of the surrogate lemma:
`s''(μ)(w, w) ≥ (λ/2) |w|²_{H̄} - (K κ ‖w‖ ‖S w‖/2)(τ_q + E_T/T)`. -/
theorem hess_w_lower (he : LipschitzWith K e) (hc : ConvexOn ℝ Set.univ e) (μ : Euc d)
    (hAS : ∀ x, A (S x) = x) (hSA : ∀ x, S (A x) = x) (h0 : 0 < lam) (h1 : lam < 1) {q T : ℝ}
    (hq0 : 0 < q) (hq : q ≤ log 2) (hT0 : 0 < T) (hT : kapS lam ^ 2 * betaS lam ^ 2 * T ≤ q) (w : Euc d) :
    lam / 2 * ∫ h, e (μ + A h) * (⟪h, S w⟫ * ⟪h, S w⟫ - ⟪S w, S w⟫) ∂(gam d) -
        K * kapS lam * (‖w‖ * ‖S w‖) * (tailQ q + 8 * √2 ^ d * exp (-(T / 8)) / T) / 2 ≤
      fderiv ℝ (fderiv ℝ (df2Surr e μ A lam)) μ w w := by
  have hs2 : ContDiff ℝ 2 (df2Surr e μ A lam) := surr_contDiff e K he μ A S hAS hSA lam h0 h1
  have h2 : Continuous (fderiv ℝ (fderiv ℝ (df2Surr e μ A lam))) :=
    (hs2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hZc : Continuous fun g' : Euc d => μ + betaS lam • A g' :=
    by fun_prop
  have iL : Integrable (fun g' => fderiv ℝ (fderiv ℝ (df2Surr e μ A lam)) (μ + betaS lam • A g') w w)
      (gam d) := by
    refine Integrable.mono' (integrable_const (lam * K / (1 - lam) * (‖w‖ * ‖S w‖)))
      (((h2.comp hZc).clm_apply continuous_const).clm_apply continuous_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g' => ?_)
    rw [Real.norm_eq_abs]
    exact surr_hess_bound e K he hc μ A S hAS hSA lam h0 h1 _ w w
  have iI1 : Integrable ((tailSet T).indicator (1 : Euc d → ℝ)) (gam d) :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_tailSet T)
  have iC : Integrable (fun g' : Euc d => tailQ q + (tailSet T).indicator 1 g') (gam d) :=
    (integrable_const _).add iI1
  have iR : Integrable (fun g' : Euc d => 2 * fderiv ℝ (fderiv ℝ (df2Surr e μ A lam)) μ w w +
      K * kapS lam * (‖w‖ * ‖S w‖) * (tailQ q + (tailSet T).indicator 1 g')) (gam d) :=
    (integrable_const _).add (iC.const_mul _)
  have hmono := integral_mono iL iR (fun g' => hess2_b_pt he hc μ hAS hSA h0 h1 hq0 hq hT w g')
  rw [surr_hess_mean he μ hAS hSA h0 h1 w w, integral_add (integrable_const _) (iC.const_mul _),
    integral_const, integral_const_mul, integral_add (integrable_const _) iI1, integral_const,
    integral_indicator_one (measurableSet_tailSet T)] at hmono
  simp only [probReal_univ, smul_eq_mul, one_mul] at hmono
  have hB : (gam d).real (tailSet T) ≤ 8 * √2 ^ d * exp (-(T / 8)) / T := by
    have iN : Integrable (fun g' : Euc d => ‖g'‖ ^ 2) (gam d) := integrable_norm_pow_gam 2
    have iI : Integrable ((tailSet T).indicator (fun g : Euc d => ‖g‖ ^ 2)) (gam d) :=
      iN.indicator (measurableSet_tailSet T)
    have hpt : (tailSet T).indicator (1 : Euc d → ℝ) ≤
        fun g => (tailSet T).indicator (fun g : Euc d => ‖g‖ ^ 2) g / T := by
      intro g
      dsimp only
      by_cases hg : g ∈ tailSet T
      · have hg' : T < ‖g‖ ^ 2 := hg
        rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg, Pi.one_apply, le_div_iff₀ hT0, one_mul]
        exact hg'.le
      · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg, zero_div]
    have h := integral_mono iI1 (iI.div_const T) hpt
    rw [integral_indicator_one (measurableSet_tailSet T), integral_div] at h
    have ht : ∫ g', (tailSet T).indicator (fun g : Euc d => ‖g‖ ^ 2) g' ∂(gam d) ≤
        8 * √2 ^ d * exp (-(T / 8)) := norm_sq_tail_integral T
    exact h.trans (div_le_div_of_nonneg_right ht hT0.le)
  have hC0 : 0 ≤ K * kapS lam * (‖w‖ * ‖S w‖) := by have := kapS_nonneg h0 h1; positivity
  have hB' : tailQ q + (gam d).real (tailSet T) ≤ tailQ q + 8 * √2 ^ d * exp (-(T / 8)) / T := by linarith
  have := mul_le_mul_of_nonneg_left hB' hC0
  linarith

/-- **The focus inequality** at a point `v` of the cloud `N(μ, A Aᵀ)`, for `e` convex and `K`-Lipschitz
(the chain of the potential bound of Lattimore and György, without the reads):
`E[e(μ + A h) ⟪h, S(μ - v)⟫] ≥ E e(μ + A h) - e(v) + (λ/8) |μ - v|²_{H̄} - (2 - λ) tr M
  - K κ σ (τ_q (ρ² + β² d) + E_T (ρ²/T + β²))`, `ρ = ‖S(μ - v)‖`. -/
theorem focus_core (he : LipschitzWith K e) (hc : ConvexOn ℝ Set.univ e) (μ : Euc d)
    (hAS : ∀ x, A (S x) = x) (hSA : ∀ x, S (A x) = x) (h0 : 0 < lam) (h1 : lam < 1) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ : ∀ x, ‖x‖ ≤ σ * ‖S x‖) {q T : ℝ} (hq0 : 0 < q) (hq : q ≤ log 2) (hT0 : 0 < T)
    (hT : kapS lam ^ 2 * betaS lam ^ 2 * T ≤ q) (v : Euc d) (hρ : kapS lam ^ 2 * ‖S (μ - v)‖ ^ 2 ≤ q) :
    ∫ h, e (μ + A h) ∂(gam d) - e v +
        lam / 8 * ∫ h, e (μ + A h) * (⟪h, S (μ - v)⟫ * ⟪h, S (μ - v)⟫ - ⟪S (μ - v), S (μ - v)⟫) ∂(gam d) -
        (2 - lam) * ∫ h, e (μ + A h) * (‖h‖ ^ 2 - d) ∂(gam d) -
        K * kapS lam * σ * (tailQ q * (‖S (μ - v)‖ ^ 2 + betaS lam ^ 2 * d) +
          8 * √2 ^ d * exp (-(T / 8)) * (‖S (μ - v)‖ ^ 2 / T + betaS lam ^ 2)) ≤
      ∫ h, e (μ + A h) * ⟪h, S (μ - v)⟫ ∂(gam d) := by
  have hs2 : ContDiff ℝ 2 (df2Surr e μ A lam) := surr_contDiff e K he μ A S hAS hSA lam h0 h1
  have hsl : LipschitzWith K (df2Surr e μ A lam) := surr_lipschitzWith e K he μ A lam h0
  have hcf : Continuous (fderiv ℝ (df2Surr e μ A lam)) := hs2.continuous_fderiv (by norm_num)
  have hZc : Continuous fun g' : Euc d => μ + betaS lam • A g' :=
    by fun_prop
  have hKd : ∀ x y, |fderiv ℝ (df2Surr e μ A lam) x y| ≤ K * ‖y‖ := fun x y => by
    have hn : ‖fderiv ℝ (df2Surr e μ A lam) x‖ ≤ K := norm_fderiv_le_of_lipschitz ℝ hsl
    calc |fderiv ℝ (df2Surr e μ A lam) x y| = ‖fderiv ℝ (df2Surr e μ A lam) x y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (df2Surr e μ A lam) x‖ * ‖y‖ := (fderiv ℝ (df2Surr e μ A lam) x).le_opNorm y
      _ ≤ K * ‖y‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)
  have iS : Integrable (fun g' => df2Surr e μ A lam (μ + betaS lam • A g')) (gam d) := by
    have := integrable_comp_affine (df2Surr e μ A lam) K hsl μ (betaS lam • A)
    simpa only [smul_apply] using this
  have iLf : Integrable (fun g' => hessLin (fderiv ℝ (fderiv ℝ (df2Surr e μ A lam)) μ) A (μ - v) g') (gam d) :=
    (hessLin (fderiv ℝ (fderiv ℝ (df2Surr e μ A lam)) μ) A (μ - v)).integrable_comp IsGaussian.integrable_id
  have iE := integrable_errE (d := d) (‖S (μ - v)‖ ^ 2) (betaS lam) (tailQ q) T
  have iR1 : Integrable (fun g' => fderiv ℝ (df2Surr e μ A lam) (μ + betaS lam • A g') (betaS lam • A g'))
      (gam d) := by
    refine Integrable.mono' ((integrable_norm_pow_gam (d := d) 1).const_mul (K * (|betaS lam| * ‖A‖)))
      ((hcf.comp hZc).clm_apply (by fun_prop : Continuous fun g' : Euc d => betaS lam • A g')).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g' => ?_)
    rw [Real.norm_eq_abs, pow_one]
    have hA : ‖betaS lam • A g'‖ ≤ |betaS lam| * ‖A‖ * ‖g'‖ := by
      rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (A.le_opNorm g') (abs_nonneg _)
    calc _ ≤ K * ‖betaS lam • A g'‖ := hKd _ _
      _ ≤ K * (|betaS lam| * ‖A‖ * ‖g'‖) := mul_le_mul_of_nonneg_left hA K.2
      _ = _ := by ring
  have iR2 : Integrable (fun g' => fderiv ℝ (df2Surr e μ A lam) (μ + betaS lam • A g') (μ - v)) (gam d) := by
    refine Integrable.mono' (integrable_const (K * ‖μ - v‖))
      ((hcf.comp hZc).clm_apply continuous_const).aestronglyMeasurable (Filter.Eventually.of_forall fun g' => ?_)
    rw [Real.norm_eq_abs]
    exact hKd _ _
  have iA : Integrable (fun g' => df2Surr e μ A lam (μ + betaS lam • A g') +
      betaS lam / 4 * hessLin (fderiv ℝ (fderiv ℝ (df2Surr e μ A lam)) μ) A (μ - v) g') (gam d) :=
    iS.add (iLf.const_mul _)
  have iB : Integrable (fun g' => df2Surr e μ A lam (μ + betaS lam • A g') +
      betaS lam / 4 * hessLin (fderiv ℝ (fderiv ℝ (df2Surr e μ A lam)) μ) A (μ - v) g' +
      (fderiv ℝ (fderiv ℝ (df2Surr e μ A lam)) μ (μ - v) (μ - v) / 4 - df2Surr e μ A lam v)) (gam d) :=
    iA.add (integrable_const _)
  have hmono := integral_mono (iB.sub (iE.const_mul (K * kapS lam * σ / 4))) (iR1.add iR2)
    (fun g' => focus_pt he hc μ hAS hSA h0 h1 hσ0 hσ hq0 hq hT0 hT v hρ g')
  simp only [Pi.sub_apply, Pi.add_apply] at hmono
  rw [integral_sub iB (iE.const_mul _), integral_add iA (integrable_const _), integral_add iS (iLf.const_mul _),
    integral_const_mul, integral_const_mul, integral_const, integral_add iR1 iR2] at hmono
  simp only [probReal_univ, smul_eq_mul, one_mul] at hmono
  have hL0 : ∫ g', hessLin (fderiv ℝ (fderiv ℝ (df2Surr e μ A lam)) μ) A (μ - v) g' ∂(gam d) = 0 :=
    integral_strongDual_stdGaussian _
  rw [hL0, surr_mean_beta he μ A h0 h1, surr_grad_radial_mean he μ hAS hSA h0 h1,
    surr_grad_mean he μ hAS hSA h0 h1] at hmono
  have hsv := surr_le e K he hc μ A lam h0 h1 v
  have hHw := hess_w_lower he hc μ hAS hSA h0 h1 hq0 hq hT0 hT (μ - v)
  have hc2 : 0 ≤ 2 * ‖S (μ - v)‖ ^ 2 / T + 2 * betaS lam ^ 2 := by positivity
  have hIE := integral_errE_le (d := d) (ρ2 := ‖S (μ - v)‖ ^ 2) (β := betaS lam) (τ := tailQ q) (T := T) hc2
  have hX0 : 0 ≤ (K : ℝ) * kapS lam * σ := mul_nonneg (mul_nonneg K.2 (kapS_nonneg h0 h1)) hσ0
  have hE1 := mul_le_mul_of_nonneg_left hIE (by positivity : 0 ≤ (K : ℝ) * kapS lam * σ / 4)
  have hww : ‖μ - v‖ * ‖S (μ - v)‖ ≤ σ * ‖S (μ - v)‖ ^ 2 := by
    have := hσ (μ - v)
    nlinarith [norm_nonneg (S (μ - v))]
  have hτ := tailQ_nonneg q
  have hET : 0 ≤ 8 * √2 ^ d * exp (-(T / 8)) := by positivity
  have hτT : 0 ≤ tailQ q + 8 * √2 ^ d * exp (-(T / 8)) / T := by positivity
  have hK0 : 0 ≤ (K : ℝ) * kapS lam := mul_nonneg K.2 (kapS_nonneg h0 h1)
  have hW := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hww hK0) hτT
  have n1 : 0 ≤ (K : ℝ) * kapS lam * σ * (‖S (μ - v)‖ ^ 2 * tailQ q) := by positivity
  have n2 : 0 ≤ (K : ℝ) * kapS lam * σ * (betaS lam ^ 2 * d * tailQ q) := by positivity
  have n3 : 0 ≤ (K : ℝ) * kapS lam * σ * (‖S (μ - v)‖ ^ 2 / T * (8 * √2 ^ d * exp (-(T / 8)))) := by positivity
  have n4 : 0 ≤ (K : ℝ) * kapS lam * σ * (betaS lam ^ 2 * (8 * √2 ^ d * exp (-(T / 8)))) := by positivity
  simp only [div_eq_mul_inv] at hmono hHw hE1 hW n1 n2 n3 n4 ⊢
  linarith

end BcoDim.Anchor
