/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Learner.ModBase
public import BcoDim.Anchor.Learner.PsiB

@[expose] public section

/-!
# The stopping rule, item (a)

* Every step of the run is well defined at every horizon `n`, with no size condition: (step) of P1,
  `(1/4) η λ D_max (1 + W_max²) ≤ 1/(2d)`, needs `R4` and `R6` of `LGConst.Valid` only (`step_bound_gen`, the proof of `p1Step` with
  `η ≥ 0` in place of `η > 0`), so `|c| (1 + ‖w‖²) ≤ ȳ ≤ 1/(4d)` at every round (`abs_precCoef_mul_le_gen`) and
  `S A = I` along the run (`run_SA_gen`).
* `ruleStopA : RuleStopA`: on the conclusions of Theorem 4.2 of the paper at a minimiser `xs` in the unit ball,
  item (a) of the stability events gives `Σ ⪯ (2/d) I`, (E-b) gives `tr P ≤ Σ_max⁻¹`, and the potential, whose sum is
  nonnegative at a minimiser (`F_r ≥ φ(μ_r) ≥ φ(xs)`), gives `‖S(μ - xs)‖ ≤ D₁`, so
  `‖μ - xs‖ = ‖A S (μ - xs)‖ ≤ (2/d)^{1/2} D₁`.
-/

open MeasureTheory Real Finset
open scoped RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Anchor

open BcoDim.Width

variable {d : ℕ} {k : LGConst} {n : ℕ}

/-! ## Every step is well defined, at every horizon -/

theorem eta_nonneg_gen (hk : k.Valid) (hd : 1 ≤ d) : 0 ≤ (anchorPar k d n).eta := by
  set p := anchorPar k d n
  have hm : 6 ≤ p.k.m := hk.R3
  have hD := p.two_le_Dmax hk.R2 (Real.sqrt_nonneg _) hm
  have hL := p.four_le_LP hm
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hmin : 0 ≤ min (√((d : ℝ) / p.n)) (1 / ((d : ℝ) * √p.LP)) :=
    le_min (Real.sqrt_nonneg _) (by positivity)
  exact mul_nonneg (div_nonneg hk.pos.1.le (by linarith)) hmin

/-- (step) of P1 at every horizon: `(1/4) η λ D_max (1 + W_max²) ≤ 1/(2d)`. -/
theorem step_bound_gen (hk : k.Valid) (hd : 1 ≤ d) :
    1 / 4 * (anchorPar k d n).eta * (anchorPar k d n).lam * (anchorPar k d n).Dmax *
      (1 + (anchorPar k d n).Wmax ^ 2) ≤ 1 / (2 * d) := by
  set p := anchorPar k d n with hp
  have hm : 6 ≤ p.k.m := hk.R3
  have hdiam : 0 ≤ p.diam := Real.sqrt_nonneg _
  have hD2 := p.two_le_Dmax hk.R2 hdiam hm
  have hL := p.four_le_LP hm
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hCF : 1 ≤ p.k.CF := hk.pos.2.2
  have hCW : 3 ≤ p.k.CW := hk.R1
  have hl0 : 0 < p.lam := p.lam_pos hk.pos.2.1 hCF hd hm
  have he : 0 ≤ p.eta := eta_nonneg_gen hk hd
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

theorem ybar_le_gen (hk : k.Valid) (hd : 1 ≤ d) : (anchorPar k d n).ybar ≤ 1 / (4 * d) := by
  have h := step_bound_gen hk hd (n := n)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  simp only [LGPar.ybar, ← kap_eq_LGPar_kap, Width.Blk.kap_eq]
  have : 1 / (4 * (d : ℝ)) = 1 / 2 * (1 / (2 * d)) := by field_simp; ring
  rw [this]
  nlinarith

/-- `|c| (1 + ‖w‖²) ≤ ȳ` for the coefficient `c = κ λ D` of any step, at every horizon. -/
theorem abs_precCoef_mul_le_gen (hk : k.Valid) (hd : 1 ≤ d) (t : ℕ) (yprev : ℝ) (w : Euc d) (y : ℝ) :
    |(anchorPar k d n).precCoef ((anchorPar k d n).dtrunc t yprev w y)| * (1 + ‖w‖ ^ 2) ≤
      (anchorPar k d n).ybar := by
  set p := anchorPar k d n with hp
  have hm : 6 ≤ p.k.m := hk.R3
  have hkap : 0 ≤ kap p := by
    rw [Width.Blk.kap_eq]
    have := eta_nonneg_gen hk hd (n := n)
    positivity
  have hl : 0 < p.lam := p.lam_pos hk.pos.2.1 hk.pos.2.2 hd hm
  have hD : 0 < p.Dmax := by
    have := p.two_le_Dmax hk.R2 (Real.sqrt_nonneg _) hm
    linarith
  rw [precCoef_eq]
  simp only [LGPar.ybar, ← kap_eq_LGPar_kap]
  set D := p.dtrunc t yprev w y
  by_cases h0 : D = 0
  · rw [h0, mul_zero, abs_zero, zero_mul]
    positivity
  · have hw := norm_le_Wmax_of_dtrunc p h0
    have hDle := abs_dtrunc_le p hD.le t yprev w y
    rw [abs_mul, abs_of_nonneg (mul_nonneg hkap hl.le)]
    have hw2 : ‖w‖ ^ 2 ≤ p.Wmax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
    calc kap p * p.lam * |D| * (1 + ‖w‖ ^ 2) ≤ kap p * p.lam * p.Dmax * (1 + p.Wmax ^ 2) := by
          gcongr
      _ = kap p * p.lam * p.Dmax * (p.Wmax ^ 2 + 1) := by ring

theorem stepOK_gen (hk : k.Valid) (hd : 1 ≤ d) (t : ℕ) (yprev : ℝ) (w : Euc d) (y : ℝ) :
    StepOK ((anchorPar k d n).precCoef ((anchorPar k d n).dtrunc t yprev w y)) w := by
  refine stepOK_of_abs_mul_lt ((abs_precCoef_mul_le_gen hk hd t yprev w y).trans_lt ?_)
  have h := ybar_le_gen hk hd (n := n)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have : 1 / (4 * (d : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  linarith

/-- `S A = I` at every state of the run, at every horizon. -/
theorem run_SA_gen (hk : k.Valid) (hd : 1 ≤ d) (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) (t : ℕ)
    (x : Euc d) : ((anchorPar k d n).run φ σ w z t).S (((anchorPar k d n).run φ σ w z t).A x) = x := by
  have hsig : (anchorPar k d n).sig1 ≠ 0 := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have : 0 < (anchorPar k d n).sig1 := by
      show 0 < √(d : ℝ) / d
      positivity
    exact this.ne'
  induction t generalizing x with
  | zero => exact (anchorPar k d n).init_SA hsig x
  | succ t ih => exact (anchorPar k d n).step_SA ih (stepOK_gen hk hd t _ _ _) x

/-! ## Rule STOP (a) -/

/-- The three conditions of the stop on the conclusions of Theorem 4.2 of the paper at a minimiser in the unit ball. -/
theorem stopOK_of_modGood (hk : k.Valid) (hd : 1 ≤ d) {φ : Euc d → ℝ} (hφc : ConvexOn ℝ Set.univ φ)
    (hφL : LipschitzWith 1 φ) {xs : Euc d} (hxs : ∀ x, φ xs ≤ φ x) (hxs1 : ‖xs‖ ≤ 1) {σ : ℝ} {w : ℕ → Euc d}
    {z : ℕ → ℝ} (hG : ModGood (anchorPar k d n) φ σ xs w z) {t : ℕ} (ht : t ≤ n) :
    (anchorPar k d n).StopOK ((anchorPar k d n).run φ σ w z t) ∧
      ‖((anchorPar k d n).run φ σ w z t).S (((anchorPar k d n).run φ σ w z t).mu - xs)‖ ≤ (anchorPar k d n).D1 := by
  set p := anchorPar k d n with hp
  obtain ⟨hAB, -, hpot⟩ := hG
  have hABt := hAB t ht
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hsig : p.sig1 ^ 2 = 1 / d := by
    show (√(d : ℝ) / d) ^ 2 = 1 / d
    rw [div_pow, sq_sqrt hd'.le]
    field_simp
  have hadj : ∀ x : Euc d, ‖ContinuousLinearMap.adjoint (p.run φ σ w z t).A x‖ ^ 2 ≤ 2 / d * ‖x‖ ^ 2 := by
    intro x
    have e : 2 * p.sig1 ^ 2 * ‖x‖ ^ 2 = 2 / d * ‖x‖ ^ 2 := by
      rw [hsig]
      ring
    exact (hABt.1 x).trans e.le
  have hm : 6 ≤ p.k.m := hk.R3
  have hD1 : p.D1 ^ 2 = 2 * p.Fmax := p.D1_sq hk.pos.2.2 hd hm
  have hD10 : 0 ≤ p.D1 := Real.sqrt_nonneg _
  have heta : 0 ≤ p.eta := eta_nonneg_gen hk hd
  have hsum : 0 ≤ ∑ r ∈ range t, (cloudMean φ (p.run φ σ w z r) - φ xs) := by
    refine sum_nonneg fun r _ => ?_
    have h1 := le_cloudMean hφc hφL (p.run φ σ w z r)
    have h2 := hxs (p.run φ σ w z r).mu
    linarith
  have hpt := hpot t ht
  have hprod := mul_nonneg heta hsum
  have hpos : pot (p.run φ σ w z t) xs < p.Fmax := by linarith
  have hS : ‖(p.run φ σ w z t).S ((p.run φ σ w z t).mu - xs)‖ ≤ p.D1 := by
    have h2 : ‖(p.run φ σ w z t).S ((p.run φ σ w z t).mu - xs)‖ ^ 2 ≤ p.D1 ^ 2 := by
      rw [hD1]
      unfold pot at hpos
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hD10 two_ne_zero).mp h2
  refine ⟨⟨hadj, hABt.2, ?_⟩, hS⟩
  have hAS : (p.run φ σ w z t).mu - xs =
      (p.run φ σ w z t).A ((p.run φ σ w z t).S ((p.run φ σ w z t).mu - xs)) :=
    (A_S_of_S_A (run_SA_gen hk hd φ σ w z t) _).symm
  have hAnorm : ‖(p.run φ σ w z t).A‖ ≤ √(2 / (d : ℝ)) := by
    rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (p.run φ σ w z t).A]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    have h := Real.sqrt_le_sqrt (hadj x)
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)] at h
  have hdiff : ‖(p.run φ σ w z t).mu - xs‖ ≤ √(2 / (d : ℝ)) * p.D1 := by
    rw [hAS]
    exact ((p.run φ σ w z t).A.le_opNorm _).trans (mul_le_mul hAnorm hS (norm_nonneg _) (Real.sqrt_nonneg _))
  show ‖(p.run φ σ w z t).mu‖ ≤ 1 + √(2 / (d : ℝ)) * p.D1
  calc ‖(p.run φ σ w z t).mu‖ = ‖xs + ((p.run φ σ w z t).mu - xs)‖ := by
        congr 1
        abel
    _ ≤ ‖xs‖ + ‖(p.run φ σ w z t).mu - xs‖ := norm_add_le _ _
    _ ≤ 1 + √(2 / (d : ℝ)) * p.D1 := add_le_add hxs1 hdiff

/-- **Rule STOP (a)** (`Anchor/Statements.lean`). -/
theorem ruleStopA : RuleStopA := by
  intro k d n hd hk φ hφc hφL xs hxs hxs1 σ w z hG t ht
  exact (stopOK_of_modGood hk hd hφc hφL hxs hxs1 hG ht).1

end BcoDim.Anchor
