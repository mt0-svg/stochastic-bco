/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Learner.ModBase
public import BcoDim.Anchor.Learner.PsiB
public import BcoDim.Width.SandStep

@[expose] public section

/-!
# Theorem 4.2 of the paper, stability: the level of the next cloud

For the state `s` before round `t` with `Σ ⪯ 2 Σ₁` and the read `Y = φ(s.play W) + σ Z`, the next state `s'` has
`|F' - Y| ≤ |F' - F| + |F - Y|`:

* `|F' - F| ≤ ‖μ' - μ‖ + ‖A' - A‖ d^{1/2} ≤ 3` deterministically (`Blk.abs_cloudMean_step_sub_le`): `‖μ' - μ‖ =
  η |D| ‖A W‖ ≤ 2^{1/2} σ₁ η D_max W_max ≤ 1` by `R4` of `LGConst.Valid`, and `A' - A = A ((I + X)^{-1/2} - I)` with
  `‖(I + X)^{-1/2} - I‖ ≤ 3 |c| (1 + ‖W‖²) ≤ 3 ȳ` (`norm_sqrtInvFactor_sub_id_le`, from
  `|(1 + x)^{-1/2} - 1| ≤ |x|` for `|x| ≤ 1/2`);
* `|F - Y| < (6 L_P)^{1/2}` except with probability `2 e^{-L_P} ≤ n⁻²` given the past (`read_tail_le`: `Y - F` is
  sub-Gaussian with proxy `2/d + σ² ≤ 3`).

So `|F' - Y| ≤ 3 + (6 L_P)^{1/2} ≤ D_max/2` (`Blk.stabC_step`), and the union over the rounds `r < n` of the bad
reads at a stable state has probability at most `1/n` (`Blk.measure_badRead_le`). The note's coupling bound
(`(1/d + 2/(4d²))^{1/2}`) is replaced by the cruder `3`, which `R2` absorbs.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace ENNReal NNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Anchor

open BcoDim.Width

variable {d : ℕ}

/-- `|(1 + x)^{-1/2} - 1| ≤ |x|` for `|x| ≤ 1/2`. -/
theorem abs_inv_sqrt_one_add_sub_one_le {x : ℝ} (hx : |x| ≤ 1 / 2) : |1 / √(1 + x) - 1| ≤ |x| := by
  have hx' := abs_le.mp hx
  have h1 : 0 < 1 + x := by linarith
  set s := √(1 + x) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr h1
  have hs2 : s ^ 2 = 1 + x := Real.sq_sqrt h1.le
  have hs_half : 1 / 2 ≤ s := by nlinarith
  have hinv : 1 / s * s = 1 := one_div_mul_cancel hs0.ne'
  have hprod : (1 / s - 1) * (s * (1 + s)) = -x := by
    calc (1 / s - 1) * (s * (1 + s)) = (1 / s * s) * (1 + s) - s * (1 + s) := by ring
      _ = -x := by rw [hinv]; linear_combination (-1 : ℝ) * hs2
  have hge : 1 ≤ s * (1 + s) := by nlinarith
  have habs : |1 / s - 1| * (s * (1 + s)) = |x| := by
    rw [← abs_of_pos (by positivity : 0 < s * (1 + s)), ← abs_mul, hprod, abs_neg]
  calc |1 / s - 1| = |1 / s - 1| * 1 := (mul_one _).symm
    _ ≤ |1 / s - 1| * (s * (1 + s)) := mul_le_mul_of_nonneg_left hge (abs_nonneg _)
    _ = |x| := habs

/-- `‖(I + c (w wᵀ - I))^{-1/2} - I‖ ≤ 3 |c| (1 + ‖w‖²)` when `|c| (1 + ‖w‖²) ≤ 1/4`. -/
theorem norm_sqrtInvFactor_sub_id_le {c : ℝ} {w : Euc d} (h : |c| * (1 + ‖w‖ ^ 2) ≤ 1 / 4) :
    ‖sqrtInvFactor c w - ContinuousLinearMap.id ℝ (Euc d)‖ ≤ 3 * (|c| * (1 + ‖w‖ ^ 2)) := by
  set r := ‖w‖ ^ 2 with hr
  have hr0 : 0 ≤ r := sq_nonneg _
  have hc0 := abs_nonneg c
  have hc : |c| ≤ 1 / 4 := by nlinarith
  set a := 1 / √(1 - c) with ha_def
  set q := 1 / √(1 - c + c * r) with hq_def
  have ha : |a - 1| ≤ |c| := by
    have := abs_inv_sqrt_one_add_sub_one_le (x := -c) (by rw [abs_neg]; linarith)
    rwa [abs_neg, ← sub_eq_add_neg] at this
  have hr1 : |r - 1| ≤ r + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hcr : |c * (r - 1)| ≤ |c| * (r + 1) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hr1 hc0
  have hq : |q - 1| ≤ |c * (r - 1)| := by
    have h1 : |c * (r - 1)| ≤ 1 / 2 := by nlinarith
    have := abs_inv_sqrt_one_add_sub_one_le h1
    rwa [show 1 + c * (r - 1) = 1 - c + c * r by ring] at this
  have hb : |rankCoef a q r| * r ≤ |q - 1| + |a - 1| := by
    by_cases h0 : r = 0
    · rw [h0, mul_zero]; positivity
    · have e : rankCoef a q r = (q - a) / r := by simp [rankCoef, h0]
      rw [e, abs_div, abs_of_nonneg hr0, div_mul_cancel₀ _ h0]
      calc |q - a| = |(q - 1) - (a - 1)| := by ring_nf
        _ ≤ |q - 1| + |a - 1| := abs_sub _ _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have e : (sqrtInvFactor c w - ContinuousLinearMap.id ℝ (Euc d)) x =
      (a - 1) • x + (rankCoef a q r * ⟪w, x⟫) • w := by
    rw [sub_apply, sqrtInvFactor_eq, comb_apply, ContinuousLinearMap.id_apply, sub_smul,
      one_smul]
    abel
  rw [e]
  have h1 : ‖(a - 1) • x‖ ≤ |c| * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  have h2 : ‖(rankCoef a q r * ⟪w, x⟫) • w‖ ≤ (|rankCoef a q r| * r) * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have hi : |⟪w, x⟫| ≤ ‖w‖ * ‖x‖ := abs_real_inner_le_norm w x
    calc |rankCoef a q r| * |⟪w, x⟫| * ‖w‖ ≤ |rankCoef a q r| * (‖w‖ * ‖x‖) * ‖w‖ := by gcongr
      _ = (|rankCoef a q r| * r) * ‖x‖ := by rw [hr]; ring
  have h3 : (|rankCoef a q r| * r) * ‖x‖ ≤ (|c| * (r + 1) + |c|) * ‖x‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  calc ‖(a - 1) • x + (rankCoef a q r * ⟪w, x⟫) • w‖ ≤ ‖(a - 1) • x‖ + ‖(rankCoef a q r * ⟪w, x⟫) • w‖ :=
        norm_add_le _ _
    _ ≤ |c| * ‖x‖ + (|c| * (r + 1) + |c|) * ‖x‖ := by linarith
    _ = (|c| * (r + 3)) * ‖x‖ := by ring
    _ ≤ 3 * (|c| * (1 + r)) * ‖x‖ := mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)

/-- **The read tail at a cloud**: if `‖A y‖ ≤ c ‖y‖`, then `Y - F` with `Y = φ(μ + A W) + σ Z` exceeds `u` in absolute
value with probability at most `2 exp(-u²/(2(c² + 1)))`. -/
theorem read_tail_le {φ : Euc d → ℝ} (hφ : LipschitzWith 1 φ) (s : LGState d) {c : ℝ} (hc : 0 < c)
    (hA : ∀ y, ‖s.A y‖ ≤ c * ‖y‖) {σ : ℝ} (hσ1 : σ ^ 2 ≤ 1) {u : ℝ} (hu : 0 ≤ u) {ν₀ : ProbabilityMeasure ℝ}
    (hν : ν₀ ∈ subG1Laws) :
    nuN d ν₀ {q | u ≤ |φ (s.play q.1) + σ * q.2 - cloudMean φ s|} ≤
      ENNReal.ofReal (2 * exp (-u ^ 2 / (2 * (c ^ 2 + 1)))) := by
  set f : Euc d → ℝ := fun w => φ (s.mu + s.A w) with hf_def
  have hf : LipschitzWith c.toNNReal f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 := hφ.dist_le_mul (s.mu + s.A x) (s.mu + s.A y)
    rw [NNReal.coe_one, one_mul] at h1
    refine h1.trans ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hc.le]
    have e : s.mu + s.A x - (s.mu + s.A y) = s.A (x - y) := by rw [map_sub]; abel
    rw [e]
    exact hA _
  have hX := subG_readN hf σ hν
  have htail := subG_abs_tail hX hu
  have hset : {q : Euc d × ℝ | u ≤ |φ (s.play q.1) + σ * q.2 - cloudMean φ s|} =
      {q | u ≤ |f q.1 + σ * q.2 - ∫ w, f w ∂(gam d)|} := rfl
  rw [hset, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (htail.trans ?_)
  have hP : ((c.toNNReal ^ 2 + (σ ^ 2).toNNReal : ℝ≥0) : ℝ) = c ^ 2 + σ ^ 2 := by
    rw [NNReal.coe_add, NNReal.coe_pow, Real.coe_toNNReal _ hc.le, Real.coe_toNNReal _ (sq_nonneg σ)]
  rw [hP]
  have hpos : 0 < c ^ 2 + σ ^ 2 := by positivity
  have h1 : u ^ 2 / (2 * (c ^ 2 + 1)) ≤ u ^ 2 / (2 * (c ^ 2 + σ ^ 2)) :=
    div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by linarith)
  have h2 : -u ^ 2 / (2 * (c ^ 2 + σ ^ 2)) ≤ -u ^ 2 / (2 * (c ^ 2 + 1)) := by
    rw [neg_div, neg_div]; exact neg_le_neg h1
  linarith [exp_le_exp.mpr h2]

/-- The states with `StabAB`, as a set of tuples. -/
theorem measurableSet_stabAB (p : LGPar d) : MeasurableSet {a : Tup d | p.StabAB (ofTup a)} := by
  have h1 : IsClosed {a : Tup d | ∀ x : Euc d,
      ‖ContinuousLinearMap.adjoint (ofTup a).A x‖ ^ 2 ≤ 2 * p.sig1 ^ 2 * ‖x‖ ^ 2} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
    simp only [ofTup]
    have : Continuous (fun a : Tup d => ContinuousLinearMap.adjoint a.2.1) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Euc d) (F := Euc d)).continuous.comp
        (continuous_fst.comp continuous_snd)
    exact ((this.clm_apply continuous_const).norm).pow 2
  have h2 : Continuous (fun a : Tup d => precTrace (ofTup a).S) := by
    simp only [precTrace, ofTup]; fun_prop
  have hset : {a : Tup d | p.StabAB (ofTup a)} = {a : Tup d | ∀ x : Euc d,
      ‖ContinuousLinearMap.adjoint (ofTup a).A x‖ ^ 2 ≤ 2 * p.sig1 ^ 2 * ‖x‖ ^ 2} ∩
      {a | precTrace (ofTup a).S ≤ p.SigInvMax} := by
    ext a
    simp only [LGPar.StabAB, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [hset]
  exact h1.measurableSet.inter (measurableSet_le h2.measurable measurable_const)

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

theorem norm_A_le {s : LGState d} (hAB : (anchorPar k d n).StabAB s) (y : Euc d) :
    ‖s.A y‖ ≤ √2 * (anchorPar k d n).sig1 * ‖y‖ :=
  norm_A_le_of_stabAB hb.sig1_pos.le hAB.1 y

theorem opNorm_A_le {s : LGState d} (hAB : (anchorPar k d n).StabAB s) :
    ‖s.A‖ ≤ √2 * (anchorPar k d n).sig1 :=
  ContinuousLinearMap.opNorm_le_bound _ (by have := hb.sig1_pos; positivity) (norm_A_le hb hAB)

/-- `η D_max L_P^{1/2} ≤ c_η`. -/
theorem eta_Dmax_sqrtLP_le :
    (anchorPar k d n).eta * (anchorPar k d n).Dmax * √(anchorPar k d n).LP ≤ k.ceta := by
  set p := anchorPar k d n
  have hd := hb.one_le_d_real
  have hL := hb.LP_pos
  have hsL : 0 < √p.LP := Real.sqrt_pos.mpr hL
  have h := p.eta_mul_le hb.ceta_pos hb.Dmax_pos (by positivity)
  have he := hb.eta_pos
  have hD := hb.Dmax_pos
  have h1 : p.eta * p.Dmax * √p.LP ≤ p.eta * (p.Dmax * ((d : ℝ) * √p.LP)) := by
    have : p.eta * p.Dmax * √p.LP * 1 ≤ p.eta * p.Dmax * √p.LP * d :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    nlinarith
  exact h1.trans h

/-- `2^{1/2} σ₁ η D_max W_max ≤ 1`, by `R4`. -/
theorem sqrt_two_sig1_eta_Dmax_Wmax_le :
    √2 * (anchorPar k d n).sig1 * ((anchorPar k d n).eta * (anchorPar k d n).Dmax * (anchorPar k d n).Wmax) ≤ 1 := by
  set p := anchorPar k d n
  have hd := hb.d_pos
  have hL := hb.LP_pos
  have hE := eta_Dmax_sqrtLP_le hb
  have hED : 0 ≤ p.eta * p.Dmax := mul_nonneg hb.eta_pos.le hb.Dmax_pos.le
  have hR4 : k.ceta * k.CW ≤ 1 / √2 := hb.valid.R4
  have hcw : 0 ≤ k.ceta * k.CW := mul_nonneg hb.ceta_pos.le hb.CW_pos.le
  have hR4sq : (k.ceta * k.CW) ^ 2 ≤ 1 / 2 := by
    have := pow_le_pow_left₀ hcw hR4 2
    rwa [div_pow, Real.sq_sqrt (by norm_num), one_pow] at this
  have hWsq : p.Wmax ^ 2 = k.CW ^ 2 * ((d : ℝ) * p.LP) := p.Wmax_sq hb.m_ge
  have hEsq : (p.eta * p.Dmax * √p.LP) ^ 2 ≤ k.ceta ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hED (Real.sqrt_nonneg _)) hE 2
  have hsq : (√2 * p.sig1 * (p.eta * p.Dmax * p.Wmax)) ^ 2 ≤ 1 := by
    have e : (√2 * p.sig1 * (p.eta * p.Dmax * p.Wmax)) ^ 2 =
        2 * k.CW ^ 2 * (p.eta * p.Dmax * √p.LP) ^ 2 * (d * p.sig1 ^ 2) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hWsq, mul_pow (p.eta * p.Dmax),
        Real.sq_sqrt hL.le]
      ring
    have hds : (d : ℝ) * p.sig1 ^ 2 = 1 := by rw [hb.sig1_sq]; field_simp
    rw [e, hds, mul_one]
    calc 2 * k.CW ^ 2 * (p.eta * p.Dmax * √p.LP) ^ 2 ≤ 2 * k.CW ^ 2 * k.ceta ^ 2 :=
          mul_le_mul_of_nonneg_left hEsq (by positivity)
      _ = 2 * (k.ceta * k.CW) ^ 2 := by ring
      _ ≤ 1 := by linarith
  have h0 : 0 ≤ √2 * p.sig1 * (p.eta * p.Dmax * p.Wmax) := by
    have h1 : 0 < p.sig1 := hb.sig1_pos; have h2 : 0 < p.Wmax := hb.Wmax_pos; positivity
  nlinarith

/-- **The level moves by at most `3` in one round** at a state with `Σ ⪯ 2 Σ₁`. -/
theorem abs_cloudMean_step_sub_le {φ : Euc d → ℝ} (hφ : LipschitzWith 1 φ) (t : ℕ) {s : LGState d}
    (hAB : (anchorPar k d n).StabAB s) (w : Euc d) (y : ℝ) :
    |cloudMean φ ((anchorPar k d n).step t s w y) - cloudMean φ s| ≤ 3 := by
  set p := anchorPar k d n
  refine (abs_cloudMean_sub_le hφ s (p.step t s w y)).trans ?_
  set D := p.dtrunc t s.yprev w y with hD
  set c := p.precCoef D with hc
  have hDle : |D| ≤ p.Dmax := abs_dtrunc_le p hb.Dmax_pos.le t s.yprev w y
  have hsig : 0 < p.sig1 := hb.sig1_pos
  have hcy : |c| * (1 + ‖w‖ ^ 2) ≤ p.ybar := hb.abs_precCoef_mul_le t s.yprev w y
  have hyb := hb.ybar_le
  have hd := hb.one_le_d_real
  have hyb4 : p.ybar ≤ 1 / 4 := hyb.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  -- the centre
  have hmu : ‖(p.step t s w y).mu - s.mu‖ ≤ 1 := by
    rw [LGPar.step_mu, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
    by_cases h0 : D = 0
    · rw [← hD, h0, mul_zero, abs_zero, zero_mul]; norm_num
    · have hw : ‖w‖ ≤ p.Wmax := norm_le_Wmax_of_dtrunc p h0
      have hAw : ‖s.A w‖ ≤ √2 * p.sig1 * p.Wmax :=
        (norm_A_le hb hAB w).trans (mul_le_mul_of_nonneg_left hw (by positivity))
      have he := hb.eta_pos
      have hed : |p.eta * D| ≤ p.eta * p.Dmax := by
        rw [abs_mul, abs_of_pos he]; exact mul_le_mul_of_nonneg_left hDle he.le
      calc |p.eta * D| * ‖s.A w‖ ≤ (p.eta * p.Dmax) * (√2 * p.sig1 * p.Wmax) :=
            mul_le_mul hed hAw (norm_nonneg _) (mul_nonneg hb.eta_pos.le hb.Dmax_pos.le)
        _ = √2 * p.sig1 * (p.eta * p.Dmax * p.Wmax) := by ring
        _ ≤ 1 := sqrt_two_sig1_eta_Dmax_Wmax_le hb
  -- the factor
  have hA : ‖(p.step t s w y).A - s.A‖ ≤ √2 * p.sig1 * (3 * p.ybar) := by
    rw [LGPar.step_A]
    have e : s.A.comp (sqrtInvFactor c w) - s.A = s.A.comp (sqrtInvFactor c w - ContinuousLinearMap.id ℝ (Euc d)) := by
      rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id]
    rw [e]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hG := norm_sqrtInvFactor_sub_id_le (hcy.trans hyb4)
    exact mul_le_mul (opNorm_A_le hb hAB) (hG.trans (by linarith)) (norm_nonneg _) (by positivity)
  have hsd : p.sig1 * √(d : ℝ) = 1 := by
    rw [Width.Blk.sig1_eq, div_mul_eq_mul_div, Real.mul_self_sqrt (by linarith), div_self (by linarith)]
  have hs2 : √2 ≤ 3 / 2 := by
    rw [show (3 / 2 : ℝ) = √((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hA' : ‖(p.step t s w y).A - s.A‖ * √(d : ℝ) ≤ 2 := by
    calc ‖(p.step t s w y).A - s.A‖ * √(d : ℝ) ≤ √2 * p.sig1 * (3 * p.ybar) * √(d : ℝ) :=
          mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg _)
      _ = √2 * (3 * p.ybar) * (p.sig1 * √(d : ℝ)) := by ring
      _ = √2 * (3 * p.ybar) := by rw [hsd, mul_one]
      _ ≤ 3 / 2 * (3 * (1 / 4)) := by
          have : 0 ≤ p.ybar := le_trans (by positivity) hcy
          exact mul_le_mul hs2 (by linarith) (by positivity) (by norm_num)
      _ ≤ 2 := by norm_num
  linarith

/-- **Step 2 at one round**: from a state with `Σ ⪯ 2 Σ₁` and a read within `(6 L_P)^{1/2}` of the level, the next
state has `|F' - Y| ≤ D_max/2`. -/
theorem stabC_step {φ : Euc d → ℝ} (hφ : LipschitzWith 1 φ) (σ : ℝ) (t : ℕ) {s : LGState d}
    (hAB : (anchorPar k d n).StabAB s) (w : Euc d) (z : ℝ)
    (hY : |φ (s.play w) + σ * z - cloudMean φ s| < √(6 * (anchorPar k d n).LP)) :
    (anchorPar k d n).StabC φ ((anchorPar k d n).step t s w (φ (s.play w) + σ * z)) := by
  set p := anchorPar k d n
  unfold LGPar.StabC
  rw [LGPar.step_yprev]
  have h1 := abs_cloudMean_step_sub_le hb hφ t hAB w (φ (s.play w) + σ * z)
  have hL := hb.four_le_LP
  have hDm : 15 * √p.LP ≤ p.Dmax := p.Dmax_ge hb.valid.R2 (Real.sqrt_nonneg _)
  have hsL : 2 ≤ √p.LP := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h6 : √(6 * p.LP) ≤ 5 / 2 * √p.LP := by
    rw [Real.sqrt_mul (by norm_num)]
    have : √6 ≤ 5 / 2 := by
      rw [show (5 / 2 : ℝ) = √((5 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
  have htri : |cloudMean φ (p.step t s w (φ (s.play w) + σ * z)) - (φ (s.play w) + σ * z)| ≤
      |cloudMean φ (p.step t s w (φ (s.play w) + σ * z)) - cloudMean φ s| +
        |φ (s.play w) + σ * z - cloudMean φ s| := by
    have := abs_sub_le (cloudMean φ (p.step t s w (φ (s.play w) + σ * z))) (cloudMean φ s)
      (φ (s.play w) + σ * z)
    rwa [abs_sub_comm (cloudMean φ s)] at this
  linarith

/-- **Step 2, the event**: the probability that some round `r < n` reads, at a state with `Σ ⪯ 2 Σ₁`, an observation
at least `(6 L_P)^{1/2}` from the level of its cloud is at most `1/n`. -/
theorem measure_badRead_le (hRM : RunMeasN) {φ : Euc d → ℝ} (hφ : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω) :
    G.P {ω | ∃ r < n, (anchorPar k d n).StabAB ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r) ∧
      √(6 * (anchorPar k d n).LP) ≤
        |φ (((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r).play (G.W r ω)) + σ * G.Z r ω -
          cloudMean φ ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) r)|} ≤ ENNReal.ofReal (1 / n) := by
  set p := anchorPar k d n
  have hφc : Continuous φ := hφ.continuous
  set u := √(6 * p.LP) with hu
  set C : Set (Tup d × (Euc d × ℝ)) := {x | p.StabAB (ofTup x.1) ∧
    u ≤ |φ ((ofTup x.1).play x.2.1) + σ * x.2.2 - cloudMean φ (ofTup x.1)|} with hC
  have hCm : MeasurableSet C := by
    have h1 : MeasurableSet {x : Tup d × (Euc d × ℝ) | p.StabAB (ofTup x.1)} :=
      measurable_fst (measurableSet_stabAB p)
    have h2 : Measurable (fun x : Tup d × (Euc d × ℝ) =>
        |φ ((ofTup x.1).play x.2.1) + σ * x.2.2 - cloudMean φ (ofTup x.1)|) :=
      ((continuous_obs_tup hφc σ).measurable.sub ((measurable_cloudMean_tup hφc).comp measurable_fst)).abs
    exact h1.inter (measurableSet_le measurable_const h2)
  have hn := hb.n_pos
  have hround : ∀ r, G.P {ω | (ω, LGSettingWN.U G r ω) ∈
      {x : Ω × (Euc d × ℝ) | (LGState.tup (p.run φ σ (G.wseq x.1) (G.zseq x.1) r), x.2) ∈ C}} ≤
      ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
    intro r
    refine frozen_le G r (measurableSet_frozen_state (st := fun ω => p.run φ σ (G.wseq ω) (G.zseq ω) r)
      (hRM k d n φ hφc σ Ω G r) hCm) fun ω => ?_
    set s := p.run φ σ (G.wseq ω) (G.zseq ω) r
    by_cases hAB : p.StabAB s
    · have hsub : {q : Euc d × ℝ | (ω, q) ∈
          {x : Ω × (Euc d × ℝ) | (LGState.tup (p.run φ σ (G.wseq x.1) (G.zseq x.1) r), x.2) ∈ C}} ⊆
          {q | u ≤ |φ (s.play q.1) + σ * q.2 - cloudMean φ s|} := fun q hq => hq.2
      refine (measure_mono hsub).trans ((read_tail_le hφ s
        (mul_pos (Real.sqrt_pos.mpr two_pos) hb.sig1_pos)
        (norm_A_le hb hAB) (by nlinarith) (Real.sqrt_nonneg _) (LGSettingWN.law_mem G r)).trans ?_)
      apply ENNReal.ofReal_le_ofReal
      have hc2 : (√2 * p.sig1) ^ 2 + 1 ≤ 3 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), hb.sig1_sq]
        have hd := hb.one_le_d_real
        have : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hd
        linarith
      have hu2 : u ^ 2 = 6 * p.LP := Real.sq_sqrt (by have := hb.LP_pos; linarith)
      have hL := hb.LP_pos
      have hexp : -u ^ 2 / (2 * ((√2 * p.sig1) ^ 2 + 1)) ≤ -p.LP := by
        rw [hu2, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
        nlinarith
      have hcp := (p.exp_LP_le hb.two_le_n hb.m_ge).1
      calc 2 * exp (-u ^ 2 / (2 * ((√2 * p.sig1) ^ 2 + 1))) ≤ 2 * exp (-p.LP) := by
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)
        _ ≤ 2 * (1 / (2 * (n : ℝ) ^ 2)) := by
            have : exp (-p.LP) ≤ 1 / (2 * (n : ℝ) ^ 2) := hcp
            linarith
        _ = 1 / (n : ℝ) ^ 2 := by field_simp
    · have hemp : {q : Euc d × ℝ | (ω, q) ∈
          {x : Ω × (Euc d × ℝ) | (LGState.tup (p.run φ σ (G.wseq x.1) (G.zseq x.1) r), x.2) ∈ C}} = ∅ := by
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hAB h.1
      rw [hemp, measure_empty]
      exact bot_le
  have hsub : {ω | ∃ r < n, p.StabAB (p.run φ σ (G.wseq ω) (G.zseq ω) r) ∧
      u ≤ |φ ((p.run φ σ (G.wseq ω) (G.zseq ω) r).play (G.W r ω)) + σ * G.Z r ω -
        cloudMean φ (p.run φ σ (G.wseq ω) (G.zseq ω) r)|} ⊆
      ⋃ r ∈ range n, {ω | (ω, LGSettingWN.U G r ω) ∈
        {x : Ω × (Euc d × ℝ) | (LGState.tup (p.run φ σ (G.wseq x.1) (G.zseq x.1) r), x.2) ∈ C}} := by
    intro ω hω
    obtain ⟨r, hr, h⟩ := hω
    simp only [Set.mem_iUnion]
    exact ⟨r, mem_range.2 hr, h⟩
  calc _ ≤ _ := measure_mono hsub
    _ ≤ ∑ r ∈ range n, G.P {ω | (ω, LGSettingWN.U G r ω) ∈
          {x : Ω × (Euc d × ℝ) | (LGState.tup (p.run φ σ (G.wseq x.1) (G.zseq x.1) r), x.2) ∈ C}} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _r ∈ range n, ENNReal.ofReal (1 / (n : ℝ) ^ 2) := sum_le_sum fun r _ => hround r
    _ = ENNReal.ofReal (1 / n) := by
        rw [sum_const, card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

end Blk

end BcoDim.Anchor
