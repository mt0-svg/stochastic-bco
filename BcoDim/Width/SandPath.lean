/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.SandDet
public import BcoDim.Anchor.Learner.Surrogate

@[expose] public section

/-!
# Lemma C.2 of the paper on one path of the run

The deterministic half of Lemma C.2 of the paper on one path `(w, z)` of the anchor's run:
from the three Bernstein bounds at the points of a net and the stability of the run, (S2) and (S1) for every
direction. Rounds are `0`-indexed: the state `run r` is the one before round `r`, round `0` makes no update, and
`ρ_r = ‖S_r x‖²` is the paper's `|x|²_{P_{r+1}}`.

* `rhoR`, `yR`, `eR`, `aR`: `ρ_r`, `y_r`, `E_{r} y_r`, `E_{r} |y_r|` on the path;
* `qR`: `q_R(T, x) = ‖S_0 x‖² + W Σ_{1 ≤ r < T} ⟨x, H̄_r x⟩`, the comparison precision as a quadratic form;
* `StabRun`: items (a), (b), (c) of the stability of `ModGood` up to `n`;
* `Sandwich`: (S2) `‖S_t x‖² ≤ ϱ ‖S_T x‖²` for `t ≤ T ≤ n` and (S1) `|‖S_T x‖² - q_R(T, x)| ≤ ε_S ‖S_T x‖²`;
* `Blk.rho_le_exp_mul` (Step 2 at a net point), `Blk.abs_rho_sub_qR_le` (Step 4 at a net point),
  `Blk.sandwich_of_net` (Step 3 and the end of Step 4: from the net to every direction);
* `Blk.rhoS_le`: `ϱ ≤ 1.25`.
-/

open MeasureTheory Real Finset
open scoped RealInnerProductSpace
open BcoDim.Anchor

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Width

variable {d : ℕ}

section Defs

variable (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ)

/-- `ρ_r = ‖S_r x‖²` on the path. -/
noncomputable def rhoR (x : Euc d) (r : ℕ) : ℝ := ‖(p.run φ σ w z r).S x‖ ^ 2

/-- `y_r`, the relative step of `ρ` in round `r` on the path. -/
noncomputable def yR (x : Euc d) (r : ℕ) : ℝ := yInc p φ σ r (p.run φ σ w z r) x (w r) (z r)

/-- `E_r y_r`, the mean of the step over the randomness of round `r`. -/
noncomputable def eR (N : NoiseSeq) (x : Euc d) (r : ℕ) : ℝ :=
  ∫ q, yInc p φ σ r (p.run φ σ w z r) x q.1 q.2 ∂(nuN d (N r))

/-- `E_r |y_r|`. -/
noncomputable def aR (N : NoiseSeq) (x : Euc d) (r : ℕ) : ℝ :=
  ∫ q, |yInc p φ σ r (p.run φ σ w z r) x q.1 q.2| ∂(nuN d (N r))

/-- `q_R(T, x) = ‖S_0 x‖² + W Σ_{1 ≤ r < T} ⟨x, H̄_r x⟩`: the comparison precision `R_T` of the paper as a quadratic
form (the rounds whose reads enter the state `T` are `1, …, T - 1`). -/
noncomputable def qR (T : ℕ) (x : Euc d) : ℝ :=
  ‖(p.run φ σ w z 0).S x‖ ^ 2 + p.wRead * ∑ r ∈ Ico 1 T, ⟪x, cloudHess φ (p.run φ σ w z r) x⟫

/-- The stability of the run up to `n` (the first two items of `ModGood`). -/
def StabRun : Prop :=
  (∀ t ≤ p.n, p.StabAB (p.run φ σ w z t)) ∧ (∀ t, 1 ≤ t → t ≤ p.n → p.StabC φ (p.run φ σ w z t))

end Defs

/-- `ϱ = (e^{ε₂/2} + 3 · 2^{1/2} (Σ_max⁻¹)^{1/2}/c_P)²`. -/
noncomputable def rhoS (p : LGPar d) : ℝ := (exp (p.epsTwo / 2) + 3 * √2 * √p.SigInvMax / p.cP) ^ 2

/-- The conclusions (S2) and (S1) of Lemma C.2 of the paper on the path. -/
def Sandwich (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) : Prop :=
  (∀ t T, t ≤ T → T ≤ p.n → ∀ x : Euc d,
      ‖(p.run φ σ w z t).S x‖ ^ 2 ≤ rhoS p * ‖(p.run φ σ w z T).S x‖ ^ 2) ∧
  (∀ T ≤ p.n, ∀ x : Euc d,
      |‖(p.run φ σ w z T).S x‖ ^ 2 - qR p φ σ w z T x| ≤ p.epsS * ‖(p.run φ σ w z T).S x‖ ^ 2)

theorem run_zero (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) :
    p.run φ σ w z 0 = p.init := rfl

theorem norm_map_smul_sq (S : Euc d →L[ℝ] Euc d) (c : ℝ) (u : Euc d) : ‖S (c • u)‖ ^ 2 = c ^ 2 * ‖S u‖ ^ 2 := by
  rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem qR_smul (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) (T : ℕ) (c : ℝ) (u : Euc d) :
    qR p φ σ w z T (c • u) = c ^ 2 * qR p φ σ w z T u := by
  simp only [qR, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
    real_inner_smul_right, mul_add]
  congr 1
  simp only [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  ring

theorem qR_zero (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) (T : ℕ) :
    qR p φ σ w z T 0 = 0 := by
  simp [qR]

/-- `Σ_{r < T} f_r = Σ_{1 ≤ r < T} f_r` when `f_0 = 0`. -/
theorem sum_range_eq_sum_Ico_one {f : ℕ → ℝ} (h0 : f 0 = 0) (T : ℕ) : ∑ r ∈ range T, f r = ∑ r ∈ Ico 1 T, f r := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hT, h0, zero_add]

theorem exp_one_tenth_le : exp (1 / 10) ≤ 10 / 9 := by
  have h1 := add_one_le_exp (-(1 / 10 : ℝ))
  have h2 : exp (1 / 10) * exp (-(1 / 10)) = 1 := by rw [← exp_add]; norm_num
  have h3 := exp_pos (1 / 10 : ℝ)
  nlinarith

theorem sqrt_two_div_pi_le_one : √(2 / π) ≤ 1 := by
  rw [sqrt_le_one]
  rw [div_le_one pi_pos]
  linarith [pi_gt_three]

/-- `Σ ⪯ 2 c² I` in the form of `StabAB` gives `‖x‖ ≤ 2^{1/2} c ‖S x‖` (the proof of `norm_le_of_stab` of
`Anchor/Learner/FocusY.lean`, restated here so that this module does not import the anchor's learner files). -/
theorem norm_le_of_stabAB {A S : L d} (hAS : ∀ x, A (S x) = x) {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ x, ‖ContinuousLinearMap.adjoint A x‖ ^ 2 ≤ 2 * c ^ 2 * ‖x‖ ^ 2) (x : Euc d) :
    ‖x‖ ≤ (√2 * c) * ‖S x‖ := by
  have hAt : ∀ v, ‖ContinuousLinearMap.adjoint A v‖ ≤ √2 * c * ‖v‖ := fun v => by
    have h2 : (√2 * c * ‖v‖) ^ 2 = 2 * c ^ 2 * ‖v‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    have hpos : 0 ≤ √2 * c * ‖v‖ := by positivity
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hpos two_ne_zero).mp (by rw [h2]; exact hA v)
  have hAy : ∀ y, ‖A y‖ ≤ √2 * c * ‖y‖ := fun y => by
    have h1 : ‖A y‖ ^ 2 = ⟪ContinuousLinearMap.adjoint A (A y), y⟫ := by
      rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    have h2 : ⟪ContinuousLinearMap.adjoint A (A y), y⟫ ≤ ‖ContinuousLinearMap.adjoint A (A y)‖ * ‖y‖ :=
      real_inner_le_norm _ _
    have h3 := hAt (A y)
    rcases eq_or_lt_of_le (norm_nonneg (A y)) with h0 | h0
    · rw [← h0]; positivity
    · have h4 : ‖A y‖ * ‖A y‖ ≤ (√2 * c * ‖y‖) * ‖A y‖ := by
        have := mul_le_mul_of_nonneg_right h3 (norm_nonneg y)
        nlinarith
      exact le_of_mul_le_mul_right h4 h0
  calc ‖x‖ = ‖A (S x)‖ := by rw [hAS]
    _ ≤ √2 * c * ‖S x‖ := hAy _

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

/-! ## Numbers -/

theorem one_le_SigInvMax : 1 ≤ (anchorPar k d n).SigInvMax := by
  rw [hb.SigInvMax_eq]
  have hd := hb.one_le_d_real
  have hn := hb.two_le_n_real
  have h : 1 ≤ (n : ℝ) * d + d * (n : ℝ) ^ 2 / 4 + n := by nlinarith
  nlinarith

theorem sqrt_SigInvMax_eq : √(anchorPar k d n).SigInvMax = n * d + d * (n : ℝ) ^ 2 / 4 + n := by
  rw [hb.SigInvMax_eq, sqrt_sq]
  positivity

theorem one_le_Dmax : 1 ≤ (anchorPar k d n).Dmax := by
  have hCD := hb.valid.R2
  have hLP : 1 ≤ √(anchorPar k d n).LP := one_le_sqrt.2 hb.one_le_LP
  have hd : 0 ≤ (anchorPar k d n).diam / d := by
    simp only [anchorPar_diam]
    positivity
  simp only [LGPar.Dmax, anchorPar_k]
  have h1 : 1 ≤ 1 + (anchorPar k d n).diam / d := by linarith
  calc (1 : ℝ) = 1 * 1 * 1 := by ring
    _ ≤ k.CD * (1 + (anchorPar k d n).diam / d) * √(anchorPar k d n).LP := by
        gcongr
        linarith

theorem ybar_le_quarter : (anchorPar k d n).ybar ≤ 1 / 4 := by
  refine hb.ybar_le.trans ?_
  have hd := hb.one_le_d_real
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem wRead_le_one : (anchorPar k d n).wRead ≤ 1 := by
  have h := hb.ybar_le_quarter
  have hD := hb.one_le_Dmax
  have hk := hb.kap_pos
  have hl := hb.lam_pos
  rw [wRead_eq]
  simp only [LGPar.ybar, ← kap_eq_LGPar_kap] at h
  have hW : 1 ≤ (anchorPar k d n).Dmax * ((anchorPar k d n).Wmax ^ 2 + 1) := by
    nlinarith [sq_nonneg (anchorPar k d n).Wmax]
  have hkl : 0 ≤ kap (anchorPar k d n) * (anchorPar k d n).lam := by positivity
  nlinarith

theorem d_add_mul_le :
    (d : ℝ) + (anchorPar k d n).wRead * n * √(anchorPar k d n).SigInvMax ≤ (anchorPar k d n).SigInvMax := by
  have hW1 := hb.wRead_le_one
  have hW0 := hb.wRead_pos
  have hd := hb.one_le_d_real
  have hn := hb.two_le_n_real
  have hs := hb.sqrt_SigInvMax_eq
  have hSig : (anchorPar k d n).SigInvMax = √(anchorPar k d n).SigInvMax * √(anchorPar k d n).SigInvMax :=
    (mul_self_sqrt (by have := hb.one_le_SigInvMax; linarith)).symm
  set s := √(anchorPar k d n).SigInvMax
  have hs1 : (n : ℝ) + d ≤ s := by rw [hs]; nlinarith
  have hs0 : 1 ≤ s := by linarith
  have h1 : (anchorPar k d n).wRead * n * s ≤ n * s := by
    have : 0 ≤ (n : ℝ) * s := by positivity
    nlinarith
  rw [hSig]
  nlinarith

theorem exp_half_epsTwo_le : exp ((anchorPar k d n).epsTwo / 2) ≤ 10 / 9 := by
  have h := hb.size.K3
  exact (exp_le_exp.2 (by linarith)).trans exp_one_tenth_le

theorem sqrt_SigInvMax_div_cP_le : √(anchorPar k d n).SigInvMax / (anchorPar k d n).cP ≤ 1 / 20000 := by
  have hK := hb.size.K2c
  have hSig := hb.one_le_SigInvMax
  have hc := hb.cP_pos
  have hn := hb.two_le_n_real
  have hsq : √(anchorPar k d n).SigInvMax ≤ (anchorPar k d n).SigInvMax := by
    calc √(anchorPar k d n).SigInvMax ≤ √(anchorPar k d n).SigInvMax * √(anchorPar k d n).SigInvMax :=
          le_mul_of_one_le_right (sqrt_nonneg _) (one_le_sqrt.2 hSig)
      _ = _ := mul_self_sqrt (by linarith)
  simp only [anchorPar_n] at hK
  rw [div_le_div_iff₀ hc (by norm_num)]
  nlinarith

/-- `ϱ ≤ 1.25`. -/
theorem rhoS_le : rhoS (anchorPar k d n) ≤ 1.25 := by
  have he := hb.exp_half_epsTwo_le
  have hδ := hb.sqrt_SigInvMax_div_cP_le
  have h2 : √2 ≤ 2 := by
    rw [sqrt_le_left (by norm_num)]
    norm_num
  have hb0 : 0 ≤ 3 * √2 * √(anchorPar k d n).SigInvMax / (anchorPar k d n).cP := by
    have := hb.cP_pos
    positivity
  have hb1 : 3 * √2 * √(anchorPar k d n).SigInvMax / (anchorPar k d n).cP ≤ 1 / 1000 := by
    rw [mul_div_assoc]
    have h0 : 0 ≤ √(anchorPar k d n).SigInvMax / (anchorPar k d n).cP := by
      have := hb.cP_pos
      positivity
    nlinarith [sqrt_nonneg (2 : ℝ)]
  have hs : 0 ≤ exp ((anchorPar k d n).epsTwo / 2) + 3 * √2 * √(anchorPar k d n).SigInvMax / (anchorPar k d n).cP :=
    by positivity
  simp only [rhoS]
  nlinarith

omit hb in
/-- `ε_B = 66 α (n L)^{1/2}` with `α = 5 κ λ D_max`, `L = 3 d L_P`. -/
theorem epsB_eq : (anchorPar k d n).epsB =
    66 * (5 * (kap (anchorPar k d n) * (anchorPar k d n).lam * (anchorPar k d n).Dmax)) *
      √(n * (3 * d * (anchorPar k d n).LP)) := by
  simp only [LGPar.epsB, anchorPar_n, ← kap_eq_LGPar_kap]
  ring

theorem epsB_nonneg : 0 ≤ (anchorPar k d n).epsB := by
  rw [epsB_eq]
  have := hb.kap_pos
  have := hb.lam_pos
  have := hb.Dmax_pos
  positivity

/-- `ε₂ = ε_B + n κλ/(d n) + ȳ (0.97 n κ λ D_max + ε_B)`. -/
theorem epsTwo_eq : (anchorPar k d n).epsTwo = (anchorPar k d n).epsB +
    n * (kap (anchorPar k d n) * (anchorPar k d n).lam / (d * n)) +
    (anchorPar k d n).ybar * (0.97 * n * (kap (anchorPar k d n) * (anchorPar k d n).lam * (anchorPar k d n).Dmax) +
      (anchorPar k d n).epsB) := by
  have hn := hb.n_pos
  have hd := hb.d_pos
  simp only [LGPar.epsTwo, anchorPar_n, ← kap_eq_LGPar_kap]
  field_simp
  ring

omit hb in
theorem biasHRate_le : biasHRate (anchorPar k d n) ≤ (anchorPar k d n).lam / (d * n) := by
  simp only [biasHRate]
  exact (min_le_right _ _).trans (min_le_left _ _)

/-! ## The path -/

variable (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) (N : NoiseSeq)

omit hb in
theorem rhoR_nonneg (x : Euc d) (r : ℕ) : 0 ≤ rhoR (anchorPar k d n) φ σ w z x r := sq_nonneg _

theorem rhoR_succ (x : Euc d) (r : ℕ) :
    rhoR (anchorPar k d n) φ σ w z x (r + 1) =
      rhoR (anchorPar k d n) φ σ w z x r * (1 + yR (anchorPar k d n) φ σ w z x r) :=
  hb.norm_run_succ_S_sq_eq_mul φ σ w z r x

theorem abs_yR_le (x : Euc d) (r : ℕ) : |yR (anchorPar k d n) φ σ w z x r| ≤ (anchorPar k d n).ybar :=
  hb.abs_yInc_le_ybar φ σ r _ x (w r) (z r)

theorem S_ne_zero (r : ℕ) {x : Euc d} (hx : x ≠ 0) : ((anchorPar k d n).run φ σ w z r).S x ≠ 0 := by
  intro h
  apply hx
  rw [← hb.run_AS φ σ w z r x, h, map_zero]

theorem rhoR_zero (x : Euc d) : rhoR (anchorPar k d n) φ σ w z x 0 = d * ‖x‖ ^ 2 := by
  rw [rhoR, run_zero, hb.init_S_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq_sqrt hb.d_pos.le]

omit hb in
theorem eR_zero (x : Euc d) : eR (anchorPar k d n) φ σ w z N x 0 = 0 := by
  simp [eR, yInc_round_zero]

theorem aR_le (r : ℕ) {x : Euc d} (hx : x ≠ 0) :
    aR (anchorPar k d n) φ σ w z N x r ≤
      0.97 * (kap (anchorPar k d n) * (anchorPar k d n).lam * (anchorPar k d n).Dmax) :=
  hb.integral_abs_yInc_le φ σ (N r) r _ x (hb.S_ne_zero φ σ w z r hx)

variable {φ σ w z N}

omit hb in
theorem stabAB_run (hst : StabRun (anchorPar k d n) φ σ w z) {r : ℕ} (hr : r ≤ n) :
    (anchorPar k d n).StabAB ((anchorPar k d n).run φ σ w z r) := hst.1 r hr

omit hb in
theorem stabC_run (hst : StabRun (anchorPar k d n) φ σ w z) {r : ℕ} (h1 : 1 ≤ r) (hr : r ≤ n) :
    (anchorPar k d n).StabC φ ((anchorPar k d n).run φ σ w z r) := hst.2 r h1 hr

theorem eR_ge (hCF : CloudFacts) (hBB : BiasBN) (hN : N ∈ noiseN3)
    (hφc : ConvexOn ℝ Set.univ φ) (hφL : LipschitzWith 1 φ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hst : StabRun (anchorPar k d n) φ σ w z) {r : ℕ} (hr : r ≤ n) {x : Euc d}
    (hx : x ≠ 0) :
    -(kap (anchorPar k d n) * (anchorPar k d n).lam / (d * n)) ≤ eR (anchorPar k d n) φ σ w z N x r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · rw [eR_zero]
    have := hb.kap_pos
    have := hb.lam_pos
    have := hb.d_pos
    have := hb.n_pos
    have : 0 ≤ kap (anchorPar k d n) * (anchorPar k d n).lam / (d * n) := by positivity
    linarith
  · exact hb.integral_yInc_ge hCF hBB hφc hφL hσ0 hσ1 (hN r) hr1 (hb.run_SA φ σ w z r) (hst.1 r hr)
      (hst.2 r hr1 hr) x (hb.S_ne_zero φ σ w z r hx)

omit hb in
theorem normS_sq_le (hst : StabRun (anchorPar k d n) φ σ w z) {r : ℕ} (hr : r ≤ n) (v : Euc d) :
    ‖((anchorPar k d n).run φ σ w z r).S v‖ ^ 2 ≤ (anchorPar k d n).SigInvMax * ‖v‖ ^ 2 :=
  (norm_sq_le_precTrace _ v).trans (mul_le_mul_of_nonneg_right (hst.1 r hr).2 (sq_nonneg _))

omit hb in
theorem normS_le (hst : StabRun (anchorPar k d n) φ σ w z) {r : ℕ} (hr : r ≤ n) (v : Euc d) :
    ‖((anchorPar k d n).run φ σ w z r).S v‖ ≤ √(anchorPar k d n).SigInvMax * ‖v‖ :=
  Real.le_sqrt_mul_of_sq_le_mul (norm_nonneg _) (normS_sq_le hst hr v)

omit hb in
theorem opNorm_S_le (hst : StabRun (anchorPar k d n) φ σ w z) {r : ℕ} (hr : r ≤ n) :
    ‖((anchorPar k d n).run φ σ w z r).S‖ ≤ √(anchorPar k d n).SigInvMax :=
  ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg _) (normS_le hst hr)

theorem norm_le_sqrt_two_mul (hst : StabRun (anchorPar k d n) φ σ w z) {T : ℕ} (hT : T ≤ n) (v : Euc d) :
    ‖v‖ ≤ √2 * ‖((anchorPar k d n).run φ σ w z T).S v‖ := by
  have h := norm_le_of_stabAB (hb.run_AS φ σ w z T) hb.sig1_pos.le (hst.1 T hT).1 v
  have hs : (anchorPar k d n).sig1 ≤ 1 := by
    have h1 := hb.sig1_sq
    have h2 := hb.sig1_pos
    have hd := hb.one_le_d_real
    have h3 : (anchorPar k d n).sig1 ^ 2 ≤ 1 := by
      rw [h1, div_le_one (by linarith)]
      exact hd
    nlinarith
  calc ‖v‖ ≤ √2 * (anchorPar k d n).sig1 * ‖((anchorPar k d n).run φ σ w z T).S v‖ := h
    _ ≤ √2 * 1 * ‖((anchorPar k d n).run φ σ w z T).S v‖ := by gcongr
    _ = _ := by ring

omit hb in
theorem rhoR_le_trace (hst : StabRun (anchorPar k d n) φ σ w z) {r : ℕ} (hr : r ≤ n) (x : Euc d) :
    rhoR (anchorPar k d n) φ σ w z x r ≤ (anchorPar k d n).SigInvMax * ‖x‖ ^ 2 :=
  normS_sq_le hst hr x

/-! ## Step 2 at a net point -/

/-- **Step 2 at a net point**: from the Bernstein bounds of the pairs `t ≤ T` (lower tail) and of `Σ_{r<n} |y_r|`,
`ρ_t ≤ e^{ε₂} ρ_T` for `t ≤ T ≤ n`. -/
theorem rho_le_exp_mul (hCF : CloudFacts) (hBB : BiasBN) (hN : N ∈ noiseN3)
    (hφc : ConvexOn ℝ Set.univ φ) (hφL : LipschitzWith 1 φ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hst : StabRun (anchorPar k d n) φ σ w z) {x : Euc d} (hx : x ≠ 0)
    (h1 : ∀ t ≤ n, ∀ T ≤ n, ∑ r ∈ range n,
      ((if t ≤ r ∧ r < T then (-1 : ℝ) else 0) * yR (anchorPar k d n) φ σ w z x r -
        (if t ≤ r ∧ r < T then (-1 : ℝ) else 0) * eR (anchorPar k d n) φ σ w z N x r) < (anchorPar k d n).epsB)
    (h2 : ∑ r ∈ range n, (|yR (anchorPar k d n) φ σ w z x r| - aR (anchorPar k d n) φ σ w z N x r) <
      (anchorPar k d n).epsB)
    {t T : ℕ} (htT : t ≤ T) (hTn : T ≤ n) :
    rhoR (anchorPar k d n) φ σ w z x t ≤ exp (anchorPar k d n).epsTwo * rhoR (anchorPar k d n) φ σ w z x T := by
  set p := anchorPar k d n
  have ha : 0 ≤ kap p * p.lam / (d * n) := by
    have := hb.kap_pos
    have := hb.lam_pos
    have := hb.d_pos
    have := hb.n_pos
    positivity
  have he : ∀ r ∈ Ico t T, -(kap p * p.lam / (d * n)) ≤ eR p φ σ w z N x r := fun r hr =>
    hb.eR_ge hCF hBB hN hφc hφL hσ0 hσ1 hst (by have := (mem_Ico.1 hr).2; omega) hx
  have h1' : -p.epsB ≤ ∑ r ∈ Ico t T, (yR p φ σ w z x r - eR p φ σ w z N x r) := by
    have h := h1 t (htT.trans hTn) T hTn
    have heq : ∑ r ∈ range n, ((if t ≤ r ∧ r < T then (-1 : ℝ) else 0) * yR p φ σ w z x r -
        (if t ≤ r ∧ r < T then (-1 : ℝ) else 0) * eR p φ σ w z N x r) =
        -∑ r ∈ Ico t T, (yR p φ σ w z x r - eR p φ σ w z N x r) := by
      rw [← sum_range_ind_neg_mul hTn]
      refine sum_congr rfl fun r _ => ?_
      ring
    rw [heq] at h
    linarith
  have h2' : ∑ r ∈ range n, |yR p φ σ w z x r| ≤
      0.97 * n * (kap p * p.lam * p.Dmax) + p.epsB := by
    have hA : ∑ r ∈ range n, aR p φ σ w z N x r ≤ ∑ _r ∈ range n, 0.97 * (kap p * p.lam * p.Dmax) :=
      sum_le_sum fun r _ => hb.aR_le φ σ w z N r hx
    rw [sum_const, card_range, nsmul_eq_mul] at hA
    rw [sum_sub_distrib] at h2
    linarith
  have h := le_exp_mul_of_rec (rhoR p φ σ w z x) (yR p φ σ w z x) (rhoR_nonneg φ σ w z x)
    (hb.rhoR_succ φ σ w z x) (hb.abs_yR_le φ σ w z x) hb.ybar_le_quarter (eR p φ σ w z N x) ha htT hTn he h1' h2'
  rwa [← hb.epsTwo_eq] at h

/-! ## Step 4 at a net point -/

/-- The mean identity on the path: `Σ_{r<T} ρ_r E y_r = W Σ_{1 ≤ r < T} ⟨x, H̄_r x⟩ - κ Σ_{1 ≤ r < T} ⟨x, E₂_r x⟩`. -/
theorem sum_rho_mul_eR (hφ : Continuous φ) {x : Euc d} (hx : x ≠ 0) (T : ℕ) :
    ∑ r ∈ range T, rhoR (anchorPar k d n) φ σ w z x r * eR (anchorPar k d n) φ σ w z N x r =
      (anchorPar k d n).wRead * ∑ r ∈ Ico 1 T, ⟪x, cloudHess φ ((anchorPar k d n).run φ σ w z r) x⟫ -
        kap (anchorPar k d n) *
          ∑ r ∈ Ico 1 T, ⟪x, biasHN (anchorPar k d n) φ σ (N r) r ((anchorPar k d n).run φ σ w z r) x⟫ := by
  rw [sum_range_eq_sum_Ico_one (by rw [eR_zero, mul_zero]), mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  exact hb.norm_sq_mul_integral_yInc hφ σ (N r) r _ x (hb.S_ne_zero φ σ w z r hx)

/-- **Step 4 at a net point**: from the two-sided Bernstein bounds of the peeled sums,
`|ρ_T - q_R(T, x)| ≤ ε₁ ρ_T` for `T ≤ n`. -/
theorem abs_rho_sub_qR_le (hBB : BiasBN) (hN : N ∈ noiseN3) (hφc : ConvexOn ℝ Set.univ φ) (hφL : LipschitzWith 1 φ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hst : StabRun (anchorPar k d n) φ σ w z) {x : Euc d} (hx : x ≠ 0)
    (hS2 : ∀ t T, t ≤ T → T ≤ n →
      rhoR (anchorPar k d n) φ σ w z x t ≤ exp (anchorPar k d n).epsTwo * rhoR (anchorPar k d n) φ σ w z x T)
    (h3 : ∀ j ≤ ⌈(anchorPar k d n).SigInvMax⌉₊, ∀ T ≤ n, |∑ r ∈ range n,
      ((if r < T ∧ rhoR (anchorPar k d n) φ σ w z x r ≤ rhoR (anchorPar k d n) φ σ w z x 0 * 2 ^ j then
          rhoR (anchorPar k d n) φ σ w z x r else 0) * yR (anchorPar k d n) φ σ w z x r -
        (if r < T ∧ rhoR (anchorPar k d n) φ σ w z x r ≤ rhoR (anchorPar k d n) φ σ w z x 0 * 2 ^ j then
          rhoR (anchorPar k d n) φ σ w z x r else 0) * eR (anchorPar k d n) φ σ w z N x r)| <
        rhoR (anchorPar k d n) φ σ w z x 0 * 2 ^ j * (anchorPar k d n).epsB)
    {T : ℕ} (hTn : T ≤ n) :
    |rhoR (anchorPar k d n) φ σ w z x T - qR (anchorPar k d n) φ σ w z T x| ≤
      (anchorPar k d n).epsOne * rhoR (anchorPar k d n) φ σ w z x T := by
  set p := anchorPar k d n
  set K := ⌈p.SigInvMax⌉₊
  set E0 := exp p.epsTwo
  set ρ := rhoR p φ σ w z x
  have hφ : Continuous φ := hφL.continuous
  have hE0 : 0 ≤ E0 := (exp_pos _).le
  have hρT : 0 ≤ ρ T := rhoR_nonneg φ σ w z x T
  -- the top level is above every weight of the run
  have hK : ∀ r < T, ρ r ≤ ρ 0 * 2 ^ K := by
    intro r hr
    have h1 := rhoR_le_trace hst (show r ≤ n by omega) x
    have h2 : p.SigInvMax ≤ (2 : ℝ) ^ K := by
      have hc : p.SigInvMax ≤ (K : ℝ) := Nat.le_ceil _
      have hK2 : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self
      linarith
    have h0 : ρ 0 = d * ‖x‖ ^ 2 := hb.rhoR_zero φ σ w z x
    have hd := hb.one_le_d_real
    rw [h0]
    have hx2 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
    have h2pos : 0 ≤ (2 : ℝ) ^ K := by positivity
    calc ρ r ≤ p.SigInvMax * ‖x‖ ^ 2 := h1
      _ ≤ 2 ^ K * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right h2 hx2
      _ = 1 * ‖x‖ ^ 2 * 2 ^ K := by ring
      _ ≤ d * ‖x‖ ^ 2 * 2 ^ K := by gcongr
  have hpeel := abs_sub_sum_le_of_peel ρ (yR p φ σ w z x) (eR p φ σ w z N x) (rhoR_nonneg φ σ w z x)
    (hb.rhoR_succ φ σ w z x) hTn hb.epsB_nonneg hE0 hK (fun j hj => (h3 j hj T hTn).le)
    (fun r hr => hS2 r T hr hTn)
  -- the bias part
  have hbias : |kap p * ∑ r ∈ Ico 1 T, ⟪x, biasHN p φ σ (N r) r (p.run φ σ w z r) x⟫| ≤
      E0 * (kap p * p.lam / d) * ρ T := by
    have hk := hb.kap_pos
    have hl := hb.lam_pos
    have hd := hb.d_pos
    have hn := hb.n_pos
    have hterm : ∀ r ∈ Ico 1 T, |⟪x, biasHN p φ σ (N r) r (p.run φ σ w z r) x⟫| ≤ p.lam / (d * n) * (E0 * ρ T) := by
      intro r hr
      have hr1 := (mem_Ico.1 hr).1
      have hrT := (mem_Ico.1 hr).2
      have hB := hBB k hb.valid d n hb.one_le_d hb.two_le_n hb.size φ hφc hφL σ hσ0 hσ1 (N r) (hN r) r hr1 _
        (hb.run_SA φ σ w z r) (stabAB_run hst (show r ≤ n by omega)) (stabC_run hst hr1 (show r ≤ n by omega)) x
      have hρr : ρ r ≤ E0 * ρ T := hS2 r T hrT.le hTn
      have hq : 0 ≤ p.lam / (d * n) := by positivity
      calc |⟪x, biasHN p φ σ (N r) r (p.run φ σ w z r) x⟫| ≤ ρ r * biasHRate p := hB
        _ ≤ ρ r * (p.lam / (d * n)) :=
            mul_le_mul_of_nonneg_left biasHRate_le (rhoR_nonneg φ σ w z x r)
        _ ≤ (E0 * ρ T) * (p.lam / (d * n)) := mul_le_mul_of_nonneg_right hρr hq
        _ = _ := mul_comm _ _
    have hsum : |∑ r ∈ Ico 1 T, ⟪x, biasHN p φ σ (N r) r (p.run φ σ w z r) x⟫| ≤
        n * (p.lam / (d * n) * (E0 * ρ T)) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans ?_)
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hc : ((T - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.sub_le T 1).trans hTn
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    rw [abs_mul, abs_of_pos hk]
    calc kap p * |∑ r ∈ Ico 1 T, ⟪x, biasHN p φ σ (N r) r (p.run φ σ w z r) x⟫| ≤
        kap p * (n * (p.lam / (d * n) * (E0 * ρ T))) := mul_le_mul_of_nonneg_left hsum hk.le
      _ = E0 * (kap p * p.lam / d) * ρ T := by field_simp
  have hid := hb.sum_rho_mul_eR hφ (σ := σ) (w := w) (z := z) (N := N) hx T
  have hsplit : ρ T - qR p φ σ w z T x = (ρ T - ρ 0 - ∑ r ∈ range T, ρ r * eR p φ σ w z N x r) -
      kap p * ∑ r ∈ Ico 1 T, ⟪x, biasHN p φ σ (N r) r (p.run φ σ w z r) x⟫ := by
    rw [hid]
    simp only [qR, ρ, rhoR]
    ring
  rw [hsplit]
  have hε1 : p.epsOne = E0 * (2 * p.epsB + kap p * p.lam / d) := rfl
  rw [hε1]
  calc |(ρ T - ρ 0 - ∑ r ∈ range T, ρ r * eR p φ σ w z N x r) -
        kap p * ∑ r ∈ Ico 1 T, ⟪x, biasHN p φ σ (N r) r (p.run φ σ w z r) x⟫| ≤
      |ρ T - ρ 0 - ∑ r ∈ range T, ρ r * eR p φ σ w z N x r| +
        |kap p * ∑ r ∈ Ico 1 T, ⟪x, biasHN p φ σ (N r) r (p.run φ σ w z r) x⟫| := abs_sub _ _
    _ ≤ 2 * E0 * ρ T * p.epsB + E0 * (kap p * p.lam / d) * ρ T := add_le_add hpeel hbias
    _ = E0 * (2 * p.epsB + kap p * p.lam / d) * ρ T := by ring

/-! ## From the net to every direction -/

/-- The cloud Hessian on the run, in the form of the net step: symmetric, positive semidefinite, at most
`(Σ_max⁻¹)^{1/2} ‖u‖²`. -/
theorem cloudHess_facts (hCF : CloudFacts) (hφc : ConvexOn ℝ Set.univ φ) (hφL : LipschitzWith 1 φ)
    (hst : StabRun (anchorPar k d n) φ σ w z) {r : ℕ} (hr : r ≤ n) :
    (∀ u v, ⟪u, cloudHess φ ((anchorPar k d n).run φ σ w z r) v⟫ =
      ⟪v, cloudHess φ ((anchorPar k d n).run φ σ w z r) u⟫) ∧
    (∀ u, 0 ≤ ⟪u, cloudHess φ ((anchorPar k d n).run φ σ w z r) u⟫) ∧
    (∀ u, ⟪u, cloudHess φ ((anchorPar k d n).run φ σ w z r) u⟫ ≤ √(anchorPar k d n).SigInvMax * ‖u‖ ^ 2) := by
  set s := (anchorPar k d n).run φ σ w z r
  have hCFs := hCF d φ hφc hφL s (hb.run_SA φ σ w z r)
  refine ⟨fun u v => ?_, hCFs.1, fun u => ?_⟩
  · rw [inner_cloudHess hφL, inner_cloudHess hφL]
    congr 1
    funext h
    rw [real_inner_comm (s.S u) (s.S v)]
    ring
  · refine (hCFs.2.1 u).trans ?_
    have h1 := sqrt_two_div_pi_le_one
    have h2 := opNorm_S_le hst hr
    have h3 : √(2 / π) * ‖s.S‖ ≤ √(anchorPar k d n).SigInvMax := by
      calc √(2 / π) * ‖s.S‖ ≤ 1 * √(anchorPar k d n).SigInvMax :=
            mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)

/-- The net step of (S1): `|f(v) - f(x)| ≤ 4 Σ_max⁻¹/c_P` for `f = ‖S_T ·‖² - q_R(T, ·)`. -/
theorem abs_f_sub_le (hCF : CloudFacts) (hφc : ConvexOn ℝ Set.univ φ) (hφL : LipschitzWith 1 φ)
    (hst : StabRun (anchorPar k d n) φ σ w z) {T : ℕ} (hTn : T ≤ n) {v x : Euc d}
    (hvx : ‖v - x‖ ≤ 1 / (anchorPar k d n).cP) (hv : ‖v‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    |(‖((anchorPar k d n).run φ σ w z T).S v‖ ^ 2 - qR (anchorPar k d n) φ σ w z T v) -
        (‖((anchorPar k d n).run φ σ w z T).S x‖ ^ 2 - qR (anchorPar k d n) φ σ w z T x)| ≤
      4 * (anchorPar k d n).SigInvMax / (anchorPar k d n).cP := by
  set p := anchorPar k d n
  set ε := 1 / p.cP
  have hε : 0 < ε := by have := hb.cP_pos; positivity
  set SI := p.SigInvMax
  have hSI0 : 0 ≤ SI := by have := hb.one_le_SigInvMax; linarith
  have hd := hb.d_pos
  have hW0 := hb.wRead_pos
  have h1 : |‖(p.run φ σ w z T).S v‖ ^ 2 - ‖(p.run φ σ w z T).S x‖ ^ 2| ≤ 2 * SI * ε :=
    abs_norm_sq_sub_norm_sq_le hSI0 (normS_sq_le hst hTn) hvx hv hx
  have h2 : |‖(p.run φ σ w z 0).S v‖ ^ 2 - ‖(p.run φ σ w z 0).S x‖ ^ 2| ≤ 2 * d * ε := by
    refine abs_norm_sq_sub_norm_sq_le hd.le (fun u => le_of_eq ?_) hvx hv hx
    rw [run_zero, hb.init_S_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq_sqrt hd.le]
  have h3 : |∑ r ∈ Ico 1 T, (⟪v, cloudHess φ (p.run φ σ w z r) v⟫ - ⟪x, cloudHess φ (p.run φ σ w z r) x⟫)| ≤
      n * (2 * √SI * ε) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ r ∈ Ico 1 T, |⟪v, cloudHess φ (p.run φ σ w z r) v⟫ - ⟪x, cloudHess φ (p.run φ σ w z r) x⟫| ≤
        2 * √SI * ε := by
      intro r hr
      have hr' : r ≤ n := by have := (mem_Ico.1 hr).2; omega
      obtain ⟨hsym, hpos, hc⟩ := hb.cloudHess_facts hCF hφc hφL hst hr'
      exact abs_inner_sub_inner_le hsym hpos (sqrt_nonneg _) hc hε hvx hv hx
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hc : ((T - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.sub_le T 1).trans hTn
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  have hexpr : (‖(p.run φ σ w z T).S v‖ ^ 2 - qR p φ σ w z T v) -
      (‖(p.run φ σ w z T).S x‖ ^ 2 - qR p φ σ w z T x) =
      (‖(p.run φ σ w z T).S v‖ ^ 2 - ‖(p.run φ σ w z T).S x‖ ^ 2) -
        (‖(p.run φ σ w z 0).S v‖ ^ 2 - ‖(p.run φ σ w z 0).S x‖ ^ 2) -
        p.wRead * ∑ r ∈ Ico 1 T, (⟪v, cloudHess φ (p.run φ σ w z r) v⟫ - ⟪x, cloudHess φ (p.run φ σ w z r) x⟫) := by
    simp only [qR]
    rw [sum_sub_distrib]
    ring
  have h3' : |p.wRead * ∑ r ∈ Ico 1 T, (⟪v, cloudHess φ (p.run φ σ w z r) v⟫ -
      ⟪x, cloudHess φ (p.run φ σ w z r) x⟫)| ≤ p.wRead * (n * (2 * √SI * ε)) := by
    rw [abs_mul, abs_of_pos hW0]
    exact mul_le_mul_of_nonneg_left h3 hW0.le
  have hkey := hb.d_add_mul_le
  have hkey' : 2 * ε * ((d : ℝ) + p.wRead * n * √SI) ≤ 2 * ε * SI :=
    mul_le_mul_of_nonneg_left hkey (by positivity)
  rw [hexpr]
  have e1 := abs_le.1 h1
  have e2 := abs_le.1 h2
  have e3 := abs_le.1 h3'
  have hfin : 4 * SI / p.cP = 4 * SI * ε := by simp only [ε]; ring
  rw [hfin, abs_le]
  constructor <;> nlinarith

/-- (S2) and (S1) at a unit vector, from the net. -/
theorem unit_sandwich (hCF : CloudFacts) (hφc : ConvexOn ℝ Set.univ φ) (hφL : LipschitzWith 1 φ)
    (hst : StabRun (anchorPar k d n) φ σ w z) {C : Finset (Euc d)}
    (hCball : ∀ x ∈ C, ‖x‖ ≤ 1) (hCnet : ∀ u : Euc d, ‖u‖ ≤ 1 → ∃ x ∈ C, ‖u - x‖ ≤ 1 / (anchorPar k d n).cP)
    (hS2 : ∀ x ∈ C, x ≠ 0 → ∀ t T, t ≤ T → T ≤ n →
      rhoR (anchorPar k d n) φ σ w z x t ≤ exp (anchorPar k d n).epsTwo * rhoR (anchorPar k d n) φ σ w z x T)
    (hS1 : ∀ x ∈ C, x ≠ 0 → ∀ T ≤ n,
      |rhoR (anchorPar k d n) φ σ w z x T - qR (anchorPar k d n) φ σ w z T x| ≤
        (anchorPar k d n).epsOne * rhoR (anchorPar k d n) φ σ w z x T)
    {u : Euc d} (hu : ‖u‖ = 1) :
    (∀ t T, t ≤ T → T ≤ n →
      ‖((anchorPar k d n).run φ σ w z t).S u‖ ^ 2 ≤ rhoS (anchorPar k d n) * ‖((anchorPar k d n).run φ σ w z T).S u‖ ^ 2) ∧
    (∀ T ≤ n, |‖((anchorPar k d n).run φ σ w z T).S u‖ ^ 2 - qR (anchorPar k d n) φ σ w z T u| ≤
      (anchorPar k d n).epsS * ‖((anchorPar k d n).run φ σ w z T).S u‖ ^ 2) := by
  set p := anchorPar k d n
  obtain ⟨x, hxC, hux⟩ := hCnet u hu.le
  have hx1 := hCball x hxC
  set δ := √p.SigInvMax / p.cP
  have hδ0 : 0 ≤ δ := by have := hb.cP_pos; positivity
  set e := exp (p.epsTwo / 2)
  have he0 : 0 ≤ e := (exp_pos _).le
  have he2 : e ≤ 2 := hb.exp_half_epsTwo_le.trans (by norm_num)
  -- `‖S_r (u - x)‖ ≤ δ`
  have hdiff : ∀ r ≤ n, ‖(p.run φ σ w z r).S u - (p.run φ σ w z r).S x‖ ≤ δ := by
    intro r hr
    rw [← map_sub]
    refine (normS_le hst hr _).trans ?_
    calc √p.SigInvMax * ‖u - x‖ ≤ √p.SigInvMax * (1 / p.cP) := mul_le_mul_of_nonneg_left hux (sqrt_nonneg _)
      _ = δ := by simp only [δ]; ring
  have hup : ∀ r ≤ n, ‖(p.run φ σ w z r).S u‖ ≤ ‖(p.run φ σ w z r).S x‖ + δ := fun r hr => by
    have := norm_le_norm_add_norm_sub' ((p.run φ σ w z r).S u) ((p.run φ σ w z r).S x)
    linarith [hdiff r hr]
  have hdown : ∀ r ≤ n, ‖(p.run φ σ w z r).S x‖ ≤ ‖(p.run φ σ w z r).S u‖ + δ := fun r hr => by
    have := norm_le_norm_add_norm_sub' ((p.run φ σ w z r).S x) ((p.run φ σ w z r).S u)
    rw [norm_sub_rev] at this
    linarith [hdiff r hr]
  have hlow : ∀ T ≤ n, 1 ≤ √2 * ‖(p.run φ σ w z T).S u‖ := fun T hT => by
    have := hb.norm_le_sqrt_two_mul hst hT u
    rwa [hu] at this
  have hsqrt2 : 0 ≤ √(2 : ℝ) := sqrt_nonneg _
  have hsq2 : √(2 : ℝ) * √2 = 2 := mul_self_sqrt (by norm_num)
  constructor
  · intro t T htT hTn
    have hxS : ‖(p.run φ σ w z t).S x‖ ≤ e * ‖(p.run φ σ w z T).S x‖ := by
      by_cases hx0 : x = 0
      · simp [hx0]
      · have h := hS2 x hxC hx0 t T htT hTn
        simp only [rhoR] at h
        have hee : exp p.epsTwo = e ^ 2 := by
          simp only [e]
          rw [← exp_natCast_mul]
          congr 1
          push_cast; ring
        rw [hee, ← mul_pow] at h
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h
    have hT := hlow T hTn
    have hmain : ‖(p.run φ σ w z t).S u‖ ≤ (e + 3 * √2 * δ) * ‖(p.run φ σ w z T).S u‖ := by
      have a1 := hup t (htT.trans hTn)
      have a2 := hdown T hTn
      have hSu : 0 ≤ ‖(p.run φ σ w z T).S u‖ := norm_nonneg _
      have a3 : e * ‖(p.run φ σ w z T).S x‖ ≤ e * (‖(p.run φ σ w z T).S u‖ + δ) := mul_le_mul_of_nonneg_left a2 he0
      have a4 : (e + 1) * δ ≤ 3 * δ * (√2 * ‖(p.run φ σ w z T).S u‖) := by
        have : (e + 1) * δ ≤ 3 * δ := by nlinarith
        nlinarith
      nlinarith
    have hrhoS : rhoS p = (e + 3 * √2 * δ) ^ 2 := by
      simp only [rhoS, e, δ]
      ring
    rw [hrhoS, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hmain 2
  · intro T hTn
    have hT := hlow T hTn
    have hSu : 0 ≤ ‖(p.run φ σ w z T).S u‖ := norm_nonneg _
    have hfx : |‖(p.run φ σ w z T).S x‖ ^ 2 - qR p φ σ w z T x| ≤ p.epsOne * ‖(p.run φ σ w z T).S x‖ ^ 2 := by
      by_cases hx0 : x = 0
      · simp [hx0, qR_zero]
      · exact hS1 x hxC hx0 T hTn
    have hdiff' := hb.abs_f_sub_le hCF hφc hφL hst hTn hux hu.le hx1
    have hε1 : 0 ≤ p.epsOne := by
      simp only [LGPar.epsOne]
      have := hb.epsB_nonneg
      have := hb.kap_pos
      have := hb.lam_pos
      have := hb.d_pos
      have : 0 ≤ 2 * p.epsB + p.kap * p.lam / d := by
        rw [← kap_eq_LGPar_kap]
        positivity
      positivity
    have hxu : ‖(p.run φ σ w z T).S x‖ ^ 2 ≤ (1 + √2 * δ) ^ 2 * ‖(p.run φ σ w z T).S u‖ ^ 2 := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have a2 := hdown T hTn
      nlinarith
    have hhalf : 1 ≤ 2 * ‖(p.run φ σ w z T).S u‖ ^ 2 := by
      have h := pow_le_pow_left₀ zero_le_one hT 2
      rw [one_pow, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
      exact h
    have hSIc : 0 ≤ p.SigInvMax / p.cP := by
      have := hb.cP_pos
      have := hb.one_le_SigInvMax
      positivity
    have hεS : p.epsS = p.epsOne * (1 + √2 * δ) ^ 2 + 8 * p.SigInvMax / p.cP := by
      simp only [LGPar.epsS, δ]
      ring
    rw [hεS]
    have e1 := abs_le.1 hfx
    have e2 := abs_le.1 hdiff'
    have h4 : 4 * p.SigInvMax / p.cP ≤ 8 * p.SigInvMax / p.cP * ‖(p.run φ σ w z T).S u‖ ^ 2 := by
      have : 4 * p.SigInvMax / p.cP = 4 * (p.SigInvMax / p.cP) := by ring
      have : 8 * p.SigInvMax / p.cP = 8 * (p.SigInvMax / p.cP) := by ring
      nlinarith
    have h5 : p.epsOne * ‖(p.run φ σ w z T).S x‖ ^ 2 ≤
        p.epsOne * ((1 + √2 * δ) ^ 2 * ‖(p.run φ σ w z T).S u‖ ^ 2) := mul_le_mul_of_nonneg_left hxu hε1
    rw [abs_le]
    constructor <;> nlinarith

/-- **Lemma C.2 of the paper on the path**: (S2) and (S1) for every direction, from the stability of the run and the
bounds at the nonzero points of a `1/c_P`-net of the unit ball. -/
theorem sandwich_of_net (hCF : CloudFacts) (hφc : ConvexOn ℝ Set.univ φ) (hφL : LipschitzWith 1 φ)
    (hst : StabRun (anchorPar k d n) φ σ w z) {C : Finset (Euc d)}
    (hCball : ∀ x ∈ C, ‖x‖ ≤ 1) (hCnet : ∀ u : Euc d, ‖u‖ ≤ 1 → ∃ x ∈ C, ‖u - x‖ ≤ 1 / (anchorPar k d n).cP)
    (hS2 : ∀ x ∈ C, x ≠ 0 → ∀ t T, t ≤ T → T ≤ n →
      rhoR (anchorPar k d n) φ σ w z x t ≤ exp (anchorPar k d n).epsTwo * rhoR (anchorPar k d n) φ σ w z x T)
    (hS1 : ∀ x ∈ C, x ≠ 0 → ∀ T ≤ n,
      |rhoR (anchorPar k d n) φ σ w z x T - qR (anchorPar k d n) φ σ w z T x| ≤
        (anchorPar k d n).epsOne * rhoR (anchorPar k d n) φ σ w z x T) :
    Sandwich (anchorPar k d n) φ σ w z := by
  set p := anchorPar k d n
  have hunit := fun u (hu : ‖u‖ = 1) => hb.unit_sandwich hCF hφc hφL hst hCball hCnet hS2 hS1 hu
  have hdec : ∀ v : Euc d, v ≠ 0 → ∃ (c : ℝ) (u : Euc d), ‖u‖ = 1 ∧ v = c • u := by
    intro v hv
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    refine ⟨‖v‖, ‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  refine ⟨fun t T htT hTn v => ?_, fun T hTn v => ?_⟩
  · by_cases hv : v = 0
    · simp [hv]
    · obtain ⟨c, u, hu, rfl⟩ := hdec v hv
      have h := (hunit u hu).1 t T htT hTn
      rw [norm_map_smul_sq, norm_map_smul_sq]
      have := mul_le_mul_of_nonneg_left h (sq_nonneg c)
      linarith
  · by_cases hv : v = 0
    · simp [hv, qR_zero]
    · obtain ⟨c, u, hu, rfl⟩ := hdec v hv
      have h := (hunit u hu).2 T hTn
      rw [norm_map_smul_sq, qR_smul, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have := mul_le_mul_of_nonneg_left h (sq_nonneg c)
      linarith

end Blk

end BcoDim.Width
