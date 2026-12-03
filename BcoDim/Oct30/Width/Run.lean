/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Width.Block
public import BcoDim.Oct30.Width.Decomp
public import BcoDim.Oct30.Anchor.Learner.Gauss
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

/-!
# The run of the anchor's learner

Deterministic facts of every path of `A(1/2, d^{1/2})` under `Blk k d n`:

* `|D_t| ≤ D_max`, and `D_t ≠ 0` only when `‖W_t‖ ≤ W_max` (`abs_rdD_le`, `norm_le_Wmax_of_rdD`);
* every step has the square roots it claims (`Blk.stepOK`, from (step): `|c| (1 + ‖w‖²) ≤ ȳ ≤ 1/4`), so `S A = I`
  at every state (`Blk.run_SA`), hence `A S = I` too (`A_S_of_S_A`);
* the potential telescopes: `Ψ_T(v) = Ψ_0(v) + Σ_{t<T} (A_t(v) + B_t(v))` with `Ψ_0(v) = (d/2) |v|²`
  (`Blk.pot_run_eq`, `Blk.pot_init`).

The probability setting: the randomness `U_t = (W_t, Z_t)` of round `t` (`LGSetting.U`), `F (t+1)`-measurable,
independent of `F t`, of law `ν = N(0, I) ⊗ N(0, 1)` (`ν_t = N(0, I) ⊗ ν₀_t` on a setting of the noise class N3,
`LGSettingWN.U`); a frozen increment `(ω, q) ↦ Φ(state_t(ω), q)` is measurable
for `F t ⊗ B` when `Φ` is measurable on the tuple of the state (`measurable_frozen_state`), and the read `D_t` is
(`measurable_rdD_tup`). The projection `⟨W, u⟩` of the exploration vector is `N(0, ‖u‖²)` (`map_inner_gam`).
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace

namespace BcoDim.Oct30.Width

open BcoDim.Oct30.Anchor

variable {d : ℕ}

/-! ## The truncated difference -/

theorem abs_dtrunc_le (p : LGPar d) (hD : 0 ≤ p.Dmax) (t : ℕ) (yprev : ℝ) (w : Euc d) (y : ℝ) :
    |p.dtrunc t yprev w y| ≤ p.Dmax := by
  unfold LGPar.dtrunc
  split_ifs with h0 h1
  · simpa using hD
  · exact h1.1
  · simpa using hD

theorem norm_le_Wmax_of_dtrunc (p : LGPar d) {t : ℕ} {yprev : ℝ} {w : Euc d} {y : ℝ}
    (h : p.dtrunc t yprev w y ≠ 0) : ‖w‖ ≤ p.Wmax := by
  unfold LGPar.dtrunc at h
  split_ifs at h with h0 h1
  · exact absurd rfl h
  · exact h1.2
  · exact absurd rfl h

theorem dtrunc_zero (p : LGPar d) (yprev : ℝ) (w : Euc d) (y : ℝ) : p.dtrunc 0 yprev w y = 0 := by
  simp [LGPar.dtrunc]

theorem abs_rdD_le (p : LGPar d) (hD : 0 ≤ p.Dmax) (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ) (s : LGState d) (w : Euc d)
    (z : ℝ) : |rdD p φ σ t s w z| ≤ p.Dmax :=
  abs_dtrunc_le p hD _ _ _ _

theorem norm_le_Wmax_of_rdD (p : LGPar d) {φ : Euc d → ℝ} {σ : ℝ} {t : ℕ} {s : LGState d} {w : Euc d} {z : ℝ}
    (h : rdD p φ σ t s w z ≠ 0) : ‖w‖ ≤ p.Wmax :=
  norm_le_Wmax_of_dtrunc p h

/-- `S A = I` gives `A S = I` in finite dimension. -/
theorem A_S_of_S_A {s : LGState d} (hSA : ∀ x, s.S (s.A x) = x) (x : Euc d) : s.A (s.S x) = x := by
  have h : (s.S : Euc d →ₗ[ℝ] Euc d) * (s.A : Euc d →ₗ[ℝ] Euc d) = 1 := by
    ext1 y; exact hSA y
  have h' := mul_eq_one_comm.1 h
  exact congrArg (fun f : Euc d →ₗ[ℝ] Euc d => f x) h'

/-! ## Every step is well defined -/

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

/-- `|c| (1 + ‖w‖²) ≤ ȳ` for the coefficient `c = κ λ D` of any step. -/
theorem abs_precCoef_mul_le (t : ℕ) (yprev : ℝ) (w : Euc d) (y : ℝ) :
    |(anchorPar k d n).precCoef ((anchorPar k d n).dtrunc t yprev w y)| * (1 + ‖w‖ ^ 2) ≤
      (anchorPar k d n).ybar := by
  set p := anchorPar k d n
  rw [precCoef_eq]
  simp only [LGPar.ybar, ← kap_eq_LGPar_kap]
  have hk := hb.kap_pos
  have hl := hb.lam_pos
  have hD := hb.Dmax_pos
  set D := p.dtrunc t yprev w y
  by_cases h0 : D = 0
  · rw [h0, mul_zero, abs_zero, zero_mul]
    have := hb.Wmax_pos
    positivity
  · have hw := norm_le_Wmax_of_dtrunc p h0
    have hDle := abs_dtrunc_le p hD.le t yprev w y
    rw [abs_mul, abs_of_pos (mul_pos hk hl)]
    have hw2 : ‖w‖ ^ 2 ≤ p.Wmax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
    calc kap p * p.lam * |D| * (1 + ‖w‖ ^ 2) ≤ kap p * p.lam * p.Dmax * (1 + p.Wmax ^ 2) := by
          gcongr
      _ = kap p * p.lam * p.Dmax * (p.Wmax ^ 2 + 1) := by ring

/-- Every step of the learner has the square roots it claims. -/
theorem stepOK (t : ℕ) (yprev : ℝ) (w : Euc d) (y : ℝ) :
    StepOK ((anchorPar k d n).precCoef ((anchorPar k d n).dtrunc t yprev w y)) w := by
  refine stepOK_of_abs_mul_lt ((hb.abs_precCoef_mul_le t yprev w y).trans_lt ?_)
  have h := hb.ybar_le
  have hd := hb.one_le_d_real
  have : 1 / (4 * (d : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  linarith

/-- `S A = I` at every state of the run. -/
theorem run_SA (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) (t : ℕ) (x : Euc d) :
    ((anchorPar k d n).run φ σ w z t).S (((anchorPar k d n).run φ σ w z t).A x) = x := by
  induction t generalizing x with
  | zero => exact (anchorPar k d n).init_SA hb.sig1_pos.ne' x
  | succ t ih =>
    exact (anchorPar k d n).step_SA ih (hb.stepOK t _ _ _) x

theorem run_AS (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) (t : ℕ) (x : Euc d) :
    ((anchorPar k d n).run φ σ w z t).A (((anchorPar k d n).run φ σ w z t).S x) = x :=
  A_S_of_S_A (hb.run_SA φ σ w z t) x

/-- The potential after round `t` of the run: `Ψ_{t+1}(v) - Ψ_t(v) = A_t(v) + B_t(v)`. -/
theorem pot_run_succ (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) (t : ℕ) (v : Euc d) :
    pot ((anchorPar k d n).run φ σ w z (t + 1)) v - pot ((anchorPar k d n).run φ σ w z t) v =
      linA (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) v (w t) (z t) +
        quadB (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) v (w t) (z t) :=
  pot_step_eq (anchorPar k d n) φ σ t (w t) (z t) (hb.run_SA φ σ w z t) (hb.stepOK t _ _ _) v

/-- The potential telescopes along the run. -/
theorem pot_run_eq (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) (T : ℕ) (v : Euc d) :
    pot ((anchorPar k d n).run φ σ w z T) v = pot ((anchorPar k d n).run φ σ w z 0) v +
      ∑ t ∈ range T, (linA (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) v (w t) (z t) +
        quadB (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) v (w t) (z t)) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ, ← add_assoc, ← ih, ← hb.pot_run_succ]
    ring

/-- The first state: `S₀ = d^{1/2} I`. -/
theorem init_S_apply (x : Euc d) : (anchorPar k d n).init.S x = √(d : ℝ) • x := by
  simp [LGPar.init, hb.sig1_inv]

/-- `Ψ_0(v) = (d/2) |v - x₀|²` with `x₀ = 0`. -/
theorem pot_init (v : Euc d) : pot (anchorPar k d n).init v = d / 2 * ‖v‖ ^ 2 := by
  rw [pot, hb.init_S_apply]
  simp only [LGPar.init, anchorPar_x0, zero_sub, norm_smul, norm_neg, Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _), mul_pow, sq_sqrt hb.d_pos.le]
  ring

/-- The precision after round `t`, as a quadratic form:
`‖S_{t+1} x‖² = ‖S_t x‖² + κ λ D_t (⟨W_t, S_t x⟩² - ‖S_t x‖²)`. -/
theorem norm_run_succ_S_sq (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) (t : ℕ) (x : Euc d) :
    ‖((anchorPar k d n).run φ σ w z (t + 1)).S x‖ ^ 2 = ‖((anchorPar k d n).run φ σ w z t).S x‖ ^ 2 +
      kap (anchorPar k d n) * (anchorPar k d n).lam *
          rdD (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) (w t) (z t) *
        (⟪w t, ((anchorPar k d n).run φ σ w z t).S x⟫ ^ 2 - ‖((anchorPar k d n).run φ σ w z t).S x‖ ^ 2) := by
  have h := (anchorPar k d n).norm_step_S_sq (s := (anchorPar k d n).run φ σ w z t)
    (y := φ (((anchorPar k d n).run φ σ w z t).play (w t)) + σ * z t) (hb.stepOK t _ (w t) _) x
  rw [precCoef_eq] at h
  exact h

end Blk

/-! ## The probability setting -/

/-- The state as a tuple: the carrier of the measurability statements. -/
abbrev Tup (d : ℕ) := Euc d × L d × L d × ℝ

/-- The state of a tuple. -/
def ofTup (x : Tup d) : LGState d := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩

@[simp] theorem ofTup_tup (s : LGState d) : ofTup (LGState.tup s) = s := rfl

namespace LGSettingWN

variable {Ω : Type*} [MeasurableSpace Ω] (G : LGSettingN d Ω)

/-- The randomness of round `t`, `U_t = (W_t, Z_t)`, on a setting of the noise class N3. -/
def U (t : ℕ) (ω : Ω) : Euc d × ℝ := (G.W t ω, G.Z t ω)

theorem measurable_U (t : ℕ) : Measurable[G.F (t + 1)] (U G t) :=
  (G.measW t).prodMk (G.measZ t)

theorem indep_U (t : ℕ) : Indep (G.F t) (MeasurableSpace.comap (U G t) inferInstance) G.P :=
  (G.indep t).symm

theorem map_U (t : ℕ) : G.P.map (U G t) = nuN d (G.N t) := G.law t

theorem law_mem (t : ℕ) : G.N t ∈ subG1Laws := G.hN t

end LGSettingWN

/-- A frozen function of the state before round `t` and the randomness of the round is measurable for `F t ⊗ B`
when the state is `F t`-measurable. -/
theorem measurable_frozen_state {Ω : Type*} {m : MeasurableSpace Ω} {st : Ω → LGState d}
    (hst : Measurable[m] (fun ω => LGState.tup (st ω))) {Φ : Tup d × (Euc d × ℝ) → ℝ} (hΦ : Measurable Φ) :
    Measurable[m.prod inferInstance] (fun x : Ω × (Euc d × ℝ) => Φ (LGState.tup (st x.1), x.2)) := by
  have h1 : Measurable[m.prod inferInstance] (fun x : Ω × (Euc d × ℝ) => (LGState.tup (st x.1), x.2)) :=
    (hst.comp (@measurable_fst Ω (Euc d × ℝ) m _)).prodMk (@measurable_snd Ω (Euc d × ℝ) m _)
  exact hΦ.comp h1

/-- The vector form of `measurable_frozen_state`. -/
theorem measurable_frozen_state_vec {Ω : Type*} {m : MeasurableSpace Ω} {st : Ω → LGState d}
    (hst : Measurable[m] (fun ω => LGState.tup (st ω))) {Φ : Tup d × (Euc d × ℝ) → Euc d} (hΦ : Measurable Φ) :
    Measurable[m.prod inferInstance] (fun x : Ω × (Euc d × ℝ) => Φ (LGState.tup (st x.1), x.2)) := by
  have h1 : Measurable[m.prod inferInstance] (fun x : Ω × (Euc d × ℝ) => (LGState.tup (st x.1), x.2)) :=
    (hst.comp (@measurable_fst Ω (Euc d × ℝ) m _)).prodMk (@measurable_snd Ω (Euc d × ℝ) m _)
  exact hΦ.comp h1

/-- The observation of a round is a continuous function of the tuple and the randomness. -/
theorem continuous_obs_tup {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) :
    Continuous (fun x : Tup d × (Euc d × ℝ) => φ ((ofTup x.1).play x.2.1) + σ * x.2.2) := by
  simp only [ofTup, LGState.play]
  fun_prop

/-- The read `D_t` is a measurable function of the tuple of the state and the randomness of the round. -/
theorem measurable_rdD_tup (p : LGPar d) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (t : ℕ) :
    Measurable (fun x : Tup d × (Euc d × ℝ) => rdD p φ σ t (ofTup x.1) x.2.1 x.2.2) := by
  have hy := continuous_obs_tup hφ σ
  have hprev : Continuous (fun x : Tup d × (Euc d × ℝ) => (ofTup x.1).yprev) := by
    simp only [ofTup]; fun_prop
  have hw : Continuous (fun x : Tup d × (Euc d × ℝ) => x.2.1) := by fun_prop
  unfold rdD LGPar.dtrunc
  by_cases ht : t = 0
  · simp [ht]
  · simp only [ht, ↓reduceIte]
    refine Measurable.ite ?_ (hy.sub hprev).measurable measurable_const
    rw [Set.ofPred_and]
    refine (measurableSet_le (hy.sub hprev).abs.measurable measurable_const).inter ?_
    exact measurableSet_le hw.norm.measurable measurable_const

/-! ## Gaussian projections -/

/-- The projection `⟨W, u⟩` of a standard Gaussian vector has the law of `‖u‖ G`, `G ~ N(0, 1)`. -/
theorem map_inner_gam (u : Euc d) :
    (gam d).map (fun w : Euc d => ⟪w, u⟫) = (gaussianReal 0 1).map (fun g => ‖u‖ * g) := by
  have h1 : (fun w : Euc d => ⟪w, u⟫) = innerSL ℝ u := by
    ext w; simp [real_inner_comm]
  rw [h1, IsGaussian.map_eq_gaussianReal, gaussianReal_map_const_mul, variance_dual_stdGaussian]
  have hm : (gam d)[innerSL ℝ u] = 0 := by
    have := integral_inner_gam u
    simpa [real_inner_comm] using this
  rw [hm, innerSL_apply_norm]
  congr 1
  · simp
  · ext; simp

theorem lintegral_inner_gam {F : ℝ → ENNReal} (hF : Measurable F) (u : Euc d) :
    ∫⁻ w, F ⟪w, u⟫ ∂(gam d) = ∫⁻ g, F (‖u‖ * g) ∂(gaussianReal 0 1) := by
  rw [← lintegral_map hF (by fun_prop), map_inner_gam, lintegral_map hF (by fun_prop)]

theorem integral_inner_gam_comp {F : ℝ → ℝ} (hF : Measurable F) (u : Euc d) :
    ∫ w, F ⟪w, u⟫ ∂(gam d) = ∫ g, F (‖u‖ * g) ∂(gaussianReal 0 1) := by
  rw [← integral_map (by fun_prop) hF.aestronglyMeasurable, map_inner_gam,
    integral_map (by fun_prop) hF.aestronglyMeasurable]

theorem integrable_inner_gam_comp {F : ℝ → ℝ} (hF : Measurable F) (u : Euc d)
    (h : Integrable (fun g => F (‖u‖ * g)) (gaussianReal 0 1)) :
    Integrable (fun w => F ⟪w, u⟫) (gam d) := by
  have h' : Integrable F ((gam d).map (fun w : Euc d => ⟪w, u⟫)) := by
    rw [map_inner_gam]
    exact (integrable_map_measure hF.aestronglyMeasurable (by fun_prop)).2 h
  exact h'.comp_measurable (by fun_prop)

/-- An integral over the randomness of a round of a function of the exploration vector only, for any law `ν₀` of
the noise. -/
theorem lintegral_nu_fstN (ν₀ : ProbabilityMeasure ℝ) {F : Euc d → ENNReal} (hF : Measurable F) :
    ∫⁻ q, F q.1 ∂(nuN d ν₀) = ∫⁻ w, F w ∂(gam d) := by
  change ∫⁻ q, F q.1 ∂((gam d).prod (ν₀ : Measure ℝ)) = _
  rw [lintegral_prod (fun q : Euc d × ℝ => F q.1) (hF.comp measurable_fst).aemeasurable]
  simp

end BcoDim.Oct30.Width
