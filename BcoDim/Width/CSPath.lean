/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.CSEvents
public import BcoDim.Anchor.Learner.ModBase

@[expose] public section

/-!
# Lemma C.5 of the paper on one path

On a path `(w, z)` of the run of `anchorPar k d n`; `x⋆` a global
minimiser of `φ`, `y` with `‖S_T(y - μ_T)‖ ≤ D₁`, `b = x⋆ - y`. Round `0` reads nothing (`D_0 = 0`), so every sum
runs over the rounds `1 ≤ t < T`.

* `Blk.centreSum_det`: on `ModGood(x⋆)` and the sandwich, with the three random sums bounded (`G_A`, `G_B`,
  Lemma C.4 of the paper) as hypotheses,
  `(η/2) Σ_t ⟨ḡ_t, μ_t - y⟩ ≤ (d/2)‖y‖² + Ξ + (η/2) Σ_t (2 tr M_t + φ(y) - F_t)` (`CentreIneq`, `Ξ = xiCS`).
* `Blk.centreSum_path`: the same on the path of `ω` in a setting, off the events of `G_J`, the mixture, `G_A`, `G_B`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace
open BcoDim.Anchor

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Width

variable {d : ℕ}

/-! ## Round `0` reads nothing -/

section Zero

variable (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (s : LGState d) (w : Euc d) (z : ℝ)

theorem rdD_zero : rdD p φ σ 0 s w z = 0 := by simp [rdD, LGPar.dtrunc]

theorem rdG_zero : rdG p φ σ 0 s w z = 0 := by simp [rdG, rdD_zero]

theorem rdH_zero : rdH p φ σ 0 s w z = 0 := by simp [rdH, rdD_zero]

theorem linA_zero (v : Euc d) : linA p φ σ 0 s v w z = 0 := by simp [linA, rdG_zero, rdH_zero]

theorem quadB_zero (v : Euc d) : quadB p φ σ 0 s v w z = 0 := by simp [quadB, rdG_zero, rdH_zero]

theorem xCl_zero (xs : Euc d) : xCl p φ σ 0 s xs w z = 0 := by simp [xCl, rdD_zero]

theorem uVec_zero : uVec p φ σ 0 s w z = 0 := by simp [uVec, rdH_zero]

end Zero

theorem sum_range_eq_sum_Ico_one' {M : Type*} [AddCommMonoid M] (f : ℕ → M) (h0 : f 0 = 0) (T : ℕ) :
    ∑ t ∈ range T, f t = ∑ t ∈ Ico 1 T, f t := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · rw [sum_range_eq_add_Ico f hT, h0, zero_add]

/-! ## The constants -/

/-- `c₁ = 6 D_max c_P^{-1/4} · 3.31 D₁`, (bias-a) on the focus ball. -/
noncomputable def cOne (p : LGPar d) : ℝ := 6 * p.Dmax * p.cP ^ (-(1 / 4 : ℝ)) * (3.31 * p.D1)

/-- `c₂ = (3.31 D₁)² · min(λ/(2nF_max), λ/(dn), 1/(nΣ_max⁻¹))`, (bias-b) on the focus ball. -/
noncomputable def cTwo (p : LGPar d) : ℝ := (3.31 * p.D1) ^ 2 * biasHRate p

/-- The remainder `Ξ` of Lemma C.5 of the paper: the mean part `n(η/n + η c₁ + (κ/2) c₂)`, `N̄_A`, `n B̄₁`, the noise
`2 D₁ (U_mart + U_J + U_mean)`, the sandwich `2 ε_S D₁²` and the Hessian bias `2 κ n ϱ D₁² rate`. -/
noncomputable def xiCS (p : LGPar d) : ℝ :=
  p.n * (p.eta / p.n + p.eta * cOne p + kap p / 2 * cTwo p) + nA p + p.n * thrB p +
    2 * p.D1 * (uMart p + uJ p + uMn p) + 2 * p.epsS * p.D1 ^ 2 +
    2 * kap p * p.n * rhoS p * p.D1 ^ 2 * biasHRate p

/-- The conclusion of Lemma C.5 of the paper at the horizon `T` and the point `y`, on the path `(w, z)`:
`(η/2) Σ_{1 ≤ t < T} ⟨ḡ_t, μ_t - y⟩ ≤ (d/2)‖y‖² + Ξ + (η/2) Σ_{1 ≤ t < T} (2 tr M_t + φ(y) - F_t)`. -/
def CentreIneq (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) (T : ℕ) (y : Euc d) : Prop :=
  p.eta / 2 * ∑ t ∈ Ico 1 T, ⟪cloudGrad φ (p.run φ σ w z t), (p.run φ σ w z t).mu - y⟫ ≤
    d / 2 * ‖y‖ ^ 2 + xiCS p +
      p.eta / 2 * ∑ t ∈ Ico 1 T, (2 * trL (cloudM φ (p.run φ σ w z t)) + φ y - cloudMean φ (p.run φ σ w z t))

theorem rhoS_nonneg (p : LGPar d) : 0 ≤ rhoS p := by unfold rhoS; positivity

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

theorem biasHRate_nonneg : 0 ≤ biasHRate (anchorPar k d n) := by
  have := hb.lam_pos
  have := hb.n_pos
  have := hb.Fmax_pos
  have := hb.d_pos
  have := hb.SigInvMax_pos
  unfold biasHRate
  simp only [anchorPar_n]
  exact le_min (by positivity) (le_min (by positivity) (by positivity))

theorem epsS_nonneg : 0 ≤ (anchorPar k d n).epsS := by
  have := hb.epsB_nonneg
  have : 0 ≤ (anchorPar k d n).kap := hb.kap_pos.le
  have := hb.lam_pos
  have := hb.d_pos
  have := hb.SigInvMax_pos
  have := hb.cP_pos
  unfold LGPar.epsS LGPar.epsOne
  positivity


theorem uSum_nonneg :
    0 ≤ uMart (anchorPar k d n) + uJ (anchorPar k d n) + uMn (anchorPar k d n) := by
  have := hb.Dmax_pos
  have := hb.Wmax_pos
  have := hb.eta_pos
  have := hb.kap_pos
  have := hb.lam_pos
  have := hb.D1_pos
  have := hb.n_pos
  have := hb.d_pos
  have hx : 0 ≤ xBar (anchorPar k d n) := by unfold xBar; positivity
  unfold uMart uJ uMn
  positivity

theorem thrB_nonneg : 0 ≤ thrB (anchorPar k d n) := by
  have := hb.eta_pos
  have := hb.Dmax_pos
  have := hb.LP_pos
  have := hb.d_pos
  unfold thrB
  positivity

theorem cOne_nonneg : 0 ≤ cOne (anchorPar k d n) := by
  have := hb.Dmax_pos
  have := hb.cP_pos
  have := hb.D1_pos
  unfold cOne
  positivity

theorem cTwo_nonneg : 0 ≤ cTwo (anchorPar k d n) := by
  have := hb.biasHRate_nonneg
  unfold cTwo
  positivity

/-- (E-pot) at a minimiser: `‖S_t(μ_t - x⋆)‖ < D₁` for `t ≤ n` (`F_r ≥ φ(μ_r) ≥ φ(x⋆)`). -/
theorem alV_lt_D1 {φ : Euc d → ℝ} (hφc : ConvexOn ℝ Set.univ φ) (hφl : LipschitzWith 1 φ) {σ : ℝ}
    {xs : Euc d} (hxs : ∀ x, φ xs ≤ φ x) {w : ℕ → Euc d} {z : ℕ → ℝ}
    (hMG : ModGood (anchorPar k d n) φ σ xs w z) {t : ℕ} (ht : t ≤ n) :
    ‖alV ((anchorPar k d n).run φ σ w z t) xs‖ < (anchorPar k d n).D1 := by
  have h := hMG.2.2 t ht
  have hsum : 0 ≤ (anchorPar k d n).eta *
      ∑ r ∈ range t, (cloudMean φ ((anchorPar k d n).run φ σ w z r) - φ xs) :=
    mul_nonneg hb.eta_pos.le (sum_nonneg fun r _ => sub_nonneg.2 ((hxs _).trans (le_cloudMean hφc hφl _)))
  have hpot : pot ((anchorPar k d n).run φ σ w z t) xs < (anchorPar k d n).Fmax := by linarith
  unfold pot at hpot
  rw [LGPar.D1]
  exact (lt_sqrt (norm_nonneg _)).2 (by unfold alV; linarith)

omit hb in
/-- (S2) in norm: `‖S_t x‖ ≤ ϱ^{1/2} ‖S_T x‖` for `t ≤ T ≤ n`. -/
theorem norm_S_le_of_sandwich {φ : Euc d → ℝ} {σ : ℝ} {w : ℕ → Euc d} {z : ℕ → ℝ}
    (hS : Sandwich (anchorPar k d n) φ σ w z) {t T : ℕ} (htT : t ≤ T) (hT : T ≤ n) (x : Euc d) :
    ‖((anchorPar k d n).run φ σ w z t).S x‖ ≤ √(rhoS (anchorPar k d n)) * ‖((anchorPar k d n).run φ σ w z T).S x‖ := by
  have h := hS.1 t T htT hT x
  rw [← sqrt_sq (norm_nonneg (((anchorPar k d n).run φ σ w z t).S x)),
    ← sqrt_sq (norm_nonneg (((anchorPar k d n).run φ σ w z T).S x)), ← sqrt_mul (rhoS_nonneg _)]
  exact sqrt_le_sqrt h

/-- Step (a): `‖S_T(x⋆ - y)‖ ≤ 2 D₁`, and `y` stays in the focus ball `‖S_t(μ_t - y)‖ ≤ 3.31 D₁` for `t ≤ T`. -/
theorem focus_le {φ : Euc d → ℝ} {σ : ℝ} {w : ℕ → Euc d} {z : ℕ → ℝ} (hS : Sandwich (anchorPar k d n) φ σ w z)
    {xs : Euc d} (hal : ∀ t ≤ n, ‖alV ((anchorPar k d n).run φ σ w z t) xs‖ ≤ (anchorPar k d n).D1)
    {T : ℕ} (hT : T ≤ n) {y : Euc d}
    (hy : ‖((anchorPar k d n).run φ σ w z T).S (y - ((anchorPar k d n).run φ σ w z T).mu)‖ ≤ (anchorPar k d n).D1) :
    ‖((anchorPar k d n).run φ σ w z T).S (xs - y)‖ ≤ 2 * (anchorPar k d n).D1 ∧
      ∀ t ≤ T, ‖((anchorPar k d n).run φ σ w z t).S (((anchorPar k d n).run φ σ w z t).mu - y)‖ ≤
        3.31 * (anchorPar k d n).D1 := by
  have hD1 := hb.D1_pos
  have hbT : ‖((anchorPar k d n).run φ σ w z T).S (xs - y)‖ ≤ 2 * (anchorPar k d n).D1 := by
    have e : xs - y = -((((anchorPar k d n).run φ σ w z T).mu - xs) + (y - ((anchorPar k d n).run φ σ w z T).mu)) := by
      abel
    rw [e, map_neg, norm_neg, map_add]
    have h1 := hal T hT
    unfold alV at h1
    linarith [norm_add_le (((anchorPar k d n).run φ σ w z T).S (((anchorPar k d n).run φ σ w z T).mu - xs))
      (((anchorPar k d n).run φ σ w z T).S (y - ((anchorPar k d n).run φ σ w z T).mu))]
  refine ⟨hbT, fun t htT => ?_⟩
  have hρ0 := rhoS_nonneg (anchorPar k d n)
  have hρ1 := hb.rhoS_le
  have hsq : √(rhoS (anchorPar k d n)) ≤ 1.155 := by
    nlinarith [sq_sqrt hρ0, sqrt_nonneg (rhoS (anchorPar k d n))]
  have e : ((anchorPar k d n).run φ σ w z t).mu - y = (((anchorPar k d n).run φ σ w z t).mu - xs) + (xs - y) := by
    abel
  rw [e, map_add]
  have h1 := hal t (htT.trans hT)
  unfold alV at h1
  have h2 := norm_S_le_of_sandwich hS htT hT (xs - y)
  have h3 : √(rhoS (anchorPar k d n)) * ‖((anchorPar k d n).run φ σ w z T).S (xs - y)‖ ≤
      1.155 * (2 * (anchorPar k d n).D1) :=
    mul_le_mul hsq hbT (norm_nonneg _) (by norm_num)
  linarith [norm_add_le (((anchorPar k d n).run φ σ w z t).S (((anchorPar k d n).run φ σ w z t).mu - xs))
    (((anchorPar k d n).run φ σ w z t).S (xs - y))]

/-- **Lemma C.5 of the paper** on one path, the three random sums bounded by hypothesis: `G_A` (`hA`), `G_B` (`hB`) and
Lemma C.4 of the paper (`hU`). -/
theorem centreSum_det (hBA : BiasAN) (hBB : BiasBN) (hFY : FocusY) {φ : Euc d → ℝ} (hφ : Continuous φ)
    (hφc : ConvexOn ℝ Set.univ φ) (hφl : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {xs : Euc d}
    (hxs : ∀ x, φ xs ≤ φ x) {w : ℕ → Euc d} {z : ℕ → ℝ} {N : NoiseSeq} (hN : N ∈ noiseN3)
    (hMG : ModGood (anchorPar k d n) φ σ xs w z) (hS : Sandwich (anchorPar k d n) φ σ w z) {T : ℕ} (hT : T ≤ n)
    (hA : ∑ t ∈ Ico 1 T, (linA (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) xs (w t) (z t) -
        linAbar (anchorPar k d n) φ σ (N t) t ((anchorPar k d n).run φ σ w z t) xs) ≤ nA (anchorPar k d n))
    (hB : ∀ t ∈ Ico 1 T,
      quadB (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) xs (w t) (z t) ≤ thrB (anchorPar k d n))
    {y : Euc d}
    (hy : ‖((anchorPar k d n).run φ σ w z T).S (y - ((anchorPar k d n).run φ σ w z T).mu)‖ ≤ (anchorPar k d n).D1)
    (hU : ⟪∑ t ∈ Ico 1 T,
        ((xCl (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) xs (w t) (z t) -
            ∫ q, xCl (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) xs q.1 q.2 ∂(nuN d (N t))) +
          ∫ q, uVec (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) q.1 q.2 ∂(nuN d (N t))), xs - y⟫ ≤
      2 * (anchorPar k d n).D1 * (uMart (anchorPar k d n) + uJ (anchorPar k d n) + uMn (anchorPar k d n))) :
    CentreIneq (anchorPar k d n) φ σ w z T y := by
  have hD1 := hb.D1_pos
  have he := hb.eta_pos
  have hk := hb.kap_pos
  have hl := hb.lam_pos
  have hDm := hb.Dmax_pos
  have hWm := hb.Wmax_pos
  have hnR := hb.n_pos
  have hρ0 := rhoS_nonneg (anchorPar k d n)
  have hrate := hb.biasHRate_nonneg
  have hεS := hb.epsS_nonneg
  have hthr := hb.thrB_nonneg
  have hc1 := hb.cOne_nonneg
  have hc2 := hb.cTwo_nonneg
  have hal : ∀ t ≤ n, ‖alV ((anchorPar k d n).run φ σ w z t) xs‖ ≤ (anchorPar k d n).D1 :=
    fun t ht => (hb.alV_lt_D1 hφc hφl hxs hMG ht).le
  obtain ⟨hbT, hfoc⟩ := hb.focus_le hS hal hT hy
  have hSA : ∀ t x, ((anchorPar k d n).run φ σ w z t).S (((anchorPar k d n).run φ σ w z t).A x) = x :=
    fun t => hb.run_SA φ σ w z t
  have hcard : ((Ico 1 T).card : ℝ) ≤ n := by
    rw [Nat.card_Ico]
    exact_mod_cast (Nat.sub_le T 1).trans hT
  have hbT2 : ‖((anchorPar k d n).run φ σ w z T).S (xs - y)‖ ^ 2 ≤ 4 * (anchorPar k d n).D1 ^ 2 := by
    nlinarith [norm_nonneg (((anchorPar k d n).run φ σ w z T).S (xs - y))]
  -- (d) the potential telescopes from `Ψ_0(y) = (d/2)‖y‖²` and stays nonnegative
  have htel := hb.pot_run_eq φ σ w z T y
  rw [sum_range_eq_sum_Ico_one' (fun t =>
      linA (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) y (w t) (z t) +
        quadB (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) y (w t) (z t))
      (by simp only [linA_zero, quadB_zero, add_zero]) T] at htel
  have hpot0 : pot ((anchorPar k d n).run φ σ w z 0) y = d / 2 * ‖y‖ ^ 2 := hb.pot_init y
  have hpotT : 0 ≤ pot ((anchorPar k d n).run φ σ w z T) y := by unfold pot; positivity
  -- (D2) round by round
  have hsplit : ∑ t ∈ Ico 1 T, (linA (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) y (w t) (z t) +
        quadB (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) y (w t) (z t)) =
      ∑ t ∈ Ico 1 T, linAbar (anchorPar k d n) φ σ (N t) t ((anchorPar k d n).run φ σ w z t) y +
      ∑ t ∈ Ico 1 T, (linA (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) xs (w t) (z t) -
        linAbar (anchorPar k d n) φ σ (N t) t ((anchorPar k d n).run φ σ w z t) xs) +
      ∑ t ∈ Ico 1 T, quadB (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) xs (w t) (z t) +
      ∑ t ∈ Ico 1 T, ⟪(xCl (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) xs (w t) (z t) -
            ∫ q, xCl (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) xs q.1 q.2 ∂(nuN d (N t))) +
          ∫ q, uVec (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) q.1 q.2 ∂(nuN d (N t)), xs - y⟫ +
      ∑ t ∈ Ico 1 T, kap (anchorPar k d n) / 2 *
        (⟪xs - y, rdH (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) (w t) (z t) (xs - y)⟫ -
          ⟪xs - y, meanHN (anchorPar k d n) φ σ (N t) t ((anchorPar k d n).run φ σ w z t) (xs - y)⟫) := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    have htn : t ≤ n := (mem_Ico.1 ht).2.le.trans hT
    exact round_split (anchorPar k d n) σ (N t) t xs (hSA t) hDm.le hWm.le hk.le hl.le he.le (hal t htn) hφ y
      (w t) (z t)
  rw [sum_inner] at hU
  -- (b) the mean part, by the focus lemma and the biases
  have hmean : ∀ t ∈ Ico 1 T, linAbar (anchorPar k d n) φ σ (N t) t ((anchorPar k d n).run φ σ w z t) y ≤
      -(anchorPar k d n).eta / 2 *
          ⟪cloudGrad φ ((anchorPar k d n).run φ σ w z t), ((anchorPar k d n).run φ σ w z t).mu - y⟫ +
        (anchorPar k d n).eta / 2 * (2 * trL (cloudM φ ((anchorPar k d n).run φ σ w z t)) + φ y -
          cloudMean φ ((anchorPar k d n).run φ σ w z t)) +
        ((anchorPar k d n).eta / n + (anchorPar k d n).eta * cOne (anchorPar k d n) +
          kap (anchorPar k d n) / 2 * cTwo (anchorPar k d n)) := by
    intro t ht
    obtain ⟨ht1, htT⟩ := mem_Ico.1 ht
    have htn : t ≤ n := htT.le.trans hT
    have hst := hMG.1 t htn
    have hstC := hMG.2.1 t ht1 htn
    have hf := hfoc t htT.le
    have hFoc := hFY k hb.valid d n hb.one_le_d hb.two_le_n hb.size φ hφc hφl _ (hSA t) hst y hf
    have hbA := hBA k hb.valid d n hb.one_le_d hb.two_le_n hb.size φ hφc hφl σ hσ0 hσ1 (N t) (hN t) t ht1 _ (hSA t)
      hst hstC
      (((anchorPar k d n).run φ σ w z t).mu - y)
    have hbB := hBB k hb.valid d n hb.one_le_d hb.two_le_n hb.size φ hφc hφl σ hσ0 hσ1 (N t) (hN t) t ht1 _ (hSA t)
      hst hstC
      (((anchorPar k d n).run φ σ w z t).mu - y)
    have hcA : |⟪((anchorPar k d n).run φ σ w z t).mu - y,
        biasGN (anchorPar k d n) φ σ (N t) t ((anchorPar k d n).run φ σ w z t)⟫| ≤ cOne (anchorPar k d n) := by
      refine hbA.trans ?_
      unfold cOne
      have h6 : 0 ≤ 6 * (anchorPar k d n).Dmax * (anchorPar k d n).cP ^ (-(1 / 4 : ℝ)) := by
        have := hb.cP_pos
        positivity
      exact mul_le_mul_of_nonneg_left hf h6
    have hcB : |⟪((anchorPar k d n).run φ σ w z t).mu - y, biasHN (anchorPar k d n) φ σ (N t) t
        ((anchorPar k d n).run φ σ w z t) (((anchorPar k d n).run φ σ w z t).mu - y)⟫| ≤ cTwo (anchorPar k d n) := by
      refine hbB.trans ?_
      unfold cTwo
      have h0 := norm_nonneg (((anchorPar k d n).run φ σ w z t).S (((anchorPar k d n).run φ σ w z t).mu - y))
      have hsq : ‖((anchorPar k d n).run φ σ w z t).S (((anchorPar k d n).run φ σ w z t).mu - y)‖ ^ 2 ≤
          (3.31 * (anchorPar k d n).D1) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hsq hrate
    have h := linAbar_le (anchorPar k d n) σ (N t) t _ hDm.le hl.le he.le kap_eq hφ y hFoc hcA hcB
    refine h.trans (le_of_eq ?_)
    ring
  have hmeanSum := sum_le_sum hmean
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul] at hmeanSum
  have hcn := mul_le_mul_of_nonneg_right hcard (show 0 ≤ (anchorPar k d n).eta / n +
    (anchorPar k d n).eta * cOne (anchorPar k d n) + kap (anchorPar k d n) / 2 * cTwo (anchorPar k d n) by positivity)
  -- (c) `G_B`
  have hBsum := sum_le_sum hB
  rw [sum_const, nsmul_eq_mul] at hBsum
  have hBn := mul_le_mul_of_nonneg_right hcard hthr
  -- (c) the Hessian term: `κ Σ ⟨b, H_t b⟩` telescopes, `Ĥ = λH̄ - E₂`, (S1) and (bias-b)
  have hH1 : ∑ t ∈ Ico 1 T, kap (anchorPar k d n) *
        ⟪xs - y, rdH (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) (w t) (z t) (xs - y)⟫ =
      ‖((anchorPar k d n).run φ σ w z T).S (xs - y)‖ ^ 2 - ‖((anchorPar k d n).run φ σ w z 0).S (xs - y)‖ ^ 2 := by
    rw [← sum_range_eq_sum_Ico_one' (fun t => kap (anchorPar k d n) *
        ⟪xs - y, rdH (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) (w t) (z t) (xs - y)⟫)
      (by simp only [rdH_zero, zero_apply, inner_zero_right, mul_zero]) T]
    rw [sum_congr rfl fun t _ => hb.kap_inner_rdH_run φ σ w z t (xs - y)]
    exact sum_range_sub (fun t => ‖((anchorPar k d n).run φ σ w z t).S (xs - y)‖ ^ 2) T
  have hH2 : ∀ t, ⟪xs - y, meanHN (anchorPar k d n) φ σ (N t) t ((anchorPar k d n).run φ σ w z t) (xs - y)⟫ =
      (anchorPar k d n).lam * ⟪xs - y, cloudHess φ ((anchorPar k d n).run φ σ w z t) (xs - y)⟫ -
        ⟪xs - y, biasHN (anchorPar k d n) φ σ (N t) t ((anchorPar k d n).run φ σ w z t) (xs - y)⟫ := by
    intro t
    rw [biasHN, sub_apply, smul_apply, inner_sub_right, real_inner_smul_right]
    ring
  have hHess : ∑ t ∈ Ico 1 T, kap (anchorPar k d n) / 2 *
        (⟪xs - y, rdH (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) (w t) (z t) (xs - y)⟫ -
          ⟪xs - y, meanHN (anchorPar k d n) φ σ (N t) t ((anchorPar k d n).run φ σ w z t) (xs - y)⟫) =
      1 / 2 * ∑ t ∈ Ico 1 T, kap (anchorPar k d n) *
          ⟪xs - y, rdH (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) (w t) (z t) (xs - y)⟫ -
        kap (anchorPar k d n) * (anchorPar k d n).lam / 2 *
          ∑ t ∈ Ico 1 T, ⟪xs - y, cloudHess φ ((anchorPar k d n).run φ σ w z t) (xs - y)⟫ +
        kap (anchorPar k d n) / 2 *
          ∑ t ∈ Ico 1 T, ⟪xs - y, biasHN (anchorPar k d n) φ σ (N t) t ((anchorPar k d n).run φ σ w z t) (xs - y)⟫ := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [hH2 t]
    ring
  have hE2 : ∀ t ∈ Ico 1 T,
      ⟪xs - y, biasHN (anchorPar k d n) φ σ (N t) t ((anchorPar k d n).run φ σ w z t) (xs - y)⟫ ≤
        rhoS (anchorPar k d n) * (4 * (anchorPar k d n).D1 ^ 2) * biasHRate (anchorPar k d n) := by
    intro t ht
    obtain ⟨ht1, htT⟩ := mem_Ico.1 ht
    have htn : t ≤ n := htT.le.trans hT
    have hbB := hBB k hb.valid d n hb.one_le_d hb.two_le_n hb.size φ hφc hφl σ hσ0 hσ1 (N t) (hN t) t ht1 _ (hSA t)
      (hMG.1 t htn) (hMG.2.1 t ht1 htn) (xs - y)
    have h3 : ‖((anchorPar k d n).run φ σ w z t).S (xs - y)‖ ^ 2 ≤
        rhoS (anchorPar k d n) * (4 * (anchorPar k d n).D1 ^ 2) :=
      (hS.1 t T htT.le hT (xs - y)).trans (mul_le_mul_of_nonneg_left hbT2 hρ0)
    exact (le_abs_self _).trans (hbB.trans (mul_le_mul_of_nonneg_right h3 hrate))
  have hE2sum := sum_le_sum hE2
  rw [sum_const, nsmul_eq_mul] at hE2sum
  have hE2n := mul_le_mul_of_nonneg_right hcard
    (show 0 ≤ rhoS (anchorPar k d n) * (4 * (anchorPar k d n).D1 ^ 2) * biasHRate (anchorPar k d n) by positivity)
  have hE2k := mul_le_mul_of_nonneg_left (hE2sum.trans hE2n) (show 0 ≤ kap (anchorPar k d n) / 2 by positivity)
  have hS1 := (abs_le.1 (hS.2 T hT (xs - y))).2
  unfold qR at hS1
  rw [wRead_eq] at hS1
  have hεA := mul_le_mul_of_nonneg_left hbT2 hεS
  -- (d) the sum
  unfold CentreIneq xiCS
  simp only [anchorPar_n]
  linarith [htel, hsplit, hpotT, hpot0, hmeanSum, hcn, hA, hBsum, hBn, hU, hHess, hH1, hS1, hεA, hE2k]

end Blk

end BcoDim.Width
