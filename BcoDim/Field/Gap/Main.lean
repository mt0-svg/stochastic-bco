/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Spec.Gap
public import BcoDim.Field.Gap.Net
public import BcoDim.Field.Gap.FminMeas
public import BcoDim.Lib.Probability.MaxSubG
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Lemma "Regret and bill"

`gapSpec : GapSpec` (BcoDim/Field/Spec/Gap.lean): for `D ≥ 1`, `n ≥ 1` and every random loss,
`0 ≤ n f⋆ - 𝔼 min_{x ∈ B^D} Σ_{t < n} l_t(x) ≤ 4 (D n log(2Dn))^{1/2}`.

* Lower bound: the minimum is at most the value at a minimiser `x°` of the mean loss `f`, whose mean is `n f(x°)`.
* Upper bound: with `N` a net of the ball of mesh `ε = n^{-1/2}` (`exists_net_ball`), every point of the ball is
  within `ε` of `N`, the losses are `1`-Lipschitz, so `min_x Σ_t l_t(x) ≥ min_{y ∈ N} Σ_t l_t(y) - nε`, and
  `n f⋆ - min_{y ∈ N} Σ_t l_t(y) ≤ max_{y ∈ N} S_y` with `S_y = Σ_t (f(y) - l_t(y))`. Each `S_y` is a sum of `n`
  independent centred variables in intervals of length `1`, so `n/4`-subgaussian (Hoeffding's lemma), and
  `𝔼 max_{y ∈ N} S_y ≤ (n log|N| / 2)^{1/2}` (`integral_sup'_le_of_subG`). With `log|N| ≤ 2 D log(2Dn)` the gap is at
  most `(D n log(2Dn))^{1/2} + √n ≤ 4 (D n log(2Dn))^{1/2}`.
-/

namespace BcoDim.Field

open MeasureTheory ProbabilityTheory Real

section Loss

variable {D : ℕ} {Θ : Type} [MeasurableSpace Θ] {L : Θ → (Fin D → ℝ) → ℝ}

/-- The squared Euclidean distance is at most `D` times the square of the sup distance. -/
lemma dot_sub_self_le (x y : Fin D → ℝ) : (x - y) ⬝ᵥ (x - y) ≤ D * ‖x - y‖ ^ 2 := by
  rw [dotProduct]
  calc ∑ i, (x - y) i * (x - y) i ≤ ∑ _i : Fin D, ‖x - y‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := norm_le_pi_norm (x - y) i
        rw [Real.norm_eq_abs] at h
        nlinarith [abs_nonneg ((x - y) i), sq_abs ((x - y) i)]
    _ = D * ‖x - y‖ ^ 2 := by simp

/-- A function `1`-Lipschitz on the ball for the Euclidean distance is continuous on it. -/
lemma continuousOn_of_euclid_lip {g : (Fin D → ℝ) → ℝ}
    (hg : ∀ x ∈ ball D, ∀ y ∈ ball D, |g x - g y| ≤ √((x - y) ⬝ᵥ (x - y))) : ContinuousOn g (ball D) := by
  have hlip : LipschitzOnWith ⟨√(D : ℝ), Real.sqrt_nonneg _⟩ g (ball D) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, dist_eq_norm]
    refine (hg x hx y hy).trans ?_
    show √((x - y) ⬝ᵥ (x - y)) ≤ √(D : ℝ) * ‖x - y‖
    rw [← Real.sqrt_sq (norm_nonneg (x - y)), ← Real.sqrt_mul (Nat.cast_nonneg D)]
    exact Real.sqrt_le_sqrt (dot_sub_self_le x y)
  exact hlip.continuousOn

variable (hL : FieldLoss D L)
include hL

lemma fieldLoss_mem_Icc (θ : Θ) {x : Fin D → ℝ} (hx : x ∈ ball D) : L θ x ∈ Set.Icc (0 : ℝ) 1 :=
  (hL.2 θ).2 x hx

lemma fieldLoss_lip (θ : Θ) {x y : Fin D → ℝ} (hx : x ∈ ball D) (hy : y ∈ ball D) :
    |L θ x - L θ y| ≤ √((x - y) ⬝ᵥ (x - y)) :=
  (hL.2 θ).1.2 x hx y hy

lemma fieldLoss_continuousOn (θ : Θ) : ContinuousOn (L θ) (ball D) :=
  continuousOn_of_euclid_lip fun _ hx _ hy => fieldLoss_lip hL θ hx hy

lemma integrable_fieldLoss (P : ProbabilityMeasure Θ) {x : Fin D → ℝ} (hx : x ∈ ball D) :
    Integrable (fun θ => L θ x) (P : Measure Θ) :=
  Integrable.of_mem_Icc 0 1 (hL.1 x hx).aemeasurable
    (Filter.Eventually.of_forall fun θ => fieldLoss_mem_Icc hL θ hx)

lemma meanL_mem_Icc (P : ProbabilityMeasure Θ) {x : Fin D → ℝ} (hx : x ∈ ball D) :
    meanL P L x ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact integral_nonneg fun θ => (fieldLoss_mem_Icc hL θ hx).1
  · calc meanL P L x ≤ ∫ _θ, (1 : ℝ) ∂(P : Measure Θ) :=
          integral_mono (integrable_fieldLoss hL P hx) (integrable_const 1)
            fun θ => (fieldLoss_mem_Icc hL θ hx).2
      _ = 1 := by simp

lemma meanL_lip (P : ProbabilityMeasure Θ) {x y : Fin D → ℝ} (hx : x ∈ ball D) (hy : y ∈ ball D) :
    |meanL P L x - meanL P L y| ≤ √((x - y) ⬝ᵥ (x - y)) := by
  rw [meanL, meanL, ← integral_sub (integrable_fieldLoss hL P hx) (integrable_fieldLoss hL P hy)]
  calc |∫ θ, (L θ x - L θ y) ∂(P : Measure Θ)| ≤ ∫ θ, |L θ x - L θ y| ∂(P : Measure Θ) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _θ, √((x - y) ⬝ᵥ (x - y)) ∂(P : Measure Θ) :=
        integral_mono ((integrable_fieldLoss hL P hx).sub (integrable_fieldLoss hL P hy)).abs
          (integrable_const _) fun θ => fieldLoss_lip hL θ hx hy
    _ = √((x - y) ⬝ᵥ (x - y)) := by simp

lemma meanL_continuousOn (P : ProbabilityMeasure Θ) : ContinuousOn (meanL P L) (ball D) :=
  continuousOn_of_euclid_lip fun _ hx _ hy => meanL_lip hL P hx hy

end Loss

/-- `fmin` of a function bounded below by `0` on the ball is at most its value at a point of the ball. -/
lemma fmin_le_of_nonneg {D : ℕ} {g : (Fin D → ℝ) → ℝ} (hg : ∀ x ∈ ball D, 0 ≤ g x) {x : Fin D → ℝ}
    (hx : x ∈ ball D) : fmin D g ≤ g x :=
  csInf_le ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact hg y hy⟩ ⟨x, hx, rfl⟩

/-- `fmin` is at least every lower bound of the function on the ball. -/
lemma le_fmin {D : ℕ} {g : (Fin D → ℝ) → ℝ} {c : ℝ} (hg : ∀ x ∈ ball D, c ≤ g x) : c ≤ fmin D g :=
  le_csInf ⟨g 0, 0, (zero_mem_ball D), rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hg y hy)

/-- The arithmetic of the bound: `(n/2 · 2D log(2Dn))^{1/2} + √n ≤ 4 (D n log(2Dn))^{1/2}` and the size of the net. -/
lemma gap_arith {D n : ℕ} (hD : 1 ≤ D) (hn : 1 ≤ n) {K : ℝ}
    (hK : K ≤ D * log (2 * √(D : ℝ) / (1 / √(n : ℝ)) + 2)) :
    √(2 * ((n : ℝ) / 4) * K) + n * (1 / √(n : ℝ)) ≤ 4 * √((D : ℝ) * n * log (2 * D * n)) := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hDn : (1 : ℝ) ≤ D * n := by nlinarith
  have hlog2 : 0 < log (2 * D * n) := Real.log_pos (by nlinarith)
  -- the net's log size: 2 √(Dn) + 2 ≤ 4 (Dn)² = (2Dn)², so its log is at most 2 log(2Dn)
  have hs : 2 * √(D : ℝ) / (1 / √(n : ℝ)) + 2 = 2 * √((D : ℝ) * n) + 2 := by
    rw [Real.sqrt_mul (by linarith : (0 : ℝ) ≤ D)]; field_simp
  have hsq : √((D : ℝ) * n) ≤ D * n := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hDn2 : (D : ℝ) * n ≤ ((D : ℝ) * n) ^ 2 := by nlinarith
  have hlogN : log (2 * √(D : ℝ) / (1 / √(n : ℝ)) + 2) ≤ 2 * log (2 * D * n) := by
    rw [hs]
    calc log (2 * √((D : ℝ) * n) + 2) ≤ log ((2 * D * n) ^ 2) :=
          Real.log_le_log (by positivity) (by nlinarith)
      _ = 2 * log (2 * D * n) := by rw [Real.log_pow]; norm_num
  have hK2 : K ≤ 2 * D * log (2 * D * n) := by nlinarith
  have h1 : √(2 * ((n : ℝ) / 4) * K) ≤ √((D : ℝ) * n * log (2 * D * n)) :=
    Real.sqrt_le_sqrt (by nlinarith)
  -- √n ≤ 2 (D n log(2Dn))^{1/2}, as 1 ≤ 4 D log(2Dn) (log 2 ≥ 1/2)
  have hl2 : (1 / 4 : ℝ) < log (2 * D * n) := by
    have h2 : log 2 ≤ log (2 * D * n) := Real.log_le_log (by norm_num) (by nlinarith)
    have h3 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h3
    linarith
  have h2 : (n : ℝ) * (1 / √(n : ℝ)) ≤ 2 * √((D : ℝ) * n * log (2 * D * n)) := by
    have e : (n : ℝ) * (1 / √(n : ℝ)) = √(n : ℝ) := by
      field_simp; rw [Real.sq_sqrt hn0.le]
    have h4 : √(4 * ((D : ℝ) * n * log (2 * D * n))) = 2 * √((D : ℝ) * n * log (2 * D * n)) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      congr 1
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [e, ← h4]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h3 : 0 ≤ √((D : ℝ) * n * log (2 * D * n)) := Real.sqrt_nonneg _
  linarith

/-- **Lemma "Regret and bill".** -/
theorem gapSpec : GapSpec := by
  intro D hD n hn Θ mΘ P L hL
  classical
  set μn : Measure (Fin n → Θ) := Measure.pi fun _ : Fin n => (P : Measure Θ) with hμn
  set f : (Fin D → ℝ) → ℝ := meanL P L with hf
  set g : (Fin n → Θ) → (Fin D → ℝ) → ℝ := fun θ x => ∑ t : Fin n, L (θ t) x with hg
  set F : (Fin n → Θ) → ℝ := fun θ => fmin D (g θ) with hF
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- facts on the sums of the losses
  have hg_mem : ∀ θ, ∀ x ∈ ball D, 0 ≤ g θ x ∧ g θ x ≤ n := by
    intro θ x hx
    constructor
    · exact Finset.sum_nonneg fun t _ => (fieldLoss_mem_Icc hL (θ t) hx).1
    · calc g θ x ≤ ∑ _t : Fin n, (1 : ℝ) := Finset.sum_le_sum fun t _ => (fieldLoss_mem_Icc hL (θ t) hx).2
        _ = n := by simp
  have hg_meas : ∀ x ∈ ball D, Measurable fun θ => g θ x := fun x hx =>
    Finset.measurable_sum _ fun t _ => (hL.1 x hx).comp (measurable_pi_apply t)
  have hg_cont : ∀ θ, ContinuousOn (g θ) (ball D) := fun θ =>
    continuousOn_finsetSum _ fun t _ => fieldLoss_continuousOn hL (θ t)
  have hF_meas : Measurable F := measurable_fmin g hg_meas hg_cont
  have hF_mem : ∀ θ, F θ ∈ Set.Icc (0 : ℝ) n := fun θ =>
    ⟨le_fmin fun x hx => (hg_mem θ x hx).1,
      (fmin_le_of_nonneg (fun x hx => (hg_mem θ x hx).1) (zero_mem_ball D)).trans (hg_mem θ 0 (zero_mem_ball D)).2⟩
  have hF_int : Integrable F μn :=
    Integrable.of_mem_Icc 0 n hF_meas.aemeasurable (Filter.Eventually.of_forall hF_mem)
  -- the coordinates: their integrals against `μn` are those against `P`
  have hcoord : ∀ (t : Fin n) {x : Fin D → ℝ}, x ∈ ball D → ∫ θ, L (θ t) x ∂μn = f x := by
    intro t x hx
    exact integral_comp_eval (μ := fun _ : Fin n => (P : Measure Θ)) (f := fun θ' => L θ' x)
      (hL.1 x hx).aestronglyMeasurable
  have hcoord_int : ∀ (t : Fin n) {x : Fin D → ℝ}, x ∈ ball D → Integrable (fun θ => L (θ t) x) μn :=
    fun t x hx => Integrable.of_mem_Icc 0 1 ((hL.1 x hx).comp (measurable_pi_apply t)).aemeasurable
      (Filter.Eventually.of_forall fun θ => fieldLoss_mem_Icc hL (θ t) hx)
  have hf_mem : ∀ x ∈ ball D, f x ∈ Set.Icc (0 : ℝ) 1 := fun x hx => meanL_mem_Icc hL P hx
  -- a minimiser of the mean loss
  obtain ⟨xo, hxo, hmin⟩ := (isCompact_ball D).exists_isMinOn ⟨0, (zero_mem_ball D)⟩ (meanL_continuousOn hL P)
  have hfmin : fmin D f = f xo :=
    IsLeast.csInf_eq ⟨⟨xo, hxo, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
  refine ⟨?_, ?_⟩
  · -- the lower bound
    have hle : ∫ θ, F θ ∂μn ≤ ∫ θ, g θ xo ∂μn :=
      integral_mono hF_int (integrable_finsetSum _ fun t _ => hcoord_int t hxo)
        fun θ => fmin_le_of_nonneg (fun x hx => (hg_mem θ x hx).1) hxo
    have heq : ∫ θ, g θ xo ∂μn = n * f xo := by
      simp only [hg]
      rw [integral_finsetSum _ fun t _ => hcoord_int t hxo]
      simp [hcoord _ hxo]
    unfold gapL
    rw [← hf, hfmin]
    linarith
  · -- the upper bound
    set ε : ℝ := 1 / √(n : ℝ) with hε
    have hε0 : 0 < ε := by positivity
    obtain ⟨N, hNball, hNcov, hNcard⟩ := exists_net_ball D hD ε hε0
    have hNne : N.Nonempty := by
      obtain ⟨y, hy, -⟩ := hNcov 0 (zero_mem_ball D)
      exact ⟨y, hy⟩
    -- the sums `S_y`
    set S : (Fin D → ℝ) → (Fin n → Θ) → ℝ := fun y θ => ∑ t : Fin n, (f y - L (θ t) y) with hS
    have hSsub : ∀ y ∈ N, HasSubgaussianMGF (S y) (∑ _t : Fin n, (1 / 4 : NNReal)) μn := by
      intro y hy
      have hyb := hNball y hy
      have hind : iIndepFun (fun (t : Fin n) (θ : Fin n → Θ) => (fun θ' : Θ => f y - L θ' y) (θ t)) μn :=
        iIndepFun_pi (μ := fun _ : Fin n => (P : Measure Θ)) fun t =>
          (measurable_const.sub (hL.1 y hyb)).aemeasurable
      refine HasSubgaussianMGF.sum_of_iIndepFun hind fun t _ => ?_
      have hX : HasSubgaussianMGF (fun θ : Fin n → Θ => f y - L (θ t) y)
          ((‖f y - (f y - 1)‖₊ / 2) ^ 2) μn := by
        refine hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
          (measurable_const.sub ((hL.1 y hyb).comp (measurable_pi_apply t))).aemeasurable
          (Filter.Eventually.of_forall fun θ => ?_) ?_
        · have h := fieldLoss_mem_Icc hL (θ t) hyb
          exact ⟨by linarith [h.2], by linarith [h.1]⟩
        · rw [integral_sub (integrable_const _) (hcoord_int t hyb), hcoord t hyb]
          simp
      have hc : ((‖f y - (f y - 1)‖₊ / 2) ^ 2 : NNReal) = 1 / 4 := by
        ext; simp; norm_num
      rwa [hc] at hX
    have hcsum : (∑ _t : Fin n, (1 / 4 : NNReal)) = ((n : NNReal) / 4) := by
      simp [Finset.sum_const, div_eq_mul_inv]
    rw [hcsum] at hSsub
    obtain ⟨hMint, hMle⟩ := BcoDim.Lib.Probability.integral_sup'_le_of_subG N hNne hSsub
    -- the pointwise bound
    have hpt : ∀ θ, n * fmin D f - F θ ≤ N.sup' hNne (fun y => S y θ) + n * ε := by
      intro θ
      have key : n * fmin D f - (N.sup' hNne (fun y => S y θ) + n * ε) ≤ F θ := by
        refine le_fmin fun x hx => ?_
        obtain ⟨y, hy, hdist⟩ := hNcov x hx
        have hyb := hNball y hy
        have hgy : g θ y ≤ g θ x + n * ε := by
          have : ∀ t : Fin n, L (θ t) y ≤ L (θ t) x + ε := fun t => by
            have h := fieldLoss_lip hL (θ t) hx hyb
            have := (abs_le.1 (h.trans hdist)).1
            linarith
          calc g θ y ≤ ∑ t : Fin n, (L (θ t) x + ε) := Finset.sum_le_sum fun t _ => this t
            _ = g θ x + n * ε := by simp [hg, Finset.sum_add_distrib]
        have hSy : S y θ = n * f y - g θ y := by
          simp [hS, hg, Finset.sum_sub_distrib]
        have hfy : fmin D f ≤ f y := fmin_le_of_nonneg (fun z hz => (hf_mem z hz).1) hyb
        have hsup : S y θ ≤ N.sup' hNne (fun y => S y θ) := Finset.le_sup' (fun y => S y θ) hy
        nlinarith
      linarith
    -- integrate
    have hint1 : ∫ θ, (n * fmin D f - F θ) ∂μn ≤ ∫ θ, (N.sup' hNne (fun y => S y θ) + n * ε) ∂μn :=
      integral_mono ((integrable_const _).sub hF_int) (hMint.add (integrable_const _)) hpt
    rw [integral_sub (integrable_const _) hF_int, integral_add hMint (integrable_const _)] at hint1
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint1
    -- the size of the net
    have hcard0 : (0 : ℝ) < N.card := by exact_mod_cast hNne.card_pos
    have hKle : Real.log N.card ≤ D * log (2 * √(D : ℝ) / ε + 2) := by
      rw [← Real.log_pow]
      exact Real.log_le_log hcard0 hNcard
    have harith := gap_arith hD hn hKle
    have hcoe : ((n : NNReal) / 4 : NNReal) = ((n : ℝ) / 4 : ℝ) := by simp
    rw [hcoe] at hMle
    unfold gapL
    rw [← hf]
    linarith

end BcoDim.Field
