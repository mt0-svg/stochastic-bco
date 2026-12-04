/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.AntiConc.Gradient
public import BcoDim.Stage.Spec.AntiConc
public import BcoDim.Vendor.AdversarialBco.Poly.GaussConcProof
public import BcoDim.Vendor.AdversarialBco.Poly.PgLemmasProof
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Lemma 5.3 of the paper, item 1

`lemmaAntiConc : LemmaAntiConc` (BcoDim/Stage/Spec/AntiConc.lean), at the gradient map `gh = steinGrad φ s`
(Gradient.lean). With `Δ(W) = φ(y + sW) - φ(y - sW)` and `X = (κ/2) Δ(W) W`:

* `X` is integrable and `E X = s⁻¹ E[φ(y + sW) W] = gh y`, by the symmetry `W ↦ -W` (`integral_pairEst`);
* `Δ` is `2sL`-Lipschitz and centred (`Δ(-W) = -Δ(W)`), so `E Δ⁴ ≤ 3 e² (2sL)⁴`
  (`integral_pow_four_le_of_lip`): the sharp sub-Gaussian bound of the Gaussian concentration for Lipschitz functions
  (BcoDim.Vendor.AdversarialBco, `BcoDim.Vendor.AdversarialBco.Poly.GConc.hasSubgaussianMGF_sub_integral_of_lipschitz_sharp`, through
  `coordIso E`) and `x⁴ ≤ 24 t⁻⁴ (e^{tx} + e^{-tx})` at `t = 2/(2sL)`;
* `E ‖W‖⁴ = n(n + 2) ≤ 3n²` (BcoDim.Vendor.AdversarialBco, `BcoDim.Vendor.AdversarialBco.Poly.gaussMoments`);
* `E ‖X - E X‖² ≤ E ‖X‖² = (κ²/4) E[Δ² ‖W‖²]` and `Δ² ‖W‖² ≤ (λ/2) Δ⁴ + ‖W‖⁴/(2λ)` at `λ = n/(12 s² L²)` give
  `E ‖X - E X‖² ≤ 8.5 n L² = 53.125 C_L² ≤ 75 C_L²` for `L = (5/2) C_L n^{-1/2}` (`e² ≤ 8`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace ENNReal NNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage

open BcoDim.Count

/-- `x⁴ ≤ 24 t⁻⁴ (e^{tx} + e^{-tx})` for `t > 0`. -/
theorem pow_four_le_exp (x : ℝ) {t : ℝ} (ht : 0 < t) :
    x ^ 4 ≤ 24 / t ^ 4 * (Real.exp (t * x) + Real.exp (-(t * x))) := by
  have h1 := Real.pow_div_factorial_le_exp _ (abs_nonneg (t * x)) 4
  have h2 : Real.exp |t * x| ≤ Real.exp (t * x) + Real.exp (-(t * x)) := by
    rcases abs_cases (t * x) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; linarith [Real.exp_pos (-(t * x))]
    · rw [h]; linarith [Real.exp_pos (t * x)]
  have h3 : |t * x| ^ 4 = t ^ 4 * x ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul, mul_pow]
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h3, hf] at h1
  have ht4 : 0 < t ^ 4 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ ht4]
  linarith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `E ‖W‖⁴ = n (n + 2)`. -/
theorem integral_norm_pow_four_std :
    ∫ x, ‖x‖ ^ 4 ∂stdGaussian E = Module.finrank ℝ E * (Module.finrank ℝ E + 2) := by
  have h := integral_isom (coordIso E) (fun y => ‖y‖ ^ 4)
  simp only [LinearIsometryEquiv.norm_map] at h
  rw [h]
  exact (BcoDim.Vendor.AdversarialBco.Poly.gaussMoments _).1

/-- A centred `K`-Lipschitz function of the standard Gaussian has `E F⁴ ≤ 3 e² K⁴`. -/
theorem integral_pow_four_le_of_lip {F : E → ℝ} {K : ℝ} (hK : 0 < K) (hF : ∀ x y, |F x - F y| ≤ K * ‖x - y‖)
    (h0 : ∫ x, F x ∂stdGaussian E = 0) :
    ∫ x, F x ^ 4 ∂stdGaussian E ≤ 3 * Real.exp 2 * K ^ 4 := by
  set T := coordIso E
  set Ft : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := fun z => F (T.symm z) with hFt
  have hlipt : ∀ a b, |Ft a - Ft b| ≤ K * ‖a - b‖ := fun a b => by
    have := hF (T.symm a) (T.symm b)
    rwa [← map_sub, LinearIsometryEquiv.norm_map] at this
  have hLip : LipschitzWith ⟨K, hK.le⟩ Ft := lipschitzWith_of_lip hK.le hlipt
  have hcomp : ∀ x, Ft (T x) = F x := fun x => by simp [hFt]
  have hint0 : ∫ z, Ft z ∂stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) = 0 := by
    rw [← integral_isom T Ft]; simp only [hcomp]; exact h0
  have hsub := BcoDim.Vendor.AdversarialBco.Poly.GConc.hasSubgaussianMGF_sub_integral_of_lipschitz_sharp hLip
  rw [hint0] at hsub
  simp only [sub_zero] at hsub
  -- the exponential moments on `E`
  have hexp : ∀ t : ℝ, Integrable (fun x => Real.exp (t * F x)) (stdGaussian E) ∧
      ∫ x, Real.exp (t * F x) ∂stdGaussian E ≤ Real.exp (K ^ 2 * t ^ 2 / 2) := fun t => by
    have hi := hsub.integrable_exp_mul t
    have hm := hsub.mgf_le t
    have e1 : ∫ x, Real.exp (t * F x) ∂stdGaussian E =
        ∫ z, Real.exp (t * Ft z) ∂stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := by
      rw [← integral_isom T (fun z => Real.exp (t * Ft z))]; simp only [hcomp]
    refine ⟨?_, ?_⟩
    · have := (integrable_isom_iff T (g := fun z => Real.exp (t * Ft z))).mpr hi
      simpa only [hcomp] using this
    · rw [e1]
      unfold mgf at hm
      exact hm.trans_eq (by congr 3)
  -- the fourth moment
  set t := 2 / K with ht_def
  have ht : 0 < t := div_pos two_pos hK
  have hF4 : Integrable (fun x => F x ^ 4) (stdGaussian E) := by
    refine integrable_of_norm_le_poly (((continuous_of_lip hF).pow 4).aestronglyMeasurable)
      ((|F 0| + K) ^ 4) 4 fun x => ?_
    rw [Real.norm_eq_abs, abs_pow]
    have := abs_le_of_lip hK.le hF x
    calc |F x| ^ 4 ≤ ((|F 0| + K) * (1 + ‖x‖)) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) this 4
      _ = _ := by ring
  have hR : Integrable (fun x => 24 / t ^ 4 * (Real.exp (t * F x) + Real.exp (-(t * F x)))) (stdGaussian E) := by
    have h2 := (hexp (-t)).1
    simp only [neg_mul] at h2
    exact ((hexp t).1.add h2).const_mul _
  have hmono := integral_mono hF4 hR fun x => pow_four_le_exp (F x) ht
  rw [integral_const_mul, integral_add (hexp t).1 (by simpa only [neg_mul] using (hexp (-t)).1)] at hmono
  have h1 := (hexp t).2
  have h2 := (hexp (-t)).2
  simp only [neg_mul] at h2
  have hK2 : K ^ 2 * t ^ 2 / 2 = 2 := by rw [ht_def]; field_simp <;> norm_num
  rw [neg_sq, hK2] at h2
  rw [hK2] at h1
  have h24 : 24 / t ^ 4 = 3 / 2 * K ^ 4 := by rw [ht_def]; field_simp <;> norm_num
  rw [h24] at hmono
  have hK4 : 0 ≤ 3 / 2 * K ^ 4 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hK4]

/-- The antithetic difference `Δ(w) = φ(y + s w) - φ(y - s w)`. -/
theorem lip_antithetic {φ : E → ℝ} {L : ℝ} (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) {s : ℝ} (hs : 0 < s) (y : E) :
    ∀ a b : E, |(φ (y + s • a) - φ (y - s • a)) - (φ (y + s • b) - φ (y - s • b))| ≤ 2 * s * L * ‖a - b‖ := by
  intro a b
  have h1 := hφ (y + s • a) (y + s • b)
  have h2 := hφ (y - s • a) (y - s • b)
  have e1 : y + s • a - (y + s • b) = s • (a - b) := by rw [smul_sub]; abel
  have e2 : y - s • a - (y - s • b) = -(s • (a - b)) := by rw [smul_sub]; abel
  rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos hs] at h1
  rw [e2, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hs] at h2
  calc |(φ (y + s • a) - φ (y - s • a)) - (φ (y + s • b) - φ (y - s • b))|
      = |(φ (y + s • a) - φ (y + s • b)) - (φ (y - s • a) - φ (y - s • b))| := by ring_nf
    _ ≤ |φ (y + s • a) - φ (y + s • b)| + |φ (y - s • a) - φ (y - s • b)| := abs_sub _ _
    _ ≤ L * (s * ‖a - b‖) + L * (s * ‖a - b‖) := add_le_add h1 h2
    _ = 2 * s * L * ‖a - b‖ := by ring

theorem integral_antithetic_eq_zero (φ : E → ℝ) (s : ℝ) (y : E) :
    ∫ w, (φ (y + s • w) - φ (y - s • w)) ∂stdGaussian E = 0 := by
  have h := integral_neg_eq (fun w : E => φ (y + s • w) - φ (y - s • w))
  have e : ∀ w : E, φ (y + s • -w) - φ (y - s • -w) = -(φ (y + s • w) - φ (y - s • w)) := fun w => by
    rw [smul_neg, ← sub_eq_add_neg, sub_neg_eq_add]; ring
  simp only [e, integral_neg] at h
  linarith

/-- `∫ φ(y - s w) w = -∫ φ(y + s w) w`. -/
theorem integral_comp_sub_smul (φ : E → ℝ) (s : ℝ) (y : E) :
    ∫ w, φ (y - s • w) • w ∂stdGaussian E = -∫ w, φ (y + s • w) • w ∂stdGaussian E := by
  have h := integral_neg_eq (fun w : E => φ (y + s • w) • w)
  have e : ∀ w : E, φ (y + s • -w) • -w = -(φ (y - s • w) • w) := fun w => by
    simp only [smul_neg, ← sub_eq_add_neg]
  simp only [e, integral_neg] at h
  rw [← h, neg_neg]

theorem integrable_pairEst (P : OctParams) {φ : E → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (y : E) :
    Integrable (pairEst P φ y) (stdGaussian E) := by
  have h1 := integrable_comp_affine_smul hL hφ y P.s
  have h2 := integrable_comp_affine_smul hL hφ y (-P.s)
  refine (Integrable.smul (P.κ / 2) (h1.sub h2)).congr (Eventually.of_forall fun w => ?_)
  simp only [pairEst, Pi.smul_apply, Pi.sub_apply, neg_smul, ← sub_eq_add_neg, smul_sub, smul_smul, sub_smul,
    mul_sub]

theorem integral_pairEst (P : OctParams) {φ : E → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (y : E) :
    ∫ W, pairEst P φ y W ∂stdGaussian E = steinGrad φ P.s y := by
  have h1 := integrable_comp_affine_smul hL hφ y P.s
  have h2 : Integrable (fun w => φ (y - P.s • w) • w) (stdGaussian E) := by
    have := integrable_comp_affine_smul hL hφ y (-P.s)
    simpa only [neg_smul, ← sub_eq_add_neg] using this
  have e : pairEst P φ y = fun w => (P.κ / 2) • (φ (y + P.s • w) • w - φ (y - P.s • w) • w) := by
    funext w
    simp only [pairEst, smul_sub, smul_smul, mul_sub, sub_smul]
  rw [e, integral_smul, integral_sub h1 h2, integral_comp_sub_smul, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  unfold steinGrad OctParams.κ
  congr 1
  ring

/-- The second moment of the antithetic estimate about its mean. -/
theorem integral_norm_sub_pairEst_le (P : OctParams) {φ : E → ℝ} {L : ℝ} (hL : 0 < L)
    (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (hs : 0 < P.s) (hn : 1 ≤ Module.finrank ℝ E) (y : E) :
    Integrable (fun W => ‖pairEst P φ y W - steinGrad φ P.s y‖ ^ 2) (stdGaussian E) ∧
      ∫ W, ‖pairEst P φ y W - steinGrad φ P.s y‖ ^ 2 ∂stdGaussian E ≤
        17 / 2 * Module.finrank ℝ E * L ^ 2 := by
  set n : ℝ := ((Module.finrank ℝ E : ℕ) : ℝ) with hn_def
  have hn1 : (1 : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast hn
  set s := P.s
  set m := steinGrad φ s y
  set Δ : E → ℝ := fun w => φ (y + s • w) - φ (y - s • w) with hΔ
  have hΔlip : ∀ a b, |Δ a - Δ b| ≤ 2 * s * L * ‖a - b‖ := lip_antithetic hφ hs y
  have hK : 0 < 2 * s * L := by positivity
  have hΔ0 : ∫ w, Δ w ∂stdGaussian E = 0 := integral_antithetic_eq_zero φ s y
  have hΔ4 := integral_pow_four_le_of_lip hK hΔlip hΔ0
  have hW4 := integral_norm_pow_four_std (E := E)
  rw [← hn_def] at hW4
  have hX : Integrable (pairEst P φ y) (stdGaussian E) := integrable_pairEst P hL.le hφ y
  have hmean : ∫ W, pairEst P φ y W ∂stdGaussian E = m := integral_pairEst P hL.le hφ y
  -- `‖X‖² = (κ/2)² Δ² ‖W‖²` and its integrability
  have hXn : ∀ W, ‖pairEst P φ y W‖ ^ 2 = (P.κ / 2) ^ 2 * (Δ W ^ 2 * ‖W‖ ^ 2) := fun W => by
    simp only [pairEst, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hΔ]
    ring
  have hΔbd : ∀ w, |Δ w| ≤ 2 * s * L * ‖w‖ := fun w => by
    have := hΔlip w 0
    simpa [hΔ] using this
  have hΔc : Continuous Δ := continuous_of_lip hΔlip
  have hDW : Integrable (fun W => Δ W ^ 2 * ‖W‖ ^ 2) (stdGaussian E) := by
    refine integrable_of_norm_le_poly ((hΔc.pow 2).mul (continuous_norm.pow 2)).aestronglyMeasurable
      ((2 * s * L) ^ 2) 4 fun w => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : Δ w ^ 2 ≤ (2 * s * L * ‖w‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hΔbd w) 2
    have h2 : ‖w‖ ^ 4 ≤ (1 + ‖w‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 4
    calc Δ w ^ 2 * ‖w‖ ^ 2 ≤ (2 * s * L * ‖w‖) ^ 2 * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (2 * s * L) ^ 2 * ‖w‖ ^ 4 := by ring
      _ ≤ (2 * s * L) ^ 2 * (1 + ‖w‖) ^ 4 := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hX2 : Integrable (fun W => ‖pairEst P φ y W‖ ^ 2) (stdGaussian E) := by
    refine (hDW.const_mul ((P.κ / 2) ^ 2)).congr (Eventually.of_forall fun W => ?_)
    simp only [hXn]
  have hin : Integrable (fun W => ⟪pairEst P φ y W, m⟫) (stdGaussian E) := by
    refine (hX.const_inner m).congr (Eventually.of_forall fun W => ?_)
    simp only [real_inner_comm]
  have hexp : ∀ W, ‖pairEst P φ y W - m‖ ^ 2 = ‖pairEst P φ y W‖ ^ 2 - 2 * ⟪pairEst P φ y W, m⟫ + ‖m‖ ^ 2 :=
    fun W => norm_sub_sq_real _ _
  have hint : Integrable (fun W => ‖pairEst P φ y W - m‖ ^ 2) (stdGaussian E) := by
    refine ((hX2.sub (hin.const_mul 2)).add (integrable_const (‖m‖ ^ 2))).congr
      (Eventually.of_forall fun W => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, hexp]
  refine ⟨hint, ?_⟩
  -- `E ‖X - m‖² = E ‖X‖² - ‖m‖²`
  have hvar : ∫ W, ‖pairEst P φ y W - m‖ ^ 2 ∂stdGaussian E =
      (∫ W, ‖pairEst P φ y W‖ ^ 2 ∂stdGaussian E) - ‖m‖ ^ 2 := by
    rw [integral_congr_ae (Eventually.of_forall hexp)]
    have hA : Integrable (fun W => ‖pairEst P φ y W‖ ^ 2 - 2 * ⟪pairEst P φ y W, m⟫) (stdGaussian E) :=
      hX2.sub (hin.const_mul 2)
    rw [integral_add hA (integrable_const _), integral_sub hX2 (hin.const_mul 2),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    have hi : ∫ W, ⟪pairEst P φ y W, m⟫ ∂stdGaussian E = ‖m‖ ^ 2 := by
      have := integral_inner (𝕜 := ℝ) hX m
      rw [hmean] at this
      rw [integral_congr_ae (Eventually.of_forall fun W => real_inner_comm m (pairEst P φ y W)), this,
        real_inner_self_eq_norm_sq]
    rw [hi]; ring
  -- `E[Δ² ‖W‖²] ≤ 34 n s² L²`
  set lam := n / (12 * s ^ 2 * L ^ 2) with hlam
  have hlam0 : 0 < lam := by positivity
  have hAMGM : ∀ W, Δ W ^ 2 * ‖W‖ ^ 2 ≤ lam / 2 * Δ W ^ 4 + 1 / (2 * lam) * ‖W‖ ^ 4 := fun W => by
    have h := sq_nonneg (lam * Δ W ^ 2 - ‖W‖ ^ 2)
    have e : lam / 2 * Δ W ^ 4 + 1 / (2 * lam) * ‖W‖ ^ 4 - Δ W ^ 2 * ‖W‖ ^ 2 =
        (lam * Δ W ^ 2 - ‖W‖ ^ 2) ^ 2 / (2 * lam) := by field_simp <;> ring
    have : 0 ≤ (lam * Δ W ^ 2 - ‖W‖ ^ 2) ^ 2 / (2 * lam) := by positivity
    linarith
  have hΔ4i : Integrable (fun W => Δ W ^ 4) (stdGaussian E) := by
    refine integrable_of_norm_le_poly ((hΔc.pow 4).aestronglyMeasurable) ((2 * s * L) ^ 4) 4 fun w => ?_
    rw [Real.norm_eq_abs, abs_pow]
    calc |Δ w| ^ 4 ≤ (2 * s * L * ‖w‖) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (hΔbd w) 4
      _ = (2 * s * L) ^ 4 * ‖w‖ ^ 4 := by ring
      _ ≤ (2 * s * L) ^ 4 * (1 + ‖w‖) ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 4) (by positivity)
  have hW4i := integrable_norm_pow_std (E := E) 4
  have hsum : Integrable (fun W => lam / 2 * Δ W ^ 4 + 1 / (2 * lam) * ‖W‖ ^ 4) (stdGaussian E) :=
    (hΔ4i.const_mul (lam / 2)).add (hW4i.const_mul (1 / (2 * lam)))
  have hDWle := integral_mono hDW hsum hAMGM
  rw [integral_add (hΔ4i.const_mul _) (hW4i.const_mul _), integral_const_mul, integral_const_mul, hW4] at hDWle
  have he2 : Real.exp 2 ≤ 8 := by
    have h := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [h2]; nlinarith [Real.exp_pos 1]
  have hΔ4' : ∫ w, Δ w ^ 4 ∂stdGaussian E ≤ 384 * s ^ 4 * L ^ 4 := by
    calc ∫ w, Δ w ^ 4 ∂stdGaussian E ≤ 3 * Real.exp 2 * (2 * s * L) ^ 4 := hΔ4
      _ ≤ 3 * 8 * (2 * s * L) ^ 4 := by gcongr
      _ = 384 * s ^ 4 * L ^ 4 := by ring
  have hn2 : n * (n + 2) ≤ 3 * n ^ 2 := by nlinarith
  have hDW34 : ∫ W, Δ W ^ 2 * ‖W‖ ^ 2 ∂stdGaussian E ≤ 34 * n * s ^ 2 * L ^ 2 := by
    have h1 : lam / 2 * ∫ w, Δ w ^ 4 ∂stdGaussian E ≤ lam / 2 * (384 * s ^ 4 * L ^ 4) :=
      mul_le_mul_of_nonneg_left hΔ4' (by positivity)
    have h2 : 1 / (2 * lam) * (n * (n + 2)) ≤ 1 / (2 * lam) * (3 * n ^ 2) :=
      mul_le_mul_of_nonneg_left hn2 (by positivity)
    have e1 : lam / 2 * (384 * s ^ 4 * L ^ 4) = 16 * n * s ^ 2 * L ^ 2 := by
      rw [hlam]; field_simp <;> ring
    have e2 : 1 / (2 * lam) * (3 * n ^ 2) = 18 * n * s ^ 2 * L ^ 2 := by
      rw [hlam]; field_simp <;> ring
    linarith
  -- assembly
  have hX2i : ∫ W, ‖pairEst P φ y W‖ ^ 2 ∂stdGaussian E =
      (P.κ / 2) ^ 2 * ∫ W, Δ W ^ 2 * ‖W‖ ^ 2 ∂stdGaussian E := by
    simp only [hXn]; rw [integral_const_mul]
  have hκ : (P.κ / 2) ^ 2 * (34 * n * s ^ 2 * L ^ 2) = 17 / 2 * n * L ^ 2 := by
    have hκs : P.κ = 1 / s := rfl
    rw [hκs]; field_simp <;> ring
  rw [hvar, hX2i]
  have := mul_le_mul_of_nonneg_left hDW34 (sq_nonneg (P.κ / 2))
  nlinarith [sq_nonneg ‖m‖]

end BcoDim.Stage
