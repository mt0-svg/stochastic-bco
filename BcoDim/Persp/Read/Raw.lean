/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Read.Spec
public import BcoDim.Stage.AntiConc.Lemma
public import BcoDim.Lib.Bandit.N3.Class

/-!
# The raw read: means and second moments

`rawValue_spec : RawValueSpec` and `rawGrad_spec : RawGradSpec` (Read/Spec.lean). Under the step's law
`N(0, I) ⊗ ν ⊗ ν'` the direction `W` and the noises `(ζ₊, ζ₋)` are independent, and the reads split as
`½(Y₊ + Y₋) = g(W) + n(ζ)` and `Y₊ - Y₋ = Δ(W) + e(ζ)` with `g = ½(φ(y + ·/2) + φ(y - ·/2))`,
`Δ = φ(y + ·/2) - φ(y - ·/2)`, `n(ζ) = ½(ζ₊ + ζ₋)`, `e(ζ) = ζ₊ - ζ₋`, all centred but `g`. The square of
`(F(W) + H(ζ)) K(W)` integrates to `E(FK)² + E K² E H²` when `E H = 0` (`raw_integral_sq_prod`).

* The value: `E g = F_{1/2}(y)` by the symmetry `W ↦ -W`; `g` is `L/2`-Lipschitz, so its variance is at most `L²/4`
  by the sub-Gaussian concentration of a Lipschitz function of a Gaussian vector (BcoDim.Vendor.AdversarialBco,
  `hasSubgaussianMGF_sub_integral_of_lipschitz_sharp`); `E n² ≤ 1/2`.
* The gradient: `E[Δ(W) W] = 2 E[φ(y + W/2) W] = steinGrad φ (1/2) y` (`integral_comp_sub_smul`); `Δ` is centred and
  `L`-Lipschitz, so `E Δ² ⟪W, u⟫² ≤ 3 e L² |u|²` (weighted arithmetic mean of `E Δ⁴ ≤ 3 e² L⁴` and
  `E ⟪W, u⟫⁴ = 3 |u|⁴`); `E ⟪W, u⟫² = |u|²` and `E e² ≤ 2`.

The Gaussian facts `raw_integral_inner_sq_std` to `raw_integral_sq_le_of_lip` are those of
BcoDim/Origin/Gauss/Est.lean, private there.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Stage BcoDim.Count

namespace BcoDim.Persp.ReadAux

/-! ## Products of independent factors -/

section Prod

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem raw_integral_fst {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (F : α → G) :
    ∫ p, F p.1 ∂(μ.prod ν) = ∫ x, F x ∂μ := by
  rw [integral_fun_fst F]
  simp

theorem raw_integral_snd {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (H : β → G) :
    ∫ p, H p.2 ∂(μ.prod ν) = ∫ x, H x ∂ν := by
  rw [integral_fun_snd H]
  simp

/-- `∫ (F(x) + H(z)) = ∫ F + ∫ H` on a product. -/
theorem raw_integral_add_prod {F : α → ℝ} {H : β → ℝ} (hF : Integrable F μ) (hH : Integrable H ν) :
    Integrable (fun p : α × β => F p.1 + H p.2) (μ.prod ν) ∧
      ∫ p, (F p.1 + H p.2) ∂(μ.prod ν) = (∫ x, F x ∂μ) + ∫ z, H z ∂ν := by
  refine ⟨(hF.comp_fst ν).add (hH.comp_snd μ), ?_⟩
  rw [integral_add (hF.comp_fst ν) (hH.comp_snd μ), raw_integral_fst, raw_integral_snd]

/-- The square of `(F(x) + H(z)) K(x)` on a product, with `H` centred: `E(FK)² + E K² E H²`. -/
theorem raw_integral_sq_prod {F K : α → ℝ} {H : β → ℝ}
    (hFK2 : Integrable (fun x => (F x * K x) ^ 2) μ) (hFK : Integrable (fun x => F x * K x ^ 2) μ)
    (hK2 : Integrable (fun x => K x ^ 2) μ) (hH : Integrable H ν) (hH2 : Integrable (fun z => H z ^ 2) ν)
    (hH0 : ∫ z, H z ∂ν = 0) :
    Integrable (fun p : α × β => ((F p.1 + H p.2) * K p.1) ^ 2) (μ.prod ν) ∧
      ∫ p, ((F p.1 + H p.2) * K p.1) ^ 2 ∂(μ.prod ν) =
        (∫ x, (F x * K x) ^ 2 ∂μ) + (∫ x, K x ^ 2 ∂μ) * ∫ z, H z ^ 2 ∂ν := by
  have i1 : Integrable (fun p : α × β => (F p.1 * K p.1) ^ 2) (μ.prod ν) := hFK2.comp_fst ν
  have i2 : Integrable (fun p : α × β => F p.1 * K p.1 ^ 2 * H p.2) (μ.prod ν) := hFK.mul_prod hH
  have i3 : Integrable (fun p : α × β => K p.1 ^ 2 * H p.2 ^ 2) (μ.prod ν) := hK2.mul_prod hH2
  have e : (fun p : α × β => ((F p.1 + H p.2) * K p.1) ^ 2) =
      fun p => (F p.1 * K p.1) ^ 2 + 2 * (F p.1 * K p.1 ^ 2 * H p.2) + K p.1 ^ 2 * H p.2 ^ 2 := by
    funext p; ring
  have i12 : Integrable (fun p : α × β => (F p.1 * K p.1) ^ 2 + 2 * (F p.1 * K p.1 ^ 2 * H p.2)) (μ.prod ν) :=
    i1.add (i2.const_mul 2)
  refine ⟨by rw [e]; exact i12.add i3, ?_⟩
  rw [e, integral_add i12 i3, integral_add i1 (i2.const_mul 2), integral_const_mul]
  rw [raw_integral_fst (fun x => (F x * K x) ^ 2),
    integral_prod_mul (μ := μ) (ν := ν) (fun x => F x * K x ^ 2) H,
    integral_prod_mul (μ := μ) (ν := ν) (fun x => K x ^ 2) (fun z => H z ^ 2), hH0]
  ring

/-- `∫ g(z) • h(x) = (∫ g) • ∫ h` on a product. -/
theorem raw_integral_smul_snd {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : β → ℝ) (h : α → G) :
    ∫ p, g p.2 • h p.1 ∂(μ.prod ν) = (∫ z, g z ∂ν) • ∫ x, h x ∂μ := by
  rw [← integral_prod_smul g h]
  exact (integral_prod_swap (μ := μ) (ν := ν) (fun p : α × β => g p.2 • h p.1)).symm

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem raw_integrable_smul_snd {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : β → ℝ} {h : α → G}
    (hg : Integrable g ν) (hh : Integrable h μ) : Integrable (fun p : α × β => g p.2 • h p.1) (μ.prod ν) := by
  have hg' : AEStronglyMeasurable (fun p : α × β => g p.2) (μ.prod ν) := hg.1.comp_snd
  have hh' : AEStronglyMeasurable (fun p : α × β => h p.1) (μ.prod ν) := hh.1.comp_fst
  refine (hh.norm.mul_prod hg.norm).mono' (hg'.smul hh') (Filter.Eventually.of_forall fun p => ?_)
  simp only [norm_smul]
  exact le_of_eq (mul_comm _ _)

end Prod

/-! ## The noises -/

section Noise

theorem raw_integrable_id_of_sq {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h : Integrable (fun z : ℝ => z ^ 2) ν) : Integrable (fun z : ℝ => z) ν := by
  have h2 : Integrable (fun z : ℝ => 1 + z ^ 2) ν := (integrable_const (1 : ℝ)).add h
  refine h2.mono' aestronglyMeasurable_id (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs z, abs_nonneg z, sq_nonneg (|z| - 1 / 2)]

variable {ν₀ ν₁ : Measure ℝ} [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]

/-- The moments of `a z₁ + b z₂` for two independent centred noises of second moment at most one:
centred, square integrable, `E (a z₁ + b z₂)² ≤ a² + b²`. -/
theorem raw_noise_lin (a b : ℝ) (hz0 : Integrable (fun z : ℝ => z ^ 2) ν₀)
    (hz1 : Integrable (fun z : ℝ => z ^ 2) ν₁) (m0 : ∫ z, z ∂ν₀ = 0) (m1 : ∫ z, z ∂ν₁ = 0)
    (v0 : ∫ z, z ^ 2 ∂ν₀ ≤ 1) (v1 : ∫ z, z ^ 2 ∂ν₁ ≤ 1) :
    Integrable (fun z : ℝ × ℝ => a * z.1 + b * z.2) (ν₀.prod ν₁) ∧
      ∫ z : ℝ × ℝ, (a * z.1 + b * z.2) ∂(ν₀.prod ν₁) = 0 ∧
      Integrable (fun z : ℝ × ℝ => (a * z.1 + b * z.2) ^ 2) (ν₀.prod ν₁) ∧
      ∫ z : ℝ × ℝ, (a * z.1 + b * z.2) ^ 2 ∂(ν₀.prod ν₁) ≤ a ^ 2 + b ^ 2 := by
  have h0 := raw_integrable_id_of_sq hz0
  have h1 := raw_integrable_id_of_sq hz1
  have i1 : Integrable (fun z : ℝ × ℝ => a * z.1) (ν₀.prod ν₁) := (h0.const_mul a).comp_fst ν₁
  have i2 : Integrable (fun z : ℝ × ℝ => b * z.2) (ν₀.prod ν₁) := (h1.const_mul b).comp_snd ν₀
  have j1 : Integrable (fun z : ℝ × ℝ => a ^ 2 * z.1 ^ 2) (ν₀.prod ν₁) := (hz0.const_mul (a ^ 2)).comp_fst ν₁
  have j2 : Integrable (fun z : ℝ × ℝ => b ^ 2 * z.2 ^ 2) (ν₀.prod ν₁) := (hz1.const_mul (b ^ 2)).comp_snd ν₀
  have j3 : Integrable (fun z : ℝ × ℝ => 2 * a * b * (z.1 * z.2)) (ν₀.prod ν₁) :=
    (h0.mul_prod h1).const_mul (2 * a * b)
  have e : (fun z : ℝ × ℝ => (a * z.1 + b * z.2) ^ 2) =
      fun z => a ^ 2 * z.1 ^ 2 + b ^ 2 * z.2 ^ 2 + 2 * a * b * (z.1 * z.2) := by
    funext z; ring
  have hm : ∫ z : ℝ × ℝ, (a * z.1 + b * z.2) ∂(ν₀.prod ν₁) = 0 := by
    rw [integral_add i1 i2, raw_integral_fst (fun x => a * x), raw_integral_snd (fun x => b * x),
      integral_const_mul, integral_const_mul, m0, m1]
    ring
  have j12 : Integrable (fun z : ℝ × ℝ => a ^ 2 * z.1 ^ 2 + b ^ 2 * z.2 ^ 2) (ν₀.prod ν₁) := j1.add j2
  refine ⟨i1.add i2, hm, by rw [e]; exact j12.add j3, ?_⟩
  have k1 : ∫ z : ℝ × ℝ, a ^ 2 * z.1 ^ 2 ∂(ν₀.prod ν₁) = a ^ 2 * ∫ z, z ^ 2 ∂ν₀ := by
    rw [raw_integral_fst (fun x => a ^ 2 * x ^ 2), integral_const_mul]
  have k2 : ∫ z : ℝ × ℝ, b ^ 2 * z.2 ^ 2 ∂(ν₀.prod ν₁) = b ^ 2 * ∫ z, z ^ 2 ∂ν₁ := by
    rw [raw_integral_snd (fun x => b ^ 2 * x ^ 2), integral_const_mul]
  have k3 : ∫ z : ℝ × ℝ, 2 * a * b * (z.1 * z.2) ∂(ν₀.prod ν₁) = 0 := by
    rw [integral_const_mul, integral_prod_mul (μ := ν₀) (ν := ν₁) (fun x => x) (fun x => x), m0, m1]
    ring
  rw [e, integral_add j12 j3, integral_add j1 j2, k1, k2, k3]
  have ha : 0 ≤ a ^ 2 := sq_nonneg a
  have hb : 0 ≤ b ^ 2 := sq_nonneg b
  nlinarith [mul_le_mul_of_nonneg_left v0 ha, mul_le_mul_of_nonneg_left v1 hb]

/-- The moments of a `1`-subgaussian law: square integrable, centred, second moment at most one. -/
theorem raw_subG1 {ν : ProbabilityMeasure ℝ} (hν : ν ∈ subG1Laws) :
    Integrable (fun z : ℝ => z ^ 2) (ν : Measure ℝ) ∧ ∫ z, z ∂(ν : Measure ℝ) = 0 ∧
      ∫ z, z ^ 2 ∂(ν : Measure ℝ) ≤ 1 := by
  have hm : HasSubgaussianMGF id 1 (ν : Measure ℝ) := hν
  exact ⟨by simpa using (hm.memLp 2).integrable_sq, integral_id_of_mem hν, integral_sq_le_one_of_mem hν⟩

end Noise

/-! ## Gaussian facts -/

section Gauss

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem raw_integrable_lip_pow_mul {G W : E → ℝ} {K C : ℝ} {i j : ℕ} (hK : 0 ≤ K)
    (hG : ∀ x y, |G x - G y| ≤ K * ‖x - y‖) (hW : Continuous W) (hWb : ∀ w, |W w| ≤ C * (1 + ‖w‖) ^ i) :
    Integrable (fun w => G w ^ j * W w) (stdGaussian E) := by
  refine integrable_of_norm_le_poly (((continuous_of_lip hG).pow j).mul hW).aestronglyMeasurable
    ((|G 0| + K) ^ j * C) (i + j) fun w => ?_
  have h1 : |G w| ≤ (|G 0| + K) * (1 + ‖w‖) := abs_le_of_lip hK hG w
  have h2 : |G w| ^ j ≤ ((|G 0| + K) * (1 + ‖w‖)) ^ j := pow_le_pow_left₀ (abs_nonneg _) h1 j
  have h3 : 0 ≤ ((|G 0| + K) * (1 + ‖w‖)) ^ j :=
    pow_nonneg (mul_nonneg (add_nonneg (abs_nonneg _) hK) (by linarith [norm_nonneg w])) j
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |G w| ^ j * |W w| ≤ ((|G 0| + K) * (1 + ‖w‖)) ^ j * (C * (1 + ‖w‖) ^ i) :=
        mul_le_mul h2 (hWb w) (abs_nonneg _) h3
    _ = (|G 0| + K) ^ j * C * (1 + ‖w‖) ^ (i + j) := by rw [mul_pow, pow_add]; ring

theorem raw_integrable_lip_pow {G : E → ℝ} {K : ℝ} {j : ℕ} (hK : 0 ≤ K)
    (hG : ∀ x y, |G x - G y| ≤ K * ‖x - y‖) : Integrable (fun w => G w ^ j) (stdGaussian E) := by
  simpa using raw_integrable_lip_pow_mul (G := G) (W := fun _ => (1 : ℝ)) (i := 0) (C := 1) (j := j) hK hG
    continuous_const (fun w => by simp)

theorem raw_integrable_lip_inner {G : E → ℝ} {K : ℝ} (u : E) {i j : ℕ} (hK : 0 ≤ K)
    (hG : ∀ x y, |G x - G y| ≤ K * ‖x - y‖) : Integrable (fun w => G w ^ j * ⟪u, w⟫ ^ i) (stdGaussian E) := by
  refine raw_integrable_lip_pow_mul (G := G) (W := fun w => ⟪u, w⟫ ^ i) (C := ‖u‖ ^ i) (i := i) (j := j) hK hG
    (by fun_prop) fun w => ?_
  rw [abs_pow]
  calc |⟪u, w⟫| ^ i ≤ (‖u‖ * (1 + ‖w‖)) ^ i :=
        pow_le_pow_left₀ (abs_nonneg _)
          (by nlinarith [abs_real_inner_le_norm u w, norm_nonneg w, norm_nonneg u]) i
    _ = ‖u‖ ^ i * (1 + ‖w‖) ^ i := mul_pow _ _ _

theorem raw_integrable_inner_pow (u : E) (i : ℕ) : Integrable (fun w : E => ⟪u, w⟫ ^ i) (stdGaussian E) := by
  refine integrable_of_norm_le_poly (by fun_prop : Continuous fun w : E => ⟪u, w⟫ ^ i).aestronglyMeasurable
    (‖u‖ ^ i) i fun w => ?_
  rw [Real.norm_eq_abs, abs_pow]
  calc |⟪u, w⟫| ^ i ≤ (‖u‖ * (1 + ‖w‖)) ^ i :=
        pow_le_pow_left₀ (abs_nonneg _)
          (by nlinarith [abs_real_inner_le_norm u w, norm_nonneg w, norm_nonneg u]) i
    _ = ‖u‖ ^ i * (1 + ‖w‖) ^ i := mul_pow _ _ _

theorem raw_integral_inner_sq_std (u : E) : ∫ w, ⟪u, w⟫ ^ 2 ∂(stdGaussian E) = ‖u‖ ^ 2 := by
  set L : StrongDual ℝ E := innerSL ℝ u with hL
  have hmean : ∫ w, L w ∂(stdGaussian E) = 0 := integral_strongDual_stdGaussian L
  have hvar := variance_eq_integral (μ := stdGaussian E) L.continuous.measurable.aemeasurable
  rw [variance_dual_stdGaussian, innerSL_apply_norm, hmean] at hvar
  have e : ∫ w, ⟪u, w⟫ ^ 2 ∂(stdGaussian E) = ∫ w, (L w - 0) ^ 2 ∂(stdGaussian E) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp [hL, innerSL_apply_apply]
  rw [e, ← hvar]

theorem raw_integral_inner_pow_four_std (u : E) : ∫ w, ⟪u, w⟫ ^ 4 ∂(stdGaussian E) = 3 * ‖u‖ ^ 4 := by
  set Lu : StrongDual ℝ E := innerSL ℝ u with hLu
  have hmap : (stdGaussian E).map Lu = gaussianReal 0 (‖u‖₊ ^ 2) := by
    rw [IsGaussian.map_eq_gaussianReal Lu, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
      innerSL_apply_norm]
    congr 1
    ext
    simp [Real.coe_toNNReal _ (sq_nonneg _)]
  have hmap2 : (gaussianReal 0 1).map (‖u‖ * ·) = gaussianReal 0 (‖u‖₊ ^ 2) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext; simp
  have e1 : ∫ w, ⟪u, w⟫ ^ 4 ∂(stdGaussian E) = ∫ w, (Lu w) ^ 4 ∂(stdGaussian E) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [Lu, innerSL_apply_apply]
  have e2 : ∫ w, (Lu w) ^ 4 ∂(stdGaussian E) = ∫ x, x ^ 4 ∂((stdGaussian E).map Lu) :=
    (integral_map Lu.continuous.aemeasurable (continuous_pow 4).aestronglyMeasurable).symm
  have e3 : ∫ x, x ^ 4 ∂((gaussianReal 0 1).map (‖u‖ * ·)) = ∫ y, (‖u‖ * y) ^ 4 ∂(gaussianReal 0 1) :=
    integral_map (by fun_prop) (continuous_pow 4).aestronglyMeasurable
  have e4 : ∫ y, (‖u‖ * y) ^ 4 ∂(gaussianReal 0 1) = ‖u‖ ^ 4 * 3 := by
    have hm := BcoDim.Vendor.AdversarialBco.Poly.gauss_moment_even 2
    norm_num [Nat.doubleFactorial] at hm
    rw [← hm, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    ring
  rw [e1, e2, hmap, ← hmap2, e3, e4]
  ring

theorem raw_integral_pow_four_le' {F : E → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ x y, |F x - F y| ≤ K * ‖x - y‖) (h0 : ∫ x, F x ∂(stdGaussian E) = 0) :
    ∫ x, F x ^ 4 ∂(stdGaussian E) ≤ 3 * Real.exp 2 * K ^ 4 := by
  rcases hK.eq_or_lt with hK0 | hK0
  · subst hK0
    have hconst : ∀ x, F x = F 0 := fun x => by
      have h := hF x 0
      rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at h
      exact h
    have hF0 : F 0 = 0 := by
      have e : F = fun _ => F 0 := funext hconst
      rw [e] at h0
      simpa using h0
    have hz : ∫ x, F x ^ 4 ∂(stdGaussian E) = 0 := by
      have e : (fun x => F x ^ 4) = fun _ => (0 : ℝ) := funext fun x => by rw [hconst x, hF0]; norm_num
      rw [e]; simp
    rw [hz]
    positivity
  · exact integral_pow_four_le_of_lip hK0 hF h0

/-- The variance of a `K`-Lipschitz function of a Gaussian vector is at most `K²`. -/
theorem raw_integral_sq_le_of_lip {F : E → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ x y, |F x - F y| ≤ K * ‖x - y‖) :
    ∫ x, (F x - ∫ y, F y ∂(stdGaussian E)) ^ 2 ∂(stdGaussian E) ≤ K ^ 2 := by
  set T := coordIso E
  set Ft : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := fun z => F (T.symm z) with hFt
  have hlipt : ∀ a b, |Ft a - Ft b| ≤ K * ‖a - b‖ := fun a b => by
    have := hF (T.symm a) (T.symm b)
    rwa [← map_sub, LinearIsometryEquiv.norm_map] at this
  have hLip : LipschitzWith ⟨K, hK⟩ Ft := lipschitzWith_of_lip hK hlipt
  have hcomp : ∀ x, Ft (T x) = F x := fun x => by simp [hFt]
  have hint : ∫ z, Ft z ∂(stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) =
      ∫ x, F x ∂(stdGaussian E) := by
    rw [← integral_isom T Ft]
    simp only [hcomp]
  have hsub := BcoDim.Vendor.AdversarialBco.Poly.GConc.hasSubgaussianMGF_sub_integral_of_lipschitz_sharp hLip
  have hsq := BcoDim.Lib.Bandit.subG_integral_sq_le hsub
  have hE : ∫ x, (F x - ∫ y, F y ∂(stdGaussian E)) ^ 2 ∂(stdGaussian E) =
      ∫ z, (Ft z - ∫ y, Ft y ∂(stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))) ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) := by
    rw [← integral_isom T
      (fun z => (Ft z - ∫ y, Ft y ∂(stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))) ^ 2)]
    simp only [hcomp, hint]
  rw [hE]
  refine hsq.trans_eq ?_
  rfl

theorem raw_am_gm_pair {lam X Y : ℝ} (hlam : 0 < lam) : X * Y ≤ (lam * X ^ 2 + lam⁻¹ * Y ^ 2) / 2 := by
  have hne : lam ≠ 0 := hlam.ne'
  have h : lam⁻¹ * (lam * X - Y) ^ 2 = lam * X ^ 2 + lam⁻¹ * Y ^ 2 - 2 * (X * Y) := by
    field_simp
    ring
  have h0 : 0 ≤ lam⁻¹ * (lam * X - Y) ^ 2 := mul_nonneg (inv_nonneg.2 hlam.le) (sq_nonneg _)
  linarith

/-- `E F² ⟪u, W⟫² ≤ 3 e K² |u|²` for a centred `K`-Lipschitz `F`. -/
theorem raw_integral_sq_mul_inner_sq_le {F : E → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ x y, |F x - F y| ≤ K * ‖x - y‖) (h0 : ∫ x, F x ∂(stdGaussian E) = 0) (u : E) :
    ∫ w, F w ^ 2 * ⟪u, w⟫ ^ 2 ∂(stdGaussian E) ≤ 3 * Real.exp 1 * K ^ 2 * ‖u‖ ^ 2 := by
  rcases hK.eq_or_lt with hK0 | hK0
  · subst hK0
    have hconst : ∀ x, F x = F 0 := fun x => by
      have h := hF x 0
      rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at h
      exact h
    have hF0 : F 0 = 0 := by
      have e : F = fun _ => F 0 := funext hconst
      rw [e] at h0
      simpa using h0
    have hz : ∀ x, F x = 0 := fun x => by rw [hconst x, hF0]
    simp [hz]
  rcases eq_or_ne u 0 with hu | hu
  · subst hu
    simp
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hlam : 0 < ‖u‖ ^ 2 / (Real.exp 1 * K ^ 2) :=
    div_pos (pow_pos hu' 2) (mul_pos (Real.exp_pos 1) (pow_pos hK0 2))
  set lam : ℝ := ‖u‖ ^ 2 / (Real.exp 1 * K ^ 2) with hlam_def
  have hpt : ∀ w, F w ^ 2 * ⟪u, w⟫ ^ 2 ≤ (lam * F w ^ 4 + lam⁻¹ * ⟪u, w⟫ ^ 4) / 2 := by
    intro w
    calc F w ^ 2 * ⟪u, w⟫ ^ 2 ≤ (lam * (F w ^ 2) ^ 2 + lam⁻¹ * (⟪u, w⟫ ^ 2) ^ 2) / 2 :=
          raw_am_gm_pair hlam
      _ = (lam * F w ^ 4 + lam⁻¹ * ⟪u, w⟫ ^ 4) / 2 := by ring
  have hi1 : Integrable (fun w => F w ^ 2 * ⟪u, w⟫ ^ 2) (stdGaussian E) :=
    raw_integrable_lip_inner (G := F) u (i := 2) (j := 2) hK hF
  have hi4 : Integrable (fun w => F w ^ 4) (stdGaussian E) := raw_integrable_lip_pow (j := 4) hK hF
  have hi4' : Integrable (fun w : E => ⟪u, w⟫ ^ 4) (stdGaussian E) := raw_integrable_inner_pow u 4
  have hl1 : Integrable (fun w => lam * F w ^ 4) (stdGaussian E) := hi4.const_mul lam
  have hl2 : Integrable (fun w : E => lam⁻¹ * ⟪u, w⟫ ^ 4) (stdGaussian E) := hi4'.const_mul lam⁻¹
  have hR : Integrable (fun w => (lam * F w ^ 4 + lam⁻¹ * ⟪u, w⟫ ^ 4) / 2) (stdGaussian E) :=
    (hl1.add hl2).div_const 2
  calc ∫ w, F w ^ 2 * ⟪u, w⟫ ^ 2 ∂(stdGaussian E)
      ≤ ∫ w, (lam * F w ^ 4 + lam⁻¹ * ⟪u, w⟫ ^ 4) / 2 ∂(stdGaussian E) := integral_mono hi1 hR hpt
    _ = (lam * ∫ w, F w ^ 4 ∂(stdGaussian E) + lam⁻¹ * ∫ w, ⟪u, w⟫ ^ 4 ∂(stdGaussian E)) / 2 := by
        rw [integral_div, integral_add hl1 hl2, integral_const_mul, integral_const_mul]
    _ ≤ (lam * (3 * Real.exp 2 * K ^ 4) + lam⁻¹ * (3 * ‖u‖ ^ 4)) / 2 := by
        rw [raw_integral_inner_pow_four_std u]
        have h4 := raw_integral_pow_four_le' hK hF h0
        have h5 := mul_le_mul_of_nonneg_left h4 hlam.le
        linarith
    _ = 3 * Real.exp 1 * K ^ 2 * ‖u‖ ^ 2 := by
        have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have hne : Real.exp 1 * K ^ 2 ≠ 0 := (mul_pos (Real.exp_pos 1) (pow_pos hK0 2)).ne'
        have hu2 : ‖u‖ ^ 2 ≠ 0 := (pow_pos hu' 2).ne'
        rw [he2, hlam_def]
        field_simp
        ring

end Gauss

/-! ## The reads -/

section Read

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem raw_lip_add {φ : E → ℝ} {L : ℝ} (hφ : ∀ x x', |φ x - φ x'| ≤ L * ‖x - x'‖) (y : E) (c : ℝ)
    (x x' : E) : |φ (y + c • x) - φ (y + c • x')| ≤ L * |c| * ‖x - x'‖ := by
  have h := hφ (y + c • x) (y + c • x')
  have e : ‖y + c • x - (y + c • x')‖ = |c| * ‖x - x'‖ := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs]
  rw [e] at h
  linarith [h, show L * (|c| * ‖x - x'‖) = L * |c| * ‖x - x'‖ by ring]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem raw_lip_sub {φ : E → ℝ} {L : ℝ} (hφ : ∀ x x', |φ x - φ x'| ≤ L * ‖x - x'‖) (y : E) (c : ℝ)
    (x x' : E) : |φ (y - c • x) - φ (y - c • x')| ≤ L * |c| * ‖x - x'‖ := by
  have h := hφ (y - c • x) (y - c • x')
  have e : ‖y - c • x - (y - c • x')‖ = |c| * ‖x - x'‖ := by
    rw [sub_sub_sub_cancel_left, ← smul_sub, norm_smul, Real.norm_eq_abs, norm_sub_rev]
  rw [e] at h
  linarith [h, show L * (|c| * ‖x - x'‖) = L * |c| * ‖x - x'‖ by ring]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The mean of the antithetic pair, `g(W) = ½(φ(y + W/2) + φ(y - W/2))`, is `L/2`-Lipschitz. -/
theorem raw_lip_mean {φ : E → ℝ} {L : ℝ} (hφ : ∀ x x', |φ x - φ x'| ≤ L * ‖x - x'‖) (y : E) (x x' : E) :
    |(φ (y + (1 / 2 : ℝ) • x) + φ (y - (1 / 2 : ℝ) • x)) / 2 -
      (φ (y + (1 / 2 : ℝ) • x') + φ (y - (1 / 2 : ℝ) • x')) / 2| ≤ L / 2 * ‖x - x'‖ := by
  have h1 := raw_lip_add hφ y (1 / 2) x x'
  have h2 := raw_lip_sub hφ y (1 / 2) x x'
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1 h2
  have e : (φ (y + (1 / 2 : ℝ) • x) + φ (y - (1 / 2 : ℝ) • x)) / 2 -
      (φ (y + (1 / 2 : ℝ) • x') + φ (y - (1 / 2 : ℝ) • x')) / 2 =
      ((φ (y + (1 / 2 : ℝ) • x) - φ (y + (1 / 2 : ℝ) • x')) +
        (φ (y - (1 / 2 : ℝ) • x) - φ (y - (1 / 2 : ℝ) • x'))) / 2 := by ring
  rw [e, abs_div, abs_two]
  have := abs_add_le (φ (y + (1 / 2 : ℝ) • x) - φ (y + (1 / 2 : ℝ) • x'))
    (φ (y - (1 / 2 : ℝ) • x) - φ (y - (1 / 2 : ℝ) • x'))
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- The antithetic difference `Δ(W) = φ(y + W/2) - φ(y - W/2)` is `L`-Lipschitz. -/
theorem raw_lip_diff {φ : E → ℝ} {L : ℝ} (hφ : ∀ x x', |φ x - φ x'| ≤ L * ‖x - x'‖) (y : E) (x x' : E) :
    |(φ (y + (1 / 2 : ℝ) • x) - φ (y - (1 / 2 : ℝ) • x)) -
      (φ (y + (1 / 2 : ℝ) • x') - φ (y - (1 / 2 : ℝ) • x'))| ≤ L * ‖x - x'‖ := by
  have h := lip_antithetic hφ (s := (1 / 2 : ℝ)) (by norm_num) y x x'
  linarith [h, show 2 * (1 / 2 : ℝ) * L * ‖x - x'‖ = L * ‖x - x'‖ by ring]

theorem raw_integrable_minus {φ : E → ℝ} {L : ℝ} (hL : 0 ≤ L) (hφ : ∀ x x', |φ x - φ x'| ≤ L * ‖x - x'‖)
    (y : E) : Integrable (fun w => φ (y - (1 / 2 : ℝ) • w)) (stdGaussian E) := by
  simpa only [neg_smul, ← sub_eq_add_neg] using integrable_comp_affine hL hφ y (-(1 / 2 : ℝ))

theorem raw_integral_minus (φ : E → ℝ) (y : E) :
    ∫ w, φ (y - (1 / 2 : ℝ) • w) ∂stdGaussian E = ∫ w, φ (y + (1 / 2 : ℝ) • w) ∂stdGaussian E := by
  have h := integral_neg_eq (fun w : E => φ (y + (1 / 2 : ℝ) • w))
  simp only [smul_neg, ← sub_eq_add_neg] at h
  exact h

/-- The value read: `RawValueSpec`. -/
theorem rawValue_spec : RawValueSpec := by
  intro E _ _ _ _ _ φ L y ν ν' hL hφ hν hν'
  obtain ⟨hz0, m0, v0⟩ := raw_subG1 hν
  obtain ⟨hz1, m1, v1⟩ := raw_subG1 hν'
  obtain ⟨hn, hn0, hn2, hn2le⟩ := raw_noise_lin (1 / 2) (1 / 2) hz0 hz1 m0 m1 v0 v1
  set sm := smoothed φ (1 / 2) y with hsm
  set g : E → ℝ := fun x => (φ (y + (1 / 2 : ℝ) • x) + φ (y - (1 / 2 : ℝ) • x)) / 2 with hg
  have hgl : ∀ x x', |g x - g x'| ≤ L / 2 * ‖x - x'‖ := raw_lip_mean hφ y
  have hL2 : 0 ≤ L / 2 := by positivity
  have ha := integrable_comp_affine hL hφ y (1 / 2)
  have hb := raw_integrable_minus hL hφ y
  have hgi : Integrable g (stdGaussian E) := (ha.add hb).div_const 2
  have hgm : ∫ x, g x ∂stdGaussian E = sm := by
    rw [hg, integral_div, integral_add ha hb, raw_integral_minus, hsm]
    unfold smoothed
    ring
  set G : E → ℝ := fun x => g x - sm with hG
  have hGl : ∀ x x', |G x - G x'| ≤ L / 2 * ‖x - x'‖ := fun x x' => by
    simpa [hG] using hgl x x'
  have hGi : Integrable G (stdGaussian E) := hgi.sub (integrable_const sm)
  have hG2 : Integrable (fun x => G x ^ 2) (stdGaussian E) := raw_integrable_lip_pow (j := 2) hL2 hGl
  have hvar : ∫ x, G x ^ 2 ∂stdGaussian E ≤ (L / 2) ^ 2 := by
    have h := raw_integral_sq_le_of_lip hL2 hgl
    rw [hgm] at h
    exact h
  have e1 : (fun ξ : E × ℝ × ℝ => (obsP φ y ξ + obsM φ y ξ) / 2) =
      fun ξ => g ξ.1 + (1 / 2 * ξ.2.1 + 1 / 2 * ξ.2.2) := by
    funext ξ; simp only [obsP, obsM, hg]; ring
  have e2 : (fun ξ : E × ℝ × ℝ => ((obsP φ y ξ + obsM φ y ξ) / 2 - sm) ^ 2) =
      fun ξ => ((G ξ.1 + (1 / 2 * ξ.2.1 + 1 / 2 * ξ.2.2)) * (fun _ : E => (1 : ℝ)) ξ.1) ^ 2 := by
    funext ξ; simp only [obsP, obsM, hG, hg]; ring
  obtain ⟨hS, hSm⟩ := raw_integral_add_prod (μ := stdGaussian E) (ν := (ν : Measure ℝ).prod (ν' : Measure ℝ))
    hgi hn
  obtain ⟨hQ, hQm⟩ := raw_integral_sq_prod (μ := stdGaussian E) (ν := (ν : Measure ℝ).prod (ν' : Measure ℝ))
    (F := G) (K := fun _ => (1 : ℝ)) (by simpa using hG2) (by simpa using hGi) (integrable_const _) hn hn2 hn0
  unfold psStepLaw
  refine ⟨by rw [e1]; exact hS, by rw [e1, hSm, hgm, hn0, add_zero], by rw [e2]; exact hQ, ?_⟩
  rw [e2, hQm]
  simp only [mul_one, one_pow, integral_const, probReal_univ, one_smul]
  nlinarith [hvar, hn2le]

/-- The gradient read: `RawGradSpec`. -/
theorem rawGrad_spec : RawGradSpec := by
  intro E _ _ _ _ _ φ L y ν ν' hL hφ hν hν'
  obtain ⟨hz0, m0, v0⟩ := raw_subG1 hν
  obtain ⟨hz1, m1, v1⟩ := raw_subG1 hν'
  obtain ⟨he, he0, he2, he2le⟩ := raw_noise_lin 1 (-1) hz0 hz1 m0 m1 v0 v1
  set D : E → ℝ := fun x => φ (y + (1 / 2 : ℝ) • x) - φ (y - (1 / 2 : ℝ) • x) with hD
  have hDl : ∀ x x', |D x - D x'| ≤ L * ‖x - x'‖ := raw_lip_diff hφ y
  have hD0 : ∫ x, D x ∂stdGaussian E = 0 := integral_antithetic_eq_zero φ (1 / 2) y
  have ha := integrable_comp_affine_smul hL hφ y (1 / 2)
  have hb : Integrable (fun w => φ (y - (1 / 2 : ℝ) • w) • w) (stdGaussian E) := by
    simpa only [neg_smul, ← sub_eq_add_neg] using integrable_comp_affine_smul hL hφ y (-(1 / 2 : ℝ))
  have hid : Integrable (fun w : E => w) (stdGaussian E) := IsGaussian.integrable_id
  have hab : Integrable (fun w => φ (y + (1 / 2 : ℝ) • w) • w - φ (y - (1 / 2 : ℝ) • w) • w)
      (stdGaussian E) := ha.sub hb
  unfold psStepLaw
  set ρ : Measure (ℝ × ℝ) := (ν : Measure ℝ).prod (ν' : Measure ℝ) with hρ
  have e1 : (fun ξ : E × ℝ × ℝ => (obsP φ y ξ - obsM φ y ξ) • ξ.1) =
      fun ξ => (φ (y + (1 / 2 : ℝ) • ξ.1) • ξ.1 - φ (y - (1 / 2 : ℝ) • ξ.1) • ξ.1) +
        (1 * ξ.2.1 + -1 * ξ.2.2) • ξ.1 := by
    funext ξ
    simp only [obsP, obsM]
    module
  have hA : Integrable (fun ξ : E × ℝ × ℝ => φ (y + (1 / 2 : ℝ) • ξ.1) • ξ.1 - φ (y - (1 / 2 : ℝ) • ξ.1) • ξ.1)
      ((stdGaussian E).prod ρ) := hab.comp_fst ρ
  have hB : Integrable (fun ξ : E × ℝ × ℝ => (1 * ξ.2.1 + -1 * ξ.2.2) • ξ.1) ((stdGaussian E).prod ρ) :=
    raw_integrable_smul_snd (μ := stdGaussian E) (ν := ρ) (g := fun z : ℝ × ℝ => 1 * z.1 + -1 * z.2)
      (h := fun w : E => w) he hid
  have hAi : ∫ ξ : E × ℝ × ℝ, (φ (y + (1 / 2 : ℝ) • ξ.1) • ξ.1 - φ (y - (1 / 2 : ℝ) • ξ.1) • ξ.1)
      ∂((stdGaussian E).prod ρ) = steinGrad φ (1 / 2) y := by
    rw [raw_integral_fst (μ := stdGaussian E) (ν := ρ)
      (fun w : E => φ (y + (1 / 2 : ℝ) • w) • w - φ (y - (1 / 2 : ℝ) • w) • w), integral_sub ha hb,
      integral_comp_sub_smul, sub_neg_eq_add, ← two_smul ℝ]
    unfold steinGrad
    norm_num
  have hBi : ∫ ξ : E × ℝ × ℝ, (1 * ξ.2.1 + -1 * ξ.2.2) • ξ.1 ∂((stdGaussian E).prod ρ) = 0 := by
    rw [raw_integral_smul_snd (μ := stdGaussian E) (ν := ρ) (fun z : ℝ × ℝ => 1 * z.1 + -1 * z.2)
      (fun w : E => w), he0, zero_smul]
  refine ⟨by rw [e1]; exact hA.add hB, by rw [e1, integral_add hA hB, hAi, hBi, add_zero], fun u => ?_⟩
  have hK2 : Integrable (fun x : E => ⟪x, u⟫ ^ 2) (stdGaussian E) := by
    simpa [real_inner_comm] using raw_integrable_inner_pow u 2
  have hDK2 : Integrable (fun x => (D x * ⟪x, u⟫) ^ 2) (stdGaussian E) := by
    refine (raw_integrable_lip_inner (G := D) u (i := 2) (j := 2) hL hDl).congr
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [mul_pow, real_inner_comm]
  have hDK : Integrable (fun x => D x * ⟪x, u⟫ ^ 2) (stdGaussian E) := by
    refine (raw_integrable_lip_inner (G := D) u (i := 2) (j := 1) hL hDl).congr
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [pow_one, real_inner_comm]
  have e2 : (fun ξ : E × ℝ × ℝ => ((obsP φ y ξ - obsM φ y ξ) * ⟪ξ.1, u⟫) ^ 2) =
      fun ξ => ((D ξ.1 + (1 * ξ.2.1 + -1 * ξ.2.2)) * (fun x : E => ⟪x, u⟫) ξ.1) ^ 2 := by
    funext ξ
    simp only [obsP, obsM, hD]
    ring
  obtain ⟨hQ, hQm⟩ := raw_integral_sq_prod (μ := stdGaussian E) (ν := ρ) (F := D) (K := fun x => ⟪x, u⟫)
    hDK2 hDK hK2 he he2 he0
  refine ⟨by rw [e2]; exact hQ, ?_⟩
  have h1 : ∫ x, (D x * ⟪x, u⟫) ^ 2 ∂stdGaussian E ≤ 3 * Real.exp 1 * L ^ 2 * ‖u‖ ^ 2 := by
    have h := raw_integral_sq_mul_inner_sq_le hL hDl hD0 u
    calc ∫ x, (D x * ⟪x, u⟫) ^ 2 ∂stdGaussian E = ∫ x, D x ^ 2 * ⟪u, x⟫ ^ 2 ∂stdGaussian E :=
          integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [mul_pow, real_inner_comm])
      _ ≤ _ := h
  have h2 : ∫ x, ⟪x, u⟫ ^ 2 ∂stdGaussian E = ‖u‖ ^ 2 := by
    simpa [real_inner_comm] using raw_integral_inner_sq_std u
  rw [e2, hQm, h2]
  have hu2 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
  have h3 := mul_le_mul_of_nonneg_left he2le hu2
  nlinarith [h1, h3]

end Read

end BcoDim.Persp.ReadAux
