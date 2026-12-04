/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.NoiseMoments
public import BcoDim.Count.Smooth
public import BcoDim.Stage.AntiConc.Gradient

@[expose] public section

/-!
# Moments of the batch gradient estimate of a stage (for the bill and the step map of Lemma 5.5 of the paper)

The facts on one step of the chain of a stage:

* the antithetic noise `ζ_j = z(2j) - z(2j+1)` of pair `j` has `E ζ_j ζ_k = 2 [j = k]`
  (`integral_noise_pair_mul`), so `E ‖v - Σ_j ζ_j u_j‖² = ‖v‖² + 2 Σ_j ‖u_j‖²`;
* a sum of `k` i.i.d. centred square-integrable vectors has `E ‖Σ_j Y_j‖² = k E ‖Y‖²` (`integral_norm_sq_sum_pi`);
* the smoothed loss `f̂ = smoothed φ s` of a convex `L`-Lipschitz `φ` is convex and `L`-Lipschitz
  (`convexOn_smoothed`, `lip_smoothed`), its gradient `steinGrad φ s` has norm at most `L` (`norm_steinGrad_le`), and
  `f̂(x) - f̂(w) ≤ ⟪∇f̂(x), x - w⟫` (`smoothed_sub_le_inner`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage

open BcoDim BcoDim.Count

section Noise

theorem integrable_noise_pair (j : ℕ) : Integrable (fun z : ℕ → ℝ => z (2 * j) - z (2 * j + 1)) noise :=
  (integrable_noise_coord _).sub (integrable_noise_coord _)

theorem integral_noise_pair (j : ℕ) : ∫ z, (z (2 * j) - z (2 * j + 1)) ∂noise = 0 := by
  rw [integral_sub (integrable_noise_coord _) (integrable_noise_coord _), integral_noise_coord,
    integral_noise_coord, sub_zero]

theorem integrable_noise_pair_mul (j k : ℕ) :
    Integrable (fun z : ℕ → ℝ => (z (2 * j) - z (2 * j + 1)) * (z (2 * k) - z (2 * k + 1))) noise := by
  have e : (fun z : ℕ → ℝ => (z (2 * j) - z (2 * j + 1)) * (z (2 * k) - z (2 * k + 1))) =
      fun z => z (2 * j) * z (2 * k) - z (2 * j) * z (2 * k + 1) - z (2 * j + 1) * z (2 * k) +
        z (2 * j + 1) * z (2 * k + 1) := funext fun z => by ring
  rw [e]
  exact (((integrable_noise_coord_mul _ _).sub (integrable_noise_coord_mul _ _)).sub
    (integrable_noise_coord_mul _ _)).add (integrable_noise_coord_mul _ _)

/-- `E ζ_j ζ_k = 2 [j = k]` for the antithetic noises `ζ_j = z(2j) - z(2j+1)`. -/
theorem integral_noise_pair_mul (j k : ℕ) :
    ∫ z, (z (2 * j) - z (2 * j + 1)) * (z (2 * k) - z (2 * k + 1)) ∂noise = if j = k then 2 else 0 := by
  have e : (fun z : ℕ → ℝ => (z (2 * j) - z (2 * j + 1)) * (z (2 * k) - z (2 * k + 1))) =
      fun z => z (2 * j) * z (2 * k) - z (2 * j) * z (2 * k + 1) - z (2 * j + 1) * z (2 * k) +
        z (2 * j + 1) * z (2 * k + 1) := funext fun z => by ring
  have i1 : Integrable (fun z : ℕ → ℝ => z (2 * j) * z (2 * k)) noise := integrable_noise_coord_mul _ _
  have i2 : Integrable (fun z : ℕ → ℝ => z (2 * j) * z (2 * k + 1)) noise := integrable_noise_coord_mul _ _
  have i3 : Integrable (fun z : ℕ → ℝ => z (2 * j + 1) * z (2 * k)) noise := integrable_noise_coord_mul _ _
  have i4 : Integrable (fun z : ℕ → ℝ => z (2 * j + 1) * z (2 * k + 1)) noise := integrable_noise_coord_mul _ _
  have i12 : Integrable (fun z : ℕ → ℝ => z (2 * j) * z (2 * k) - z (2 * j) * z (2 * k + 1)) noise := i1.sub i2
  have i123 : Integrable (fun z : ℕ → ℝ => z (2 * j) * z (2 * k) - z (2 * j) * z (2 * k + 1) -
      z (2 * j + 1) * z (2 * k)) noise := i12.sub i3
  rw [e, integral_add i123 i4, integral_sub i12 i3, integral_sub i1 i2, integral_noise_coord_mul,
    integral_noise_coord_mul, integral_noise_coord_mul, integral_noise_coord_mul]
  by_cases h : j = k
  · subst h; simp only [ite_true]; norm_num
  · have h1 : 2 * j ≠ 2 * k := by omega
    have h2 : 2 * j ≠ 2 * k + 1 := by omega
    have h3 : 2 * j + 1 ≠ 2 * k := by omega
    have h4 : 2 * j + 1 ≠ 2 * k + 1 := by omega
    simp only [h, h1, h2, h3, h4, ite_false]; norm_num

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_sub_sum_smul_sq (v : E) {k : ℕ} (c : Fin k → ℝ) (u : Fin k → E) :
    ‖v - ∑ j, c j • u j‖ ^ 2 =
      ‖v‖ ^ 2 - 2 * ∑ j, c j * ⟪v, u j⟫ + ∑ j, ∑ l, c j * (c l * ⟪u j, u l⟫) := by
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (∑ j, c j • u j), inner_sum, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
  congr 1
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

end Noise

section Pi

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]

theorem integrable_comp_eval_pi {k : ℕ} {g : α → ℝ} (hg : Integrable g μ) (j : Fin k) :
    Integrable (fun ω : Fin k → α => g (ω j)) (Measure.pi fun _ => μ) :=
  ((measurePreserving_eval (fun _ : Fin k => μ) j).integrable_comp hg.aestronglyMeasurable).2 hg

theorem integral_comp_eval_pi {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {g : α → F}
    (hg : AEStronglyMeasurable g μ) (j : Fin k) :
    ∫ ω, g (ω j) ∂Measure.pi (fun _ : Fin k => μ) = ∫ a, g a ∂μ := by
  have hmp := measurePreserving_eval (fun _ : Fin k => μ) j
  rw [← hmp.map_eq] at hg
  rw [← integral_map hmp.measurable.aemeasurable hg, hmp.map_eq]

omit [CompleteSpace E] in
theorem integrable_inner_eval_pi {Y : α → E} (hY : Integrable Y μ) (hY2 : Integrable (fun a => ‖Y a‖ ^ 2) μ)
    {k : ℕ} (j l : Fin k) :
    Integrable (fun ω : Fin k → α => ⟪Y (ω j), Y (ω l)⟫) (Measure.pi fun _ : Fin k => μ) := by
  have hsq : ∀ j : Fin k, Integrable (fun ω : Fin k → α => ‖Y (ω j)‖ ^ 2) (Measure.pi fun _ : Fin k => μ) :=
    fun j => integrable_comp_eval_pi μ hY2 j
  have hYj : ∀ j : Fin k, AEStronglyMeasurable (fun ω : Fin k → α => Y (ω j)) (Measure.pi fun _ : Fin k => μ) :=
    fun j => hY.aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurePreserving_eval (fun _ : Fin k => μ) j).quasiMeasurePreserving
  refine Integrable.mono' (((hsq j).add (hsq l)).div_const 2) ((hYj j).inner (hYj l))
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  show |⟪Y (ω j), Y (ω l)⟫| ≤ (‖Y (ω j)‖ ^ 2 + ‖Y (ω l)‖ ^ 2) / 2
  have h1 := abs_real_inner_le_norm (Y (ω j)) (Y (ω l))
  nlinarith [sq_nonneg (‖Y (ω j)‖ - ‖Y (ω l)‖)]

omit [CompleteSpace E] in
theorem norm_sq_sum_eq_sum_inner {k : ℕ} (v : Fin k → E) : ‖∑ j, v j‖ ^ 2 = ∑ j, ∑ l, ⟪v j, v l⟫ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]; simp only [inner_sum]

theorem integrable_norm_sq_sum_pi {Y : α → E} (hY : Integrable Y μ) (hY2 : Integrable (fun a => ‖Y a‖ ^ 2) μ)
    (k : ℕ) : Integrable (fun ω : Fin k → α => ‖∑ j : Fin k, Y (ω j)‖ ^ 2) (Measure.pi fun _ : Fin k => μ) := by
  simp_rw [norm_sq_sum_eq_sum_inner]
  exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => integrable_inner_eval_pi μ hY hY2 j l

/-- `E ‖Σ_j Y_j‖² = k E ‖Y‖²` for `k` i.i.d. centred square-integrable vectors. -/
theorem integral_norm_sq_sum_pi {Y : α → E} (hY : Integrable Y μ) (hY2 : Integrable (fun a => ‖Y a‖ ^ 2) μ)
    (h0 : ∫ a, Y a ∂μ = 0) (k : ℕ) :
    ∫ ω, ‖∑ j : Fin k, Y (ω j)‖ ^ 2 ∂Measure.pi (fun _ : Fin k => μ) = k * ∫ a, ‖Y a‖ ^ 2 ∂μ := by
  set P := Measure.pi fun _ : Fin k => μ
  have hexp : ∀ ω : Fin k → α, ‖∑ j, Y (ω j)‖ ^ 2 = ∑ j, ∑ l, ⟪Y (ω j), Y (ω l)⟫ := fun ω =>
    norm_sq_sum_eq_sum_inner _
  have hint : ∀ j l : Fin k, Integrable (fun ω : Fin k → α => ⟪Y (ω j), Y (ω l)⟫) P := fun j l =>
    integrable_inner_eval_pi μ hY hY2 j l
  -- the off-diagonal terms vanish
  have hoff : ∀ j l : Fin k, j ≠ l → ∫ ω, ⟪Y (ω j), Y (ω l)⟫ ∂P = 0 := fun j l hjl => by
    have hmap : P.map (fun ω : Fin k → α => (ω j, ω l)) = μ.prod μ := by
      have := Measure.infinitePi_map_eval_prod (P := fun _ : Fin k => μ) hjl
      rwa [Measure.infinitePi_eq_pi] at this
    have hm : Measurable fun ω : Fin k → α => (ω j, ω l) :=
      (measurable_pi_apply j).prodMk (measurable_pi_apply l)
    have hg : AEStronglyMeasurable (fun p : α × α => ⟪Y p.1, Y p.2⟫) (μ.prod μ) :=
      hY.aestronglyMeasurable.comp_fst.inner hY.aestronglyMeasurable.comp_snd
    rw [← hmap] at hg
    have e := integral_map hm.aemeasurable hg
    rw [hmap] at e
    rw [← e]
    have hgi : Integrable (fun p : α × α => ⟪Y p.1, Y p.2⟫) (μ.prod μ) := by
      refine Integrable.mono' (hY.norm.mul_prod hY.norm) (by rwa [← hmap])
        (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
    rw [integral_prod _ hgi]
    simp_rw [integral_inner hY, h0, inner_zero_right, integral_zero]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hint j l]
  have hdiag : ∀ j l : Fin k, ∫ ω, ⟪Y (ω j), Y (ω l)⟫ ∂P = if j = l then ∫ a, ‖Y a‖ ^ 2 ∂μ else 0 :=
    fun j l => by
      by_cases h : j = l
      · subst h
        simp only [ite_true, real_inner_self_eq_norm_sq]
        exact integral_comp_eval_pi μ hY2.aestronglyMeasurable j
      · rw [ite_eq_right h]; exact hoff j l h
  simp_rw [integral_finsetSum _ fun l _ => hint _ l, hdiag, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Pi

section Smoothed

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

theorem lip_smoothed {φ : E → ℝ} {L : ℝ} (hL : 0 ≤ L) (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (s : ℝ) (x y : E) :
    |smoothed φ s x - smoothed φ s y| ≤ L * ‖x - y‖ := by
  unfold smoothed
  rw [← integral_sub (integrable_comp_affine hL hφ x s) (integrable_comp_affine hL hφ y s)]
  calc |∫ w, (φ (x + s • w) - φ (y + s • w)) ∂stdGaussian E|
      ≤ ∫ w, |φ (x + s • w) - φ (y + s • w)| ∂stdGaussian E := abs_integral_le_integral_abs
    _ ≤ ∫ _w, L * ‖x - y‖ ∂stdGaussian E := by
        refine integral_mono ((integrable_comp_affine hL hφ x s).sub
          (integrable_comp_affine hL hφ y s)).abs (integrable_const _) fun w => ?_
        have := hφ (x + s • w) (y + s • w)
        rwa [add_sub_add_right_eq_sub] at this
    _ = L * ‖x - y‖ := by rw [integral_const, probReal_univ, one_smul]

theorem convexOn_smoothed {φ : E → ℝ} {L : ℝ} (hL : 0 ≤ L) (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    (hc : ConvexOn ℝ Set.univ φ) (s : ℝ) : ConvexOn ℝ Set.univ (smoothed φ s) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  unfold smoothed
  have hx := integrable_comp_affine hL hφ x s
  have hy := integrable_comp_affine hL hφ y s
  rw [smul_eq_mul, smul_eq_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hx.const_mul a) (hy.const_mul b)]
  refine integral_mono (integrable_comp_affine hL hφ _ s) ((hx.const_mul a).add (hy.const_mul b)) fun w => ?_
  have e1 : a • (x + s • w) + b • (y + s • w) = a • x + b • y + (a + b) • (s • w) := by
    rw [smul_add, smul_add, add_smul]; abel
  have e : a • x + b • y + s • w = a • (x + s • w) + b • (y + s • w) := by rw [e1, hab, one_smul]
  have := hc.2 (Set.mem_univ (x + s • w)) (Set.mem_univ (y + s • w)) ha hb hab
  simp only [smul_eq_mul] at this
  show φ (a • x + b • y + s • w) ≤ a * φ (x + s • w) + b * φ (y + s • w)
  rw [e]; exact this

/-- `‖∇f̂‖ ≤ L`: the gradient of an `L`-Lipschitz function. -/
theorem norm_steinGrad_le {φ : E → ℝ} {L s : ℝ} (hL : 0 ≤ L) (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    (hs : 0 < s) (y : E) : ‖steinGrad φ s y‖ ≤ L := by
  have hd := hasGradientAt_smoothed hL hφ hs y
  rw [hasGradientAt_iff_hasFDerivAt] at hd
  have hlip : LipschitzWith ⟨L, hL⟩ (smoothed φ s) := lipschitzWith_of_lip hL (lip_smoothed hL hφ s)
  have := hd.le_of_lipschitz hlip
  rwa [LinearIsometryEquiv.norm_map] at this

/-- First-order convexity of `f̂`: `f̂(x) - f̂(w) ≤ ⟪∇f̂(x), x - w⟫`. -/
theorem smoothed_sub_le_inner {φ : E → ℝ} {L s : ℝ} (hL : 0 ≤ L) (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    (hc : ConvexOn ℝ Set.univ φ) (hs : 0 < s) (x w : E) :
    smoothed φ s x - smoothed φ s w ≤ ⟪steinGrad φ s x, x - w⟫ := by
  have h := convex_ineq (convexOn_smoothed hL hφ hc s) (fun y => hasGradientAt_smoothed hL hφ hs y) x w
  have e : w - x = -(x - w) := by abel
  rw [e, inner_neg_right] at h
  linarith

end Smoothed

end BcoDim.Stage
