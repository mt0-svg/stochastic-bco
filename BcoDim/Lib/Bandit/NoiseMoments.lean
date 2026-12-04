/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Game
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# The first two moments of weighted sums of the noise

The noise is i.i.d. `N(0, 1)` (`noise`, Game.lean). For finitely many rounds `s` and weights `a`, the sum
`Σ_{t ∈ s} a t z t` has mean `0` and second moment `Σ_{t ∈ s} (a t)²`:
the coordinates have mean `0` and second moment `1` and are independent
(`iIndepFun_infinitePi`).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace BcoDim.Lib.Bandit

lemma noise_map_eval (t : ℕ) : noise.map (fun z : ℕ → ℝ => z t) = gaussianReal 0 1 :=
  Measure.infinitePi_map_eval (fun _ : ℕ => gaussianReal 0 1) t

lemma memLp_noise_coord (t : ℕ) {p : ENNReal} (hp : p ≠ ⊤) : MemLp (fun z : ℕ → ℝ => z t) p noise := by
  have h := memLp_id_gaussianReal' (μ := 0) (v := 1) p hp
  rw [← noise_map_eval t] at h
  exact (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply t).aemeasurable).1 h

lemma integrable_noise_coord (t : ℕ) : Integrable (fun z : ℕ → ℝ => z t) noise := by
  exact (memLp_noise_coord t ENNReal.one_ne_top).integrable le_rfl

lemma integral_noise_coord (t : ℕ) : ∫ z, z t ∂noise = 0 := by
  have h := integral_map (μ := noise) (measurable_pi_apply t).aemeasurable
    (aestronglyMeasurable_id (μ := noise.map fun z : ℕ → ℝ => z t))
  simp only [id] at h
  rw [← h, noise_map_eval t, integral_id_gaussianReal]

lemma integral_noise_coord_sq (t : ℕ) : ∫ z, z t * z t ∂noise = 1 := by
  have hv : Var[fun x : ℝ => x; gaussianReal 0 1] = 1 := by
    rw [variance_fun_id_gaussianReal]; rfl
  rw [variance_of_integral_eq_zero aemeasurable_id' (integral_id_gaussianReal)] at hv
  have h := integral_map (μ := noise) (measurable_pi_apply t).aemeasurable
    ((continuous_pow 2).aestronglyMeasurable (μ := noise.map fun z : ℕ → ℝ => z t))
  rw [noise_map_eval t] at h
  rw [← hv, h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => by simp only; ring)

lemma integrable_noise_coord_mul (t u : ℕ) : Integrable (fun z : ℕ → ℝ => z t * z u) noise :=
  (memLp_noise_coord t (p := 2) ENNReal.ofNat_ne_top).integrable_mul
    (memLp_noise_coord u (p := 2) ENNReal.ofNat_ne_top)

lemma integral_noise_coord_mul (t u : ℕ) :
    ∫ z, z t * z u ∂noise = if t = u then 1 else 0 := by
  by_cases htu : t = u
  · subst htu
    rw [ite_eq_left rfl, integral_noise_coord_sq]
  · rw [ite_eq_right htu]
    have hind : iIndepFun (fun t (z : ℕ → ℝ) => z t) noise :=
      iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ (x : ℝ) => x)
        fun _ => measurable_id
    rw [(hind.indepFun htu).integral_fun_mul_eq_mul_integral
      (measurable_pi_apply t).aestronglyMeasurable (measurable_pi_apply u).aestronglyMeasurable]
    show (∫ z, z t ∂noise) * ∫ z, z u ∂noise = 0
    rw [integral_noise_coord, zero_mul]

variable (s : Finset ℕ) (a : ℕ → ℝ)

end BcoDim.Lib.Bandit
