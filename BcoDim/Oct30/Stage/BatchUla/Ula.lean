/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Stage.BatchUla.Chain
public import BcoDim.Oct30.Stage.BatchUla.Fluct
public import BcoDim.Oct30.Stage.Gauss.Compare

@[expose] public section

/-!
# Lemma 5.6 of the paper, item 4: the chain with the exact gradient against the Gaussian ULA chain

Item 4 of Lemma 5.6 of the paper. At a fixed noise `z = (z_k)` the batch term of a step of the chain with
the exact gradient (Tilde.lean) is `h ĝ(W, z) = -√(2hν) √X(z) Z`, with `Z = Σ_j c_j(z) W_j` for a unit vector
`c(z)` of `ℝ^{B₀}` (`unitDir`, using `ν = h κ²/(4B₀)`), and `Z` is a standard Gaussian of
`E` (`map_sum_smul_std`). The Gaussian ULA chain `x̂' = (1 - a) x̂ - h ∇f̂(c + x̂) + √(2hν) Z` driven by
the same `Z`, whose law does not depend on `z`, is coupled to it: the difference of a step is the
drift difference, a `(1 - a)`-contraction (item 1), plus `√(2hν)(√X - 1) Z`, so in mean over the directions
`E ‖x̃' - x̂'‖² ≤ (1 - a)² ‖x̃ - x̂‖² + 2hνn (√X - 1)²`. The potential `b Q + (1 - a)² ‖x̃ - x̂‖²`,
`b = 1 - (1 - a)²`, `Q` the ghost sum of the second half, grows in mean
by at most `2hνn (√X(z_k) - 1)²` a step, and `‖x̄̃ - x̄̂‖² ≤ Q/burn`. On the noise event (Noise.lean),
`E_W ‖x̄̃ - x̄̂‖² ≤ 14 hνn/(b B₀) ≤ 2R²/(C₀B₀)` (`γνn = R²/(4C₀)`, `h = aγ`, `a ≤ 1/10`), and the mean of `x̄̃` over the
directions is within `√(2R²/(C₀B₀))` of the mean of the ULA chain (`norm_integral_tilde_sub_ula_le`).
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Oct30.Stage

open BcoDim.Oct30 BcoDim.Oct30.Count BcoDim.Oct30.Machine

section PathGen

variable {Q Ξ : Type} [MeasurableSpace Q] [MeasurableSpace Ξ] (S : Q → Ξ → Q)

/-- The last step of a path is independent of the rest, for independent steps of different laws. -/
theorem lintegral_pathMap_succ_pi {m : ℕ} (μ : Fin (m + 1) → Measure Ξ) [∀ k, SigmaFinite (μ k)]
    (hS : Measurable fun p : Q × Ξ => S p.1 p.2) {F : Q → ℝ≥0∞} (hF : Measurable F) (q : Q) :
    ∫⁻ ω, F (pathMap S (m + 1) q ω) ∂(Measure.pi μ) =
      ∫⁻ ω, ∫⁻ ξ, F (S (pathMap S m q ω) ξ) ∂(μ (Fin.last m)) ∂(Measure.pi fun k : Fin m => μ k.castSucc) := by
  have he := (measurePreserving_piFinSuccAbove μ (Fin.last m)).symm
  rw [← he.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) (fun ω => F (pathMap S (m + 1) q ω))]
  have hK : Measurable fun p : Ξ × (Fin m → Ξ) => F (S (pathMap S m q p.2) p.1) :=
    hF.comp (hS.comp (((measurable_pathMap S hS m).comp (measurable_const.prodMk measurable_snd)).prodMk
      measurable_fst))
  have hμ : (Measure.pi fun k : Fin m => μ ((Fin.last m).succAbove k)) =
      Measure.pi fun k : Fin m => μ k.castSucc := by
    simp_rw [Fin.succAbove_last]
  rw [hμ, ← lintegral_prod_symm _ hK.aemeasurable]
  refine lintegral_congr fun p => ?_
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
    Fin.insertNth_last', pathMap, Fin.init_snoc, Fin.snoc_last]

omit [MeasurableSpace Q] [MeasurableSpace Ξ] in
/-- A map of the states and of the inputs that intertwines two step maps intertwines their paths. -/
theorem pathMap_semiconj_map {Q' Ξ' : Type} (S' : Q' → Ξ' → Q') (π : Q → Q') (g : Ξ → Ξ')
    (hπ : ∀ q ξ, π (S q ξ) = S' (π q) (g ξ)) :
    ∀ (m : ℕ) (q : Q) (ω : Fin m → Ξ), π (pathMap S m q ω) = pathMap S' m (π q) (g ∘ ω)
  | 0, _, _ => rfl
  | m + 1, q, ω => by
    simp only [pathMap]
    rw [hπ, pathMap_semiconj_map S' π g hπ m q (Fin.init ω)]
    rfl

end PathGen

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

section Direction

/-- `Σ_j c_j W_j` for a unit vector `c` is a standard Gaussian. -/
theorem map_sum_smul_std {b : ℕ} (c : Fin b → ℝ) (hc : ∑ j, c j ^ 2 = 1) :
    (Measure.pi fun _ : Fin b => stdGaussian E).map (fun W => ∑ j, c j • W j) = stdGaussian E := by
  set A : PiLp 2 (fun _ : Fin b => E) → E := fun w => ∑ j, c j • w j
  have hA : Measurable A := Finset.measurable_sum _ fun j _ =>
    ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)).const_smul (c j)
  have h1 : (fun W : Fin b → E => ∑ j, c j • W j) = A ∘ WithLp.toLp 2 := rfl
  rw [h1, ← Measure.map_map hA (WithLp.measurable_toLp 2 _), map_pi_std_eq]
  apply Measure.ext_of_charFun
  ext t
  have hAA : ∀ (w : PiLp 2 (fun _ : Fin b => E)) (u : E),
      ⟪A w, u⟫ = ⟪w, (WithLp.toLp 2 (fun j : Fin b => c j • u) : PiLp 2 (fun _ : Fin b => E))⟫ := fun w u => by
    simp only [A, sum_inner, real_inner_smul_left, PiLp.inner_apply, real_inner_smul_right]
  rw [charFun_map_std hA hAA, charFun_stdGaussian, charFun_stdGaussian]
  have hn : ‖(WithLp.toLp 2 (fun j : Fin b => c j • t) : PiLp 2 (fun _ : Fin b => E))‖ ^ 2 = ‖t‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_mul, hc, one_mul]
  simp_rw [← Complex.ofReal_pow, hn]

variable (P : OctParams)

end Direction

section Ula

variable (P : OctParams) (φ : E → ℝ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `E ‖A + s G‖² = ‖A‖² + s² n` under `N(0, I)`. -/
theorem integral_norm_add_smul_std [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (A : E) (s : ℝ) :
    Integrable (fun x : E => ‖A + s • x‖ ^ 2) (stdGaussian E) ∧
      ∫ x, ‖A + s • x‖ ^ 2 ∂stdGaussian E = ‖A‖ ^ 2 + s ^ 2 * Module.finrank ℝ E := by
  have e : (fun x : E => ‖A + s • x‖ ^ 2) = fun x => (‖A‖ ^ 2 + (2 * s) * ⟪A, x⟫) + s ^ 2 * ‖x‖ ^ 2 :=
    funext fun x => by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
  have i1 := (integrable_inner_std A).const_mul (2 * s)
  have i2 := (integrable_norm_pow_std (E := E) 2).const_mul (s ^ 2)
  have i0 : Integrable (fun x : E => ‖A‖ ^ 2 + (2 * s) * ⟪A, x⟫) (stdGaussian E) := (integrable_const _).add i1
  refine ⟨by rw [e]; exact i0.add i2, ?_⟩
  rw [e, integral_add (f := fun x : E => ‖A‖ ^ 2 + (2 * s) * ⟪A, x⟫) (g := fun x => s ^ 2 * ‖x‖ ^ 2) i0 i2,
    integral_add (f := fun _ : E => ‖A‖ ^ 2) (g := fun x => (2 * s) * ⟪A, x⟫) (integrable_const _) i1,
    integral_const_mul, integral_const_mul, integral_inner_std, integral_norm_sq_std, integral_const,
    probReal_univ, one_smul]
  ring

end Ula

end BcoDim.Oct30.Stage
