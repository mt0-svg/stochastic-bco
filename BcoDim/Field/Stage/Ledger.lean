/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.BatchUla.Chain

@[expose] public section

/-!
# Means along the path of a chain

Three facts on `pathMap S m q` under i.i.d. inputs of law `μ`, each by induction on `m` through
`lintegral_pathMap_succ`:

* `lintegral_pathMap_le_of_step`: if one step does not raise the mean of `F` (`∫ F(S q ξ) dμ ≤ F q` at every state),
  neither does the path. With `F = exp(A)` for an accumulator `A` of the state this is the exponential
  supermartingale bound at the last step, which Markov's inequality turns into a tail (`meas_pathMap_ge_le`).
* `lintegral_pathMap_le_add`: if one step raises the mean of `F` by at most `c`, `m` steps raise it by at most `m c`.
* `lintegral_pathMap_proj`: if a function `π` of the state follows a chain `S'` driven by inputs `g q ξ` whose law is
  `μ'` at every state, the law of `π` along the path is that of the path of `S'` under i.i.d. inputs of law `μ'`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BcoDim.Stage

variable {Q Ξ : Type} [MeasurableSpace Q] [MeasurableSpace Ξ] (S : Q → Ξ → Q)

/-- A mean that one step does not raise is not raised along the path. -/
theorem lintegral_pathMap_le_of_step (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (hS : Measurable fun p : Q × Ξ => S p.1 p.2) {F : Q → ℝ≥0∞} (hF : Measurable F)
    (hstep : ∀ q, ∫⁻ ξ, F (S q ξ) ∂μ ≤ F q) :
    ∀ (m : ℕ) (q : Q), ∫⁻ ω, F (pathMap S m q ω) ∂(Measure.pi fun _ : Fin m => μ) ≤ F q := by
  intro m
  induction m with
  | zero =>
    intro q
    simp only [pathMap, lintegral_const, measure_univ, mul_one, le_refl]
  | succ m ih =>
    intro q
    rw [lintegral_pathMap_succ S μ hS hF m q]
    exact (lintegral_mono fun ω => hstep _).trans (ih q)

/-- A mean that one step raises by at most `c` is raised by at most `m c` along `m` steps. -/
theorem lintegral_pathMap_le_add (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (hS : Measurable fun p : Q × Ξ => S p.1 p.2) {F : Q → ℝ≥0∞} (hF : Measurable F) (c : ℝ≥0∞)
    (hstep : ∀ q, ∫⁻ ξ, F (S q ξ) ∂μ ≤ F q + c) :
    ∀ (m : ℕ) (q : Q), ∫⁻ ω, F (pathMap S m q ω) ∂(Measure.pi fun _ : Fin m => μ) ≤ F q + m * c := by
  intro m
  induction m with
  | zero =>
    intro q
    simp only [pathMap, lintegral_const, measure_univ, mul_one, CharP.cast_eq_zero, zero_mul, add_zero, le_refl]
  | succ m ih =>
    intro q
    have hFm : Measurable fun ω : Fin m → Ξ => F (pathMap S m q ω) :=
      hF.comp ((measurable_pathMap S hS m).comp (measurable_const.prodMk measurable_id))
    rw [lintegral_pathMap_succ S μ hS hF m q]
    calc ∫⁻ ω, ∫⁻ ξ, F (S (pathMap S m q ω) ξ) ∂μ ∂(Measure.pi fun _ : Fin m => μ)
        ≤ ∫⁻ ω, (F (pathMap S m q ω) + c) ∂(Measure.pi fun _ : Fin m => μ) := lintegral_mono fun ω => hstep _
      _ = ∫⁻ ω, F (pathMap S m q ω) ∂(Measure.pi fun _ : Fin m => μ) + c := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ F q + m * c + c := add_le_add (ih q) le_rfl
      _ = F q + ((m + 1 : ℕ) : ℝ≥0∞) * c := by
          rw [add_assoc, Nat.cast_succ, add_mul, one_mul]

/-- Markov's inequality on an exponential accumulator: if one step does not raise `E exp(A)`, then
`Pr(A_m ≥ A_0 + L) ≤ exp(-L)`. -/
theorem meas_pathMap_ge_le (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (hS : Measurable fun p : Q × Ξ => S p.1 p.2) {A : Q → ℝ} (hA : Measurable A)
    (hstep : ∀ q, ∫⁻ ξ, ENNReal.ofReal (Real.exp (A (S q ξ))) ∂μ ≤ ENNReal.ofReal (Real.exp (A q)))
    (m : ℕ) (q : Q) (L : ℝ) :
    (Measure.pi fun _ : Fin m => μ) {ω | A q + L ≤ A (pathMap S m q ω)} ≤ ENNReal.ofReal (Real.exp (-L)) := by
  have hF : Measurable fun q : Q => ENNReal.ofReal (Real.exp (A q)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hA)
  have hmean := lintegral_pathMap_le_of_step S μ hS hF hstep m q
  have hm : AEMeasurable (fun ω : Fin m → Ξ => ENNReal.ofReal (Real.exp (A (pathMap S m q ω))))
      (Measure.pi fun _ : Fin m => μ) :=
    (hF.comp ((measurable_pathMap S hS m).comp (measurable_const.prodMk measurable_id))).aemeasurable
  have hpos : ENNReal.ofReal (Real.exp (A q + L)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos _
  have hsub : {ω : Fin m → Ξ | A q + L ≤ A (pathMap S m q ω)} ⊆
      {ω | ENNReal.ofReal (Real.exp (A q + L)) ≤ ENNReal.ofReal (Real.exp (A (pathMap S m q ω)))} :=
    fun ω hω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hω)
  calc (Measure.pi fun _ : Fin m => μ) {ω | A q + L ≤ A (pathMap S m q ω)}
      ≤ (Measure.pi fun _ : Fin m => μ)
          {ω | ENNReal.ofReal (Real.exp (A q + L)) ≤ ENNReal.ofReal (Real.exp (A (pathMap S m q ω)))} :=
        measure_mono hsub
    _ ≤ (∫⁻ ω, ENNReal.ofReal (Real.exp (A (pathMap S m q ω))) ∂(Measure.pi fun _ : Fin m => μ)) /
          ENNReal.ofReal (Real.exp (A q + L)) := meas_ge_le_lintegral_div hm hpos ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (A q)) / ENNReal.ofReal (Real.exp (A q + L)) := ENNReal.div_le_div_right hmean _
    _ = ENNReal.ofReal (Real.exp (-L)) := by
        rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
        congr 2
        ring

variable {Q' Ξ' : Type} [MeasurableSpace Q'] [MeasurableSpace Ξ'] (S' : Q' → Ξ' → Q')

/-- A function `π` of the state that follows the chain `S'` driven by inputs `g q ξ` of law `μ'` at every state has,
along the path, the law of the path of `S'` under i.i.d. inputs of law `μ'`. -/
theorem lintegral_pathMap_proj (μ : Measure Ξ) [IsProbabilityMeasure μ] (μ' : Measure Ξ') [IsProbabilityMeasure μ']
    (hS : Measurable fun p : Q × Ξ => S p.1 p.2) (hS' : Measurable fun p : Q' × Ξ' => S' p.1 p.2)
    (π : Q → Q') (hπ : Measurable π) (g : Q → Ξ → Ξ') (hg : Measurable fun p : Q × Ξ => g p.1 p.2)
    (hsemi : ∀ q ξ, π (S q ξ) = S' (π q) (g q ξ)) (hlaw : ∀ q, μ.map (g q) = μ') :
    ∀ (m : ℕ) (q : Q) {F : Q' → ℝ≥0∞}, Measurable F →
      ∫⁻ ω, F (π (pathMap S m q ω)) ∂(Measure.pi fun _ : Fin m => μ) =
        ∫⁻ v, F (pathMap S' m (π q) v) ∂(Measure.pi fun _ : Fin m => μ') := by
  intro m
  induction m with
  | zero =>
    intro q F _
    simp only [pathMap, lintegral_const, measure_univ, mul_one]
  | succ m ih =>
    intro q F hF
    have hH : Measurable fun q' : Q' => ∫⁻ z, F (S' q' z) ∂μ' :=
      (hF.comp hS').lintegral_prod_right'
    have hFπ : Measurable fun q₀ : Q => F (π q₀) := hF.comp hπ
    rw [lintegral_pathMap_succ S μ hS hFπ m q, lintegral_pathMap_succ S' μ' hS' hF m (π q)]
    have hin : ∀ q₀ : Q, ∫⁻ ξ, F (π (S q₀ ξ)) ∂μ = ∫⁻ z, F (S' (π q₀) z) ∂μ' := fun q₀ => by
      have hgq : Measurable (g q₀) := hg.comp (measurable_const.prodMk measurable_id)
      simp_rw [hsemi]
      have hK : Measurable fun z : Ξ' => F (S' (π q₀) z) := hF.comp (hS'.comp (measurable_const.prodMk measurable_id))
      rw [← hlaw q₀, lintegral_map hK hgq]
    simp_rw [hin]
    exact ih q hH

end BcoDim.Stage
