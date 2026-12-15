/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Origin.Est
public import BcoDim.Origin.Gauss.Est
public import BcoDim.Origin.Gauss.Value
public import BcoDim.Origin.Spec.Value
public import BcoDim.Lib.Bandit.PairRead

/-!
# Gaussian pairs of plays: the estimates, the differences, their moments and their bills

The tests of the origin and the tilt are schedules of pairs (`BcoDim.Lib.Bandit.pairRead`) whose pair `k` plays
`fr (ix i) (x₀ i + s W)` and `fr (ix i) (x₁ i + s W')` from a seed `(W, W')` of two standard Gaussian vectors
(`gaussQ`). Under the noise laws, a pair's observations make, with its seed, a point of the law
`estLaw E (N (2k)) (N (2k + 1))`: the estimate of Lemma "Two-point estimate" of version 1.2 of the paper (`estObs`, at `x₀ = x₁`) is `estVal` of that
point and the value test's difference (`diffObs`, at `x₁ = 0`, `s = 1/2`) is `valDiff`. Their moments under the class N3
(`estVal_moments`) and the bill of a pair (`lintegral_bill_pair_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib.Bandit BcoDim.Count BcoDim.Stage

namespace BcoDim.Origin

variable {X κ ι E : Type} [MeasurableSpace X] [MeasurableSpace κ] [MeasurableSpace ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The two plays of a pair from the seed `(W, W')`: `fr (ix i) (x₀ i + s W)` and `fr (ix i) (x₁ i + s W')`. -/
noncomputable def gaussQ (fr : κ → E → X) (ix : ι → κ) (x₀ x₁ : ι → E) (s : ℝ) : Fin 2 → ι × (E × E) → X :=
  ![fun p => fr (ix p.1) (x₀ p.1 + s • p.2.1), fun p => fr (ix p.1) (x₁ p.1 + s • p.2.2)]

theorem measurable_gaussQ {fr : κ → E → X} (hfr : Measurable fun p : κ × E => fr p.1 p.2) {ix : ι → κ}
    (hix : Measurable ix) {x₀ x₁ : ι → E} (h₀ : Measurable x₀) (h₁ : Measurable x₁) (s : ℝ) :
    ∀ a, Measurable (gaussQ fr ix x₀ x₁ s a) := by
  intro a
  fin_cases a
  · exact hfr.comp ((hix.comp measurable_fst).prodMk ((h₀.comp measurable_fst).add
      ((measurable_fst.comp measurable_snd).const_smul s)))
  · exact hfr.comp ((hix.comp measurable_fst).prodMk ((h₁.comp measurable_fst).add
      ((measurable_snd.comp measurable_snd).const_smul s)))

/-- The estimate of Lemma "Two-point estimate" of version 1.2 of the paper from a pair's seed and observations: `s⁻¹ (H₀ - H₁) W`. -/
noncomputable def estObs (s : ℝ) (u : (E × E) × (ℝ × ℝ)) : E := (s⁻¹ * (u.2.1 - u.2.2)) • u.1.1

theorem measurable_estObs (s : ℝ) : Measurable (estObs (E := E) s) := by
  unfold estObs
  have hE : Measurable fun u : (E × E) × (ℝ × ℝ) => u.1.1 := measurable_fst.comp measurable_fst
  exact (measurable_const.mul ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd))).smul hE

/-- The difference of the value test from a pair's observations: `H₀ - H₁`. -/
def diffObs (u : (E × E) × (ℝ × ℝ)) : ℝ := u.2.1 - u.2.2

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_diffObs : Measurable (diffObs (E := E)) :=
  (measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)

omit [MeasurableSpace X] [MeasurableSpace κ] [MeasurableSpace ι] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
/-- A pair at one point reads the estimate of Lemma "Two-point estimate" of version 1.2 of the paper. -/
theorem estObs_pairNoisy (φ : X → ℝ) (fr : κ → E → X) (ix : ι → κ) (x : ι → E) (s : ℝ) (i : ι)
    (u : (E × E) × (ℝ × ℝ)) :
    estObs s (pairNoisy φ (gaussQ fr ix x x s) i u) = estVal (fun y => φ (fr (ix i) y)) s (x i) u := by
  simp [estObs, pairNoisy, gaussQ, estVal]

omit [MeasurableSpace X] [MeasurableSpace κ] [MeasurableSpace ι] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
/-- A pair at `o` and at the frame's origin reads the value test's difference. -/
theorem diffObs_pairNoisy (φ : X → ℝ) (fr : κ → E → X) (ix : ι → κ) (x : ι → E) (i : ι)
    (u : (E × E) × (ℝ × ℝ)) :
    diffObs (pairNoisy φ (gaussQ fr ix x (fun _ => 0) (1 / 2)) i u) = valDiff (fun y => φ (fr (ix i) y)) (x i) u := by
  simp [diffObs, pairNoisy, gaussQ, valDiff]

/-- The moments of Lemma "Two-point estimate" of version 1.2 of the paper on one pair under the class N3. -/
theorem estVal_moments {ψ : E → ℝ} {L s : ℝ} (hL : 0 ≤ L) (hs : 0 < s)
    (hlip : ∀ x y, |ψ x - ψ y| ≤ L * ‖x - y‖) {ν₀ ν₁ : ProbabilityMeasure ℝ} (h₀ : ν₀ ∈ subG1Laws)
    (h₁ : ν₁ ∈ subG1Laws) (x : E) :
    MemLp (estVal ψ s x) 2 (estLaw E ν₀ ν₁) ∧ ∫ p, estVal ψ s x p ∂(estLaw E ν₀ ν₁) = steinGrad ψ s x ∧
      ∀ u : E, ∫ p, ⟪u, estVal ψ s x p - steinGrad ψ s x⟫ ^ 2 ∂(estLaw E ν₀ ν₁) ≤
        (2 + 10 * s ^ 2 * L ^ 2) / s ^ 2 * ‖u‖ ^ 2 := by
  have hint : ∀ ν : ProbabilityMeasure ℝ, ν ∈ subG1Laws → Integrable (fun z : ℝ => z ^ 2) (ν : Measure ℝ) :=
    fun ν hν => by simpa using ((hν : HasSubgaussianMGF id 1 (ν : Measure ℝ)).memLp 2).integrable_sq
  obtain ⟨hmem, hmean⟩ := memLp_estVal_and_integral_eq E ψ L s ν₀ ν₁ x hL hs hlip (hint _ h₀) (hint _ h₁)
  exact ⟨hmem, hmean, integral_inner_estVal_sub_sq_le E ψ L s ν₀ ν₁ x hL hs hlip (hint _ h₀) (hint _ h₁)
    (integral_id_of_mem h₀) (integral_id_of_mem h₁) (integral_sq_le_one_of_mem h₀) (integral_sq_le_one_of_mem h₁)⟩

/-- The value test's difference on one pair under the class N3. -/
theorem valDiff_moments_N3 {ψ : E → ℝ} {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y, |ψ x - ψ y| ≤ L * ‖x - y‖)
    {ν₀ ν₁ : ProbabilityMeasure ℝ} (h₀ : ν₀ ∈ subG1Laws) (h₁ : ν₁ ∈ subG1Laws) (o : E) :
    MemLp (valDiff ψ o) 2 (estLaw E ν₀ ν₁) ∧
      ∫ p, valDiff ψ o p ∂(estLaw E ν₀ ν₁) = smoothed ψ (1 / 2) o - smoothed ψ (1 / 2) 0 ∧
      variance (valDiff ψ o) (estLaw E ν₀ ν₁) ≤ 2 + L ^ 2 / 2 := by
  have hint : ∀ ν : ProbabilityMeasure ℝ, ν ∈ subG1Laws → Integrable (fun z : ℝ => z ^ 2) (ν : Measure ℝ) :=
    fun ν hν => by simpa using ((hν : HasSubgaussianMGF id 1 (ν : Measure ℝ)).memLp 2).integrable_sq
  exact valDiff_moments E ψ L ν₀ ν₁ o hL hlip (hint _ h₀) (hint _ h₁) (integral_id_of_mem h₀)
    (integral_id_of_mem h₁) (integral_sq_le_one_of_mem h₀) (integral_sq_le_one_of_mem h₁)

omit [MeasurableSpace X] [MeasurableSpace κ] in
/-- The mean bill of a play at `x + s W`, `W` standard Gaussian: at most `G (F_s x - f⋆)`. -/
theorem lintegral_bill_le {fr : κ → E → X} {L G fstar s : ℝ} (hL : 0 ≤ L) (hG : 0 ≤ G) {φ : X → ℝ}
    {b : X → ℝ≥0∞} (k : κ) (hlip : ∀ x y, |φ (fr k x) - φ (fr k y)| ≤ L * ‖x - y‖)
    (hlow : ∀ y, fstar ≤ φ (fr k y)) (hbill : ∀ y, b (fr k y) ≤ ENNReal.ofReal (G * (φ (fr k y) - fstar)))
    (x : E) :
    ∫⁻ w, b (fr k (x + s • w)) ∂stdGaussian E ≤
      ENNReal.ofReal (G * (smoothed (fun y => φ (fr k y)) s x - fstar)) := by
  set ψ : E → ℝ := fun y => φ (fr k y) with hψ_def
  have hI : Integrable (fun w => G * (ψ (x + s • w) - fstar)) (stdGaussian E) :=
    ((integrable_comp_affine hL hlip x s).sub (integrable_const fstar)).const_mul G
  have hnn : ∀ w : E, 0 ≤ G * (ψ (x + s • w) - fstar) := fun w => mul_nonneg hG (sub_nonneg.2 (hlow _))
  have heq : ∫ w, G * (ψ (x + s • w) - fstar) ∂stdGaussian E = G * (smoothed ψ s x - fstar) := by
    rw [integral_const_mul, integral_sub (integrable_comp_affine hL hlip x s) (integrable_const fstar)]
    simp only [smoothed, ψ, integral_const, probReal_univ, one_smul]
  calc ∫⁻ w, b (fr k (x + s • w)) ∂stdGaussian E
      ≤ ∫⁻ w, ENNReal.ofReal (G * (ψ (x + s • w) - fstar)) ∂stdGaussian E := lintegral_mono fun w => hbill _
    _ = ENNReal.ofReal (G * (smoothed ψ s x - fstar)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hnn), heq]

omit [MeasurableSpace ι] in
/-- The mean bill of a pair. -/
theorem lintegral_bill_pair_le {fr : κ → E → X} {L G fstar s : ℝ} (hL : 0 ≤ L) (hG : 0 ≤ G) {φ : X → ℝ}
    {b : X → ℝ≥0∞} (hb : Measurable b) (hfr : Measurable fun p : κ × E => fr p.1 p.2) {ix : ι → κ}
    {x₀ x₁ : ι → E} (i : ι) (hlip : ∀ x y, |φ (fr (ix i) x) - φ (fr (ix i) y)| ≤ L * ‖x - y‖)
    (hlow : ∀ y, fstar ≤ φ (fr (ix i) y))
    (hbill : ∀ y, b (fr (ix i) y) ≤ ENNReal.ofReal (G * (φ (fr (ix i) y) - fstar))) :
    ∫⁻ ξ, (b (gaussQ fr ix x₀ x₁ s 0 (i, ξ)) + b (gaussQ fr ix x₀ x₁ s 1 (i, ξ)))
        ∂((stdGaussian E).prod (stdGaussian E)) ≤
      ENNReal.ofReal (G * (smoothed (fun y => φ (fr (ix i) y)) s (x₀ i) - fstar)) +
        ENNReal.ofReal (G * (smoothed (fun y => φ (fr (ix i) y)) s (x₁ i) - fstar)) := by
  have hm : ∀ x : E, Measurable fun w : E => b (fr (ix i) (x + s • w)) := fun x =>
    hb.comp (hfr.comp (measurable_const.prodMk (measurable_const.add (measurable_id.const_smul s))))
  have h1 : ∫⁻ ξ : E × E, b (fr (ix i) (x₀ i + s • ξ.1)) ∂((stdGaussian E).prod (stdGaussian E)) =
      ∫⁻ w, b (fr (ix i) (x₀ i + s • w)) ∂stdGaussian E := by
    rw [lintegral_prod (fun ξ : E × E => b (fr (ix i) (x₀ i + s • ξ.1))) ((hm _).comp measurable_fst).aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
  have h2 : ∫⁻ ξ : E × E, b (fr (ix i) (x₁ i + s • ξ.2)) ∂((stdGaussian E).prod (stdGaussian E)) =
      ∫⁻ w, b (fr (ix i) (x₁ i + s • w)) ∂stdGaussian E := by
    rw [lintegral_prod_symm (fun ξ : E × E => b (fr (ix i) (x₁ i + s • ξ.2))) ((hm _).comp measurable_snd).aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
  have hsplit : ∫⁻ ξ, (b (gaussQ fr ix x₀ x₁ s 0 (i, ξ)) + b (gaussQ fr ix x₀ x₁ s 1 (i, ξ)))
      ∂((stdGaussian E).prod (stdGaussian E)) =
      ∫⁻ ξ : E × E, b (fr (ix i) (x₀ i + s • ξ.1)) ∂((stdGaussian E).prod (stdGaussian E)) +
        ∫⁻ ξ : E × E, b (fr (ix i) (x₁ i + s • ξ.2)) ∂((stdGaussian E).prod (stdGaussian E)) := by
    have hf : Measurable fun ξ : E × E => b (fr (ix i) (x₀ i + s • ξ.1)) := (hm _).comp measurable_fst
    simp only [gaussQ, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact lintegral_add_left hf _
  rw [hsplit, h1, h2]
  exact add_le_add (lintegral_bill_le hL hG (ix i) hlip hlow hbill (x₀ i))
    (lintegral_bill_le hL hG (ix i) hlip hlow hbill (x₁ i))

end BcoDim.Origin
