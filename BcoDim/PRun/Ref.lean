/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PRun.Spec.Ref
public import BcoDim.Origin.PairEst
public import BcoDim.Count.Defs
public import BcoDim.Stage.Gauss.Transfer
public import BcoDim.Vendor.AdversarialBco.Poly.GaussConcProof
public import BcoDim.Lib.Bandit.N3.Class
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Moments.Variance

/-!
# Lemma "Reference value": the reference reads of the perspective run

The three Props of `BcoDim.PRun.Spec.Ref`, proved. The schedule is the value test of the origin (`BcoDim.Origin.valTest`)
with the candidate at `0`: `J N` pairs read at `W/2` and `W'/2`, and the statistic averages the two reads of a pair
instead of differencing them.

* `refStat_measurable`: the statistic is measurable (the template `measurable_valStat`).
* `ref_dev`: the deviation, the template `olawN_valTest_dev_le`. Its moment step is `ref_avgF_moments`: the pair
  average `avgF ψ u = (ψ(W/2) + z₀ + (ψ(W'/2) + z₁))/2` has mean `F_{1/2}(0)` and variance at most `1 + L²/2`, the four
  summands independent (the Gaussian reads at most `(L/2)²` each by Gaussian concentration, the noises centred with
  second moment at most one).
* `ref_bill`: the mean bill, the template `ecostN_valTest_le` with the candidate at `0`.

The helpers are copies of the private lemmas of `BcoDim.Origin.Gauss.Value` under the prefix `ref_`, with the sum
`F(W) + z₀ + (G(W') + z₁)` in place of the difference.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count BcoDim.Origin BcoDim.Stage

namespace BcoDim.PRun.RefAux

set_option linter.unusedSectionVars false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## Products of independent factors -/

theorem ref_integral_triple {γ : Measure E} [IsFiniteMeasure γ] {ρ : Measure (ℝ × ℝ)} [IsFiniteMeasure ρ]
    (F G : E → ℝ) (H : ℝ × ℝ → ℝ) :
    ∫ p, F p.1.1 * G p.1.2 * H p.2 ∂((γ.prod γ).prod ρ) =
      (∫ w, F w ∂γ) * (∫ w, G w ∂γ) * ∫ y, H y ∂ρ := by
  have h1 : ∫ q : E × E, F q.1 * G q.2 ∂(γ.prod γ) = (∫ w, F w ∂γ) * ∫ w, G w ∂γ :=
    integral_prod_mul F G
  have h := integral_prod_mul (μ := γ.prod γ) (ν := ρ) (fun q : E × E => F q.1 * G q.2) H
  beta_reduce at h
  rw [h1] at h
  exact h

theorem ref_integrable_triple {γ : Measure E} [IsFiniteMeasure γ] {ρ : Measure (ℝ × ℝ)} [IsFiniteMeasure ρ]
    {F G : E → ℝ} {H : ℝ × ℝ → ℝ} (hF : Integrable F γ) (hG : Integrable G γ) (hH : Integrable H ρ) :
    Integrable (fun p : (E × E) × (ℝ × ℝ) => F p.1.1 * G p.1.2 * H p.2) ((γ.prod γ).prod ρ) :=
  (hF.mul_prod hG).mul_prod hH

theorem ref_integrable_fst_fst {γ : Measure E} [IsFiniteMeasure γ] {ρ : Measure (ℝ × ℝ)} [IsFiniteMeasure ρ]
    {G : E → ℝ} (hG : Integrable G γ) :
    Integrable (fun p : (E × E) × (ℝ × ℝ) => G p.1.1) ((γ.prod γ).prod ρ) :=
  (hG.comp_fst γ).comp_fst ρ

theorem ref_integral_fst_fst (γ : Measure E) [IsProbabilityMeasure γ] (ρ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure ρ] (G : E → ℝ) :
    ∫ p, G p.1.1 ∂((γ.prod γ).prod ρ) = ∫ w, G w ∂γ := by
  rw [integral_fun_fst (fun q : E × E => G q.1), integral_fun_fst G]
  simp

theorem ref_integral_snd_fst (γ : Measure E) [IsProbabilityMeasure γ] (ρ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure ρ] (G : E → ℝ) :
    ∫ p, G p.1.2 ∂((γ.prod γ).prod ρ) = ∫ w, G w ∂γ := by
  rw [integral_fun_fst (fun q : E × E => G q.2), integral_fun_snd G]
  simp

theorem ref_integrable_id_of_sq {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h : Integrable (fun z : ℝ => z ^ 2) ν) : Integrable (fun z : ℝ => z) ν := by
  have h2 : Integrable (fun z : ℝ => 1 + z ^ 2) ν := (integrable_const (1 : ℝ)).add h
  refine h2.mono' aestronglyMeasurable_id (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs z, abs_nonneg z, sq_nonneg (|z| - 1 / 2)]

/-- The square of the sum of two independent noises is integrable. -/
theorem ref_integrable_sum_sq {ν₀ ν₁ : Measure ℝ} [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hz0 : Integrable (fun z : ℝ => z ^ 2) ν₀) (hz1 : Integrable (fun z : ℝ => z ^ 2) ν₁) :
    Integrable (fun y : ℝ × ℝ => (y.1 + y.2) ^ 2) (ν₀.prod ν₁) := by
  have h0 := ref_integrable_id_of_sq hz0
  have h1 := ref_integrable_id_of_sq hz1
  have e : (fun y : ℝ × ℝ => (y.1 + y.2) ^ 2) = fun y => (y.1 ^ 2 + y.2 ^ 2) + 2 * (y.1 * y.2) := by
    funext y; ring
  rw [e]
  exact ((hz0.comp_fst ν₁).add (hz1.comp_snd ν₀)).add ((h0.mul_prod h1).const_mul 2)

/-- The second moment of the sum of two centred noises of second moment at most one is at most two. -/
theorem ref_integral_sum_sq_le {ν₀ ν₁ : Measure ℝ} [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hz0 : Integrable (fun z : ℝ => z ^ 2) ν₀) (hz1 : Integrable (fun z : ℝ => z ^ 2) ν₁)
    (m0 : ∫ z, z ∂ν₀ = 0) (m1 : ∫ z, z ∂ν₁ = 0) (v0 : ∫ z, z ^ 2 ∂ν₀ ≤ 1) (v1 : ∫ z, z ^ 2 ∂ν₁ ≤ 1) :
    ∫ y : ℝ × ℝ, (y.1 + y.2) ^ 2 ∂(ν₀.prod ν₁) ≤ 2 := by
  have h0 := ref_integrable_id_of_sq hz0
  have h1 := ref_integrable_id_of_sq hz1
  have e1 : ∫ y : ℝ × ℝ, y.1 ^ 2 ∂(ν₀.prod ν₁) = ∫ z, z ^ 2 ∂ν₀ := by
    rw [integral_fun_fst (fun z : ℝ => z ^ 2)]
    simp
  have e2 : ∫ y : ℝ × ℝ, y.2 ^ 2 ∂(ν₀.prod ν₁) = ∫ z, z ^ 2 ∂ν₁ := by
    rw [integral_fun_snd (fun z : ℝ => z ^ 2)]
    simp
  have e3 : ∫ y : ℝ × ℝ, y.1 * y.2 ∂(ν₀.prod ν₁) = 0 := by
    have := integral_prod_mul (μ := ν₀) (ν := ν₁) (fun z : ℝ => z) (fun z : ℝ => z)
    simp only [m0, m1, mul_zero] at this
    exact this
  have e : ∫ y : ℝ × ℝ, (y.1 + y.2) ^ 2 ∂(ν₀.prod ν₁) =
      ∫ y : ℝ × ℝ, (y.1 ^ 2 + y.2 ^ 2 + 2 * (y.1 * y.2)) ∂(ν₀.prod ν₁) := by
    congr 1; funext y; ring
  have hsum : Integrable (fun y : ℝ × ℝ => y.1 ^ 2 + y.2 ^ 2) (ν₀.prod ν₁) :=
    (hz0.comp_fst ν₁).add (hz1.comp_snd ν₀)
  have hprod : Integrable (fun y : ℝ × ℝ => 2 * (y.1 * y.2)) (ν₀.prod ν₁) :=
    (h0.mul_prod h1).const_mul 2
  rw [e, integral_add hsum hprod, integral_add (hz0.comp_fst ν₁) (hz1.comp_snd ν₀), integral_const_mul, e1, e2,
    e3]
  linarith

/-! ## Gaussian facts -/

theorem ref_integrable_lip_pow_mul {G W : E → ℝ} {K C : ℝ} {i j : ℕ} (hK : 0 ≤ K)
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

theorem ref_integrable_lip_pow {G : E → ℝ} {K : ℝ} {j : ℕ} (hK : 0 ≤ K)
    (hG : ∀ x y, |G x - G y| ≤ K * ‖x - y‖) : Integrable (fun w => G w ^ j) (stdGaussian E) := by
  simpa using ref_integrable_lip_pow_mul (E := E) (G := G) (W := fun _ => (1 : ℝ)) (i := 0) (C := 1) (j := j) hK hG
    continuous_const (fun w => by simp)

/-- A Lipschitz function of a standard Gaussian vector is integrable. -/
theorem ref_integrable_lip_fun {G : E → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hG : ∀ x y, |G x - G y| ≤ K * ‖x - y‖) : Integrable G (stdGaussian E) := by
  refine integrable_of_norm_le_poly (continuous_of_lip hG).aestronglyMeasurable (|G 0| + K) 1 fun w => ?_
  rw [Real.norm_eq_abs, pow_one]
  exact abs_le_of_lip hK hG w

theorem ref_sq_sum_four (a b c d : ℝ) : (a + b + (c + d)) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c), sq_nonneg (b - d),
    sq_nonneg (c - d)]

/-- The Gaussian variance bound: for `F` `K`-Lipschitz, `∫ (F x - ∫ F)² ≤ K²`. -/
theorem ref_integral_sq_le_of_lip {F : E → ℝ} {K : ℝ} (hK : 0 ≤ K)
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
    rw [← integral_isom T (fun z => (Ft z - ∫ y, Ft y ∂(stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))) ^ 2)]
    simp only [hcomp, hint]
  rw [hE]
  refine hsq.trans_eq ?_
  rfl

/-! ## The second moment of a sum of three independent parts -/

/-- The second moment of `a(W) - b(W') + c(z)`, the three parts independent and centred. -/
theorem ref_integral_sq_three {γ : Measure E} [IsProbabilityMeasure γ] {ρ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure ρ] (a b : E → ℝ) (c : ℝ × ℝ → ℝ) (ha : Integrable a γ) (hb : Integrable b γ)
    (hc : Integrable c ρ) (ha2 : Integrable (fun w => a w ^ 2) γ) (hb2 : Integrable (fun w => b w ^ 2) γ)
    (hc2 : Integrable (fun y => c y ^ 2) ρ)
    (ha0 : ∫ w, a w ∂γ = 0) (hb0 : ∫ w, b w ∂γ = 0) (hc0 : ∫ y, c y ∂ρ = 0) :
    ∫ p, (a p.1.1 - b p.1.2 + c p.2) ^ 2 ∂((γ.prod γ).prod ρ) =
      (∫ w, a w ^ 2 ∂γ) + (∫ w, b w ^ 2 ∂γ) + ∫ y, c y ^ 2 ∂ρ := by
  have c1 : Integrable (fun _ : E => (1 : ℝ)) γ := integrable_const 1
  have c2 : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) ρ := integrable_const 1
  have iA : Integrable (fun p : (E × E) × (ℝ × ℝ) => a p.1.1 ^ 2 * 1 * 1) ((γ.prod γ).prod ρ) :=
    ref_integrable_triple ha2 c1 c2
  have iB : Integrable (fun p : (E × E) × (ℝ × ℝ) => 1 * b p.1.2 ^ 2 * 1) ((γ.prod γ).prod ρ) :=
    ref_integrable_triple c1 hb2 c2
  have iC : Integrable (fun p : (E × E) × (ℝ × ℝ) => 1 * 1 * c p.2 ^ 2) ((γ.prod γ).prod ρ) :=
    ref_integrable_triple c1 c1 hc2
  have iAB : Integrable (fun p : (E × E) × (ℝ × ℝ) => a p.1.1 * b p.1.2 * 1) ((γ.prod γ).prod ρ) :=
    ref_integrable_triple ha hb c2
  have iAC : Integrable (fun p : (E × E) × (ℝ × ℝ) => a p.1.1 * 1 * c p.2) ((γ.prod γ).prod ρ) :=
    ref_integrable_triple ha c1 hc
  have iBC : Integrable (fun p : (E × E) × (ℝ × ℝ) => 1 * b p.1.2 * c p.2) ((γ.prod γ).prod ρ) :=
    ref_integrable_triple c1 hb hc
  have jE1 : Integrable (fun p : (E × E) × (ℝ × ℝ) => a p.1.1 ^ 2 * 1 * 1 + 1 * b p.1.2 ^ 2 * 1) ((γ.prod γ).prod ρ) :=
    iA.add iB
  have jE2 : Integrable (fun p : (E × E) × (ℝ × ℝ) =>
      a p.1.1 ^ 2 * 1 * 1 + 1 * b p.1.2 ^ 2 * 1 + 1 * 1 * c p.2 ^ 2) ((γ.prod γ).prod ρ) :=
    jE1.add iC
  have jE3 : Integrable (fun p : (E × E) × (ℝ × ℝ) =>
      a p.1.1 ^ 2 * 1 * 1 + 1 * b p.1.2 ^ 2 * 1 + 1 * 1 * c p.2 ^ 2 - 2 * (a p.1.1 * b p.1.2 * 1))
      ((γ.prod γ).prod ρ) :=
    jE2.sub (iAB.const_mul 2)
  have jE4 : Integrable (fun p : (E × E) × (ℝ × ℝ) =>
      a p.1.1 ^ 2 * 1 * 1 + 1 * b p.1.2 ^ 2 * 1 + 1 * 1 * c p.2 ^ 2 - 2 * (a p.1.1 * b p.1.2 * 1) +
        2 * (a p.1.1 * 1 * c p.2)) ((γ.prod γ).prod ρ) :=
    jE3.add (iAC.const_mul 2)
  have hexp : ∫ p, (a p.1.1 - b p.1.2 + c p.2) ^ 2 ∂((γ.prod γ).prod ρ) =
      ∫ p, (a p.1.1 ^ 2 * 1 * 1 + 1 * b p.1.2 ^ 2 * 1 + 1 * 1 * c p.2 ^ 2 - 2 * (a p.1.1 * b p.1.2 * 1) +
        2 * (a p.1.1 * 1 * c p.2) - 2 * (1 * b p.1.2 * c p.2)) ∂((γ.prod γ).prod ρ) := by
    congr 1; funext p; ring
  have e1 : ∫ p : (E × E) × (ℝ × ℝ), a p.1.1 ^ 2 * 1 * 1 ∂((γ.prod γ).prod ρ) = ∫ w, a w ^ 2 ∂γ := by
    rw [ref_integral_triple (fun w => a w ^ 2) (fun _ => 1) (fun _ => 1)]
    simp
  have e2 : ∫ p : (E × E) × (ℝ × ℝ), 1 * b p.1.2 ^ 2 * 1 ∂((γ.prod γ).prod ρ) = ∫ w, b w ^ 2 ∂γ := by
    rw [ref_integral_triple (fun _ => 1) (fun w => b w ^ 2) (fun _ => 1)]
    simp
  have e3 : ∫ p : (E × E) × (ℝ × ℝ), 1 * 1 * c p.2 ^ 2 ∂((γ.prod γ).prod ρ) = ∫ y, c y ^ 2 ∂ρ := by
    rw [ref_integral_triple (fun _ => 1) (fun _ => 1) (fun y => c y ^ 2)]
    simp
  have e4 : ∫ p : (E × E) × (ℝ × ℝ), a p.1.1 * b p.1.2 * 1 ∂((γ.prod γ).prod ρ) = 0 := by
    rw [ref_integral_triple a b (fun _ => 1)]
    simp [ha0]
  have e5 : ∫ p : (E × E) × (ℝ × ℝ), a p.1.1 * 1 * c p.2 ∂((γ.prod γ).prod ρ) = 0 := by
    rw [ref_integral_triple a (fun _ => 1) c]
    simp [hc0]
  have e6 : ∫ p : (E × E) × (ℝ × ℝ), 1 * b p.1.2 * c p.2 ∂((γ.prod γ).prod ρ) = 0 := by
    rw [ref_integral_triple (fun _ => 1) b c]
    simp [hb0]
  rw [hexp, integral_sub jE4 (iBC.const_mul 2), integral_add jE3 (iAC.const_mul 2),
    integral_sub jE2 (iAB.const_mul 2), integral_add jE1 iC, integral_add iA iB, e1, e2, e3,
    integral_const_mul (2 : ℝ), integral_const_mul (2 : ℝ), integral_const_mul (2 : ℝ), e4, e5, e6]
  ring

/-! ## The pair average `F(W) + z₀ + (G(W') + z₁)` -/

/-- The mean, the square integrability and the variance bound of `F(W) + z₀ + (G(W') + z₁)` for two `K`-Lipschitz
functions `F`, `G` of the two directions and two centred noises of second moment at most one. -/
theorem ref_generic (F G : E → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ x y, |F x - F y| ≤ K * ‖x - y‖) (hG : ∀ x y, |G x - G y| ≤ K * ‖x - y‖)
    (ν₀ ν₁ : Measure ℝ) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hz0 : Integrable (fun z : ℝ => z ^ 2) ν₀) (hz1 : Integrable (fun z : ℝ => z ^ 2) ν₁)
    (m0 : ∫ z, z ∂ν₀ = 0) (m1 : ∫ z, z ∂ν₁ = 0) (v0 : ∫ z, z ^ 2 ∂ν₀ ≤ 1) (v1 : ∫ z, z ^ 2 ∂ν₁ ≤ 1) :
    MemLp (fun p : (E × E) × (ℝ × ℝ) => F p.1.1 + p.2.1 + (G p.1.2 + p.2.2)) 2
        (((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁)) ∧
      ∫ p, (F p.1.1 + p.2.1 + (G p.1.2 + p.2.2)) ∂(((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁)) =
        (∫ w, F w ∂stdGaussian E) + ∫ w, G w ∂stdGaussian E ∧
      variance (fun p : (E × E) × (ℝ × ℝ) => F p.1.1 + p.2.1 + (G p.1.2 + p.2.2))
          (((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁)) ≤ 2 + 2 * K ^ 2 := by
  set μ : Measure ((E × E) × (ℝ × ℝ)) := ((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁) with hμ
  have hFi : Integrable F (stdGaussian E) := ref_integrable_lip_fun hK hF
  have hGi : Integrable G (stdGaussian E) := ref_integrable_lip_fun hK hG
  have hz0i : Integrable (fun z : ℝ => z) ν₀ := ref_integrable_id_of_sq hz0
  have hz1i : Integrable (fun z : ℝ => z) ν₁ := ref_integrable_id_of_sq hz1
  have hF2 : Integrable (fun w => F w ^ 2) (stdGaussian E) := ref_integrable_lip_pow (j := 2) hK hF
  have hG2 : Integrable (fun w => G w ^ 2) (stdGaussian E) := ref_integrable_lip_pow (j := 2) hK hG
  have hP1 : Integrable (fun p : (E × E) × (ℝ × ℝ) => F p.1.1) μ := ref_integrable_fst_fst hFi
  have hP2 : Integrable (fun p : (E × E) × (ℝ × ℝ) => p.2.1) μ :=
    (hz0i.comp_fst ν₁).comp_snd ((stdGaussian E).prod (stdGaussian E))
  have hP3 : Integrable (fun p : (E × E) × (ℝ × ℝ) => G p.1.2) μ :=
    (hGi.comp_snd (stdGaussian E)).comp_fst (ν₀.prod ν₁)
  have hP4 : Integrable (fun p : (E × E) × (ℝ × ℝ) => p.2.2) μ :=
    (hz1i.comp_snd ν₀).comp_snd ((stdGaussian E).prod (stdGaussian E))
  have hX1 : Integrable (fun p : (E × E) × (ℝ × ℝ) => F p.1.1 + p.2.1) μ := hP1.add hP2
  have hX2 : Integrable (fun p : (E × E) × (ℝ × ℝ) => G p.1.2 + p.2.2) μ := hP3.add hP4
  have hXi : Integrable (fun p : (E × E) × (ℝ × ℝ) => F p.1.1 + p.2.1 + (G p.1.2 + p.2.2)) μ := hX1.add hX2
  -- the noises are centred
  have hI2 : ∫ p : (E × E) × (ℝ × ℝ), p.2.1 ∂μ = 0 := by
    rw [hμ, integral_fun_snd (fun y : ℝ × ℝ => y.1), integral_fun_fst (fun z : ℝ => z), m0]
    simp
  have hI4 : ∫ p : (E × E) × (ℝ × ℝ), p.2.2 ∂μ = 0 := by
    rw [hμ, integral_fun_snd (fun y : ℝ × ℝ => y.2), integral_fun_snd (fun z : ℝ => z), m1]
    simp
  -- the mean
  have hmean : ∫ p, (F p.1.1 + p.2.1 + (G p.1.2 + p.2.2)) ∂μ =
      (∫ w, F w ∂stdGaussian E) + ∫ w, G w ∂stdGaussian E := by
    rw [integral_add hX1 hX2, integral_add hP1 hP2, integral_add hP3 hP4, hI2, hI4,
      ref_integral_fst_fst (stdGaussian E) (ν₀.prod ν₁) F, ref_integral_snd_fst (stdGaussian E) (ν₀.prod ν₁) G]
    ring
  -- square integrability
  have hcont : Continuous (fun p : (E × E) × (ℝ × ℝ) => F p.1.1 + p.2.1 + (G p.1.2 + p.2.2)) := by
    have hFc : Continuous F := continuous_of_lip hF
    have hGc : Continuous G := continuous_of_lip hG
    fun_prop
  have hsq : Integrable (fun p : (E × E) × (ℝ × ℝ) => (F p.1.1 + p.2.1 + (G p.1.2 + p.2.2)) ^ 2) μ := by
    have hQ1 : Integrable (fun p : (E × E) × (ℝ × ℝ) => F p.1.1 ^ 2) μ := ref_integrable_fst_fst hF2
    have hQ2 : Integrable (fun p : (E × E) × (ℝ × ℝ) => p.2.1 ^ 2) μ :=
      (hz0.comp_fst ν₁).comp_snd ((stdGaussian E).prod (stdGaussian E))
    have hQ3 : Integrable (fun p : (E × E) × (ℝ × ℝ) => G p.1.2 ^ 2) μ :=
      (hG2.comp_snd (stdGaussian E)).comp_fst (ν₀.prod ν₁)
    have hQ4 : Integrable (fun p : (E × E) × (ℝ × ℝ) => p.2.2 ^ 2) μ :=
      (hz1.comp_snd ν₀).comp_snd ((stdGaussian E).prod (stdGaussian E))
    have hdom : Integrable (fun p : (E × E) × (ℝ × ℝ) =>
        4 * (F p.1.1 ^ 2 + p.2.1 ^ 2 + G p.1.2 ^ 2 + p.2.2 ^ 2)) μ :=
      (((hQ1.add hQ2).add hQ3).add hQ4).const_mul 4
    refine hdom.mono' (hcont.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact ref_sq_sum_four _ _ _ _
  have hmem : MemLp (fun p : (E × E) × (ℝ × ℝ) => F p.1.1 + p.2.1 + (G p.1.2 + p.2.2)) 2 μ :=
    (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).2 hsq
  -- the variance: the centred parts, expanded
  have hvar_eq : variance (fun p : (E × E) × (ℝ × ℝ) => F p.1.1 + p.2.1 + (G p.1.2 + p.2.2)) μ =
      ∫ p, ((F p.1.1 - ∫ x, F x ∂stdGaussian E) - (-(G p.1.2 - ∫ x, G x ∂stdGaussian E)) +
        (p.2.1 + p.2.2)) ^ 2 ∂μ := by
    rw [variance_eq_integral hXi.aemeasurable, hmean]
    congr 1
    funext p
    ring
  have ha : Integrable (fun w => F w - ∫ x, F x ∂stdGaussian E) (stdGaussian E) :=
    hFi.sub (integrable_const _)
  have hb : Integrable (fun w => -(G w - ∫ x, G x ∂stdGaussian E)) (stdGaussian E) :=
    (hGi.sub (integrable_const _)).neg
  have hal : ∀ x y, |(F x - ∫ z, F z ∂stdGaussian E) - (F y - ∫ z, F z ∂stdGaussian E)| ≤ K * ‖x - y‖ := by
    intro x y
    rw [sub_sub_sub_cancel_right]
    exact hF x y
  have hbl : ∀ x y, |-(G x - ∫ z, G z ∂stdGaussian E) - -(G y - ∫ z, G z ∂stdGaussian E)| ≤ K * ‖x - y‖ := by
    intro x y
    rw [show -(G x - ∫ z, G z ∂stdGaussian E) - -(G y - ∫ z, G z ∂stdGaussian E) = -(G x - G y) by ring, abs_neg]
    exact hG x y
  have ha2 : Integrable (fun w => (F w - ∫ x, F x ∂stdGaussian E) ^ 2) (stdGaussian E) :=
    ref_integrable_lip_pow (j := 2) hK hal
  have hb2 : Integrable (fun w => (-(G w - ∫ x, G x ∂stdGaussian E)) ^ 2) (stdGaussian E) :=
    ref_integrable_lip_pow (j := 2) hK hbl
  have ha0 : ∫ w, (F w - ∫ x, F x ∂stdGaussian E) ∂stdGaussian E = 0 := by
    rw [integral_sub hFi (integrable_const _), integral_const]
    simp
  have hb0 : ∫ w, -(G w - ∫ x, G x ∂stdGaussian E) ∂stdGaussian E = 0 := by
    rw [integral_neg, integral_sub hGi (integrable_const _), integral_const]
    simp
  have hc : Integrable (fun y : ℝ × ℝ => y.1 + y.2) (ν₀.prod ν₁) :=
    (hz0i.comp_fst ν₁).add (hz1i.comp_snd ν₀)
  have hc2 : Integrable (fun y : ℝ × ℝ => (y.1 + y.2) ^ 2) (ν₀.prod ν₁) :=
    ref_integrable_sum_sq hz0 hz1
  have hc0 : ∫ y : ℝ × ℝ, (y.1 + y.2) ∂(ν₀.prod ν₁) = 0 := by
    rw [integral_add (hz0i.comp_fst ν₁) (hz1i.comp_snd ν₀), integral_fun_fst (fun z : ℝ => z),
      integral_fun_snd (fun z : ℝ => z), m0, m1]
    simp
  have hA := ref_integral_sq_le_of_lip hK hF
  have hB := ref_integral_sq_le_of_lip hK hG
  have hD := ref_integral_sum_sq_le hz0 hz1 m0 m1 v0 v1
  have hbound : ∫ p, ((F p.1.1 - ∫ x, F x ∂stdGaussian E) - (-(G p.1.2 - ∫ x, G x ∂stdGaussian E)) +
      (p.2.1 + p.2.2)) ^ 2 ∂μ ≤ 2 + 2 * K ^ 2 := by
    rw [hμ, ref_integral_sq_three (fun w => F w - ∫ x, F x ∂stdGaussian E)
      (fun w => -(G w - ∫ x, G x ∂stdGaussian E)) (fun y : ℝ × ℝ => y.1 + y.2) ha hb hc ha2 hb2 hc2 ha0 hb0 hc0]
    simp only [neg_sq]
    linarith
  have hvar : variance (fun p : (E × E) × (ℝ × ℝ) => F p.1.1 + p.2.1 + (G p.1.2 + p.2.2)) μ ≤ 2 + 2 * K ^ 2 := by
    rw [hvar_eq]
    exact hbound
  exact ⟨hmem, hmean, hvar⟩

/-! ## The pair average -/

/-- The average of the two reads of a pair, on the noise point `((W, W'), (z₀, z₁))`:
`(ψ(W/2) + z₀ + (ψ(W'/2) + z₁))/2`. -/
noncomputable def avgF (ψ : E → ℝ) (u : (E × E) × (ℝ × ℝ)) : ℝ :=
  (ψ ((1 / 2 : ℝ) • u.1.1) + u.2.1 + (ψ ((1 / 2 : ℝ) • u.1.2) + u.2.2)) / 2

theorem measurable_avgF {ψ : E → ℝ} (hψ : Measurable ψ) : Measurable (avgF ψ) := by
  have h1 : Measurable (fun u : (E × E) × (ℝ × ℝ) => ψ ((1 / 2 : ℝ) • u.1.1)) :=
    hψ.comp ((measurable_fst.comp measurable_fst).const_smul _)
  have h2 : Measurable (fun u : (E × E) × (ℝ × ℝ) => u.2.1) := measurable_fst.comp measurable_snd
  have h3 : Measurable (fun u : (E × E) × (ℝ × ℝ) => ψ ((1 / 2 : ℝ) • u.1.2)) :=
    hψ.comp ((measurable_snd.comp measurable_fst).const_smul _)
  have h4 : Measurable (fun u : (E × E) × (ℝ × ℝ) => u.2.2) := measurable_snd.comp measurable_snd
  exact ((h1.add h2).add (h3.add h4)).div_const 2

/-- The pair average is square integrable, with mean `F_{1/2}(0)` and variance at most `1 + L²/2` under two noises
of the class N3. -/
theorem ref_avgF_moments {ψ : E → ℝ} {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y, |ψ x - ψ y| ≤ L * ‖x - y‖)
    {ν₀ ν₁ : ProbabilityMeasure ℝ} (h₀ : ν₀ ∈ subG1Laws) (h₁ : ν₁ ∈ subG1Laws) :
    MemLp (avgF ψ) 2 (estLaw E ν₀ ν₁) ∧ ∫ p, avgF ψ p ∂(estLaw E ν₀ ν₁) = smoothed ψ (1 / 2) 0 ∧
      variance (avgF ψ) (estLaw E ν₀ ν₁) ≤ 1 + L ^ 2 / 2 := by
  have hint : ∀ ν : ProbabilityMeasure ℝ, ν ∈ subG1Laws → Integrable (fun z : ℝ => z ^ 2) (ν : Measure ℝ) :=
    fun ν hν => by simpa using ((hν : HasSubgaussianMGF id 1 (ν : Measure ℝ)).memLp 2).integrable_sq
  have hK : 0 ≤ L / 2 := div_nonneg hL (by norm_num)
  have hF : ∀ x y : E, |ψ ((1 / 2 : ℝ) • x) - ψ ((1 / 2 : ℝ) • y)| ≤ L / 2 * ‖x - y‖ := by
    intro x y
    have h := hlip ((1 / 2 : ℝ) • x) ((1 / 2 : ℝ) • y)
    have e : ‖(1 / 2 : ℝ) • x - (1 / 2 : ℝ) • y‖ = 1 / 2 * ‖x - y‖ := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [e] at h
    calc _ ≤ L * (1 / 2 * ‖x - y‖) := h
      _ = L / 2 * ‖x - y‖ := by ring
  have hs : smoothed ψ (1 / 2) 0 = ∫ w, ψ ((1 / 2 : ℝ) • w) ∂stdGaussian E := by
    simp only [smoothed, zero_add]
  obtain ⟨hmem, hmean, hvar⟩ := ref_generic (E := E) (fun w => ψ ((1 / 2 : ℝ) • w))
    (fun w => ψ ((1 / 2 : ℝ) • w)) hK hF hF (ν₀ : Measure ℝ) (ν₁ : Measure ℝ) (hint _ h₀) (hint _ h₁)
    (integral_id_of_mem h₀) (integral_id_of_mem h₁) (integral_sq_le_one_of_mem h₀) (integral_sq_le_one_of_mem h₁)
  have hfun : avgF ψ = fun p : (E × E) × (ℝ × ℝ) => (1 / 2 : ℝ) *
      (ψ ((1 / 2 : ℝ) • p.1.1) + p.2.1 + (ψ ((1 / 2 : ℝ) • p.1.2) + p.2.2)) := by
    funext p
    simp only [avgF]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hfun]
    exact hmem.const_mul _
  · rw [hfun, integral_const_mul]
    unfold estLaw
    rw [hmean, hs]
    ring
  · rw [hfun, variance_const_mul]
    calc (1 / 2 : ℝ) ^ 2 * variance (fun p : (E × E) × (ℝ × ℝ) => ψ ((1 / 2 : ℝ) • p.1.1) + p.2.1 +
          (ψ ((1 / 2 : ℝ) • p.1.2) + p.2.2)) (estLaw E ν₀ ν₁)
        ≤ (1 / 2) ^ 2 * (2 + 2 * (L / 2) ^ 2) := mul_le_mul_of_nonneg_left hvar (by norm_num)
      _ ≤ 1 + L ^ 2 / 2 := by nlinarith [sq_nonneg L]

/-- The observation of a pair read under `pairNoisy` is the pair average of the noise point. -/
theorem avgObs_pairNoisy {X κ ι : Type} (φ : X → ℝ) (fr : κ → E → X) (ix : ι → κ) (i : ι)
    (u : (E × E) × (ℝ × ℝ)) :
    avgObs (pairNoisy φ (gaussQ fr ix (fun _ : ι => (0 : E)) (fun _ : ι => (0 : E)) (1 / 2)) i u) =
      avgF (fun y => φ (fr (ix i) y)) u := by
  simp only [avgObs, pairNoisy, gaussQ, avgF, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]

theorem measurable_avgObs : Measurable (avgObs (E := E)) :=
  ((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd)).div_const 2

theorem measurable_refStat (J N : ℕ) : Measurable (refStat (E := E) J N) :=
  (measurable_med J).comp (measurable_pi_iff.2 fun _ =>
    (Finset.measurable_sum _ fun _ _ => measurable_avgObs.comp (measurable_pi_apply _)).div_const _)

/-! ## The deviation -/

/-- The reference value's deviation: off `e^{-J/8}`, the statistic is within `2 (v/N)^{1/2}` of `F_{1/2}(0)`. -/
theorem ref_olawN_dev_le {X κ ι E : Type} [MeasurableSpace X] [Inhabited X] [MeasurableSpace κ]
    [MeasurableSpace ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (J N : ℕ) (hN : 0 < N) {fr : ι → E → X}
    (hfr : Measurable fun p : ι × E => fr p.1 p.2) {ix : κ → ι} (hix : Measurable ix)
    (hstat : Measurable (refStat (E := E) J N)) {L v : ℝ} (hL : 0 ≤ L) (hv : 1 + L ^ 2 / 2 ≤ v)
    {φ : X → ℝ} (hφ : Measurable φ) {Nz : NoiseSeq} (hNz : Nz ∈ noiseN3) (p : κ)
    (hlip : ∀ x y, |φ (fr (ix p) x) - φ (fr (ix p) y)| ≤ L * ‖x - y‖) :
    (refTest J N hfr hix hstat).olawN Nz φ p
        {s | 2 * Real.sqrt (v / N) < |s - smoothed (fun y => φ (fr (ix p) y)) (1 / 2) 0|} ≤
      ENNReal.ofReal (Real.exp (-(J : ℝ) / 8)) := by
  set ψ : E → ℝ := fun y => φ (fr (ix p) y) with hψ_def
  have hψm : Measurable ψ := hφ.comp (hfr.comp (measurable_const.prodMk measurable_id))
  set Ξ := (E × E) × (ℝ × ℝ)
  set μ : Fin (J * N) → Measure Ξ := fun k =>
    ((stdGaussian E).prod (stdGaussian E)).prod ((Nz (2 * k) : Measure ℝ).prod (Nz (2 * k + 1) : Measure ℝ))
    with hμ_def
  set e : Fin J × Fin N ≃ Fin (J * N) := finProdFinEquiv
  have hσ : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin (J * N) => Ξ) e).symm (Measure.pi μ)
      (Measure.pi fun q => μ (e q)) :=
    (measurePreserving_piCongrLeft μ e).symm _
  set f : Ξ → ℝ := avgF ψ
  have hfm : Measurable f := measurable_avgF hψm
  set Ψ : (Fin J × Fin N → Ξ) → ℝ := fun ω => med fun g => (∑ k, f (ω (g, k))) / N
  have hΨ : Measurable Ψ :=
    (measurable_med J).comp (measurable_pi_iff.2 fun _ =>
      (Finset.measurable_sum _ fun _ _ => hfm.comp (measurable_pi_apply _)).div_const _)
  have hlaw : (refTest J N hfr hix hstat).olawN Nz φ p = (Measure.pi fun q => μ (e q)).map Ψ := by
    rw [refTest, olawN_pairRead _ _ _ Nz hφ p, ← hσ.map_eq, Measure.map_map hΨ (MeasurableEquiv.measurable _)]
    congr 1
    funext u
    simp only [Function.comp, Ψ, f, ψ, refStat, avgObs_pairNoisy]
    rfl
  set a := smoothed ψ (1 / 2) 0
  set S := {s : ℝ | 2 * Real.sqrt (v / N) < |s - a|}
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))).measurableSet
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hmom : ∀ q : Fin J × Fin N, MemLp f 2 (μ (e q)) ∧ ∫ x, f x ∂(μ (e q)) = a ∧
      variance f (μ (e q)) ≤ v := fun q => by
    obtain ⟨h1, h2, h3⟩ := ref_avgF_moments hL hlip (hNz (2 * e q)) (hNz (2 * e q + 1))
    exact ⟨h1, h2, h3.trans hv⟩
  have hC := measureReal_med_mean_pi_dev_gt_le_exp Ξ J N (fun q => μ (e q)) f a v hN hv0 hfm
    (fun q => (hmom q).1) (fun q => (hmom q).2.1) (fun q => (hmom q).2.2)
  rw [hlaw, Measure.map_apply hΨ hS, ← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hC

/-! ## The mean bill -/

/-- The reference value's mean bill: `2 J N` plays, each at the mean level `F_{1/2}(0)`. -/
theorem ref_bill_le {X κ ι E : Type} [MeasurableSpace X] [Inhabited X] [MeasurableSpace κ]
    [MeasurableSpace ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (J N : ℕ) {fr : ι → E → X}
    (hfr : Measurable fun p : ι × E => fr p.1 p.2) {ix : κ → ι} (hix : Measurable ix)
    (hstat : Measurable (refStat (E := E) J N)) {L G fstar : ℝ} (hL : 0 ≤ L) (hG : 0 ≤ G)
    (Nz : NoiseSeq) (φ : X → ℝ) {b : X → ℝ≥0∞} (hb : Measurable b) (p : κ)
    (hlip : ∀ x y, |φ (fr (ix p) x) - φ (fr (ix p) y)| ≤ L * ‖x - y‖) (hlow : ∀ y, fstar ≤ φ (fr (ix p) y))
    (hbill : ∀ y, b (fr (ix p) y) ≤ ENNReal.ofReal (G * (φ (fr (ix p) y) - fstar))) :
    (refTest J N hfr hix hstat).ecostN Nz φ b p ≤
      ENNReal.ofReal (2 * (J * N * (G * (smoothed (fun y => φ (fr (ix p) y)) (1 / 2) 0 - fstar)))) := by
  have hx : 0 ≤ G * (smoothed (fun y => φ (fr (ix p) y)) (1 / 2) 0 - fstar) :=
    mul_nonneg hG (sub_nonneg.2 (le_smoothed_of_le hL hlip hlow (1 / 2) 0))
  have hAA : ENNReal.ofReal (G * (smoothed (fun y => φ (fr (ix p) y)) (1 / 2) 0 - fstar)) +
      ENNReal.ofReal (G * (smoothed (fun y => φ (fr (ix p) y)) (1 / 2) 0 - fstar)) =
      ENNReal.ofReal (2 * (G * (smoothed (fun y => φ (fr (ix p) y)) (1 / 2) 0 - fstar))) := by
    rw [← ENNReal.ofReal_add hx hx]
    congr 1
    ring
  have h : ∫⁻ ξ, (b (gaussQ fr ix (fun _ => (0 : E)) (fun _ => (0 : E)) (1 / 2) 0 (p, ξ)) +
        b (gaussQ fr ix (fun _ => (0 : E)) (fun _ => (0 : E)) (1 / 2) 1 (p, ξ)))
        ∂((stdGaussian E).prod (stdGaussian E)) ≤
      ENNReal.ofReal (G * (smoothed (fun y => φ (fr (ix p) y)) (1 / 2) 0 - fstar)) +
        ENNReal.ofReal (G * (smoothed (fun y => φ (fr (ix p) y)) (1 / 2) 0 - fstar)) :=
    lintegral_bill_pair_le (s := 1 / 2) (x₀ := fun _ : κ => (0 : E)) (x₁ := fun _ : κ => (0 : E)) hL hG hb hfr
      p hlip hlow hbill
  rw [refTest, ecostN_pairRead _ _ _ Nz φ hb p]
  refine le_trans (Finset.sum_le_sum fun _ _ => h) (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hAA, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg (J * N))]
  congr 1
  push_cast
  ring

end BcoDim.PRun.RefAux

namespace BcoDim.PRun

/-- The statistic is measurable. -/
theorem refStat_measurable : RefStatMeasurableSpec := by
  intro E _ _ _ _ _ J N
  exact RefAux.measurable_refStat J N

/-- Lemma "Reference value"'s deviation: off `e^{-J/8}`, the reference value is within `2 (v/N)^{1/2}` of `F_{1/2}(0)`. -/
theorem ref_dev : RefDevSpec := by
  intro X κ ι E _ _ _ _ _ _ _ _ _ J N hN fr hfr ix hix hstat L v hL hv φ hφ Nz hNz p hlip
  exact RefAux.ref_olawN_dev_le J N hN hfr hix hstat hL hv hφ hNz p hlip

/-- Lemma "Reference value"'s bill: `2 J N` plays, each at mean level `F_{1/2}(0)`. -/
theorem ref_bill : RefBillSpec := by
  intro X κ ι E _ _ _ _ _ _ _ _ _ J N fr hfr ix hix hstat L G fstar hL hG Nz φ b hb p hlip hlow hbill
  exact RefAux.ref_bill_le J N hfr hix hstat hL hG Nz φ hb p hlip hlow hbill

end BcoDim.PRun
