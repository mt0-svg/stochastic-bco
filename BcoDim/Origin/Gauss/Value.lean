/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Origin.Spec.Value
public import BcoDim.Count.Defs
public import BcoDim.Stage.Gauss.Transfer
public import BcoDim.Vendor.AdversarialBco.Poly.GaussConcProof
public import BcoDim.Lib.Bandit.N3.Class
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Moments.Variance

/-!
# The value test's difference: its mean and its variance

`valDiff_moments : ValueDiffSpec` (Spec/Value.lean). The difference `φ(o + W/2) + z₀ - (φ(W'/2) + z₁)` is a read of
`φ` at a Gaussian point plus a noise, minus an independent read and an independent noise. Its mean is the difference
of the two smoothings (the noises are centred); its variance is the sum of the four variances: each read is at most
`(L/2)²` by Gaussian concentration of an `L/2`-Lipschitz function, each noise at most one.
-/

public section

open MeasureTheory ProbabilityTheory

namespace BcoDim.Origin

open BcoDim.Count BcoDim.Stage

set_option linter.unusedSectionVars false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## Products of independent factors -/

private lemma vd_integral_triple {γ : Measure E} [IsFiniteMeasure γ] {ρ : Measure (ℝ × ℝ)} [IsFiniteMeasure ρ]
    (F G : E → ℝ) (H : ℝ × ℝ → ℝ) :
    ∫ p, F p.1.1 * G p.1.2 * H p.2 ∂((γ.prod γ).prod ρ) =
      (∫ w, F w ∂γ) * (∫ w, G w ∂γ) * ∫ y, H y ∂ρ := by
  have h1 : ∫ q : E × E, F q.1 * G q.2 ∂(γ.prod γ) = (∫ w, F w ∂γ) * ∫ w, G w ∂γ :=
    integral_prod_mul F G
  have h := integral_prod_mul (μ := γ.prod γ) (ν := ρ) (fun q : E × E => F q.1 * G q.2) H
  beta_reduce at h
  rw [h1] at h
  exact h

private lemma vd_integrable_triple {γ : Measure E} [IsFiniteMeasure γ] {ρ : Measure (ℝ × ℝ)} [IsFiniteMeasure ρ]
    {F G : E → ℝ} {H : ℝ × ℝ → ℝ} (hF : Integrable F γ) (hG : Integrable G γ) (hH : Integrable H ρ) :
    Integrable (fun p : (E × E) × (ℝ × ℝ) => F p.1.1 * G p.1.2 * H p.2) ((γ.prod γ).prod ρ) :=
  (hF.mul_prod hG).mul_prod hH

private lemma vd_integrable_fst_fst {γ : Measure E} [IsFiniteMeasure γ] {ρ : Measure (ℝ × ℝ)} [IsFiniteMeasure ρ]
    {G : E → ℝ} (hG : Integrable G γ) :
    Integrable (fun p : (E × E) × (ℝ × ℝ) => G p.1.1) ((γ.prod γ).prod ρ) :=
  (hG.comp_fst γ).comp_fst ρ

private lemma vd_integral_fst_fst (γ : Measure E) [IsProbabilityMeasure γ] (ρ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure ρ] (G : E → ℝ) :
    ∫ p, G p.1.1 ∂((γ.prod γ).prod ρ) = ∫ w, G w ∂γ := by
  rw [integral_fun_fst (fun q : E × E => G q.1), integral_fun_fst G]
  simp

private lemma vd_integral_snd_fst (γ : Measure E) [IsProbabilityMeasure γ] (ρ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure ρ] (G : E → ℝ) :
    ∫ p, G p.1.2 ∂((γ.prod γ).prod ρ) = ∫ w, G w ∂γ := by
  rw [integral_fun_fst (fun q : E × E => G q.2), integral_fun_snd G]
  simp

private lemma vd_integrable_id_of_sq {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h : Integrable (fun z : ℝ => z ^ 2) ν) : Integrable (fun z : ℝ => z) ν := by
  have h2 : Integrable (fun z : ℝ => 1 + z ^ 2) ν := (integrable_const (1 : ℝ)).add h
  refine h2.mono' aestronglyMeasurable_id (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs z, abs_nonneg z, sq_nonneg (|z| - 1 / 2)]

private lemma vd_integrable_diff_sq {ν₀ ν₁ : Measure ℝ} [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hz0 : Integrable (fun z : ℝ => z ^ 2) ν₀) (hz1 : Integrable (fun z : ℝ => z ^ 2) ν₁) :
    Integrable (fun y : ℝ × ℝ => (y.1 - y.2) ^ 2) (ν₀.prod ν₁) := by
  have h0 := vd_integrable_id_of_sq hz0
  have h1 := vd_integrable_id_of_sq hz1
  have e : (fun y : ℝ × ℝ => (y.1 - y.2) ^ 2) = fun y => (y.1 ^ 2 + y.2 ^ 2) - 2 * (y.1 * y.2) := by
    funext y; ring
  rw [e]
  exact ((hz0.comp_fst ν₁).add (hz1.comp_snd ν₀)).sub ((h0.mul_prod h1).const_mul 2)

private lemma vd_integral_diff_sq_le {ν₀ ν₁ : Measure ℝ} [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hz0 : Integrable (fun z : ℝ => z ^ 2) ν₀) (hz1 : Integrable (fun z : ℝ => z ^ 2) ν₁)
    (m0 : ∫ z, z ∂ν₀ = 0) (m1 : ∫ z, z ∂ν₁ = 0) (v0 : ∫ z, z ^ 2 ∂ν₀ ≤ 1) (v1 : ∫ z, z ^ 2 ∂ν₁ ≤ 1) :
    ∫ y : ℝ × ℝ, (y.1 - y.2) ^ 2 ∂(ν₀.prod ν₁) ≤ 2 := by
  have h0 := vd_integrable_id_of_sq hz0
  have h1 := vd_integrable_id_of_sq hz1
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
  have e : ∫ y : ℝ × ℝ, (y.1 - y.2) ^ 2 ∂(ν₀.prod ν₁) =
      ∫ y : ℝ × ℝ, (y.1 ^ 2 + y.2 ^ 2 - 2 * (y.1 * y.2)) ∂(ν₀.prod ν₁) := by
    congr 1; funext y; ring
  have hsum : Integrable (fun y : ℝ × ℝ => y.1 ^ 2 + y.2 ^ 2) (ν₀.prod ν₁) :=
    (hz0.comp_fst ν₁).add (hz1.comp_snd ν₀)
  have hprod : Integrable (fun y : ℝ × ℝ => 2 * (y.1 * y.2)) (ν₀.prod ν₁) :=
    (h0.mul_prod h1).const_mul 2
  rw [e, integral_sub hsum hprod, integral_add (hz0.comp_fst ν₁) (hz1.comp_snd ν₀), integral_const_mul, e1, e2,
    e3]
  linarith

/-! ## Gaussian facts -/

private lemma vd_integrable_lip_pow_mul {G W : E → ℝ} {K C : ℝ} {i j : ℕ} (hK : 0 ≤ K)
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

private lemma vd_integrable_lip_pow {G : E → ℝ} {K : ℝ} {j : ℕ} (hK : 0 ≤ K)
    (hG : ∀ x y, |G x - G y| ≤ K * ‖x - y‖) : Integrable (fun w => G w ^ j) (stdGaussian E) := by
  simpa using vd_integrable_lip_pow_mul (G := G) (W := fun _ => (1 : ℝ)) (i := 0) (C := 1) (j := j) hK hG
    continuous_const (fun w => by simp)

/-- A Lipschitz function of a standard Gaussian vector is integrable. -/
private lemma vd_integrable_lip_fun {G : E → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hG : ∀ x y, |G x - G y| ≤ K * ‖x - y‖) : Integrable G (stdGaussian E) := by
  refine integrable_of_norm_le_poly (continuous_of_lip hG).aestronglyMeasurable (|G 0| + K) 1 fun w => ?_
  rw [Real.norm_eq_abs, pow_one]
  exact abs_le_of_lip hK hG w

private lemma vd_sq_sum_four (a b c d : ℝ) : (a + b - (c + d)) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (c - d), sq_nonneg (a + b + c + d)]

/-- The Gaussian variance bound: for `F` `K`-Lipschitz, `∫ (F x - ∫ F)² ≤ K²`. -/
private lemma vd_integral_sq_le_of_lip {F : E → ℝ} {K : ℝ} (hK : 0 ≤ K)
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
private lemma vd_integral_sq_three {γ : Measure E} [IsProbabilityMeasure γ] {ρ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure ρ] (a b : E → ℝ) (c : ℝ × ℝ → ℝ) (ha : Integrable a γ) (hb : Integrable b γ)
    (hc : Integrable c ρ) (ha2 : Integrable (fun w => a w ^ 2) γ) (hb2 : Integrable (fun w => b w ^ 2) γ)
    (hc2 : Integrable (fun y => c y ^ 2) ρ)
    (ha0 : ∫ w, a w ∂γ = 0) (hb0 : ∫ w, b w ∂γ = 0) (hc0 : ∫ y, c y ∂ρ = 0) :
    ∫ p, (a p.1.1 - b p.1.2 + c p.2) ^ 2 ∂((γ.prod γ).prod ρ) =
      (∫ w, a w ^ 2 ∂γ) + (∫ w, b w ^ 2 ∂γ) + ∫ y, c y ^ 2 ∂ρ := by
  have c1 : Integrable (fun _ : E => (1 : ℝ)) γ := integrable_const 1
  have c2 : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) ρ := integrable_const 1
  have iA : Integrable (fun p : (E × E) × (ℝ × ℝ) => a p.1.1 ^ 2 * 1 * 1) ((γ.prod γ).prod ρ) :=
    vd_integrable_triple ha2 c1 c2
  have iB : Integrable (fun p : (E × E) × (ℝ × ℝ) => 1 * b p.1.2 ^ 2 * 1) ((γ.prod γ).prod ρ) :=
    vd_integrable_triple c1 hb2 c2
  have iC : Integrable (fun p : (E × E) × (ℝ × ℝ) => 1 * 1 * c p.2 ^ 2) ((γ.prod γ).prod ρ) :=
    vd_integrable_triple c1 c1 hc2
  have iAB : Integrable (fun p : (E × E) × (ℝ × ℝ) => a p.1.1 * b p.1.2 * 1) ((γ.prod γ).prod ρ) :=
    vd_integrable_triple ha hb c2
  have iAC : Integrable (fun p : (E × E) × (ℝ × ℝ) => a p.1.1 * 1 * c p.2) ((γ.prod γ).prod ρ) :=
    vd_integrable_triple ha c1 hc
  have iBC : Integrable (fun p : (E × E) × (ℝ × ℝ) => 1 * b p.1.2 * c p.2) ((γ.prod γ).prod ρ) :=
    vd_integrable_triple c1 hb hc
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
    rw [vd_integral_triple (fun w => a w ^ 2) (fun _ => 1) (fun _ => 1)]
    simp
  have e2 : ∫ p : (E × E) × (ℝ × ℝ), 1 * b p.1.2 ^ 2 * 1 ∂((γ.prod γ).prod ρ) = ∫ w, b w ^ 2 ∂γ := by
    rw [vd_integral_triple (fun _ => 1) (fun w => b w ^ 2) (fun _ => 1)]
    simp
  have e3 : ∫ p : (E × E) × (ℝ × ℝ), 1 * 1 * c p.2 ^ 2 ∂((γ.prod γ).prod ρ) = ∫ y, c y ^ 2 ∂ρ := by
    rw [vd_integral_triple (fun _ => 1) (fun _ => 1) (fun y => c y ^ 2)]
    simp
  have e4 : ∫ p : (E × E) × (ℝ × ℝ), a p.1.1 * b p.1.2 * 1 ∂((γ.prod γ).prod ρ) = 0 := by
    rw [vd_integral_triple a b (fun _ => 1)]
    simp [ha0]
  have e5 : ∫ p : (E × E) × (ℝ × ℝ), a p.1.1 * 1 * c p.2 ∂((γ.prod γ).prod ρ) = 0 := by
    rw [vd_integral_triple a (fun _ => 1) c]
    simp [hc0]
  have e6 : ∫ p : (E × E) × (ℝ × ℝ), 1 * b p.1.2 * c p.2 ∂((γ.prod γ).prod ρ) = 0 := by
    rw [vd_integral_triple (fun _ => 1) b c]
    simp [hb0]
  rw [hexp, integral_sub jE4 (iBC.const_mul 2), integral_add jE3 (iAC.const_mul 2),
    integral_sub jE2 (iAB.const_mul 2), integral_add jE1 iC, integral_add iA iB, e1, e2, e3,
    integral_const_mul (2 : ℝ), integral_const_mul (2 : ℝ), integral_const_mul (2 : ℝ), e4, e5, e6]
  ring

/-! ## The difference `F(W) + z₀ - (G(W') + z₁)` on the law `estLaw` -/

/-- The mean, the square integrability and the variance bound of `F(W) + z₀ - (G(W') + z₁)` for two `K`-Lipschitz
functions `F`, `G` of the two directions and two centred noises of second moment at most one. -/
private lemma vd_generic (F G : E → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ x y, |F x - F y| ≤ K * ‖x - y‖) (hG : ∀ x y, |G x - G y| ≤ K * ‖x - y‖)
    (ν₀ ν₁ : Measure ℝ) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hz0 : Integrable (fun z : ℝ => z ^ 2) ν₀) (hz1 : Integrable (fun z : ℝ => z ^ 2) ν₁)
    (m0 : ∫ z, z ∂ν₀ = 0) (m1 : ∫ z, z ∂ν₁ = 0) (v0 : ∫ z, z ^ 2 ∂ν₀ ≤ 1) (v1 : ∫ z, z ^ 2 ∂ν₁ ≤ 1) :
    MemLp (fun p : (E × E) × (ℝ × ℝ) => F p.1.1 + p.2.1 - (G p.1.2 + p.2.2)) 2
        (((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁)) ∧
      ∫ p, (F p.1.1 + p.2.1 - (G p.1.2 + p.2.2)) ∂(((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁)) =
        (∫ w, F w ∂stdGaussian E) - ∫ w, G w ∂stdGaussian E ∧
      variance (fun p : (E × E) × (ℝ × ℝ) => F p.1.1 + p.2.1 - (G p.1.2 + p.2.2))
          (((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁)) ≤ 2 + 2 * K ^ 2 := by
  set μ : Measure ((E × E) × (ℝ × ℝ)) := ((stdGaussian E).prod (stdGaussian E)).prod (ν₀.prod ν₁) with hμ
  have hFi : Integrable F (stdGaussian E) := vd_integrable_lip_fun hK hF
  have hGi : Integrable G (stdGaussian E) := vd_integrable_lip_fun hK hG
  have hz0i : Integrable (fun z : ℝ => z) ν₀ := vd_integrable_id_of_sq hz0
  have hz1i : Integrable (fun z : ℝ => z) ν₁ := vd_integrable_id_of_sq hz1
  have hF2 : Integrable (fun w => F w ^ 2) (stdGaussian E) := vd_integrable_lip_pow (j := 2) hK hF
  have hG2 : Integrable (fun w => G w ^ 2) (stdGaussian E) := vd_integrable_lip_pow (j := 2) hK hG
  -- the four parts of the integrand, each integrable on the product
  have hP1 : Integrable (fun p : (E × E) × (ℝ × ℝ) => F p.1.1) μ := vd_integrable_fst_fst hFi
  have hP2 : Integrable (fun p : (E × E) × (ℝ × ℝ) => p.2.1) μ :=
    (hz0i.comp_fst ν₁).comp_snd ((stdGaussian E).prod (stdGaussian E))
  have hP3 : Integrable (fun p : (E × E) × (ℝ × ℝ) => G p.1.2) μ :=
    (hGi.comp_snd (stdGaussian E)).comp_fst (ν₀.prod ν₁)
  have hP4 : Integrable (fun p : (E × E) × (ℝ × ℝ) => p.2.2) μ :=
    (hz1i.comp_snd ν₀).comp_snd ((stdGaussian E).prod (stdGaussian E))
  have hX1 : Integrable (fun p : (E × E) × (ℝ × ℝ) => F p.1.1 + p.2.1) μ := hP1.add hP2
  have hX2 : Integrable (fun p : (E × E) × (ℝ × ℝ) => G p.1.2 + p.2.2) μ := hP3.add hP4
  have hXi : Integrable (fun p : (E × E) × (ℝ × ℝ) => F p.1.1 + p.2.1 - (G p.1.2 + p.2.2)) μ := hX1.sub hX2
  -- the noises are centred
  have hI2 : ∫ p : (E × E) × (ℝ × ℝ), p.2.1 ∂μ = 0 := by
    rw [hμ, integral_fun_snd (fun y : ℝ × ℝ => y.1), integral_fun_fst (fun z : ℝ => z), m0]
    simp
  have hI4 : ∫ p : (E × E) × (ℝ × ℝ), p.2.2 ∂μ = 0 := by
    rw [hμ, integral_fun_snd (fun y : ℝ × ℝ => y.2), integral_fun_snd (fun z : ℝ => z), m1]
    simp
  -- the mean
  have hmean : ∫ p, (F p.1.1 + p.2.1 - (G p.1.2 + p.2.2)) ∂μ =
      (∫ w, F w ∂stdGaussian E) - ∫ w, G w ∂stdGaussian E := by
    rw [integral_sub hX1 hX2, integral_add hP1 hP2, integral_add hP3 hP4, hI2, hI4,
      vd_integral_fst_fst (stdGaussian E) (ν₀.prod ν₁) F, vd_integral_snd_fst (stdGaussian E) (ν₀.prod ν₁) G]
    ring
  -- square integrability
  have hcont : Continuous (fun p : (E × E) × (ℝ × ℝ) => F p.1.1 + p.2.1 - (G p.1.2 + p.2.2)) := by
    have hFc : Continuous F := continuous_of_lip hF
    have hGc : Continuous G := continuous_of_lip hG
    fun_prop
  have hsq : Integrable (fun p : (E × E) × (ℝ × ℝ) => (F p.1.1 + p.2.1 - (G p.1.2 + p.2.2)) ^ 2) μ := by
    have hQ1 : Integrable (fun p : (E × E) × (ℝ × ℝ) => F p.1.1 ^ 2) μ := vd_integrable_fst_fst hF2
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
    exact vd_sq_sum_four _ _ _ _
  have hmem : MemLp (fun p : (E × E) × (ℝ × ℝ) => F p.1.1 + p.2.1 - (G p.1.2 + p.2.2)) 2 μ :=
    (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).2 hsq
  -- the variance: the centred parts, expanded
  have hvar_eq : variance (fun p : (E × E) × (ℝ × ℝ) => F p.1.1 + p.2.1 - (G p.1.2 + p.2.2)) μ =
      ∫ p, ((F p.1.1 - ∫ x, F x ∂stdGaussian E) - (G p.1.2 - ∫ x, G x ∂stdGaussian E) + (p.2.1 - p.2.2)) ^ 2 ∂μ := by
    rw [variance_eq_integral hXi.aemeasurable, hmean]
    congr 1
    funext p
    ring
  have ha : Integrable (fun w => F w - ∫ x, F x ∂stdGaussian E) (stdGaussian E) :=
    hFi.sub (integrable_const _)
  have hb : Integrable (fun w => G w - ∫ x, G x ∂stdGaussian E) (stdGaussian E) :=
    hGi.sub (integrable_const _)
  have hal : ∀ x y, |(F x - ∫ z, F z ∂stdGaussian E) - (F y - ∫ z, F z ∂stdGaussian E)| ≤ K * ‖x - y‖ := by
    intro x y
    rw [sub_sub_sub_cancel_right]
    exact hF x y
  have hbl : ∀ x y, |(G x - ∫ z, G z ∂stdGaussian E) - (G y - ∫ z, G z ∂stdGaussian E)| ≤ K * ‖x - y‖ := by
    intro x y
    rw [sub_sub_sub_cancel_right]
    exact hG x y
  have ha2 : Integrable (fun w => (F w - ∫ x, F x ∂stdGaussian E) ^ 2) (stdGaussian E) :=
    vd_integrable_lip_pow (j := 2) hK hal
  have hb2 : Integrable (fun w => (G w - ∫ x, G x ∂stdGaussian E) ^ 2) (stdGaussian E) :=
    vd_integrable_lip_pow (j := 2) hK hbl
  have ha0 : ∫ w, (F w - ∫ x, F x ∂stdGaussian E) ∂stdGaussian E = 0 := by
    rw [integral_sub hFi (integrable_const _), integral_const]
    simp
  have hb0 : ∫ w, (G w - ∫ x, G x ∂stdGaussian E) ∂stdGaussian E = 0 := by
    rw [integral_sub hGi (integrable_const _), integral_const]
    simp
  have hc : Integrable (fun y : ℝ × ℝ => y.1 - y.2) (ν₀.prod ν₁) :=
    (hz0i.comp_fst ν₁).sub (hz1i.comp_snd ν₀)
  have hc2 : Integrable (fun y : ℝ × ℝ => (y.1 - y.2) ^ 2) (ν₀.prod ν₁) := vd_integrable_diff_sq hz0 hz1
  have hc0 : ∫ y : ℝ × ℝ, (y.1 - y.2) ∂(ν₀.prod ν₁) = 0 := by
    rw [integral_sub (hz0i.comp_fst ν₁) (hz1i.comp_snd ν₀), integral_fun_fst (fun z : ℝ => z),
      integral_fun_snd (fun z : ℝ => z), m0, m1]
    simp
  have hA := vd_integral_sq_le_of_lip hK hF
  have hB := vd_integral_sq_le_of_lip hK hG
  have hD := vd_integral_diff_sq_le hz0 hz1 m0 m1 v0 v1
  have hbound : ∫ p, ((F p.1.1 - ∫ x, F x ∂stdGaussian E) - (G p.1.2 - ∫ x, G x ∂stdGaussian E) +
      (p.2.1 - p.2.2)) ^ 2 ∂μ ≤ 2 + 2 * K ^ 2 := by
    rw [hμ, vd_integral_sq_three (fun w => F w - ∫ x, F x ∂stdGaussian E)
      (fun w => G w - ∫ x, G x ∂stdGaussian E) (fun y : ℝ × ℝ => y.1 - y.2) ha hb hc ha2 hb2 hc2 ha0 hb0 hc0]
    linarith
  have hvar : variance (fun p : (E × E) × (ℝ × ℝ) => F p.1.1 + p.2.1 - (G p.1.2 + p.2.2)) μ ≤ 2 + 2 * K ^ 2 := by
    rw [hvar_eq]
    exact hbound
  exact ⟨hmem, hmean, hvar⟩

/-! ## The value test's difference -/

private lemma vd_lip_scale_half {φ : E → ℝ} {L : ℝ} (hφ : ∀ x y : E, |φ x - φ y| ≤ L * ‖x - y‖) (y x x' : E) :
    |φ (y + (1 / 2 : ℝ) • x) - φ (y + (1 / 2 : ℝ) • x')| ≤ L / 2 * ‖x - x'‖ := by
  have h := hφ (y + (1 / 2 : ℝ) • x) (y + (1 / 2 : ℝ) • x')
  have e : ‖y + (1 / 2 : ℝ) • x - (y + (1 / 2 : ℝ) • x')‖ = 1 / 2 * ‖x - x'‖ := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [e] at h
  calc _ ≤ L * (1 / 2 * ‖x - x'‖) := h
    _ = L / 2 * ‖x - x'‖ := by ring

/-- The value test's difference is square integrable, with mean `F_{1/2}(o) - F_{1/2}(0)` and variance at most
`2 + L²/2`. -/
theorem valDiff_moments : ValueDiffSpec := by
  intro E _ _ _ _ _ φ L ν₀ ν₁ _ _ o hL hφ hz0 hz1 hm0 hm1 hv0 hv1
  have hK : 0 ≤ L / 2 := div_nonneg hL (by norm_num)
  have hF : ∀ x y : E, |φ (o + (1 / 2 : ℝ) • x) - φ (o + (1 / 2 : ℝ) • y)| ≤ L / 2 * ‖x - y‖ :=
    fun x y => vd_lip_scale_half hφ o x y
  have hG : ∀ x y : E, |φ ((1 / 2 : ℝ) • x) - φ ((1 / 2 : ℝ) • y)| ≤ L / 2 * ‖x - y‖ := by
    intro x y
    simpa only [zero_add] using vd_lip_scale_half hφ 0 x y
  obtain ⟨h1, h2, h3⟩ := vd_generic (E := E) (fun w => φ (o + (1 / 2 : ℝ) • w))
    (fun w => φ ((1 / 2 : ℝ) • w)) hK hF hG ν₀ ν₁ hz0 hz1 hm0 hm1 hv0 hv1
  have hs : smoothed φ (1 / 2) 0 = ∫ w, φ ((1 / 2 : ℝ) • w) ∂stdGaussian E := by
    simp only [smoothed, zero_add]
  refine ⟨h1, ?_, ?_⟩
  · rw [hs]
    exact h2
  · have e : 2 + 2 * (L / 2) ^ 2 = 2 + L ^ 2 / 2 := by ring
    exact h3.trans_eq e

end BcoDim.Origin
