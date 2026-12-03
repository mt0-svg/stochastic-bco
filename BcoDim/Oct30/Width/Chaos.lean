/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Parseval
public import TauCeti.RingTheory.Polynomial.Hermite.Rotation
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The Hermite chaos of a Gaussian pair with coordinatewise correlations

For `ρ : ι → ℝ` with `ρ_i² ≤ 1`, the pair `(Z, Z̃)` with `Z̃_i = ρ_i Z_i + (1 - ρ_i²)^{1/2} Z'_i`, `Z, Z'`
independent of law `γ^ι`, has `Z̃ ~ γ^ι` (`measurePreserving_cpl`), and for `G, K ∈ L²(γ^ι)`
`E[G(Z) K(Z̃)] = Σ_α ρ^α Ĝ_α K̂_α` (`hasSum_pair`), where `Ĝ_α = E[ψ_α(Z) G(Z)]` is the coefficient on the
normalized Hermite product `ψ_α(x) = ∏_i H_{α_i}(x_i)/(α_i!)^{1/2}` (TauCeti `gaussianHermitePiBasis`). The
one-dimensional input is the noise identity `E H_n(ρ c + s G) = ρⁿ H_n(c)` for `ρ² + s² = 1`
(`integral_noise`, from TauCeti `hermite_aeval_mul_add_mul` and the orthogonality of the Hermite polynomials).
-/

open MeasureTheory ProbabilityTheory Polynomial Real
open scoped RealInnerProductSpace

namespace BcoDim.Oct30.Width.Chaos

/-- The standard Gaussian law of `ι → ℝ`. -/
noncomputable abbrev gpi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => gaussianReal 0 1

/-- The normalized Hermite polynomial `H_n(x)/(n!)^{1/2}`. -/
noncomputable def hn (n : ℕ) (x : ℝ) : ℝ := aeval x (hermite n) / √(n.factorial : ℝ)

variable {ι : Type*} [Fintype ι]

/-- The normalized Hermite product `ψ_α(x) = ∏_i H_{α_i}(x_i)/(α_i!)^{1/2}`. -/
noncomputable def hpsi (a : ι → ℕ) (x : ι → ℝ) : ℝ := ∏ i, hn (a i) (x i)

/-- The Hermite coefficient `Ĝ_α = E[ψ_α(Z) G(Z)]`. -/
noncomputable def hcoef (G : (ι → ℝ) → ℝ) (a : ι → ℕ) : ℝ := ∫ x, hpsi a x * G x ∂(gpi ι)

/-- The coupled point `ρ z + (1 - ρ²)^{1/2} z'`, coordinatewise. -/
noncomputable def cpl (ρ : ι → ℝ) (z z' : ι → ℝ) : ι → ℝ := fun i => ρ i * z i + √(1 - ρ i ^ 2) * z' i

/-- `ρ^α = ∏_i ρ_i^{α_i}`. -/
def mpow (ρ : ι → ℝ) (a : ι → ℕ) : ℝ := ∏ i, ρ i ^ a i

/-! ## One dimension -/

theorem memLp_aeval_hermite (n : ℕ) : MemLp (fun x : ℝ => aeval x (hermite n)) 2 (gaussianReal 0 1) :=
  (TauCeti.memLp_two_eval_gaussianReal 0 1 (TauCeti.hermiteℝ n)).congr_norm
    (by fun_prop) (Filter.Eventually.of_forall fun x => by rw [TauCeti.eval_hermiteℝ])

theorem continuous_hn (n : ℕ) : Continuous (hn n) := by
  unfold hn; exact (Polynomial.continuous_aeval _).div_const _

theorem memLp_hn (n : ℕ) : MemLp (hn n) 2 (gaussianReal 0 1) := by
  have h := (memLp_aeval_hermite n).const_mul ((√(n.factorial : ℝ))⁻¹)
  refine h.congr_norm (continuous_hn n).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  simp only [hn, div_eq_inv_mul]

theorem integrable_aeval_hermite (n : ℕ) : Integrable (fun x : ℝ => aeval x (hermite n)) (gaussianReal 0 1) :=
  (memLp_aeval_hermite n).integrable one_le_two

/-- `E H_m(G) = 1` if `m = 0`, else `0`. -/
theorem integral_aeval_hermite (m : ℕ) :
    ∫ x, aeval x (hermite m) ∂(gaussianReal 0 1) = if m = 0 then 1 else 0 := by
  have h := TauCeti.integral_hermite_mul_hermite_gaussianReal m 0
  simp only [hermite_zero, map_one, mul_one, Nat.factorial_zero, Nat.cast_one] at h
  simpa using h

/-- **The noise identity.** For `ρ² + s² = 1`, `E H_n(ρ c + s G) = ρⁿ H_n(c)`. -/
theorem integral_noise (n : ℕ) {ρ s : ℝ} (h : ρ ^ 2 + s ^ 2 = 1) (c : ℝ) :
    ∫ g, aeval (ρ * c + s * g) (hermite n) ∂(gaussianReal 0 1) = ρ ^ n * aeval c (hermite n) := by
  simp_rw [hermite_aeval_mul_add_mul h c _ n]
  rw [integral_finsetSum _ fun m _ => (integrable_aeval_hermite m).const_mul _]
  simp_rw [integral_const_mul, integral_aeval_hermite]
  rw [Finset.sum_eq_single 0 (fun m _ hm => by simp [hm]) (fun h0 => by simp at h0)]
  simp

/-- `E[ψ_m(G) ψ_n(ρ G + s G')] = ρⁿ` if `m = n`, else `0`, for `ρ² + s² = 1`. -/
theorem integral_pair_one (m n : ℕ) {ρ s : ℝ} (h : ρ ^ 2 + s ^ 2 = 1) :
    ∫ p : ℝ × ℝ, hn m p.1 * hn n (ρ * p.1 + s * p.2) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      if m = n then ρ ^ n else 0 := by
  have hmp : MeasurePreserving (fun p : ℝ × ℝ => ρ * p.1 + s * p.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) (gaussianReal 0 1) :=
    ⟨by fun_prop, TauCeti.Probability.gaussianReal_map_linear_combination ρ s h⟩
  have hi : Integrable (fun p : ℝ × ℝ => hn m p.1 * hn n (ρ * p.1 + s * p.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ((memLp_hn m).comp_measurePreserving (measurePreserving_fst)).integrable_mul
      ((memLp_hn n).comp_measurePreserving hmp)
  rw [integral_prod _ hi]
  have hin : ∀ x : ℝ, ∫ y, hn m x * hn n (ρ * x + s * y) ∂(gaussianReal 0 1) =
      ρ ^ n * (hn m x * hn n x) := fun x => by
    simp only [hn, mul_div_assoc', integral_div, integral_const_mul]
    rw [integral_noise n h x]
    ring
  simp_rw [hin, integral_const_mul]
  have ho : ∫ x, hn m x * hn n x ∂(gaussianReal 0 1) = if m = n then 1 else 0 := by
    have h2 := TauCeti.integral_hermite_mul_hermite_gaussianReal m n
    have e : ∀ x : ℝ, hn m x * hn n x =
        aeval x (hermite m) * aeval x (hermite n) / (√(m.factorial : ℝ) * √(n.factorial : ℝ)) := fun x => by
      simp only [hn]; ring
    simp_rw [e, integral_div, h2]
    split_ifs with hmn
    · subst hmn
      rw [← sq, Real.sq_sqrt (Nat.cast_nonneg _), div_self (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))]
    · simp
  rw [ho]
  split_ifs <;> simp

/-! ## The product structure -/

omit [Fintype ι] in
theorem measurableEquiv_arrowProd_apply (q : ι → ℝ × ℝ) :
    MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι q = (fun i => (q i).1, fun i => (q i).2) := rfl

/-- `E ∏_i u_i(Z_i, Z'_i) = ∏_i E u_i(G, G')`. -/
theorem integral_prod_pi (u : ι → ℝ × ℝ → ℝ) :
    ∫ p, ∏ i, u i (p.1 i, p.2 i) ∂((gpi ι).prod (gpi ι)) =
      ∏ i, ∫ q, u i q ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hmp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ => gaussianReal 0 1)
    (fun _ => gaussianReal 0 1)
  rw [← hmp.integral_comp' (fun p : (ι → ℝ) × (ι → ℝ) => ∏ i, u i (p.1 i, p.2 i))]
  simp only [measurableEquiv_arrowProd_apply, Prod.mk.eta]
  exact integral_fintype_prod_eq_prod (fun i => u i)

/-- The coupled point has the law `γ^ι`. -/
theorem measurePreserving_cpl (ρ : ι → ℝ) (hρ : ∀ i, ρ i ^ 2 ≤ 1) :
    MeasurePreserving (fun p : (ι → ℝ) × (ι → ℝ) => cpl ρ p.1 p.2) ((gpi ι).prod (gpi ι)) (gpi ι) := by
  have hmp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ => gaussianReal 0 1)
    (fun _ => gaussianReal 0 1)
  have h1 : ∀ i, MeasurePreserving (fun q : ℝ × ℝ => ρ i * q.1 + √(1 - ρ i ^ 2) * q.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) (gaussianReal 0 1) := fun i =>
    ⟨by fun_prop, TauCeti.Probability.gaussianReal_map_linear_combination _ _
      (by rw [Real.sq_sqrt (sub_nonneg.2 (hρ i))]; ring)⟩
  have hpi := measurePreserving_pi (fun _ : ι => (gaussianReal 0 1).prod (gaussianReal 0 1))
    (fun _ : ι => gaussianReal 0 1) h1
  exact hpi.comp hmp.symm

/-- `E[ψ_α(Z) ψ_β(Z̃)] = ρ^α` if `α = β`, else `0`. -/
theorem integral_hpsi_pair (ρ : ι → ℝ) (hρ : ∀ i, ρ i ^ 2 ≤ 1) (a b : ι → ℕ) :
    ∫ p, hpsi a p.1 * hpsi b (cpl ρ p.1 p.2) ∂((gpi ι).prod (gpi ι)) = if a = b then mpow ρ a else 0 := by
  obtain ⟨u, hu⟩ : ∃ u : ι → ℝ × ℝ → ℝ,
      u = fun i q => hn (a i) q.1 * hn (b i) (ρ i * q.1 + √(1 - ρ i ^ 2) * q.2) := ⟨_, rfl⟩
  have e : (fun p : (ι → ℝ) × (ι → ℝ) => hpsi a p.1 * hpsi b (cpl ρ p.1 p.2)) =
      fun p => ∏ i, u i (p.1 i, p.2 i) := funext fun p => by
    simp only [hu, hpsi, cpl, ← Finset.prod_mul_distrib]
  rw [e, integral_prod_pi u]
  have h1 : ∀ i, ∫ q, u i q ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      if a i = b i then ρ i ^ b i else 0 := fun i => by
    rw [hu]
    exact integral_pair_one _ _ (by rw [Real.sq_sqrt (sub_nonneg.2 (hρ i))]; ring)
  simp_rw [h1]
  split_ifs with hab
  · subst hab; simp [mpow]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-! ## The expansion in `L²(γ^ι)` -/

/-- The Hermite basis of `L²(γ^ι)` (TauCeti). -/
noncomputable abbrev hb (ι : Type*) [Fintype ι] : HilbertBasis (ι → ℕ) ℝ (Lp ℝ 2 (gpi ι)) :=
  TauCeti.gaussianHermitePiBasis ℝ ι

theorem coeFn_hb (a : ι → ℕ) : ⇑(hb ι a) =ᵐ[gpi ι] hpsi a := by
  filter_upwards [TauCeti.coeFn_gaussianHermitePiBasis ℝ ι a] with x hx
  rw [hx]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, hpsi, hn]

theorem memLp_hpsi (a : ι → ℕ) : MemLp (hpsi a) 2 (gpi ι) :=
  (Lp.memLp (hb ι a)).ae_eq (coeFn_hb a)

theorem hb_repr (G : Lp ℝ 2 (gpi ι)) (a : ι → ℕ) : (hb ι).repr G a = ∫ x, hpsi a x * G x ∂(gpi ι) := by
  rw [TauCeti.gaussianHermitePiBasis_repr_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, hpsi, hn]

theorem hb_repr_toLp {G : (ι → ℝ) → ℝ} (hG : MemLp G 2 (gpi ι)) (a : ι → ℕ) :
    (hb ι).repr (hG.toLp G) a = hcoef G a := by
  rw [hb_repr, hcoef]
  refine integral_congr_ae ?_
  filter_upwards [hG.coeFn_toLp] with x hx
  rw [hx]

variable (ρ : ι → ℝ) (hρ : ∀ i, ρ i ^ 2 ≤ 1)

/-- `G ↦ G(Z)`, from `L²(γ^ι)` to `L²(γ^ι ⊗ γ^ι)`. -/
noncomputable def lift1 : Lp ℝ 2 (gpi ι) →L[ℝ] Lp ℝ 2 ((gpi ι).prod (gpi ι)) :=
  (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst
    (measurePreserving_fst (μ := gpi ι) (ν := gpi ι))).toContinuousLinearMap

/-- `K ↦ K(Z̃)`, from `L²(γ^ι)` to `L²(γ^ι ⊗ γ^ι)`. -/
noncomputable def lift2 : Lp ℝ 2 (gpi ι) →L[ℝ] Lp ℝ 2 ((gpi ι).prod (gpi ι)) :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_cpl ρ hρ)).toContinuousLinearMap

theorem coeFn_lift1 (G : Lp ℝ 2 (gpi ι)) :
    ⇑(lift1 G) =ᵐ[(gpi ι).prod (gpi ι)] fun p => G p.1 :=
  Lp.coeFn_compMeasurePreserving G _

theorem coeFn_lift2 (K : Lp ℝ 2 (gpi ι)) :
    ⇑(lift2 ρ hρ K) =ᵐ[(gpi ι).prod (gpi ι)] fun p => K (cpl ρ p.1 p.2) :=
  Lp.coeFn_compMeasurePreserving K _

theorem inner_lift (G K : Lp ℝ 2 (gpi ι)) :
    ⟪lift1 G, lift2 ρ hρ K⟫ = ∫ p, G p.1 * K (cpl ρ p.1 p.2) ∂((gpi ι).prod (gpi ι)) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lift1 G, coeFn_lift2 ρ hρ K] with p h1 h2
  rw [h1, h2, RCLike.inner_apply', conj_trivial]

theorem inner_lift_hb (a c : ι → ℕ) :
    ⟪lift1 (hb ι a), lift2 ρ hρ (hb ι c)⟫ = if a = c then mpow ρ a else 0 := by
  rw [inner_lift, ← integral_hpsi_pair ρ hρ a c]
  refine integral_congr_ae ?_
  have h1 := (measurePreserving_fst (μ := gpi ι) (ν := gpi ι)).quasiMeasurePreserving.ae_eq_comp
    (coeFn_hb a)
  have h2 := (measurePreserving_cpl ρ hρ).quasiMeasurePreserving.ae_eq_comp (coeFn_hb (ι := ι) c)
  filter_upwards [h1, h2] with p hp1 hp2
  simp only [Function.comp_apply] at hp1 hp2
  rw [hp1, hp2]

theorem hasSum_inner_lift (G K : Lp ℝ 2 (gpi ι)) :
    HasSum (fun a => mpow ρ a * ((hb ι).repr G a * (hb ι).repr K a)) ⟪lift1 G, lift2 ρ hρ K⟫ := by
  have hstep : ∀ a, ⟪lift1 (hb ι a), lift2 ρ hρ K⟫ = mpow ρ a * (hb ι).repr K a := by
    intro a
    have hs := ((innerSL ℝ (lift1 (hb ι a))).comp (lift2 ρ hρ)).hasSum ((hb ι).hasSum_repr K)
    simp only [ContinuousLinearMap.comp_apply, map_smul, innerSL_apply_apply,
      inner_lift_hb] at hs
    refine hs.unique ?_
    convert hasSum_ite_eq a (mpow ρ a * (hb ι).repr K a) using 1
    funext c
    by_cases h : c = a
    · subst h; simp [mul_comm]
    · simp [h, Ne.symm h]
  have hs := ((innerSL ℝ (lift2 ρ hρ K)).comp (lift1)).hasSum ((hb ι).hasSum_repr G)
  simp only [ContinuousLinearMap.comp_apply, map_smul, innerSL_apply_apply] at hs
  rw [real_inner_comm]
  convert hs using 1
  funext a
  rw [real_inner_comm, hstep]
  ring

theorem integral_pair_eq_inner {G K : (ι → ℝ) → ℝ} (hG : MemLp G 2 (gpi ι)) (hK : MemLp K 2 (gpi ι)) :
    ∫ p, G p.1 * K (cpl ρ p.1 p.2) ∂((gpi ι).prod (gpi ι)) = ⟪lift1 (hG.toLp G), lift2 ρ hρ (hK.toLp K)⟫ := by
  rw [inner_lift]
  refine integral_congr_ae ?_
  have h1 := (measurePreserving_fst (μ := gpi ι) (ν := gpi ι)).quasiMeasurePreserving.ae_eq_comp
    hG.coeFn_toLp
  have h2 := (measurePreserving_cpl ρ hρ).quasiMeasurePreserving.ae_eq_comp hK.coeFn_toLp
  filter_upwards [h1, h2] with p hp1 hp2
  simp only [Function.comp_apply] at hp1 hp2
  rw [hp1, hp2]

include hρ in
/-- **The pairing.** For `G, K ∈ L²(γ^ι)`, `E[G(Z) K(Z̃)] = Σ_α ρ^α Ĝ_α K̂_α`. -/
theorem hasSum_pair {G K : (ι → ℝ) → ℝ} (hG : MemLp G 2 (gpi ι)) (hK : MemLp K 2 (gpi ι)) :
    HasSum (fun a => mpow ρ a * (hcoef G a * hcoef K a))
      (∫ p, G p.1 * K (cpl ρ p.1 p.2) ∂((gpi ι).prod (gpi ι))) := by
  rw [integral_pair_eq_inner ρ hρ hG hK]
  simpa only [hb_repr_toLp] using hasSum_inner_lift ρ hρ (hG.toLp G) (hK.toLp K)

omit ρ hρ in
/-- **Parseval.** `E[G(Z) K(Z)] = Σ_α Ĝ_α K̂_α`. -/
theorem hasSum_hcoef_mul {G K : (ι → ℝ) → ℝ} (hG : MemLp G 2 (gpi ι)) (hK : MemLp K 2 (gpi ι)) :
    HasSum (fun a => hcoef G a * hcoef K a) (∫ x, G x * K x ∂(gpi ι)) := by
  have h := hasSum_pair (fun _ => 1) (fun _ => by norm_num) hG hK
  have e1 : ∀ a, mpow (fun _ : ι => (1 : ℝ)) a = 1 := fun a => by simp [mpow]
  have e2 : ∀ p : (ι → ℝ) × (ι → ℝ), cpl (fun _ => 1) p.1 p.2 = p.1 := fun p => by
    funext i; simp [cpl]
  simp only [e1, one_mul, e2] at h
  rwa [integral_fun_fst (f := fun x => G x * K x), probReal_univ, one_smul] at h

omit ρ hρ in
theorem abs_mul_le_half (x y : ℝ) : |x * y| ≤ (x ^ 2 + y ^ 2) / 2 := by
  rw [abs_mul]; nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]

omit ρ hρ in
theorem summable_abs_hcoef_mul {G K : (ι → ℝ) → ℝ} (hG : MemLp G 2 (gpi ι)) (hK : MemLp K 2 (gpi ι)) :
    Summable fun a => |hcoef G a * hcoef K a| := by
  have h1 := (hasSum_hcoef_mul hG hG).summable
  have h2 := (hasSum_hcoef_mul hK hK).summable
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun a => ?_) ((h1.add h2).div_const 2)
  have := abs_mul_le_half (hcoef G a) (hcoef K a)
  simpa [sq] using this

end BcoDim.Oct30.Width.Chaos
