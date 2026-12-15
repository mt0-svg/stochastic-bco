/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Read.Raw
public import BcoDim.Field.Persp.Spec.Read

/-!
# The raw read against a random oracle: means and second moments (Lemma "Reads of random losses" (a), (b))

The field form of BcoDim/Persp/Read/Raw.lean (Lemma "Reads of random losses" (d) of the paper, on (a) and (b) of Lemma "One read"). Under the step's
law `N(0, I) ⊗ O.P ⊗ O.P` the observations split as `Y± = φ(y ± W/2) + ξ±` with `ξ± = O.ev θ± (y ± W/2) - φ(y ± W/2)`.
Given `W`, the two parameters are independent of law `O.P`, so `ξ₊`, `ξ₋` are centred, uncorrelated, of second
moment at most `1/4` and bounded by `1` (`PSOracleF`). The square of `(F(W) + H(W, θ)) K(W)` integrates to at most
`E(FK)² + c E K²` when `H(W, ·)` is centred, bounded and of second moment at most `c` at every `W`
(`rawF_integral_sq_prod`, the parameters integrated first at a fixed direction).

* `rawValueF`: the mean read `½(Y₊ + Y₋)` has mean `F_{1/2}(y)` and second moment about it at most `L²/4 + 1/8`.
* `rawGradF`: `(Y₊ - Y₋) W` has mean `steinGrad φ (1/2) y`, and `E[((Y₊ - Y₋) ⟪W, u⟫)²] ≤ (3 e L² + 1/2) |u|²`.

The noise-free parts are those of the N3 proof (`raw_integral_sq_le_of_lip`, `raw_integral_sq_mul_inner_sq_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Stage BcoDim.Count

namespace BcoDim.Persp

/-! ## The oracles of the solve -/

section Oracle

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {O : ROracle E} {φ : E → ℝ} {i : PSIn E F}

/-- The centred observation lies in `[-1, 1]`: two observations at one point differ by at most `1`, and `φ x` is
their mean. -/
theorem PSOracleF.abs_ev_sub_le (h : PSOracleF O φ i) (θ : O.Θ) (x : E) : |O.ev θ x - φ x| ≤ 1 := by
  have hi := h.centred.integrable x
  have e : O.ev θ x - φ x = ∫ θ', (O.ev θ x - O.ev θ' x) ∂O.P := by
    rw [integral_sub (integrable_const _) hi, h.centred.mean x, integral_const, probReal_univ, one_smul]
  rw [e]
  calc |∫ θ', (O.ev θ x - O.ev θ' x) ∂O.P| ≤ ∫ θ', |O.ev θ x - O.ev θ' x| ∂O.P := abs_integral_le_integral_abs
    _ ≤ ∫ _θ', (1 : ℝ) ∂O.P :=
        integral_mono ((integrable_const _).sub hi).abs (integrable_const _) fun θ' => h.range x θ θ'
    _ = 1 := by simp

/-- The centred observation has mean `0`. -/
theorem PSOracleF.integral_ev_sub (h : PSOracleF O φ i) (x : E) : ∫ θ, (O.ev θ x - φ x) ∂O.P = 0 := by
  rw [integral_sub (h.centred.integrable x) (integrable_const _), h.centred.mean x]
  simp

/-- The centred observation has second moment at most `1/4` (the proxy). -/
theorem PSOracleF.integral_ev_sub_sq_le (h : PSOracleF O φ i) (x : E) :
    ∫ θ, (O.ev θ x - φ x) ^ 2 ∂O.P ≤ 1 / 4 := by
  have := subG_integral_sq_le (h.centred.subG x)
  simpa using this

end Oracle

namespace ReadAux

/-! ## Products with a factor depending on the first coordinate -/

section ProdDep

theorem rawF_integrable_of_bound {γ : Type} [MeasurableSpace γ] {m : Measure γ} [IsFiniteMeasure m] {f : γ → ℝ}
    (hf : Measurable f) {C : ℝ} (h : ∀ x, |f x| ≤ C) : Integrable f m :=
  (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h x)

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- `∫ (F(x) + H(x, z)) = ∫ F` on a product, for `H` bounded and centred in `z` at every `x`. -/
theorem rawF_integral_add_prod {F : α → ℝ} {H : α × β → ℝ} {C : ℝ} (hF : Integrable F μ) (hH : Measurable H)
    (hHb : ∀ p, |H p| ≤ C) (hH0 : ∀ x, ∫ z, H (x, z) ∂ν = 0) :
    Integrable (fun p : α × β => F p.1 + H p) (μ.prod ν) ∧ ∫ p, (F p.1 + H p) ∂(μ.prod ν) = ∫ x, F x ∂μ := by
  have hi : Integrable H (μ.prod ν) := rawF_integrable_of_bound hH hHb
  refine ⟨(hF.comp_fst ν).add hi, ?_⟩
  rw [integral_add (hF.comp_fst ν) hi, raw_integral_fst, integral_prod _ hi]
  simp [hH0]

/-- `∫ H(x, z) • h(x) = 0` on a product, for `H` bounded and centred in `z` at every `x`. -/
theorem rawF_integral_smul_prod {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {H : α × β → ℝ} {h : α → G} {C : ℝ} (hH : Measurable H) (hHb : ∀ p, |H p| ≤ C)
    (hH0 : ∀ x, ∫ z, H (x, z) ∂ν = 0) (hh : Integrable h μ) :
    Integrable (fun p : α × β => H p • h p.1) (μ.prod ν) ∧ ∫ p, H p • h p.1 ∂(μ.prod ν) = 0 := by
  have hm : AEStronglyMeasurable (fun p : α × β => H p • h p.1) (μ.prod ν) :=
    hH.aestronglyMeasurable.smul hh.1.comp_fst
  have hi : Integrable (fun p : α × β => H p • h p.1) (μ.prod ν) :=
    ((hh.comp_fst ν).norm.const_mul C).mono' hm (ae_of_all _ fun p => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hHb p) (norm_nonneg _))
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  simp [integral_smul_const, hH0]

/-- The square of `(F(x) + H(x, z)) K(x)` on a product, with `H(x, ·)` centred, bounded by `C` and of second moment at
most `c` at every `x`: at most `E(FK)² + c E K²`. -/
theorem rawF_integral_sq_prod {F K : α → ℝ} {H : α × β → ℝ} {c C : ℝ}
    (hF : Measurable F) (hK : Measurable K) (hH : Measurable H) (hHb : ∀ p, |H p| ≤ C)
    (hH0 : ∀ x, ∫ z, H (x, z) ∂ν = 0) (hH2 : ∀ x, ∫ z, H (x, z) ^ 2 ∂ν ≤ c)
    (hFK2 : Integrable (fun x => (F x * K x) ^ 2) μ) (hFK : Integrable (fun x => F x * K x ^ 2) μ)
    (hK2 : Integrable (fun x => K x ^ 2) μ) :
    Integrable (fun p : α × β => ((F p.1 + H p) * K p.1) ^ 2) (μ.prod ν) ∧
      ∫ p, ((F p.1 + H p) * K p.1) ^ 2 ∂(μ.prod ν) ≤ (∫ x, (F x * K x) ^ 2 ∂μ) + c * ∫ x, K x ^ 2 ∂μ := by
  have hF1 : Measurable fun p : α × β => F p.1 := hF.comp measurable_fst
  have hK1 : Measurable fun p : α × β => K p.1 := hK.comp measurable_fst
  have hH2b : ∀ p, H p ^ 2 ≤ C ^ 2 := fun p => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hHb p) 2
  have i1 : Integrable (fun p : α × β => (F p.1 * K p.1) ^ 2) (μ.prod ν) := hFK2.comp_fst ν
  have i2 : Integrable (fun p : α × β => F p.1 * K p.1 ^ 2 * H p) (μ.prod ν) := by
    refine ((hFK.comp_fst ν).norm.const_mul C).mono' ((hF1.mul (hK1.pow_const 2)).mul hH).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [norm_mul, Real.norm_eq_abs (H p), mul_comm]
    exact mul_le_mul_of_nonneg_right (hHb p) (norm_nonneg _)
  have i3 : Integrable (fun p : α × β => K p.1 ^ 2 * H p ^ 2) (μ.prod ν) := by
    refine ((hK2.comp_fst ν).const_mul (C ^ 2)).mono' ((hK1.pow_const 2).mul (hH.pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), mul_comm]
    exact mul_le_mul_of_nonneg_right (hH2b p) (sq_nonneg _)
  have e : (fun p : α × β => ((F p.1 + H p) * K p.1) ^ 2) =
      fun p => (F p.1 * K p.1) ^ 2 + 2 * (F p.1 * K p.1 ^ 2 * H p) + K p.1 ^ 2 * H p ^ 2 := by
    funext p; ring
  have i12 : Integrable (fun p : α × β => (F p.1 * K p.1) ^ 2 + 2 * (F p.1 * K p.1 ^ 2 * H p)) (μ.prod ν) :=
    i1.add (i2.const_mul 2)
  refine ⟨by rw [e]; exact i12.add i3, ?_⟩
  have k2 : ∫ p, F p.1 * K p.1 ^ 2 * H p ∂(μ.prod ν) = 0 := by
    rw [integral_prod _ i2]
    simp [integral_const_mul, hH0]
  have k3 : ∫ p, K p.1 ^ 2 * H p ^ 2 ∂(μ.prod ν) ≤ c * ∫ x, K x ^ 2 ∂μ := by
    rw [integral_prod _ i3, ← integral_const_mul]
    refine integral_mono i3.integral_prod_left (hK2.const_mul c) fun x => ?_
    dsimp only
    rw [integral_const_mul, mul_comm c]
    exact mul_le_mul_of_nonneg_left (hH2 x) (sq_nonneg _)
  rw [e, integral_add i12 i3, integral_add i1 (i2.const_mul 2), integral_const_mul, k2,
    raw_integral_fst (fun x => (F x * K x) ^ 2)]
  linarith

/-- The moments of `a f(θ₁) + b g(θ₂)` under `Q ⊗ Q` for two centred functions bounded by `1` of second moment at
most `1/4`: centred, and `E (a f + b g)² ≤ (a² + b²)/4`. -/
theorem rawF_pair {Θ : Type} [MeasurableSpace Θ] (Q : Measure Θ) [IsProbabilityMeasure Q] {f g : Θ → ℝ} (a b : ℝ)
    (hf : Measurable f) (hg : Measurable g) (hf1 : ∀ θ, |f θ| ≤ 1) (hg1 : ∀ θ, |g θ| ≤ 1)
    (hf0 : ∫ θ, f θ ∂Q = 0) (hg0 : ∫ θ, g θ ∂Q = 0) (hf2 : ∫ θ, f θ ^ 2 ∂Q ≤ 1 / 4)
    (hg2 : ∫ θ, g θ ^ 2 ∂Q ≤ 1 / 4) :
    ∫ z : Θ × Θ, (a * f z.1 + b * g z.2) ∂(Q.prod Q) = 0 ∧
      ∫ z : Θ × Θ, (a * f z.1 + b * g z.2) ^ 2 ∂(Q.prod Q) ≤ (a ^ 2 + b ^ 2) / 4 := by
  have h0 : Integrable f Q := rawF_integrable_of_bound hf hf1
  have h1 : Integrable g Q := rawF_integrable_of_bound hg hg1
  have hz0 : Integrable (fun θ => f θ ^ 2) Q :=
    rawF_integrable_of_bound (hf.pow_const 2) (C := 1) fun θ => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hf1 θ)
  have hz1 : Integrable (fun θ => g θ ^ 2) Q :=
    rawF_integrable_of_bound (hg.pow_const 2) (C := 1) fun θ => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hg1 θ)
  have i1 : Integrable (fun z : Θ × Θ => a * f z.1) (Q.prod Q) := (h0.const_mul a).comp_fst Q
  have i2 : Integrable (fun z : Θ × Θ => b * g z.2) (Q.prod Q) := (h1.const_mul b).comp_snd Q
  have j1 : Integrable (fun z : Θ × Θ => a ^ 2 * f z.1 ^ 2) (Q.prod Q) := (hz0.const_mul (a ^ 2)).comp_fst Q
  have j2 : Integrable (fun z : Θ × Θ => b ^ 2 * g z.2 ^ 2) (Q.prod Q) := (hz1.const_mul (b ^ 2)).comp_snd Q
  have j3 : Integrable (fun z : Θ × Θ => 2 * a * b * (f z.1 * g z.2)) (Q.prod Q) :=
    (h0.mul_prod h1).const_mul (2 * a * b)
  have e : (fun z : Θ × Θ => (a * f z.1 + b * g z.2) ^ 2) =
      fun z => a ^ 2 * f z.1 ^ 2 + b ^ 2 * g z.2 ^ 2 + 2 * a * b * (f z.1 * g z.2) := by
    funext z; ring
  have hm : ∫ z : Θ × Θ, (a * f z.1 + b * g z.2) ∂(Q.prod Q) = 0 := by
    rw [integral_add i1 i2, raw_integral_fst (fun x => a * f x), raw_integral_snd (fun x => b * g x),
      integral_const_mul, integral_const_mul, hf0, hg0]
    ring
  have j12 : Integrable (fun z : Θ × Θ => a ^ 2 * f z.1 ^ 2 + b ^ 2 * g z.2 ^ 2) (Q.prod Q) := j1.add j2
  refine ⟨hm, ?_⟩
  have k1 : ∫ z : Θ × Θ, a ^ 2 * f z.1 ^ 2 ∂(Q.prod Q) = a ^ 2 * ∫ θ, f θ ^ 2 ∂Q := by
    rw [raw_integral_fst (fun x => a ^ 2 * f x ^ 2), integral_const_mul]
  have k2 : ∫ z : Θ × Θ, b ^ 2 * g z.2 ^ 2 ∂(Q.prod Q) = b ^ 2 * ∫ θ, g θ ^ 2 ∂Q := by
    rw [raw_integral_snd (fun x => b ^ 2 * g x ^ 2), integral_const_mul]
  have k3 : ∫ z : Θ × Θ, 2 * a * b * (f z.1 * g z.2) ∂(Q.prod Q) = 0 := by
    rw [integral_const_mul, integral_prod_mul (μ := Q) (ν := Q) f g, hf0, hg0]
    ring
  rw [e, integral_add j12 j3, integral_add j1 j2, k1, k2, k3]
  have ha : 0 ≤ a ^ 2 := sq_nonneg a
  have hb : 0 ≤ b ^ 2 := sq_nonneg b
  nlinarith [mul_le_mul_of_nonneg_left hf2 ha, mul_le_mul_of_nonneg_left hg2 hb]

end ProdDep

/-! ## The observations of a read against a random oracle -/

section Obs

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The observation of the play `y + W/2` against `O`: `O.ev θ₊ (y + W/2)`. -/
noncomputable def obsPF (O : ROracle E) (y : E) (ξ : E × O.Θ × O.Θ) : ℝ := O.ev ξ.2.1 (y + (1 / 2 : ℝ) • ξ.1)

/-- The observation of the play `y - W/2` against `O`: `O.ev θ₋ (y - W/2)`. -/
noncomputable def obsMF (O : ROracle E) (y : E) (ξ : E × O.Θ × O.Θ) : ℝ := O.ev ξ.2.2 (y - (1 / 2 : ℝ) • ξ.1)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem psReadF_eq (P : PSParams) (O : ROracle E) (fref : ℝ) (s w : E) (ξ : E × O.Θ × O.Θ) :
    psReadF P O fref s w ξ = psReadObs P fref s w ξ.1 (obsPF O (P.R • w) ξ) (obsMF O (P.R • w) ξ) := rfl

theorem measurable_obsPF (O : ROracle E) (y : E) : Measurable (obsPF O y) :=
  O.measurable_ev.comp ((measurable_fst.comp measurable_snd).prodMk
    (measurable_const.add (measurable_fst.const_smul _)))

theorem measurable_obsMF (O : ROracle E) (y : E) : Measurable (obsMF O y) :=
  O.measurable_ev.comp ((measurable_snd.comp measurable_snd).prodMk
    (measurable_const.sub (measurable_fst.const_smul _)))

end Obs

/-! ## The raw reads -/

section Read

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {O : ROracle E} {φ : E → ℝ} {i : PSIn E F}

/-- The two centred observations at the direction `W`, weighted by `a` and `b`, as a function of `(W, θ₊, θ₋)`. -/
noncomputable def pairNz (O : ROracle E) (φ : E → ℝ) (y : E) (a b : ℝ) (p : E × O.Θ × O.Θ) : ℝ :=
  a * (O.ev p.2.1 (y + (1 / 2 : ℝ) • p.1) - φ (y + (1 / 2 : ℝ) • p.1)) +
    b * (O.ev p.2.2 (y - (1 / 2 : ℝ) • p.1) - φ (y - (1 / 2 : ℝ) • p.1))

theorem measurable_pairNz (hφ : Continuous φ) (y : E) (a b : ℝ) : Measurable (pairNz O φ y a b) := by
  have h1 : Measurable fun p : E × O.Θ × O.Θ => O.ev p.2.1 (y + (1 / 2 : ℝ) • p.1) :=
    O.measurable_ev.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_const.add (measurable_fst.const_smul _)))
  have h2 : Measurable fun p : E × O.Θ × O.Θ => O.ev p.2.2 (y - (1 / 2 : ℝ) • p.1) :=
    O.measurable_ev.comp ((measurable_snd.comp measurable_snd).prodMk
      (measurable_const.sub (measurable_fst.const_smul _)))
  have h3 : Measurable fun p : E × O.Θ × O.Θ => φ (y + (1 / 2 : ℝ) • p.1) :=
    hφ.measurable.comp (measurable_const.add (measurable_fst.const_smul _))
  have h4 : Measurable fun p : E × O.Θ × O.Θ => φ (y - (1 / 2 : ℝ) • p.1) :=
    hφ.measurable.comp (measurable_const.sub (measurable_fst.const_smul _))
  unfold pairNz
  exact ((h1.sub h3).const_mul a).add ((h2.sub h4).const_mul b)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem abs_pairNz_le (hO : PSOracleF O φ i) (y : E) (a b : ℝ) (p : E × O.Θ × O.Θ) :
    |pairNz O φ y a b p| ≤ |a| + |b| := by
  unfold pairNz
  have h1 := hO.abs_ev_sub_le p.2.1 (y + (1 / 2 : ℝ) • p.1)
  have h2 := hO.abs_ev_sub_le p.2.2 (y - (1 / 2 : ℝ) • p.1)
  calc _ ≤ |a * (O.ev p.2.1 (y + (1 / 2 : ℝ) • p.1) - φ (y + (1 / 2 : ℝ) • p.1))| +
        |b * (O.ev p.2.2 (y - (1 / 2 : ℝ) • p.1) - φ (y - (1 / 2 : ℝ) • p.1))| := abs_add_le _ _
    _ ≤ |a| * 1 + |b| * 1 := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    _ = |a| + |b| := by ring

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- At a fixed direction, the pair noise is centred and of second moment at most `(a² + b²)/4`. -/
theorem pairNz_moments (hO : PSOracleF O φ i) (y : E) (a b : ℝ) (W : E) :
    ∫ z, pairNz O φ y a b (W, z) ∂(O.P.prod O.P) = 0 ∧
      ∫ z, pairNz O φ y a b (W, z) ^ 2 ∂(O.P.prod O.P) ≤ (a ^ 2 + b ^ 2) / 4 := by
  have hm1 : Measurable fun θ : O.Θ => O.ev θ (y + (1 / 2 : ℝ) • W) - φ (y + (1 / 2 : ℝ) • W) :=
    (O.measurable_ev.comp (measurable_id.prodMk measurable_const)).sub_const _
  have hm2 : Measurable fun θ : O.Θ => O.ev θ (y - (1 / 2 : ℝ) • W) - φ (y - (1 / 2 : ℝ) • W) :=
    (O.measurable_ev.comp (measurable_id.prodMk measurable_const)).sub_const _
  exact rawF_pair O.P a b hm1 hm2 (fun θ => hO.abs_ev_sub_le θ _) (fun θ => hO.abs_ev_sub_le θ _)
    (hO.integral_ev_sub _) (hO.integral_ev_sub _) (hO.integral_ev_sub_sq_le _) (hO.integral_ev_sub_sq_le _)

/-- **Lemma "Reads of random losses" (a), (b), the value**: the mean read `½(Y₊ + Y₋)` is integrable, of mean `F_{1/2}(y)` and of second
moment about it at most `L²/4 + 1/8`. -/
theorem rawValueF (hO : PSOracleF O φ i) {L : ℝ} (y : E) (hL : 0 ≤ L)
    (hφ : ∀ x x', |φ x - φ x'| ≤ L * ‖x - x'‖) :
    Integrable (fun ξ => (obsPF O y ξ + obsMF O y ξ) / 2) (psStepLawF O) ∧
    ∫ ξ, (obsPF O y ξ + obsMF O y ξ) / 2 ∂(psStepLawF O) = smoothed φ (1 / 2) y ∧
    Integrable (fun ξ => ((obsPF O y ξ + obsMF O y ξ) / 2 - smoothed φ (1 / 2) y) ^ 2) (psStepLawF O) ∧
    ∫ ξ, ((obsPF O y ξ + obsMF O y ξ) / 2 - smoothed φ (1 / 2) y) ^ 2 ∂(psStepLawF O) ≤ L ^ 2 / 4 + 1 / 8 := by
  have hφc : Continuous φ := continuous_of_lip hφ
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
  have hGc : Continuous G := continuous_of_lip hGl
  have hGi : Integrable G (stdGaussian E) := hgi.sub (integrable_const sm)
  have hG2 : Integrable (fun x => G x ^ 2) (stdGaussian E) := raw_integrable_lip_pow (j := 2) hL2 hGl
  have hvar : ∫ x, G x ^ 2 ∂stdGaussian E ≤ (L / 2) ^ 2 := by
    have h := raw_integral_sq_le_of_lip hL2 hgl
    rw [hgm] at h
    exact h
  set H : E × O.Θ × O.Θ → ℝ := pairNz O φ y (1 / 2) (1 / 2) with hH
  have hHm : Measurable H := measurable_pairNz hφc y _ _
  have hHb : ∀ p, |H p| ≤ 1 := fun p => (abs_pairNz_le hO y _ _ p).trans (by norm_num)
  have hpair := pairNz_moments hO y (1 / 2) (1 / 2)
  have e1 : (fun ξ : E × O.Θ × O.Θ => (obsPF O y ξ + obsMF O y ξ) / 2) = fun ξ => g ξ.1 + H ξ := by
    funext ξ; simp only [obsPF, obsMF, hg, hH, pairNz]; ring
  have e2 : (fun ξ : E × O.Θ × O.Θ => ((obsPF O y ξ + obsMF O y ξ) / 2 - sm) ^ 2) =
      fun ξ => ((G ξ.1 + H ξ) * (fun _ : E => (1 : ℝ)) ξ.1) ^ 2 := by
    funext ξ; simp only [obsPF, obsMF, hG, hg, hH, pairNz]; ring
  obtain ⟨hS, hSm⟩ := rawF_integral_add_prod (μ := stdGaussian E) (ν := O.P.prod O.P) hgi hHm hHb
    (fun x => (hpair x).1)
  obtain ⟨hQ, hQm⟩ := rawF_integral_sq_prod (μ := stdGaussian E) (ν := O.P.prod O.P) (F := G)
    (K := fun _ => (1 : ℝ)) (H := H) (c := 1 / 8) (C := 1) hGc.measurable measurable_const hHm hHb
    (fun x => (hpair x).1) (fun x => (hpair x).2.trans (by norm_num)) (by simpa using hG2) (by simpa using hGi)
    (integrable_const _)
  unfold psStepLawF
  refine ⟨by rw [e1]; exact hS, by rw [e1, hSm, hgm], by rw [e2]; exact hQ, ?_⟩
  rw [e2]
  refine hQm.trans ?_
  simp only [mul_one, one_pow, integral_const, probReal_univ, one_smul]
  nlinarith [hvar]

/-- **Lemma "Reads of random losses" (a), (b), the gradient**: `(Y₊ - Y₋) W` is integrable, of mean `steinGrad φ (1/2) y`, and along every
`u`, `E[((Y₊ - Y₋) ⟪W, u⟫)²] ≤ (3 e L² + 1/2) |u|²`. -/
theorem rawGradF (hO : PSOracleF O φ i) {L : ℝ} (y : E) (hL : 0 ≤ L)
    (hφ : ∀ x x', |φ x - φ x'| ≤ L * ‖x - x'‖) :
    Integrable (fun ξ => (obsPF O y ξ - obsMF O y ξ) • ξ.1) (psStepLawF O) ∧
    ∫ ξ, (obsPF O y ξ - obsMF O y ξ) • ξ.1 ∂(psStepLawF O) = steinGrad φ (1 / 2) y ∧
    ∀ u : E, Integrable (fun ξ => ((obsPF O y ξ - obsMF O y ξ) * ⟪ξ.1, u⟫) ^ 2) (psStepLawF O) ∧
      ∫ ξ, ((obsPF O y ξ - obsMF O y ξ) * ⟪ξ.1, u⟫) ^ 2 ∂(psStepLawF O) ≤
        (3 * Real.exp 1 * L ^ 2 + 1 / 2) * ‖u‖ ^ 2 := by
  have hφc : Continuous φ := continuous_of_lip hφ
  set D : E → ℝ := fun x => φ (y + (1 / 2 : ℝ) • x) - φ (y - (1 / 2 : ℝ) • x) with hD
  have hDl : ∀ x x', |D x - D x'| ≤ L * ‖x - x'‖ := raw_lip_diff hφ y
  have hDc : Continuous D := continuous_of_lip hDl
  have hD0 : ∫ x, D x ∂stdGaussian E = 0 := integral_antithetic_eq_zero φ (1 / 2) y
  have ha := integrable_comp_affine_smul hL hφ y (1 / 2)
  have hb : Integrable (fun w => φ (y - (1 / 2 : ℝ) • w) • w) (stdGaussian E) := by
    simpa only [neg_smul, ← sub_eq_add_neg] using integrable_comp_affine_smul hL hφ y (-(1 / 2 : ℝ))
  have hid : Integrable (fun w : E => w) (stdGaussian E) := IsGaussian.integrable_id
  have hab : Integrable (fun w => φ (y + (1 / 2 : ℝ) • w) • w - φ (y - (1 / 2 : ℝ) • w) • w)
      (stdGaussian E) := ha.sub hb
  set ρ : Measure (O.Θ × O.Θ) := O.P.prod O.P with hρ
  set H : E × O.Θ × O.Θ → ℝ := pairNz O φ y 1 (-1) with hH
  have hHm : Measurable H := measurable_pairNz hφc y _ _
  have hHb : ∀ p, |H p| ≤ 2 := fun p => (abs_pairNz_le hO y _ _ p).trans (by norm_num)
  have hpair := pairNz_moments hO y 1 (-1)
  unfold psStepLawF
  have e1 : (fun ξ : E × O.Θ × O.Θ => (obsPF O y ξ - obsMF O y ξ) • ξ.1) =
      fun ξ => (φ (y + (1 / 2 : ℝ) • ξ.1) • ξ.1 - φ (y - (1 / 2 : ℝ) • ξ.1) • ξ.1) + H ξ • ξ.1 := by
    funext ξ
    simp only [obsPF, obsMF, hH, pairNz]
    module
  have hA : Integrable (fun ξ : E × O.Θ × O.Θ => φ (y + (1 / 2 : ℝ) • ξ.1) • ξ.1 - φ (y - (1 / 2 : ℝ) • ξ.1) • ξ.1)
      ((stdGaussian E).prod ρ) := hab.comp_fst ρ
  obtain ⟨hB, hBi⟩ := rawF_integral_smul_prod (μ := stdGaussian E) (ν := ρ) (h := fun w : E => w) hHm hHb
    (fun x => (hpair x).1) hid
  have hAi : ∫ ξ : E × O.Θ × O.Θ, (φ (y + (1 / 2 : ℝ) • ξ.1) • ξ.1 - φ (y - (1 / 2 : ℝ) • ξ.1) • ξ.1)
      ∂((stdGaussian E).prod ρ) = steinGrad φ (1 / 2) y := by
    rw [raw_integral_fst (μ := stdGaussian E) (ν := ρ)
      (fun w : E => φ (y + (1 / 2 : ℝ) • w) • w - φ (y - (1 / 2 : ℝ) • w) • w), integral_sub ha hb,
      integral_comp_sub_smul, sub_neg_eq_add, ← two_smul ℝ]
    unfold steinGrad
    norm_num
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
  have e2 : (fun ξ : E × O.Θ × O.Θ => ((obsPF O y ξ - obsMF O y ξ) * ⟪ξ.1, u⟫) ^ 2) =
      fun ξ => ((D ξ.1 + H ξ) * (fun x : E => ⟪x, u⟫) ξ.1) ^ 2 := by
    funext ξ
    simp only [obsPF, obsMF, hD, hH, pairNz]
    ring
  obtain ⟨hQ, hQm⟩ := rawF_integral_sq_prod (μ := stdGaussian E) (ν := ρ) (F := D) (K := fun x => ⟪x, u⟫)
    (H := H) (c := 1 / 2) (C := 2) hDc.measurable (by fun_prop) hHm hHb (fun x => (hpair x).1)
    (fun x => (hpair x).2.trans (by norm_num)) hDK2 hDK hK2
  refine ⟨by rw [e2]; exact hQ, ?_⟩
  have h1 : ∫ x, (D x * ⟪x, u⟫) ^ 2 ∂stdGaussian E ≤ 3 * Real.exp 1 * L ^ 2 * ‖u‖ ^ 2 := by
    have h := raw_integral_sq_mul_inner_sq_le hL hDl hD0 u
    calc ∫ x, (D x * ⟪x, u⟫) ^ 2 ∂stdGaussian E = ∫ x, D x ^ 2 * ⟪u, x⟫ ^ 2 ∂stdGaussian E :=
          integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [mul_pow, real_inner_comm])
      _ ≤ _ := h
  have h2 : ∫ x, ⟪x, u⟫ ^ 2 ∂stdGaussian E = ‖u‖ ^ 2 := by
    simpa [real_inner_comm] using raw_integral_inner_sq_std u
  rw [e2]
  refine hQm.trans ?_
  rw [h2]
  nlinarith [h1]

end Read

end ReadAux

end BcoDim.Persp
