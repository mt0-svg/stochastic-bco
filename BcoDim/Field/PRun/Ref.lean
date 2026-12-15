/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.PRun.Spec.Ref
public import BcoDim.PRun.Ref
public import BcoDim.Lib.Bandit.Field.PairRead
public import BcoDim.Lib.Bandit.Field.Moments
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Moments.Variance

/-!
# Lemma "Reference value" against a random oracle

The field port of BcoDim/PRun/Ref.lean: the three Props of `BcoDim.Field.PRun.Spec.Ref`, proved. The schedule is the
reference schedule `refTest J N` of Gaussian pairs read at `W/2` and `W'/2` in the frame `fr (ix p)`; the reads of a
pair observe the oracle `O`, the parameters `(θa, θb)` of the pair having the law `O.P ⊗ O.P`.

* `ref_devF`: the deviation, the template `ref_olawF_dev_le`: off `e^{-J/8}` the statistic is within
  `2 (v/N)^{1/2}` of `F_{1/2}(0)`.
* `ref_billF`: the mean bill, the template `ref_bill_leF`, with `ecostF_pairRead` for `ecostN_pairRead`.

The rewritten step is the moment step `ref_avgF_momentsF`. The pair average is
`avgFF O x u = (F(W) + F(W'))/2 + (B_a + B_b)/2` with `F(w) = φ(x (w/2))` and the centred observations
`B_a = O.ev θa (x (W/2)) - φ (x (W/2))`, `B_b` likewise. The centred parts have mean zero given the seed
(`ROracle.integral_noise_P`), second moment at most one given the seed (proxy `1`), and independent parameters make
`B_a B_b` centred; the seeds `W, W'` are Gaussian. So the mean is `F_{1/2}(0)`, and the variance is at most
`2 (L/2)² + 2 · (1/2) = 1 + L²/2` by `(p + q)² ≤ 2p² + 2q²`, the Gaussian variance bound of the two halves
(`ref_integral_sq_le_of_lip`), and the centred part's second moment `≤ 1/2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count BcoDim.Origin BcoDim.Stage

namespace BcoDim.PRun.RefAuxF

set_option linter.unusedSectionVars false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## Products with a probability factor -/

theorem integral_fst_prob {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν] (G : α → ℝ) :
    ∫ z, G z.1 ∂(μ.prod ν) = ∫ w, G w ∂μ := by
  rw [integral_fun_fst G]; simp

theorem integral_snd_prob {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν] (G : β → ℝ) :
    ∫ z, G z.2 ∂(μ.prod ν) = ∫ w, G w ∂ν := by
  rw [integral_fun_snd G]; simp

/-- Fubini for a square: if for every first variable the square of `h` is integrable in the second variable with
integral at most `C`, then the square of `h` is integrable on the product, with integral at most `C`. -/
theorem integrable_sq_prod_le {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ₁ : Measure α)
    [IsProbabilityMeasure μ₁] (μ₂ : Measure β) [IsProbabilityMeasure μ₂] {h : α × β → ℝ} (hh : Measurable h)
    {C : ℝ} (hint : ∀ a, Integrable (fun b => h (a, b) ^ 2) μ₂) (hC : ∀ a, ∫ b, h (a, b) ^ 2 ∂μ₂ ≤ C) :
    Integrable (fun p => h p ^ 2) (μ₁.prod μ₂) ∧ ∫ p, h p ^ 2 ∂(μ₁.prod μ₂) ≤ C := by
  have hsq : Measurable fun p => h p ^ 2 := hh.pow_const 2
  have hI : Integrable (fun p => h p ^ 2) (μ₁.prod μ₂) := by
    rw [integrable_prod_iff hsq.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall hint, ?_⟩
    refine Integrable.mono' (integrable_const C) hsq.aestronglyMeasurable.norm.integral_prod_right' ?_
    refine Filter.Eventually.of_forall fun a => ?_
    have hn : ∀ b, ‖h (a, b) ^ 2‖ = h (a, b) ^ 2 := fun b => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun b => norm_nonneg _)]
    simp only [hn]
    exact hC a
  refine ⟨hI, ?_⟩
  rw [integral_prod _ hI]
  calc ∫ a, ∫ b, h (a, b) ^ 2 ∂μ₂ ∂μ₁ ≤ ∫ _a, C ∂μ₁ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun a => integral_nonneg fun b => sq_nonneg _)
          (integrable_const C) (Filter.Eventually.of_forall hC)
    _ = C := by simp

/-- A function whose square is bounded by an integrable function has integrable square. -/
theorem integrable_sq_of_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ} (hf : Measurable f)
    (hg : Integrable g μ) (h : ∀ ω, f ω ^ 2 ≤ g ω) : Integrable (fun ω => f ω ^ 2) μ :=
  hg.mono' (hf.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact h ω)

section Field

variable {X : Type} [MeasurableSpace X]

/-- The loss of a pair's play at the half of its seed: `φ (x (w/2))`, the mean of the observation there. -/
noncomputable def halfF (φ : X → ℝ) (x : E → X) (w : E) : ℝ := φ (x ((1 / 2 : ℝ) • w))

/-- The centred observation of the oracle at the point `y`, read at the parameter `t`. -/
noncomputable def cnoise (O : ROracle X) (φ : X → ℝ) (y : X) (t : O.Θ) : ℝ := O.ev t y - φ y

/-- The centred observation of the first play of a pair `((W, W'), (θa, θb))`: `O.ev θa (x (W/2)) - φ (x (W/2))`. -/
noncomputable def noiseA (O : ROracle X) (φ : X → ℝ) (x : E → X) (u : (E × E) × (O.Θ × O.Θ)) : ℝ :=
  cnoise O φ (x ((1 / 2 : ℝ) • u.1.1)) u.2.1

/-- The centred observation of the second play of a pair: `O.ev θb (x (W'/2)) - φ (x (W'/2))`. -/
noncomputable def noiseB (O : ROracle X) (φ : X → ℝ) (x : E → X) (u : (E × E) × (O.Θ × O.Θ)) : ℝ :=
  cnoise O φ (x ((1 / 2 : ℝ) • u.1.2)) u.2.2

/-- The field pair average: the average of the observations of the two plays of the pair `((W, W'), (θa, θb))`,
`O.ev θa (x (W/2))` and `O.ev θb (x (W'/2))`. -/
noncomputable def avgFF (O : ROracle X) (x : E → X) (u : (E × E) × (O.Θ × O.Θ)) : ℝ :=
  (O.ev u.2.1 (x ((1 / 2 : ℝ) • u.1.1)) + O.ev u.2.2 (x ((1 / 2 : ℝ) • u.1.2))) / 2

theorem avgFF_eq (O : ROracle X) (φ : X → ℝ) (x : E → X) (u : (E × E) × (O.Θ × O.Θ)) :
    avgFF O x u = (halfF φ x u.1.1 + halfF φ x u.1.2) / 2 + (noiseA O φ x u + noiseB O φ x u) / 2 := by
  unfold avgFF noiseA noiseB cnoise halfF
  ring

theorem measurable_avgFF (O : ROracle X) {x : E → X} (hx : Measurable x) : Measurable (avgFF O x) := by
  have h1 : Measurable fun u : (E × E) × (O.Θ × O.Θ) => O.ev u.2.1 (x ((1 / 2 : ℝ) • u.1.1)) :=
    O.measurable_ev.comp ((measurable_fst.comp measurable_snd).prodMk
      (hx.comp ((measurable_fst.comp measurable_fst).const_smul (1 / 2 : ℝ))))
  have h2 : Measurable fun u : (E × E) × (O.Θ × O.Θ) => O.ev u.2.2 (x ((1 / 2 : ℝ) • u.1.2)) :=
    O.measurable_ev.comp ((measurable_snd.comp measurable_snd).prodMk
      (hx.comp ((measurable_snd.comp measurable_fst).const_smul (1 / 2 : ℝ))))
  exact (h1.add h2).div_const 2

theorem measurable_halfF {φ : X → ℝ} {x : E → X} {L : ℝ}
    (hF : ∀ w w' : E, |halfF φ x w - halfF φ x w'| ≤ L * ‖w - w'‖) : Measurable (halfF φ x) :=
  (continuous_of_lip hF).measurable

theorem measurable_noiseA (O : ROracle X) {φ : X → ℝ} {x : E → X} (hx : Measurable x)
    (hF : Measurable (halfF φ x)) : Measurable (noiseA O φ x) := by
  have h1 : Measurable fun u : (E × E) × (O.Θ × O.Θ) => O.ev u.2.1 (x ((1 / 2 : ℝ) • u.1.1)) :=
    O.measurable_ev.comp ((measurable_fst.comp measurable_snd).prodMk
      (hx.comp ((measurable_fst.comp measurable_fst).const_smul (1 / 2 : ℝ))))
  have h2 : Measurable fun u : (E × E) × (O.Θ × O.Θ) => φ (x ((1 / 2 : ℝ) • u.1.1)) :=
    hF.comp (measurable_fst.comp measurable_fst)
  exact h1.sub h2

theorem measurable_noiseB (O : ROracle X) {φ : X → ℝ} {x : E → X} (hx : Measurable x)
    (hF : Measurable (halfF φ x)) : Measurable (noiseB O φ x) := by
  have h1 : Measurable fun u : (E × E) × (O.Θ × O.Θ) => O.ev u.2.2 (x ((1 / 2 : ℝ) • u.1.2)) :=
    O.measurable_ev.comp ((measurable_snd.comp measurable_snd).prodMk
      (hx.comp ((measurable_snd.comp measurable_fst).const_smul (1 / 2 : ℝ))))
  have h2 : Measurable fun u : (E × E) × (O.Θ × O.Θ) => φ (x ((1 / 2 : ℝ) • u.1.2)) :=
    hF.comp (measurable_snd.comp measurable_fst)
  exact h1.sub h2

/-! ### The centred observation at one point -/

theorem integrable_cnoise_sq {O : ROracle X} {φ : X → ℝ} (hO : O.Centred φ 1) (y : X) :
    Integrable (fun t => cnoise O φ y t ^ 2) O.P :=
  ((hO.subG y).memLp 2).integrable_sq

theorem integral_cnoise_zero {O : ROracle X} {φ : X → ℝ} (hO : O.Centred φ 1) (y : X) :
    ∫ t, cnoise O φ y t ∂O.P = 0 :=
  ROracle.integral_noise_P hO y

theorem integral_cnoise_sq_le {O : ROracle X} {φ : X → ℝ} (hO : O.Centred φ 1) (y : X) :
    ∫ t, cnoise O φ y t ^ 2 ∂O.P ≤ 1 := by
  have h := subG_integral_sq_le (hO.subG y)
  unfold cnoise
  simpa using h

/-! ### The noises of a pair -/

/-- The first centred observation of a pair: its second moment is at most one, under the pair law. -/
theorem noiseA_sq {O : ROracle X} {φ : X → ℝ} (hO : O.Centred φ 1) {x : E → X} (hx : Measurable x)
    (hF : Measurable (halfF φ x)) :
    Integrable (fun u => noiseA O φ x u ^ 2) (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) ∧
      ∫ u, noiseA O φ x u ^ 2 ∂(((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) ≤ 1 := by
  refine integrable_sq_prod_le ((stdGaussian E).prod (stdGaussian E)) (O.P.prod O.P)
    (measurable_noiseA O hx hF) ?_ ?_
  · intro a
    exact (integrable_cnoise_sq hO (x ((1 / 2 : ℝ) • a.1))).comp_fst O.P
  · intro a
    calc ∫ b, noiseA O φ x (a, b) ^ 2 ∂(O.P.prod O.P)
        = ∫ t, cnoise O φ (x ((1 / 2 : ℝ) • a.1)) t ^ 2 ∂O.P :=
          integral_fst_prob O.P O.P (fun t => cnoise O φ (x ((1 / 2 : ℝ) • a.1)) t ^ 2)
      _ ≤ 1 := integral_cnoise_sq_le hO _

/-- The second centred observation of a pair: its second moment is at most one, under the pair law. -/
theorem noiseB_sq {O : ROracle X} {φ : X → ℝ} (hO : O.Centred φ 1) {x : E → X} (hx : Measurable x)
    (hF : Measurable (halfF φ x)) :
    Integrable (fun u => noiseB O φ x u ^ 2) (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) ∧
      ∫ u, noiseB O φ x u ^ 2 ∂(((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) ≤ 1 := by
  refine integrable_sq_prod_le ((stdGaussian E).prod (stdGaussian E)) (O.P.prod O.P)
    (measurable_noiseB O hx hF) ?_ ?_
  · intro a
    exact (integrable_cnoise_sq hO (x ((1 / 2 : ℝ) • a.2))).comp_snd O.P
  · intro a
    calc ∫ b, noiseB O φ x (a, b) ^ 2 ∂(O.P.prod O.P)
        = ∫ t, cnoise O φ (x ((1 / 2 : ℝ) • a.2)) t ^ 2 ∂O.P :=
          integral_snd_prob O.P O.P (fun t => cnoise O φ (x ((1 / 2 : ℝ) • a.2)) t ^ 2)
      _ ≤ 1 := integral_cnoise_sq_le hO _

/-- The first centred observation of a pair has mean zero under the pair law. -/
theorem integral_noiseA_zero {O : ROracle X} {φ : X → ℝ} (hO : O.Centred φ 1) {x : E → X} (hx : Measurable x)
    (hF : Measurable (halfF φ x)) :
    ∫ u, noiseA O φ x u ∂(((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) = 0 := by
  have hm : MemLp (noiseA O φ x) 2 (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) :=
    (memLp_two_iff_integrable_sq (measurable_noiseA O hx hF).aestronglyMeasurable).2 (noiseA_sq hO hx hF).1
  have hint := hm.integrable (by norm_num)
  have hin : ∀ a : E × E, ∫ b, noiseA O φ x (a, b) ∂(O.P.prod O.P) = 0 := fun a => by
    calc ∫ b, noiseA O φ x (a, b) ∂(O.P.prod O.P)
        = ∫ t, cnoise O φ (x ((1 / 2 : ℝ) • a.1)) t ∂O.P :=
          integral_fst_prob O.P O.P (fun t => cnoise O φ (x ((1 / 2 : ℝ) • a.1)) t)
      _ = 0 := integral_cnoise_zero hO _
  rw [integral_prod _ hint]
  simp only [hin, integral_zero]

/-- The second centred observation of a pair has mean zero under the pair law. -/
theorem integral_noiseB_zero {O : ROracle X} {φ : X → ℝ} (hO : O.Centred φ 1) {x : E → X} (hx : Measurable x)
    (hF : Measurable (halfF φ x)) :
    ∫ u, noiseB O φ x u ∂(((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) = 0 := by
  have hm : MemLp (noiseB O φ x) 2 (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) :=
    (memLp_two_iff_integrable_sq (measurable_noiseB O hx hF).aestronglyMeasurable).2 (noiseB_sq hO hx hF).1
  have hint := hm.integrable (by norm_num)
  have hin : ∀ a : E × E, ∫ b, noiseB O φ x (a, b) ∂(O.P.prod O.P) = 0 := fun a => by
    calc ∫ b, noiseB O φ x (a, b) ∂(O.P.prod O.P)
        = ∫ t, cnoise O φ (x ((1 / 2 : ℝ) • a.2)) t ∂O.P :=
          integral_snd_prob O.P O.P (fun t => cnoise O φ (x ((1 / 2 : ℝ) • a.2)) t)
      _ = 0 := integral_cnoise_zero hO _
  rw [integral_prod _ hint]
  simp only [hin, integral_zero]

/-- The two centred observations of a pair are uncorrelated: the mean of their product is zero, the parameters of the
two plays being independent. -/
theorem integral_noiseAB_zero {O : ROracle X} {φ : X → ℝ} (hO : O.Centred φ 1) {x : E → X} (hx : Measurable x)
    (hF : Measurable (halfF φ x)) :
    ∫ u, noiseA O φ x u * noiseB O φ x u ∂(((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) = 0 := by
  have hA : MemLp (noiseA O φ x) 2 (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) :=
    (memLp_two_iff_integrable_sq (measurable_noiseA O hx hF).aestronglyMeasurable).2 (noiseA_sq hO hx hF).1
  have hB : MemLp (noiseB O φ x) 2 (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) :=
    (memLp_two_iff_integrable_sq (measurable_noiseB O hx hF).aestronglyMeasurable).2 (noiseB_sq hO hx hF).1
  have hint : Integrable (fun u => noiseA O φ x u * noiseB O φ x u)
      (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) := hA.integrable_mul hB
  rw [integral_prod _ hint]
  have hin : ∀ a : E × E, ∫ b, noiseA O φ x (a, b) * noiseB O φ x (a, b) ∂(O.P.prod O.P) = 0 := fun a => by
    calc ∫ b, noiseA O φ x (a, b) * noiseB O φ x (a, b) ∂(O.P.prod O.P)
        = ∫ b, cnoise O φ (x ((1 / 2 : ℝ) • a.1)) b.1 * cnoise O φ (x ((1 / 2 : ℝ) • a.2)) b.2
            ∂(O.P.prod O.P) := rfl
      _ = (∫ t, cnoise O φ (x ((1 / 2 : ℝ) • a.1)) t ∂O.P) *
            ∫ t, cnoise O φ (x ((1 / 2 : ℝ) • a.2)) t ∂O.P :=
          integral_prod_mul (cnoise O φ (x ((1 / 2 : ℝ) • a.1))) (cnoise O φ (x ((1 / 2 : ℝ) • a.2)))
      _ = 0 := by rw [integral_cnoise_zero hO, zero_mul]
  simp only [hin, integral_zero]

/-- The centred part of the average, `(B_a + B_b)/2`, has second moment at most `1/2`. -/
theorem integral_centred_sq_le {O : ROracle X} {φ : X → ℝ} (hO : O.Centred φ 1) {x : E → X} (hx : Measurable x)
    (hF : Measurable (halfF φ x)) :
    Integrable (fun u => ((noiseA O φ x u + noiseB O φ x u) / 2) ^ 2)
        (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) ∧
      ∫ u, ((noiseA O φ x u + noiseB O φ x u) / 2) ^ 2
          ∂(((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) ≤ 1 / 2 := by
  obtain ⟨hA2, hA2le⟩ := noiseA_sq hO hx hF
  obtain ⟨hB2, hB2le⟩ := noiseB_sq hO hx hF
  have hm : MemLp (noiseA O φ x) 2 (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) :=
    (memLp_two_iff_integrable_sq (measurable_noiseA O hx hF).aestronglyMeasurable).2 hA2
  have hn : MemLp (noiseB O φ x) 2 (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) :=
    (memLp_two_iff_integrable_sq (measurable_noiseB O hx hF).aestronglyMeasurable).2 hB2
  have hAB : Integrable (fun u => noiseA O φ x u * noiseB O φ x u)
      (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) := hm.integrable_mul hn
  have hAB0 := integral_noiseAB_zero hO hx hF
  have hmeas : Measurable fun u => (noiseA O φ x u + noiseB O φ x u) / 2 :=
    ((measurable_noiseA O hx hF).add (measurable_noiseB O hx hF)).div_const 2
  have hbd : Integrable (fun u => (noiseA O φ x u ^ 2 + noiseB O φ x u ^ 2) / 2)
      (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) := (hA2.add hB2).div_const 2
  have hSq : Integrable (fun u => ((noiseA O φ x u + noiseB O φ x u) / 2) ^ 2)
      (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) :=
    integrable_sq_of_le (f := fun u => (noiseA O φ x u + noiseB O φ x u) / 2)
      (g := fun u => (noiseA O φ x u ^ 2 + noiseB O φ x u ^ 2) / 2) hmeas hbd
      (fun u => by nlinarith [sq_nonneg (noiseA O φ x u - noiseB O φ x u)])
  refine ⟨hSq, ?_⟩
  have e : ∀ u, ((noiseA O φ x u + noiseB O φ x u) / 2) ^ 2 =
      (noiseA O φ x u ^ 2 + noiseB O φ x u ^ 2) / 4 + (noiseA O φ x u * noiseB O φ x u) / 2 :=
    fun u => by ring
  have h1 : Integrable (fun u => (noiseA O φ x u ^ 2 + noiseB O φ x u ^ 2) / 4)
      (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) := (hA2.add hB2).div_const 4
  have h2 : Integrable (fun u => noiseA O φ x u * noiseB O φ x u / 2)
      (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) := hAB.div_const 2
  simp only [e]
  rw [integral_add h1 h2, integral_div, integral_div, integral_add hA2 hB2]
  linarith

/-! ### Seeds of the pair law -/

/-- A function of the first direction of a pair, integrable under the Gaussian law, is integrable under the pair law. -/
theorem integrable_fst_lift {G : E → ℝ} (hG : Integrable G (stdGaussian E)) {Ω : Type} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] :
    Integrable (fun u : (E × E) × Ω => G u.1.1) (((stdGaussian E).prod (stdGaussian E)).prod ν) :=
  (hG.comp_fst (stdGaussian E)).comp_fst ν

/-- A function of the second direction of a pair, integrable under the Gaussian law, is integrable under the pair law. -/
theorem integrable_snd_lift {G : E → ℝ} (hG : Integrable G (stdGaussian E)) {Ω : Type} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] :
    Integrable (fun u : (E × E) × Ω => G u.1.2) (((stdGaussian E).prod (stdGaussian E)).prod ν) :=
  (hG.comp_snd (stdGaussian E)).comp_fst ν

theorem integral_fst_lift {G : E → ℝ} {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] :
    ∫ u : (E × E) × Ω, G u.1.1 ∂(((stdGaussian E).prod (stdGaussian E)).prod ν) =
      ∫ w, G w ∂(stdGaussian E) :=
  (integral_fst_prob ((stdGaussian E).prod (stdGaussian E)) ν (fun q => G q.1)).trans
    (integral_fst_prob (stdGaussian E) (stdGaussian E) G)

theorem integral_snd_lift {G : E → ℝ} {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] :
    ∫ u : (E × E) × Ω, G u.1.2 ∂(((stdGaussian E).prod (stdGaussian E)).prod ν) =
      ∫ w, G w ∂(stdGaussian E) :=
  (integral_fst_prob ((stdGaussian E).prod (stdGaussian E)) ν (fun q => G q.2)).trans
    (integral_snd_prob (stdGaussian E) (stdGaussian E) G)

/-! ### The pair average in the field -/

/-- The pair average is square integrable, with mean `F_{1/2}(0) = ∫ φ (x (w/2)) dγ(w)` and variance at most
`1 + L²/2` against the pair law, for a loss `φ` centred under the oracle `O` with proxy `1` and `L`-Lipschitz in
the frame `x`. This is the field form of `ref_avgF_moments`. -/
theorem ref_avgF_momentsF {O : ROracle X} {φ : X → ℝ} (hO : O.Centred φ 1) {x : E → X} (hx : Measurable x)
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ w w' : E, |φ (x w) - φ (x w')| ≤ L * ‖w - w'‖) :
    MemLp (avgFF O x) 2 (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) ∧
      ∫ p, avgFF O x p ∂(((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) =
        smoothed (fun y => φ (x y)) (1 / 2) 0 ∧
      variance (avgFF O x) (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) ≤ 1 + L ^ 2 / 2 := by
  -- the half-scale loss is `L/2`-Lipschitz, and its Gaussian mean is `a`
  have hF : ∀ w w' : E, |halfF φ x w - halfF φ x w'| ≤ L / 2 * ‖w - w'‖ := by
    intro w w'
    have h := hlip ((1 / 2 : ℝ) • w) ((1 / 2 : ℝ) • w')
    have e : ‖(1 / 2 : ℝ) • w - (1 / 2 : ℝ) • w'‖ = 1 / 2 * ‖w - w'‖ := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [e] at h
    calc _ ≤ L * (1 / 2 * ‖w - w'‖) := h
      _ = L / 2 * ‖w - w'‖ := by ring
  have hK : (0 : ℝ) ≤ L / 2 := div_nonneg hL (by norm_num)
  have hFm : Measurable (halfF φ x) := measurable_halfF hF
  set a : ℝ := ∫ w, halfF φ x w ∂(stdGaussian E) with ha
  have hFi : Integrable (halfF φ x) (stdGaussian E) := RefAux.ref_integrable_lip_fun hK hF
  have hF2 : Integrable (fun w => halfF φ x w ^ 2) (stdGaussian E) :=
    RefAux.ref_integrable_lip_pow (G := halfF φ x) (j := 2) hK hF
  have hFa : Integrable (fun w => (halfF φ x w - a) ^ 2) (stdGaussian E) :=
    RefAux.ref_integrable_lip_pow (G := fun w => halfF φ x w - a) (j := 2) hK
      (fun w w' => by simp only [sub_sub_sub_cancel_right]; exact hF w w')
  have hvarF : ∫ w, (halfF φ x w - a) ^ 2 ∂(stdGaussian E) ≤ (L / 2) ^ 2 :=
    RefAux.ref_integral_sq_le_of_lip hK hF
  have hsmooth : smoothed (fun y => φ (x y)) (1 / 2) 0 = a := by
    simp only [smoothed, zero_add, ha, halfF]
  -- the noises of the pair
  obtain ⟨hA2, -⟩ := noiseA_sq hO hx hFm
  obtain ⟨hB2, -⟩ := noiseB_sq hO hx hFm
  have hA1 : Integrable (noiseA O φ x)
      (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) :=
    ((memLp_two_iff_integrable_sq (measurable_noiseA O hx hFm).aestronglyMeasurable).2 hA2).integrable
      (by norm_num)
  have hB1 : Integrable (noiseB O φ x)
      (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) :=
    ((memLp_two_iff_integrable_sq (measurable_noiseB O hx hFm).aestronglyMeasurable).2 hB2).integrable
      (by norm_num)
  have hA0 := integral_noiseA_zero hO hx hFm
  have hB0 := integral_noiseB_zero hO hx hFm
  obtain ⟨hBq, hBqle⟩ := integral_centred_sq_le hO hx hFm
  -- the halves of the pair
  have hF1 : Integrable (fun u : (E × E) × (O.Θ × O.Θ) => halfF φ x u.1.1)
      (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) :=
    integrable_fst_lift hFi (O.P.prod O.P)
  have hF1' : Integrable (fun u : (E × E) × (O.Θ × O.Θ) => halfF φ x u.1.2)
      (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) :=
    integrable_snd_lift hFi (O.P.prod O.P)
  have hG1 : Integrable (fun u : (E × E) × (O.Θ × O.Θ) => halfF φ x u.1.1 ^ 2)
      (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) :=
    integrable_fst_lift hF2 (O.P.prod O.P)
  have hG2 : Integrable (fun u : (E × E) × (O.Θ × O.Θ) => halfF φ x u.1.2 ^ 2)
      (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) :=
    integrable_snd_lift hF2 (O.P.prod O.P)
  have hH1 : Integrable (fun u : (E × E) × (O.Θ × O.Θ) => (halfF φ x u.1.1 - a) ^ 2)
      (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) :=
    integrable_fst_lift hFa (O.P.prod O.P)
  have hH2 : Integrable (fun u : (E × E) × (O.Θ × O.Θ) => (halfF φ x u.1.2 - a) ^ 2)
      (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) :=
    integrable_snd_lift hFa (O.P.prod O.P)
  have hI1 : ∫ u : (E × E) × (O.Θ × O.Θ), halfF φ x u.1.1
      ∂(((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) = a :=
    integral_fst_lift (O.P.prod O.P)
  have hI2 : ∫ u : (E × E) × (O.Θ × O.Θ), halfF φ x u.1.2
      ∂(((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) = a :=
    integral_snd_lift (O.P.prod O.P)
  have hIH1 : ∫ u : (E × E) × (O.Θ × O.Θ), (halfF φ x u.1.1 - a) ^ 2
      ∂(((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) =
        ∫ w, (halfF φ x w - a) ^ 2 ∂(stdGaussian E) :=
    integral_fst_lift (G := fun w => (halfF φ x w - a) ^ 2) (O.P.prod O.P)
  have hIH2 : ∫ u : (E × E) × (O.Θ × O.Θ), (halfF φ x u.1.2 - a) ^ 2
      ∂(((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) =
        ∫ w, (halfF φ x w - a) ^ 2 ∂(stdGaussian E) :=
    integral_snd_lift (G := fun w => (halfF φ x w - a) ^ 2) (O.P.prod O.P)
  -- the mean part `(F(W) + F(W'))/2`
  have hmpI : Integrable (fun u : (E × E) × (O.Θ × O.Θ) => (halfF φ x u.1.1 + halfF φ x u.1.2) / 2)
      (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) :=
    (hF1.add hF1').div_const 2
  have hmpM : ∫ u : (E × E) × (O.Θ × O.Θ), (halfF φ x u.1.1 + halfF φ x u.1.2) / 2
      ∂(((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) = a := by
    rw [integral_div, integral_add hF1 hF1', hI1, hI2]
    ring
  have hmp2 : Integrable (fun u : (E × E) × (O.Θ × O.Θ) => ((halfF φ x u.1.1 + halfF φ x u.1.2) / 2) ^ 2)
      (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) :=
    integrable_sq_of_le (f := fun u : (E × E) × (O.Θ × O.Θ) => (halfF φ x u.1.1 + halfF φ x u.1.2) / 2)
      (g := fun u : (E × E) × (O.Θ × O.Θ) => (halfF φ x u.1.1 ^ 2 + halfF φ x u.1.2 ^ 2) / 2)
      (((hFm.comp (measurable_fst.comp measurable_fst)).add
        (hFm.comp (measurable_snd.comp measurable_fst))).div_const 2)
      (((hG1.add hG2)).div_const 2) (fun u => by nlinarith [sq_nonneg (halfF φ x u.1.1 - halfF φ x u.1.2)])
  have hHm : Measurable fun u : (E × E) × (O.Θ × O.Θ) => (halfF φ x u.1.1 + halfF φ x u.1.2) / 2 - a :=
    ((((hFm.comp (measurable_fst.comp measurable_fst)).add
      (hFm.comp (measurable_snd.comp measurable_fst))).div_const 2)).sub_const a
  have hmpV : Integrable (fun u : (E × E) × (O.Θ × O.Θ) => ((halfF φ x u.1.1 + halfF φ x u.1.2) / 2 - a) ^ 2)
      (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) :=
    integrable_sq_of_le (f := fun u : (E × E) × (O.Θ × O.Θ) => (halfF φ x u.1.1 + halfF φ x u.1.2) / 2 - a)
      (g := fun u : (E × E) × (O.Θ × O.Θ) =>
        ((halfF φ x u.1.1 - a) ^ 2 + (halfF φ x u.1.2 - a) ^ 2) / 2) hHm
      ((hH1.add hH2).div_const 2) (fun u => by nlinarith [sq_nonneg (halfF φ x u.1.1 - halfF φ x u.1.2)])
  have hmpVle : ∫ u : (E × E) × (O.Θ × O.Θ), ((halfF φ x u.1.1 + halfF φ x u.1.2) / 2 - a) ^ 2
      ∂(((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) ≤ (L / 2) ^ 2 := by
    calc ∫ u : (E × E) × (O.Θ × O.Θ), ((halfF φ x u.1.1 + halfF φ x u.1.2) / 2 - a) ^ 2
          ∂(((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P))
        ≤ ∫ u : (E × E) × (O.Θ × O.Θ), ((halfF φ x u.1.1 - a) ^ 2 + (halfF φ x u.1.2 - a) ^ 2) / 2
          ∂(((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) :=
          integral_mono hmpV ((hH1.add hH2).div_const 2)
            (fun u => by nlinarith [sq_nonneg (halfF φ x u.1.1 - halfF φ x u.1.2)])
      _ = ((∫ u : (E × E) × (O.Θ × O.Θ), (halfF φ x u.1.1 - a) ^ 2
            ∂(((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P))) +
          ∫ u : (E × E) × (O.Θ × O.Θ), (halfF φ x u.1.2 - a) ^ 2
            ∂(((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P))) / 2 := by
          rw [integral_div, integral_add hH1 hH2]
      _ ≤ (L / 2) ^ 2 := by
          rw [hIH1, hIH2]
          linarith [hvarF]
  -- the centred part `B = (B_a + B_b)/2`
  have hBint : Integrable (fun u : (E × E) × (O.Θ × O.Θ) => (noiseA O φ x u + noiseB O φ x u) / 2)
      (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) :=
    (hA1.add hB1).div_const 2
  have hBint0 : ∫ u : (E × E) × (O.Θ × O.Θ), (noiseA O φ x u + noiseB O φ x u) / 2
      ∂(((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) = 0 := by
    rw [integral_div, integral_add hA1 hB1, hA0, hB0, add_zero, zero_div]
  -- the average: mean and variance
  have hsplit : ∀ u : (E × E) × (O.Θ × O.Θ), avgFF O x u =
      (halfF φ x u.1.1 + halfF φ x u.1.2) / 2 + (noiseA O φ x u + noiseB O φ x u) / 2 :=
    fun u => avgFF_eq O φ x u
  have hmean : ∫ p, avgFF O x p ∂(((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) = a := by
    simp only [hsplit]
    rw [integral_add hmpI hBint, hmpM, hBint0, add_zero]
  have hvar_eq : variance (avgFF O x) (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) =
      ∫ p, (avgFF O x p - a) ^ 2 ∂(((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) := by
    rw [variance_eq_integral (measurable_avgFF O hx).aemeasurable, hmean]
  have hvar_bd : ∫ p, (avgFF O x p - a) ^ 2 ∂(((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) ≤
      1 + L ^ 2 / 2 := by
    have hpt : ∀ u : (E × E) × (O.Θ × O.Θ), (avgFF O x u - a) ^ 2 ≤
        2 * ((halfF φ x u.1.1 + halfF φ x u.1.2) / 2 - a) ^ 2 +
          2 * ((noiseA O φ x u + noiseB O φ x u) / 2) ^ 2 := fun u => by
      rw [hsplit u]
      nlinarith [sq_nonneg ((halfF φ x u.1.1 + halfF φ x u.1.2) / 2 - a - (noiseA O φ x u + noiseB O φ x u) / 2)]
    have hg : Integrable (fun u : (E × E) × (O.Θ × O.Θ) =>
        2 * ((halfF φ x u.1.1 + halfF φ x u.1.2) / 2 - a) ^ 2 +
          2 * ((noiseA O φ x u + noiseB O φ x u) / 2) ^ 2)
        (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) :=
      (hmpV.const_mul 2).add (hBq.const_mul 2)
    calc ∫ p, (avgFF O x p - a) ^ 2 ∂(((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P))
        ≤ ∫ u, (2 * ((halfF φ x u.1.1 + halfF φ x u.1.2) / 2 - a) ^ 2 +
            2 * ((noiseA O φ x u + noiseB O φ x u) / 2) ^ 2)
          ∂(((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => sq_nonneg _) hg
            (Filter.Eventually.of_forall hpt)
      _ = 2 * ∫ u : (E × E) × (O.Θ × O.Θ), ((halfF φ x u.1.1 + halfF φ x u.1.2) / 2 - a) ^ 2
            ∂(((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) +
          2 * ∫ u : (E × E) × (O.Θ × O.Θ), ((noiseA O φ x u + noiseB O φ x u) / 2) ^ 2
            ∂(((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) := by
          rw [integral_add (hmpV.const_mul 2) (hBq.const_mul 2), integral_const_mul, integral_const_mul]
      _ ≤ 2 * (L / 2) ^ 2 + 2 * (1 / 2) := by
          linarith [hmpVle, hBqle]
      _ = 1 + L ^ 2 / 2 := by ring
  -- square integrability of the average
  have hsq_avg : Integrable (fun u => avgFF O x u ^ 2)
      (((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P)) :=
    integrable_sq_of_le (f := avgFF O x)
      (g := fun u : (E × E) × (O.Θ × O.Θ) =>
        2 * ((halfF φ x u.1.1 + halfF φ x u.1.2) / 2) ^ 2 + (noiseA O φ x u ^ 2 + noiseB O φ x u ^ 2))
      (measurable_avgFF O hx)
      ((hmp2.const_mul 2).add (hA2.add hB2)) (fun u => by
        rw [hsplit u]
        nlinarith [sq_nonneg ((halfF φ x u.1.1 + halfF φ x u.1.2) / 2 -
          (noiseA O φ x u + noiseB O φ x u) / 2), sq_nonneg (noiseA O φ x u - noiseB O φ x u)])
  refine ⟨(memLp_two_iff_integrable_sq (measurable_avgFF O hx).aestronglyMeasurable).2 hsq_avg,
    hmean.trans hsmooth.symm, ?_⟩
  rw [hvar_eq]
  exact hvar_bd

end Field

/-! ### The deviation and the bill of the reference schedule -/

/-- The observation of a pair of the reference schedule is the field pair average. -/
theorem avgObs_pairEvF {κ ι : Type} [MeasurableSpace κ] [MeasurableSpace ι] {X : Type} [MeasurableSpace X]
    (O : ROracle X) (fr : ι → E → X) (ix : κ → ι) (p : κ) (u : (E × E) × (O.Θ × O.Θ)) :
    avgObs (pairEv O (gaussQ fr ix (fun _ : κ => (0 : E)) (fun _ : κ => (0 : E)) (1 / 2)) p u) =
      avgFF O (fr (ix p)) u := by
  simp only [avgObs, pairEv, gaussQ, avgFF, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]

/-- The deviation of Lemma "Reference value" against a random oracle: off `e^{-J/8}`, the reference value is within `2 (v/N)^{1/2}` of
`F_{1/2}(0)`, for `v ≥ 1 + L²/2` and every oracle centred at the loss. The template is `ref_olawN_dev_le`. -/
theorem ref_olawF_dev_le {X κ ι E : Type} [MeasurableSpace X] [Inhabited X] [MeasurableSpace κ]
    [MeasurableSpace ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (J N : ℕ) (hN : 0 < N) {fr : ι → E → X}
    (hfr : Measurable fun p : ι × E => fr p.1 p.2) {ix : κ → ι} (hix : Measurable ix)
    (hstat : Measurable (refStat (E := E) J N)) {L v : ℝ} (hL : 0 ≤ L) (hv : 1 + L ^ 2 / 2 ≤ v)
    (O : ROracle X) {φ : X → ℝ} (hO : O.Centred φ 1) (p : κ)
    (hlip : ∀ x y, |φ (fr (ix p) x) - φ (fr (ix p) y)| ≤ L * ‖x - y‖) :
    (refTest J N hfr hix hstat).olawF O p
        {s | 2 * Real.sqrt (v / N) < |s - smoothed (fun y => φ (fr (ix p) y)) (1 / 2) 0|} ≤
      ENNReal.ofReal (Real.exp (-(J : ℝ) / 8)) := by
  have hxm : Measurable (fr (ix p)) := hfr.comp (measurable_const.prodMk measurable_id)
  set f : (E × E) × (O.Θ × O.Θ) → ℝ := avgFF O (fr (ix p)) with hf_def
  have hfm : Measurable f := measurable_avgFF O hxm
  set μ : Fin (J * N) → Measure ((E × E) × (O.Θ × O.Θ)) :=
    fun _ => ((stdGaussian E).prod (stdGaussian E)).prod (O.P.prod O.P) with hμ_def
  set e : Fin J × Fin N ≃ Fin (J * N) := finProdFinEquiv
  have hσ : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (J * N) => (E × E) × (O.Θ × O.Θ)) e).symm
      (Measure.pi μ) (Measure.pi fun q => μ (e q)) :=
    (measurePreserving_piCongrLeft μ e).symm _
  set Ψ : (Fin J × Fin N → (E × E) × (O.Θ × O.Θ)) → ℝ :=
    fun ω => med fun g => (∑ k, f (ω (g, k))) / N with hΨ_def
  have hΨ : Measurable Ψ :=
    (measurable_med J).comp (measurable_pi_iff.2 fun _ =>
      (Finset.measurable_sum _ fun _ _ => hfm.comp (measurable_pi_apply _)).div_const _)
  have hlaw : (refTest J N hfr hix hstat).olawF O p = (Measure.pi fun q => μ (e q)).map Ψ := by
    rw [refTest, olawF_pairRead _ _ _ O p, ← hσ.map_eq, Measure.map_map hΨ (MeasurableEquiv.measurable _)]
    congr 1
    funext u
    simp only [Function.comp, Ψ, f, refStat, avgObs_pairEvF]
    rfl
  set a := smoothed (fun y => φ (fr (ix p) y)) (1 / 2) 0 with ha
  set S := {s : ℝ | 2 * Real.sqrt (v / N) < |s - a|} with hS_def
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))).measurableSet
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hmom : ∀ q : Fin J × Fin N,
      MemLp f 2 (μ (e q)) ∧ ∫ x, f x ∂(μ (e q)) = a ∧ variance f (μ (e q)) ≤ v := fun q => by
    obtain ⟨h1, h2, h3⟩ := RefAuxF.ref_avgF_momentsF hO hxm hL hlip
    exact ⟨h1, h2, h3.trans hv⟩
  have hC := measureReal_med_mean_pi_dev_gt_le_exp ((E × E) × (O.Θ × O.Θ)) J N (fun q => μ (e q)) f a v hN hv0
    hfm (fun q => (hmom q).1) (fun q => (hmom q).2.1) (fun q => (hmom q).2.2)
  rw [hlaw, Measure.map_apply hΨ hS, ← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hC

/-- The bill of Lemma "Reference value" against a random oracle: `2 J N` plays, each at mean level `F_{1/2}(0)`. The template is
`ref_bill_le`, with `ecostF_pairRead` for `ecostN_pairRead`. -/
theorem ref_bill_leF {X κ ι E : Type} [MeasurableSpace X] [Inhabited X] [MeasurableSpace κ]
    [MeasurableSpace ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (J N : ℕ) {fr : ι → E → X}
    (hfr : Measurable fun p : ι × E => fr p.1 p.2) {ix : κ → ι} (hix : Measurable ix)
    (hstat : Measurable (refStat (E := E) J N)) {L G fstar : ℝ} (hL : 0 ≤ L) (hG : 0 ≤ G)
    (O : ROracle X) (φ : X → ℝ) {b : X → ENNReal} (hb : Measurable b) (p : κ)
    (hlip : ∀ x y, |φ (fr (ix p) x) - φ (fr (ix p) y)| ≤ L * ‖x - y‖) (hlow : ∀ y, fstar ≤ φ (fr (ix p) y))
    (hbill : ∀ y, b (fr (ix p) y) ≤ ENNReal.ofReal (G * (φ (fr (ix p) y) - fstar))) :
    (refTest J N hfr hix hstat).ecostF O b p ≤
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
  rw [refTest, ecostF_pairRead _ _ _ O hb p]
  refine le_trans (Finset.sum_le_sum fun _ _ => h) (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hAA, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg (J * N))]
  congr 1
  push_cast
  ring

end BcoDim.PRun.RefAuxF

namespace BcoDim.PRun

/-- The deviation of Lemma "Reference value" against a random oracle: `RefDevSpecF`. -/
theorem ref_devF : RefDevSpecF := by
  intro X κ ι E _ _ _ _ _ _ _ _ _ J N hN fr hfr ix hix hstat L v hL hv O φ hO p hlip
  exact RefAuxF.ref_olawF_dev_le J N hN hfr hix hstat hL hv O hO p hlip

/-- The bill of Lemma "Reference value" against a random oracle: `RefBillSpecF`. -/
theorem ref_billF : RefBillSpecF := by
  intro X κ ι E _ _ _ _ _ _ _ _ _ J N fr hfr ix hix hstat L G fstar hL hG O φ hO b hb p hlip hlow hbill
  exact RefAuxF.ref_bill_leF J N hfr hix hstat hL hG O φ hb p hlip hlow hbill

end BcoDim.PRun
