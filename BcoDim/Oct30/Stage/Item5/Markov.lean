/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Stage.BatchUla.Chain
public import BcoDim.Oct30.Stage.Item5.Cftp

@[expose] public section

/-!
# Item 5 of Lemma 5.6 of the paper: Lipschitz test functions of a random contraction, harmonic families on a path

For a random `ρ`-contraction `F` (`RContr`) with `E ‖F(0, ξ)‖ < ∞` and a real `C`-Lipschitz `G` (`LipR`), the averaged
function `Q G (a) = ∫ G(F(a, ξ)) dν(ξ)` (`qopR`) is `ρC`-Lipschitz, so `Q^k G` is `ρ^k C`-Lipschitz (`iter_lip`).
Under an invariant law `μ` with a first moment, `∫ G dμ = ∫ Q^k G dμ` (`integral_iter`), hence

* burn-in: `|Q^k G (0) - ∫ G dμ| ≤ ρ^k C ∫ ‖a‖ dμ` (`abs_iter_sub_integral_le`);
* comparison: if `Q` moves the integral of every `C`-Lipschitz `H` under a law `π` by at most `C ε`, then
  `|∫ G dμ - ∫ G dπ| ≤ C ε/(1 - ρ)` (`abs_integral_sub_le_of_defect`, the telescoping of the defect bound).

On a path of a step map `S` (BatchUla/Chain.lean), a family `V r` with `∫ V r (S q ξ) dμ(ξ) = V (r + 1) q` satisfies
`E V r (path_m q) = V (r + m) q` (`integral_pathMap_harmonic`), under a Lyapunov bound `∫⁻ Ψ ∘ S q ≤ A Ψ q` that
makes every term integrable (`lintegral_pathMap_le`).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace BcoDim.Oct30.Stage

section LipTest

variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- `G` is real valued and `C`-Lipschitz. -/
def LipR (C : ℝ) (G : X → ℝ) : Prop := ∀ a b, |G a - G b| ≤ C * ‖a - b‖

omit [MeasurableSpace X] [BorelSpace X] in
theorem LipR.continuous {C : ℝ} {G : X → ℝ} (hC : 0 ≤ C) (hG : LipR C G) : Continuous G :=
  (LipschitzWith.of_dist_le_mul fun a b => by
    rw [Real.dist_eq, dist_eq_norm]
    exact (hG a b).trans (le_of_eq (by rw [Real.coe_toNNReal _ hC])) :
    LipschitzWith C.toNNReal G).continuous

omit [MeasurableSpace X] [BorelSpace X] in
theorem LipR.abs_le {C : ℝ} {G : X → ℝ} (hG : LipR C G) (a : X) : |G a| ≤ |G 0| + C * ‖a‖ := by
  have h1 := hG a 0
  have h2 := abs_sub_abs_le_abs_sub (G a) (G 0)
  rw [sub_zero] at h1
  linarith

theorem LipR.integrable {C : ℝ} {G : X → ℝ} (hC : 0 ≤ C) (hG : LipR C G) {μ : Measure X} [IsFiniteMeasure μ]
    (hm : Integrable (fun a => ‖a‖) μ) : Integrable G μ :=
  Integrable.mono' ((integrable_const |G 0|).add (hm.const_mul C)) (hG.continuous hC).aestronglyMeasurable
    (Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hG.abs_le a)

theorem LipR.abs_integral_sub_le {C : ℝ} {G : X → ℝ} (hC : 0 ≤ C) (hG : LipR C G) {μ : Measure X}
    [IsProbabilityMeasure μ] (hm : Integrable (fun a => ‖a‖) μ) :
    |∫ a, G a ∂μ - G 0| ≤ C * ∫ a, ‖a‖ ∂μ := by
  have e : ∫ a, G a ∂μ - G 0 = ∫ a, (G a - G 0) ∂μ := by
    rw [integral_sub (hG.integrable hC hm) (integrable_const _), integral_const]
    simp
  rw [e, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hm.const_mul C) (Eventually.of_forall fun a => ?_)
  rw [Real.norm_eq_abs]
  simpa using hG a 0

/-- The averaged test function `Q G (a) = ∫ G(F(a, ξ)) dν(ξ)`. -/
noncomputable def qopR (F : X → Ξ → X) (ν : Measure Ξ) (G : X → ℝ) (a : X) : ℝ := ∫ ξ, G (F a ξ) ∂ν

namespace RContr

variable {F : X → Ξ → X} {ρ : ℝ} (h : RContr F ρ)
include h

omit [BorelSpace X] in
theorem norm_le (a : X) (ξ : Ξ) : ‖F a ξ‖ ≤ ‖F 0 ξ‖ + ρ * ‖a‖ := by
  have h1 := h.lip ξ a 0
  rw [sub_zero] at h1
  have h2 := norm_sub_norm_le (F a ξ) (F 0 ξ)
  linarith

variable (ν : Measure Ξ) [IsProbabilityMeasure ν]

theorem integrable_lipR_comp (h1 : Integrable (fun ξ => ‖F 0 ξ‖) ν) {C : ℝ} {G : X → ℝ} (hC : 0 ≤ C)
    (hG : LipR C G) (a : X) : Integrable (fun ξ => G (F a ξ)) ν := by
  refine Integrable.mono' ((integrable_const (|G 0| + C * ρ * ‖a‖)).add (h1.const_mul C))
    ((hG.continuous hC).measurable.comp (h.measurable_right a)).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs]
  have h2 := hG.abs_le (F a ξ)
  have h3 := mul_le_mul_of_nonneg_left (h.norm_le a ξ) hC
  simp only [Pi.add_apply]
  nlinarith

theorem qopR_lip (h1 : Integrable (fun ξ => ‖F 0 ξ‖) ν) {C : ℝ} {G : X → ℝ} (hC : 0 ≤ C) (hG : LipR C G) :
    LipR (ρ * C) (qopR F ν G) := by
  intro a b
  unfold qopR
  rw [← integral_sub (h.integrable_lipR_comp ν h1 hC hG a) (h.integrable_lipR_comp ν h1 hC hG b),
    ← Real.norm_eq_abs]
  calc ‖∫ ξ, (G (F a ξ) - G (F b ξ)) ∂ν‖ ≤ (ρ * C * ‖a - b‖) * ν.real Set.univ := by
        refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun ξ => ?_)
        rw [Real.norm_eq_abs]
        calc |G (F a ξ) - G (F b ξ)| ≤ C * ‖F a ξ - F b ξ‖ := hG _ _
          _ ≤ C * (ρ * ‖a - b‖) := mul_le_mul_of_nonneg_left (h.lip ξ a b) hC
          _ = ρ * C * ‖a - b‖ := by ring
    _ = ρ * C * ‖a - b‖ := by simp

theorem iter_lip (h1 : Integrable (fun ξ => ‖F 0 ξ‖) ν) {C : ℝ} {G : X → ℝ} (hC : 0 ≤ C) (hG : LipR C G) :
    ∀ k : ℕ, LipR (ρ ^ k * C) ((qopR F ν)^[k] G)
  | 0 => by simpa using hG
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      have := h.qopR_lip ν h1 (mul_nonneg (pow_nonneg h.ρ_pos.le k) hC) (iter_lip h1 hC hG k)
      rwa [← mul_assoc, ← pow_succ'] at this

theorem integral_qopR (h1 : Integrable (fun ξ => ‖F 0 ξ‖) ν) {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : Invariant F ν μ) (hm : Integrable (fun a => ‖a‖) μ) {C : ℝ} {G : X → ℝ} (hC : 0 ≤ C)
    (hG : LipR C G) : ∫ a, G a ∂μ = ∫ a, qopR F ν G a ∂μ := by
  refine integral_invariant h.meas hμ (hG.continuous hC).aestronglyMeasurable ?_
  refine Integrable.mono' (((integrable_const |G 0|).add ((h1.comp_snd μ).const_mul C)).add
    ((hm.comp_fst ν).const_mul (C * ρ))) ((hG.continuous hC).measurable.comp h.meas).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  have h2 := hG.abs_le (F p.1 p.2)
  have h3 := mul_le_mul_of_nonneg_left (h.norm_le p.1 p.2) hC
  simp only [Pi.add_apply]
  nlinarith

theorem integral_iter (h1 : Integrable (fun ξ => ‖F 0 ξ‖) ν) {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : Invariant F ν μ) (hm : Integrable (fun a => ‖a‖) μ) {C : ℝ} {G : X → ℝ} (hC : 0 ≤ C)
    (hG : LipR C G) : ∀ k : ℕ, ∫ a, G a ∂μ = ∫ a, (qopR F ν)^[k] G a ∂μ
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply', integral_iter h1 hμ hm hC hG k]
      exact h.integral_qopR ν h1 hμ hm (mul_nonneg (pow_nonneg h.ρ_pos.le k) hC) (h.iter_lip ν h1 hC hG k)

/-- Burn-in: from the point `0`, `k` steps bring the mean of a Lipschitz test function within
`ρ^k C ∫ ‖a‖ dμ` of its mean under the invariant law. -/
theorem abs_iter_sub_integral_le (h1 : Integrable (fun ξ => ‖F 0 ξ‖) ν) {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : Invariant F ν μ) (hm : Integrable (fun a => ‖a‖) μ) {C : ℝ} {G : X → ℝ} (hC : 0 ≤ C)
    (hG : LipR C G) (k : ℕ) :
    |(qopR F ν)^[k] G 0 - ∫ a, G a ∂μ| ≤ ρ ^ k * C * ∫ a, ‖a‖ ∂μ := by
  rw [h.integral_iter ν h1 hμ hm hC hG k, abs_sub_comm]
  exact (h.iter_lip ν h1 hC hG k).abs_integral_sub_le (mul_nonneg (pow_nonneg h.ρ_pos.le k) hC) hm

/-- Comparison with a law `π` that `Q` moves by at most `C ε` on `C`-Lipschitz test functions. -/
theorem abs_integral_sub_le_of_defect (h1 : Integrable (fun ξ => ‖F 0 ξ‖) ν) {μ π : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure π] (hμ : Invariant F ν μ) (hmμ : Integrable (fun a => ‖a‖) μ)
    (hmπ : Integrable (fun a => ‖a‖) π) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ (C : ℝ) (H : X → ℝ), 0 ≤ C → LipR C H → |∫ a, qopR F ν H a ∂π - ∫ a, H a ∂π| ≤ C * ε)
    {C : ℝ} {G : X → ℝ} (hC : 0 ≤ C) (hG : LipR C G) :
    |∫ a, G a ∂μ - ∫ a, G a ∂π| ≤ C * ε / (1 - ρ) := by
  have hρ0 := h.ρ_pos
  have hρ1 : 0 < 1 - ρ := by linarith [h.ρ_lt]
  set M := ∫ a, ‖a‖ ∂μ + ∫ a, ‖a‖ ∂π
  have hCk : ∀ k : ℕ, 0 ≤ ρ ^ k * C := fun k => mul_nonneg (pow_nonneg hρ0.le k) hC
  have htel : ∀ k : ℕ, |∫ a, (qopR F ν)^[k] G a ∂π - ∫ a, G a ∂π| ≤ C * ε * ∑ j ∈ Finset.range k, ρ ^ j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Function.iterate_succ_apply']
      have h2 := hε _ _ (hCk k) (h.iter_lip ν h1 hC hG k)
      calc |∫ a, qopR F ν ((qopR F ν)^[k] G) a ∂π - ∫ a, G a ∂π|
          ≤ |∫ a, qopR F ν ((qopR F ν)^[k] G) a ∂π - ∫ a, (qopR F ν)^[k] G a ∂π| +
            |∫ a, (qopR F ν)^[k] G a ∂π - ∫ a, G a ∂π| := abs_sub_le _ _ _
        _ ≤ ρ ^ k * C * ε + C * ε * ∑ j ∈ Finset.range k, ρ ^ j := add_le_add h2 ih
        _ = _ := by ring
  have hk : ∀ k : ℕ, |∫ a, G a ∂μ - ∫ a, G a ∂π| ≤ C * ε / (1 - ρ) + ρ ^ k * (C * M) := by
    intro k
    have hd : |∫ a, (qopR F ν)^[k] G a ∂μ - ∫ a, (qopR F ν)^[k] G a ∂π| ≤ ρ ^ k * C * M := by
      have e1 := (h.iter_lip ν h1 hC hG k).abs_integral_sub_le (hCk k) hmμ
      have e2 := (h.iter_lip ν h1 hC hG k).abs_integral_sub_le (hCk k) hmπ
      have e3 := abs_sub_le (∫ a, (qopR F ν)^[k] G a ∂μ) ((qopR F ν)^[k] G 0) (∫ a, (qopR F ν)^[k] G a ∂π)
      rw [abs_sub_comm ((qopR F ν)^[k] G 0)] at e3
      calc _ ≤ _ := e3
        _ ≤ ρ ^ k * C * ∫ a, ‖a‖ ∂μ + ρ ^ k * C * ∫ a, ‖a‖ ∂π := add_le_add e1 e2
        _ = _ := by ring
    have hg : ∑ j ∈ Finset.range k, ρ ^ j ≤ (1 - ρ)⁻¹ := by
      have := geom_sum_Ico_le_of_lt_one (m := 0) (n := k) hρ0.le h.ρ_lt
      rwa [← Finset.range_eq_Ico, pow_zero, one_div] at this
    have hCε : 0 ≤ C * ε := mul_nonneg hC hε0
    rw [h.integral_iter ν h1 hμ hmμ hC hG k]
    calc |∫ a, (qopR F ν)^[k] G a ∂μ - ∫ a, G a ∂π|
        ≤ |∫ a, (qopR F ν)^[k] G a ∂μ - ∫ a, (qopR F ν)^[k] G a ∂π| +
          |∫ a, (qopR F ν)^[k] G a ∂π - ∫ a, G a ∂π| := abs_sub_le _ _ _
      _ ≤ ρ ^ k * C * M + C * ε * (1 - ρ)⁻¹ :=
          add_le_add hd ((htel k).trans (mul_le_mul_of_nonneg_left hg hCε))
      _ = _ := by rw [div_eq_mul_inv]; ring
  have hlim : Tendsto (fun k : ℕ => C * ε / (1 - ρ) + ρ ^ k * (C * M)) atTop (𝓝 (C * ε / (1 - ρ))) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le h.ρ_lt).mul_const (C * M)).const_add
      (C * ε / (1 - ρ))
    simpa using this
  exact ge_of_tendsto hlim (Eventually.of_forall hk)

end RContr

end LipTest

section Harmonic

variable {Q Ξ : Type} [MeasurableSpace Q] [MeasurableSpace Ξ] (S : Q → Ξ → Q) (μ : Measure Ξ)
  [IsProbabilityMeasure μ]

/-- A Lyapunov bound along a path. -/
theorem lintegral_pathMap_le (hS : Measurable fun p : Q × Ξ => S p.1 p.2) {Ψ : Q → ℝ≥0∞} (hΨ : Measurable Ψ)
    {A : ℝ≥0∞} (hA : ∀ q, ∫⁻ ξ, Ψ (S q ξ) ∂μ ≤ A * Ψ q) :
    ∀ (m : ℕ) (q : Q), ∫⁻ ω, Ψ (pathMap S m q ω) ∂(Measure.pi fun _ : Fin m => μ) ≤ A ^ m * Ψ q
  | 0, q => by simp [pathMap]
  | m + 1, q => by
      rw [lintegral_pathMap_succ S μ hS hΨ m q]
      have hm : Measurable fun ω : Fin m → Ξ => Ψ (pathMap S m q ω) :=
        hΨ.comp ((measurable_pathMap S hS m).comp (measurable_const.prodMk measurable_id))
      calc ∫⁻ ω, ∫⁻ ξ, Ψ (S (pathMap S m q ω) ξ) ∂μ ∂(Measure.pi fun _ : Fin m => μ)
          ≤ ∫⁻ ω, A * Ψ (pathMap S m q ω) ∂(Measure.pi fun _ : Fin m => μ) := lintegral_mono fun ω => hA _
        _ = A * ∫⁻ ω, Ψ (pathMap S m q ω) ∂(Measure.pi fun _ : Fin m => μ) := lintegral_const_mul _ hm
        _ ≤ A * (A ^ m * Ψ q) := mul_le_mul_of_nonneg_left (lintegral_pathMap_le hS hΨ hA m q) zero_le
        _ = A ^ (m + 1) * Ψ q := by rw [pow_succ]; ring

/-- The last step of a path is independent of the others, for an integrable test function. -/
theorem integral_pathMap_succ {G : Q → ℝ} (m : ℕ) (q : Q)
    (hi : Integrable (fun p : Ξ × (Fin m → Ξ) => G (S (pathMap S m q p.2) p.1))
      (μ.prod (Measure.pi fun _ : Fin m => μ))) :
    ∫ ω, G (pathMap S (m + 1) q ω) ∂(Measure.pi fun _ : Fin (m + 1) => μ) =
      ∫ ω, ∫ ξ, G (S (pathMap S m q ω) ξ) ∂μ ∂(Measure.pi fun _ : Fin m => μ) := by
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) (Fin.last m)).symm
  calc ∫ ω, G (pathMap S (m + 1) q ω) ∂(Measure.pi fun _ : Fin (m + 1) => μ)
      = ∫ p, G (S (pathMap S m q p.2) p.1) ∂(μ.prod (Measure.pi fun _ : Fin m => μ)) := by
        rw [← he.integral_comp (MeasurableEquiv.measurableEmbedding _)]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
          Fin.insertNth_last', pathMap, Fin.init_snoc, Fin.snoc_last]
    _ = ∫ ω, ∫ ξ, G (S (pathMap S m q ω) ξ) ∂μ ∂(Measure.pi fun _ : Fin m => μ) := integral_prod_symm _ hi

/-- A space-time harmonic family is a martingale along the path: `E V r (path_m q) = V (r + m) q`. -/
theorem integral_pathMap_harmonic (hS : Measurable fun p : Q × Ξ => S p.1 p.2) {Ψ : Q → ℝ≥0∞}
    (hΨ : Measurable Ψ) (hΨtop : ∀ q, Ψ q ≠ ⊤) {A : ℝ≥0∞} (hAtop : A ≠ ⊤)
    (hA : ∀ q, ∫⁻ ξ, Ψ (S q ξ) ∂μ ≤ A * Ψ q) {V : ℕ → Q → ℝ} (hV : ∀ r, Measurable (V r))
    {B : ℕ → ℝ≥0∞} (hB : ∀ r, B r ≠ ⊤) (hVB : ∀ r q, ‖V r q‖ₑ ≤ B r * Ψ q)
    (hharm : ∀ r q, ∫ ξ, V r (S q ξ) ∂μ = V (r + 1) q) :
    ∀ (m r : ℕ) (q : Q), ∫ ω, V r (pathMap S m q ω) ∂(Measure.pi fun _ : Fin m => μ) = V (r + m) q
  | 0, r, q => by simp [pathMap]
  | m + 1, r, q => by
      have hpm : Measurable fun ω : Fin m → Ξ => pathMap S m q ω :=
        (measurable_pathMap S hS m).comp (measurable_const.prodMk measurable_id)
      have hmeas : Measurable fun p : Ξ × (Fin m → Ξ) => V r (S (pathMap S m q p.2) p.1) :=
        (hV r).comp (hS.comp ((hpm.comp measurable_snd).prodMk measurable_fst))
      have hi : Integrable (fun p : Ξ × (Fin m → Ξ) => V r (S (pathMap S m q p.2) p.1))
          (μ.prod (Measure.pi fun _ : Fin m => μ)) := by
        refine ⟨hmeas.aestronglyMeasurable, ?_⟩
        unfold HasFiniteIntegral
        rw [lintegral_prod_symm _ hmeas.eNorm.aemeasurable]
        have hin : ∀ q', ∫⁻ ξ, ‖V r (S q' ξ)‖ₑ ∂μ ≤ B r * (A * Ψ q') := fun q' => by
          calc ∫⁻ ξ, ‖V r (S q' ξ)‖ₑ ∂μ ≤ ∫⁻ ξ, B r * Ψ (S q' ξ) ∂μ := lintegral_mono fun ξ => hVB r _
            _ = B r * ∫⁻ ξ, Ψ (S q' ξ) ∂μ :=
                lintegral_const_mul _ (hΨ.comp (hS.comp (measurable_const.prodMk measurable_id)))
            _ ≤ B r * (A * Ψ q') := mul_le_mul_of_nonneg_left (hA q') zero_le
        calc ∫⁻ ω, ∫⁻ ξ, ‖V r (S (pathMap S m q ω) ξ)‖ₑ ∂μ ∂(Measure.pi fun _ : Fin m => μ)
            ≤ ∫⁻ ω, B r * A * Ψ (pathMap S m q ω) ∂(Measure.pi fun _ : Fin m => μ) :=
              lintegral_mono fun ω => (hin _).trans (le_of_eq (by ring))
          _ = B r * A * ∫⁻ ω, Ψ (pathMap S m q ω) ∂(Measure.pi fun _ : Fin m => μ) :=
              lintegral_const_mul _ (hΨ.comp hpm)
          _ ≤ B r * A * (A ^ m * Ψ q) := mul_le_mul_of_nonneg_left (lintegral_pathMap_le S μ hS hΨ hA m q) zero_le
          _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top (hB r).lt_top hAtop.lt_top)
              (ENNReal.mul_lt_top (ENNReal.pow_lt_top hAtop.lt_top) (hΨtop q).lt_top)
      rw [integral_pathMap_succ S μ m q hi]
      simp_rw [hharm r]
      rw [integral_pathMap_harmonic hS hΨ hΨtop hAtop hA hV hB hVB hharm m (r + 1) q,
        show r + 1 + m = r + (m + 1) by omega]

end Harmonic

end BcoDim.Oct30.Stage
