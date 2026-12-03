/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Stage.Item5.Kernel
public import BcoDim.Oct30.Stage.Item5.Markov
public import BcoDim.Oct30.Stage.Item5.Unique

@[expose] public section

/-!
# Item 5 of Lemma 5.6 of the paper: the dyadic bound

The coupling of one step `h` with two steps `h/2` (`pstep`): the coarse step reads `(ξ₁ + ξ₂)/√2`, the fine steps
read `ξ₁` and `ξ₂`, so the noise cancels in the difference (`pstep_diff`):
`x' - y₂ = T_h(x) - T_h(y) + (h/2)(∇U(y - (h/2)∇U(y) + σξ₁) - ∇U(y))`, `σ = √(hν)`.

The pair map is a random `(1 - hm/2)`-contraction on `E × E` (`Pot.rcontr_pstep`); its invariant law
has the invariant laws at steps `h` and `h/2` as marginals (`Pot.pair_marginals`: the rotation of the pair of
noises, two fine steps, uniqueness). The pointwise bound `Pot.pair_point` (Young's inequality with weight `hm`, the
mean-zero part by co-coercivity and Stein, the rest by the bias bound and the Lipschitz gradient) and the moment bound at
`h/2` give `E ‖x - y‖² ≤ h² S(h)` under it, so `‖m_h - m_{h/2}‖² ≤ h² S(h)` (`Pot.dyadic`), `S = dyS`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BcoDim.Oct30.Stage

open BcoDim.Oct30.Count

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The noise `(ξ₁ + ξ₂)/√2` of the coarse step. -/
noncomputable def rotFst (ξ : E × E) : E := (1 / √2 : ℝ) • ξ.1 + (1 / √2 : ℝ) • ξ.2

/-- Two steps of the kernel, reading `ξ₁` then `ξ₂`. -/
noncomputable def kstep2 (gf : E → E) (m h ν : ℝ) (y : E) (ξ : E × E) : E :=
  kstep gf m h ν (kstep gf m h ν y ξ.1) ξ.2

/-- The coupled steps: one step `h` from `x`, two steps `h/2` from `y`. -/
noncomputable def pstep (gf : E → E) (m h ν : ℝ) (p ξ : E × E) : E × E :=
  (kstep gf m h ν p.1 (rotFst ξ), kstep2 gf m (h / 2) ν p.2 ξ)

/-- `S(h)` of the dyadic bound. -/
noncomputable def dyS (L m ν Λ Λθ K h : ℝ) : ℝ :=
  L * ν * Λθ / (4 * m) + (1 + h * m) * (L ^ 2 * (ν * Λ / (1 - h * L / 4)) + ν ^ 2 * K ^ 2) / (8 * m ^ 2)

section GenR

variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- Under a random contraction, `‖F a ξ‖²` is integrable under `μ ⊗ ν` when `‖a‖²` and `‖F 0 ξ‖²` are. -/
theorem RContr.integrable_sq_comp {F : X → Ξ → X} {ρ : ℝ} (h : RContr F ρ) {μ : Measure X} {ν : Measure Ξ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ2 : Integrable (fun a => ‖a‖ ^ 2) μ)
    (h2 : Integrable (fun ξ => ‖F 0 ξ‖ ^ 2) ν) :
    Integrable (fun p : X × Ξ => ‖F p.1 p.2‖ ^ 2) (μ.prod ν) := by
  refine Integrable.mono' (((hμ2.comp_fst ν).const_mul 2).add ((h2.comp_snd μ).const_mul 2))
    (h.meas.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  have h1 := h.norm_le p.1 p.2
  have hρ : ρ * ‖p.1‖ ≤ ‖p.1‖ := by
    have := h.ρ_lt
    nlinarith [norm_nonneg p.1, h.ρ_pos]
  have h3 : ‖F p.1 p.2‖ ^ 2 ≤ (‖F 0 p.2‖ + ‖p.1‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖F 0 p.2‖ - ‖p.1‖)]

end GenR

section GenStd

theorem integrable_sq_of_le_lin {F : Type*} [NormedAddCommGroup F] {Z : E → F}
    (hZ : AEStronglyMeasurable Z (stdGaussian E)) (A B : ℝ) (hb : ∀ ξ, ‖Z ξ‖ ≤ A + B * ‖ξ‖) :
    Integrable (fun ξ => ‖Z ξ‖ ^ 2) (stdGaussian E) :=
  integrable_quad (integrable_norm_pow_std 2) (hZ.norm.pow 2) (2 * A ^ 2) (2 * B ^ 2) fun ξ => by
    have h1 : ‖Z ξ‖ ^ 2 ≤ (A + B * ‖ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb ξ) 2
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (A - B * ‖ξ‖)]

end GenStd

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem young_sq (a b : E) {t : ℝ} (ht : 0 < t) :
    ‖a + b‖ ^ 2 ≤ (1 + t) * ‖a‖ ^ 2 + (1 + 1 / t) * ‖b‖ ^ 2 := by
  have h1 := norm_add_le a b
  have h2 : 2 * ‖a‖ * ‖b‖ ≤ t * ‖a‖ ^ 2 + ‖b‖ ^ 2 / t := by
    have : 2 * ‖a‖ * ‖b‖ * t ≤ (t * ‖a‖ ^ 2 + ‖b‖ ^ 2 / t) * t := by
      rw [add_mul, div_mul_cancel₀ _ ht.ne']
      nlinarith [sq_nonneg (t * ‖a‖ - ‖b‖)]
    exact le_of_mul_le_mul_right this ht
  have h3 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have e : (1 + 1 / t) * ‖b‖ ^ 2 = ‖b‖ ^ 2 + ‖b‖ ^ 2 / t := by ring
  rw [e]
  nlinarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_rotFst_le (ξ : E × E) : ‖rotFst ξ‖ ≤ ‖ξ.1‖ + ‖ξ.2‖ := by
  have hc0 : (0 : ℝ) ≤ 1 / √2 := by positivity
  have hc1 : (1 / √2 : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact Real.one_le_sqrt.2 (by norm_num)
  unfold rotFst
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
  nlinarith [norm_nonneg ξ.1, norm_nonneg ξ.2]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The noise cancels in the difference of the coupled steps. -/
theorem pstep_diff (gf : E → E) (m : ℝ) (h ν : ℝ) (x y : E) (ξ : E × E) :
    (pstep gf m h ν (x, y) ξ).1 - (pstep gf m h ν (x, y) ξ).2 =
      (drift gf m h x - drift gf m h y) +
        (h / 2) • (potG gf m (y - (h / 2) • potG gf m y + √(h * ν) • ξ.1) - potG gf m y) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hc : √(2 * h * ν) * (1 / √2) = √(h * ν) := by
    rw [show 2 * h * ν = 2 * (h * ν) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
  have hc' : √(2 * (h / 2) * ν) = √(h * ν) := by congr 1; ring
  simp only [pstep, kstep2, kstep, rotFst, smul_add, smul_smul, hc, hc']
  rw [drift_eq gf m (h / 2), drift_eq gf m (h / 2), drift_eq gf m h y]
  simp only [smul_sub]
  rw [show h • potG gf m y = (h / 2) • potG gf m y + (h / 2) • potG gf m y by rw [← add_smul, add_halves]]
  abel

namespace Pot

variable {f : E → ℝ} {gf : E → E} {ℓ Lf m Λf Λθf K : ℝ} (P : Pot f gf ℓ Lf m Λf Λθf K)
include P

theorem continuous_kstep2 (h ν : ℝ) : Continuous fun p : E × (E × E) => kstep2 gf m h ν p.1 p.2 := by
  have hk := P.continuous_kstep h ν
  exact hk.comp ((hk.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
    (continuous_snd.comp continuous_snd))

theorem continuous_pstep (h ν : ℝ) : Continuous fun p : (E × E) × (E × E) => pstep gf m h ν p.1 p.2 := by
  have hk := P.continuous_kstep h ν
  have hk2 := P.continuous_kstep2 (h / 2) ν
  have hr : Continuous (rotFst (E := E)) := by unfold rotFst; fun_prop
  exact (hk.comp ((continuous_fst.comp continuous_fst).prodMk (hr.comp continuous_snd))).prodMk
    (hk2.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

theorem rcontr_kstep2 {h : ℝ} (ν : ℝ) (h0 : 0 < h) (hL : h * (Lf + m) ≤ 1) (hm1 : h * m < 1) :
    RContr (kstep2 gf m h ν) ((1 - h * m) ^ 2) where
  meas := (P.continuous_kstep2 h ν).measurable
  ρ_pos := by
    have : 0 < 1 - h * m := by linarith
    positivity
  ρ_lt := by
    have hm := mul_pos h0 P.m_pos
    nlinarith
  lip := fun ξ a b => by
    have r := P.rcontr ν h0 hL hm1
    have h1 := r.lip ξ.2 (kstep gf m h ν a ξ.1) (kstep gf m h ν b ξ.1)
    have h2 := r.lip ξ.1 a b
    have hρ : 0 ≤ 1 - h * m := by linarith
    calc ‖kstep2 gf m h ν a ξ - kstep2 gf m h ν b ξ‖
        ≤ (1 - h * m) * ‖kstep gf m h ν a ξ.1 - kstep gf m h ν b ξ.1‖ := h1
      _ ≤ (1 - h * m) * ((1 - h * m) * ‖a - b‖) := mul_le_mul_of_nonneg_left h2 hρ
      _ = (1 - h * m) ^ 2 * ‖a - b‖ := by ring

omit [BorelSpace E] in
theorem half_step {h : ℝ} (h0 : 0 < h) (hL : h * (Lf + m) ≤ 1) (hm1 : h * m < 1) :
    0 < h / 2 ∧ h / 2 * (Lf + m) ≤ 1 ∧ h / 2 * m < 1 := by
  have hLm : 0 ≤ h * (Lf + m) := mul_nonneg h0.le (by linarith [P.Lf_pos, P.m_pos])
  have hm := mul_pos h0 P.m_pos
  refine ⟨by positivity, by linarith, by linarith⟩

/-- The pair map is a random `(1 - hm/2)`-contraction for the sup norm of `E × E`. -/
theorem rcontr_pstep {h : ℝ} (ν : ℝ) (h0 : 0 < h) (hL : h * (Lf + m) ≤ 1) (hm1 : h * m < 1) :
    RContr (pstep gf m h ν) (1 - h * m / 2) where
  meas := (P.continuous_pstep h ν).measurable
  ρ_pos := by linarith
  ρ_lt := by have := mul_pos h0 P.m_pos; linarith
  lip := fun ξ a b => by
    obtain ⟨hh2, hL2, hm2⟩ := P.half_step h0 hL hm1
    have r1 := P.rcontr ν h0 hL hm1
    have r2 := P.rcontr_kstep2 ν hh2 hL2 hm2
    have hm := mul_pos h0 P.m_pos
    have h01 : 0 ≤ 1 - h * m / 2 := by linarith
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · have e1 : ‖a.1 - b.1‖ ≤ ‖a - b‖ := norm_fst_le (a - b)
      calc ‖(pstep gf m h ν a ξ - pstep gf m h ν b ξ).1‖
          = ‖kstep gf m h ν a.1 (rotFst ξ) - kstep gf m h ν b.1 (rotFst ξ)‖ := rfl
        _ ≤ (1 - h * m) * ‖a.1 - b.1‖ := r1.lip _ _ _
        _ ≤ (1 - h * m / 2) * ‖a - b‖ := by nlinarith [norm_nonneg (a.1 - b.1)]
    · have e2 : ‖a.2 - b.2‖ ≤ ‖a - b‖ := norm_snd_le (a - b)
      have e : 1 - h / 2 * m = 1 - h * m / 2 := by ring
      have h02 : (1 - h * m / 2) ^ 2 ≤ 1 - h * m / 2 := by nlinarith
      calc ‖(pstep gf m h ν a ξ - pstep gf m h ν b ξ).2‖
          = ‖kstep2 gf m (h / 2) ν a.2 ξ - kstep2 gf m (h / 2) ν b.2 ξ‖ := rfl
        _ ≤ (1 - h / 2 * m) ^ 2 * ‖a.2 - b.2‖ := r2.lip _ _ _
        _ ≤ (1 - h * m / 2) * ‖a - b‖ := by
            rw [e]
            nlinarith [norm_nonneg (a.2 - b.2), mul_le_mul_of_nonneg_left e2 h01,
              mul_le_mul_of_nonneg_right h02 (norm_nonneg (a.2 - b.2))]

theorem sq_norm_pstep0_le {h ν : ℝ} (h0 : 0 < h) (hν : 0 ≤ ν) (hL : h * (Lf + m) ≤ 1) (hm1 : h * m < 1)
    (ξ : E × E) :
    ‖pstep gf m h ν 0 ξ‖ ^ 2 ≤ (3 * ‖drift gf m h 0‖ ^ 2 + 12 * ‖drift gf m (h / 2) 0‖ ^ 2) +
      21 * h * ν * ‖ξ.1‖ ^ 2 + 15 * h * ν * ‖ξ.2‖ ^ 2 := by
  obtain ⟨hh2, hL2, -⟩ := P.half_step h0 hL hm1
  have h1 := P.sq_norm_kstep_le h0 hν hL 0 (rotFst ξ)
  have h2 := P.sq_norm_kstep_le hh2 hν hL2 (kstep gf m (h / 2) ν 0 ξ.1) ξ.2
  have h3 := P.sq_norm_kstep_le hh2 hν hL2 0 ξ.1
  have hr := norm_rotFst_le ξ
  have hr2 : ‖rotFst ξ‖ ^ 2 ≤ 2 * ‖ξ.1‖ ^ 2 + 2 * ‖ξ.2‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hr 2
    nlinarith [sq_nonneg (‖ξ.1‖ - ‖ξ.2‖)]
  have hp := sq_norm_prod_le (pstep gf m h ν 0 ξ)
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h1 h3
  have hhν : 0 ≤ h * ν := mul_nonneg h0.le hν
  change ‖pstep gf m h ν 0 ξ‖ ^ 2 ≤ _ at hp
  have hp1 : ‖(pstep gf m h ν 0 ξ).1‖ ^ 2 ≤ 3 * ‖drift gf m h 0‖ ^ 2 + 6 * h * ν * ‖rotFst ξ‖ ^ 2 := h1
  have hp2 : ‖(pstep gf m h ν 0 ξ).2‖ ^ 2 ≤ 3 * ‖drift gf m (h / 2) 0‖ ^ 2 +
      3 * ‖kstep gf m (h / 2) ν 0 ξ.1‖ ^ 2 + 6 * (h / 2) * ν * ‖ξ.2‖ ^ 2 := h2
  nlinarith [mul_le_mul_of_nonneg_left hr2 hhν]

theorem integrable_sq_pstep0 {h ν : ℝ} (h0 : 0 < h) (hν : 0 ≤ ν) (hL : h * (Lf + m) ≤ 1) (hm1 : h * m < 1) :
    Integrable (fun ξ : E × E => ‖pstep gf m h ν 0 ξ‖ ^ 2) ((stdGaussian E).prod (stdGaussian E)) :=
  integrable_prod_quad (integrable_norm_pow_std 2) (integrable_norm_pow_std 2)
    (((P.continuous_pstep h ν).comp (continuous_const.prodMk continuous_id)).norm.pow 2).aestronglyMeasurable
    _ _ _ fun ξ => by
      rw [abs_of_nonneg (by positivity)]
      exact P.sq_norm_pstep0_le h0 hν hL hm1 ξ

/-- The invariant law of the pair map. -/
theorem exists_inv_pair {h : ℝ} (ν : ℝ) (h0 : 0 < h) (hν : 0 ≤ ν) (hL : h * (Lf + m) ≤ 1) (hm1 : h * m < 1) :
    ∃ μ : Measure (E × E), IsProbabilityMeasure μ ∧
      Invariant (pstep gf m h ν) ((stdGaussian E).prod (stdGaussian E)) μ ∧ Integrable (fun a => ‖a‖ ^ 2) μ :=
  (P.rcontr_pstep ν h0 hL hm1).exists_invariant _ (P.integrable_sq_pstep0 h0 hν hL hm1)
    (integrable_of_integrable_sq
      ((P.continuous_pstep h ν).comp (continuous_const.prodMk continuous_id)).norm.aestronglyMeasurable
      (P.integrable_sq_pstep0 h0 hν hL hm1))

omit P in
theorem map_rotFst : ((stdGaussian E).prod (stdGaussian E)).map rotFst = stdGaussian E := by
  have hc : (1 / √2 : ℝ) ^ 2 + (1 / √2) ^ 2 = 1 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h1 := (measurePreserving_rotPair (E := E) hc).map_eq
  have e : (rotFst : E × E → E) = Prod.fst ∘ rotPair (1 / √2) (1 / √2) := rfl
  rw [e, ← Measure.map_map measurable_fst (measurable_rotPair _ _), h1, Measure.map_fst_prod, measure_univ,
    one_smul]

/-- The first marginal of an invariant law of the pair map is invariant for the step `h`. -/
theorem invariant_fst_pair {h ν : ℝ} {μ : Measure (E × E)} [IsProbabilityMeasure μ]
    (hμ : Invariant (pstep gf m h ν) ((stdGaussian E).prod (stdGaussian E)) μ) :
    Invariant (kstep gf m h ν) (stdGaussian E) (μ.map Prod.fst) := by
  unfold Invariant at hμ ⊢
  have hF := (P.continuous_pstep h ν).measurable
  have hk := (P.continuous_kstep h ν).measurable
  have hr : Measurable (rotFst (E := E)) := by unfold rotFst; fun_prop
  calc ((μ.map Prod.fst).prod (stdGaussian E)).map (fun p => kstep gf m h ν p.1 p.2)
      = ((μ.map Prod.fst).prod (((stdGaussian E).prod (stdGaussian E)).map rotFst)).map
          (fun p => kstep gf m h ν p.1 p.2) := by rw [map_rotFst]
    _ = ((μ.prod ((stdGaussian E).prod (stdGaussian E))).map (Prod.map Prod.fst rotFst)).map
          (fun p => kstep gf m h ν p.1 p.2) := by rw [Measure.map_prod_map _ _ measurable_fst hr]
    _ = (μ.prod ((stdGaussian E).prod (stdGaussian E))).map (fun p => (pstep gf m h ν p.1 p.2).1) := by
        rw [Measure.map_map hk (measurable_fst.prodMap hr)]
        rfl
    _ = ((μ.prod ((stdGaussian E).prod (stdGaussian E))).map (fun p => pstep gf m h ν p.1 p.2)).map
          Prod.fst := by
        rw [Measure.map_map measurable_fst hF]
        rfl
    _ = μ.map Prod.fst := by rw [hμ]

/-- The second marginal of an invariant law of the pair map is invariant for two steps `h/2`. -/
theorem invariant_snd_pair {h ν : ℝ} {μ : Measure (E × E)} [IsProbabilityMeasure μ]
    (hμ : Invariant (pstep gf m h ν) ((stdGaussian E).prod (stdGaussian E)) μ) :
    Invariant (kstep2 gf m (h / 2) ν) ((stdGaussian E).prod (stdGaussian E)) (μ.map Prod.snd) := by
  unfold Invariant at hμ ⊢
  have hF := (P.continuous_pstep h ν).measurable
  have hk2 := (P.continuous_kstep2 (h / 2) ν).measurable
  calc ((μ.map Prod.snd).prod ((stdGaussian E).prod (stdGaussian E))).map (fun p => kstep2 gf m (h / 2) ν p.1 p.2)
      = ((μ.map Prod.snd).prod (((stdGaussian E).prod (stdGaussian E)).map id)).map
          (fun p => kstep2 gf m (h / 2) ν p.1 p.2) := by rw [Measure.map_id]
    _ = ((μ.prod ((stdGaussian E).prod (stdGaussian E))).map (Prod.map Prod.snd id)).map
          (fun p => kstep2 gf m (h / 2) ν p.1 p.2) := by
        rw [Measure.map_prod_map _ _ measurable_snd measurable_id]
    _ = (μ.prod ((stdGaussian E).prod (stdGaussian E))).map (fun p => (pstep gf m h ν p.1 p.2).2) := by
        rw [Measure.map_map hk2 (measurable_snd.prodMap measurable_id)]
        rfl
    _ = ((μ.prod ((stdGaussian E).prod (stdGaussian E))).map (fun p => pstep gf m h ν p.1 p.2)).map
          Prod.snd := by
        rw [Measure.map_map measurable_snd hF]
        rfl
    _ = μ.map Prod.snd := by rw [hμ]

/-- An invariant law of one step is invariant for two steps. -/
theorem invariant_kstep2 {h ν : ℝ} {π : Measure E} [IsProbabilityMeasure π]
    (hπ : Invariant (kstep gf m h ν) (stdGaussian E) π) :
    Invariant (kstep2 gf m h ν) ((stdGaussian E).prod (stdGaussian E)) π := by
  unfold Invariant at hπ ⊢
  have hk := (P.continuous_kstep h ν).measurable
  have hk2 := (P.continuous_kstep2 h ν).measurable
  calc (π.prod ((stdGaussian E).prod (stdGaussian E))).map (fun p => kstep2 gf m h ν p.1 p.2)
      = (((π.prod (stdGaussian E)).prod (stdGaussian E)).map MeasurableEquiv.prodAssoc).map
          (fun p => kstep2 gf m h ν p.1 p.2) := by rw [Measure.prodAssoc_prod]
    _ = ((π.prod (stdGaussian E)).prod (stdGaussian E)).map
          (fun q => kstep gf m h ν (kstep gf m h ν q.1.1 q.1.2) q.2) := by
        rw [Measure.map_map hk2 MeasurableEquiv.prodAssoc.measurable]
        rfl
    _ = (((π.prod (stdGaussian E)).prod (stdGaussian E)).map
          (Prod.map (fun p => kstep gf m h ν p.1 p.2) id)).map (fun p => kstep gf m h ν p.1 p.2) := by
        rw [Measure.map_map hk (hk.prodMap measurable_id)]
        rfl
    _ = (((π.prod (stdGaussian E)).map (fun p => kstep gf m h ν p.1 p.2)).prod ((stdGaussian E).map id)).map
          (fun p => kstep gf m h ν p.1 p.2) := by rw [Measure.map_prod_map _ _ hk measurable_id]
    _ = π := by rw [hπ, Measure.map_id, hπ]

omit P in
theorem integrable_norm_map_fst {μ : Measure (E × E)} [IsProbabilityMeasure μ]
    (hμ2 : Integrable (fun a => ‖a‖ ^ 2) μ) : Integrable (fun a => ‖a‖) (μ.map Prod.fst) := by
  rw [integrable_map_measure continuous_norm.aestronglyMeasurable measurable_fst.aemeasurable]
  exact (integrable_norm_of_sq hμ2).mono' (continuous_norm.comp continuous_fst).aestronglyMeasurable
    (Eventually.of_forall fun p => by
      simp only [Function.comp_apply, norm_norm]
      exact norm_fst_le p)

omit P in
theorem integrable_norm_map_snd {μ : Measure (E × E)} [IsProbabilityMeasure μ]
    (hμ2 : Integrable (fun a => ‖a‖ ^ 2) μ) : Integrable (fun a => ‖a‖) (μ.map Prod.snd) := by
  rw [integrable_map_measure continuous_norm.aestronglyMeasurable measurable_snd.aemeasurable]
  exact (integrable_norm_of_sq hμ2).mono' (continuous_norm.comp continuous_snd).aestronglyMeasurable
    (Eventually.of_forall fun p => by
      simp only [Function.comp_apply, norm_norm]
      exact norm_snd_le p)

/-- The marginals of the invariant law of the pair map are the invariant laws at steps `h` and `h/2`. -/
theorem pair_marginals {h ν : ℝ} (h0 : 0 < h) (hL : h * (Lf + m) ≤ 1) (hm1 : h * m < 1)
    {μ : Measure (E × E)} [IsProbabilityMeasure μ]
    (hμ : Invariant (pstep gf m h ν) ((stdGaussian E).prod (stdGaussian E)) μ)
    (hμ2 : Integrable (fun a => ‖a‖ ^ 2) μ) {π₁ π₂ : Measure E} [IsProbabilityMeasure π₁]
    [IsProbabilityMeasure π₂] (h₁ : Invariant (kstep gf m h ν) (stdGaussian E) π₁)
    (h₁1 : Integrable (fun a => ‖a‖) π₁) (h₂ : Invariant (kstep gf m (h / 2) ν) (stdGaussian E) π₂)
    (h₂1 : Integrable (fun a => ‖a‖) π₂) : μ.map Prod.fst = π₁ ∧ μ.map Prod.snd = π₂ := by
  obtain ⟨hh2, hL2, hm2⟩ := P.half_step h0 hL hm1
  exact ⟨(P.rcontr ν h0 hL hm1).invariant_unique _ (P.invariant_fst_pair hμ) h₁
      (integrable_norm_map_fst hμ2) h₁1,
    (P.rcontr_kstep2 ν hh2 hL2 hm2).invariant_unique _ (P.invariant_snd_pair hμ) (P.invariant_kstep2 h₂)
      (integrable_norm_map_snd hμ2) h₂1⟩

/-- One coupled step from `(x, y)`: `E ‖x' - y₂‖² ≤ (1 - hm)‖x - y‖² + (h³/4) L ν Λθ + (1 + 1/(hm)) ‖R‖²` with
`‖R‖² ≤ (h⁴/8)(L² ‖∇U(y)‖² + ν² K²)`. -/
theorem pair_point {h ν : ℝ} (h0 : 0 < h) (hν : 0 ≤ ν) (hL : h * (Lf + m) ≤ 1) (hm1 : h * m < 1) (x y : E) :
    ∫ ξ, ‖(pstep gf m h ν (x, y) ξ).1 - (pstep gf m h ν (x, y) ξ).2‖ ^ 2
        ∂((stdGaussian E).prod (stdGaussian E)) ≤
      (1 - h * m) * ‖x - y‖ ^ 2 + h ^ 3 * (Lf + m) * ν * (Λθf + m * Module.finrank ℝ E) / 4 +
        (1 + 1 / (h * m)) * (h ^ 4 / 8 * ((Lf + m) ^ 2 * ‖potG gf m y‖ ^ 2 + ν ^ 2 * K ^ 2)) := by
  have hm := P.m_pos
  have hLf := P.Lf_pos
  have hhm : 0 < h * m := mul_pos h0 hm
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = √(h * ν) := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := by rw [hσ]; exact Real.sqrt_nonneg _
  have hσ2 : σ ^ 2 = h * ν := by rw [hσ, Real.sq_sqrt (mul_nonneg h0.le hν)]
  obtain ⟨z, hz⟩ : ∃ z, z = y - (h / 2) • potG gf m y := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = drift gf m h x - drift gf m h y := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : E → E, Z = fun ξ₁ => D + (h / 2) • (potG gf m (z + σ • ξ₁) - potG gf m y) :=
    ⟨_, rfl⟩
  -- the difference reads only `ξ₁`
  have e1 : (fun ξ : E × E => ‖(pstep gf m h ν (x, y) ξ).1 - (pstep gf m h ν (x, y) ξ).2‖ ^ 2) =
      fun ξ => ‖Z ξ.1‖ ^ 2 := by
    funext ξ
    rw [pstep_diff gf m h ν x y ξ, hZ, hD, hz, hσ]
  have e2 := integral_fun_fst (μ := stdGaussian E) (ν := stdGaussian E) (fun a => ‖Z a‖ ^ 2)
  simp only [probReal_univ, one_smul] at e2
  rw [e1, e2]
  -- the gradient along the fine noise
  have hG : Integrable (fun ξ => potG gf m (z + σ • ξ)) (stdGaussian E) := P.integrable_potG_comp z σ
  have hGc : Continuous fun ξ => potG gf m (z + σ • ξ) := P.continuous_potG.comp (by fun_prop)
  have hGl : ∀ ξ : E, ‖potG gf m (z + σ • ξ) - potG gf m z‖ ≤ (Lf + m) * σ * ‖ξ‖ := fun ξ => by
    have := P.potG_lip (z + σ • ξ) z
    rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hσ0, ← mul_assoc] at this
  have hGb : ∀ ξ : E, ‖potG gf m (z + σ • ξ)‖ ≤ ‖potG gf m z‖ + (Lf + m) * σ * ‖ξ‖ := fun ξ => by
    have h1 := norm_le_insert' (potG gf m (z + σ • ξ)) (potG gf m z)
    linarith [hGl ξ]
  have hG2 : Integrable (fun ξ => ‖potG gf m (z + σ • ξ)‖ ^ 2) (stdGaussian E) :=
    integrable_sq_of_le_lin hGc.aestronglyMeasurable _ _ hGb
  obtain ⟨Gm, hGm⟩ : ∃ Gm, Gm = ∫ ξ, potG gf m (z + σ • ξ) ∂stdGaussian E := ⟨_, rfl⟩
  -- `Z` and its square
  have hZi : Integrable Z (stdGaussian E) := by
    have : Integrable (fun ξ => D + (h / 2) • (potG gf m (z + σ • ξ) - potG gf m y)) (stdGaussian E) :=
      (integrable_const D).add ((hG.sub (integrable_const _)).smul (h / 2))
    rwa [hZ]
  have hZb : ∀ ξ, ‖Z ξ‖ ≤ (‖D‖ + h / 2 * (‖potG gf m z‖ + ‖potG gf m y‖)) + h / 2 * ((Lf + m) * σ) * ‖ξ‖ :=
    fun ξ => by
      simp only [hZ]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ h / 2)]
      have h1 := (norm_sub_le (potG gf m (z + σ • ξ)) (potG gf m y)).trans (add_le_add (hGb ξ) le_rfl)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ h / 2)
      linarith
  have hZ2 : Integrable (fun ξ => ‖Z ξ‖ ^ 2) (stdGaussian E) :=
    integrable_sq_of_le_lin hZi.aestronglyMeasurable _ _ hZb
  have hEZ : ∫ ξ, Z ξ ∂stdGaussian E = D + (h / 2) • (Gm - potG gf m y) := by
    have hs : Integrable (fun ξ => (h / 2) • (potG gf m (z + σ • ξ) - potG gf m y)) (stdGaussian E) :=
      (hG.sub (integrable_const _)).smul (h / 2)
    simp only [hZ]
    rw [integral_add (integrable_const D) hs, integral_smul, integral_sub hG (integrable_const _),
      integral_const, integral_const, ← hGm]
    simp
  have hpy := integral_sq_sub_eq' hZi hZ2 0
  simp only [sub_zero] at hpy
  rw [hpy, hEZ]
  -- the mean-zero part
  have e3 : (fun ξ => ‖Z ξ - (D + (h / 2) • (Gm - potG gf m y))‖ ^ 2) =
      fun ξ => (h / 2) ^ 2 * ‖potG gf m (z + σ • ξ) - Gm‖ ^ 2 := by
    funext ξ
    simp only [hZ]
    rw [show D + (h / 2) • (potG gf m (z + σ • ξ) - potG gf m y) - (D + (h / 2) • (Gm - potG gf m y)) =
      (h / 2) • (potG gf m (z + σ • ξ) - Gm) by rw [smul_sub, smul_sub, smul_sub]; abel,
      norm_smul, mul_pow, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ h / 2)]
  rw [e3, integral_const_mul]
  have hvar := integral_sq_sub_eq' hG hG2 (potG gf m z)
  rw [← hGm] at hvar
  have hGz2 : Integrable (fun ξ => ‖potG gf m (z + σ • ξ) - potG gf m z‖ ^ 2) (stdGaussian E) :=
    integrable_sq_of_le_lin (hGc.sub continuous_const).aestronglyMeasurable 0 ((Lf + m) * σ) (fun ξ => by
      rw [zero_add]; exact hGl ξ)
  have hc0 : 0 ≤ (Lf + m) * σ := by positivity
  have hGin : Integrable (fun ξ => ⟪potG gf m (z + σ • ξ), ξ⟫) (stdGaussian E) := by
    refine integrable_of_norm_le_poly (hGc.inner continuous_id).aestronglyMeasurable
      (‖potG gf m z‖ + (Lf + m) * σ) 2 fun ξ => ?_
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hn := norm_nonneg ξ
    have ha := norm_nonneg (potG gf m z)
    have h1 := mul_le_mul_of_nonneg_right (hGb ξ) hn
    nlinarith [mul_nonneg ha hn, mul_nonneg hc0 hn, mul_nonneg (mul_nonneg ha hn) hn]
  have hcoc : ∫ ξ, ‖potG gf m (z + σ • ξ) - potG gf m z‖ ^ 2 ∂stdGaussian E ≤
      (Lf + m) * σ * ∫ ξ, ⟪potG gf m (z + σ • ξ), ξ⟫ ∂stdGaussian E := by
    have hr : Integrable (fun ξ => (Lf + m) * σ * (⟪potG gf m (z + σ • ξ), ξ⟫ - ⟪potG gf m z, ξ⟫))
        (stdGaussian E) := (hGin.sub (integrable_inner_std _)).const_mul _
    calc ∫ ξ, ‖potG gf m (z + σ • ξ) - potG gf m z‖ ^ 2 ∂stdGaussian E
        ≤ ∫ ξ, (Lf + m) * σ * (⟪potG gf m (z + σ • ξ), ξ⟫ - ⟪potG gf m z, ξ⟫) ∂stdGaussian E := by
          refine integral_mono hGz2 hr fun ξ => ?_
          have := P.cocoerciveU (z + σ • ξ) z
          rw [add_sub_cancel_left, real_inner_smul_right, inner_sub_left] at this
          linarith
      _ = (Lf + m) * σ * ∫ ξ, ⟪potG gf m (z + σ • ξ), ξ⟫ ∂stdGaussian E := by
          rw [integral_const_mul, integral_sub hGin (integrable_inner_std _), integral_inner_std, sub_zero]
  have hst := P.steinU z hσ0
  have hM : ∫ ξ, ‖potG gf m (z + σ • ξ) - Gm‖ ^ 2 ∂stdGaussian E ≤
      (Lf + m) * (h * ν) * (Λθf + m * Module.finrank ℝ E) := by
    have h1 : 0 ≤ ‖Gm - potG gf m z‖ ^ 2 := sq_nonneg _
    have h2 := mul_le_mul_of_nonneg_left hst hc0
    rw [← hσ2]
    nlinarith
  -- the deterministic part
  have hR : ‖(h / 2) • (Gm - potG gf m y)‖ ≤ h ^ 2 / 4 * (ν * K + (Lf + m) * ‖potG gf m y‖) := by
    have hb := P.biasU z σ
    rw [← hGm, hσ2] at hb
    have hzy0 : ‖z - y‖ = h / 2 * ‖potG gf m y‖ := by
      rw [hz, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ h / 2)]
    have hzy := P.potG_lip z y
    rw [hzy0] at hzy
    have htri : ‖Gm - potG gf m y‖ ≤ ‖Gm - potG gf m z‖ + ‖potG gf m z - potG gf m y‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ h / 2)]
    have : ‖Gm - potG gf m y‖ ≤ h * ν / 2 * K + (Lf + m) * (h / 2 * ‖potG gf m y‖) := by linarith
    calc h / 2 * ‖Gm - potG gf m y‖ ≤ h / 2 * (h * ν / 2 * K + (Lf + m) * (h / 2 * ‖potG gf m y‖)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = h ^ 2 / 4 * (ν * K + (Lf + m) * ‖potG gf m y‖) := by ring
  have hR2 : ‖(h / 2) • (Gm - potG gf m y)‖ ^ 2 ≤
      h ^ 4 / 8 * ((Lf + m) ^ 2 * ‖potG gf m y‖ ^ 2 + ν ^ 2 * K ^ 2) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hR 2
    nlinarith [mul_nonneg (pow_nonneg h0.le 4) (sq_nonneg (ν * K - (Lf + m) * ‖potG gf m y‖))]
  have hDb : ‖D‖ ≤ (1 - h * m) * ‖x - y‖ := by rw [hD]; exact P.drift_contract h0.le hL x y
  have hD2 : (1 + h * m) * ‖D‖ ^ 2 ≤ (1 - h * m) * ‖x - y‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hDb 2)
      (by positivity : (0 : ℝ) ≤ 1 + h * m)
    have h3 : 0 ≤ (1 - h * m) * ‖x - y‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h4 : (1 + h * m) * (1 - h * m) ≤ 1 := by nlinarith
    have h2 : (1 + h * m) * ((1 - h * m) * ‖x - y‖) ^ 2 ≤ (1 - h * m) * ‖x - y‖ ^ 2 :=
      calc (1 + h * m) * ((1 - h * m) * ‖x - y‖) ^ 2 =
            ((1 + h * m) * (1 - h * m)) * ((1 - h * m) * ‖x - y‖ ^ 2) := by ring
        _ ≤ 1 * ((1 - h * m) * ‖x - y‖ ^ 2) := mul_le_mul_of_nonneg_right h4 h3
        _ = _ := one_mul _
    linarith
  have hY := young_sq D ((h / 2) • (Gm - potG gf m y)) hhm
  have hc : 0 ≤ 1 + 1 / (h * m) := by positivity
  have hY2 := mul_le_mul_of_nonneg_left hR2 hc
  have hM' := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ (h / 2) ^ 2)
  have e4 : (h / 2) ^ 2 * ((Lf + m) * (h * ν) * (Λθf + m * Module.finrank ℝ E)) =
      h ^ 3 * (Lf + m) * ν * (Λθf + m * Module.finrank ℝ E) / 4 := by ring
  linarith

/-- The dyadic bound: `‖m_h - m_{h/2}‖² ≤ h² S(h)` for the means of the invariant laws at steps `h` and `h/2`. -/
theorem dyadic {h ν : ℝ} (h0 : 0 < h) (hν : 0 ≤ ν) (hL : h * (Lf + m) ≤ 1) (hm1 : h * m < 1)
    {π₁ π₂ : Measure E} [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (h₁ : Invariant (kstep gf m h ν) (stdGaussian E) π₁) (h₁2 : Integrable (fun a => ‖a‖ ^ 2) π₁)
    (h₂ : Invariant (kstep gf m (h / 2) ν) (stdGaussian E) π₂) (h₂2 : Integrable (fun a => ‖a‖ ^ 2) π₂) :
    ‖∫ x, x ∂π₁ - ∫ x, x ∂π₂‖ ^ 2 ≤
      h ^ 2 * dyS (Lf + m) m ν (Λf + m * Module.finrank ℝ E) (Λθf + m * Module.finrank ℝ E) K h := by
  obtain ⟨hh2, hL2, -⟩ := P.half_step h0 hL hm1
  have hm := P.m_pos
  have hLf := P.Lf_pos
  have hhm : 0 < h * m := mul_pos h0 hm
  obtain ⟨μ, hμp, hμ, hμ2⟩ := P.exists_inv_pair ν h0 hν hL hm1
  obtain ⟨e₁, e₂⟩ := P.pair_marginals h0 hL hm1 hμ hμ2 h₁ (integrable_norm_of_sq h₁2) h₂
    (integrable_norm_of_sq h₂2)
  have hn := integrable_norm_of_sq hμ2
  have hp1 : Integrable (fun p : E × E => p.1) μ :=
    hn.mono' measurable_fst.aestronglyMeasurable (Eventually.of_forall fun p => norm_fst_le p)
  have hp2 : Integrable (fun p : E × E => p.2) μ :=
    hn.mono' measurable_snd.aestronglyMeasurable (Eventually.of_forall fun p => norm_snd_le p)
  have hmean : ∫ x, x ∂π₁ - ∫ x, x ∂π₂ = ∫ p, (p.1 - p.2) ∂μ := by
    rw [← e₁, ← e₂, integral_map (f := fun x : E => x) measurable_fst.aemeasurable aestronglyMeasurable_id,
      integral_map (f := fun x : E => x) measurable_snd.aemeasurable aestronglyMeasurable_id, integral_sub hp1 hp2]
  have hdb : ∀ p : E × E, ‖p.1 - p.2‖ ^ 2 ≤ 4 * ‖p‖ ^ 2 := fun p => by
    have h1 := sq_norm_sub_le p.1 p.2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2
    linarith
  have hd2 : Integrable (fun p : E × E => ‖p.1 - p.2‖ ^ 2) μ :=
    integrable_quad hμ2 ((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable 0 4 fun p => by
      rw [abs_of_nonneg (by positivity), zero_add]; exact hdb p
  have hpy := integral_sq_sub_eq' (Z := fun p : E × E => p.1 - p.2) (hp1.sub hp2) hd2 0
  simp only [sub_zero] at hpy
  have hJ : ‖∫ p, (p.1 - p.2) ∂μ‖ ^ 2 ≤ ∫ p, ‖p.1 - p.2‖ ^ 2 ∂μ := by
    rw [hpy]
    exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
  rw [hmean]
  refine hJ.trans ?_
  -- the invariance of the pair law
  have hF := (P.continuous_pstep h ν).measurable
  have hsq := (P.rcontr_pstep ν h0 hL hm1).integrable_sq_comp hμ2 (P.integrable_sq_pstep0 h0 hν hL hm1)
  have hi : Integrable (fun p : (E × E) × (E × E) =>
      ‖(pstep gf m h ν p.1 p.2).1 - (pstep gf m h ν p.1 p.2).2‖ ^ 2)
        (μ.prod ((stdGaussian E).prod (stdGaussian E))) :=
    Integrable.mono' (hsq.const_mul 4)
      ((((continuous_fst.sub continuous_snd).comp (P.continuous_pstep h ν)).norm.pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact hdb _)
  have hinv : ∫ p, ‖p.1 - p.2‖ ^ 2 ∂μ =
      ∫ p, ∫ ξ, ‖(pstep gf m h ν p ξ).1 - (pstep gf m h ν p ξ).2‖ ^ 2
        ∂((stdGaussian E).prod (stdGaussian E)) ∂μ :=
    integral_invariant (G := fun p : E × E => ‖p.1 - p.2‖ ^ 2) hF hμ
      ((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable hi
  -- the pointwise bound, integrated
  have hgm : AEStronglyMeasurable (fun x => ‖potG gf m x‖ ^ 2) (μ.map Prod.snd) :=
    (P.continuous_potG.norm.pow 2).aestronglyMeasurable
  have hg2 : Integrable (fun p : E × E => ‖potG gf m p.2‖ ^ 2) μ := by
    have := P.integrable_sq_potG h₂2
    rw [← e₂, integrable_map_measure hgm
      measurable_snd.aemeasurable] at this
    exact this
  have hM2 : ∫ p, ‖potG gf m p.2‖ ^ 2 ∂μ = ∫ y, ‖potG gf m y‖ ^ 2 ∂π₂ := by
    rw [← e₂, integral_map measurable_snd.aemeasurable hgm]
  have hR1 : Integrable (fun p : E × E => (1 - h * m) * ‖p.1 - p.2‖ ^ 2 +
      h ^ 3 * (Lf + m) * ν * (Λθf + m * Module.finrank ℝ E) / 4) μ := (hd2.const_mul _).add (integrable_const _)
  have hR2 : Integrable (fun p : E × E => (1 + 1 / (h * m)) *
      (h ^ 4 / 8 * ((Lf + m) ^ 2 * ‖potG gf m p.2‖ ^ 2 + ν ^ 2 * K ^ 2))) μ :=
    (((hg2.const_mul _).add (integrable_const _)).const_mul _).const_mul _
  have hR3 : Integrable (fun p : E × E => (Lf + m) ^ 2 * ‖potG gf m p.2‖ ^ 2) μ := hg2.const_mul _
  have hmono : ∫ p, ∫ ξ, ‖(pstep gf m h ν p ξ).1 - (pstep gf m h ν p ξ).2‖ ^ 2
        ∂((stdGaussian E).prod (stdGaussian E)) ∂μ ≤
      ∫ p, ((1 - h * m) * ‖p.1 - p.2‖ ^ 2 + h ^ 3 * (Lf + m) * ν * (Λθf + m * Module.finrank ℝ E) / 4 +
        (1 + 1 / (h * m)) * (h ^ 4 / 8 * ((Lf + m) ^ 2 * ‖potG gf m p.2‖ ^ 2 + ν ^ 2 * K ^ 2))) ∂μ :=
    integral_mono hi.integral_prod_left (hR1.add hR2) fun p => P.pair_point h0 hν hL hm1 p.1 p.2
  have heqR : ∫ p, ((1 - h * m) * ‖p.1 - p.2‖ ^ 2 + h ^ 3 * (Lf + m) * ν * (Λθf + m * Module.finrank ℝ E) / 4 +
        (1 + 1 / (h * m)) * (h ^ 4 / 8 * ((Lf + m) ^ 2 * ‖potG gf m p.2‖ ^ 2 + ν ^ 2 * K ^ 2))) ∂μ =
      (1 - h * m) * ∫ p, ‖p.1 - p.2‖ ^ 2 ∂μ + h ^ 3 * (Lf + m) * ν * (Λθf + m * Module.finrank ℝ E) / 4 +
        (1 + 1 / (h * m)) * (h ^ 4 / 8 * ((Lf + m) ^ 2 * ∫ y, ‖potG gf m y‖ ^ 2 ∂π₂ + ν ^ 2 * K ^ 2)) := by
    rw [integral_add hR1 hR2, integral_add (hd2.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, integral_const_mul, integral_const_mul, integral_add hR3 (integrable_const _),
      integral_const_mul, integral_const, hM2]
    simp only [probReal_univ, smul_eq_mul, one_mul]
  have hfin := (hinv.trans_le hmono).trans_eq heqR
  -- the moment bound at `h/2`
  have hmom := P.moment hh2 hν hL2 h₂ h₂2
  have e5 : 1 - h / 2 * (Lf + m) / 2 = 1 - h * (Lf + m) / 4 := by ring
  rw [e5] at hmom
  have hc4 : 0 < 1 - h * (Lf + m) / 4 := by linarith
  have hM₂ : ∫ y, ‖potG gf m y‖ ^ 2 ∂π₂ ≤ ν * (Λf + m * Module.finrank ℝ E) / (1 - h * (Lf + m) / 4) := by
    rw [le_div_iff₀ hc4]; linarith
  have hB := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hM₂
    (sq_nonneg (Lf + m))) (le_refl (ν ^ 2 * K ^ 2))) (by positivity : (0 : ℝ) ≤ h ^ 4 / 8)
  have hB' := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 1 + 1 / (h * m))
  have heq : h * m * (h ^ 2 * dyS (Lf + m) m ν (Λf + m * Module.finrank ℝ E) (Λθf + m * Module.finrank ℝ E) K h) =
      h ^ 3 * (Lf + m) * ν * (Λθf + m * Module.finrank ℝ E) / 4 +
      (1 + 1 / (h * m)) * (h ^ 4 / 8 * ((Lf + m) ^ 2 * (ν * (Λf + m * Module.finrank ℝ E) /
        (1 - h * (Lf + m) / 4)) + ν ^ 2 * K ^ 2)) := by
    unfold dyS
    field_simp
    ring
  refine le_of_mul_le_mul_left ?_ hhm
  rw [heq]
  linarith

end Pot

end BcoDim.Oct30.Stage
