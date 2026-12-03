/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Stage.Item5.Pot
public import BcoDim.Oct30.Stage.Item5.Cftp

@[expose] public section

/-!
# Item 5 of Lemma 5.6 of the paper: the Gaussian ULA kernel and its invariant laws

The kernel `Q_h : x ↦ T_h(x) + √(2hν) ξ` (`kstep`) of a potential `U = f + (m/2)‖·‖²` with `Pot` hypotheses is a
random `(1 - hm)`-contraction for `h (L_f + m) ≤ 1` and `hm < 1` (`Pot.rcontr`), so it has an invariant probability
law with a second moment (`Pot.exists_inv`), unique among those with a first moment (`invariant_unique`).
Under such a law `μ`:

* The moment bound: `(1 - hL/2) E_μ ‖∇U‖² ≤ ν (Λ_f + mn)`, `L = L_f + m` (`Pot.moment`), from the descent
  `U(T_h x) ≤ U(x) - h(1 - hL/2)‖∇U(x)‖²` and the heat bound;
* the spread around the fixed point `x₀` of `T_h`: `(1 - (1 - hm)²) E_μ ‖x - x₀‖² ≤ 2hνn` (`Pot.var_le`);
* `E_μ ‖x - c‖² = E_μ ‖x - m_μ‖² + ‖m_μ - c‖²` (`integral_sq_sub_eq`).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BcoDim.Oct30.Stage

open BcoDim.Oct30.Count

section Gen

variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]

theorem abs_le_one_add_sq (t : ℝ) : |t| ≤ 1 + t ^ 2 := by
  nlinarith [abs_nonneg t, sq_abs t, sq_nonneg (|t| - 1)]

theorem integrable_of_integrable_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {u : α → ℝ} (hu : AEStronglyMeasurable u μ) (h2 : Integrable (fun a => u a ^ 2) μ) : Integrable u μ :=
  Integrable.mono' ((integrable_const 1).add h2) hu
    (Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact abs_le_one_add_sq (u a))

/-- A function bounded by a quadratic is integrable under a law with a second moment. -/
theorem integrable_quad {μ : Measure X} [IsProbabilityMeasure μ] (h2 : Integrable (fun a => ‖a‖ ^ 2) μ)
    {u : X → ℝ} (hu : AEStronglyMeasurable u μ) (A B : ℝ) (hb : ∀ x, |u x| ≤ A + B * ‖x‖ ^ 2) :
    Integrable u μ :=
  Integrable.mono' ((integrable_const A).add (h2.const_mul B)) hu
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb x)

/-- A function bounded by a quadratic in both coordinates is integrable under a product of laws with second
moments. -/
theorem integrable_prod_quad {Ξ : Type*} [NormedAddCommGroup Ξ] [MeasurableSpace Ξ] {μ : Measure X}
    {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ2 : Integrable (fun a => ‖a‖ ^ 2) μ)
    (hν2 : Integrable (fun a => ‖a‖ ^ 2) ν) {u : X × Ξ → ℝ} (hu : AEStronglyMeasurable u (μ.prod ν))
    (A B C : ℝ) (hb : ∀ p, |u p| ≤ A + B * ‖p.1‖ ^ 2 + C * ‖p.2‖ ^ 2) : Integrable u (μ.prod ν) :=
  Integrable.mono' (((integrable_const A).add ((hμ2.comp_fst ν).const_mul B)).add
    ((hν2.comp_snd μ).const_mul C)) hu
    (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hb p)

theorem integrable_norm_of_sq [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (h2 : Integrable (fun a => ‖a‖ ^ 2) μ) : Integrable (fun a => ‖a‖) μ :=
  integrable_of_integrable_sq continuous_norm.aestronglyMeasurable h2

omit [MeasurableSpace X] in
theorem sq_norm_prod_le {Y : Type*} [NormedAddCommGroup Y] (p : X × Y) : ‖p‖ ^ 2 ≤ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  rw [Prod.norm_def]
  rcases le_total ‖p.1‖ ‖p.2‖ with h | h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg ‖p.1‖]
  · rw [max_eq_left h]
    nlinarith [sq_nonneg ‖p.2‖]

end Gen

section GenE

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem kstep_sub (gf : E → E) (m h ν : ℝ) (x y ξ : E) :
    kstep gf m h ν x ξ - kstep gf m h ν y ξ = drift gf m h x - drift gf m h y := by
  unfold kstep
  abel

theorem integrable_id_of_sq {μ : Measure E} [IsProbabilityMeasure μ] (h2 : Integrable (fun a => ‖a‖ ^ 2) μ) :
    Integrable (fun a : E => a) μ :=
  (integrable_norm_iff aestronglyMeasurable_id).1 (integrable_norm_of_sq h2)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sq_norm_sub_le (a c : E) : ‖a - c‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
  have h1 := norm_sub_le a c
  have h3 : ‖a - c‖ ^ 2 ≤ (‖a‖ + ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖c‖)]

omit [MeasurableSpace E] [BorelSpace E] in
/-- `E ‖Z - c‖² = E ‖Z - E Z‖² + ‖E Z - c‖²`. -/
theorem integral_sq_sub_eq' {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {Z : α → E} (hZ : Integrable Z μ) (hZ2 : Integrable (fun a => ‖Z a‖ ^ 2) μ) (c : E) :
    ∫ a, ‖Z a - c‖ ^ 2 ∂μ = ∫ a, ‖Z a - ∫ b, Z b ∂μ‖ ^ 2 ∂μ + ‖(∫ b, Z b ∂μ) - c‖ ^ 2 := by
  set M := ∫ b, Z b ∂μ
  have hsq : Integrable (fun a => ‖Z a - M‖ ^ 2) μ :=
    Integrable.mono' ((hZ2.const_mul 2).add (integrable_const (2 * ‖M‖ ^ 2)))
      ((hZ.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2)
      (Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact sq_norm_sub_le (Z a) M)
  have e : (fun a => ‖Z a - c‖ ^ 2) = fun a => ‖Z a - M‖ ^ 2 + 2 * ⟪M - c, Z a - M⟫ + ‖M - c‖ ^ 2 := by
    funext a
    rw [show Z a - c = (Z a - M) + (M - c) by abel, norm_add_sq_real, real_inner_comm]
  rw [e]
  have hin : Integrable (fun a => ⟪M - c, Z a - M⟫) μ := (hZ.sub (integrable_const M)).const_inner (M - c)
  have h12 : Integrable (fun a => ‖Z a - M‖ ^ 2 + 2 * ⟪M - c, Z a - M⟫) μ := hsq.add (hin.const_mul 2)
  rw [integral_add h12 (integrable_const _), integral_add hsq (hin.const_mul 2), integral_const_mul,
    integral_const]
  have h0 : ∫ a, ⟪M - c, Z a - M⟫ ∂μ = 0 := by
    have hZM : Integrable (fun a => Z a - M) μ := hZ.sub (integrable_const M)
    rw [integral_inner hZM, integral_sub hZ (integrable_const M), integral_const]
    simp [M]
  rw [h0]
  simp

/-- `E ‖x - c‖² = E ‖x - m‖² + ‖m - c‖²` for the mean `m`. -/
theorem integral_sq_sub_eq {μ : Measure E} [IsProbabilityMeasure μ] (h2 : Integrable (fun a => ‖a‖ ^ 2) μ)
    (c : E) : ∫ x, ‖x - c‖ ^ 2 ∂μ = ∫ x, ‖x - ∫ y, y ∂μ‖ ^ 2 ∂μ + ‖(∫ y, y ∂μ) - c‖ ^ 2 :=
  integral_sq_sub_eq' (integrable_id_of_sq h2) h2 c

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem integrable_sq_sub {μ : Measure E} [IsProbabilityMeasure μ] (h2 : Integrable (fun a => ‖a‖ ^ 2) μ)
    (c : E) : Integrable (fun a => ‖a - c‖ ^ 2) μ := by
  refine integrable_quad h2 ((continuous_id.sub continuous_const).norm.pow 2).aestronglyMeasurable
    (2 * ‖c‖ ^ 2) 2 fun x => ?_
  rw [abs_of_nonneg (by positivity)]
  have := norm_sub_le x c
  have h3 : ‖x - c‖ ^ 2 ≤ (‖x‖ + ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
  nlinarith [sq_nonneg (‖x‖ - ‖c‖)]

end GenE

namespace Pot

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]
variable {f : E → ℝ} {gf : E → E} {ℓ Lf m Λf Λθf K : ℝ} (P : Pot f gf ℓ Lf m Λf Λθf K)
include P

theorem continuous_kstep (h ν : ℝ) : Continuous fun p : E × E => kstep gf m h ν p.1 p.2 := by
  have := P.continuous_drift h
  unfold kstep
  fun_prop

/-- The kernel is a random `(1 - hm)`-contraction. -/
theorem rcontr {h : ℝ} (ν : ℝ) (h0 : 0 < h) (hL : h * (Lf + m) ≤ 1) (hm1 : h * m < 1) :
    RContr (kstep gf m h ν) (1 - h * m) where
  meas := (P.continuous_kstep h ν).measurable
  ρ_pos := by linarith
  ρ_lt := by have := mul_pos h0 P.m_pos; linarith
  lip := fun ξ a b => by rw [kstep_sub]; exact P.drift_contract h0.le hL a b

theorem norm_kstep_le {h : ℝ} (ν : ℝ) (h0 : 0 < h) (hL : h * (Lf + m) ≤ 1) (x ξ : E) :
    ‖kstep gf m h ν x ξ‖ ≤ ‖drift gf m h 0‖ + ‖x‖ + √(2 * h * ν) * ‖ξ‖ := by
  have h1 : ‖kstep gf m h ν x ξ - kstep gf m h ν 0 ξ‖ ≤ (1 - h * m) * ‖x - 0‖ := by
    rw [kstep_sub]
    exact P.drift_contract h0.le hL x 0
  have hm := mul_pos h0 P.m_pos
  have h2 : ‖kstep gf m h ν 0 ξ‖ ≤ ‖drift gf m h 0‖ + √(2 * h * ν) * ‖ξ‖ := by
    unfold kstep
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h3 := norm_sub_norm_le (kstep gf m h ν x ξ) (kstep gf m h ν 0 ξ)
  rw [sub_zero] at h1
  have h4 : (1 - h * m) * ‖x‖ ≤ ‖x‖ := by nlinarith [mul_nonneg hm.le (norm_nonneg x)]
  linarith

theorem sq_norm_kstep_le {h ν : ℝ} (h0 : 0 < h) (hν : 0 ≤ ν) (hL : h * (Lf + m) ≤ 1) (x ξ : E) :
    ‖kstep gf m h ν x ξ‖ ^ 2 ≤ 3 * ‖drift gf m h 0‖ ^ 2 + 3 * ‖x‖ ^ 2 + 6 * h * ν * ‖ξ‖ ^ 2 := by
  have h1 := P.norm_kstep_le ν h0 hL x ξ
  have hs : √(2 * h * ν) ^ 2 = 2 * h * ν := Real.sq_sqrt (by positivity)
  have hk := norm_nonneg (kstep gf m h ν x ξ)
  have hc2 : (√(2 * h * ν) * ‖ξ‖) ^ 2 = 2 * h * ν * ‖ξ‖ ^ 2 := by rw [mul_pow, hs]
  have ha := norm_nonneg (drift gf m h 0)
  have hb := norm_nonneg x
  have hc : 0 ≤ √(2 * h * ν) * ‖ξ‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  calc ‖kstep gf m h ν x ξ‖ ^ 2 ≤ (‖drift gf m h 0‖ + ‖x‖ + √(2 * h * ν) * ‖ξ‖) ^ 2 :=
        pow_le_pow_left₀ hk h1 2
    _ ≤ 3 * ‖drift gf m h 0‖ ^ 2 + 3 * ‖x‖ ^ 2 + 3 * (√(2 * h * ν) * ‖ξ‖) ^ 2 := by
        nlinarith [sq_nonneg (‖drift gf m h 0‖ - ‖x‖), sq_nonneg (‖x‖ - √(2 * h * ν) * ‖ξ‖),
          sq_nonneg (‖drift gf m h 0‖ - √(2 * h * ν) * ‖ξ‖)]
    _ = _ := by rw [hc2]; ring

omit P in
theorem integrable_sq_kstep0 (h ν : ℝ) :
    Integrable (fun ξ => ‖kstep gf m h ν 0 ξ‖ ^ 2) (stdGaussian E) :=
  (integral_norm_add_smul_std (E := E) (drift gf m h 0) √(2 * h * ν)).1

theorem integrable_kstep0 (h ν : ℝ) : Integrable (fun ξ => ‖kstep gf m h ν 0 ξ‖) (stdGaussian E) :=
  integrable_of_integrable_sq
    ((P.continuous_kstep h ν).comp (continuous_const.prodMk continuous_id)).norm.aestronglyMeasurable
    (integrable_sq_kstep0 (gf := gf) (m := m) h ν)

/-- The invariant law for the kernel: an invariant probability law with a second moment. -/
theorem exists_inv {h : ℝ} (ν : ℝ) (h0 : 0 < h) (hL : h * (Lf + m) ≤ 1) (hm1 : h * m < 1) :
    ∃ μ : Measure E, IsProbabilityMeasure μ ∧ Invariant (kstep gf m h ν) (stdGaussian E) μ ∧
      Integrable (fun a => ‖a‖ ^ 2) μ :=
  (P.rcontr ν h0 hL hm1).exists_invariant _ (integrable_sq_kstep0 (gf := gf) (m := m) h ν) (P.integrable_kstep0 h ν)

theorem integrable_potU {μ : Measure E} [IsProbabilityMeasure μ] (h2 : Integrable (fun a => ‖a‖ ^ 2) μ) :
    Integrable (potU f m) μ := by
  refine integrable_quad h2 P.continuous_potU.aestronglyMeasurable (|f 0| + ℓ) (ℓ + m / 2) fun x => ?_
  have h1 := P.abs_potU_le x
  have h3 := abs_le_one_add_sq ‖x‖
  rw [abs_of_nonneg (norm_nonneg x)] at h3
  have := P.hℓ
  nlinarith

theorem integrable_sq_potG {μ : Measure E} [IsProbabilityMeasure μ] (h2 : Integrable (fun a => ‖a‖ ^ 2) μ) :
    Integrable (fun x => ‖potG gf m x‖ ^ 2) μ := by
  refine integrable_quad h2 (P.continuous_potG.norm.pow 2).aestronglyMeasurable (2 * ℓ ^ 2) (2 * m ^ 2)
    fun x => ?_
  rw [abs_of_nonneg (by positivity)]
  have h1 := P.norm_potG_le x
  have := P.hℓ
  have hm := P.m_pos
  have h3 : ‖potG gf m x‖ ^ 2 ≤ (ℓ + m * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (ℓ - m * ‖x‖)]

/-- The moment bound: `(1 - hL/2) E_μ ‖∇U‖² ≤ ν (Λ_f + mn)` under an invariant law with a second moment. -/
theorem moment {h ν : ℝ} (h0 : 0 < h) (hν : 0 ≤ ν) (hL : h * (Lf + m) ≤ 1) {μ : Measure E}
    [IsProbabilityMeasure μ] (hμ : Invariant (kstep gf m h ν) (stdGaussian E) μ)
    (h2 : Integrable (fun a => ‖a‖ ^ 2) μ) :
    (1 - h * (Lf + m) / 2) * ∫ x, ‖potG gf m x‖ ^ 2 ∂μ ≤ ν * (Λf + m * Module.finrank ℝ E) := by
  have hσ2 : √(2 * h * ν) ^ 2 = 2 * h * ν := Real.sq_sqrt (by positivity)
  have hpt : ∀ x, ∫ ξ, potU f m (kstep gf m h ν x ξ) ∂stdGaussian E ≤
      potU f m x - h * (1 - h * (Lf + m) / 2) * ‖potG gf m x‖ ^ 2 +
        h * ν * (Λf + m * Module.finrank ℝ E) := by
    intro x
    have e1 := P.heatU (drift gf m h x) √(2 * h * ν)
    have e2 := P.descentU x (drift gf m h x)
    have hy : drift gf m h x - x = -(h • potG gf m x) := by rw [drift_eq]; abel
    rw [hy, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos h0, mul_pow] at e2
    rw [hσ2] at e1
    change ∫ ξ, potU f m (drift gf m h x + √(2 * h * ν) • ξ) ∂stdGaussian E ≤ _
    nlinarith [e1, e2]
  have hU := P.integrable_potU h2
  have hg2 := P.integrable_sq_potG h2
  have hUk : Integrable (fun p : E × E => potU f m (kstep gf m h ν p.1 p.2)) (μ.prod (stdGaussian E)) := by
    refine integrable_prod_quad h2 (integrable_norm_pow_std 2)
      (P.continuous_potU.comp (P.continuous_kstep h ν)).aestronglyMeasurable
      (|f 0| + ℓ + (ℓ + m / 2) * (3 * ‖drift gf m h 0‖ ^ 2)) (3 * (ℓ + m / 2)) (6 * h * ν * (ℓ + m / 2))
      fun p => ?_
    have h1 := P.abs_potU_le (kstep gf m h ν p.1 p.2)
    have h3 := abs_le_one_add_sq ‖kstep gf m h ν p.1 p.2‖
    rw [abs_of_nonneg (norm_nonneg _)] at h3
    have h4 := P.sq_norm_kstep_le h0 hν hL p.1 p.2
    have := P.hℓ
    have hm := P.m_pos
    have h5 : (ℓ + m / 2) * ‖kstep gf m h ν p.1 p.2‖ ^ 2 ≤
        (ℓ + m / 2) * (3 * ‖drift gf m h 0‖ ^ 2 + 3 * ‖p.1‖ ^ 2 + 6 * h * ν * ‖p.2‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    nlinarith
  have hinv : ∫ x, potU f m x ∂μ = ∫ x, ∫ ξ, potU f m (kstep gf m h ν x ξ) ∂stdGaussian E ∂μ :=
    integral_invariant (P.continuous_kstep h ν).measurable hμ P.continuous_potU.aestronglyMeasurable hUk
  have hint : Integrable (fun x => potU f m x - h * (1 - h * (Lf + m) / 2) * ‖potG gf m x‖ ^ 2 +
      h * ν * (Λf + m * Module.finrank ℝ E)) μ :=
    (hU.sub (hg2.const_mul _)).add (integrable_const _)
  have hle : ∫ x, ∫ ξ, potU f m (kstep gf m h ν x ξ) ∂stdGaussian E ∂μ ≤
      ∫ x, (potU f m x - h * (1 - h * (Lf + m) / 2) * ‖potG gf m x‖ ^ 2 +
        h * ν * (Λf + m * Module.finrank ℝ E)) ∂μ :=
    integral_mono hUk.integral_prod_left hint hpt
  have hR : ∫ x, (potU f m x - h * (1 - h * (Lf + m) / 2) * ‖potG gf m x‖ ^ 2 +
        h * ν * (Λf + m * Module.finrank ℝ E)) ∂μ =
      ∫ x, potU f m x ∂μ - h * (1 - h * (Lf + m) / 2) * ∫ x, ‖potG gf m x‖ ^ 2 ∂μ +
        h * ν * (Λf + m * Module.finrank ℝ E) := by
    have hsub : Integrable (fun x => potU f m x - h * (1 - h * (Lf + m) / 2) * ‖potG gf m x‖ ^ 2) μ :=
      hU.sub (hg2.const_mul _)
    rw [integral_add hsub (integrable_const _), integral_sub hU (hg2.const_mul _), integral_const_mul,
      integral_const]
    simp
  rw [hR, ← hinv] at hle
  have e : h * ((1 - h * (Lf + m) / 2) * ∫ x, ‖potG gf m x‖ ^ 2 ∂μ) ≤
      h * (ν * (Λf + m * Module.finrank ℝ E)) := by
    nlinarith
  exact le_of_mul_le_mul_left e h0

/-- The spread of an invariant law around the fixed point `x₀` of the drift. -/
theorem var_le {h ν : ℝ} (h0 : 0 < h) (hν : 0 ≤ ν) (hL : h * (Lf + m) ≤ 1) {x₀ : E}
    (hx₀ : drift gf m h x₀ = x₀) {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Invariant (kstep gf m h ν) (stdGaussian E) μ) (h2 : Integrable (fun a => ‖a‖ ^ 2) μ) :
    (1 - (1 - h * m) ^ 2) * ∫ x, ‖x - x₀‖ ^ 2 ∂μ ≤ 2 * h * ν * Module.finrank ℝ E := by
  have hm := mul_pos h0 P.m_pos
  have hpt : ∀ x, ∫ ξ, ‖kstep gf m h ν x ξ - x₀‖ ^ 2 ∂stdGaussian E ≤
      (1 - h * m) ^ 2 * ‖x - x₀‖ ^ 2 + 2 * h * ν * Module.finrank ℝ E := by
    intro x
    have e : (fun ξ => ‖kstep gf m h ν x ξ - x₀‖ ^ 2) =
        fun ξ => ‖(drift gf m h x - x₀) + √(2 * h * ν) • ξ‖ ^ 2 := by
      funext ξ
      unfold kstep
      congr 2
      abel
    rw [e, (integral_norm_add_smul_std (E := E) (drift gf m h x - x₀) √(2 * h * ν)).2,
      Real.sq_sqrt (by positivity)]
    have hd : ‖drift gf m h x - x₀‖ ≤ (1 - h * m) * ‖x - x₀‖ := by
      conv_lhs => rw [← hx₀]
      exact P.drift_contract h0.le hL x x₀
    have := pow_le_pow_left₀ (norm_nonneg _) hd 2
    rw [mul_pow] at this
    linarith
  have hsq := integrable_sq_sub h2 x₀
  have hk : Integrable (fun p : E × E => ‖kstep gf m h ν p.1 p.2 - x₀‖ ^ 2) (μ.prod (stdGaussian E)) := by
    refine integrable_prod_quad h2 (integrable_norm_pow_std 2)
      (((P.continuous_kstep h ν).sub continuous_const).norm.pow 2).aestronglyMeasurable
      (6 * ‖drift gf m h 0‖ ^ 2 + 2 * ‖x₀‖ ^ 2) 6 (12 * h * ν) fun p => ?_
    rw [abs_of_nonneg (by positivity)]
    have h4 := P.sq_norm_kstep_le h0 hν hL p.1 p.2
    have h5 := sq_norm_sub_le (kstep gf m h ν p.1 p.2) x₀
    linarith
  have hinv : ∫ x, ‖x - x₀‖ ^ 2 ∂μ = ∫ x, ∫ ξ, ‖kstep gf m h ν x ξ - x₀‖ ^ 2 ∂stdGaussian E ∂μ :=
    integral_invariant (P.continuous_kstep h ν).measurable hμ
      ((continuous_id.sub continuous_const).norm.pow 2).aestronglyMeasurable hk
  have hint : Integrable (fun x => (1 - h * m) ^ 2 * ‖x - x₀‖ ^ 2 + 2 * h * ν * Module.finrank ℝ E) μ :=
    (hsq.const_mul _).add (integrable_const _)
  have hle : ∫ x, ∫ ξ, ‖kstep gf m h ν x ξ - x₀‖ ^ 2 ∂stdGaussian E ∂μ ≤
      ∫ x, ((1 - h * m) ^ 2 * ‖x - x₀‖ ^ 2 + 2 * h * ν * Module.finrank ℝ E) ∂μ :=
    integral_mono hk.integral_prod_left hint hpt
  rw [integral_add (hsq.const_mul _) (integrable_const _), integral_const_mul, integral_const, ← hinv] at hle
  simp only [probReal_univ, smul_eq_mul, one_mul] at hle
  linarith

end Pot

end BcoDim.Oct30.Stage
