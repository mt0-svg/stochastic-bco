/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Stage.Calib
public import BcoDim.PRun.Ref

@[expose] public section

/-!
# The moments of the calibration of a field step: (X1) to (X3)

The block term `A = ζ̄(b)² - C(w', b)²` of the calibration (`calA`) has `ζ̄` a function of the rounds `b 0, b 1` and
`C` one of `w'` and the rounds `b 2, b 3`, so its two parts are independent (`integral_mul_blk`).

* (X1) `calMean_eq`, `calMean_le`, `calMean_ge`: `m_A = -2 E_θ Var_w(ev θ (z + s W) - φ (z + s W))`, so
  `-2 (s (ℓ + L))² ≤ m_A ≤ 0` by the Gaussian Poincaré inequality, `ℓ` and `L` the Lipschitz constants of the
  observations and of `φ`: `1 - (s (ℓ + L))²/2 ≤ E X̄ ≤ 1`.
* (X2) `integral_calX_sub_one_sq`: `Var A ≤ 1/2` (each part has values in `[0, 1]`), so
  `E (X̄ - 1)² = Var A/(16 B₀) + (m_A/4)² ≤ 1/(32 B₀) + (m_A/4)²`.
* (X3) `meas_calX_dev_le`: each part is sub-Gaussian with parameter `1/4` (Hoeffding's lemma), `A - m_A` with `1/2`,
  the `B₀` blocks are independent, so `Pr(|X̄ - E X̄| > t) ≤ 2 exp(-16 B₀ t²)`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage.N3

open BcoDim BcoDim.Count BcoDim.Stage

noncomputable section

/-! ### Two coordinate pairs of a block -/

section Blk

variable {Θ : Type} [MeasurableSpace Θ]

/-- Under `P^{⊗4}`, a function of the coordinates `0, 1` and a function of the coordinates `2, 3` are uncorrelated. -/
theorem integral_mul_blk (P : Measure Θ) [IsProbabilityMeasure P] {f g : Θ × Θ → ℝ} (hf : Measurable f)
    (hg : Measurable g) :
    ∫ b, f (b 0, b 1) * g (b 2, b 3) ∂(Measure.pi fun _ : Fin 4 => P) =
      (∫ b, f (b 0, b 1) ∂(Measure.pi fun _ : Fin 4 => P)) * ∫ b, g (b 2, b 3) ∂(Measure.pi fun _ : Fin 4 => P) := by
  have hST : Disjoint ({0, 1} : Finset (Fin 4)) {2, 3} := by decide
  have hi := iIndepFun_pi (μ := fun _ : Fin 4 => P) (X := fun _ => fun a : Θ => a) fun _ => aemeasurable_id
  have h := hi.indepFun_finset {0, 1} {2, 3} hST fun i => measurable_pi_apply i
  have h0 : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) := by decide
  have h1 : (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) := by decide
  have h2 : (2 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)) := by decide
  have h3 : (3 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)) := by decide
  have hF : Measurable fun x : ({0, 1} : Finset (Fin 4)) → Θ => f (x ⟨0, h0⟩, x ⟨1, h1⟩) :=
    hf.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have hG : Measurable fun x : ({2, 3} : Finset (Fin 4)) → Θ => g (x ⟨2, h2⟩, x ⟨3, h3⟩) :=
    hg.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have hm1 : Measurable fun b : Fin 4 → Θ => fun i : ({0, 1} : Finset (Fin 4)) => b i :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hm2 : Measurable fun b : Fin 4 → Θ => fun i : ({2, 3} : Finset (Fin 4)) => b i :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have h' := h.comp hF hG
  have e := h'.integral_fun_mul_eq_mul_integral (hF.comp hm1).aestronglyMeasurable
    (hG.comp hm2).aestronglyMeasurable
  simp only [Function.comp_def] at e
  exact e

end Blk

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-! ### (X1): the mean of the block term -/

section X1

variable {O : ROracle E} {φ : E → ℝ} {ℓ : ℝ}

theorem measurable_ev_sub_joint (hφ : Measurable φ) (s : ℝ) (z : E) :
    Measurable fun p : O.Θ × E => O.ev p.1 (z + s • p.2) - φ (z + s • p.2) :=
  (measurable_ev_comp O measurable_fst (measurable_const.add (measurable_snd.const_smul s))).sub
    (hφ.comp (measurable_const.add (measurable_snd.const_smul s)))

theorem measurable_calU (hφ : Measurable φ) (s : ℝ) (z : E) : Measurable (calU O φ s z) :=
  ((measurable_ev_sub_joint hφ s z).stronglyMeasurable.integral_prod_right' (ν := stdGaussian E)).measurable

omit [BorelSpace E] in
theorem abs_calU_le (hO : StageOracleF O φ ℓ) (s : ℝ) (z : E) (θ : O.Θ) : |calU O φ s z θ| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := stdGaussian E) (C := 1)
    (f := fun w => O.ev θ (z + s • w) - φ (z + s • w))
    (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hO.abs_ev_sub_le θ _)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

theorem integrable_ev_sub_joint (hO : StageOracleF O φ ℓ) (s : ℝ) (z : E) :
    Integrable (fun p : O.Θ × E => O.ev p.1 (z + s • p.2) - φ (z + s • p.2)) (O.P.prod (stdGaussian E)) :=
  integrable_of_abs_le (measurable_ev_sub_joint hO.measurable_mean s z) fun p => hO.abs_ev_sub_le p.1 _

/-- `E_θ U(θ) = 0`. -/
theorem integral_calU (hO : StageOracleF O φ ℓ) (s : ℝ) (z : E) : ∫ θ, calU O φ s z θ ∂O.P = 0 := by
  unfold calU
  rw [integral_integral_swap (f := fun θ w => O.ev θ (z + s • w) - φ (z + s • w))
    (integrable_ev_sub_joint hO s z)]
  simp only [hO.integral_ev_sub, integral_zero]

/-- `E ζ̄² = 2 E U²`. -/
theorem integral_zbar_sq (hO : StageOracleF O φ ℓ) (s : ℝ) (z : E) :
    ∫ b, zbar O φ s z b ^ 2 ∂(Measure.pi fun _ : Fin 4 => O.P) = 2 * ∫ θ, calU O φ s z θ ^ 2 ∂O.P := by
  have hUm : Measurable (calU O φ s z) := measurable_calU hO.measurable_mean s z
  have hU2 : Integrable (fun θ => calU O φ s z θ ^ 2) O.P :=
    integrable_of_abs_le (hUm.pow_const 2) (C := 1) fun θ => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_calU_le hO s z θ)
  have e : ∀ b : Fin 4 → O.Θ, zbar O φ s z b ^ 2 = calU O φ s z (b 0) ^ 2 + calU O φ s z (b 1) ^ 2 -
      2 * (calU O φ s z (b 0) * calU O φ s z (b 1)) := fun b => by
    rw [zbar_eq_calU hO]; ring
  simp_rw [e]
  have i0 := integrable_comp_eval_pi O.P hU2 (0 : Fin 4)
  have i1 := integrable_comp_eval_pi O.P hU2 (1 : Fin 4)
  have i01 : Integrable (fun b : Fin 4 → O.Θ => calU O φ s z (b 0) * calU O φ s z (b 1))
      (Measure.pi fun _ : Fin 4 => O.P) :=
    integrable_of_abs_le ((hUm.comp (measurable_pi_apply 0)).mul (hUm.comp (measurable_pi_apply 1))) (C := 1)
      fun b => by
        rw [abs_mul]
        exact (mul_le_mul (abs_calU_le hO s z _) (abs_calU_le hO s z _) (abs_nonneg _) zero_le_one).trans
          (le_of_eq (one_mul 1))
  have i0' : Integrable (fun b : Fin 4 → O.Θ => calU O φ s z (b 0) ^ 2 + calU O φ s z (b 1) ^ 2)
      (Measure.pi fun _ : Fin 4 => O.P) := i0.add i1
  rw [integral_sub i0' (i01.const_mul 2), integral_add i0 i1, integral_const_mul,
    integral_mul_eval_pi O.P hUm hUm (by decide : (0 : Fin 4) ≠ 1), integral_calU hO,
    integral_comp_eval_pi O.P hU2.aestronglyMeasurable (0 : Fin 4),
    integral_comp_eval_pi O.P hU2.aestronglyMeasurable (1 : Fin 4)]
  ring

/-- `E C² = 2 E_θ E_w (ev θ (z + s w) - φ (z + s w))²`. -/
theorem integral_calBlk_sq_pair (hO : StageOracleF O φ ℓ) (s : ℝ) (z : E) :
    ∫ p, calBlk O (z + s • p.1) p.2 ^ 2 ∂pairLaw E O =
      2 * ∫ θ, ∫ w, (O.ev θ (z + s • w) - φ (z + s • w)) ^ 2 ∂stdGaussian E ∂O.P := by
  have hp : Measurable fun p : E × (Fin 4 → O.Θ) => z + s • p.1 := measurable_const.add (measurable_fst.const_smul s)
  have hCm : Measurable fun p : E × (Fin 4 → O.Θ) => calBlk O (z + s • p.1) p.2 ^ 2 :=
    ((measurable_ev_comp O ((measurable_pi_apply 2).comp measurable_snd) hp).sub
      (measurable_ev_comp O ((measurable_pi_apply 3).comp measurable_snd) hp)).pow_const 2
  have hCi : Integrable (fun p : E × (Fin 4 → O.Θ) => calBlk O (z + s • p.1) p.2 ^ 2) (pairLaw E O) :=
    integrable_of_abs_le hCm (C := 1) fun p => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact (calBlk_sq_mem hO _ _).2
  rw [integral_prod _ hCi]
  simp only [integral_calBlk_sq hO]
  rw [integral_const_mul]
  congr 1
  unfold varF
  have hsq : Integrable (fun p : O.Θ × E => (O.ev p.1 (z + s • p.2) - φ (z + s • p.2)) ^ 2)
      (O.P.prod (stdGaussian E)) :=
    integrable_of_abs_le ((measurable_ev_sub_joint hO.measurable_mean s z).pow_const 2) (C := 1) fun p => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hO.abs_ev_sub_le p.1 _)
  exact (integral_integral_swap (f := fun θ w => (O.ev θ (z + s • w) - φ (z + s • w)) ^ 2) hsq).symm

/-- The variance identity at a parameter: `E_w (g - U)² = E_w g² - U²`. -/
theorem integral_ev_sub_calU_sq (hO : StageOracleF O φ ℓ) (s : ℝ) (z : E) (θ : O.Θ) :
    ∫ w, (O.ev θ (z + s • w) - φ (z + s • w) - calU O φ s z θ) ^ 2 ∂stdGaussian E =
      ∫ w, (O.ev θ (z + s • w) - φ (z + s • w)) ^ 2 ∂stdGaussian E - calU O φ s z θ ^ 2 := by
  have hg := integrable_ev_sub_affine hO θ z s
  have hg2 : Integrable (fun w : E => (O.ev θ (z + s • w) - φ (z + s • w)) ^ 2) (stdGaussian E) :=
    integrable_of_abs_le (((measurable_ev_affine O θ z s).sub (hO.measurable_mean.comp
      (measurable_const.add (measurable_id.const_smul s)))).pow_const 2) (C := 1) fun w => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hO.abs_ev_sub_le θ _)
  have e : ∀ w : E, (O.ev θ (z + s • w) - φ (z + s • w) - calU O φ s z θ) ^ 2 =
      (O.ev θ (z + s • w) - φ (z + s • w)) ^ 2 - 2 * calU O φ s z θ * (O.ev θ (z + s • w) - φ (z + s • w)) +
        calU O φ s z θ ^ 2 := fun w => by ring
  simp_rw [e]
  have hgc : Integrable (fun w : E => (O.ev θ (z + s • w) - φ (z + s • w)) ^ 2 -
      2 * calU O φ s z θ * (O.ev θ (z + s • w) - φ (z + s • w))) (stdGaussian E) := hg2.sub (hg.const_mul _)
  have hgm : Integrable (fun w : E => 2 * calU O φ s z θ * (O.ev θ (z + s • w) - φ (z + s • w)))
      (stdGaussian E) := hg.const_mul _
  rw [integral_add hgc (integrable_const _), integral_sub hg2 hgm,
    integral_const_mul, integral_const, probReal_univ, one_smul]
  have hU : ∫ w, (O.ev θ (z + s • w) - φ (z + s • w)) ∂stdGaussian E = calU O φ s z θ := rfl
  rw [hU]
  ring

/-- (X1) `m_A = -2 E_θ Var_w(ev θ (z + s W) - φ (z + s W))`. -/
theorem calMean_eq (hO : StageOracleF O φ ℓ) (s : ℝ) (z : E) :
    calMean O φ s z = -2 * ∫ θ, ∫ w, (O.ev θ (z + s • w) - φ (z + s • w) - calU O φ s z θ) ^ 2
      ∂stdGaussian E ∂O.P := by
  have hUm : Measurable (calU O φ s z) := measurable_calU hO.measurable_mean s z
  have hZm : Measurable fun b : Fin 4 → O.Θ => zbar O φ s z b ^ 2 := by
    have := (measurable_zbar O φ hO.measurable_mean s).comp
      (measurable_const.prodMk measurable_id : Measurable fun b : Fin 4 → O.Θ => (z, b))
    exact this.pow_const 2
  have hX : Integrable (fun p : E × (Fin 4 → O.Θ) => zbar O φ s z p.2 ^ 2) (pairLaw E O) :=
    integrable_of_abs_le (hZm.comp measurable_snd) (C := 1) fun p => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact (zbar_sq_mem hO s z p.2).2
  have hp : Measurable fun p : E × (Fin 4 → O.Θ) => z + s • p.1 := measurable_const.add (measurable_fst.const_smul s)
  have hY : Integrable (fun p : E × (Fin 4 → O.Θ) => calBlk O (z + s • p.1) p.2 ^ 2) (pairLaw E O) :=
    integrable_of_abs_le (((measurable_ev_comp O ((measurable_pi_apply 2).comp measurable_snd) hp).sub
      (measurable_ev_comp O ((measurable_pi_apply 3).comp measurable_snd) hp)).pow_const 2) (C := 1) fun p => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact (calBlk_sq_mem hO _ _).2
  unfold calMean calA
  rw [integral_sub hX hY, integral_fun_snd (fun b => zbar O φ s z b ^ 2), probReal_univ, one_smul,
    integral_zbar_sq hO, integral_calBlk_sq_pair hO]
  simp only [integral_ev_sub_calU_sq hO s z]
  have hg2 : Integrable (fun θ => ∫ w, (O.ev θ (z + s • w) - φ (z + s • w)) ^ 2 ∂stdGaussian E) O.P := by
    refine integrable_of_abs_le ?_ (C := 1) fun θ => ?_
    · exact (((measurable_ev_sub_joint hO.measurable_mean s z).pow_const 2).stronglyMeasurable.integral_prod_right'
        (ν := stdGaussian E)).measurable
    · rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      have h := norm_integral_le_of_norm_le_const (μ := stdGaussian E) (C := 1)
        (f := fun w => (O.ev θ (z + s • w) - φ (z + s • w)) ^ 2)
        (ae_of_all _ fun w => by
          rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hO.abs_ev_sub_le θ _))
      rw [probReal_univ, mul_one, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h
      exact h
  have hU2 : Integrable (fun θ => calU O φ s z θ ^ 2) O.P :=
    integrable_of_abs_le (hUm.pow_const 2) (C := 1) fun θ => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_calU_le hO s z θ)
  rw [integral_sub hg2 hU2]
  ring

theorem calMean_le (hO : StageOracleF O φ ℓ) (s : ℝ) (z : E) : calMean O φ s z ≤ 0 := by
  rw [calMean_eq hO]
  have : 0 ≤ ∫ θ, ∫ w, (O.ev θ (z + s • w) - φ (z + s • w) - calU O φ s z θ) ^ 2 ∂stdGaussian E ∂O.P :=
    integral_nonneg fun θ => integral_nonneg fun w => sq_nonneg _
  linarith

/-- (X1) `-2 (s (ℓ + L))² ≤ m_A`, by the Gaussian Poincaré inequality at every parameter. -/
theorem calMean_ge (hO : StageOracleF O φ ℓ) (hℓ : 0 ≤ ℓ) {L : ℝ} (hL : 0 ≤ L)
    (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) {s : ℝ} (hs : 0 < s) (z : E) :
    -2 * (s * (ℓ + L)) ^ 2 ≤ calMean O φ s z := by
  rw [calMean_eq hO]
  have hK : 0 ≤ s * (ℓ + L) := by positivity
  have hpt : ∀ θ : O.Θ, ∫ w, (O.ev θ (z + s • w) - φ (z + s • w) - calU O φ s z θ) ^ 2 ∂stdGaussian E ≤
      (s * (ℓ + L)) ^ 2 := fun θ => by
    refine BcoDim.PRun.RefAux.ref_integral_sq_le_of_lip hK fun x y => ?_
    have h1 := hO.lip θ (z + s • x) (z + s • y)
    have h2 := hφ (z + s • x) (z + s • y)
    have e : z + s • x - (z + s • y) = s • (x - y) := by rw [smul_sub]; abel
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hs] at h1 h2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hm : Measurable fun θ : O.Θ =>
      ∫ w, (O.ev θ (z + s • w) - φ (z + s • w) - calU O φ s z θ) ^ 2 ∂stdGaussian E := by
    have hj : Measurable fun p : O.Θ × E =>
        (O.ev p.1 (z + s • p.2) - φ (z + s • p.2) - calU O φ s z p.1) ^ 2 :=
      ((measurable_ev_sub_joint hO.measurable_mean s z).sub
        ((measurable_calU hO.measurable_mean s z).comp measurable_fst)).pow_const 2
    exact (hj.stronglyMeasurable.integral_prod_right' (ν := stdGaussian E)).measurable
  have hi : Integrable (fun θ : O.Θ =>
      ∫ w, (O.ev θ (z + s • w) - φ (z + s • w) - calU O φ s z θ) ^ 2 ∂stdGaussian E) O.P :=
    integrable_of_abs_le hm (C := (s * (ℓ + L)) ^ 2) fun θ => by
      rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]; exact hpt θ
  have h := integral_mono hi (integrable_const _) hpt
  rw [integral_const, probReal_univ, one_smul] at h
  linarith

end X1

/-! ### (X2) and (X3) -/

section Dev

variable {O : ROracle E} {φ : E → ℝ} {ℓ : ℝ}

theorem measurable_zbar_sq (hφ : Measurable φ) (s : ℝ) (z : E) :
    Measurable fun b : Fin 4 → O.Θ => zbar O φ s z b ^ 2 :=
  ((measurable_zbar O φ hφ s).comp
    (measurable_const.prodMk measurable_id : Measurable fun b : Fin 4 → O.Θ => (z, b))).pow_const 2

theorem measurable_calBlk_sq (s : ℝ) (z : E) :
    Measurable fun p : E × (Fin 4 → O.Θ) => calBlk O (z + s • p.1) p.2 ^ 2 := by
  have hp : Measurable fun p : E × (Fin 4 → O.Θ) => z + s • p.1 := measurable_const.add (measurable_fst.const_smul s)
  exact ((measurable_ev_comp O ((measurable_pi_apply 2).comp measurable_snd) hp).sub
    (measurable_ev_comp O ((measurable_pi_apply 3).comp measurable_snd) hp)).pow_const 2

/-- The two parts of the block term are uncorrelated, and more: for functions `F`, `G` of `ζ̄²` and of `C²`,
`E F(ζ̄²) G(C²) = E F(ζ̄²) E G(C²)`. -/
theorem integral_mul_calParts (hO : StageOracleF O φ ℓ) (s : ℝ) (z : E) {F G : ℝ → ℝ} (hF : Measurable F)
    (hG : Measurable G) {C : ℝ} (hFb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |F x| ≤ C)
    (hGb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |G x| ≤ C) :
    ∫ p, F (zbar O φ s z p.2 ^ 2) * G (calBlk O (z + s • p.1) p.2 ^ 2) ∂pairLaw E O =
      (∫ p, F (zbar O φ s z p.2 ^ 2) ∂pairLaw E O) * ∫ p, G (calBlk O (z + s • p.1) p.2 ^ 2) ∂pairLaw E O := by
  have hUm : Measurable (calU O φ s z) := measurable_calU hO.measurable_mean s z
  have hXm : Measurable fun b : Fin 4 → O.Θ => zbar O φ s z b ^ 2 := measurable_zbar_sq hO.measurable_mean s z
  have hYm : Measurable fun p : E × (Fin 4 → O.Θ) => calBlk O (z + s • p.1) p.2 ^ 2 := measurable_calBlk_sq s z
  have hXY : Integrable (fun p : E × (Fin 4 → O.Θ) =>
      F (zbar O φ s z p.2 ^ 2) * G (calBlk O (z + s • p.1) p.2 ^ 2)) (pairLaw E O) :=
    integrable_of_abs_le ((hF.comp (hXm.comp measurable_snd)).mul (hG.comp hYm)) (C := C * C) fun p => by
      rw [abs_mul]
      exact mul_le_mul (hFb _ (zbar_sq_mem hO s z p.2)) (hGb _ (calBlk_sq_mem hO _ _)) (abs_nonneg _)
        ((abs_nonneg _).trans (hFb 0 ⟨le_refl 0, zero_le_one⟩))
  have hYi : Integrable (fun p : E × (Fin 4 → O.Θ) => G (calBlk O (z + s • p.1) p.2 ^ 2)) (pairLaw E O) :=
    integrable_of_abs_le (hG.comp hYm) fun p => hGb _ (calBlk_sq_mem hO _ _)
  rw [integral_prod _ hXY, integral_prod _ hYi,
    integral_fun_snd (fun b => F (zbar O φ s z b ^ 2)), probReal_univ, one_smul, ← integral_const_mul]
  congr 1
  funext w
  have e : ∀ b : Fin 4 → O.Θ, F (zbar O φ s z b ^ 2) * G (calBlk O (z + s • w) b ^ 2) =
      (fun t : O.Θ × O.Θ => F ((calU O φ s z t.1 - calU O φ s z t.2) ^ 2)) (b 0, b 1) *
        (fun t : O.Θ × O.Θ => G ((O.ev t.1 (z + s • w) - O.ev t.2 (z + s • w)) ^ 2)) (b 2, b 3) := fun b => by
    rw [zbar_eq_calU hO]; rfl
  have e' : ∀ b : Fin 4 → O.Θ, F (zbar O φ s z b ^ 2) =
      (fun t : O.Θ × O.Θ => F ((calU O φ s z t.1 - calU O φ s z t.2) ^ 2)) (b 0, b 1) := fun b => by
    rw [zbar_eq_calU hO]
  simp_rw [e, e']
  have hf : Measurable fun t : O.Θ × O.Θ => F ((calU O φ s z t.1 - calU O φ s z t.2) ^ 2) :=
    hF.comp (((hUm.comp measurable_fst).sub (hUm.comp measurable_snd)).pow_const 2)
  have hg : Measurable fun t : O.Θ × O.Θ => G ((O.ev t.1 (z + s • w) - O.ev t.2 (z + s • w)) ^ 2) :=
    hG.comp (((measurable_ev_comp O measurable_fst measurable_const).sub
      (measurable_ev_comp O measurable_snd measurable_const)).pow_const 2)
  exact integral_mul_blk O.P hf hg

/-- `Var A ≤ 1/2`: `E A² ≤ 1/2 + m_A²`. -/
theorem integral_calA_sq_le (hO : StageOracleF O φ ℓ) (s : ℝ) (z : E) :
    ∫ p, calA O φ s z p ^ 2 ∂pairLaw E O ≤ 1 / 2 + calMean O φ s z ^ 2 := by
  have hXm : Measurable fun p : E × (Fin 4 → O.Θ) => zbar O φ s z p.2 ^ 2 :=
    (measurable_zbar_sq (O := O) (φ := φ) hO.measurable_mean s z).comp measurable_snd
  have hYm : Measurable fun p : E × (Fin 4 → O.Θ) => calBlk O (z + s • p.1) p.2 ^ 2 := measurable_calBlk_sq s z
  have hX01 : ∀ p : E × (Fin 4 → O.Θ), zbar O φ s z p.2 ^ 2 ∈ Set.Icc (0 : ℝ) 1 := fun p => zbar_sq_mem hO s z p.2
  have hY01 : ∀ p : E × (Fin 4 → O.Θ), calBlk O (z + s • p.1) p.2 ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    fun p => calBlk_sq_mem hO _ _
  have iX : Integrable (fun p : E × (Fin 4 → O.Θ) => zbar O φ s z p.2 ^ 2) (pairLaw E O) :=
    integrable_of_abs_le hXm (C := 1) fun p => by rw [abs_of_nonneg (hX01 p).1]; exact (hX01 p).2
  have iY : Integrable (fun p : E × (Fin 4 → O.Θ) => calBlk O (z + s • p.1) p.2 ^ 2) (pairLaw E O) :=
    integrable_of_abs_le hYm (C := 1) fun p => by rw [abs_of_nonneg (hY01 p).1]; exact (hY01 p).2
  have iX2 : Integrable (fun p : E × (Fin 4 → O.Θ) => (zbar O φ s z p.2 ^ 2) ^ 2) (pairLaw E O) :=
    integrable_of_abs_le (hXm.pow_const 2) (C := 1) fun p => by
      rw [abs_pow, abs_of_nonneg (hX01 p).1]; exact pow_le_one₀ (hX01 p).1 (hX01 p).2
  have iY2 : Integrable (fun p : E × (Fin 4 → O.Θ) => (calBlk O (z + s • p.1) p.2 ^ 2) ^ 2) (pairLaw E O) :=
    integrable_of_abs_le (hYm.pow_const 2) (C := 1) fun p => by
      rw [abs_pow, abs_of_nonneg (hY01 p).1]; exact pow_le_one₀ (hY01 p).1 (hY01 p).2
  have iXY : Integrable (fun p : E × (Fin 4 → O.Θ) =>
      2 * (zbar O φ s z p.2 ^ 2 * calBlk O (z + s • p.1) p.2 ^ 2)) (pairLaw E O) :=
    (integrable_of_abs_le (hXm.mul hYm) (C := 1) fun p => by
      rw [Pi.mul_apply, abs_mul, abs_of_nonneg (hX01 p).1, abs_of_nonneg (hY01 p).1]
      exact (mul_le_mul (hX01 p).2 (hY01 p).2 (hY01 p).1 zero_le_one).trans (le_of_eq (one_mul 1))).const_mul 2
  have hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |id x| ≤ 1 := fun x hx => by
    rw [id, abs_of_nonneg hx.1]; exact hx.2
  have hXY := integral_mul_calParts hO s z measurable_id measurable_id hb hb
  simp only [id] at hXY
  have hm : calMean O φ s z = ∫ p, zbar O φ s z p.2 ^ 2 ∂pairLaw E O -
      ∫ p, calBlk O (z + s • p.1) p.2 ^ 2 ∂pairLaw E O := by
    unfold calMean calA; exact integral_sub iX iY
  have e : ∀ p : E × (Fin 4 → O.Θ), calA O φ s z p ^ 2 = (zbar O φ s z p.2 ^ 2) ^ 2 -
      2 * (zbar O φ s z p.2 ^ 2 * calBlk O (z + s • p.1) p.2 ^ 2) + (calBlk O (z + s • p.1) p.2 ^ 2) ^ 2 :=
    fun p => by unfold calA; ring
  simp_rw [e]
  have i12 : Integrable (fun p : E × (Fin 4 → O.Θ) => (zbar O φ s z p.2 ^ 2) ^ 2 -
      2 * (zbar O φ s z p.2 ^ 2 * calBlk O (z + s • p.1) p.2 ^ 2)) (pairLaw E O) := iX2.sub iXY
  rw [integral_add i12 iY2, integral_sub iX2 iXY, integral_const_mul, hXY, hm]
  have hX2 : ∫ p, (zbar O φ s z p.2 ^ 2) ^ 2 ∂pairLaw E O ≤ ∫ p, zbar O φ s z p.2 ^ 2 ∂pairLaw E O :=
    integral_mono iX2 iX fun p => by have := hX01 p; nlinarith [this.1, this.2]
  have hY2 : ∫ p, (calBlk O (z + s • p.1) p.2 ^ 2) ^ 2 ∂pairLaw E O ≤
      ∫ p, calBlk O (z + s • p.1) p.2 ^ 2 ∂pairLaw E O :=
    integral_mono iY2 iY fun p => by have := hY01 p; nlinarith [this.1, this.2]
  nlinarith [sq_nonneg (∫ p, zbar O φ s z p.2 ^ 2 ∂pairLaw E O - 1 / 2),
    sq_nonneg (∫ p, calBlk O (z + s • p.1) p.2 ^ 2 ∂pairLaw E O - 1 / 2)]

/-- (X2) `E (X̄ - 1)² ≤ 1/(32 B₀) + (m_A/4)²`. -/
theorem integral_calX_sub_one_sq (P : OctParams) (hO : StageOracleF O φ ℓ) (hB : 0 < P.B0) (q : StState E) :
    ∫ ζ, (calX P O φ q ζ - 1) ^ 2 ∂cinLawF E O P.B0 ≤
      1 / (32 * P.B0) + (calMean O φ P.s (q.1 + q.2.1) / 4) ^ 2 := by
  set z := q.1 + q.2.1
  have hB' : (0 : ℝ) < P.B0 := Nat.cast_pos.2 hB
  have hmp := measurePreserving_calBlocks O P.B0
  have hAm : Measurable (calA O φ P.s z) := measurable_calA hO.measurable_mean P.s z
  set ν := Measure.pi fun _ : Fin P.B0 => pairLaw E O
  have hAb : ∀ p, |calA O φ P.s z p| ≤ 1 := fun p => abs_le.2 (calA_mem hO _ _ _)
  have e : ∀ ζ, (calX P O φ q ζ - 1) ^ 2 =
      (fun u : Fin P.B0 → E × (Fin 4 → O.Θ) => (∑ i, calA O φ P.s z (u i)) ^ 2 / (16 * P.B0 ^ 2))
        (fun i => (ζ.1.2 i, ζ.2 i)) := fun ζ => by
    rw [calX_sub_one hO hB q ζ]; dsimp only; rw [div_pow]; ring
  simp_rw [e]
  have hGm : Measurable fun u : Fin P.B0 → E × (Fin 4 → O.Θ) => (∑ i, calA O φ P.s z (u i)) ^ 2 / (16 * P.B0 ^ 2) :=
    ((Finset.measurable_sum _ fun i _ => hAm.comp (measurable_pi_apply i)).pow_const 2).div_const _
  rw [← integral_map hmp.measurable.aemeasurable hGm.aestronglyMeasurable, hmp.map_eq, integral_div]
  have hpair : ∀ i j : Fin P.B0, Integrable (fun u : Fin P.B0 → E × (Fin 4 → O.Θ) =>
      calA O φ P.s z (u i) * calA O φ P.s z (u j)) ν := fun i j =>
    integrable_of_abs_le ((hAm.comp (measurable_pi_apply i)).mul (hAm.comp (measurable_pi_apply j))) (C := 1)
      fun u => by
        rw [abs_mul]
        exact (mul_le_mul (hAb _) (hAb _) (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul 1))
  have hsq : ∀ u : Fin P.B0 → E × (Fin 4 → O.Θ), (∑ i, calA O φ P.s z (u i)) ^ 2 =
      ∑ i, ∑ j, calA O φ P.s z (u i) * calA O φ P.s z (u j) := fun u => by
    rw [sq, Finset.sum_mul_sum]
  simp_rw [hsq]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hpair i j]
  have hrow : ∀ i : Fin P.B0, ∫ u, ∑ j, calA O φ P.s z (u i) * calA O φ P.s z (u j) ∂ν =
      ∑ j, ∫ u, calA O φ P.s z (u i) * calA O φ P.s z (u j) ∂ν := fun i =>
    integral_finsetSum _ fun j _ => hpair i j
  simp_rw [hrow]
  have hA2i : Integrable (fun p => calA O φ P.s z p ^ 2) (pairLaw E O) :=
    integrable_of_abs_le (hAm.pow_const 2) (C := 1) fun p => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hAb p)
  have hij : ∀ i j : Fin P.B0, ∫ u, calA O φ P.s z (u i) * calA O φ P.s z (u j) ∂ν =
      calMean O φ P.s z ^ 2 + if i = j then ∫ p, calA O φ P.s z p ^ 2 ∂pairLaw E O - calMean O φ P.s z ^ 2
        else 0 := fun i j => by
    by_cases h : i = j
    · subst h
      simp only [ite_true]
      have e2 : ∀ u : Fin P.B0 → E × (Fin 4 → O.Θ), calA O φ P.s z (u i) * calA O φ P.s z (u i) =
          (fun p => calA O φ P.s z p ^ 2) (u i) := fun u => by dsimp only; ring
      simp_rw [e2]
      rw [integral_comp_eval_pi (pairLaw E O) hA2i.aestronglyMeasurable i]
      ring
    · simp only [h, ite_false, add_zero]
      rw [integral_mul_eval_pi (pairLaw E O) hAm hAm h]
      unfold calMean
      ring
  simp_rw [hij, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hvar := integral_calA_sq_le hO P.s z
  rw [div_le_iff₀ (by positivity)]
  have e3 : (1 / (32 * (P.B0 : ℝ)) + (calMean O φ P.s z / 4) ^ 2) * (16 * P.B0 ^ 2) =
      P.B0 / 2 + P.B0 ^ 2 * calMean O φ P.s z ^ 2 := by field_simp; ring
  rw [e3]
  nlinarith [hvar]

/-- Hoeffding's lemma for the block term: `A - m_A` is sub-Gaussian with parameter `1/2`. -/
theorem hasSubgaussianMGF_calA (hO : StageOracleF O φ ℓ) (s : ℝ) (z : E) :
    HasSubgaussianMGF (fun p => calA O φ s z p - calMean O φ s z) (1 / 2) (pairLaw E O) := by
  have hXm : Measurable fun b : Fin 4 → O.Θ => zbar O φ s z b ^ 2 := measurable_zbar_sq hO.measurable_mean s z
  have hYm : Measurable fun p : E × (Fin 4 → O.Θ) => calBlk O (z + s • p.1) p.2 ^ 2 := measurable_calBlk_sq s z
  set mX := ∫ b, zbar O φ s z b ^ 2 ∂(Measure.pi fun _ : Fin 4 => O.P) with hmX
  set mY := ∫ p, calBlk O (z + s • p.1) p.2 ^ 2 ∂pairLaw E O with hmY
  have hX := hasSubgaussianMGF_of_mem_Icc (μ := Measure.pi fun _ : Fin 4 => O.P) hXm.aemeasurable
    (ae_of_all _ fun b => zbar_sq_mem hO s z b)
  have hY := hasSubgaussianMGF_of_mem_Icc (μ := pairLaw E O) hYm.aemeasurable
    (ae_of_all _ fun p => calBlk_sq_mem hO _ _)
  have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = 1 / 4 := by
    rw [sub_zero, nnNorm_one]; norm_num
  rw [hc] at hX hY
  have hm : calMean O φ s z = mX - mY := by
    have iX : Integrable (fun p : E × (Fin 4 → O.Θ) => zbar O φ s z p.2 ^ 2) (pairLaw E O) :=
      integrable_of_abs_le (hXm.comp measurable_snd) (C := 1) fun p => by
        rw [abs_of_nonneg (zbar_sq_mem hO s z p.2).1]; exact (zbar_sq_mem hO s z p.2).2
    have iY : Integrable (fun p : E × (Fin 4 → O.Θ) => calBlk O (z + s • p.1) p.2 ^ 2) (pairLaw E O) :=
      integrable_of_abs_le hYm (C := 1) fun p => by
        rw [abs_of_nonneg (calBlk_sq_mem hO _ _).1]; exact (calBlk_sq_mem hO _ _).2
    unfold calMean calA
    rw [integral_sub iX iY, integral_fun_snd (fun b => zbar O φ s z b ^ 2), probReal_univ, one_smul]
  have hAm : Measurable fun p => calA O φ s z p - calMean O φ s z :=
    (measurable_calA hO.measurable_mean s z).sub_const _
  refine ⟨fun t => ?_, fun t => ?_⟩
  · refine integrable_of_abs_le (Real.measurable_exp.comp (hAm.const_mul t)) (C := Real.exp (|t| * 2))
      fun p => ?_
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    have h1 := calA_mem hO s z p
    have h2 := calMean_le hO s z
    have h3 : -1 ≤ calMean O φ s z := by
      have := integral_mono (integrable_const (-1 : ℝ)) (integrable_calA hO s z) fun p => (calA_mem hO s z p).1
      rw [integral_const, probReal_univ, one_smul] at this
      unfold calMean; linarith
    have h4 : |calA O φ s z p - calMean O φ s z| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
    calc t * (calA O φ s z p - calMean O φ s z) ≤ |t * (calA O φ s z p - calMean O φ s z)| := le_abs_self _
      _ = |t| * |calA O φ s z p - calMean O φ s z| := abs_mul _ _
      _ ≤ |t| * 2 := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
  · -- the mgf factors over the two independent parts
    have hF : Measurable fun x : ℝ => Real.exp (t * (x - mX)) :=
      Real.measurable_exp.comp ((measurable_id.sub_const _).const_mul t)
    have hG : Measurable fun x : ℝ => Real.exp ((-t) * (x - mY)) :=
      Real.measurable_exp.comp ((measurable_id.sub_const _).const_mul (-t))
    have hb : ∀ c m x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → |Real.exp (c * (x - m))| ≤
        Real.exp (|c| * (1 + |m|)) := fun c m x hx => by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      calc _ ≤ |c * (x - _)| := le_abs_self _
        _ = |c| * |x - _| := abs_mul _ _
        _ ≤ |c| * (1 + |_|) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc |x - _| ≤ |x| + |_| := abs_sub _ _
              _ ≤ 1 + |_| := by rw [abs_of_nonneg hx.1]; linarith [hx.2]
    have hFG := integral_mul_calParts hO s z hF hG (C := max (Real.exp (|t| * (1 + |mX|)))
      (Real.exp (|-t| * (1 + |mY|)))) (fun x hx => (hb t mX x hx).trans (le_max_left _ _))
      (fun x hx => (hb (-t) mY x hx).trans (le_max_right _ _))
    have e : ∀ p : E × (Fin 4 → O.Θ), Real.exp (t * (calA O φ s z p - calMean O φ s z)) =
        Real.exp (t * (zbar O φ s z p.2 ^ 2 - mX)) * Real.exp ((-t) * (calBlk O (z + s • p.1) p.2 ^ 2 - mY)) :=
      fun p => by rw [← Real.exp_add, hm]; unfold calA; ring_nf
    unfold mgf
    simp_rw [e]
    rw [hFG, integral_fun_snd (fun b => Real.exp (t * (zbar O φ s z b ^ 2 - mX))), probReal_univ, one_smul]
    have h1 := hX.mgf_le t
    have h2 := hY.mgf_le (-t)
    unfold mgf at h1 h2
    have e1 : ∫ b, Real.exp (t * (zbar O φ s z b ^ 2 - mX)) ∂(Measure.pi fun _ : Fin 4 => O.P) =
        ∫ b, Real.exp (t * (zbar O φ s z b ^ 2 - (Measure.pi fun _ : Fin 4 => O.P)[fun b =>
          zbar O φ s z b ^ 2])) ∂(Measure.pi fun _ : Fin 4 => O.P) := rfl
    rw [e1]
    calc _ ≤ Real.exp (((1 / 4 : ℝ≥0) : ℝ) * t ^ 2 / 2) * Real.exp (((1 / 4 : ℝ≥0) : ℝ) * (-t) ^ 2 / 2) :=
          mul_le_mul h1 h2 (integral_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (((1 / 2 : ℝ≥0) : ℝ) * t ^ 2 / 2) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

theorem hasSubgaussianMGF_comp_eval {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {k : ℕ} {X : α → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) (i : Fin k) :
    HasSubgaussianMGF (fun u : Fin k → α => X (u i)) c (Measure.pi fun _ : Fin k => μ) where
  integrable_exp_mul t := integrable_comp_eval_pi μ (h.integrable_exp_mul t) i
  mgf_le t := by
    have e : mgf (fun u : Fin k → α => X (u i)) (Measure.pi fun _ : Fin k => μ) t = mgf X μ t :=
      integral_comp_eval_pi μ (h.integrable_exp_mul t).aestronglyMeasurable i
    rw [e]
    exact h.mgf_le t

/-- (X3) `Pr(|X̄ - E X̄| > t) ≤ 2 exp(-16 B₀ t²)`, with `E X̄ = 1 + m_A/4`. -/
theorem meas_calX_dev_le (P : OctParams) (hO : StageOracleF O φ ℓ) (hB : 0 < P.B0) (q : StState E) {t : ℝ}
    (ht : 0 ≤ t) :
    cinLawF E O P.B0 {ζ | t < |calX P O φ q ζ - (1 + calMean O φ P.s (q.1 + q.2.1) / 4)|} ≤
      ENNReal.ofReal (2 * Real.exp (-16 * P.B0 * t ^ 2)) := by
  set z := q.1 + q.2.1
  have hB' : (0 : ℝ) < P.B0 := Nat.cast_pos.2 hB
  have hmp := measurePreserving_calBlocks O P.B0
  set ν := Measure.pi fun _ : Fin P.B0 => pairLaw E O
  set m := calMean O φ P.s z
  have hAm : Measurable fun p => calA O φ P.s z p - m := (measurable_calA hO.measurable_mean P.s z).sub_const _
  set D : (Fin P.B0 → E × (Fin 4 → O.Θ)) → ℝ := fun u => ∑ i, (calA O φ P.s z (u i) - m) with hD
  have hDm : Measurable D := Finset.measurable_sum _ fun i _ => hAm.comp (measurable_pi_apply i)
  have hdev : ∀ ζ : CInF E P.B0 O.Θ, calX P O φ q ζ - (1 + m / 4) =
      D (fun i => (ζ.1.2 i, ζ.2 i)) / (4 * P.B0) := fun ζ => by
    have h := calX_sub_one hO hB q ζ
    simp only [hD, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    field_simp at h
    linarith
  set ε := 4 * P.B0 * t
  have hε : 0 ≤ ε := by positivity
  have hsub : {ζ : CInF E P.B0 O.Θ | t < |calX P O φ q ζ - (1 + m / 4)|} ⊆
      (fun ζ : CInF E P.B0 O.Θ => fun i => (ζ.1.2 i, ζ.2 i)) ⁻¹' ({u | ε ≤ D u} ∪ {u | ε ≤ -D u}) := by
    intro ζ hζ
    simp only [Set.mem_ofPred_eq] at hζ
    rw [hdev, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * P.B0), lt_div_iff₀ (by positivity)] at hζ
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq]
    rcases le_or_gt 0 (D (fun i => (ζ.1.2 i, ζ.2 i))) with h | h
    · left; rw [abs_of_nonneg h] at hζ; simp only [ε]; linarith
    · right; rw [abs_of_neg h] at hζ; simp only [ε]; linarith
  have hsubG := hasSubgaussianMGF_calA hO P.s z
  have hind : iIndepFun (fun i (u : Fin P.B0 → E × (Fin 4 → O.Θ)) => calA O φ P.s z (u i) - m) ν :=
    iIndepFun_pi (μ := fun _ : Fin P.B0 => pairLaw E O) (X := fun _ p => calA O φ P.s z p - m)
      fun _ => hAm.aemeasurable
  have hind' : iIndepFun (fun i (u : Fin P.B0 → E × (Fin 4 → O.Θ)) => -(calA O φ P.s z (u i) - m)) ν :=
    iIndepFun_pi (μ := fun _ : Fin P.B0 => pairLaw E O) (X := fun _ p => -(calA O φ P.s z p - m))
      fun _ => hAm.neg.aemeasurable
  have hsum : ((∑ _i : Fin P.B0, (1 / 2 : ℝ≥0) : ℝ≥0) : ℝ) = P.B0 / 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have h1 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (c := fun _ => 1 / 2) (s := Finset.univ)
    (fun i _ => hasSubgaussianMGF_comp_eval (pairLaw E O) hsubG i) hε
  have h2 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind' (c := fun _ => 1 / 2) (s := Finset.univ)
    (fun i _ => hasSubgaussianMGF_comp_eval (pairLaw E O) hsubG.neg i) hε
  rw [hsum] at h1 h2
  have hexp : Real.exp (-ε ^ 2 / (2 * (P.B0 / 2))) = Real.exp (-16 * P.B0 * t ^ 2) := by
    congr 1; simp only [ε]; field_simp; ring
  rw [hexp] at h1 h2
  have hS1 : {u : Fin P.B0 → E × (Fin 4 → O.Θ) | ε ≤ D u} =
      {u | ε ≤ ∑ i ∈ Finset.univ, (calA O φ P.s z (u i) - m)} := rfl
  have hS2 : {u : Fin P.B0 → E × (Fin 4 → O.Θ) | ε ≤ -D u} =
      {u | ε ≤ ∑ i ∈ Finset.univ, -(calA O φ P.s z (u i) - m)} := by
    ext u; simp only [Set.mem_ofPred_eq, hD, Finset.sum_neg_distrib]
  have hm1 : MeasurableSet {u : Fin P.B0 → E × (Fin 4 → O.Θ) | ε ≤ D u} := measurableSet_le measurable_const hDm
  have hm2 : MeasurableSet {u : Fin P.B0 → E × (Fin 4 → O.Θ) | ε ≤ -D u} :=
    measurableSet_le measurable_const hDm.neg
  calc cinLawF E O P.B0 {ζ | t < |calX P O φ q ζ - (1 + m / 4)|}
      ≤ cinLawF E O P.B0 ((fun ζ : CInF E P.B0 O.Θ => fun i => (ζ.1.2 i, ζ.2 i)) ⁻¹'
          ({u | ε ≤ D u} ∪ {u | ε ≤ -D u})) := measure_mono hsub
    _ = ν ({u | ε ≤ D u} ∪ {u | ε ≤ -D u}) := hmp.measure_preimage (hm1.union hm2).nullMeasurableSet
    _ ≤ ν {u | ε ≤ D u} + ν {u | ε ≤ -D u} := measure_union_le _ _
    _ = ENNReal.ofReal (ν.real {u | ε ≤ D u}) + ENNReal.ofReal (ν.real {u | ε ≤ -D u}) := by
        rw [ofReal_measureReal, ofReal_measureReal]
    _ ≤ ENNReal.ofReal (Real.exp (-16 * P.B0 * t ^ 2)) + ENNReal.ofReal (Real.exp (-16 * P.B0 * t ^ 2)) := by
        rw [hS1, hS2]
        exact add_le_add (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal h2)
    _ = ENNReal.ofReal (2 * Real.exp (-16 * P.B0 * t ^ 2)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; ring_nf

end Dev

end

end BcoDim.Stage.N3
