/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Stage.Item3

@[expose] public section

/-!
# The calibration of a field step

A step of the field stage reads, in block `i`, the stage pair (rounds `β_i 0`, `β_i 1` at `z ± s W_i`) and the
calibration pair (rounds `β_i 2`, `β_i 3` both at `z + s W'_i`), `z = c + x`. With `ζ̄_i = zbar (β_i)` the mean over
the probe of the stage pair's noise and `C_i` the calibration pair's read difference, the step's noise has scale
`X̄ = (Σ_i ζ̄_i² + 2 B₀ P)/(4 B₀)` (`calX`), `P` the padding.

* `zbar_eq_calU`, `abs_zbar_le_one`: by the symmetry `w ↦ -w`, `ζ̄(b) = U(b 0) - U(b 1)` with
  `U θ = E_w (ev θ (z + s w) - φ (z + s w))`, and `|ζ̄| ≤ 1` (two parameters at one point differ by at most `1`).
* `cPad_eq_cal`, `calX_sub_one`, `abs_calX_sub_one_le`: `|C_i| ≤ 1`, so the padding is never clipped,
  `X̄ - 1 = Σ_i A(W'_i, β_i)/(4 B₀)` with the block term `A = ζ̄² - C²` (`calA`), and `|X̄ - 1| ≤ 1/4`.
* `measurePreserving_calBlocks`, `integral_calX`: the calibration blocks `(W'_i, β_i)` are independent of law
  `γ ⊗ P^{⊗4}`, so `E X̄ = 1 + m_A/4` with `m_A` the mean of the block term (`calMean`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage.N3

open BcoDim BcoDim.Count BcoDim.Stage

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

section Defs

variable (P : OctParams) (O : ROracle E) (φ : E → ℝ)

/-- The mean over the probe of the centred observation of parameter `θ` at `z + s w`. -/
def calU (s : ℝ) (z : E) (θ : O.Θ) : ℝ := ∫ w, (O.ev θ (z + s • w) - φ (z + s • w)) ∂stdGaussian E

/-- The block term of the calibration, `ζ̄(b)² - C(w', b)²`, as a function of the calibration direction and the
block. -/
def calA (s : ℝ) (z : E) (p : E × (Fin 4 → O.Θ)) : ℝ :=
  zbar O φ s z p.2 ^ 2 - calBlk O (z + s • p.1) p.2 ^ 2

/-- The mean of the block term. -/
def calMean (s : ℝ) (z : E) : ℝ := ∫ p, calA O φ s z p ∂pairLaw E O

/-- The calibration statistic of a step, `X̄ = (Σ_i ζ̄_i² + 2 B₀ P)/(4 B₀)`. -/
def calX (q : StState E) (ζ : CInF E P.B0 O.Θ) : ℝ :=
  (∑ i, zbar O φ P.s (q.1 + q.2.1) (ζ.2 i) ^ 2 + 2 * P.B0 * cPad P O q ζ) / (4 * P.B0)

end Defs

/-! ### Bounds -/

section Bounds

variable {P : OctParams} {O : ROracle E} {φ : E → ℝ} {ℓ : ℝ}

theorem measurable_ev_affine (O : ROracle E) (θ : O.Θ) (z : E) (s : ℝ) :
    Measurable fun w : E => O.ev θ (z + s • w) :=
  measurable_ev_comp O measurable_const (measurable_const.add (measurable_id.const_smul s))

theorem integrable_ev_sub_affine (hO : StageOracleF O φ ℓ) (θ : O.Θ) (z : E) (s : ℝ) :
    Integrable (fun w : E => O.ev θ (z + s • w) - φ (z + s • w)) (stdGaussian E) :=
  integrable_of_abs_le ((measurable_ev_affine O θ z s).sub
    (hO.measurable_mean.comp (measurable_const.add (measurable_id.const_smul s))))
    fun _ => hO.abs_ev_sub_le θ _

/-- `ζ̄(b) = U(b 0) - U(b 1)`, by the symmetry `w ↦ -w` of the standard Gaussian law. -/
theorem zbar_eq_calU (hO : StageOracleF O φ ℓ) (s : ℝ) (z : E) (b : Fin 4 → O.Θ) :
    zbar O φ s z b = calU O φ s z (b 0) - calU O φ s z (b 1) := by
  have hi' : Integrable (fun w : E => O.ev (b 1) (z - s • w) - φ (z - s • w)) (stdGaussian E) :=
    integrable_of_abs_le ((measurable_ev_comp O measurable_const (measurable_const.sub
      (measurable_id.const_smul s))).sub (hO.measurable_mean.comp (measurable_const.sub
      (measurable_id.const_smul s)))) fun w => hO.abs_ev_sub_le (b 1) _
  unfold zbar zBlk calU
  rw [integral_sub (integrable_ev_sub_affine hO (b 0) z s) hi']
  congr 1
  have h := integral_neg_eq (E := E) (fun w : E => O.ev (b 1) (z + s • w) - φ (z + s • w))
  simp only [smul_neg, ← sub_eq_add_neg] at h
  exact h

/-- `|ζ̄| ≤ 1`. -/
theorem abs_zbar_le_one (hO : StageOracleF O φ ℓ) (s : ℝ) (z : E) (b : Fin 4 → O.Θ) : |zbar O φ s z b| ≤ 1 := by
  rw [zbar_eq_calU hO]
  unfold calU
  rw [← integral_sub (integrable_ev_sub_affine hO (b 0) z s) (integrable_ev_sub_affine hO (b 1) z s)]
  have h := norm_integral_le_of_norm_le_const (μ := stdGaussian E) (C := 1)
    (f := fun w => (O.ev (b 0) (z + s • w) - φ (z + s • w)) - (O.ev (b 1) (z + s • w) - φ (z + s • w)))
    (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs]
      have e : (O.ev (b 0) (z + s • w) - φ (z + s • w)) - (O.ev (b 1) (z + s • w) - φ (z + s • w)) =
          O.ev (b 0) (z + s • w) - O.ev (b 1) (z + s • w) := by ring
      rw [e]
      exact hO.range _ _ _)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

theorem zbar_sq_mem (hO : StageOracleF O φ ℓ) (s : ℝ) (z : E) (b : Fin 4 → O.Θ) :
    zbar O φ s z b ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have h := abs_zbar_le_one hO s z b
  refine ⟨sq_nonneg _, ?_⟩
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) h

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem calBlk_sq_mem
    (hO : StageOracleF O φ ℓ) (p : E) (b : Fin 4 → O.Θ) : calBlk O p b ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (abs_calBlk_le hO p b)

theorem calA_mem (hO : StageOracleF O φ ℓ) (s : ℝ) (z : E) (p : E × (Fin 4 → O.Θ)) :
    calA O φ s z p ∈ Set.Icc (-1 : ℝ) 1 := by
  have h1 := zbar_sq_mem hO s z p.2
  have h2 := calBlk_sq_mem hO (z + s • p.1) p.2
  unfold calA
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The padding is never clipped: `P = 2 - Σ_i C_i²/(2 B₀)`. -/
theorem cPad_eq_cal (hO : StageOracleF O φ ℓ) (hB : 0 < P.B0) (q : StState E) (ζ : CInF E P.B0 O.Θ) :
    cPad P O q ζ = 2 - (∑ i, cCal P O q ζ i ^ 2) / (2 * P.B0) := by
  have hB' : (0 : ℝ) < P.B0 := Nat.cast_pos.2 hB
  have hs : ∑ i, cCal P O q ζ i ^ 2 ≤ P.B0 := by
    calc ∑ i, cCal P O q ζ i ^ 2 ≤ ∑ _i : Fin P.B0, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
          (calBlk_sq_mem hO (q.1 + q.2.1 + P.s • ζ.1.2 i) (ζ.2 i)).2
      _ = P.B0 := by simp
  have h2 : (∑ i, cCal P O q ζ i ^ 2) / (2 * P.B0) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  unfold cPad
  rw [max_eq_left (by linarith)]

omit [BorelSpace E] in
/-- `X̄ - 1 = Σ_i A(W'_i, β_i)/(4 B₀)`. -/
theorem calX_sub_one (hO : StageOracleF O φ ℓ) (hB : 0 < P.B0) (q : StState E) (ζ : CInF E P.B0 O.Θ) :
    calX P O φ q ζ - 1 = (∑ i, calA O φ P.s (q.1 + q.2.1) (ζ.1.2 i, ζ.2 i)) / (4 * P.B0) := by
  have hB' : (P.B0 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hB.ne'
  have e : ∀ i, cCal P O q ζ i = calBlk O (q.1 + q.2.1 + P.s • ζ.1.2 i) (ζ.2 i) := fun i => rfl
  unfold calX calA
  rw [cPad_eq_cal hO hB, Finset.sum_sub_distrib]
  simp only [e]
  field_simp
  ring

theorem abs_calX_sub_one_le (hO : StageOracleF O φ ℓ) (hB : 0 < P.B0) (q : StState E) (ζ : CInF E P.B0 O.Θ) :
    |calX P O φ q ζ - 1| ≤ 1 / 4 := by
  have hB' : (0 : ℝ) < P.B0 := Nat.cast_pos.2 hB
  rw [calX_sub_one hO hB, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * P.B0), div_le_iff₀ (by positivity)]
  calc |∑ i, calA O φ P.s (q.1 + q.2.1) (ζ.1.2 i, ζ.2 i)|
      ≤ ∑ i, |calA O φ P.s (q.1 + q.2.1) (ζ.1.2 i, ζ.2 i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin P.B0, (1 : ℝ) := Finset.sum_le_sum fun i _ => abs_le.2 (calA_mem hO _ _ _)
    _ = 1 / 4 * (4 * P.B0) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring

theorem calX_ge (hO : StageOracleF O φ ℓ) (hB : 0 < P.B0) (q : StState E) (ζ : CInF E P.B0 O.Θ) :
    3 / 4 ≤ calX P O φ q ζ := by
  have h := abs_calX_sub_one_le hO hB q ζ
  rw [abs_le] at h
  linarith [h.1]

end Bounds

/-! ### The law of the calibration blocks -/

section Law

variable {O : ROracle E} {φ : E → ℝ} {ℓ : ℝ}

/-- Under the law of the canonical input, the calibration blocks `(W'_i, β_i)` are independent of law
`γ ⊗ P^{⊗4}`. -/
theorem measurePreserving_calBlocks
    (O : ROracle E) (B : ℕ) :
    MeasurePreserving (fun ζ : CInF E B O.Θ => fun i => (ζ.1.2 i, ζ.2 i)) (cinLawF E O B)
      (Measure.pi fun _ : Fin B => pairLaw E O) := by
  have h1 : MeasurePreserving (fun ζ : CInF E B O.Θ => (ζ.1.2, ζ.2)) (cinLawF E O B)
      ((Measure.pi fun _ : Fin B => stdGaussian E).prod
        (Measure.pi fun _ : Fin B => Measure.pi fun _ : Fin 4 => O.P)) := by
    refine ⟨(measurable_snd.comp measurable_fst).prodMk measurable_snd, ?_⟩
    unfold cinLawF
    have e := Measure.map_prod_map ((Measure.pi fun _ : Fin (B + 1) => stdGaussian E).prod
      (Measure.pi fun _ : Fin B => stdGaussian E))
      (Measure.pi fun _ : Fin B => Measure.pi fun _ : Fin 4 => O.P) measurable_snd measurable_id
    rw [Measure.map_snd_prod, measure_univ, one_smul, Measure.map_id] at e
    rw [e]
    rfl
  have h2 := (measurePreserving_arrowProdEquivProdArrow E (Fin 4 → O.Θ) (Fin B) (fun _ => stdGaussian E)
    (fun _ => Measure.pi fun _ : Fin 4 => O.P)).symm
  exact h2.comp h1

theorem measurable_calA (hφ : Measurable φ) (s : ℝ) (z : E) : Measurable (calA O φ s z) := by
  have h1 : Measurable fun p : E × (Fin 4 → O.Θ) => zbar O φ s z p.2 :=
    (measurable_zbar O φ hφ s).comp (measurable_const.prodMk measurable_snd)
  have hp : Measurable fun p : E × (Fin 4 → O.Θ) => z + s • p.1 :=
    measurable_const.add (measurable_fst.const_smul s)
  have h2 : Measurable fun p : E × (Fin 4 → O.Θ) => calBlk O (z + s • p.1) p.2 :=
    (measurable_ev_comp O ((measurable_pi_apply 2).comp measurable_snd) hp).sub
      (measurable_ev_comp O ((measurable_pi_apply 3).comp measurable_snd) hp)
  unfold calA
  exact (h1.pow_const 2).sub (h2.pow_const 2)

theorem integrable_calA (hO : StageOracleF O φ ℓ) (s : ℝ) (z : E) :
    Integrable (calA O φ s z) (pairLaw E O) :=
  integrable_of_abs_le (measurable_calA hO.measurable_mean s z) fun p => abs_le.2 (calA_mem hO s z p)

/-- `E X̄ = 1 + m_A/4`. -/
theorem integral_calX (P : OctParams) (hO : StageOracleF O φ ℓ) (hB : 0 < P.B0) (q : StState E) :
    ∫ ζ, calX P O φ q ζ ∂cinLawF E O P.B0 = 1 + calMean O φ P.s (q.1 + q.2.1) / 4 := by
  set z := q.1 + q.2.1
  have hB' : (P.B0 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hB.ne'
  have hmp := measurePreserving_calBlocks O P.B0
  set G : (Fin P.B0 → E × (Fin 4 → O.Θ)) → ℝ := fun u => ∑ i, calA O φ P.s z (u i) with hG
  have hAm : Measurable (calA O φ P.s z) := measurable_calA hO.measurable_mean P.s z
  have hGm : Measurable G := Finset.measurable_sum _ fun i _ => hAm.comp (measurable_pi_apply i)
  have hev : ∀ i : Fin P.B0, Integrable (fun u : Fin P.B0 → E × (Fin 4 → O.Θ) => calA O φ P.s z (u i))
      (Measure.pi fun _ : Fin P.B0 => pairLaw E O) := fun i =>
    integrable_comp_eval_pi (pairLaw E O) (integrable_calA hO P.s z) i
  have e : ∀ ζ, calX P O φ q ζ = 1 + G (fun i => (ζ.1.2 i, ζ.2 i)) / (4 * P.B0) := fun ζ => by
    have := calX_sub_one hO hB q ζ; simp only [hG]; linarith
  simp_rw [e]
  have hGi : Integrable (fun ζ : CInF E P.B0 O.Θ => G (fun i => (ζ.1.2 i, ζ.2 i)) / (4 * P.B0))
      (cinLawF E O P.B0) := by
    refine (integrable_of_abs_le (hGm.comp hmp.measurable) (C := P.B0) fun ζ => ?_).div_const _
    calc |G (fun i => (ζ.1.2 i, ζ.2 i))| ≤ ∑ i, |calA O φ P.s z (ζ.1.2 i, ζ.2 i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin P.B0, (1 : ℝ) := Finset.sum_le_sum fun i _ => abs_le.2 (calA_mem hO _ _ _)
      _ = P.B0 := by simp
  rw [integral_add (integrable_const _) hGi, integral_const, probReal_univ, one_smul, integral_div]
  have hmap : ∫ ζ, G (fun i => (ζ.1.2 i, ζ.2 i)) ∂cinLawF E O P.B0 =
      ∫ u, G u ∂(Measure.pi fun _ : Fin P.B0 => pairLaw E O) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hGm.aestronglyMeasurable]
  rw [hmap]
  simp only [hG]
  rw [integral_finsetSum _ fun i _ => hev i]
  have hc : ∀ i : Fin P.B0, ∫ u, calA O φ P.s z (u i) ∂(Measure.pi fun _ : Fin P.B0 => pairLaw E O) =
      calMean O φ P.s z := fun i =>
    integral_comp_eval_pi (pairLaw E O) (integrable_calA hO P.s z).aestronglyMeasurable i
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end Law

end

end BcoDim.Stage.N3
