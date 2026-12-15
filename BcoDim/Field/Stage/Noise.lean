/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Stage.Calib

@[expose] public section

/-!
# The noise identity of a field step

The chain with the exact gradient `x̃` injects at a step `-k Σ_i ζ̄_i W_i + k (2 B₀ P)^{1/2} Ξ`, `k = η κ/4`
(`tX`). Given the stage's state, the calibration directions and the blocks, the coefficients are fixed and the
directions `W_i`, `Ξ` are independent standard Gaussians; the coefficients have square sum `4 B₀ X̄`
(`zfCoef_sq_sum`), so `Z = (4 B₀ X̄)^{-1/2} (-Σ_i ζ̄_i W_i + (2 B₀ P)^{1/2} Ξ)` (`Zf`) is a standard Gaussian vector
(`map_Zf`), and the injected noise is `(2 h' ν X̄)^{1/2} Z` with `h' = h/2` (`tX_eq`, from `2 h' ν = 4 B₀ k²`).

* `lintegral_cinLawF_Zf`: under the law of the canonical input, `Z` is a standard Gaussian vector given the calibration
  directions and the blocks: `E H(W', β, Z) = E_{W', β} E_{Z ~ N(0, I)} H(W', β, Z)`.
* `map_cinLawF_Zf`: at every state, `Z` has law `N(0, I)`.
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

/-- The calibration statistic as a function of the calibration directions and the blocks. -/
def calXW (q : StState E) (W' : Fin P.B0 → E) (β : Fin P.B0 → Fin 4 → O.Θ) : ℝ :=
  (∑ i, zbar O φ P.s (q.1 + q.2.1) (β i) ^ 2 + 2 * P.B0 * padW P O q W' β) / (4 * P.B0)

/-- The coefficients of the noise direction on the directions `W_i` and `Ξ`. -/
def zfCoef (q : StState E) (W' : Fin P.B0 → E) (β : Fin P.B0 → Fin 4 → O.Θ) : Fin (P.B0 + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ)
    (fun i => -zbar O φ P.s (q.1 + q.2.1) (β i) / Real.sqrt (4 * P.B0 * calXW P O φ q W' β))
    (Real.sqrt (2 * P.B0 * padW P O q W' β) / Real.sqrt (4 * P.B0 * calXW P O φ q W' β))

/-- The noise direction of a step: `Z = (4 B₀ X̄)^{-1/2} (-Σ_i ζ̄_i W_i + (2 B₀ P)^{1/2} Ξ)`. -/
def Zf (q : StState E) (ζ : CInF E P.B0 O.Θ) : E :=
  (Real.sqrt (4 * P.B0 * calX P O φ q ζ))⁻¹ •
    (-(∑ i, zbar O φ P.s (q.1 + q.2.1) (ζ.2 i) • ζ.1.1 i.castSucc) +
      Real.sqrt (2 * P.B0 * cPad P O q ζ) • ζ.1.1 (Fin.last P.B0))

end Defs

section Law

variable {P : OctParams} {O : ROracle E} {φ : E → ℝ} {ℓ : ℝ}

omit [BorelSpace E] in
theorem calX_eq_calXW (q : StState E) (V : Fin (P.B0 + 1) → E) (W' : Fin P.B0 → E)
    (β : Fin P.B0 → Fin 4 → O.Θ) : calX P O φ q ((V, W'), β) = calXW P O φ q W' β := rfl

omit [BorelSpace E] in
theorem Zf_eq_sum (q : StState E) (V : Fin (P.B0 + 1) → E) (W' : Fin P.B0 → E) (β : Fin P.B0 → Fin 4 → O.Θ) :
    Zf P O φ q ((V, W'), β) = ∑ j, zfCoef P O φ q W' β j • V j := by
  rw [Fin.sum_univ_castSucc]
  simp only [zfCoef, Fin.snoc_castSucc, Fin.snoc_last]
  unfold Zf
  rw [calX_eq_calXW, cPad_eq_padW, smul_add, smul_neg, Finset.smul_sum]
  simp only [smul_smul, neg_div, neg_smul, Finset.sum_neg_distrib]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_eq_inv_mul]
  · rw [div_eq_inv_mul]

theorem zfCoef_sq_sum (hO : StageOracleF O φ ℓ) (hB : 0 < P.B0) (q : StState E) (W' : Fin P.B0 → E)
    (β : Fin P.B0 → Fin 4 → O.Θ) : ∑ j, zfCoef P O φ q W' β j ^ 2 = 1 := by
  have hB' : (0 : ℝ) < P.B0 := Nat.cast_pos.2 hB
  have hX : 3 / 4 ≤ calXW P O φ q W' β := calX_ge hO hB q ((0, W'), β)
  have h4 : 0 < 4 * P.B0 * calXW P O φ q W' β := by positivity
  have hP : 0 ≤ padW P O q W' β := le_max_right _ _
  rw [Fin.sum_univ_castSucc]
  simp only [zfCoef, Fin.snoc_castSucc, Fin.snoc_last, div_pow, neg_sq,
    Real.sq_sqrt h4.le, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * P.B0 * padW P O q W' β)]
  rw [← Finset.sum_div, ← add_div, div_eq_one_iff_eq h4.ne']
  unfold calXW
  field_simp

/-- Given the calibration directions and the blocks, the noise direction is a standard Gaussian vector. -/
theorem map_Zf (hO : StageOracleF O φ ℓ) (hB : 0 < P.B0) (q : StState E) (W' : Fin P.B0 → E)
    (β : Fin P.B0 → Fin 4 → O.Θ) :
    (Measure.pi fun _ : Fin (P.B0 + 1) => stdGaussian E).map (fun V => Zf P O φ q ((V, W'), β)) =
      stdGaussian E := by
  have e : (fun V : Fin (P.B0 + 1) → E => Zf P O φ q ((V, W'), β)) =
      fun V => ∑ j, zfCoef P O φ q W' β j • V j := funext fun V => Zf_eq_sum q V W' β
  rw [e]
  exact map_sum_smul_std _ (zfCoef_sq_sum hO hB q W' β)

theorem measurable_calX (hφ : Measurable φ) :
    Measurable fun p : StState E × CInF E P.B0 O.Θ => calX P O φ p.1 p.2 := by
  have hz : Measurable fun p : StState E × CInF E P.B0 O.Θ => p.1.1 + p.1.2.1 :=
    (measurable_fst.comp measurable_fst).add (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have hb : ∀ i : Fin P.B0, Measurable fun p : StState E × CInF E P.B0 O.Θ => p.2.2 i := fun i =>
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  unfold calX
  exact ((Finset.measurable_sum _ fun i _ => ((measurable_zbar O φ hφ P.s).comp (hz.prodMk (hb i))).pow_const 2).add
    (measurable_const.mul (measurable_cPad P O))).div_const _

theorem measurable_Zf (hφ : Measurable φ) :
    Measurable fun p : StState E × CInF E P.B0 O.Θ => Zf P O φ p.1 p.2 := by
  have hz : Measurable fun p : StState E × CInF E P.B0 O.Θ => p.1.1 + p.1.2.1 :=
    (measurable_fst.comp measurable_fst).add (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have hb : ∀ i : Fin P.B0, Measurable fun p : StState E × CInF E P.B0 O.Θ => p.2.2 i := fun i =>
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  have hV : ∀ j : Fin (P.B0 + 1), Measurable fun p : StState E × CInF E P.B0 O.Θ => p.2.1.1 j := fun j =>
    (measurable_pi_apply j).comp (measurable_fst.comp (measurable_fst.comp measurable_snd))
  unfold Zf
  exact ((measurable_const.mul (measurable_calX hφ)).sqrt.inv).smul
    ((Finset.measurable_sum _ fun i _ => ((measurable_zbar O φ hφ P.s).comp (hz.prodMk (hb i))).smul
      (hV _)).neg.add ((measurable_const.mul (measurable_cPad P O)).sqrt.smul (hV _)))

theorem measurable_Zf_left (hφ : Measurable φ) (q : StState E) :
    Measurable fun ζ : CInF E P.B0 O.Θ => Zf P O φ q ζ := by
  have h : Measurable fun ζ : CInF E P.B0 O.Θ => (q, ζ) := measurable_const.prodMk measurable_id
  have h2 := (measurable_Zf (P := P) (O := O) hφ).comp h
  exact h2

/-- Under the law of the canonical input, the noise direction is a standard Gaussian vector given the calibration
directions and the blocks. -/
theorem lintegral_cinLawF_Zf (hO : StageOracleF O φ ℓ) (hB : 0 < P.B0) (q : StState E)
    {H : ((Fin P.B0 → E) × (Fin P.B0 → Fin 4 → O.Θ)) → E → ℝ≥0∞}
    (hH : Measurable fun x : ((Fin P.B0 → E) × (Fin P.B0 → Fin 4 → O.Θ)) × E => H x.1 x.2) :
    ∫⁻ ζ, H (ζ.1.2, ζ.2) (Zf P O φ q ζ) ∂cinLawF E O P.B0 =
      ∫⁻ p, ∫⁻ z, H p z ∂stdGaussian E ∂((Measure.pi fun _ : Fin P.B0 => stdGaussian E).prod
        (Measure.pi fun _ : Fin P.B0 => Measure.pi fun _ : Fin 4 => O.P)) := by
  have hZ : Measurable fun ζ : CInF E P.B0 O.Θ => Zf P O φ q ζ :=
    measurable_Zf_left hO.measurable_mean q
  have hF : Measurable fun ζ : CInF E P.B0 O.Θ => H (ζ.1.2, ζ.2) (Zf P O φ q ζ) :=
    hH.comp (((measurable_snd.comp measurable_fst).prodMk measurable_snd).prodMk hZ)
  -- the canonical input regrouped as `(V, (W', β))`
  set e : CInF E P.B0 O.Θ → (Fin (P.B0 + 1) → E) × ((Fin P.B0 → E) × (Fin P.B0 → Fin 4 → O.Θ)) :=
    fun ζ => (ζ.1.1, (ζ.1.2, ζ.2)) with he
  have hmp : MeasurePreserving e (cinLawF E O P.B0) ((Measure.pi fun _ : Fin (P.B0 + 1) => stdGaussian E).prod
      ((Measure.pi fun _ : Fin P.B0 => stdGaussian E).prod
        (Measure.pi fun _ : Fin P.B0 => Measure.pi fun _ : Fin 4 => O.P))) := by
    unfold cinLawF
    exact measurePreserving_prodAssoc _ _ _
  set G : (Fin (P.B0 + 1) → E) × ((Fin P.B0 → E) × (Fin P.B0 → Fin 4 → O.Θ)) → ℝ≥0∞ :=
    fun x => H x.2 (Zf P O φ q ((x.1, x.2.1), x.2.2)) with hG
  have hGm : Measurable G := hF.comp (((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd)))
  have e1 : ∫⁻ ζ, H (ζ.1.2, ζ.2) (Zf P O φ q ζ) ∂cinLawF E O P.B0 =
      ∫⁻ x, G x ∂((Measure.pi fun _ : Fin (P.B0 + 1) => stdGaussian E).prod
        ((Measure.pi fun _ : Fin P.B0 => stdGaussian E).prod
          (Measure.pi fun _ : Fin P.B0 => Measure.pi fun _ : Fin 4 => O.P))) := by
    rw [← hmp.map_eq, lintegral_map hGm hmp.measurable]
  rw [e1, lintegral_prod_symm _ hGm.aemeasurable]
  refine lintegral_congr fun p => ?_
  have hHp : Measurable fun z : E => H p z := hH.comp (measurable_const.prodMk measurable_id)
  have hZV : Measurable fun V : Fin (P.B0 + 1) → E => Zf P O φ q ((V, p.1), p.2) := by
    have h : Measurable fun V : Fin (P.B0 + 1) → E => (((V, p.1), p.2) : CInF E P.B0 O.Θ) :=
      (measurable_id.prodMk measurable_const).prodMk measurable_const
    have h2 := hZ.comp h
    exact h2
  have hm := lintegral_map hHp hZV (μ := Measure.pi fun _ : Fin (P.B0 + 1) => stdGaussian E)
  rw [map_Zf hO hB q p.1 p.2] at hm
  exact hm.symm

/-- At every state the noise direction has law `N(0, I)`. -/
theorem map_cinLawF_Zf (hO : StageOracleF O φ ℓ) (hB : 0 < P.B0) (q : StState E) :
    (cinLawF E O P.B0).map (Zf P O φ q) = stdGaussian E := by
  have hZ : Measurable fun ζ : CInF E P.B0 O.Θ => Zf P O φ q ζ :=
    measurable_Zf_left hO.measurable_mean q
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF hZ]
  have h := lintegral_cinLawF_Zf hO hB q (H := fun _ z => F z) (hF.comp measurable_snd)
  rw [h]
  simp only [lintegral_const, measure_univ, mul_one]

end Law

/-! ### The injected noise -/

theorem two_h_nu_eq {P : OctParams} (hR : RegimeCore P) :
    2 * (P.h / 2) * P.ν = (P.h / 2 * P.κ / (2 * P.B0)) ^ 2 * (4 * P.B0) := by
  have hB : (0 : ℝ) < P.B0 := Nat.cast_pos.2 (stage_B0_pos hR)
  have hn := stage_n_pos P hR
  have hC := stage_C0_pos hR
  have hs := hR.pos_s
  unfold OctParams.h OctParams.η OctParams.ν OctParams.κ
  field_simp
  ring

/-- The chain with the exact gradient injects `(2 h' ν X̄)^{1/2} Z`. -/
theorem tX_eq {P : OctParams} {O : ROracle E} {φ : E → ℝ} {ℓ : ℝ} (hR : RegimeCore P) (hO : StageOracleF O φ ℓ)
    (q q' : StState E) (ζ : CInF E P.B0 O.Θ) :
    tX P O φ q q' ζ = driftExN P φ q' + Real.sqrt (2 * (P.h / 2) * P.ν * calX P O φ q ζ) • Zf P O φ q ζ := by
  have hB := stage_B0_pos hR
  have hB' : (0 : ℝ) < P.B0 := Nat.cast_pos.2 hB
  have hX : 3 / 4 ≤ calX P O φ q ζ := calX_ge hO hB q ζ
  have hk0 : 0 ≤ P.h / 2 * P.κ / (2 * P.B0) := by
    have := stage_h_pos hR
    have := stage_κ_ge hR
    positivity
  have hpc : P.η * P.κ / 4 = P.h / 2 * P.κ / (2 * P.B0) := by
    unfold OctParams.h
    field_simp
    ring
  have hcoef : Real.sqrt (2 * (P.h / 2) * P.ν * calX P O φ q ζ) * (Real.sqrt (4 * P.B0 * calX P O φ q ζ))⁻¹ =
      P.h / 2 * P.κ / (2 * P.B0) := by
    rw [two_h_nu_eq hR, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    have e : (P.h / 2 * P.κ / (2 * P.B0)) ^ 2 * (4 * P.B0) * calX P O φ q ζ * (4 * P.B0 * calX P O φ q ζ)⁻¹ =
        (P.h / 2 * P.κ / (2 * P.B0)) ^ 2 := by
      field_simp
    rw [e, Real.sqrt_sq hk0]
  unfold tX Zf
  rw [smul_smul, hcoef, hpc, smul_add, smul_neg, Finset.smul_sum]
  simp only [smul_smul, sub_eq_add_neg]
  rw [add_assoc]

end

end BcoDim.Stage.N3
