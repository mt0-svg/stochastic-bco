/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Stage.N3.Couple
public import BcoDim.Oct30.Stage.N3.Law
public import BcoDim.Oct30.Stage.N3.Machine

@[expose] public section

/-!
# The three chains of the calibrated stage

The input of step `k` of `stageN`, regrouped: the coins and the noise `ζ = (c, z)`, then the `B₀ + 1` Gaussian
directions `V` (`W_i = V (castSucc i)`, `Ξ = V (last B₀)`). Given `ζ`, the noise of a step is linear in `V`:
`nzN ζ V = Σ_j a_j(ζ) V_j` with `a_i = -ζ_i k` on `W_i` (`ζ_i = pairD (c i) i z`, `k = hκ/(4B₀)`) and
`a_B = (ηκ/4)(2 B₀ padP)^{1/2}` on `Ξ` (`nzN_eq`). Its squared norm of coefficients is `S(ζ) = 2 h' ν X(ζ)`, with
`h' = h/2` and `X = statX` (`nzS_eq`), so `nzN ζ V = S^{1/2} Z` with `Z = zdirN ζ V` a unit combination of the `V_j`
(`nzN_eq_smul`, `sum_uN_sq`).

The three chains, all with the relaxation `a' = 1/(2 T_B)` and the step `h'`:
* the stage, `stXN`: the point of `stepXN`, `(1 - a') x - (h'/B₀) Σ_i X(W_i) + nzN ζ V` (`stXN_eq`);
* the chain with the exact gradient and the same noise, `tildeXN`: `(1 - a') x - h' ∇f̂(c + x) + nzN ζ V`;
* the Gaussian ULA chain at temperature `ν`, `ulaXN`: `(1 - a') x - h' ∇f̂(c + x) + (2 h' ν)^{1/2} Z`.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Oct30.Stage.N3

open BcoDim.Oct30 BcoDim.Oct30.Count BcoDim.Oct30.Machine BcoDim.Oct30.Stage

noncomputable section

/-- The coins and the noise of a step. -/
abbrev ZetaN (B : ℕ) : Type := (Fin B → Bool) × (ℕ → ℝ)

/-- The input of a step, regrouped: the coins and the noise, then the `B + 1` Gaussian directions. -/
abbrev InN (E : Type) (B : ℕ) : Type := ZetaN B × (Fin (B + 1) → E)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

section Noise

variable (P : OctParams)

/-- `k = h κ/(4 B₀)`, the coefficient of a direction in the noise of a step. -/
def kN : ℝ := P.h / 2 * P.κ / (2 * P.B0)

/-- The coefficients of the noise of a step on its `B₀ + 1` directions. -/
def nzCoef (ζ : ZetaN P.B0) (j : Fin (P.B0 + 1)) : ℝ :=
  if h : (j : ℕ) < P.B0 then -(pairD (ζ.1 ⟨j, h⟩) j ζ.2 * kN P)
  else P.η * P.κ / 4 * Real.sqrt (2 * P.B0 * padP P.B0 ζ.1 ζ.2)

theorem nzCoef_castSucc (ζ : ZetaN P.B0) (i : Fin P.B0) :
    nzCoef P ζ i.castSucc = -(pairD (ζ.1 i) i ζ.2 * kN P) := by
  simp only [nzCoef, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta]

theorem nzCoef_last (ζ : ZetaN P.B0) :
    nzCoef P ζ (Fin.last P.B0) = P.η * P.κ / 4 * Real.sqrt (2 * P.B0 * padP P.B0 ζ.1 ζ.2) := by
  simp only [nzCoef, Fin.val_last, lt_irrefl, ↓reduceDIte]

/-- The noise of a step. -/
def nzN (ζ : ZetaN P.B0) (V : Fin (P.B0 + 1) → E) : E := ∑ j, nzCoef P ζ j • V j

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem nzN_eq (ζ : ZetaN P.B0) (V : Fin (P.B0 + 1) → E) :
    nzN P ζ V = -(∑ i : Fin P.B0, pairD (ζ.1 i) i ζ.2 • ((P.h / 2 * P.κ / (2 * P.B0)) • V i.castSucc)) +
      (P.η * P.κ / 4 * Real.sqrt (2 * P.B0 * padP P.B0 ζ.1 ζ.2)) • V (Fin.last P.B0) := by
  unfold nzN
  rw [Fin.sum_univ_castSucc, nzCoef_last, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nzCoef_castSucc, neg_smul, mul_smul]
  rfl

/-- The squared norm of the coefficients. -/
def nzS (ζ : ZetaN P.B0) : ℝ := ∑ j, nzCoef P ζ j ^ 2

theorem nzS_nonneg (ζ : ZetaN P.B0) : 0 ≤ nzS P ζ := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `S(ζ) = 2 h' ν X(ζ)`. -/
theorem nzS_eq (hB : 0 < P.B0) (hκ : P.κ ≠ 0) (hC0 : P.C0 ≠ 0) (hn : (P.n : ℝ) ≠ 0) (ζ : ZetaN P.B0) :
    nzS P ζ = 2 * (P.h / 2) * P.ν * statX P.B0 ζ.1 ζ.2 := by
  have hB' : (P.B0 : ℝ) ≠ 0 := (Nat.cast_pos.2 hB).ne'
  unfold nzS
  rw [Fin.sum_univ_castSucc, nzCoef_last]
  simp_rw [nzCoef_castSucc]
  rw [mul_pow, Real.sq_sqrt (by have := padP_nonneg P.B0 ζ.1 ζ.2; positivity)]
  unfold statX sqSum kN OctParams.ν OctParams.h OctParams.η
  have e : ∀ i : Fin P.B0, (-(pairD (ζ.1 i) i ζ.2 * (P.B0 * (P.G / (P.C0 * P.κ ^ 2 * P.n)) / 2 * P.κ /
      (2 * P.B0)))) ^ 2 = (P.G / (P.C0 * P.κ ^ 2 * P.n) * P.κ / 4) ^ 2 * pairD (ζ.1 i) i ζ.2 ^ 2 := fun i => by
    field_simp
    ring
  simp_rw [e]
  rw [← Finset.mul_sum]
  field_simp

/-- The unit coefficients of the direction of the noise. -/
def uN (ζ : ZetaN P.B0) (j : Fin (P.B0 + 1)) : ℝ :=
  if nzS P ζ = 0 then (if j = Fin.last P.B0 then 1 else 0) else nzCoef P ζ j / Real.sqrt (nzS P ζ)

theorem sum_uN_sq (ζ : ZetaN P.B0) : ∑ j, uN P ζ j ^ 2 = 1 := by
  unfold uN
  by_cases h : nzS P ζ = 0
  · simp only [ite_eq_left h]
    rw [Finset.sum_eq_single (Fin.last P.B0)]
    · simp
    · intro j _ hj
      simp [hj]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · simp only [ite_eq_right h, div_pow]
    rw [Real.sq_sqrt (nzS_nonneg P ζ), ← Finset.sum_div]
    exact div_self h

/-- The direction of the noise, `Z = Σ_j u_j V_j`. -/
def zdirN (ζ : ZetaN P.B0) (V : Fin (P.B0 + 1) → E) : E := ∑ j, uN P ζ j • V j

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `nzN ζ V = S(ζ)^{1/2} Z`. -/
theorem nzN_eq_smul (ζ : ZetaN P.B0) (V : Fin (P.B0 + 1) → E) :
    nzN P ζ V = Real.sqrt (nzS P ζ) • zdirN P ζ V := by
  unfold nzN zdirN uN
  by_cases h : nzS P ζ = 0
  · have hz : ∀ j, nzCoef P ζ j = 0 := fun j =>
      pow_eq_zero_iff (n := 2) (by norm_num) |>.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h j (Finset.mem_univ _))
    simp [hz, h]
  · have hs : 0 < Real.sqrt (nzS P ζ) := Real.sqrt_pos.2 (lt_of_le_of_ne (nzS_nonneg P ζ) (Ne.symm h))
    simp only [ite_eq_right h, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    field_simp

theorem measurable_nzCoef_z (c : Fin P.B0 → Bool) (j : Fin (P.B0 + 1)) :
    Measurable fun z : ℕ → ℝ => nzCoef P (c, z) j := by
  unfold nzCoef
  split_ifs
  · exact (((measurable_pairD _ _).mul_const _)).neg
  · exact ((measurable_padP P.B0 c).const_mul _).sqrt.const_mul _

theorem measurable_nzCoef (j : Fin (P.B0 + 1)) : Measurable fun ζ : ZetaN P.B0 => nzCoef P ζ j :=
  measurable_of_coins (f := Prod.fst) measurable_fst (g := fun c ζ => nzCoef P (c, ζ.2) j)
    fun c => (measurable_nzCoef_z P c j).comp measurable_snd

theorem measurable_nzS : Measurable (nzS P) :=
  Finset.measurable_sum _ fun j _ => (measurable_nzCoef P j).pow_const 2

theorem measurable_uN (j : Fin (P.B0 + 1)) : Measurable fun ζ : ZetaN P.B0 => uN P ζ j := by
  unfold uN
  exact Measurable.ite (measurable_nzS P (measurableSet_singleton 0)) measurable_const
    ((measurable_nzCoef P j).div (measurable_nzS P).sqrt)

theorem measurable_nzN : Measurable fun ξ : InN E P.B0 => nzN P ξ.1 ξ.2 :=
  Finset.measurable_sum _ fun j _ =>
    ((measurable_nzCoef P j).comp measurable_fst).smul ((measurable_pi_apply j).comp measurable_snd)

theorem measurable_zdirN : Measurable fun ξ : InN E P.B0 => zdirN P ξ.1 ξ.2 :=
  Finset.measurable_sum _ fun j _ =>
    ((measurable_uN P j).comp measurable_fst).smul ((measurable_pi_apply j).comp measurable_snd)

theorem measurable_zdirN_right (ζ : ZetaN P.B0) : Measurable (zdirN (E := E) P ζ) :=
  Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).const_smul _

/-- For each `ζ`, the direction `Z` of the noise is a standard Gaussian. -/
theorem map_zdirN_std (ζ : ZetaN P.B0) :
    (Measure.pi fun _ : Fin (P.B0 + 1) => stdGaussian E).map (zdirN P ζ) = stdGaussian E :=
  map_sum_smul_std (uN P ζ) (sum_uN_sq P ζ)

end Noise

section Chains

variable (P : OctParams) (φ : E → ℝ)

/-- The point after a step of the stage, from the regrouped input. -/
def stXN (q : StState E) (ξ : InN E P.B0) : E :=
  stepXN P (q, (ξ.1.1, ξ.2)) (fixedHist φ (stepPtN P) (4 * P.B0) (q, (ξ.1.1, ξ.2)) ξ.1.2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A step of `stageN` is `cStep` of `stXN` on the regrouped input. -/
theorem cStep_stXN (q : StState E) (ξ : InN E P.B0) :
    cStep (burnN P) (stXN P φ) q ξ = fixedStep (4 * P.B0) (stepPtN P) (stepNextN P) φ q ((ξ.1.1, ξ.2), ξ.1.2) :=
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem stXN_eq (q : StState E) (ξ : InN E P.B0) :
    stXN P φ q ξ = ((1 - (2 * P.TB)⁻¹) • q.2.1 -
      (P.h / 2 / P.B0) • ∑ i : Fin P.B0, pairEst P φ (q.1 + q.2.1) (ξ.2 i.castSucc)) + nzN P ξ.1 ξ.2 := by
  have e := stepXN_sub_eq P φ q ξ.1.1 ξ.2 ξ.1.2 0
  rw [sub_zero, sub_zero] at e
  unfold stXN
  rw [e, nzN_eq]
  abel

theorem measurable_stXN (hφ : Measurable φ) : Measurable fun p : StState E × InN E P.B0 => stXN P φ p.1 p.2 := by
  have h := measurable_fixedStep (4 * P.B0) (measurable_stepPtN (E := E) P) (measurable_stepNextN P) hφ
  have hr : Measurable fun p : StState E × InN E P.B0 => (p.1, ((p.2.1.1, p.2.2), p.2.1.2)) :=
    measurable_fst.prodMk (((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)).prodMk (measurable_snd.comp (measurable_fst.comp measurable_snd)))
  exact (measurable_fst.comp measurable_snd).comp (h.comp hr)

/-- The point after a step of the chain with the exact gradient and the noise of the stage. -/
def tildeXN (q : StState E) (ξ : InN E P.B0) : E :=
  ((1 - (2 * P.TB)⁻¹) • q.2.1 - (P.h / 2) • steinGrad φ P.s (q.1 + q.2.1)) + nzN P ξ.1 ξ.2

/-- The point after a step of the Gaussian ULA chain at the step `h/2` and the temperature `ν`. -/
def ulaXN (q : StState E) (Z : E) : E :=
  ((1 - (2 * P.TB)⁻¹) • q.2.1 - (P.h / 2) • steinGrad φ P.s (q.1 + q.2.1)) + Real.sqrt (2 * (P.h / 2) * P.ν) • Z

/-- The ULA chain driven by the direction of the noise of the stage. -/
def ulaZN (q : StState E) (ξ : InN E P.B0) : E := ulaXN P φ q (zdirN P ξ.1 ξ.2)

/-- The drift of the chains with the exact gradient. -/
def driftExN (q : StState E) : E := (1 - (2 * P.TB)⁻¹) • q.2.1 - (P.h / 2) • steinGrad φ P.s (q.1 + q.2.1)

theorem measurable_driftExN (hg : Continuous (steinGrad φ P.s)) : Measurable (driftExN (E := E) P φ) :=
  ((measurable_fst.comp measurable_snd).const_smul _).sub
    ((hg.measurable.comp (measurable_fst.add (measurable_fst.comp measurable_snd))).const_smul _)

theorem measurable_tildeXN (hg : Continuous (steinGrad φ P.s)) :
    Measurable fun p : StState E × InN E P.B0 => tildeXN P φ p.1 p.2 :=
  ((measurable_driftExN P φ hg).comp measurable_fst).add ((measurable_nzN P).comp measurable_snd)

theorem measurable_ulaXN (hg : Continuous (steinGrad φ P.s)) :
    Measurable fun p : StState E × E => ulaXN P φ p.1 p.2 :=
  ((measurable_driftExN P φ hg).comp measurable_fst).add (measurable_snd.const_smul _)

theorem measurable_ulaZN (hg : Continuous (steinGrad φ P.s)) :
    Measurable fun p : StState E × InN E P.B0 => ulaZN P φ p.1 p.2 :=
  (measurable_ulaXN P φ hg).comp (measurable_fst.prodMk ((measurable_zdirN P).comp measurable_snd))

end Chains

end

end BcoDim.Oct30.Stage.N3
