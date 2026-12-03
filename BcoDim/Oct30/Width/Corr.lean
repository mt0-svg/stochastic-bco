/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Width.ChaosIBP
public import BcoDim.Oct30.Width.CorrSeries

@[expose] public section

/-!
# The correlation of two fields under the diagonal coupling

For fields `Y, y : J → (ι → ℝ) → ℝ` in `L²(γ^ι)` and weights `γ ∈ [0, 1]^ι`,
`corr Y y γ r = Σ_j E[Y_j(Z) y_j(Z̃)]` with `Z̃ = cpl (r γ) Z Z'`. By the pairing of `Chaos.lean`,
`corr Y y γ r = Σ_α r^{|α|} c_α` with `c_α = γ^α Σ_j Ŷ_{j,α} ŷ_{j,α}` (`hasSum_corr`), and
`Σ_α |c_α| ≤ Σ_j (E Y_j² + E y_j²)/2` (`tsum_abs_ccoef_le`).

On `ι = Fin (n+1)`, for differentiable fields with continuous bounded partial derivatives and
linear growth (`Reg`), the derivative in `r` is `Σ_m γ_m corr (∂_m Y) (∂_m y) γ r` (`hasDerivAt_corr`:
termwise derivative, the reindexing `α = β + e_m` and the raising identity of `ChaosIBP.lean`). So
if `Σ_m γ_m Σ_j ∂_m Y_j(z) ∂_m y_j(z') ≥ 0` for all `z, z'`, the correlation is nondecreasing on
`[0, 1/2]` (`corr_monotoneOn`), and Markov's inequality for the series gives
`Σ_m γ_m Σ_j E[Z_m Y_j] E[Z_m y_j] ≤ 2 N² (corr(1/2) - Σ_j E Y_j E y_j + 2^{-N} Σ_j (E Y_j² + E y_j²)/2)`
(`corr_markov`).
-/

open MeasureTheory ProbabilityTheory Real

namespace BcoDim.Oct30.Width.Chaos

open BcoDim.Oct30.Width.Markov (deg ser)

section General

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- The correlation `Σ_j E[Y_j(Z) y_j(Z̃)]` under the coupling of weights `r γ`. -/
noncomputable def corr (Y y : J → (ι → ℝ) → ℝ) (γ : ι → ℝ) (r : ℝ) : ℝ :=
  ∑ j, ∫ p, Y j p.1 * y j (cpl (fun i => r * γ i) p.1 p.2) ∂((gpi ι).prod (gpi ι))

/-- The coefficients `γ^α Σ_j Ŷ_{j,α} ŷ_{j,α}`. -/
noncomputable def ccoef (Y y : J → (ι → ℝ) → ℝ) (γ : ι → ℝ) (α : ι → ℕ) : ℝ :=
  mpow γ α * ∑ j, hcoef (Y j) α * hcoef (y j) α

theorem mpow_smul (r : ℝ) (γ : ι → ℝ) (α : ι → ℕ) :
    mpow (fun i => r * γ i) α = r ^ deg α * mpow γ α := by
  simp only [mpow, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, deg]

theorem mpow_add (γ : ι → ℝ) (a b : ι → ℕ) : mpow γ (a + b) = mpow γ a * mpow γ b := by
  simp only [mpow, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem mpow_zero (γ : ι → ℝ) : mpow γ 0 = 1 := by simp [mpow]

theorem mpow_single [DecidableEq ι] (γ : ι → ℝ) (m : ι) : mpow γ (Pi.single m 1) = γ m := by
  unfold mpow
  rw [Finset.prod_eq_single m (fun i _ hi => by rw [Pi.single_eq_of_ne hi, pow_zero]) (by simp)]
  simp

theorem abs_mpow_le_one {γ : ι → ℝ} (hγ : ∀ i, |γ i| ≤ 1) (α : ι → ℕ) : |mpow γ α| ≤ 1 := by
  rw [mpow, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hγ i)

theorem sq_mul_le_one {r g : ℝ} (hr : |r| ≤ 1) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) : (r * g) ^ 2 ≤ 1 := by
  rw [mul_pow]
  calc r ^ 2 * g ^ 2 ≤ 1 * 1 :=
        mul_le_mul ((sq_le_one_iff_abs_le_one r).2 hr) (pow_le_one₀ hg0 hg1) (sq_nonneg g) zero_le_one
    _ = 1 := one_mul 1

theorem hpsi_zero (x : ι → ℝ) : hpsi 0 x = 1 := by
  simp [hpsi, hn]

theorem hpsi_single [DecidableEq ι] (m : ι) (x : ι → ℝ) : hpsi (Pi.single m 1) x = x m := by
  unfold hpsi
  rw [Finset.prod_eq_single m (fun i _ hi => by simp [Pi.single_eq_of_ne hi, hn]) (by simp)]
  simp [hn]

theorem hcoef_zero (G : (ι → ℝ) → ℝ) : hcoef G 0 = ∫ x, G x ∂(gpi ι) := by
  unfold hcoef
  simp only [hpsi_zero, one_mul]

theorem hcoef_single [DecidableEq ι] (G : (ι → ℝ) → ℝ) (m : ι) :
    hcoef G (Pi.single m 1) = ∫ x, x m * G x ∂(gpi ι) := by
  unfold hcoef
  simp only [hpsi_single]

theorem ccoef_zero (Y y : J → (ι → ℝ) → ℝ) (γ : ι → ℝ) :
    ccoef Y y γ 0 = ∑ j, (∫ x, Y j x ∂(gpi ι)) * ∫ x, y j x ∂(gpi ι) := by
  simp only [ccoef, mpow_zero, one_mul, hcoef_zero]

theorem ccoef_single [DecidableEq ι] (Y y : J → (ι → ℝ) → ℝ) (γ : ι → ℝ) (m : ι) :
    ccoef Y y γ (Pi.single m 1) =
      γ m * ∑ j, (∫ x, x m * Y j x ∂(gpi ι)) * ∫ x, x m * y j x ∂(gpi ι) := by
  simp only [ccoef, mpow_single, hcoef_single]

variable {Y y : J → (ι → ℝ) → ℝ} {γ : ι → ℝ}

theorem summable_abs_ccoef (hY : ∀ j, MemLp (Y j) 2 (gpi ι)) (hy : ∀ j, MemLp (y j) 2 (gpi ι))
    (hγ : ∀ i, |γ i| ≤ 1) : Summable fun α => |ccoef Y y γ α| :=
  Summable.of_norm_bounded (summable_sum fun j _ => summable_abs_hcoef_mul (hY j) (hy j)) fun α => by
    rw [Real.norm_eq_abs, abs_abs, ccoef, abs_mul]
    calc |mpow γ α| * |∑ j, hcoef (Y j) α * hcoef (y j) α|
        ≤ 1 * ∑ j, |hcoef (Y j) α * hcoef (y j) α| :=
          mul_le_mul (abs_mpow_le_one hγ α) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _

/-- `Σ_α |c_α| ≤ Σ_j (E Y_j² + E y_j²)/2` (Parseval). -/
theorem tsum_abs_ccoef_le (hY : ∀ j, MemLp (Y j) 2 (gpi ι)) (hy : ∀ j, MemLp (y j) 2 (gpi ι))
    (hγ : ∀ i, |γ i| ≤ 1) :
    ∑' α, |ccoef Y y γ α| ≤
      ∑ j, (∫ x, Y j x * Y j x ∂(gpi ι) + ∫ x, y j x * y j x ∂(gpi ι)) / 2 := by
  have hb : ∀ α, |ccoef Y y γ α| ≤
      ∑ j, (hcoef (Y j) α * hcoef (Y j) α + hcoef (y j) α * hcoef (y j) α) / 2 := fun α => by
    rw [ccoef, abs_mul]
    calc |mpow γ α| * |∑ j, hcoef (Y j) α * hcoef (y j) α|
        ≤ 1 * ∑ j, |hcoef (Y j) α * hcoef (y j) α| :=
          mul_le_mul (abs_mpow_le_one hγ α) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
      _ ≤ _ := by
          rw [one_mul]
          exact Finset.sum_le_sum fun j _ => (abs_mul_le_half _ _).trans_eq (by ring)
  have hS : HasSum (fun α => ∑ j, (hcoef (Y j) α * hcoef (Y j) α + hcoef (y j) α * hcoef (y j) α) / 2)
      (∑ j, (∫ x, Y j x * Y j x ∂(gpi ι) + ∫ x, y j x * y j x ∂(gpi ι)) / 2) :=
    hasSum_sum fun j _ => ((hasSum_hcoef_mul (hY j) (hY j)).add (hasSum_hcoef_mul (hy j) (hy j))).div_const 2
  exact hasSum_le hb (summable_abs_ccoef hY hy hγ).hasSum hS

/-- **The series of the correlation.** -/
theorem hasSum_corr (r : ℝ) (hρ : ∀ i, (r * γ i) ^ 2 ≤ 1) (hY : ∀ j, MemLp (Y j) 2 (gpi ι))
    (hy : ∀ j, MemLp (y j) 2 (gpi ι)) :
    HasSum (fun α => r ^ deg α * ccoef Y y γ α) (corr Y y γ r) := by
  unfold corr
  convert hasSum_sum (s := Finset.univ) fun j _ => hasSum_pair (fun i => r * γ i) hρ (hY j) (hy j) using 1
  funext α
  rw [ccoef, mpow_smul, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem corr_eq_ser (r : ℝ) (hρ : ∀ i, (r * γ i) ^ 2 ≤ 1) (hY : ∀ j, MemLp (Y j) 2 (gpi ι))
    (hy : ∀ j, MemLp (y j) 2 (gpi ι)) : corr Y y γ r = ser (ccoef Y y γ) r :=
  (hasSum_corr r hρ hY hy).tsum_eq.symm

/-- A pointwise bound `Σ_j Y_j(z) y_j(z') ≤ φ(z)` bounds the correlation by `E φ(Z)`. -/
theorem corr_le {φ : (ι → ℝ) → ℝ} (hφ : Integrable φ (gpi ι)) (r : ℝ) (hρ : ∀ i, (r * γ i) ^ 2 ≤ 1)
    (hY : ∀ j, MemLp (Y j) 2 (gpi ι)) (hy : ∀ j, MemLp (y j) 2 (gpi ι))
    (h : ∀ z z', ∑ j, Y j z * y j z' ≤ φ z) : corr Y y γ r ≤ ∫ x, φ x ∂(gpi ι) := by
  have hint : ∀ j, Integrable (fun p : (ι → ℝ) × (ι → ℝ) => Y j p.1 * y j (cpl (fun i => r * γ i) p.1 p.2))
      ((gpi ι).prod (gpi ι)) := fun j =>
    ((hY j).comp_measurePreserving (measurePreserving_fst (μ := gpi ι) (ν := gpi ι))).integrable_mul
      ((hy j).comp_measurePreserving (measurePreserving_cpl _ hρ))
  unfold corr
  rw [← integral_finsetSum _ fun j _ => hint j]
  calc ∫ p, ∑ j, Y j p.1 * y j (cpl (fun i => r * γ i) p.1 p.2) ∂((gpi ι).prod (gpi ι))
      ≤ ∫ p, φ p.1 ∂((gpi ι).prod (gpi ι)) :=
        integral_mono (integrable_finsetSum _ fun j _ => hint j) (hφ.comp_fst _) fun p => h _ _
    _ = ∫ x, φ x ∂(gpi ι) := by rw [integral_fun_fst, probReal_univ, one_smul]

end General

/-! ## Monotonicity on `Fin (n + 1)` -/

variable {n : ℕ} {J : Type*} [Fintype J]

/-- `∂_m G(x)`. -/
noncomputable def pd (G : (Fin (n + 1) → ℝ) → ℝ) (m : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : ℝ :=
  fderiv ℝ G x (Pi.single m 1)

/-- Differentiable, with continuous bounded partial derivatives and linear growth. -/
structure Reg (G : (Fin (n + 1) → ℝ) → ℝ) : Prop where
  diff : Differentiable ℝ G
  cont : ∀ m, Continuous (pd G m)
  growth : ∃ A B : ℝ, ∀ x, |G x| ≤ A + B * ∑ i, |x i|
  dbound : ∃ B' : ℝ, ∀ m x, |pd G m x| ≤ B'

theorem Reg.memLp {G : (Fin (n + 1) → ℝ) → ℝ} (h : Reg G) : MemLp G 2 (gpi (Fin (n + 1))) := by
  obtain ⟨A, B, hg⟩ := h.growth
  exact memLp_of_growth h.diff.continuous.aestronglyMeasurable hg

theorem Reg.memLp_pd {G : (Fin (n + 1) → ℝ) → ℝ} (h : Reg G) (m : Fin (n + 1)) :
    MemLp (pd G m) 2 (gpi (Fin (n + 1))) := by
  obtain ⟨B', hB⟩ := h.dbound
  exact MemLp.of_bound (h.cont m).aestronglyMeasurable B'
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB m x)

theorem Reg.hcoef_pd {G : (Fin (n + 1) → ℝ) → ℝ} (h : Reg G) (m : Fin (n + 1)) (a : Fin (n + 1) → ℕ) :
    hcoef (pd G m) a = √((a m : ℝ) + 1) * hcoef G (a + Pi.single m 1) := by
  obtain ⟨A, B, hg⟩ := h.growth
  obtain ⟨B', hB⟩ := h.dbound
  exact hcoef_partial h.diff m (h.cont m) hg (hB m) a

variable {Y y : J → (Fin (n + 1) → ℝ) → ℝ} {γ : Fin (n + 1) → ℝ}

theorem ccoef_shift (hY : ∀ j, Reg (Y j)) (hy : ∀ j, Reg (y j)) (m : Fin (n + 1))
    (β : Fin (n + 1) → ℕ) :
    ((β m : ℝ) + 1) * ccoef Y y γ (β + Pi.single m 1) =
      γ m * ccoef (fun j => pd (Y j) m) (fun j => pd (y j) m) γ β := by
  have hsq : √((β m : ℝ) + 1) * √((β m : ℝ) + 1) = (β m : ℝ) + 1 :=
    Real.mul_self_sqrt (by positivity)
  simp only [ccoef, mpow_add, mpow_single, (hY _).hcoef_pd, (hy _).hcoef_pd]
  have e : ∑ j, √((β m : ℝ) + 1) * hcoef (Y j) (β + Pi.single m 1) *
      (√((β m : ℝ) + 1) * hcoef (y j) (β + Pi.single m 1)) =
      ((β m : ℝ) + 1) * ∑ j, hcoef (Y j) (β + Pi.single m 1) * hcoef (y j) (β + Pi.single m 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      linear_combination (hcoef (Y j) (β + Pi.single m 1) * hcoef (y j) (β + Pi.single m 1)) * hsq
  rw [e]
  ring

/-- **The derivative of the correlation.** -/
theorem hasDerivAt_corr (hY : ∀ j, Reg (Y j)) (hy : ∀ j, Reg (y j)) (hγ0 : ∀ i, 0 ≤ γ i)
    (hγ1 : ∀ i, γ i ≤ 1) {r : ℝ} (hr : |r| < 3 / 4) :
    HasDerivAt (ser (ccoef Y y γ))
      (∑ m, γ m * corr (fun j => pd (Y j) m) (fun j => pd (y j) m) γ r) r := by
  have hγ : ∀ i, |γ i| ≤ 1 := fun i => by rw [abs_of_nonneg (hγ0 i)]; exact hγ1 i
  have hρ : ∀ i, (r * γ i) ^ 2 ≤ 1 := fun i => sq_mul_le_one (by linarith) (hγ0 i) (hγ1 i)
  have hc := summable_abs_ccoef (fun j => (hY j).memLp) (fun j => (hy j).memLp) hγ
  have hd := Markov.hasDerivAt_ser hc hr
  rw [Markov.dser_eq hc hr] at hd
  convert hd using 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← (hasSum_corr r hρ (fun j => (hY j).memLp_pd m) (fun j => (hy j).memLp_pd m)).tsum_eq,
    ← tsum_mul_left]
  refine tsum_congr fun β => ?_
  have := ccoef_shift (γ := γ) hY hy m β
  linear_combination (-(r ^ deg β)) * this

theorem corr_pd_nonneg (hY : ∀ j, Reg (Y j)) (hy : ∀ j, Reg (y j)) (hγ0 : ∀ i, 0 ≤ γ i)
    (hγ1 : ∀ i, γ i ≤ 1) (hpos : ∀ z z', 0 ≤ ∑ m, γ m * ∑ j, pd (Y j) m z * pd (y j) m z')
    {r : ℝ} (hr : |r| ≤ 1) :
    0 ≤ ∑ m, γ m * corr (fun j => pd (Y j) m) (fun j => pd (y j) m) γ r := by
  have hρ : ∀ i, (r * γ i) ^ 2 ≤ 1 := fun i => sq_mul_le_one hr (hγ0 i) (hγ1 i)
  have hint : ∀ m j, Integrable (fun p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
      pd (Y j) m p.1 * pd (y j) m (cpl (fun i => r * γ i) p.1 p.2))
      ((gpi (Fin (n + 1))).prod (gpi (Fin (n + 1)))) := fun m j =>
    (((hY j).memLp_pd m).comp_measurePreserving
      (measurePreserving_fst (μ := gpi (Fin (n + 1))) (ν := gpi (Fin (n + 1))))).integrable_mul
      (((hy j).memLp_pd m).comp_measurePreserving (measurePreserving_cpl _ hρ))
  have e : ∑ m, γ m * corr (fun j => pd (Y j) m) (fun j => pd (y j) m) γ r =
      ∫ p, ∑ m, γ m * ∑ j, pd (Y j) m p.1 * pd (y j) m (cpl (fun i => r * γ i) p.1 p.2)
        ∂((gpi (Fin (n + 1))).prod (gpi (Fin (n + 1)))) := by
    rw [integral_finsetSum _ fun m _ => (integrable_finsetSum _ fun j _ => hint m j).const_mul _]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_const_mul, integral_finsetSum _ fun j _ => hint m j]
    rfl
  rw [e]
  exact integral_nonneg fun p => hpos p.1 _

/-- **Monotonicity.** -/
theorem corr_monotoneOn (hY : ∀ j, Reg (Y j)) (hy : ∀ j, Reg (y j)) (hγ0 : ∀ i, 0 ≤ γ i)
    (hγ1 : ∀ i, γ i ≤ 1) (hpos : ∀ z z', 0 ≤ ∑ m, γ m * ∑ j, pd (Y j) m z * pd (y j) m z') :
    MonotoneOn (ser (ccoef Y y γ)) (Set.Icc 0 (1 / 2)) := by
  have hD : ∀ r ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt (ser (ccoef Y y γ))
      (∑ m, γ m * corr (fun j => pd (Y j) m) (fun j => pd (y j) m) γ r) r := fun r hr =>
    hasDerivAt_corr hY hy hγ0 hγ1 (abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
  · exact fun r hr => (hD r hr).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    exact fun r hr => (hD r (Set.Ioo_subset_Icc_self hr)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro r hr
    rw [(hD r (Set.Ioo_subset_Icc_self hr)).deriv]
    exact corr_pd_nonneg hY hy hγ0 hγ1 hpos
      (by rw [abs_of_nonneg hr.1.le]; linarith [hr.2])

/-- **Markov for the correlation.** -/
theorem corr_markov (hY : ∀ j, Reg (Y j)) (hy : ∀ j, Reg (y j)) (hγ0 : ∀ i, 0 ≤ γ i)
    (hγ1 : ∀ i, γ i ≤ 1) (hpos : ∀ z z', 0 ≤ ∑ m, γ m * ∑ j, pd (Y j) m z * pd (y j) m z')
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ m, γ m * ∑ j, (∫ x, x m * Y j x ∂(gpi (Fin (n + 1)))) * ∫ x, x m * y j x ∂(gpi (Fin (n + 1))) ≤
      2 * (N : ℝ) ^ 2 * (corr Y y γ (1 / 2) -
        ∑ j, (∫ x, Y j x ∂(gpi (Fin (n + 1)))) * (∫ x, y j x ∂(gpi (Fin (n + 1)))) +
        (1 / 2) ^ N * ∑ j, (∫ x, Y j x * Y j x ∂(gpi (Fin (n + 1))) +
          ∫ x, y j x * y j x ∂(gpi (Fin (n + 1)))) / 2) := by
  have hγ : ∀ i, |γ i| ≤ 1 := fun i => by rw [abs_of_nonneg (hγ0 i)]; exact hγ1 i
  have hYL := fun j => (hY j).memLp
  have hyL := fun j => (hy j).memLp
  have hc := summable_abs_ccoef hYL hyL hγ
  have hM := Markov.markov_series hc hN (corr_monotoneOn hY hy hγ0 hγ1 hpos)
  have hS := tsum_abs_ccoef_le hYL hyL hγ
  rw [← corr_eq_ser (1 / 2) (fun i => sq_mul_le_one (by norm_num) (hγ0 i) (hγ1 i)) hYL hyL,
    ccoef_zero] at hM
  simp only [ccoef_single] at hM
  calc _ ≤ _ := hM
    _ ≤ _ := by gcongr

end BcoDim.Oct30.Width.Chaos
