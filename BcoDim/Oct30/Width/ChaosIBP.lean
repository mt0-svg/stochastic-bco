/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Width.Chaos
public import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
public import Mathlib.Analysis.Calculus.Deriv.Pi

@[expose] public section

/-!
# The raising identity of the Hermite coefficients

For `G` differentiable on `ℝ^{n+1}` with `|G(x)| ≤ A + B Σ_i |x_i|` and `∂_k G` continuous and bounded,
`(∂_k G)^_α = (α_k + 1)^{1/2} Ĝ_{α + e_k}` (`hcoef_partial`): Stein's identity in the coordinate `k`
(TauCeti `integral_mul_eq_integral_deriv_gaussianReal`) with `x H_m(x) - H_m'(x) = H_{m+1}(x)`
(`hermite_succ`).
-/

open MeasureTheory ProbabilityTheory Polynomial Real

namespace BcoDim.Oct30.Width.Chaos

/-! ## One dimension -/

/-- The derivative of `ψ_m = H_m / (m!)^{1/2}`. -/
noncomputable def dhn (m : ℕ) (t : ℝ) : ℝ := (m : ℝ) * aeval t (hermite (m - 1)) / √(m.factorial : ℝ)

theorem hasDerivAt_hn (m : ℕ) (t : ℝ) : HasDerivAt (hn m) (dhn m t) t := by
  have h := (Polynomial.hasDerivAt_aeval (R := ℤ) (hermite m) t).div_const (√(m.factorial : ℝ))
  rw [derivative_hermite, map_nsmul, nsmul_eq_mul] at h
  exact h

/-- `x ψ_m(x) - ψ_m'(x) = (m + 1)^{1/2} ψ_{m+1}(x)`. -/
theorem raise_hn (m : ℕ) (t : ℝ) : t * hn m t - dhn m t = √((m : ℝ) + 1) * hn (m + 1) t := by
  have hrec : aeval t (hermite (m + 1)) = t * aeval t (hermite m) - (m : ℝ) * aeval t (hermite (m - 1)) := by
    rw [hermite_succ, map_sub, map_mul, aeval_X, derivative_hermite, map_nsmul, nsmul_eq_mul]
  have hf : √(((m + 1).factorial : ℕ) : ℝ) = √((m : ℝ) + 1) * √(m.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.sqrt_mul (by positivity)]
  have h1 : 0 < √((m : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have h2 : 0 < √(m.factorial : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.factorial_pos m)
  simp only [hn, dhn]
  rw [hf, hrec]
  field_simp

theorem memLp_dhn (m : ℕ) : MemLp (dhn m) 2 (gaussianReal 0 1) := by
  have e : dhn m = fun t => ((m : ℝ) / √(m.factorial : ℝ)) * aeval t (hermite (m - 1)) :=
    funext fun t => by unfold dhn; ring
  rw [e]
  exact (memLp_aeval_hermite (m - 1)).const_mul _

theorem memLp_two_of_linear {ψ : ℝ → ℝ} (hψ : AEStronglyMeasurable ψ (gaussianReal 0 1)) {A B : ℝ}
    (h : ∀ t, |ψ t| ≤ A + B * |t|) : MemLp ψ 2 (gaussianReal 0 1) := by
  have hg : MemLp (fun t : ℝ => A + B * ‖t‖) 2 (gaussianReal 0 1) :=
    (memLp_const A).add (((memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).norm).const_mul B)
  refine hg.of_le hψ (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (h t).trans (le_abs_self _)

/-- **Stein against `ψ_m`.** For `ψ` differentiable with `|ψ(t)| ≤ A + B|t|` and `ψ'` continuous with
`|ψ'| ≤ B'`, `E[ψ_m(G) ψ'(G)] = (m + 1)^{1/2} E[ψ_{m+1}(G) ψ(G)]`. -/
theorem integral_hn_mul_deriv (m : ℕ) {ψ ψ' : ℝ → ℝ} (hψ : ∀ t, HasDerivAt ψ (ψ' t) t)
    (hψ'c : Continuous ψ') {A B B' : ℝ} (hgrow : ∀ t, |ψ t| ≤ A + B * |t|) (hd : ∀ t, |ψ' t| ≤ B') :
    ∫ t, hn m t * ψ' t ∂(gaussianReal 0 1) =
      √((m : ℝ) + 1) * ∫ t, hn (m + 1) t * ψ t ∂(gaussianReal 0 1) := by
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun t => (hψ t).continuousAt
  have hψL : MemLp ψ 2 (gaussianReal 0 1) := memLp_two_of_linear hψc.aestronglyMeasurable hgrow
  have hψ'L : MemLp ψ' 2 (gaussianReal 0 1) :=
    MemLp.of_bound hψ'c.aestronglyMeasurable B' (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs]; exact hd t)
  have i1 : Integrable (fun t => dhn m t * ψ t) (gaussianReal 0 1) := (memLp_dhn m).integrable_mul hψL
  have i2 : Integrable (fun t => hn m t * ψ' t) (gaussianReal 0 1) := (memLp_hn m).integrable_mul hψ'L
  have i3 : Integrable (fun t => hn (m + 1) t * ψ t) (gaussianReal 0 1) :=
    (memLp_hn (m + 1)).integrable_mul hψL
  have hf : ∀ t, HasDerivAt (fun t => hn m t * ψ t) (dhn m t * ψ t + hn m t * ψ' t) t := fun t =>
    (hasDerivAt_hn m t).mul (hψ t)
  have hderiv : deriv (fun t => hn m t * ψ t) = fun t => dhn m t * ψ t + hn m t * ψ' t :=
    funext fun t => (hf t).deriv
  have e : (fun t => t * (hn m t * ψ t)) = fun t => √((m : ℝ) + 1) * (hn (m + 1) t * ψ t) + dhn m t * ψ t :=
    funext fun t => by linear_combination ψ t * raise_hn m t
  have hstein := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal (fun t => hn m t * ψ t)
    (fun t => (hf t).differentiableAt) (by rw [e]; exact (i3.const_mul _).add i1)
    (by rw [hderiv]; exact i1.add i2)
  rw [e] at hstein
  simp only [hderiv] at hstein
  rw [integral_add (i3.const_mul _) i1, integral_add i1 i2, integral_const_mul] at hstein
  linarith

/-! ## Several dimensions -/

section Several

variable {ι : Type*} [Fintype ι]

theorem memLp_of_growth {G : (ι → ℝ) → ℝ} (hG : AEStronglyMeasurable G (gpi ι)) {A B : ℝ}
    (h : ∀ x, |G x| ≤ A + B * ∑ i, |x i|) : MemLp G 2 (gpi ι) := by
  have hc : ∀ i, MemLp (fun x : ι → ℝ => |x i|) 2 (gpi ι) := fun i => by
    simpa [Real.norm_eq_abs, Function.comp_def] using
      ((memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving
        (measurePreserving_eval (μ := fun _ : ι => gaussianReal 0 1) i)).norm
  have hg : MemLp (fun x : ι → ℝ => A + B * ∑ i, |x i|) 2 (gpi ι) :=
    (memLp_const A).add ((memLp_finsetSum Finset.univ fun i _ => hc i).const_mul B)
  refine hg.of_le hG (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (h x).trans (le_abs_self _)

end Several

variable {n : ℕ}

/-- Fubini along the coordinate `k`. -/
theorem integral_insertNth (k : Fin (n + 1)) {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : Integrable f (gpi (Fin (n + 1)))) :
    ∫ x, f x ∂(gpi (Fin (n + 1))) =
      ∫ y, ∫ t, f (Fin.insertNth k t y) ∂(gaussianReal 0 1) ∂(gpi (Fin n)) := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) k).symm
  have hi : Integrable (fun p => f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm p))
      ((gaussianReal 0 1).prod (gpi (Fin n))) :=
    (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hf
  calc ∫ x, f x ∂(gpi (Fin (n + 1)))
      = ∫ p, f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm p)
          ∂((gaussianReal 0 1).prod (gpi (Fin n))) := (hmp.integral_comp' f).symm
    _ = ∫ y, ∫ t, f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm (t, y))
          ∂(gaussianReal 0 1) ∂(gpi (Fin n)) := integral_prod_symm _ hi
    _ = _ := rfl

theorem hasDerivAt_insertNth (k : Fin (n + 1)) (y : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (Fin.insertNth k s y : Fin (n + 1) → ℝ))
      (Pi.single k (1 : ℝ) : Fin (n + 1) → ℝ) t := by
  have h := hasDerivAt_update (Fin.insertNth k (0 : ℝ) y : Fin (n + 1) → ℝ) k t
  have e : Function.update (Fin.insertNth k (0 : ℝ) y : Fin (n + 1) → ℝ) k =
      fun s : ℝ => (Fin.insertNth k s y : Fin (n + 1) → ℝ) :=
    funext fun s => Fin.update_insertNth (α := fun _ => ℝ) k 0 s y
  rwa [e] at h

theorem hpsi_insertNth (k : Fin (n + 1)) (c : Fin (n + 1) → ℕ) (t : ℝ) (y : Fin n → ℝ) :
    hpsi c (Fin.insertNth k t y) = hn (c k) t * ∏ j, hn (c (k.succAbove j)) (y j) := by
  unfold hpsi
  rw [Fin.prod_univ_succAbove _ k]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

/-- **The raising identity.** `(∂_k G)^_α = (α_k + 1)^{1/2} Ĝ_{α + e_k}`. -/
theorem hcoef_partial {G : (Fin (n + 1) → ℝ) → ℝ} (hG : Differentiable ℝ G) (k : Fin (n + 1))
    (hGk : Continuous fun x => fderiv ℝ G x (Pi.single k 1)) {A B B' : ℝ}
    (hgrow : ∀ x, |G x| ≤ A + B * ∑ i, |x i|) (hder : ∀ x, |fderiv ℝ G x (Pi.single k 1)| ≤ B')
    (a : Fin (n + 1) → ℕ) :
    hcoef (fun x => fderiv ℝ G x (Pi.single k 1)) a =
      √((a k : ℝ) + 1) * hcoef G (a + Pi.single k 1) := by
  have hGL : MemLp G 2 (gpi _) := memLp_of_growth hG.continuous.aestronglyMeasurable hgrow
  have hdL : MemLp (fun x => fderiv ℝ G x (Pi.single k 1)) 2 (gpi _) :=
    MemLp.of_bound hGk.aestronglyMeasurable B' (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hder x)
  have i1 : Integrable (fun x => hpsi a x * fderiv ℝ G x (Pi.single k 1)) (gpi _) :=
    (memLp_hpsi a).integrable_mul hdL
  have i2 : Integrable (fun x => hpsi (a + Pi.single k 1) x * G x) (gpi _) :=
    (memLp_hpsi _).integrable_mul hGL
  have hak : (a + Pi.single k 1 : Fin (n + 1) → ℕ) k = a k + 1 := by simp
  have hsucc : ∀ j, (a + Pi.single k 1 : Fin (n + 1) → ℕ) (k.succAbove j) = a (k.succAbove j) := fun j => by
    simp
  have key : ∀ y : Fin n → ℝ,
      ∫ t, hpsi a (Fin.insertNth k t y) * fderiv ℝ G (Fin.insertNth k t y) (Pi.single k 1)
          ∂(gaussianReal 0 1) =
        √((a k : ℝ) + 1) *
          ∫ t, hpsi (a + Pi.single k 1) (Fin.insertNth k t y) * G (Fin.insertNth k t y)
            ∂(gaussianReal 0 1) := by
    intro y
    have hψ : ∀ t, HasDerivAt (fun s => G (Fin.insertNth k s y))
        (fderiv ℝ G (Fin.insertNth k t y) (Pi.single k 1)) t := fun t =>
      (hG _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_insertNth k y t)
    have hψ'c : Continuous fun t => fderiv ℝ G (Fin.insertNth k t y) (Pi.single k 1) :=
      hGk.comp (continuous_iff_continuousAt.2 fun t => (hasDerivAt_insertNth k y t).continuousAt)
    have hgr : ∀ t, |G (Fin.insertNth k t y)| ≤ (A + B * ∑ j, |y j|) + B * |t| := fun t => by
      have := hgrow (Fin.insertNth k t y)
      rw [Fin.sum_univ_succAbove _ k] at this
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at this
      exact this.trans_eq (by ring)
    have h1 := integral_hn_mul_deriv (a k) hψ hψ'c hgr (fun t => hder _)
    simp only [hpsi_insertNth, hak, hsucc]
    calc _ = (∏ j, hn (a (k.succAbove j)) (y j)) *
            ∫ t, hn (a k) t * fderiv ℝ G (Fin.insertNth k t y) (Pi.single k 1) ∂(gaussianReal 0 1) := by
          rw [← integral_const_mul]; congr 1; funext t; ring
      _ = _ := by
          rw [h1, mul_left_comm]
          congr 1
          rw [← integral_const_mul]; congr 1; funext t; ring
  calc hcoef (fun x => fderiv ℝ G x (Pi.single k 1)) a
      = ∫ y, ∫ t, hpsi a (Fin.insertNth k t y) * fderiv ℝ G (Fin.insertNth k t y) (Pi.single k 1)
          ∂(gaussianReal 0 1) ∂(gpi (Fin n)) := integral_insertNth k i1
    _ = ∫ y, √((a k : ℝ) + 1) *
          ∫ t, hpsi (a + Pi.single k 1) (Fin.insertNth k t y) * G (Fin.insertNth k t y)
            ∂(gaussianReal 0 1) ∂(gpi (Fin n)) := integral_congr_ae (Filter.Eventually.of_forall key)
    _ = √((a k : ℝ) + 1) * hcoef G (a + Pi.single k 1) := by
          rw [integral_const_mul, ← integral_insertNth k i2]
          rfl

end BcoDim.Oct30.Width.Chaos
