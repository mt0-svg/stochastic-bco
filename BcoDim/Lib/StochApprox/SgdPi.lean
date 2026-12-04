/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.SpecSgdPi
public import BcoDim.Lib.StochApprox.Sgd
public import BcoDim.Lib.Probability.Pi.Update

/-!
# The iteration driven by the coordinates of a finite product

The iterate `t` reads only the coordinates `k₀, ..., k₀ + t - 2` (induction on `t`). The estimate of a step inside
the product reads the coordinate `k₀ + t - 1` at the iterate: integrating first over that coordinate
(`lintegral_pi_eq_lintegral_update`, `integral_pi_eq_integral_update`) its second moment is at most `ν²` and its
mean is the mean field, which gives the square integrability and the orthogonality of `SgdSpec`. The iterates are
square integrable by `SgdMomentSpec`.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Lib

section Recursion

variable {Ξ E : Type} {T : ℕ} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {orc : E → Ξ → E} {G : E → E}
  {a : E} {ts k₀ n : ℕ}

theorem piRun_one {ω : Fin T → Ξ} : piRun orc G a ts k₀ n ω 1 = 0 := by
  simp [piRun]

theorem piRun_succ {ω : Fin T → Ξ} {t : ℕ} (ht : 1 ≤ t) :
    piRun orc G a ts k₀ n ω (t + 1) = piRun orc G a ts k₀ n ω t - (((t + ts : ℕ) : ℝ))⁻¹ •
      (piRun orc G a ts k₀ n ω t - a + piGrad orc G k₀ n ω t (piRun orc G a ts k₀ n ω t)) := by
  rw [piRun]
  simp only [show t ≠ 0 by omega, ↓reduceIte]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem piGrad_of_cond {ω : Fin T → Ξ} {t : ℕ} (h : 1 ≤ t ∧ t ≤ n ∧ k₀ + t - 1 < T) (x : E) :
    piGrad orc G k₀ n ω t x = orc x (ω ⟨k₀ + t - 1, h.2.2⟩) := by
  simp only [piGrad, h, and_self, ↓reduceDIte]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem piGrad_of_not {ω : Fin T → Ξ} {t : ℕ} (h : ¬ (1 ≤ t ∧ t ≤ n ∧ k₀ + t - 1 < T)) (x : E) :
    piGrad orc G k₀ n ω t x = G x := by
  simp only [piGrad, h, ↓reduceDIte]

/-- The iterate `t` reads only the coordinates `k₀, ..., k₀ + t - 2`. -/
theorem piRun_congr : ∀ (t : ℕ) (ω ω' : Fin T → Ξ),
    (∀ j : Fin T, k₀ ≤ (j : ℕ) → (j : ℕ) + 1 < k₀ + t → ω j = ω' j) →
    piRun orc G a ts k₀ n ω t = piRun orc G a ts k₀ n ω' t
  | 0, _, _, _ => rfl
  | t + 1, ω, ω', h => by
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht
      simp only [zero_add, piRun_one]
    · have ih := piRun_congr t ω ω' fun j h1 _ => h j h1 (by omega)
      have hg : ∀ x, piGrad orc G k₀ n ω t x = piGrad orc G k₀ n ω' t x := by
        intro x
        by_cases hc : 1 ≤ t ∧ t ≤ n ∧ k₀ + t - 1 < T
        · rw [piGrad_of_cond hc, piGrad_of_cond hc,
            h ⟨k₀ + t - 1, hc.2.2⟩ (by simp; omega) (by simp; omega)]
        · rw [piGrad_of_not hc, piGrad_of_not hc]
      rw [piRun_succ ht, piRun_succ ht, ih, hg]

/-- Changing the coordinate that the step `t` reads does not change the iterate `t`. -/
theorem piRun_update [DecidableEq (Fin T)] {t : ℕ} (ht : k₀ + t - 1 < T) (ω : Fin T → Ξ) (p : Ξ) :
    piRun orc G a ts k₀ n (Function.update ω ⟨k₀ + t - 1, ht⟩ p) t = piRun orc G a ts k₀ n ω t := by
  refine piRun_congr t _ _ fun j _ hj2 => ?_
  rw [Function.update_of_ne]
  intro hj
  rw [hj, Fin.val_mk] at hj2
  omega

end Recursion

section Measure

variable {Ξ E : Type} [MeasurableSpace Ξ] {T : ℕ} {ρ : Fin T → Measure Ξ} [∀ k, IsProbabilityMeasure (ρ k)]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {orc : E → Ξ → E} {G : E → E} {a : E} {ν : ℝ} {ts k₀ n : ℕ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_piGrad (horc : Measurable fun p : E × Ξ => orc p.1 p.2) (hG : Measurable G) (t : ℕ)
    {f : (Fin T → Ξ) → E} (hf : Measurable f) : Measurable fun ω => piGrad orc G k₀ n ω t (f ω) := by
  by_cases hc : 1 ≤ t ∧ t ≤ n ∧ k₀ + t - 1 < T
  · simp only [piGrad_of_cond hc]
    exact horc.comp (hf.prodMk (measurable_pi_apply _))
  · simp only [piGrad_of_not hc]
    exact hG.comp hf

theorem measurable_piRun (horc : Measurable fun p : E × Ξ => orc p.1 p.2) (hG : Measurable G) :
    ∀ t, Measurable fun ω : Fin T → Ξ => piRun orc G a ts k₀ n ω t
  | 0 => measurable_const
  | t + 1 => by
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht
      simp only [zero_add, piRun_one]
      exact measurable_const
    · have ih := measurable_piRun horc hG t
      simp only [piRun_succ ht]
      exact ih.sub (((ih.sub measurable_const).add (measurable_piGrad horc hG t ih)).const_smul _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The inner product of two square-integrable functions is integrable. -/
private lemma integrable_inner_of_memLp' {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (f g : Ω → E)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun ω => ⟪f ω, g ω⟫) μ := by
  have hb : Integrable (fun ω => (‖f ω‖ ^ 2 + ‖g ω‖ ^ 2) / 2) μ :=
    ((hf.norm.integrable_sq).add (hg.norm.integrable_sq)).div_const 2
  refine Integrable.mono' hb (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (ae_of_all μ fun ω => ?_)
  have h1 : ‖⟪f ω, g ω⟫‖ ≤ ‖f ω‖ * ‖g ω‖ := norm_inner_le_norm _ _
  nlinarith [h1, sq_nonneg (‖f ω‖ - ‖g ω‖)]

variable (horc : Measurable fun p : E × Ξ => orc p.1 p.2) (hG : Measurable G) (hGb : ∀ x, ‖G x‖ ≤ ν)
  (hm : ∀ k x, MemLp (orc x) 2 (ρ k)) (hmean : ∀ k x, ∫ p, orc x p ∂(ρ k) = G x)
  (hsq : ∀ k x, ∫ p, ‖orc x p‖ ^ 2 ∂(ρ k) ≤ ν ^ 2)
include horc hG hGb hm hsq

private lemma lintegral_piGrad_sq_le (t : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (‖piGrad orc G k₀ n ω t (piRun orc G a ts k₀ n ω t)‖ ^ 2) ∂(Measure.pi ρ) ≤
      ENNReal.ofReal (ν ^ 2) := by
  classical
  by_cases hc : 1 ≤ t ∧ t ≤ n ∧ k₀ + t - 1 < T
  · have hX := measurable_piRun (T := T) (a := a) (ts := ts) (k₀ := k₀) (n := n) horc hG t
    simp only [piGrad_of_cond hc]
    have hF : Measurable fun ω : Fin T → Ξ =>
        ENNReal.ofReal (‖orc (piRun orc G a ts k₀ n ω t) (ω ⟨k₀ + t - 1, hc.2.2⟩)‖ ^ 2) :=
      ENNReal.measurable_ofReal.comp ((horc.comp (hX.prodMk (measurable_pi_apply _))).norm.pow_const 2)
    rw [lintegral_pi_eq_lintegral_update (Fin T) Ξ ρ _ ⟨k₀ + t - 1, hc.2.2⟩ hF]
    have hin : ∀ ω : Fin T → Ξ, ∫⁻ p, ENNReal.ofReal (‖orc (piRun orc G a ts k₀ n
        (Function.update ω ⟨k₀ + t - 1, hc.2.2⟩ p) t) (Function.update ω ⟨k₀ + t - 1, hc.2.2⟩ p
          ⟨k₀ + t - 1, hc.2.2⟩)‖ ^ 2) ∂(ρ ⟨k₀ + t - 1, hc.2.2⟩) ≤ ENNReal.ofReal (ν ^ 2) := by
      intro ω
      have e : ∀ p, ENNReal.ofReal (‖orc (piRun orc G a ts k₀ n (Function.update ω ⟨k₀ + t - 1, hc.2.2⟩ p) t)
          (Function.update ω ⟨k₀ + t - 1, hc.2.2⟩ p ⟨k₀ + t - 1, hc.2.2⟩)‖ ^ 2) =
          ENNReal.ofReal (‖orc (piRun orc G a ts k₀ n ω t) p‖ ^ 2) := fun p => by
        rw [Function.update_self, piRun_update hc.2.2 ω p]
      rw [lintegral_congr e, ← ofReal_integral_eq_lintegral_ofReal
        ((hm _ _).integrable_norm_pow two_ne_zero) (ae_of_all _ fun _ => by positivity)]
      exact ENNReal.ofReal_le_ofReal (hsq _ _)
    calc _ ≤ ∫⁻ _, ENNReal.ofReal (ν ^ 2) ∂(Measure.pi ρ) := lintegral_mono hin
      _ = _ := by simp
  · simp only [piGrad_of_not hc]
    calc _ ≤ ∫⁻ _, ENNReal.ofReal (ν ^ 2) ∂(Measure.pi ρ) :=
          lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hGb _) 2)
      _ = _ := by simp

theorem memLp_piGrad (t : ℕ) :
    MemLp (fun ω => piGrad orc G k₀ n ω t (piRun orc G a ts k₀ n ω t)) 2 (Measure.pi ρ) := by
  have hmeas : Measurable fun ω : Fin T → Ξ => piGrad orc G k₀ n ω t (piRun orc G a ts k₀ n ω t) :=
    measurable_piGrad horc hG t (measurable_piRun horc hG t)
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  refine ⟨(hmeas.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => by positivity)]
  exact (lintegral_piGrad_sq_le horc hG hGb hm hsq t).trans_lt ENNReal.ofReal_lt_top

theorem integral_piGrad_sq_le (t : ℕ) :
    ∫ ω, ‖piGrad orc G k₀ n ω t (piRun orc G a ts k₀ n ω t)‖ ^ 2 ∂(Measure.pi ρ) ≤ ν ^ 2 := by
  have hmeas : Measurable fun ω : Fin T → Ξ => piGrad orc G k₀ n ω t (piRun orc G a ts k₀ n ω t) :=
    measurable_piGrad horc hG t (measurable_piRun horc hG t)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => by positivity)
    (hmeas.norm.pow_const 2).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg ν) (lintegral_piGrad_sq_le horc hG hGb hm hsq t)

omit hm hsq in
theorem memLp_comp_piRun (t : ℕ) : MemLp (fun ω => G (piRun orc G a ts k₀ n ω t)) 2 (Measure.pi ρ) :=
  MemLp.of_bound (hG.comp (measurable_piRun (T := T) horc hG t)).aestronglyMeasurable ν (ae_of_all _ fun _ => hGb _)

include hmean in
theorem integral_inner_piGrad_sub (t : ℕ) (ht : 1 ≤ t) (x : E) :
    ∫ ω, ⟪piGrad orc G k₀ n ω t (piRun orc G a ts k₀ n ω t) - G (piRun orc G a ts k₀ n ω t),
      piRun orc G a ts k₀ n ω t - x⟫ ∂(Measure.pi ρ) = 0 := by
  classical
  by_cases hc : 1 ≤ t ∧ t ≤ n ∧ k₀ + t - 1 < T
  · have hν : 0 ≤ ν := (norm_nonneg _).trans (hGb 0)
    have hmom := memLp_and_integral_sq_le_of_dualAverage (Fin T → Ξ) (Measure.pi ρ) E a ν ts
      (fun t ω => piRun orc G a ts k₀ n ω t) (fun t ω => piGrad orc G k₀ n ω t (piRun orc G a ts k₀ n ω t)) hν
      (fun _ => piRun_one) (fun _ ht _ => piRun_succ ht) (memLp_piGrad horc hG hGb hm hsq)
      (integral_piGrad_sq_le horc hG hGb hm hsq) t ht
    have hint : Integrable (fun ω : Fin T → Ξ => ⟪piGrad orc G k₀ n ω t (piRun orc G a ts k₀ n ω t) -
        G (piRun orc G a ts k₀ n ω t), piRun orc G a ts k₀ n ω t - x⟫) (Measure.pi ρ) :=
      integrable_inner_of_memLp' (fun ω => piGrad orc G k₀ n ω t (piRun orc G a ts k₀ n ω t) -
        G (piRun orc G a ts k₀ n ω t)) (fun ω => piRun orc G a ts k₀ n ω t - x)
        ((memLp_piGrad (a := a) (ts := ts) (k₀ := k₀) (n := n) horc hG hGb hm hsq t).sub
          (memLp_comp_piRun (a := a) (ts := ts) (k₀ := k₀) (n := n) horc hG hGb t)) (hmom.1.sub (memLp_const x))
    rw [(integral_pi_eq_integral_update (Fin T) Ξ ρ ℝ _ ⟨k₀ + t - 1, hc.2.2⟩ hint).2]
    have e : ∀ ω : Fin T → Ξ, ∫ p, ⟪piGrad orc G k₀ n (Function.update ω ⟨k₀ + t - 1, hc.2.2⟩ p) t
        (piRun orc G a ts k₀ n (Function.update ω ⟨k₀ + t - 1, hc.2.2⟩ p) t) -
          G (piRun orc G a ts k₀ n (Function.update ω ⟨k₀ + t - 1, hc.2.2⟩ p) t),
        piRun orc G a ts k₀ n (Function.update ω ⟨k₀ + t - 1, hc.2.2⟩ p) t - x⟫ ∂(ρ ⟨k₀ + t - 1, hc.2.2⟩) = 0 := by
      intro ω
      have e2 : ∀ p, ⟪piGrad orc G k₀ n (Function.update ω ⟨k₀ + t - 1, hc.2.2⟩ p) t
          (piRun orc G a ts k₀ n (Function.update ω ⟨k₀ + t - 1, hc.2.2⟩ p) t) -
            G (piRun orc G a ts k₀ n (Function.update ω ⟨k₀ + t - 1, hc.2.2⟩ p) t),
          piRun orc G a ts k₀ n (Function.update ω ⟨k₀ + t - 1, hc.2.2⟩ p) t - x⟫ =
          ⟪piRun orc G a ts k₀ n ω t - x, orc (piRun orc G a ts k₀ n ω t) p - G (piRun orc G a ts k₀ n ω t)⟫ :=
        fun p => by
          rw [piRun_update hc.2.2 ω p, piGrad_of_cond hc, Function.update_self, real_inner_comm]
      have hi := (hm ⟨k₀ + t - 1, hc.2.2⟩ (piRun orc G a ts k₀ n ω t)).integrable one_le_two
      rw [integral_congr_ae (ae_of_all _ e2), integral_inner (f := fun p =>
        orc (piRun orc G a ts k₀ n ω t) p - G (piRun orc G a ts k₀ n ω t)) (hi.sub (integrable_const _)),
        integral_sub hi (integrable_const _), hmean, integral_const, probReal_univ, one_smul, sub_self,
        inner_zero_right]
    simp only [e, integral_zero]
  · simp only [piGrad_of_not hc, sub_self, inner_zero_left, integral_zero]

end Measure

/-- The iteration driven by the coordinates of a finite product satisfies the hypotheses of `SgdSpec`. -/
theorem sgdPi_hyps : SgdPiSpec := by
  intro Ξ _ T ρ _ E _ _ _ _ _ orc G a ν ts k₀ n horc hG hGb hm hmean hsq
  exact ⟨measurable_piRun horc hG, fun t ω ω' h => piRun_congr t ω ω' h,
    memLp_piGrad horc hG hGb hm hsq, integral_piGrad_sq_le horc hG hGb hm hsq,
    memLp_comp_piRun horc hG hGb, integral_inner_piGrad_sub horc hG hGb hm hmean hsq⟩

end BcoDim.Lib
