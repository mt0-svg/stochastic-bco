/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.UStep
public import BcoDim.Field.Anchor.Setting

@[expose] public section

/-!
# The step of Lemma C.4 under a field noise

The two declarations of `BcoDim/Width/UStep.lean` that read the law of a round, ported from `nuN d ν₀` to
`nuF d κ` for a noise law `κ : NoiseLaw (Euc d)` (`BcoDim/Field/Anchor/Setting.lean`): the law of `⟨W, u⟩/‖u‖` and the
step of Lemma C.4 of the paper for one frozen state. The first marginal of `nuF d κ` is `gam d` (`map_fst_mix`), which is
all the N3 proofs used; the rest of each proof is that of the N3 file. Every deterministic declaration of the N3 file
is used under its original name.
-/

open MeasureTheory ProbabilityTheory Real Finset ContinuousLinearMap
open scoped RealInnerProductSpace
open BcoDim.Anchor

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Probability

namespace BcoDim.Width

variable {d : ℕ}

variable (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ) (s : LGState d) (xs : Euc d)

/-- The law of `⟨W, u⟩/‖u‖` under the law of a round is standard Gaussian. -/
theorem map_nu_inner_divF (κ : NoiseLaw (Euc d)) {u : Euc d} (hu : u ≠ 0) :
    (nuF d κ).map (fun q : Euc d × ℝ => ⟪q.1, u⟫ / ‖u‖) = gaussianReal 0 1 := by
  have hne : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have h1 : (fun q : Euc d × ℝ => ⟪q.1, u⟫ / ‖u‖) = (fun g => g / ‖u‖) ∘ (fun w : Euc d => ⟪w, u⟫) ∘ Prod.fst :=
    rfl
  have hfst : (nuF d κ).map Prod.fst = gam d := κ.map_fst_mix (gam d)
  rw [h1, ← Measure.map_map (by fun_prop) ((by fun_prop : Measurable fun w : Euc d => ⟪w, u⟫).comp measurable_fst),
    ← Measure.map_map (by fun_prop) measurable_fst, hfst, map_inner_gam, Measure.map_map (by fun_prop) (by fun_prop)]
  have h2 : (fun g : ℝ => g / ‖u‖) ∘ (fun g => ‖u‖ * g) = id := by
    funext g
    simp only [Function.comp_apply, id_eq]
    field_simp
  rw [h2, Measure.map_id]

/-- **The step of Lemma C.4 of the paper** for one frozen state: with `‖α‖ ≤ D₁` and `1 ≤ s_J`,
`∫ exp⟨ν, J X - E[J X]⟩ dν ≤ exp(γ_U ‖S ν‖²/2)` for every `ν`. -/
theorem integral_exp_inner_xJ_sub_leF {φ : Euc d → ℝ} (hφ : Continuous φ) (κ : NoiseLaw (Euc d)) (hD : 0 ≤ p.Dmax)
    (hW : 0 ≤ p.Wmax) (hk : 0 ≤ kap p) (hl : 0 ≤ p.lam) (he : 0 ≤ p.eta) (hα : ‖alV s xs‖ ≤ p.D1)
    (hsJ : 1 ≤ sJ p.n) (ν : Euc d) :
    ∫ q, exp ⟪ν, xJ p φ σ t s xs q.1 q.2 - ∫ q', xJ p φ σ t s xs q'.1 q'.2 ∂(nuF d κ)⟫ ∂(nuF d κ) ≤
      exp (gamU p * ‖s.S ν‖ ^ 2 / 2) := by
  have hm := measurable_xJ p σ t s xs hφ
  have hint : Integrable (fun q : Euc d × ℝ => xJ p φ σ t s xs q.1 q.2) (nuF d κ) :=
    Integrable.of_bound hm.aestronglyMeasurable _
      (ae_of_all _ fun q => norm_xJ_le p φ σ t s xs hD hW hk hl he hα hsJ q.1 q.2)
  obtain ⟨Z, hZ⟩ : ∃ Z : Euc d × ℝ → ℝ, Z = fun q => ⟪ν, xJ p φ σ t s xs q.1 q.2⟫ := ⟨_, rfl⟩
  have hZm : Measurable Z := by rw [hZ]; exact measurable_const.inner hm
  have hinner : (fun q : Euc d × ℝ => exp ⟪ν, xJ p φ σ t s xs q.1 q.2 - ∫ q', xJ p φ σ t s xs q'.1 q'.2 ∂(nuF d κ)⟫) =
      fun q => exp (1 * (Z q - ∫ q', Z q' ∂(nuF d κ))) := by
    funext q
    rw [hZ, one_mul, inner_sub_right, integral_inner hint]
  rw [hinner]
  have ha : 0 ≤ aOne p := by unfold aOne; have := sJ_nonneg p.n; have := (norm_nonneg _).trans hα; positivity
  have hb : 0 ≤ bOne p := by unfold bOne; have := sJ_nonneg p.n; have := (norm_nonneg _).trans hα; positivity
  by_cases hβ : s.S ν = 0
  · have h0 : ∀ q, Z q = 0 := fun q => by
      have h := abs_inner_xJ_le p φ σ t s xs hD hk hl he hα hsJ q.1 q.2 ν
      rw [hβ, inner_zero_right, abs_zero, mul_zero, norm_zero, mul_zero, add_zero] at h
      rw [hZ]
      exact abs_nonpos_iff.1 h
    simp [h0, hβ]
  · obtain ⟨G, hG⟩ : ∃ G : Euc d × ℝ → ℝ, G = fun q => ⟪q.1, s.S ν⟫ / ‖s.S ν‖ := ⟨_, rfl⟩
    have hGm : Measurable G := by rw [hG]; fun_prop
    have hlaw : (nuF d κ).map G = gaussianReal 0 1 := by rw [hG]; exact map_nu_inner_divF κ hβ
    have hnpos : 0 < ‖s.S ν‖ := norm_pos_iff.2 hβ
    have hdom : ∀ q, |Z q| ≤ aOne p * ‖s.S ν‖ * |G q| + bOne p * ‖s.S ν‖ := fun q => by
      have h := abs_inner_xJ_le p φ σ t s xs hD hk hl he hα hsJ q.1 q.2 ν
      have hGq : ‖s.S ν‖ * |G q| = |⟪q.1, s.S ν⟫| := by
        rw [hG]
        simp only
        rw [abs_div, abs_of_pos hnpos]
        field_simp
      rw [hZ]
      calc |⟪ν, xJ p φ σ t s xs q.1 q.2⟫| ≤ aOne p * |⟪q.1, s.S ν⟫| + bOne p * ‖s.S ν‖ := h
        _ = aOne p * ‖s.S ν‖ * |G q| + bOne p * ‖s.S ν‖ := by rw [mul_assoc, hGq]
    have h := (mgf_centred_le_of_dom hZm hGm hlaw (by positivity) (by positivity) hdom 1).2
    refine h.trans (exp_le_exp.2 (le_of_eq ?_))
    unfold gamU
    ring

end BcoDim.Width
