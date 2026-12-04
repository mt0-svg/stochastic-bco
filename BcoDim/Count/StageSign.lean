/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.Lead
public import BcoDim.Count.Sign
public import BcoDim.Count.LeadStage
public import BcoDim.Count.LambdaBound

@[expose] public section

/-!
# One stage of the induction: the sign term and the lead

Two facts of one stage that Proposition 7.17 of the paper reads (Spec/Induction), in the stage's terms: the estimate
`ĝ = gh`, the gradient `∇Φ(y) = gy`, the error `e = ĝ - ∇Φ(y)`, `θ* = -Π_{S^⊥} ∇Φ(y)`, the kept part `x* = xs` (the
proximal point of the peel `Ψ` at `-Π_{S^⊥} ĝ`), the minimiser `w* = ws`, the tilt `ĉ = c`, the cut bound `N` of the
error with the ratio `N λ'/(κ_f b₀) ≤ ρ`.

* `sign_lower_of_stage`: the second display of Lemma 7.7 of the paper (`SignPathTSpec`) at the common `ρ`, with
  the tilt's term at most `2 (κ_f/λ') δ_t + B` (the tilt's event, `ρ clip η ≤ δ_t`, `N/R + ‖Π_S e‖ ≤ B`): the
  form that `SignSumsSpec` reads.
* `lead_bounds_of_stage`: Lemma 7.12 and Lemma 7.13 of the paper (`LeadStageSpec`, `LambdaBoundSpec`) with the
  frame's origin `m₀ = 0`: `Λ ≥ 0`, `⟪-Π_{S^⊥} ĝ - x*, u⟫ ≤ λ' ℓ` for the lead
  `ℓ = 2Λ + (κ_f/λ'²) L_c + (‖ĉ‖ + ε‖w*‖) p`, the bound of `Λ` in the form that `LeadSumSpec` reads, and
  `λ' p ≤ 2‖o‖ + ‖u‖`.
-/

open scoped RealInnerProductSpace

namespace BcoDim.Count

/-- The sign term of a stage from below, at the common ratio `ρ`. -/
theorem sign_lower_of_stage {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Submodule ℝ E) (M Ψ : E → ℝ) (o q₀ c gh gy xs ws : E) (lam κf ε b₀ R N ρ δt cl B : ℝ)
    (hM : ConvexOn ℝ Set.univ M) (hlam : 0 < lam) (hκf : 0 < κf) (hε : 0 < ε) (hb₀ : 0 < b₀) (hR : 0 < R)
    (hN : 0 ≤ N) (hρN : N * lam / (κf * b₀) ≤ ρ) (hρ : ρ ≤ 1)
    (hcut : ∀ v, M v ≤ M o + b₀ → ‖v - o‖ ≤ R → |⟪gh - gy, v - o⟫| ≤ N)
    (hc : c ∈ S) (hxs : xs ∈ Sᗮ) (hws : ws ∈ S) (hxR : lam * ‖xs‖ ≤ R)
    (hq₀ : ∀ v, M o + ⟪q₀, v - o⟫ ≤ M v)
    (prox_xs : ∀ v ∈ Sᗮ, Ψ xs + ⟪-Sᗮ.starProjection gh - xs, v - xs⟫ ≤ Ψ v)
    (hΨxs : Ψ xs = peelLevel M o lam κf (xs + ws) + ε / 2 * ‖ws - ε⁻¹ • c‖ ^ 2)
    (hΨ0 : Ψ 0 ≤ ε / 2 * ‖ε⁻¹ • c‖ ^ 2)
    (htilt : ‖(lam / κf) • c - S.starProjection q₀‖ ≤ δt) (hq₀le : ‖q₀‖ ≤ cl) (hρcl : ρ * cl ≤ δt)
    (hB : N / R + ‖S.starProjection (gh - gy)‖ ≤ B) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 2 * (κf / lam) * δt + B ∧
      -(N / lam) - (1 + ρ) * (κf / lam) * ‖Sᗮ.starProjection q₀‖ * ‖xs‖ - a ^ 2 / (2 * ε) ≤
        ⟪-Sᗮ.starProjection gy - xs, xs⟫ := by
  have hl0 : lam ≠ 0 := hlam.ne'
  have hκ0 : κf ≠ 0 := hκf.ne'
  have hb0 : b₀ ≠ 0 := hb₀.ne'
  have hβ : 0 ≤ κf / lam := div_nonneg hκf.le hlam.le
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = N * lam / (κf * b₀) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by
    rw [hr]
    exact div_nonneg (mul_nonneg hN hlam.le) (mul_nonneg hκf.le hb₀.le)
  have hrρ : r ≤ ρ := by
    rw [hr]
    exact hρN
  have hρ0 : 0 ≤ ρ := hr0.trans hrρ
  have hr1 : r ≤ 1 := hrρ.trans hρ
  have hdef : N / (lam * b₀) = r * (κf / lam ^ 2) := by
    rw [hr]
    field_simp
  have hθ : -Sᗮ.starProjection gy - Sᗮ.starProjection (gh - gy) = -Sᗮ.starProjection gh := by
    rw [map_sub]
    abel
  have hprox : ∀ v ∈ Sᗮ,
      Ψ xs + ⟪(-Sᗮ.starProjection gy - Sᗮ.starProjection (gh - gy)) - xs, v - xs⟫ ≤ Ψ v := by
    rw [hθ]
    exact prox_xs
  obtain ⟨-, h2⟩ := le_inner_sub_of_prox_tilt E S M Ψ o (gh - gy) q₀ c (-Sᗮ.starProjection gy) xs ws lam κf ε
    b₀ R N r hM hlam hκf hε hb₀ hR hr0 hr1 hcut hdef hc hxs hws hxR hq₀ hprox hΨxs hΨ0
  -- the tilt term and the projected cut bound
  have hPq : ‖S.starProjection q₀‖ ≤ cl := (S.norm_starProjection_apply_le q₀).trans hq₀le
  have hA : 0 ≤ ‖S.starProjection q₀‖ := norm_nonneg _
  have htilt' : ‖c - (κf / lam) • S.starProjection q₀‖ ≤ (κf / lam) * δt := by
    have hcP : c - (κf / lam) • S.starProjection q₀
        = (κf / lam) • ((lam / κf) • c - S.starProjection q₀) := by
      rw [smul_sub, smul_smul, show κf / lam * (lam / κf) = 1 by field_simp, one_smul]
    rw [hcP, norm_smul, Real.norm_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left htilt hβ
  have hrP : r * ‖S.starProjection q₀‖ ≤ δt :=
    (mul_le_mul hrρ hPq (norm_nonneg _) hρ0).trans hρcl
  have hrP' : r * (κf / lam) * ‖S.starProjection q₀‖ ≤ (κf / lam) * δt := by
    have h := mul_le_mul_of_nonneg_left hrP hβ
    linarith [h]
  have ha0 : 0 ≤ ‖c - (κf / lam) • S.starProjection q₀‖ + r * (κf / lam) * ‖S.starProjection q₀‖
      + (N / R + ‖S.starProjection (gh - gy)‖) := by
    have h1 : 0 ≤ r * (κf / lam) * ‖S.starProjection q₀‖ := mul_nonneg (mul_nonneg hr0 hβ) hA
    have h2' : 0 ≤ N / R + ‖S.starProjection (gh - gy)‖ :=
      add_nonneg (div_nonneg hN hR.le) (norm_nonneg _)
    linarith [norm_nonneg (c - (κf / lam) • S.starProjection q₀)]
  refine ⟨‖c - (κf / lam) • S.starProjection q₀‖ + r * (κf / lam) * ‖S.starProjection q₀‖
      + (N / R + ‖S.starProjection (gh - gy)‖), ha0, ?_, ?_⟩
  · linarith
  · have hmono : (1 + r) * (κf / lam) ≤ (1 + ρ) * (κf / lam) :=
      mul_le_mul_of_nonneg_right (by linarith) hβ
    have hkey : (1 + r) * (κf / lam) * ‖Sᗮ.starProjection q₀‖ * ‖xs‖
        ≤ (1 + ρ) * (κf / lam) * ‖Sᗮ.starProjection q₀‖ * ‖xs‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmono (norm_nonneg _)) (norm_nonneg _)
    linarith [h2, hkey]

/-- The lead of a stage on the comparator, and the bound of its gap `Λ`. -/
theorem lead_bounds_of_stage {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Submodule ℝ E) (M : E → ℝ) (o u q c gh gy xs ws : E) (lam κf ε b₀ R N fs Lc lev : ℝ)
    (hM : ConvexOn ℝ Set.univ M) (hlam : 0 < lam) (hκf : 0 < κf) (hε : 0 ≤ ε) (hb₀ : 0 < b₀) (hR : 0 < R)
    (hN : 0 ≤ N) (hρN : N * lam / (κf * b₀) ≤ 1) (hLc : 0 ≤ Lc)
    (hcut : ∀ v, M v ≤ M o + b₀ → ‖v - o‖ ≤ R → |⟪gh - gy, v - o⟫| ≤ N)
    (hc : c ∈ S) (hxs : xs ∈ Sᗮ) (hws : ws ∈ S) (ho : o ∈ S) (hxR : lam * ‖xs‖ ≤ R)
    (hfs : ∀ v, fs ≤ M v) (hlev : M o - fs ≤ lev)
    (hq : ∀ v, M (o + lam • (xs + ws)) + ⟪q, v - (o + lam • (xs + ws))⟫ ≤ M v)
    (hsplit : (κf / lam) • q = (-Sᗮ.starProjection gh - xs) + (c - ε • ws))
    (hlead : ⟪q, u⟫ ≤ 2 * ⟪q, o + lam • (xs + ws)⟫ + Lc - 2 * (M (o + lam • (xs + ws)) - fs)) :
    0 ≤ leadGap M o lam κf q (xs + ws) ∧
      ⟪-Sᗮ.starProjection gh - xs, u⟫ ≤ lam * (2 * leadGap M o lam κf q (xs + ws) + κf / lam ^ 2 * Lc
        + (‖c‖ + ε * ‖ws‖) * ‖(2 : ℝ) • (lam⁻¹ • o) - S.starProjection (lam⁻¹ • u)‖) ∧
      leadGap M o lam κf q (xs + ws) ≤ ⟪-Sᗮ.starProjection gy - xs, xs⟫ + N / lam + κf / lam ^ 2 * lev
        + (‖c‖ + (N / R + ‖S.starProjection (gh - gy)‖)) * ‖ws‖ - ε * ‖ws‖ ^ 2 ∧
      lam * ‖(2 : ℝ) • (lam⁻¹ • o) - S.starProjection (lam⁻¹ • u)‖ ≤ 2 * ‖o‖ + ‖u‖ := by
  have hl0 : lam ≠ 0 := hlam.ne'
  have hβ : 0 ≤ κf / lam ^ 2 := div_nonneg hκf.le (sq_nonneg lam)
  have hβ1 : 0 ≤ κf / lam := div_nonneg hκf.le hlam.le
  have hfo : 0 ≤ M o - fs := sub_nonneg.2 (hfs o)
  -- the frame: `o - 0 = lam • (lam⁻¹ • o)` and `u - 0 = lam • (lam⁻¹ • u)`
  have hu' : u = lam • (lam⁻¹ • u) := by rw [smul_smul, mul_inv_cancel₀ hl0, one_smul]
  have ho' : o - 0 = lam • (lam⁻¹ • o) := by rw [sub_zero, smul_smul, mul_inv_cancel₀ hl0, one_smul]
  have huz : u - 0 = lam • (lam⁻¹ • u) := by rw [sub_zero, smul_smul, mul_inv_cancel₀ hl0, one_smul]
  have hlead' : ⟪q, u - 0⟫ ≤ 2 * ⟪q, o + lam • (xs + ws) - 0⟫ + Lc - 2 * (M (o + lam • (xs + ws)) - fs) := by
    simp only [sub_zero]
    exact hlead
  have hd : -Sᗮ.starProjection gh - xs ∈ Sᗮ :=
    Submodule.sub_mem _ (Submodule.neg_mem _ (Submodule.starProjection_apply_mem _ _)) hxs
  have hco : lam⁻¹ • o ∈ S := Submodule.smul_mem _ _ ho
  obtain ⟨hgap, hlc⟩ := leadGap_nonneg_and_inner_le E S M o 0 u q (xs + ws) (-Sᗮ.starProjection gh - xs) c ws
    (lam⁻¹ • o) (lam⁻¹ • u) lam κf ε fs Lc hlam hκf hε hLc hq hlead' hsplit hd hc hws hco ho' huz
  -- (ii): the lead on the comparator
  have hdu : ⟪-Sᗮ.starProjection gh - xs, u⟫ = lam * ⟪-Sᗮ.starProjection gh - xs, lam⁻¹ • u⟫ := by
    have h := real_inner_smul_right (-Sᗮ.starProjection gh - xs) (lam⁻¹ • u) lam
    rw [← hu'] at h
    exact h
  have hii : ⟪-Sᗮ.starProjection gh - xs, u⟫ ≤ lam * (2 * leadGap M o lam κf q (xs + ws) + κf / lam ^ 2 * Lc
      + (‖c‖ + ε * ‖ws‖) * ‖(2 : ℝ) • (lam⁻¹ • o) - S.starProjection (lam⁻¹ • u)‖) := by
    rw [hdu]
    have h1 : ⟪-Sᗮ.starProjection gh - xs, lam⁻¹ • u⟫ ≤ 2 * leadGap M o lam κf q (xs + ws)
        + κf / lam ^ 2 * Lc + (‖c‖ + ε * ‖ws‖) * ‖(2 : ℝ) • (lam⁻¹ • o) - S.starProjection (lam⁻¹ • u)‖ := by
      linarith [hlc, mul_nonneg hβ hfo]
    exact mul_le_mul_of_nonneg_left h1 hlam.le
  -- (iii): the gap at the sign point, from Lemma 7.13 of the paper
  have hθ : -Sᗮ.starProjection gy - Sᗮ.starProjection (gh - gy) = -Sᗮ.starProjection gh := by
    rw [map_sub]
    abel
  have hθmem : -Sᗮ.starProjection gy ∈ Sᗮ :=
    Submodule.neg_mem _ (Submodule.starProjection_apply_mem _ _)
  have hρ0 : 0 ≤ N * lam / (κf * b₀) :=
    div_nonneg (mul_nonneg hN hlam.le) (mul_nonneg hκf.le hb₀.le)
  have hdef : N / (lam * b₀) = N * lam / (κf * b₀) * (κf / lam ^ 2) := by
    field_simp
  have hsplit2 : (κf / lam) • q
      = (-Sᗮ.starProjection gy - Sᗮ.starProjection (gh - gy) - xs) + (c - ε • ws) := by
    rw [hθ]
    exact hsplit
  have hlb := leadGap_le_of_noise E S M o (gh - gy) q c (-Sᗮ.starProjection gy) xs ws lam κf ε b₀ R N
    (N * lam / (κf * b₀)) fs hM hlam hκf hb₀ hR hρ0 hρN hcut hdef hθmem hc hxs hws hxR hfs hsplit2
  have hiii := mul_le_mul_of_nonneg_left hlev hβ
  -- (iv): the frame's norm of the lead vector
  have hprojsmul : S.starProjection (lam⁻¹ • u) = lam⁻¹ • S.starProjection u := map_smul _ _ _
  have hvec : (2 : ℝ) • (lam⁻¹ • o) - S.starProjection (lam⁻¹ • u)
      = lam⁻¹ • ((2 : ℝ) • o - S.starProjection u) := by
    rw [hprojsmul, smul_sub, smul_comm (2 : ℝ) lam⁻¹ o]
  have hnorm : lam * ‖(2 : ℝ) • (lam⁻¹ • o) - S.starProjection (lam⁻¹ • u)‖
      = ‖(2 : ℝ) • o - S.starProjection u‖ := by
    rw [hvec, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le), ← mul_assoc, mul_inv_cancel₀ hl0, one_mul]
  have hprojsmulu : ‖S.starProjection u‖ ≤ ‖u‖ := S.norm_starProjection_apply_le u
  have h2o : ‖(2 : ℝ) • o‖ = 2 * ‖o‖ := by
    rw [norm_smul]
    norm_num
  have htri : ‖(2 : ℝ) • o - S.starProjection u‖ ≤ ‖(2 : ℝ) • o‖ + ‖S.starProjection u‖ :=
    norm_sub_le _ _
  refine ⟨hgap, hii, ?_, ?_⟩
  · linarith [hlb, hiii]
  · rw [hnorm]
    linarith [htri, h2o, hprojsmulu]

end BcoDim.Count
