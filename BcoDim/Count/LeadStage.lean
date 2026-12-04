/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.Lead
public import BcoDim.Count.CountStep

/-! # Lemma 7.12 of the paper: the gap of the peeled function is nonnegative, and the lead of the kept part is bounded

The subgradient inequality of the kernel at the query `y = o + λ' z`, tested at `o`, gives `Λ ≥ 0`. The frame
`o - m₀ = λ' c_o`, `u - m₀ = λ' x_u` turns Lemma 3.4 of the paper into a bound on `⟪g, x_u⟫` for
`g = (κ_f/λ') q`, and the split `g = d + (c - ε w)` with `d ∈ S^⊥` removes the span part by orthogonality.
-/

public section

open scoped RealInnerProductSpace

namespace BcoDim.Count

/-- The scale identity `κ_f/λ'² · λ' = κ_f/λ'`. -/
private lemma leadStage_scale (lam κf : ℝ) (hlam : lam ≠ 0) : κf / lam ^ 2 * lam = κf / lam := by
  field_simp

/-- The gap `Λ = ⟪g, z⟫ - ψ̃(z)` is nonnegative when the subgradient inequality holds at `o`. -/
private lemma leadStage_gap_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : E → ℝ)
    (o q z : E) (lam κf : ℝ) (hlam : 0 < lam) (hκf : 0 < κf)
    (hsub : M (o + lam • z) + ⟪q, o - (o + lam • z)⟫ ≤ M o) :
    0 ≤ leadGap M o lam κf q z := by
  have hlam' : lam ≠ 0 := ne_of_gt hlam
  have h1 : o - (o + lam • z) = -(lam • z) := by abel
  rw [h1, inner_neg_right, real_inner_smul_right] at hsub
  have hgap : leadGap M o lam κf q z
      = κf / lam ^ 2 * (lam * ⟪q, z⟫ - (M (o + lam • z) - M o)) := by
    unfold leadGap peelLevel
    rw [real_inner_smul_left]
    linear_combination (-⟪q, z⟫) * leadStage_scale lam κf hlam'
  rw [hgap]
  exact mul_nonneg (div_nonneg hκf.le (sq_nonneg lam)) (by linarith)

/-- Lemma 7.12 of the paper: `Λ ≥ 0`, and the lead of the kept part on the comparator is bounded. -/
theorem leadGap_nonneg_and_inner_le : LeadStageSpec := by
  intro E _ _ _ S M o m₀ u q z d c w co xu lam κf ε fs Lc hlam hκf hε _hLc hsub hlead hsplit hd hc hw hco ho hu
  have hlam' : lam ≠ 0 := ne_of_gt hlam
  have hβ : 0 ≤ κf / lam ^ 2 := div_nonneg hκf.le (sq_nonneg lam)
  have hβl : κf / lam ^ 2 * lam = κf / lam := leadStage_scale lam κf hlam'
  have hgap : 0 ≤ leadGap M o lam κf q z := leadStage_gap_nonneg M o q z lam κf hlam hκf (hsub o)
  refine ⟨hgap, ?_⟩
  -- the lead inequality in the frame: `u - m₀ = λ' x_u` and `y - m₀ = λ' (c_o + z)`
  have hlq_u : ⟪q, u - m₀⟫ = lam * ⟪q, xu⟫ := by rw [hu, real_inner_smul_right]
  have hyv : o + lam • z - m₀ = lam • (co + z) := by
    rw [show o + lam • z - m₀ = (o - m₀) + lam • z by abel, ho, smul_add]
  have hlq_y : ⟪q, o + lam • z - m₀⟫ = lam * (⟪q, co⟫ + ⟪q, z⟫) := by
    rw [hyv, real_inner_smul_right, inner_add_right]
  rw [hlq_u, hlq_y] at hlead
  have hmul := mul_le_mul_of_nonneg_left hlead hβ
  -- the subgradient `g = (κ_f/λ') q` against the frame and the query
  have F1 : ⟪(κf / lam) • q, xu⟫ = κf / lam ^ 2 * (lam * ⟪q, xu⟫) := by
    rw [real_inner_smul_left]
    linear_combination (-⟪q, xu⟫) * hβl
  have F2 : ⟪(κf / lam) • q, co⟫ = κf / lam ^ 2 * (lam * ⟪q, co⟫) := by
    rw [real_inner_smul_left]
    linear_combination (-⟪q, co⟫) * hβl
  have F3 : ⟪(κf / lam) • q, z⟫ = κf / lam ^ 2 * (lam * ⟪q, z⟫) := by
    rw [real_inner_smul_left]
    linear_combination (-⟪q, z⟫) * hβl
  have hR : κf / lam ^ 2 * (2 * (lam * (⟪q, co⟫ + ⟪q, z⟫)) + Lc - 2 * (M (o + lam • z) - fs))
      = 2 * ⟪(κf / lam) • q, co⟫ + 2 * ⟪(κf / lam) • q, z⟫ + κf / lam ^ 2 * Lc
        - 2 * (κf / lam ^ 2 * (M (o + lam • z) - fs)) := by
    rw [F2, F3]
    ring
  have hLG : ⟪(κf / lam) • q, z⟫
      = leadGap M o lam κf q z + κf / lam ^ 2 * (M (o + lam • z) - M o) := by
    unfold leadGap peelLevel
    ring
  -- the split `g = d + (c - ε w)` with `d ∈ S^⊥`, and `c`, `w`, `co` in `S`
  have hdco : ⟪d, co⟫ = 0 := Submodule.inner_left_of_mem_orthogonal hco hd
  have hgd : ⟪(κf / lam) • q, xu⟫ = ⟪d, xu⟫ + ⟪c - ε • w, xu⟫ := by
    rw [hsplit, inner_add_left]
  have hgco : ⟪(κf / lam) • q, co⟫ = ⟪c - ε • w, co⟫ := by
    rw [hsplit, inner_add_left, hdco, zero_add]
  have he : c - ε • w ∈ S := S.sub_mem hc (S.smul_mem ε hw)
  have hxe : ⟪c - ε • w, xu⟫ = ⟪c - ε • w, S.starProjection xu⟫ := by
    rw [real_inner_comm xu (c - ε • w), inner_proj_of_mem S xu he,
      real_inner_comm (S.starProjection xu) (c - ε • w)]
  have hep : ⟪c - ε • w, (2 : ℝ) • co - S.starProjection xu⟫
      = 2 * ⟪c - ε • w, co⟫ - ⟪c - ε • w, S.starProjection xu⟫ := by
    rw [inner_sub_right, real_inner_smul_right]
  have hcs := real_inner_le_norm (c - ε • w) ((2 : ℝ) • co - S.starProjection xu)
  have hnorm : ‖c - ε • w‖ ≤ ‖c‖ + ε * ‖w‖ := by
    calc ‖c - ε • w‖ ≤ ‖c‖ + ‖ε • w‖ := norm_sub_le _ _
      _ = ‖c‖ + ε * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hε]
  have hcp := mul_le_mul_of_nonneg_right hnorm (norm_nonneg ((2 : ℝ) • co - S.starProjection xu))
  linarith [hmul, F1, hR, hLG, hgd, hxe, hgco, hep, hcs, hcp]

end BcoDim.Count
