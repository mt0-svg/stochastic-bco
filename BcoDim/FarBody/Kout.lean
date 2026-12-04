/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.FarBody.Spec
public import BcoDim.Lib.Probability.Gaussian.Width
public import BcoDim.Lib.Probability.Gaussian.WidthBasic
public import TauCeti.Analysis.Convex.Caratheodory

@[expose] public section

/-!
# The far body `K_out` is admissible (the far body lemma)

`kout_admissible : KOutSpec`. With `R = 2 ((1 + ρo) D1)`, `L = lcut M o b0 R` and `K = kout M o u b0 R`, the far body
`K` is convex and compact, holds `0`, `u`, `o` and `L`, and lies in the ball of radius `3 ((1 + ρo) D1)`. Its Gaussian
width is bounded as follows. The width of `L` is bounded by the width at a wider cut `R' = (2 + 3ρo) D1`, with the
width bound `wbar ℓ = W ((max ℓ f⋆ - f⋆)/h1 + 1)`, which holds for every level since the width of the empty set is `0`.
Then the width of a hull is applied twice, for the point `o` (at distance at most `ρo D1`) and the point `u` (at
distance at most `(1 + ρo) D1`).

The compactness of the convex hull of a compact set in finite dimension is Tau Ceti's `IsCompact.convexHull`.
-/

open MeasureTheory ProbabilityTheory

open BcoDim.Lib

namespace BcoDim.FarBody

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- The centre lies in its own cut low set when `b0 ≥ 0` and `R ≥ 0`. -/
theorem kout_self_mem_lcut (M : E → ℝ) (o : E) {b0 R : ℝ} (hb0 : 0 ≤ b0) (hR : 0 ≤ R) :
    o ∈ lcut M o b0 R :=
  ⟨le_add_of_nonneg_right hb0, Metric.mem_closedBall_self hR⟩

omit [InnerProductSpace ℝ E] in
/-- Membership in the cut low set, unfolded. -/
theorem kout_mem_lcut {M : E → ℝ} {o x : E} {b0 R : ℝ} (hx : x ∈ lcut M o b0 R) :
    M x ≤ M o + b0 ∧ x ∈ Metric.closedBall o R :=
  hx

omit [InnerProductSpace ℝ E] in
/-- A point of the cut low set lies within `‖o‖ + R` of the origin. -/
theorem kout_norm_le_of_mem_lcut {M : E → ℝ} {o x : E} {b0 R : ℝ} (hx : x ∈ lcut M o b0 R) :
    ‖x‖ ≤ ‖o‖ + R := by
  have hxb : dist x o ≤ R := Metric.mem_closedBall.1 (kout_mem_lcut hx).2
  rw [dist_eq_norm] at hxb
  calc ‖x‖ = ‖(x - o) + o‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - o‖ + ‖o‖ := norm_add_le _ _
    _ ≤ R + ‖o‖ := by linarith
    _ = ‖o‖ + R := by ring

/-- The cut low set is compact: it is closed, since `M` is continuous, and bounded. -/
theorem kout_isCompact_lcut [FiniteDimensional ℝ E] {M : E → ℝ} (hM : Continuous M) (o : E) (b0 R : ℝ) :
    IsCompact (lcut M o b0 R) := by
  unfold lcut
  exact Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le hM continuous_const).inter Metric.isClosed_closedBall)
    (Metric.isBounded_closedBall.subset Set.inter_subset_right)

/-- The convex hull of a compact set is compact in finite dimension (Tau Ceti's `IsCompact.convexHull`). -/
theorem kout_isCompact_convexHull [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) :=
  IsCompact.convexHull (𝕜 := ℝ) hs

/-- The Gaussian width of the empty set is `0`. -/
theorem kout_width_empty [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    gaussianWidth (∅ : Set E) (stdGaussian E) = 0 := by
  simp only [gaussianWidth, supportFn_empty, integral_zero]

/-- The far body lemma in the frame's coordinates. -/
theorem kout_admissible : KOutSpec := by
  intro E _ _ _ _ _ M e o u fstar Δ D1 ρo h1 W lev b0 hMconv hM he hme hfs he0 hD1 hρ hh1 hW hw ho hMo hu hb0
  dsimp only [kout]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 2 * ((1 + ρo) * D1) := ⟨_, rfl⟩
  rw [← hR]
  obtain ⟨R', hR'⟩ : ∃ R' : ℝ, R' = (2 + 3 * ρo) * D1 := ⟨_, rfl⟩
  have hD : 0 ≤ (1 + ρo) * D1 := mul_nonneg (by linarith) hD1.le
  have hρD : 0 ≤ ρo * D1 := mul_nonneg hρ hD1.le
  have hR0 : 0 ≤ R := by rw [hR]; linarith
  have hg0 : 0 ≤ M o + b0 - fstar := by linarith [hfs o, hme o]
  have hR'pos : 0 < R' := by rw [hR']; nlinarith
  have hD1R' : D1 ≤ R' := by rw [hR']; nlinarith
  have hR'3 : R' ≤ 3 * ((1 + ρo) * D1) := by rw [hR']; nlinarith
  have hB0 : (0 : ℝ) ≤ 3 * ((1 + ρo) * D1) := by linarith
  -- the cut low set: compact, inside the ball of radius R' and below the level M o + b0
  have hLc : IsCompact (lcut M o b0 R) := kout_isCompact_lcut hM o b0 R
  have hLball : lcut M o b0 R ⊆ Metric.closedBall (0 : E) R' := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [kout_norm_le_of_mem_lcut hx]
  have hLsub : lcut M o b0 R ⊆ {x | e x ≤ M o + b0} ∩ Metric.closedBall (0 : E) R' :=
    fun x hx => ⟨(hme x).trans (kout_mem_lcut hx).1, hLball hx⟩
  -- the width bound of link 1, for every level (the sublevel set is empty below f⋆)
  have hwb : ∀ ℓ : ℝ, gaussianWidth ({x | e x ≤ ℓ} ∩ Metric.closedBall (0 : E) D1) (stdGaussian E) ≤
      W * ((max ℓ fstar - fstar) / h1 + 1) := by
    intro ℓ
    by_cases hℓ : fstar ≤ ℓ
    · rw [max_eq_left hℓ]
      exact hw ℓ hℓ
    · have hℓ' : ℓ < fstar := not_le.1 hℓ
      have hempty : {x | e x ≤ ℓ} ∩ Metric.closedBall (0 : E) D1 = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
        have hex : e x ≤ ℓ := hx.1
        linarith [hfs x]
      rw [hempty, kout_width_empty]
      have h0 : 0 ≤ (max ℓ fstar - fstar) / h1 + 1 :=
        add_nonneg (div_nonneg (by linarith [le_max_right ℓ fstar]) hh1.le) zero_le_one
      exact mul_nonneg hW h0
  -- the dilation at the wider cut R'
  have hdil := gaussianWidth_le_of_dilate E e 0 D1 R' (M o + b0) fstar Δ
    (fun ℓ => W * ((max ℓ fstar - fstar) / h1 + 1)) (lcut M o b0 R) he hD1 hD1R' hfs he0 hwb hLsub
  have hs : fstar ≤ fstar + Δ + D1 / R' * (M o + b0 - fstar) := by
    have : 0 ≤ D1 / R' * (M o + b0 - fstar) := mul_nonneg (div_nonneg hD1.le hR'pos.le) hg0
    have hΔ : 0 ≤ Δ := by linarith [hfs 0]
    linarith
  rw [max_eq_left hs] at hdil
  have hq : R' / D1 = 2 + 3 * ρo := by
    rw [hR', mul_div_assoc, div_self hD1.ne', mul_one]
  have hqp : R' / D1 * (D1 / R') = 1 := by
    field_simp
  have hkey : R' / D1 * (W * ((fstar + Δ + D1 / R' * (M o + b0 - fstar) - fstar) / h1 + 1)) =
      W * ((2 + 3 * ρo) * (Δ / h1 + 1) + (M o + b0 - fstar) / h1) := by
    have hid : R' / D1 * (W * ((fstar + Δ + D1 / R' * (M o + b0 - fstar) - fstar) / h1 + 1)) =
        W * ((R' / D1) * (Δ / h1 + 1) + (R' / D1 * (D1 / R') * (M o + b0 - fstar)) / h1) := by
      ring
    rw [hid, hqp, hq, one_mul]
  have hgle : (M o + b0 - fstar) / h1 ≤ (lev + b0) / h1 :=
    div_le_div_of_nonneg_right (by linarith) hh1.le
  have hLw : gaussianWidth (lcut M o b0 R) (stdGaussian E) ≤
      W * ((2 + 3 * ρo) * (Δ / h1 + 1) + (lev + b0) / h1) :=
    (hdil.trans (le_of_eq hkey)).trans (mul_le_mul_of_nonneg_left (by linarith [hgle]) hW)
  -- the far body: the hull of `u` with the hull of `L` and `0`
  set L := lcut M o b0 R with hLdef
  set K1 := convexHull ℝ (insert 0 L) with hK1def
  set K := convexHull ℝ (insert u K1) with hKdef
  have hLK1 : L ⊆ K1 := (Set.subset_insert 0 L).trans (subset_convexHull ℝ _)
  have hK1K : K1 ⊆ K := (Set.subset_insert u K1).trans (subset_convexHull ℝ _)
  have hLK : L ⊆ K := hLK1.trans hK1K
  have h0K1 : (0 : E) ∈ K1 := subset_convexHull ℝ _ (Set.mem_insert 0 L)
  have h0K : (0 : E) ∈ K := hK1K h0K1
  have huK : u ∈ K := subset_convexHull ℝ _ (Set.mem_insert u K1)
  have hoL : o ∈ L := kout_self_mem_lcut M o hb0 hR0
  have hoK1 : o ∈ K1 := hLK1 hoL
  have hoK : o ∈ K := hLK hoL
  have hK1c : IsCompact K1 := kout_isCompact_convexHull (hLc.insert 0)
  have hKc : IsCompact K := kout_isCompact_convexHull (hK1c.insert u)
  have hKconv : Convex ℝ K := convex_convexHull ℝ _
  -- the ball of radius 3 (1 + ρo) D1
  have hLB : L ⊆ Metric.closedBall (0 : E) (3 * ((1 + ρo) * D1)) :=
    hLball.trans (Metric.closedBall_subset_closedBall hR'3)
  have hK1B : K1 ⊆ Metric.closedBall (0 : E) (3 * ((1 + ρo) * D1)) :=
    convexHull_min (Set.insert_subset (Metric.mem_closedBall_self hB0) hLB) (convex_closedBall _ _)
  have huB : u ∈ Metric.closedBall (0 : E) (3 * ((1 + ρo) * D1)) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hKB : K ⊆ Metric.closedBall (0 : E) (3 * ((1 + ρo) * D1)) :=
    convexHull_min (Set.insert_subset huB hK1B) (convex_closedBall _ _)
  -- the width of a hull for the point `0` and for the point `u`
  have hw1 : gaussianWidth K1 (stdGaussian E) ≤
      gaussianWidth L (stdGaussian E) + ‖(0 : E) - o‖ / Real.sqrt (2 * Real.pi) :=
    gaussianWidth_convexHull_insert_le E L o 0 hoL hLc.isBounded
  have hw2 : gaussianWidth K (stdGaussian E) ≤
      gaussianWidth K1 (stdGaussian E) + ‖u - o‖ / Real.sqrt (2 * Real.pi) :=
    gaussianWidth_convexHull_insert_le E K1 o u hoK1 hK1c.isBounded
  have hn0 : ‖(0 : E) - o‖ / Real.sqrt (2 * Real.pi) ≤ ρo * D1 / Real.sqrt (2 * Real.pi) := by
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [zero_sub, norm_neg]
    exact ho
  have hu' : ‖u - o‖ ≤ (1 + ρo) * D1 := by
    calc ‖u - o‖ ≤ ‖u‖ + ‖o‖ := norm_sub_le _ _
      _ ≤ D1 + ρo * D1 := add_le_add hu ho
      _ = (1 + ρo) * D1 := by ring
  have hnu : ‖u - o‖ / Real.sqrt (2 * Real.pi) ≤ (1 + ρo) * D1 / Real.sqrt (2 * Real.pi) :=
    div_le_div_of_nonneg_right hu' (Real.sqrt_nonneg _)
  have hsum : ρo * D1 / Real.sqrt (2 * Real.pi) + (1 + ρo) * D1 / Real.sqrt (2 * Real.pi) =
      (1 + 2 * ρo) * D1 / Real.sqrt (2 * Real.pi) := by
    ring
  have hwK1 : gaussianWidth K1 (stdGaussian E) ≤
      gaussianWidth L (stdGaussian E) + ρo * D1 / Real.sqrt (2 * Real.pi) := by
    linarith
  have hwK : gaussianWidth K (stdGaussian E) ≤
      gaussianWidth K1 (stdGaussian E) + (1 + ρo) * D1 / Real.sqrt (2 * Real.pi) := by
    linarith
  refine ⟨hKconv, hKc, h0K, huK, hoK, hLK, hKB, ?_⟩
  linarith

end BcoDim.FarBody
