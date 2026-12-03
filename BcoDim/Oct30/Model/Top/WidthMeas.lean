/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Interfaces.Model.Link1
public import BcoDim.Oct30.Stage.Width

@[expose] public section

/-!
# Measurability of the good events of a frame

The good events of link 1 (`Link1Good`) and of Lemma 4.8 of the paper (`Frame2Good`) bound the Gaussian width of a cut
level set in the frame of a cloud, for every level `ℓ₀`. The law of a machine's output gives those sets their outer
measure; to bound it, and to compose it with the bind rule for output laws, one needs a measurable set inside the
good event.
This file gives the pieces, for any continuous loss `e`.

* `cutU e R ℓ₀ m A = {u : |u| ≤ R, e(m + A u) ≤ ℓ₀}`, the cut set in the coordinates `u` of the frame `(m, A)`.
  On a frame with `S A = A S = I` it is the set `cutFrame` of Proposition B.1 of the paper (`cutFrame_eq_cutU`).
* `measurable_supportFn_cutU`: `(m, A, ξ) ↦ supportFn (cutU e R ℓ₀ m A) ξ` is measurable. The set is compact, so
  above `c` the support function is attained; `{supportFn > c}` is a countable union of projections of closed sets
  along the compact ball `|u| ≤ R` (closed, `isClosed_exists_ball`), together with the open set where the cut set
  is empty and the support function is `0`.
* `measurable_widthU`: the width `widthU e R ℓ₀ m A = gaussianWidth (cutU e R ℓ₀ m A) (gam D)` is measurable in
  `(m, A)`; it is nonnegative where the cut set is nonempty and nondecreasing in `ℓ₀` (`widthU_mono`).
* `forall_le_iff_rat`: a nondecreasing function stays below a continuous one on `[c, ∞)` iff it does at the rational
  points above `c`. Hence `measurableSet_widthOK`: the frames whose width stays below a continuous bound at every
  level `ℓ₀ ≥ c` form a measurable set.
* `measurable_cloudInt`: `(m, A) ↦ ∫ e(m + A w) dγ(w)` is measurable; `isClosed_linkFrameOK`: the frames that pass
  `LinkFrameOK` form a closed set.
-/

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace BcoDim.Oct30

open Anchor

variable {D : ℕ}

/-! ### The cut set in the coordinates of a frame -/

/-- The cut set in the coordinates `u` of a frame `(m, A)`: `{u : |u| ≤ R, e(m + A u) ≤ ℓ₀}`. -/
def cutU (e : Euc D → ℝ) (R l0 : ℝ) (m : Euc D) (A : L D) : Set (Euc D) :=
  {u | ‖u‖ ≤ R ∧ e (m + A u) ≤ l0}

variable {e : Euc D → ℝ}

lemma isClosed_cutU (he : Continuous e) (R l0 : ℝ) (m : Euc D) (A : L D) : IsClosed (cutU e R l0 m A) :=
  (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le (he.comp (continuous_const.add A.continuous)) continuous_const)

lemma isCompact_cutU (he : Continuous e) (R l0 : ℝ) (m : Euc D) (A : L D) : IsCompact (cutU e R l0 m A) :=
  (isCompact_closedBall (0 : Euc D) R).of_isClosed_subset (isClosed_cutU he R l0 m A)
    fun _ hu => mem_closedBall_zero_iff.2 hu.1

lemma cutU_mono {R l l' : ℝ} (h : l ≤ l') (m : Euc D) (A : L D) : cutU e R l m A ⊆ cutU e R l' m A :=
  fun _ hu => ⟨hu.1, hu.2.trans h⟩

/-- On a frame with `S A = A S = I`, the cut set of Proposition B.1 of the paper is the cut set in the coordinates `u`. -/
lemma cutFrame_eq_cutU (p : LGPar D) (e : Euc D → ℝ) (l0 : ℝ) {m : Euc D} {A S : L D}
    (hSA : S.comp A = ContinuousLinearMap.id ℝ (Euc D)) (hAS : A.comp S = ContinuousLinearMap.id ℝ (Euc D)) (y : ℝ) :
    cutFrame p e l0 ⟨m, A, S, y⟩ = cutU e p.D1 l0 m A := by
  have hAS' : ∀ v, A (S v) = v := fun v => by
    simpa using congrArg (fun T : L D => T v) hAS
  have hSA' : ∀ v, S (A v) = v := fun v => by
    simpa using congrArg (fun T : L D => T v) hSA
  ext u
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    have hx : m + A (S (x - m)) = x := by rw [hAS']; abel
    refine ⟨hx2, ?_⟩
    show e (m + A (S (x - m))) ≤ l0
    rw [hx]
    exact hx1
  · rintro ⟨h1, h2⟩
    have hu : S (m + A u - m) = u := by rw [add_sub_cancel_left, hSA']
    refine ⟨m + A u, ⟨h2, ?_⟩, hu⟩
    show ‖S (m + A u - m)‖ ≤ p.D1
    rw [hu]
    exact h1

/-! ### The support function of a compact set -/

lemma supportFn_of_eq_empty {K : Set (Euc D)} (hK : K = ∅) (ξ : Euc D) : supportFn K ξ = 0 := by
  subst hK
  have : IsEmpty (∅ : Set (Euc D)) := Set.isEmpty_coe_sort.2 rfl
  rw [supportFn, iSup_of_empty', Real.sSup_empty]

lemma lt_supportFn_iff {K : Set (Euc D)} (hK : IsCompact K) (hne : K.Nonempty) (c : ℝ) (ξ : Euc D) :
    c < supportFn K ξ ↔ ∃ u ∈ K, c < ⟪u, ξ⟫ := by
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  have : Nonempty K := hne.to_subtype
  rw [supportFn, lt_ciSup_iff (Stage.supportFn_bddAbove hM ξ)]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, x.2, hx⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨⟨u, hu⟩, h⟩

/-- The projection of a closed set along the compact ball `|u| ≤ R` is closed. -/
lemma isClosed_exists_ball {Z : Type*} [TopologicalSpace Z] (R : ℝ) {F : Set (Z × Euc D)} (hF : IsClosed F) :
    IsClosed {z | ∃ u : Euc D, ‖u‖ ≤ R ∧ (z, u) ∈ F} := by
  have : CompactSpace (Metric.closedBall (0 : Euc D) R) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 R)
  have hC : IsClosed {q : Z × Metric.closedBall (0 : Euc D) R | (q.1, (q.2 : Euc D)) ∈ F} :=
    hF.preimage (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  convert isClosedMap_fst_of_compactSpace _ hC using 1
  ext z
  constructor
  · rintro ⟨u, hu, hzu⟩
    exact ⟨(z, ⟨u, mem_closedBall_zero_iff.2 hu⟩), hzu, rfl⟩
  · rintro ⟨⟨z', u⟩, hzu, rfl⟩
    exact ⟨u, mem_closedBall_zero_iff.1 u.2, hzu⟩

/-- The support function of the cut set is measurable jointly in the frame `(m, A)` and the direction `ξ`. -/
lemma measurable_supportFn_cutU (he : Continuous e) (R l0 : ℝ) :
    Measurable fun p : (Euc D × L D) × Euc D => supportFn (cutU e R l0 p.1.1 p.1.2) p.2 := by
  have hcont : Continuous fun q : ((Euc D × L D) × Euc D) × Euc D => e (q.1.1.1 + q.1.1.2 q.2) :=
    he.comp (continuous_fst.fst.fst.add (continuous_fst.fst.snd.clm_apply continuous_snd))
  set Z := {p : (Euc D × L D) × Euc D | ∃ u : Euc D, ‖u‖ ≤ R ∧
    (p, u) ∈ {q : ((Euc D × L D) × Euc D) × Euc D | e (q.1.1.1 + q.1.1.2 q.2) ≤ l0}} with hZ
  have hZc : IsClosed Z := isClosed_exists_ball R (isClosed_le hcont continuous_const)
  have hPc : ∀ c : ℝ, IsClosed {p : (Euc D × L D) × Euc D | ∃ u : Euc D, ‖u‖ ≤ R ∧
      (p, u) ∈ {q : ((Euc D × L D) × Euc D) × Euc D | e (q.1.1.1 + q.1.1.2 q.2) ≤ l0 ∧ c ≤ ⟪q.2, q.1.2⟫}} :=
    fun c => by
      have h : IsClosed ({q : ((Euc D × L D) × Euc D) × Euc D | e (q.1.1.1 + q.1.1.2 q.2) ≤ l0} ∩
          {q | c ≤ ⟪q.2, q.1.2⟫}) :=
        (isClosed_le hcont continuous_const).inter
          (isClosed_le continuous_const (continuous_snd.inner continuous_fst.snd))
      rw [← Set.ofPred_and] at h
      exact isClosed_exists_ball R h
  refine measurable_of_Ioi fun c => ?_
  have e1 : (fun p : (Euc D × L D) × Euc D => supportFn (cutU e R l0 p.1.1 p.1.2) p.2) ⁻¹' Ioi c =
      (⋃ q : ℚ, ⋃ (_ : c < (q : ℝ)), {p : (Euc D × L D) × Euc D | ∃ u : Euc D, ‖u‖ ≤ R ∧
        (p, u) ∈ {q' : ((Euc D × L D) × Euc D) × Euc D |
          e (q'.1.1.1 + q'.1.1.2 q'.2) ≤ l0 ∧ (q : ℝ) ≤ ⟪q'.2, q'.1.2⟫}}) ∪
        (Zᶜ ∩ {_p | c < 0}) := by
    ext p
    simp only [mem_preimage, mem_Ioi, mem_union, mem_iUnion, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, hZ,
      exists_prop]
    by_cases hne : (cutU e R l0 p.1.1 p.1.2).Nonempty
    · rw [lt_supportFn_iff (isCompact_cutU he R l0 p.1.1 p.1.2) hne]
      constructor
      · rintro ⟨u, hu, hc⟩
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hc
        exact Or.inl ⟨q, hq1, u, hu.1, hu.2, hq2.le⟩
      · rintro (⟨q, hq, u, hu1, hu2, hq2⟩ | ⟨hZn, _⟩)
        · exact ⟨u, ⟨hu1, hu2⟩, hq.trans_le hq2⟩
        · obtain ⟨u, hu1, hu2⟩ := hne
          exact absurd ⟨u, hu1, hu2⟩ hZn
    · rw [supportFn_of_eq_empty (not_nonempty_iff_eq_empty.1 hne)]
      constructor
      · intro h
        exact Or.inr ⟨fun ⟨u, hu1, hu2⟩ => hne ⟨u, hu1, hu2⟩, h⟩
      · rintro (⟨q, _, u, hu1, hu2, _⟩ | ⟨_, h⟩)
        · exact absurd ⟨u, hu1, hu2⟩ hne
        · exact h
  rw [e1]
  exact (MeasurableSet.iUnion fun (q : ℚ) => MeasurableSet.iUnion fun (_ : c < (q : ℝ)) =>
    (hPc q).measurableSet).union
    (hZc.isOpen_compl.measurableSet.inter (MeasurableSet.const _))

/-! ### The width in the frame -/

/-- The Gaussian width of the cut set in the coordinates of the frame `(m, A)`. -/
noncomputable def widthU (e : Euc D → ℝ) (R l0 : ℝ) (m : Euc D) (A : L D) : ℝ :=
  gaussianWidth (cutU e R l0 m A) (gam D)

lemma measurable_widthU (he : Continuous e) (R l0 : ℝ) :
    Measurable fun q : Euc D × L D => widthU e R l0 q.1 q.2 :=
  ((measurable_supportFn_cutU he R l0).stronglyMeasurable.integral_prod_right' (ν := gam D)).measurable

lemma widthU_of_eq_empty {R l0 : ℝ} {m : Euc D} {A : L D} (h : cutU e R l0 m A = ∅) : widthU e R l0 m A = 0 := by
  unfold widthU gaussianWidth
  simp_rw [supportFn_of_eq_empty h, integral_zero]

lemma widthU_nonneg (he : Continuous e) {R l0 : ℝ} {m : Euc D} {A : L D} (hne : (cutU e R l0 m A).Nonempty) :
    0 ≤ widthU e R l0 m A := by
  obtain ⟨u₀, hu₀⟩ := hne
  obtain ⟨M, hM⟩ := (isCompact_cutU he R l0 m A).isBounded.exists_norm_le
  unfold widthU gaussianWidth
  rw [← Stage.integral_inner_std (E := Euc D) u₀]
  exact integral_mono (Stage.integrable_inner_std u₀)
    (Stage.integrable_supportFn ⟨u₀, hu₀⟩ (isCompact_cutU he R l0 m A).isBounded)
    fun ξ => Stage.le_supportFn hM hu₀ ξ

lemma widthU_mono (he : Continuous e) (R : ℝ) (m : Euc D) (A : L D) : Monotone fun l => widthU e R l m A := by
  intro l l' hl
  by_cases hne : (cutU e R l m A).Nonempty
  · have hne' : (cutU e R l' m A).Nonempty := hne.mono (cutU_mono hl m A)
    obtain ⟨M, hM⟩ := (isCompact_cutU he R l' m A).isBounded.exists_norm_le
    have : Nonempty (cutU e R l m A) := hne.to_subtype
    unfold widthU gaussianWidth
    refine integral_mono (Stage.integrable_supportFn hne (isCompact_cutU he R l m A).isBounded)
      (Stage.integrable_supportFn hne' (isCompact_cutU he R l' m A).isBounded) fun ξ => ?_
    exact ciSup_le fun x => Stage.le_supportFn hM (cutU_mono hl m A x.2) ξ
  · show widthU e R l m A ≤ widthU e R l' m A
    rw [widthU_of_eq_empty (not_nonempty_iff_eq_empty.1 hne)]
    by_cases hne' : (cutU e R l' m A).Nonempty
    · exact widthU_nonneg he hne'
    · rw [widthU_of_eq_empty (not_nonempty_iff_eq_empty.1 hne')]

/-- A nondecreasing function stays below a continuous one on `[c, ∞)` iff it does at the rationals above `c`. -/
lemma forall_le_iff_rat {g B : ℝ → ℝ} (hg : Monotone g) (hB : Continuous B) (c : ℝ) :
    (∀ l, c ≤ l → g l ≤ B l) ↔ ∀ q : ℚ, c < q → g q ≤ B q := by
  refine ⟨fun h q hq => h q hq.le, fun h l hl => ?_⟩
  by_contra hlt
  push Not at hlt
  have hev : ∀ᶠ y in nhds l, B y < g l := (hB.tendsto l).eventually (Iio_mem_nhds hlt)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show l < l + ε by linarith)
  have hd : dist (q : ℝ) l < ε := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    linarith
  have h1 := h q (hl.trans_lt hq1)
  have h2 := hball hd
  have h3 := hg hq1.le
  linarith

/-- The frames whose width stays below a continuous bound at every level `ℓ₀ ≥ c` form a measurable set. -/
lemma measurableSet_widthOK (he : Continuous e) (R c : ℝ) {B : ℝ → ℝ} (hB : Continuous B) :
    MeasurableSet {q : Euc D × L D | ∀ l0, c ≤ l0 → widthU e R l0 q.1 q.2 ≤ B l0} := by
  have e1 : {q : Euc D × L D | ∀ l0, c ≤ l0 → widthU e R l0 q.1 q.2 ≤ B l0} =
      ⋂ r : ℚ, ⋂ (_ : c < (r : ℝ)), {q : Euc D × L D | widthU e R r q.1 q.2 ≤ B r} := by
    ext q
    simp only [mem_ofPred_eq, mem_iInter]
    exact forall_le_iff_rat (widthU_mono he R q.1 q.2) hB c
  rw [e1]
  exact MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_widthU he R r) measurable_const

/-! ### The mean on the cloud and the checks of the frame -/

/-- The mean of a continuous loss on the cloud `m + A W` is measurable in `(m, A)`. -/
lemma measurable_cloudInt (he : Continuous e) : Measurable fun q : Euc D × L D => ∫ w, e (q.1 + q.2 w) ∂(gam D) := by
  have hc : Continuous fun p : (Euc D × L D) × Euc D => e (p.1.1 + p.1.2 p.2) :=
    he.comp (continuous_fst.fst.add (continuous_fst.snd.clm_apply continuous_snd))
  exact (hc.measurable.stronglyMeasurable.integral_prod_right' (ν := gam D)).measurable

lemma continuous_precTrace : Continuous (precTrace : L D → ℝ) :=
  continuous_finsetSum _ fun _ _ =>
    ((continuous_id.clm_apply continuous_const).norm).pow 2

/-- The frames that pass the checks of Rule STOP and `S A = A S = I` form a closed set. -/
lemma isClosed_linkFrameOK (k : LGConst) (h : ℝ) : IsClosed {fr : LinkFrame D | LinkFrameOK k h fr} := by
  have hadj : Continuous fun A : L D => ContinuousLinearMap.adjoint A :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Euc D) (F := Euc D)).continuous
  have h1 : IsClosed {fr : LinkFrame D | ∀ x : Euc D, ‖ContinuousLinearMap.adjoint fr.2.1 x‖ ^ 2 ≤
      2 / D * ‖x‖ ^ 2} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le
      (((hadj.comp continuous_snd.fst).clm_apply continuous_const).norm.pow 2) continuous_const
  have h2 : IsClosed {fr : LinkFrame D | precTrace fr.2.2 ≤
      (anchorPar k D (anchorHorizon k D h)).SigInvMax} :=
    isClosed_le (continuous_precTrace.comp continuous_snd.snd) continuous_const
  have h3 : IsClosed {fr : LinkFrame D | ‖fr.1‖ ≤ (anchorPar k D (anchorHorizon k D h)).rStar} :=
    isClosed_le continuous_fst.norm continuous_const
  have h4 : IsClosed {fr : LinkFrame D | fr.2.2.comp fr.2.1 = ContinuousLinearMap.id ℝ (Euc D)} :=
    isClosed_eq (continuous_snd.snd.clm_comp continuous_snd.fst) continuous_const
  have h5 : IsClosed {fr : LinkFrame D | fr.2.1.comp fr.2.2 = ContinuousLinearMap.id ℝ (Euc D)} :=
    isClosed_eq (continuous_snd.fst.clm_comp continuous_snd.snd) continuous_const
  have e1 : {fr : LinkFrame D | LinkFrameOK k h fr} =
      (({fr : LinkFrame D | ∀ x : Euc D, ‖ContinuousLinearMap.adjoint fr.2.1 x‖ ^ 2 ≤ 2 / D * ‖x‖ ^ 2} ∩
        {fr | precTrace fr.2.2 ≤ (anchorPar k D (anchorHorizon k D h)).SigInvMax}) ∩
        {fr | ‖fr.1‖ ≤ (anchorPar k D (anchorHorizon k D h)).rStar}) ∩
      ({fr | fr.2.2.comp fr.2.1 = ContinuousLinearMap.id ℝ (Euc D)} ∩
        {fr | fr.2.1.comp fr.2.2 = ContinuousLinearMap.id ℝ (Euc D)}) := by
    ext fr
    simp only [mem_ofPred_eq, mem_inter_iff, LinkFrameOK, LGPar.StopOK, and_assoc]
  rw [e1]
  exact ((h1.inter h2).inter h3).inter (h4.inter h5)

end BcoDim.Oct30
