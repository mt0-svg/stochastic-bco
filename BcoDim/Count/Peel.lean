/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Step 2 of the accelerated method of Section "The accelerated method" of version 1.2 of the paper: the polar peel, deterministic part

Step 2 of the count of the accelerated method of Section "The accelerated method" of version 1.2 of the paper. The peel projects the kept part
`θ` of the gradient estimate on the polyhedra `C^{(j)} = {x ∈ S^⊥ : ⟪x, p⟫ ≤ τ₀ for every listed p}`.

* `cproj C θ`: the metric projection on a closed convex nonempty set (the Hilbert projection theorem,
  `exists_norm_eq_iInf_of_complete_convex`), with its variational inequality, uniqueness, nonexpansiveness.
* `cproj_pythag`: for `C' ⊆ C`, `‖θ - P_C θ‖² + ‖P_{C'} θ - P_C θ‖² ≤ ‖θ - P_{C'} θ‖²`.
* Step 2 (a), the count: along nested projections the squared steps sum to
  at most `‖θ - x^{(J)}‖²`, so steps longer than `δ` number at most `‖θ - x^{(J)}‖²/δ²`.
* `peel_step_gt`: a listed point `p` (lead above `τ₁ - τ₀/8` at `x^{(j)}`, at most `τ₀` at `x^{(j+1)}`, norm at most
  `c D`) makes the step longer than `(τ₁ - 9τ₀/8)/(c D)`, that is `3τ₀/(8 c D)` at `τ₁ = 3τ₀/2`.
* `polyh q τ`: the polyhedron `{x : ⟪x, q j⟫ ≤ τ ∀ j}`. `cproj_polyh_mem`: for `θ` in a subspace `V` and normals
  in `V`, the projection lies in `V`; so the peel may project on `polyh (Π_V ∘ p)` in place of `V ∩ polyh p`.
* `continuous_cproj_polyh`: for `τ > 0` the projection is jointly continuous in the normals and the point (the
  origin is strictly feasible), so the peel is measurable.
* Step 2 (c), the sign: `inner_sub_cproj_le` is the variational inequality at a point `w` of the set.
-/

namespace BcoDim.Count

open RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Proj

/-- The hypotheses under which `cproj C` is the metric projection on `C`. -/
def ProjOK (C : Set E) : Prop := C.Nonempty ∧ IsClosed C ∧ Convex ℝ C

variable [CompleteSpace E]

/-- The metric projection on `C` when `C` is closed, convex and nonempty; the identity otherwise. -/
noncomputable def cproj (C : Set E) (θ : E) : E := by
  classical
  exact if h : ProjOK C then
    Classical.choose (exists_norm_eq_iInf_of_complete_convex h.1 h.2.1.isComplete h.2.2 θ) else θ

variable {C C' : Set E}

lemma cproj_spec (h : ProjOK C) (θ : E) :
    cproj C θ ∈ C ∧ ‖θ - cproj C θ‖ = ⨅ w : C, ‖θ - w‖ := by
  classical
  have := Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex h.1 h.2.1.isComplete h.2.2 θ)
  simp only [cproj, h, ↓reduceDIte]
  exact this

lemma cproj_mem (h : ProjOK C) (θ : E) : cproj C θ ∈ C := (cproj_spec h θ).1

/-- The variational inequality of the projection. -/
lemma cproj_inner_le (h : ProjOK C) (θ : E) {z : E} (hz : z ∈ C) :
    ⟪θ - cproj C θ, z - cproj C θ⟫ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero h.2.2 (cproj_mem h θ)).1 (cproj_spec h θ).2 z hz

/-- Step 2 (c), the sign lemma as the variational inequality: for `w ∈ C`, `⟪w - P θ, θ - P θ⟫ ≤ 0`. -/
lemma inner_sub_cproj_le (h : ProjOK C) (θ : E) {w : E} (hw : w ∈ C) :
    ⟪w - cproj C θ, θ - cproj C θ⟫ ≤ 0 := by
  rw [real_inner_comm]; exact cproj_inner_le h θ hw

/-- A point of `C` satisfying the variational inequality is the projection. -/
lemma eq_cproj_of (h : ProjOK C) {θ x : E} (hx : x ∈ C) (hvi : ∀ z ∈ C, ⟪θ - x, z - x⟫ ≤ 0) :
    x = cproj C θ := by
  have h1 := hvi _ (cproj_mem h θ)
  have h2 := cproj_inner_le h θ hx
  have e : ⟪cproj C θ - x, cproj C θ - x⟫ ≤ 0 := by
    have : cproj C θ - x = (θ - x) - (θ - cproj C θ) := by abel
    have e2 : x - cproj C θ = -(cproj C θ - x) := by abel
    rw [e2, inner_neg_right] at h2
    calc ⟪cproj C θ - x, cproj C θ - x⟫ = ⟪θ - x, cproj C θ - x⟫ - ⟪θ - cproj C θ, cproj C θ - x⟫ := by
          rw [this, inner_sub_left]
      _ ≤ 0 := by linarith
  rw [real_inner_self_eq_norm_sq] at e
  have : ‖cproj C θ - x‖ = 0 := by nlinarith [norm_nonneg (cproj C θ - x)]
  rw [norm_eq_zero, sub_eq_zero] at this
  exact this.symm

lemma cproj_eq_self (h : ProjOK C) {θ : E} (hθ : θ ∈ C) : cproj C θ = θ :=
  (eq_cproj_of h hθ fun z _ => by simp).symm

/-- `‖P a - P b‖² ≤ ⟪a - b, P a - P b⟫`. -/
lemma sq_norm_cproj_sub_le (h : ProjOK C) (a b : E) :
    ‖cproj C a - cproj C b‖ ^ 2 ≤ ⟪a - b, cproj C a - cproj C b⟫ := by
  have h1 := cproj_inner_le h a (cproj_mem h b)
  have h2 := cproj_inner_le h b (cproj_mem h a)
  have e1 : cproj C b - cproj C a = -(cproj C a - cproj C b) := by abel
  rw [e1, inner_neg_right] at h1
  have e3 : a - b = (a - cproj C a) - (b - cproj C b) + (cproj C a - cproj C b) := by abel
  rw [e3, inner_add_left, inner_sub_left, real_inner_self_eq_norm_sq]
  linarith

/-- The projection is `1`-Lipschitz. -/
lemma norm_cproj_sub_le (h : ProjOK C) (a b : E) : ‖cproj C a - cproj C b‖ ≤ ‖a - b‖ := by
  have h1 := sq_norm_cproj_sub_le h a b
  have h2 := real_inner_le_norm (a - b) (cproj C a - cproj C b)
  rcases (norm_nonneg (cproj C a - cproj C b)).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · nlinarith

/-- With `0 ∈ C`: `‖P θ‖ ≤ ‖θ‖`. -/
lemma norm_cproj_le (h : ProjOK C) (h0 : (0 : E) ∈ C) (θ : E) : ‖cproj C θ‖ ≤ ‖θ‖ := by
  have := norm_cproj_sub_le h θ 0
  rwa [cproj_eq_self h h0, sub_zero, sub_zero] at this

/-- With `0 ∈ C`: `‖θ - P θ‖ ≤ ‖θ‖`. -/
lemma norm_sub_cproj_le (h : ProjOK C) (h0 : (0 : E) ∈ C) (θ : E) : ‖θ - cproj C θ‖ ≤ ‖θ‖ := by
  have hvi := cproj_inner_le h θ h0
  have e : ‖θ - cproj C θ‖ ^ 2 = ⟪θ - cproj C θ, θ⟫ + ⟪θ - cproj C θ, 0 - cproj C θ⟫ := by
    rw [← inner_add_right, ← real_inner_self_eq_norm_sq]; congr 1; abel
  have h2 := real_inner_le_norm (θ - cproj C θ) θ
  rcases (norm_nonneg (θ - cproj C θ)).eq_or_lt with h0' | h0'
  · rw [← h0']; exact norm_nonneg _
  · nlinarith

/-- For `C' ⊆ C`: `‖θ - P_C θ‖² + ‖P_{C'} θ - P_C θ‖² ≤ ‖θ - P_{C'} θ‖²`. -/
lemma cproj_pythag (h : ProjOK C) (h' : ProjOK C') (hsub : C' ⊆ C) (θ : E) :
    ‖θ - cproj C θ‖ ^ 2 + ‖cproj C' θ - cproj C θ‖ ^ 2 ≤ ‖θ - cproj C' θ‖ ^ 2 := by
  have hvi := cproj_inner_le h θ (hsub (cproj_mem h' θ))
  have e : θ - cproj C' θ = (θ - cproj C θ) - (cproj C' θ - cproj C θ) := by abel
  have h2 := norm_sub_sq_real (θ - cproj C θ) (cproj C' θ - cproj C θ)
  rw [← e] at h2
  linarith

end Proj

/-- A listed point makes a long step: lead above `τ₁ - τ₀/8` at `x`, at most `τ₀` at `x'`, `‖p‖ ≤ c D`. -/
lemma peel_step_gt {x x' p : E} {cD τ0 τ1 : ℝ} (hcD : 0 < cD) (hlead : τ1 - τ0 / 8 < ⟪x, p⟫)
    (hcut : ⟪x', p⟫ ≤ τ0) (hp : ‖p‖ ≤ cD) : (τ1 - 9 * τ0 / 8) / cD < ‖x' - x‖ := by
  rw [div_lt_iff₀ hcD]
  have h1 : ⟪x - x', p⟫ ≤ ‖x' - x‖ * cD := by
    calc ⟪x - x', p⟫ ≤ ‖x - x'‖ * ‖p‖ := real_inner_le_norm _ _
      _ ≤ ‖x' - x‖ * cD := by rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  rw [inner_sub_left] at h1
  linarith

section Polyh

/-- The polyhedron `{x : ⟪x, q j⟫ ≤ τ for every j}`. -/
def polyh {ι : Type*} (q : ι → E) (τ : ℝ) : Set E := {x | ∀ j, ⟪x, q j⟫ ≤ τ}

variable {ι : Type*}

lemma isClosed_polyh (q : ι → E) (τ : ℝ) : IsClosed (polyh q τ) := by
  have : polyh q τ = ⋂ j, {x : E | ⟪x, q j⟫ ≤ τ} := by ext x; simp [polyh]
  rw [this]
  exact isClosed_iInter fun j => isClosed_le (continuous_id.inner continuous_const) continuous_const

lemma convex_polyh (q : ι → E) (τ : ℝ) : Convex ℝ (polyh q τ) := by
  have : polyh q τ = ⋂ j, {x : E | ⟪x, q j⟫ ≤ τ} := by ext x; simp [polyh]
  rw [this]
  refine convex_iInter fun j => ?_
  exact convex_halfSpace_le (f := fun x => ⟪x, q j⟫) ⟨fun x y => inner_add_left x y _,
    fun c x => real_inner_smul_left x _ c⟩ τ

lemma zero_mem_polyh (q : ι → E) {τ : ℝ} (hτ : 0 ≤ τ) : (0 : E) ∈ polyh q τ := fun j => by simpa using hτ

lemma projOK_polyh (q : ι → E) {τ : ℝ} (hτ : 0 ≤ τ) : ProjOK (polyh q τ) :=
  ⟨⟨0, zero_mem_polyh q hτ⟩, isClosed_polyh q τ, convex_polyh q τ⟩

/-- More constraints, a smaller polyhedron: if every normal of `q` is `0` or a normal of `q'`. -/
lemma polyh_subset {ι' : Type*} {q : ι → E} {q' : ι' → E} {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ j, q j = 0 ∨ ∃ j', q' j' = q j) : polyh q' τ ⊆ polyh q τ := by
  intro x hx j
  rcases h j with h0 | ⟨j', hj'⟩
  · simpa [h0] using hτ
  · rw [← hj']; exact hx j'

variable [CompleteSpace E]

/-- For `θ` in a subspace `V` and normals in `V`, the projection on the polyhedron lies in `V`. -/
lemma cproj_polyh_mem (V : Submodule ℝ E) [V.HasOrthogonalProjection] {q : ι → E} (hq : ∀ j, q j ∈ V)
    {τ : ℝ} (hτ : 0 ≤ τ) {θ : E} (hθ : θ ∈ V) : cproj (polyh q τ) θ ∈ V := by
  set x := cproj (polyh q τ) θ
  set y := V.starProjection x
  have hyV : y ∈ V := V.starProjection_apply_mem x
  -- `⟪x - y, w⟫ = 0` for `w ∈ V`
  have horth : ∀ w ∈ V, ⟪x - y, w⟫ = 0 := fun w hw => V.starProjection_inner_eq_zero x w hw
  have hy : y ∈ polyh q τ := by
    intro j
    have hx : x ∈ polyh q τ := cproj_mem (projOK_polyh q hτ) θ
    have := horth (q j) (hq j)
    rw [inner_sub_left] at this
    linarith [hx j]
  have hvi := cproj_inner_le (projOK_polyh q hτ) θ hy
  have e : ⟪θ - x, y - x⟫ = ‖y - x‖ ^ 2 := by
    have h1 : θ - x = (θ - y) + (y - x) := by abel
    have h2 : ⟪θ - y, y - x⟫ = 0 := by
      have := horth (θ - y) (V.sub_mem hθ hyV)
      rw [real_inner_comm, show y - x = -(x - y) by abel, inner_neg_left, this, neg_zero]
    rw [h1, inner_add_left, h2, zero_add, real_inner_self_eq_norm_sq]
  rw [e] at hvi
  have : ‖y - x‖ = 0 := by nlinarith [norm_nonneg (y - x)]
  rw [norm_eq_zero, sub_eq_zero] at this
  rw [← this]; exact hyV

end Polyh

section Continuity

variable [CompleteSpace E] {N : ℕ}

/-- For `τ > 0`, moving the normals by `ε` moves the projection of `θ` by at most `(2‖θ‖³ε/τ)^{1/2}`: the squared
distance between the projections is at most `2‖θ‖³ ‖q - q'‖/τ` when `‖θ‖ ‖q - q'‖ ≤ τ`. -/
lemma sq_norm_cproj_polyh_sub_le {τ : ℝ} (hτ : 0 < τ) (q q' : Fin N → E) (θ : E)
    (hsmall : ‖θ‖ * ‖q - q'‖ ≤ τ) :
    ‖cproj (polyh q τ) θ - cproj (polyh q' τ) θ‖ ^ 2 ≤ 2 * ‖θ‖ ^ 2 * (‖θ‖ * ‖q - q'‖ / τ) := by
  set ε := ‖θ‖ * ‖q - q'‖ / τ with hε
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one hτ]; exact hsmall
  have hA := projOK_polyh q hτ.le
  have hB := projOK_polyh q' hτ.le
  set a := cproj (polyh q τ) θ
  set b := cproj (polyh q' τ) θ
  have ha : ‖a‖ ≤ ‖θ‖ := norm_cproj_le hA (zero_mem_polyh q hτ.le) θ
  have hb : ‖b‖ ≤ ‖θ‖ := norm_cproj_le hB (zero_mem_polyh q' hτ.le) θ
  have hta : ‖θ - a‖ ≤ ‖θ‖ := norm_sub_cproj_le hA (zero_mem_polyh q hτ.le) θ
  have htb : ‖θ - b‖ ≤ ‖θ‖ := norm_sub_cproj_le hB (zero_mem_polyh q' hτ.le) θ
  have hqj : ∀ j, ‖q j - q' j‖ ≤ ‖q - q'‖ := fun j => by
    rw [← Pi.sub_apply]; exact norm_le_pi_norm (q - q') j
  -- `(1 - ε) x` moves from one polyhedron to the other
  have hmove : ∀ (r r' : Fin N → E) (x : E), x ∈ polyh r τ → ‖x‖ ≤ ‖θ‖ →
      (∀ j, ‖r j - r' j‖ ≤ ‖q - q'‖) → (1 - ε) • x ∈ polyh r' τ := by
    intro r r' x hx hxn hr j
    have h1 : ⟪x, r' j⟫ ≤ τ + ‖θ‖ * ‖q - q'‖ := by
      have : ⟪x, r' j⟫ = ⟪x, r j⟫ + ⟪x, r' j - r j⟫ := by rw [inner_sub_right]; ring
      rw [this]
      have h2 : ⟪x, r' j - r j⟫ ≤ ‖θ‖ * ‖q - q'‖ := by
        calc ⟪x, r' j - r j⟫ ≤ ‖x‖ * ‖r' j - r j‖ := real_inner_le_norm _ _
          _ ≤ ‖θ‖ * ‖q - q'‖ := by
            rw [norm_sub_rev]; exact mul_le_mul hxn (hr j) (norm_nonneg _) (norm_nonneg _)
      linarith [hx j]
    have h3 : ‖θ‖ * ‖q - q'‖ = ε * τ := by rw [hε]; field_simp
    rw [real_inner_smul_left]
    rw [h3] at h1
    have h4 : (1 - ε) * ⟪x, r' j⟫ ≤ (1 - ε) * (τ + ε * τ) := mul_le_mul_of_nonneg_left h1 (by linarith)
    nlinarith [mul_nonneg (sq_nonneg ε) hτ.le]
  have ha' : (1 - ε) • a ∈ polyh q' τ := hmove q q' a (cproj_mem hA θ) ha hqj
  have hb' : (1 - ε) • b ∈ polyh q τ := hmove q' q b (cproj_mem hB θ) hb fun j => by
    rw [norm_sub_rev]; exact hqj j
  have v1 := cproj_inner_le hA θ hb'
  have v2 := cproj_inner_le hB θ ha'
  -- sum of the two inequalities
  have e1 : (1 - ε) • b - a = (b - a) - ε • b := by rw [sub_smul, one_smul]; abel
  have e2 : (1 - ε) • a - b = (a - b) - ε • a := by rw [sub_smul, one_smul]; abel
  rw [e1, inner_sub_right, real_inner_smul_right] at v1
  rw [e2, inner_sub_right, real_inner_smul_right] at v2
  have key : ⟪θ - a, b - a⟫ + ⟪θ - b, a - b⟫ = ‖a - b‖ ^ 2 := by
    have e3 : a - b = -(b - a) := by abel
    rw [e3, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left, show θ - a - (θ - b) = b - a by abel,
      real_inner_self_eq_norm_sq, norm_neg]
  have c1 : ⟪θ - a, b⟫ ≤ ‖θ‖ * ‖θ‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul hta hb (norm_nonneg _) (norm_nonneg _))
  have c2 : ⟪θ - b, a⟫ ≤ ‖θ‖ * ‖θ‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul htb ha (norm_nonneg _) (norm_nonneg _))
  nlinarith [mul_le_mul_of_nonneg_left c1 hε0, mul_le_mul_of_nonneg_left c2 hε0]

/-- For `τ > 0`, the projection on `polyh q τ` is jointly continuous in the normals `q` and the point `θ`. -/
lemma continuous_cproj_polyh {τ : ℝ} (hτ : 0 < τ) :
    Continuous fun p : (Fin N → E) × E => cproj (polyh p.1 τ) p.2 := by
  rw [Metric.continuous_iff]
  rintro ⟨q, θ⟩ ε hε
  -- the normals within `δ₁` move the projection of `θ` by less than `ε/2`
  set c := 2 * (‖θ‖ + 1) ^ 3 / τ with hc
  have hc0 : 0 < c := by positivity
  set δ₁ := min (τ / (‖θ‖ + 1)) ((ε / 2) ^ 2 / c) with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min (by positivity) (by positivity)
  refine ⟨min δ₁ (ε / 2), lt_min hδ₁0 (by positivity), ?_⟩
  rintro ⟨q', θ'⟩ hd
  simp only [Prod.dist_eq, lt_min_iff, max_lt_iff] at hd
  obtain ⟨⟨hq1, hθ1⟩, ⟨hq2, hθ2⟩⟩ := hd
  have hq : ‖q' - q‖ < δ₁ := by rwa [← dist_eq_norm]
  have hθ : ‖θ' - θ‖ < ε / 2 := by rwa [← dist_eq_norm]
  rw [dist_eq_norm]
  have hB := projOK_polyh q' hτ.le
  -- `‖P' θ' - P' θ‖ ≤ ‖θ' - θ‖`
  have t1 := norm_cproj_sub_le hB θ' θ
  -- `‖P' θ - P θ‖ < ε/2`
  have t2 : ‖cproj (polyh q' τ) θ - cproj (polyh q τ) θ‖ < ε / 2 := by
    have hsmall : ‖θ‖ * ‖q' - q‖ ≤ τ := by
      have : ‖q' - q‖ ≤ τ / (‖θ‖ + 1) := hq.le.trans (min_le_left _ _)
      calc ‖θ‖ * ‖q' - q‖ ≤ (‖θ‖ + 1) * (τ / (‖θ‖ + 1)) :=
            mul_le_mul (by linarith) this (norm_nonneg _) (by positivity)
        _ = τ := by field_simp
    have hsq := sq_norm_cproj_polyh_sub_le hτ q' q θ hsmall
    have hb : 2 * ‖θ‖ ^ 2 * (‖θ‖ * ‖q' - q‖ / τ) ≤ c * ‖q' - q‖ := by
      rw [hc]
      have : ‖θ‖ ^ 3 ≤ (‖θ‖ + 1) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 3
      have e : 2 * ‖θ‖ ^ 2 * (‖θ‖ * ‖q' - q‖ / τ) = 2 * ‖θ‖ ^ 3 / τ * ‖q' - q‖ := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by gcongr) (norm_nonneg _)
    have hlt : c * ‖q' - q‖ < (ε / 2) ^ 2 := by
      have : ‖q' - q‖ < (ε / 2) ^ 2 / c := hq.trans_le (min_le_right _ _)
      rwa [lt_div_iff₀ hc0, mul_comm] at this
    have : ‖cproj (polyh q' τ) θ - cproj (polyh q τ) θ‖ ^ 2 < (ε / 2) ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
  calc ‖cproj (polyh q' τ) θ' - cproj (polyh q τ) θ‖
      ≤ ‖cproj (polyh q' τ) θ' - cproj (polyh q' τ) θ‖ +
          ‖cproj (polyh q' τ) θ - cproj (polyh q τ) θ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (t1.trans hθ.le) t2
    _ = ε := by ring

end Continuity

end BcoDim.Count
