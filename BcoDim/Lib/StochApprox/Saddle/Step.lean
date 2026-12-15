/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.Saddle.SpecStep
public import BcoDim.Lib.StochApprox.Saddle.Proj
public import BcoDim.Lib.Convex.Persp.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity

/-!
# The projected step of the saddle-point run: proofs

The four closed statements of `BcoDim.Lib.StochApprox.Saddle.SpecStep` are proved here.

`sadProj_spec` (`SadProjSpec`): the exact projection on the cone `perspCone K lam` in the block metric exists (a
minimiser of a continuous function that tends to infinity on a closed set), is Fejér (no farther than `y` from any
point of the cone) and does not lower `z` (`coneProj_z_ge`).

`sadPair_le` (`SadPairLeSpec`): Cauchy and Schwarz for the pairing, through the four-term inequality
`sadStep_aux_cs4`, with the weights `√ρ`, `√σ` and `1/√ρ`, `1/√σ`.

`sadNorm_tri` (`SadNormTriSpec`): the triangle inequality of the metric, from the expansion of `‖x + y‖²` and the same
Cauchy and Schwarz bound.

`sadStep_spec` (`SadStepSpec`): Lemma PROJ, from the exact expansion of `‖pre - xs‖²` in
`sadStep_aux_pre_identity`, where `pre = x - η 𝓜⁻¹ g`.

The projections are `Uᗮ.starProjection` (Π_V) and `U.starProjection` (Π_U).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-! ### Projection algebra -/

/-- The inner product splits along `U` and `Uᗮ`. -/
theorem sadStep_aux_split {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] (u v : E) :
    ⟪u, v⟫ = ⟪Uᗮ.starProjection u, Uᗮ.starProjection v⟫ + ⟪U.starProjection u, U.starProjection v⟫ := by
  have h1 : ⟪U.starProjection u, Uᗮ.starProjection v⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (U.starProjection_apply_mem u) (Uᗮ.starProjection_apply_mem v)
  have h2 : ⟪Uᗮ.starProjection u, U.starProjection v⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (U.starProjection_apply_mem v) (Uᗮ.starProjection_apply_mem u)
  have hu := Submodule.starProjection_add_starProjection_orthogonal (K := U) u
  have hv := Submodule.starProjection_add_starProjection_orthogonal (K := U) v
  calc ⟪u, v⟫
      = ⟪U.starProjection u + Uᗮ.starProjection u, U.starProjection v + Uᗮ.starProjection v⟫ := by
        rw [hu, hv]
    _ = ⟪Uᗮ.starProjection u, Uᗮ.starProjection v⟫ + ⟪U.starProjection u, U.starProjection v⟫ := by
        simp only [inner_add_left, inner_add_right, h1, h2]
        ring

/-- The orthogonal projection onto `Uᗮ` fixes its range. -/
theorem sadStep_aux_VV {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] (u : E) :
    Uᗮ.starProjection (Uᗮ.starProjection u) = Uᗮ.starProjection u :=
  Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem Uᗮ u)

/-- The orthogonal projection onto `U` fixes its range. -/
theorem sadStep_aux_UU {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] (u : E) :
    U.starProjection (U.starProjection u) = U.starProjection u :=
  Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem U u)

/-- The projection onto `Uᗮ` kills the range of the projection onto `U`. -/
theorem sadStep_aux_VU {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] (u : E) :
    Uᗮ.starProjection (U.starProjection u) = 0 :=
  Submodule.starProjection_orthogonal_apply_eq_zero (Submodule.starProjection_apply_mem U u)

/-- The projection onto `U` kills the range of the projection onto `Uᗮ`. -/
theorem sadStep_aux_UV {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] (u : E) :
    U.starProjection (Uᗮ.starProjection u) = 0 := by
  have h := Submodule.starProjection_add_starProjection_orthogonal (K := U) (Uᗮ.starProjection u)
  rw [sadStep_aux_VV U u] at h
  exact add_right_cancel (h.trans (zero_add _).symm)

/-- The square of `‖a - t • b‖`, with the inner product written against `b`. -/
theorem sadStep_aux_sub_smul_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) (t : ℝ) :
    ‖a - t • b‖ ^ 2 = ‖a‖ ^ 2 - 2 * t * ⟪b, a⟫ + t ^ 2 * ‖b‖ ^ 2 := by
  have hc : ⟪b, a⟫ = ⟪a, b⟫ := real_inner_comm a b
  rw [hc, norm_sub_sq_real, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-! ### The block metric and its bilinear form -/

/-- The bilinear form of the `(p, z)` block metric `|Π_V Δp|² + ρ |Π_U Δp|² + Δz²`. -/
noncomputable def sadStep_aux_bil {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] (ρ : ℝ) (u v : E × ℝ) : ℝ :=
  ⟪Uᗮ.starProjection u.1, Uᗮ.starProjection v.1⟫ + ρ * ⟪U.starProjection u.1, U.starProjection v.1⟫ +
    u.2 * v.2

/-- The block metric of a sum: `W(u + v) = W u + 2 B(u, v) + W v`. -/
theorem sadStep_aux_block_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] (ρ : ℝ) (u v : E × ℝ) :
    sadBlockSq U ρ (u + v) = sadBlockSq U ρ u + 2 * sadStep_aux_bil U ρ u v + sadBlockSq U ρ v := by
  simp only [sadBlockSq, sadStep_aux_bil, Prod.fst_add, Prod.snd_add, map_add, norm_add_sq_real]
  ring

/-- The block metric of a scalar multiple: `W(a + t • b) = W a + 2 t B(a, b) + t² W b`. -/
theorem sadStep_aux_block_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] (ρ : ℝ) (a b : E × ℝ) (t : ℝ) :
    sadBlockSq U ρ (a + t • b) =
      sadBlockSq U ρ a + 2 * t * sadStep_aux_bil U ρ a b + t ^ 2 * sadBlockSq U ρ b := by
  have h := sadStep_aux_block_add U ρ a (t • b)
  have hs : sadStep_aux_bil U ρ a (t • b) = t * sadStep_aux_bil U ρ a b := by
    simp only [sadStep_aux_bil, Prod.smul_fst, Prod.smul_snd, map_smul, real_inner_smul_right, smul_eq_mul]
    ring
  have hw : sadBlockSq U ρ (t • b) = t ^ 2 * sadBlockSq U ρ b := by
    simp only [sadBlockSq, Prod.smul_fst, Prod.smul_snd, map_smul, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, smul_eq_mul]
    ring
  rw [h, hs, hw]
  ring

theorem sadStep_aux_block_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] {ρ : ℝ} (hρ : 0 ≤ ρ) (v : E × ℝ) :
    0 ≤ sadBlockSq U ρ v := by
  unfold sadBlockSq
  have h1 := sq_nonneg ‖Uᗮ.starProjection v.1‖
  have h2 := mul_nonneg hρ (sq_nonneg ‖U.starProjection v.1‖)
  have h3 := sq_nonneg v.2
  linarith

theorem sadStep_aux_block_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] (ρ : ℝ) (v : E × ℝ) :
    sadBlockSq U ρ (-v) = sadBlockSq U ρ v := by
  simp only [sadBlockSq, Prod.fst_neg, Prod.snd_neg, map_neg, norm_neg, neg_sq]

/-- A quadratic in `t` that is nonnegative on `(0, 1]` has nonnegative linear coefficient. -/
theorem sadStep_aux_nonneg_of_quad (b Q : ℝ) (hQ : 0 ≤ Q)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ 2 * t * b + t ^ 2 * Q) : 0 ≤ b := by
  by_contra hb
  push Not at hb
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Q - b + 1 := ⟨_, rfl⟩
  have hDpos : 0 < D := by rw [hD]; linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = -b / D := ⟨_, rfl⟩
  have htD : t * D = -b := by rw [ht]; exact div_mul_cancel₀ (-b) hDpos.ne'
  have htpos : 0 < t := by rw [ht]; exact div_pos (by linarith) hDpos
  have htle : t ≤ 1 := by
    rw [ht, div_le_one hDpos, hD]
    linarith
  have hkey := h t htpos htle
  have hs : (2 * b + t * Q) * D = b * (Q - 2 * b + 2) := by
    have e : (2 * b + t * Q) * D = 2 * b * D + Q * (t * D) := by ring
    rw [e, htD, hD]
    ring
  have hsneg : 2 * b + t * Q < 0 := by
    have hneg : b * (Q - 2 * b + 2) < 0 := mul_neg_of_neg_of_pos hb (by linarith)
    by_contra hcon
    push Not at hcon
    have : 0 ≤ (2 * b + t * Q) * D := mul_nonneg hcon hDpos.le
    linarith
  have hneg2 : t * (2 * b + t * Q) < 0 := mul_neg_of_pos_of_neg htpos hsneg
  nlinarith

/-- The cone `perspCone K lam` is closed when `K` is closed and `lam > 0`. -/
theorem sadStep_aux_cone_closed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : IsClosed K) {lam : ℝ} (hlam : 0 < lam) :
    IsClosed (perspCone K lam) := by
  have hcont : ContinuousOn (fun x : E × ℝ => x.2⁻¹ • x.1) {x : E × ℝ | lam ≤ x.2} := fun _x hx =>
    ((continuous_snd.continuousAt.inv₀ (lt_of_lt_of_le hlam hx).ne').smul
      continuous_fst.continuousAt).continuousWithinAt
  exact hcont.preimage_isClosed_of_isClosed (isClosed_le continuous_const continuous_snd) hK

/-- The block metric dominates `min(1, ρ)` times the squared norm. -/
theorem sadStep_aux_lower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] {ρ : ℝ} (hρ : 0 < ρ) (v : E × ℝ) :
    min 1 ρ * ‖v‖ ^ 2 ≤ sadBlockSq U ρ v := by
  have hm1 : min 1 ρ ≤ 1 := min_le_left _ _
  have hmρ : min 1 ρ ≤ ρ := min_le_right _ _
  have hm0 : 0 ≤ min 1 ρ := le_min zero_le_one hρ.le
  have hn : ‖v‖ ^ 2 ≤ ‖v.1‖ ^ 2 + v.2 ^ 2 := by
    rw [Prod.norm_def v]
    rcases le_total ‖v.1‖ ‖v.2‖ with h | h
    · rw [max_eq_right h, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg ‖v.1‖]
    · rw [max_eq_left h]
      nlinarith [sq_nonneg v.2]
  have hsplit := Submodule.norm_sq_eq_add_norm_sq_starProjection v.1 U
  have h1 : min 1 ρ * ‖Uᗮ.starProjection v.1‖ ^ 2 ≤ ‖Uᗮ.starProjection v.1‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) hm1
  have h2 : min 1 ρ * ‖U.starProjection v.1‖ ^ 2 ≤ ρ * ‖U.starProjection v.1‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hmρ (sq_nonneg _)
  have h3 : min 1 ρ * v.2 ^ 2 ≤ v.2 ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hm1
  have h4 := mul_le_mul_of_nonneg_left hn hm0
  have h5 : min 1 ρ * ‖v.1‖ ^ 2 =
      min 1 ρ * (‖U.starProjection v.1‖ ^ 2 + ‖Uᗮ.starProjection v.1‖ ^ 2) := by
    rw [hsplit]
  unfold sadBlockSq
  nlinarith

/-- A radius with `F ≤ m R²` and `R ≥ 1`, for `m > 0` and `F ≥ 0`. -/
theorem sadStep_aux_radius (F m : ℝ) (hm : 0 < m) (hF : 0 ≤ F) :
    ∃ R : ℝ, 1 ≤ R ∧ F ≤ m * R ^ 2 := by
  have hdiv : 0 ≤ F / m := div_nonneg hF hm.le
  refine ⟨F / m + 1, by linarith, ?_⟩
  have h1 : m * (F / m + 1) = F + m := by
    have hmne : m ≠ 0 := hm.ne'
    field_simp
  have h2 : 1 ≤ F / m + 1 := by linarith
  nlinarith

/-! ### Existence and the Fejér property of the projection -/

/-- A nearest point of the cone in the block metric exists. -/
theorem sadStep_aux_exists {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Submodule ℝ E) [U.HasOrthogonalProjection] {K : Set E} {ρ lam : ℝ}
    (hK : IsClosed K) (h0 : (0 : E) ∈ K) (hρ : 0 < ρ) (hlam : 0 < lam) (y : E × ℝ) :
    ∃ x ∈ perspCone K lam, ∀ c ∈ perspCone K lam,
      sadBlockSq U ρ (x - y) ≤ sadBlockSq U ρ (c - y) := by
  have hCc : IsClosed (perspCone K lam) := sadStep_aux_cone_closed hK hlam
  have hc0 : ((0 : E), lam) ∈ perspCone K lam := ⟨le_refl lam, by simpa using h0⟩
  obtain ⟨R0, hR1, hFR⟩ :=
    sadStep_aux_radius (sadBlockSq U ρ (((0 : E), lam) - y)) (min 1 ρ) (lt_min one_pos hρ)
      (sadStep_aux_block_nonneg U hρ.le _)
  have hcont : Continuous (fun c : E × ℝ => sadBlockSq U ρ (c - y)) := by
    unfold sadBlockSq
    fun_prop
  have hcoer : ∀ᶠ c in Filter.cocompact (E × ℝ) ⊓ Filter.principal (perspCone K lam),
      sadBlockSq U ρ (((0 : E), lam) - y) ≤ sadBlockSq U ρ (c - y) := by
    have hev : ∀ᶠ c in Filter.cocompact (E × ℝ), ‖y‖ + R0 ≤ ‖c‖ :=
      tendsto_norm_cocompact_atTop.eventually_ge_atTop _
    refine (hev.filter_mono inf_le_left).mono fun c hc => ?_
    have h1 : R0 ≤ ‖c - y‖ := by linarith [norm_sub_norm_le c y]
    have h2 : R0 ^ 2 ≤ ‖c - y‖ ^ 2 := by nlinarith
    have h3 := sadStep_aux_lower U hρ (c - y)
    have h4 := mul_le_mul_of_nonneg_left h2 (lt_min one_pos hρ).le
    linarith
  obtain ⟨x, hxC, hmin⟩ := (hcont.continuousOn).exists_isMinOn' hCc hc0 hcoer
  exact ⟨x, hxC, fun c hc => isMinOn_iff.1 hmin c hc⟩

/-- The Fejér property of a minimiser over a convex set. -/
theorem sadStep_aux_fejer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] {ρ : ℝ} (hρ : 0 ≤ ρ) {C : Set (E × ℝ)}
    (hC : Convex ℝ C) (y x c : E × ℝ) (hx : x ∈ C) (hc : c ∈ C)
    (hmin : ∀ c' ∈ C, sadBlockSq U ρ (x - y) ≤ sadBlockSq U ρ (c' - y)) :
    sadBlockSq U ρ (x - c) ≤ sadBlockSq U ρ (y - c) := by
  have hbil : 0 ≤ sadStep_aux_bil U ρ (x - y) (c - x) := by
    apply sadStep_aux_nonneg_of_quad _ _ (sadStep_aux_block_nonneg U hρ (c - x))
    intro t ht0 ht1
    have hz : x + t • (c - x) ∈ C := by
      have e : x + t • (c - x) = (1 - t) • x + t • c := by module
      rw [e]
      exact hC hx hc (show (0 : ℝ) ≤ 1 - t by linarith) ht0.le (show (1 - t) + t = 1 by ring)
    have hm := hmin _ hz
    have e2 : x + t • (c - x) - y = (x - y) + t • (c - x) := by abel
    rw [e2, sadStep_aux_block_smul] at hm
    linarith
  have e1 : y - c = -((x - y) + (c - x)) := by abel
  have e2 : x - c = -(c - x) := by abel
  rw [e1, e2, sadStep_aux_block_neg, sadStep_aux_block_neg, sadStep_aux_block_add]
  have := sadStep_aux_block_nonneg U hρ (x - y)
  linarith

/-! ### Proof of `SadProjSpec` -/

theorem sadProj_spec : SadProjSpec := by
  intro E _ _ _ U K ρ lam hK hconv h0 hρ hlam y
  have hex := sadStep_aux_exists U hK h0 hρ hlam y
  have hP : sadProj U K ρ lam y ∈ perspCone K lam ∧
      ∀ c ∈ perspCone K lam, sadBlockSq U ρ (sadProj U K ρ lam y - y) ≤ sadBlockSq U ρ (c - y) :=
    Classical.epsilon_spec hex
  refine ⟨hP.1, fun c hc => ?_, ?_⟩
  · exact sadStep_aux_fejer U hρ.le (perspCone_convex E K lam hconv hlam) y _ c hP.1 hc hP.2
  · refine coneProj_z_ge E K lam (fun v => ‖Uᗮ.starProjection v‖ ^ 2 + ρ * ‖U.starProjection v‖ ^ 2) y _
      hconv h0 hlam hP.1 (fun x hx => ?_)
    have h := hP.2 x hx
    unfold sadBlockSq at h
    exact h

/-! ### Cauchy and Schwarz -/

/-- Four-term Cauchy and Schwarz with absolute values of the terms bounded by products. -/
theorem sadStep_aux_cs4 (A1 A2 A3 A4 a1 a2 a3 a4 b1 b2 b3 b4 : ℝ)
    (h1 : |A1| ≤ a1 * b1) (h2 : |A2| ≤ a2 * b2) (h3 : |A3| ≤ a3 * b3) (h4 : |A4| ≤ a4 * b4) :
    |A1 + A2 + A3 + A4| ≤
      √(a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) * √(b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2) := by
  have hT : |A1 + A2 + A3 + A4| ≤ a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4 := by
    have e1 := abs_add_le (A1 + A2 + A3) A4
    have e2 := abs_add_le (A1 + A2) A3
    have e3 := abs_add_le A1 A2
    linarith
  have hcs : (a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4) ^ 2 ≤
      (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2) := by
    nlinarith [sq_nonneg (a1 * b2 - a2 * b1), sq_nonneg (a1 * b3 - a3 * b1), sq_nonneg (a1 * b4 - a4 * b1),
      sq_nonneg (a2 * b3 - a3 * b2), sq_nonneg (a2 * b4 - a4 * b2), sq_nonneg (a3 * b4 - a4 * b3)]
  have hsq : (A1 + A2 + A3 + A4) ^ 2 ≤ (a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4) ^ 2 := by
    have hA := abs_nonneg (A1 + A2 + A3 + A4)
    have hs := sq_abs (A1 + A2 + A3 + A4)
    nlinarith
  have hA : 0 ≤ a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 := by positivity
  rw [← Real.sqrt_mul hA]
  exact Real.abs_le_sqrt (le_trans hsq hcs)

theorem sadStep_aux_normSq_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (x : E × ℝ × ℝ) : 0 ≤ sadNormSq U ρ σ x := by
  unfold sadNormSq
  have h1 := sq_nonneg ‖Uᗮ.starProjection x.1‖
  have h2 := mul_nonneg hρ (sq_nonneg ‖U.starProjection x.1‖)
  have h3 := sq_nonneg x.2.1
  have h4 := mul_nonneg hσ (sq_nonneg x.2.2)
  linarith

/-- The bilinear form of the metric `‖·‖²_M` on `E × ℝ × ℝ`. -/
noncomputable def sadStep_aux_B {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] (ρ σ : ℝ) (x y : E × ℝ × ℝ) : ℝ :=
  ⟪Uᗮ.starProjection x.1, Uᗮ.starProjection y.1⟫ + ρ * ⟪U.starProjection x.1, U.starProjection y.1⟫ +
    x.2.1 * y.2.1 + σ * (x.2.2 * y.2.2)

theorem sadStep_aux_normSq_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] (ρ σ : ℝ) (x y : E × ℝ × ℝ) :
    sadNormSq U ρ σ (x + y) = sadNormSq U ρ σ x + sadNormSq U ρ σ y + 2 * sadStep_aux_B U ρ σ x y := by
  simp only [sadNormSq, sadStep_aux_B, Prod.fst_add, Prod.snd_add, map_add, norm_add_sq_real]
  ring

/-- The bilinear form of the metric is bounded by the product of the square roots of the norms. -/
theorem sadStep_aux_B_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (x y : E × ℝ × ℝ) :
    |sadStep_aux_B U ρ σ x y| ≤ √(sadNormSq U ρ σ x) * √(sadNormSq U ρ σ y) := by
  have hs := Real.mul_self_sqrt hρ
  have ht := Real.mul_self_sqrt hσ
  have hs2 : √ρ ^ 2 = ρ := Real.sq_sqrt hρ
  have ht2 : √σ ^ 2 = σ := Real.sq_sqrt hσ
  have h1 : |⟪Uᗮ.starProjection x.1, Uᗮ.starProjection y.1⟫| ≤
      ‖Uᗮ.starProjection x.1‖ * ‖Uᗮ.starProjection y.1‖ :=
    abs_real_inner_le_norm _ _
  have h2 : |ρ * ⟪U.starProjection x.1, U.starProjection y.1⟫| ≤
      (√ρ * ‖U.starProjection x.1‖) * (√ρ * ‖U.starProjection y.1‖) := by
    rw [abs_mul ρ, abs_of_nonneg hρ]
    have h := abs_real_inner_le_norm (U.starProjection x.1) (U.starProjection y.1)
    have e : (√ρ * ‖U.starProjection x.1‖) * (√ρ * ‖U.starProjection y.1‖) =
        ρ * (‖U.starProjection x.1‖ * ‖U.starProjection y.1‖) := by
      linear_combination (‖U.starProjection x.1‖ * ‖U.starProjection y.1‖) * hs
    rw [e]
    exact mul_le_mul_of_nonneg_left h hρ
  have h3 : |x.2.1 * y.2.1| ≤ |x.2.1| * |y.2.1| := (abs_mul _ _).le
  have h4 : |σ * (x.2.2 * y.2.2)| ≤ (√σ * |x.2.2|) * (√σ * |y.2.2|) := by
    rw [abs_mul σ, abs_of_nonneg hσ]
    have e : (√σ * |x.2.2|) * (√σ * |y.2.2|) = σ * (|x.2.2| * |y.2.2|) := by
      linear_combination (|x.2.2| * |y.2.2|) * ht
    rw [e]
    exact mul_le_mul_of_nonneg_left (abs_mul _ _).le hσ
  have hcs := sadStep_aux_cs4 _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4
  have ea : ‖Uᗮ.starProjection x.1‖ ^ 2 + (√ρ * ‖U.starProjection x.1‖) ^ 2 + |x.2.1| ^ 2 +
      (√σ * |x.2.2|) ^ 2 = sadNormSq U ρ σ x := by
    unfold sadNormSq
    rw [mul_pow, mul_pow, hs2, ht2, sq_abs, sq_abs]
  have eb : ‖Uᗮ.starProjection y.1‖ ^ 2 + (√ρ * ‖U.starProjection y.1‖) ^ 2 + |y.2.1| ^ 2 +
      (√σ * |y.2.2|) ^ 2 = sadNormSq U ρ σ y := by
    unfold sadNormSq
    rw [mul_pow, mul_pow, hs2, ht2, sq_abs, sq_abs]
  rw [ea, eb] at hcs
  exact hcs

/-! ### Proof of `SadPairLeSpec` -/

theorem sadPair_le : SadPairLeSpec := by
  intro E _ _ _ U ρ σ g y hρ hσ
  have hs : 0 < √ρ := Real.sqrt_pos.mpr hρ
  have ht : 0 < √σ := Real.sqrt_pos.mpr hσ
  have hsne : √ρ ≠ 0 := hs.ne'
  have htne : √σ ≠ 0 := ht.ne'
  have hs2 : √ρ ^ 2 = ρ := Real.sq_sqrt hρ.le
  have ht2 : √σ ^ 2 = σ := Real.sq_sqrt hσ.le
  have hpair : sadPair g y =
      ⟪Uᗮ.starProjection g.1, Uᗮ.starProjection y.1⟫ + ⟪U.starProjection g.1, U.starProjection y.1⟫ +
        g.2.1 * y.2.1 + g.2.2 * y.2.2 := by
    unfold sadPair
    rw [sadStep_aux_split U g.1 y.1]
  have h1 : |⟪Uᗮ.starProjection g.1, Uᗮ.starProjection y.1⟫| ≤
      ‖Uᗮ.starProjection g.1‖ * ‖Uᗮ.starProjection y.1‖ :=
    abs_real_inner_le_norm _ _
  have h2 : |⟪U.starProjection g.1, U.starProjection y.1⟫| ≤
      (‖U.starProjection g.1‖ / √ρ) * (√ρ * ‖U.starProjection y.1‖) := by
    have h := abs_real_inner_le_norm (U.starProjection g.1) (U.starProjection y.1)
    have e : (‖U.starProjection g.1‖ / √ρ) * (√ρ * ‖U.starProjection y.1‖) =
        ‖U.starProjection g.1‖ * ‖U.starProjection y.1‖ := by
      field_simp
    rw [e]
    exact h
  have h3 : |g.2.1 * y.2.1| ≤ |g.2.1| * |y.2.1| := (abs_mul _ _).le
  have h4 : |g.2.2 * y.2.2| ≤ (|g.2.2| / √σ) * (√σ * |y.2.2|) := by
    have e : (|g.2.2| / √σ) * (√σ * |y.2.2|) = |g.2.2| * |y.2.2| := by
      field_simp
    rw [e]
    exact (abs_mul _ _).le
  have hcs := sadStep_aux_cs4 _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4
  have ea : ‖Uᗮ.starProjection g.1‖ ^ 2 + (‖U.starProjection g.1‖ / √ρ) ^ 2 + |g.2.1| ^ 2 +
      (|g.2.2| / √σ) ^ 2 = sadDualSq U ρ σ g := by
    unfold sadDualSq
    rw [div_pow, div_pow, hs2, ht2, sq_abs, sq_abs]
  have eb : ‖Uᗮ.starProjection y.1‖ ^ 2 + (√ρ * ‖U.starProjection y.1‖) ^ 2 + |y.2.1| ^ 2 +
      (√σ * |y.2.2|) ^ 2 = sadNormSq U ρ σ y := by
    unfold sadNormSq
    rw [mul_pow, mul_pow, hs2, ht2, sq_abs, sq_abs]
  rw [ea, eb] at hcs
  rw [hpair]
  exact hcs

/-! ### Proof of `SadNormTriSpec` -/

theorem sadNorm_tri : SadNormTriSpec := by
  intro E _ _ _ U ρ σ x y hρ hσ
  have hexp := sadStep_aux_normSq_add U ρ σ x y
  have hB := sadStep_aux_B_le U hρ hσ x y
  have hB' : sadStep_aux_B U ρ σ x y ≤ √(sadNormSq U ρ σ x) * √(sadNormSq U ρ σ y) :=
    le_trans (le_abs_self _) hB
  have hNx := sadStep_aux_normSq_nonneg U hρ hσ x
  have hNy := sadStep_aux_normSq_nonneg U hρ hσ y
  have hsx : √(sadNormSq U ρ σ x) ^ 2 = sadNormSq U ρ σ x := Real.sq_sqrt hNx
  have hsy : √(sadNormSq U ρ σ y) ^ 2 = sadNormSq U ρ σ y := Real.sq_sqrt hNy
  have key : sadNormSq U ρ σ (x + y) ≤
      (√(sadNormSq U ρ σ x) + √(sadNormSq U ρ σ y)) ^ 2 := by
    rw [hexp]
    nlinarith
  calc √(sadNormSq U ρ σ (x + y))
      ≤ √((√(sadNormSq U ρ σ x) + √(sadNormSq U ρ σ y)) ^ 2) := Real.sqrt_le_sqrt key
    _ = √(sadNormSq U ρ σ x) + √(sadNormSq U ρ σ y) := Real.sqrt_sq (by positivity)

/-! ### Proof of `SadStepSpec` -/

/-- The square of `max 0 p - s` is at most the square of `p - s`, for `s ≥ 0`. -/
theorem sadStep_aux_max_sq (p s : ℝ) (hs : 0 ≤ s) : (max 0 p - s) ^ 2 ≤ (p - s) ^ 2 := by
  rcases le_total 0 p with h | h
  · exact le_of_eq (by rw [max_eq_right h])
  · rw [max_eq_left h]
    nlinarith [mul_nonneg (neg_nonneg.mpr h) hs, sq_nonneg p]

/-- The exact expansion of the metric at the pre-projection point `x - η 𝓜⁻¹ g`. -/
theorem sadStep_aux_pre_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] (η : ℝ) {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    (x g xs : E × ℝ × ℝ) :
    sadNormSq U ρ σ (sadPre U ρ σ η x g - xs) =
      sadNormSq U ρ σ (x - xs) - 2 * η * sadPair g (x - xs) + η ^ 2 * sadDualSq U ρ σ g := by
  have hQ : Uᗮ.starProjection ((sadPre U ρ σ η x g - xs).1) =
      Uᗮ.starProjection (x.1 - xs.1) - η • Uᗮ.starProjection g.1 := by
    simp only [sadPre, Prod.fst_sub, map_sub, map_add, map_smul, sadStep_aux_VV, sadStep_aux_VU,
      smul_zero, add_zero]
    abel
  have hP : U.starProjection ((sadPre U ρ σ η x g - xs).1) =
      U.starProjection (x.1 - xs.1) - (η * ρ⁻¹) • U.starProjection g.1 := by
    simp only [sadPre, Prod.fst_sub, map_sub, map_add, map_smul, sadStep_aux_UU, sadStep_aux_UV,
      zero_add, smul_smul]
    abel
  have hsplit := sadStep_aux_split U g.1 (x.1 - xs.1)
  have hρi : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ.ne'
  have hσi : σ * σ⁻¹ = 1 := mul_inv_cancel₀ hσ.ne'
  unfold sadNormSq sadDualSq
  rw [hQ, hP, sadStep_aux_sub_smul_sq, sadStep_aux_sub_smul_sq]
  unfold sadPair
  simp only [sadPre, Prod.fst_sub, Prod.snd_sub]
  rw [hsplit]
  linear_combination
    (η ^ 2 * ‖U.starProjection g.1‖ ^ 2 * ρ⁻¹ -
      2 * η * ⟪U.starProjection g.1, U.starProjection (x.1 - xs.1)⟫) * hρi +
    (-2 * η * g.2.2 * (x.2.2 - xs.2.2) + η ^ 2 * g.2.2 ^ 2 * σ⁻¹) * hσi

/-- The step moves the `(p, z)` block by a Fejér projection and the `q` block by the positive part. -/
theorem sadStep_aux_norm_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] {ρ σ : ℝ} (hσ : 0 ≤ σ) (proj : E × ℝ → E × ℝ)
    (C : Set (E × ℝ)) (pre xs : E × ℝ × ℝ)
    (hfej : ∀ c ∈ C, sadBlockSq U ρ (proj (pre.1, pre.2.1) - c) ≤ sadBlockSq U ρ ((pre.1, pre.2.1) - c))
    (hc : (xs.1, xs.2.1) ∈ C) (hq : xs.2.2 ∈ Set.Icc (0 : ℝ) 2) :
    sadNormSq U ρ σ (((proj (pre.1, pre.2.1)).1, (proj (pre.1, pre.2.1)).2, max 0 pre.2.2) - xs) ≤
      sadNormSq U ρ σ (pre - xs) := by
  have hblk := hfej (xs.1, xs.2.1) hc
  have hq' := sadStep_aux_max_sq pre.2.2 xs.2.2 hq.1
  have hN1 : sadNormSq U ρ σ (((proj (pre.1, pre.2.1)).1, (proj (pre.1, pre.2.1)).2, max 0 pre.2.2) - xs) =
      sadBlockSq U ρ (proj (pre.1, pre.2.1) - (xs.1, xs.2.1)) + σ * (max 0 pre.2.2 - xs.2.2) ^ 2 := by
    simp only [sadNormSq, sadBlockSq, Prod.fst_sub, Prod.snd_sub]
  have hN2 : sadNormSq U ρ σ (pre - xs) =
      sadBlockSq U ρ ((pre.1, pre.2.1) - (xs.1, xs.2.1)) + σ * (pre.2.2 - xs.2.2) ^ 2 := by
    simp only [sadNormSq, sadBlockSq, Prod.fst_sub, Prod.snd_sub]
  rw [hN1, hN2]
  have := mul_le_mul_of_nonneg_left hq' hσ
  linarith

theorem sadStep_spec : SadStepSpec := by
  intro E _ _ _ U K proj ρ σ η lam x g xs hρ hσ _hη _hmem hfej _hq
  have hii : ∀ xs' : E × ℝ × ℝ, (xs'.1, xs'.2.1) ∈ perspCone K lam → xs'.2.2 ∈ Set.Icc (0 : ℝ) 2 →
      sadNormSq U ρ σ (sadStep U proj ρ σ η x g - xs') ≤
        sadNormSq U ρ σ (x - xs') - 2 * η * sadPair g (x - xs') + η ^ 2 * sadDualSq U ρ σ g := by
    intro xs' hxs' hq'
    refine le_trans (sadStep_aux_norm_step U hσ.le proj (perspCone K lam) (sadPre U ρ σ η x g) xs'
      (fun c hc => hfej _ c hc) hxs' hq') ?_
    exact le_of_eq (sadStep_aux_pre_identity U η hρ hσ x g xs')
  refine ⟨fun hz => ?_, fun hxs hq' => hii xs hxs hq', fun hx hq' => ?_⟩
  · have h : (sadPre U ρ σ η x g).2.1 ≤ (proj ((sadPre U ρ σ η x g).1, (sadPre U ρ σ η x g).2.1)).2 :=
      hz ((sadPre U ρ σ η x g).1, (sadPre U ρ σ η x g).2.1)
    have e : (sadPre U ρ σ η x g).2.1 = x.2.1 - η * g.2.1 := rfl
    have e2 : (sadStep U proj ρ σ η x g).2.1 =
        (proj ((sadPre U ρ σ η x g).1, (sadPre U ρ σ η x g).2.1)).2 := rfl
    rw [e2]
    linarith
  · have h := hii x hx hq'
    have h0 : sadNormSq U ρ σ (x - x) = 0 := by simp [sadNormSq]
    have hp0 : sadPair g (x - x) = 0 := by simp [sadPair]
    rw [h0, hp0] at h
    linarith

end BcoDim.Lib
