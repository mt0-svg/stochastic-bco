/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.Saddle.SpecProjLip
public import BcoDim.Lib.StochApprox.Saddle.Step

/-!
# The exact projection on the cone is nonexpansive and continuous: proofs

`sadProj_lip` (`SadProjLipSpec`): with `x = sadProj y` and `x' = sadProj y'`, the variational inequality of the
nearest point at `y` (tested at `x'`) and at `y'` (tested at `x`), summed with the bilinear form of the block metric,
gives `W(x - x') ≤ B(y - y', x - x')`, and `2 B(u, v) ≤ W u + W v` then gives `W(x - x') ≤ W(y - y')`.

`sadProj_continuous` (`SadProjContSpec`): the block metric is squeezed between `min(1, ρ)` and `max(1, ρ)` times
the squared norm, so the projection is Lipschitz for the norm, hence continuous.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-! ### Bilinear algebra of the block metric -/

/-- The bilinear form of the block metric is symmetric. -/
theorem sadProjLip_aux_bil_comm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] (ρ : ℝ) (a b : E × ℝ) :
    sadStep_aux_bil U ρ a b = sadStep_aux_bil U ρ b a := by
  unfold sadStep_aux_bil
  rw [real_inner_comm (Uᗮ.starProjection a.1) (Uᗮ.starProjection b.1),
    real_inner_comm (U.starProjection a.1) (U.starProjection b.1)]
  ring

/-- The bilinear form of the block metric is additive in its first argument. -/
theorem sadProjLip_aux_bil_add_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] (ρ : ℝ) (a b c : E × ℝ) :
    sadStep_aux_bil U ρ (a + b) c = sadStep_aux_bil U ρ a c + sadStep_aux_bil U ρ b c := by
  simp only [sadStep_aux_bil, Prod.fst_add, Prod.snd_add, map_add, inner_add_left]
  ring

/-- The bilinear form of the block metric changes sign with its first argument. -/
theorem sadProjLip_aux_bil_neg_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] (ρ : ℝ) (a c : E × ℝ) :
    sadStep_aux_bil U ρ (-a) c = -sadStep_aux_bil U ρ a c := by
  simp only [sadStep_aux_bil, Prod.fst_neg, Prod.snd_neg, map_neg, inner_neg_left]
  ring

/-- The bilinear form of the block metric changes sign with its second argument. -/
theorem sadProjLip_aux_bil_neg_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] (ρ : ℝ) (a c : E × ℝ) :
    sadStep_aux_bil U ρ a (-c) = -sadStep_aux_bil U ρ a c := by
  simp only [sadStep_aux_bil, Prod.fst_neg, Prod.snd_neg, map_neg, inner_neg_right]
  ring

/-- The bilinear form of the block metric on the diagonal is the block metric. -/
theorem sadProjLip_aux_bil_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] (ρ : ℝ) (u : E × ℝ) :
    sadStep_aux_bil U ρ u u = sadBlockSq U ρ u := by
  simp only [sadStep_aux_bil, sadBlockSq, real_inner_self_eq_norm_sq]
  ring

/-! ### The variational inequality of a nearest point -/

/-- The nearest point `x` of a convex set `C` to `y` satisfies `0 ≤ B(x - y, c - x)` for every `c ∈ C`. -/
theorem sadProjLip_aux_var {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] {ρ : ℝ} (hρ : 0 ≤ ρ) {C : Set (E × ℝ)}
    (hC : Convex ℝ C) (y x c : E × ℝ) (hx : x ∈ C) (hc : c ∈ C)
    (hmin : ∀ c' ∈ C, sadBlockSq U ρ (x - y) ≤ sadBlockSq U ρ (c' - y)) :
    0 ≤ sadStep_aux_bil U ρ (x - y) (c - x) := by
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

/-- The nearest point of the cone is a minimiser of the block distance to `y` over the cone. -/
theorem sadProjLip_aux_proj_spec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Submodule ℝ E) [U.HasOrthogonalProjection] {K : Set E} {ρ lam : ℝ}
    (hK : IsClosed K) (h0 : (0 : E) ∈ K) (hρ : 0 < ρ) (hlam : 0 < lam) (y : E × ℝ) :
    sadProj U K ρ lam y ∈ perspCone K lam ∧
      ∀ c ∈ perspCone K lam, sadBlockSq U ρ (sadProj U K ρ lam y - y) ≤ sadBlockSq U ρ (c - y) :=
  Classical.epsilon_spec (sadStep_aux_exists U hK h0 hρ hlam y)

/-! ### Nonexpansiveness from the two variational inequalities -/

/-- Two nearest points `x = Π y` and `x' = Π y'` with the two variational inequalities satisfy
`W(x - x') ≤ W(y - y')`. -/
theorem sadProjLip_aux_nonexp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] {ρ : ℝ} (hρ : 0 ≤ ρ) (x x' y y' : E × ℝ)
    (h1 : 0 ≤ sadStep_aux_bil U ρ (x - y) (x' - x))
    (h2 : 0 ≤ sadStep_aux_bil U ρ (x' - y') (x - x')) :
    sadBlockSq U ρ (x - x') ≤ sadBlockSq U ρ (y - y') := by
  -- the expansion of `W(x - x')` along `x - x' = (x - y) + (y - y') + (y' - x')`
  have e : (x - y) + (y - y') + (y' - x') = x - x' := by abel
  have hA : sadBlockSq U ρ (x - x') = sadStep_aux_bil U ρ (x - y) (x - x') +
      sadStep_aux_bil U ρ (y - y') (x - x') + sadStep_aux_bil U ρ (y' - x') (x - x') := by
    rw [← sadProjLip_aux_bil_self, ← sadProjLip_aux_bil_add_left, ← sadProjLip_aux_bil_add_left, e]
  -- the two outer terms are signed by the hypotheses
  have e2 : x' - x = -(x - x') := (neg_sub x x').symm
  have e3 : y' - x' = -(x' - y') := (neg_sub x' y').symm
  have hB : sadStep_aux_bil U ρ (x - y) (x' - x) = -sadStep_aux_bil U ρ (x - y) (x - x') := by
    rw [e2, sadProjLip_aux_bil_neg_right]
  have hC : sadStep_aux_bil U ρ (y' - x') (x - x') = -sadStep_aux_bil U ρ (x' - y') (x - x') := by
    rw [e3, sadProjLip_aux_bil_neg_left]
  -- `W(x - x') ≤ B(y - y', x - x')`
  have hup : sadBlockSq U ρ (x - x') ≤ sadStep_aux_bil U ρ (y - y') (x - x') := by
    linarith
  -- `2 B(v, u) ≤ W v + W u` from `0 ≤ W(v - u)`
  have hD : 2 * sadStep_aux_bil U ρ (y - y') (x - x') ≤
      sadBlockSq U ρ (y - y') + sadBlockSq U ρ (x - x') := by
    have h := sadStep_aux_block_smul U ρ (y - y') (x - x') (-1)
    have hnn := sadStep_aux_block_nonneg U hρ (y - y' + (-1 : ℝ) • (x - x'))
    rw [h] at hnn
    norm_num at hnn
    linarith
  linarith

/-! ### Two-sided bounds of the block metric by the norm -/

/-- The block metric is bounded above by `max(1, ρ)` times the squared norm of its `(p, z)` components. -/
theorem sadProjLip_aux_upper {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] {ρ : ℝ} (v : E × ℝ) :
    sadBlockSq U ρ v ≤ max 1 ρ * (‖v.1‖ ^ 2 + v.2 ^ 2) := by
  have hsplit := Submodule.norm_sq_eq_add_norm_sq_starProjection v.1 U
  have hmax1 : (1 : ℝ) ≤ max 1 ρ := le_max_left 1 ρ
  have hmaxρ : ρ ≤ max 1 ρ := le_max_right 1 ρ
  have h1 : ‖Uᗮ.starProjection v.1‖ ^ 2 ≤ max 1 ρ * ‖Uᗮ.starProjection v.1‖ ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) hmax1
  have h2 : ρ * ‖U.starProjection v.1‖ ^ 2 ≤ max 1 ρ * ‖U.starProjection v.1‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hmaxρ (sq_nonneg _)
  have h3 : v.2 ^ 2 ≤ max 1 ρ * v.2 ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hmax1
  have h4 : max 1 ρ * (‖v.1‖ ^ 2 + v.2 ^ 2) =
      max 1 ρ * ‖U.starProjection v.1‖ ^ 2 + max 1 ρ * ‖Uᗮ.starProjection v.1‖ ^ 2 + max 1 ρ * v.2 ^ 2 := by
    rw [hsplit]
    ring
  unfold sadBlockSq
  linarith

/-- The squared norm of the `(p, z)` components is at most twice the squared norm of the pair. -/
theorem sadProjLip_aux_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : E × ℝ) :
    ‖v.1‖ ^ 2 + v.2 ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
  have ha : ‖v.1‖ ≤ ‖v‖ := by
    rw [Prod.norm_def v]
    exact le_max_left _ _
  have hb : ‖v.2‖ ≤ ‖v‖ := by
    rw [Prod.norm_def v]
    exact le_max_right _ _
  have hb2 : ‖v.2‖ ^ 2 = v.2 ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]
  have ha0 : 0 ≤ ‖v.1‖ := norm_nonneg _
  have hb0 : 0 ≤ ‖v.2‖ := norm_nonneg _
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg _
  nlinarith [mul_le_mul ha ha ha0 hv0, mul_le_mul hb hb hb0 hv0]

/-! ### Proof of `SadProjLipSpec` -/

theorem sadProj_lip : SadProjLipSpec := by
  intro E _ _ _ U K ρ lam hK hconv h0 hρ hlam y y'
  have hC : Convex ℝ (perspCone K lam) := perspCone_convex E K lam hconv hlam
  have hx := sadProjLip_aux_proj_spec U hK h0 hρ hlam y
  have hx' := sadProjLip_aux_proj_spec U hK h0 hρ hlam y'
  have h1 := sadProjLip_aux_var U hρ.le hC y _ _ hx.1 hx'.1 hx.2
  have h2 := sadProjLip_aux_var U hρ.le hC y' _ _ hx'.1 hx.1 hx'.2
  exact sadProjLip_aux_nonexp U hρ.le _ _ y y' h1 h2

/-! ### Proof of `SadProjContSpec` -/

theorem sadProj_continuous : SadProjContSpec := by
  intro E _ _ _ U K ρ lam hK hconv h0 hρ hlam
  have hm : 0 < min 1 ρ := lt_min one_pos hρ
  have hmax0 : (0 : ℝ) ≤ max 1 ρ := le_trans zero_le_one (le_max_left 1 ρ)
  have hL0 : 0 ≤ 2 * max 1 ρ / min 1 ρ := div_nonneg (mul_nonneg (by norm_num) hmax0) hm.le
  have hc2 : Real.sqrt (2 * max 1 ρ / min 1 ρ) ^ 2 = 2 * max 1 ρ / min 1 ρ := Real.sq_sqrt hL0
  have hsqnorm : ∀ y y' : E × ℝ,
      ‖sadProj U K ρ lam y - sadProj U K ρ lam y'‖ ^ 2 ≤
        2 * max 1 ρ / min 1 ρ * ‖y - y'‖ ^ 2 := by
    intro y y'
    have h1 := sadProj_lip E U K ρ lam hK hconv h0 hρ hlam y y'
    have h2 := sadStep_aux_lower U hρ (sadProj U K ρ lam y - sadProj U K ρ lam y')
    have h3 := sadProjLip_aux_upper U (ρ := ρ) (y - y')
    have h4 := sadProjLip_aux_sq_le (y - y')
    have h5 := mul_le_mul_of_nonneg_left h4 hmax0
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    linarith
  have hLip : ∀ y y' : E × ℝ,
      ‖sadProj U K ρ lam y - sadProj U K ρ lam y'‖ ≤
        Real.sqrt (2 * max 1 ρ / min 1 ρ) * ‖y - y'‖ := by
    intro y y'
    have hs := hsqnorm y y'
    have hcb : (Real.sqrt (2 * max 1 ρ / min 1 ρ) * ‖y - y'‖) ^ 2 =
        2 * max 1 ρ / min 1 ρ * ‖y - y'‖ ^ 2 := by
      rw [mul_pow, hc2]
    have hb0 : 0 ≤ Real.sqrt (2 * max 1 ρ / min 1 ρ) * ‖y - y'‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    nlinarith [norm_nonneg (sadProj U K ρ lam y - sadProj U K ρ lam y')]
  have hW : LipschitzWith (Real.sqrt (2 * max 1 ρ / min 1 ρ)).toNNReal (sadProj U K ρ lam) :=
    LipschitzWith.of_dist_le' fun a b => by
      rw [dist_eq_norm, dist_eq_norm]
      exact hLip a b
  exact hW.continuous

end BcoDim.Lib
