/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.WidthC
public import BcoDim.Width.SVD
public import BcoDim.Anchor.Learner.FocusY
public import Mathlib.Analysis.InnerProductSpace.Trace

@[expose] public section

/-!
# Lemma C.7 of the paper on the objects of the run

`widthC_cloud`: for a convex Lipschitz loss `φ`, a cloud `s_t` (factor `A_t`, inverse `S_t`), a frame state `s_T`,
a closed convex nonempty `K` with `‖y‖ ≤ R` on `K` and `φ(μ_T + A_T y) ≤ ℓ` for `y ∈ K`, with `C = (S_t A_T)ᵀ`,
`U = E[h(Z)(Z Zᵀ - I)]` and `σ = E[h(Z) Z]` for the support function `h` of `K` (`cloudM` and `cloudGrad` of `h` at
`frameState`), and every `N ≥ 1`:

`tr(C M_t Cᵀ U) ≤ 2 N² ‖C‖ (ℓ - F_t + tr M_t + ⟨ḡ_t, μ_t - (μ_T + A_T σ)⟩ + 2^{-N}((‖C‖ L ‖A_t‖)² + R²)/2)`.

From `widthC_one` in the singular vectors of `C` (`SVD.exists_svd`) and the traces in an orthonormal basis.
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace NNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Width

open BcoDim.Anchor
open BcoDim.Width.Chaos (sM sV widthC_one)

/-- The frame state: centre `0`, factor `I`. Its `cloudM` is the Stein matrix `E[G(Z)(Z Zᵀ - I)]`, its `cloudGrad`
the Stein vector `E[G(Z) Z]`. -/
noncomputable def frameState (d : ℕ) : LGState d :=
  ⟨0, ContinuousLinearMap.id ℝ (Euc d), ContinuousLinearMap.id ℝ (Euc d), 0⟩

variable {n : ℕ}

theorem frameState_play {d : ℕ} (w : Euc d) : (frameState d).play w = w := by
  simp [frameState, LGState.play]

theorem frameState_S {d : ℕ} : (frameState d).S = ContinuousLinearMap.id ℝ (Euc d) := rfl

/-- The trace in any orthonormal basis. -/
theorem trL_eq_sum (M : L (n + 1)) (b : OrthonormalBasis (Fin (n + 1)) ℝ (Euc (n + 1))) :
    trL M = ∑ i, ⟪b i, M (b i)⟫ := by
  have h1 := LinearMap.trace_eq_sum_inner (M : Euc (n + 1) →ₗ[ℝ] Euc (n + 1))
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)
  have h2 := LinearMap.trace_eq_sum_inner (M : Euc (n + 1) →ₗ[ℝ] Euc (n + 1)) b
  rw [h1] at h2
  simpa only [trL, EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe] using h2

theorem inner_cloudM_sM {K : ℝ≥0} {φ : Euc (n + 1) → ℝ} (hφ : LipschitzWith K φ) (s : LGState (n + 1))
    (u v : Euc (n + 1)) : ⟪u, cloudM φ s v⟫ = sM (fun z => φ (s.play z)) u v := by
  have hI := integrable_cloudM_integrand hφ s
  rw [cloudM, ContinuousLinearMap.integral_apply hI, ← integral_inner (hI.apply_continuousLinearMap v), sM]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  simp only [smul_apply, real_inner_smul_right, sub_apply,
    InnerProductSpace.rankOne_apply, ContinuousLinearMap.id_apply, inner_sub_right]
  rw [real_inner_comm h u]
  ring

theorem sM_comm (G : Euc (n + 1) → ℝ) (u v : Euc (n + 1)) : sM G u v = sM G v u := by
  unfold sM
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [real_inner_comm u v]
  ring

theorem inner_cloudGrad_sV {K : ℝ≥0} {φ : Euc (n + 1) → ℝ} (hφ : LipschitzWith K φ) (s : LGState (n + 1))
    (v : Euc (n + 1)) : ⟪cloudGrad φ s, v⟫ = sV (fun z => φ (s.play z)) (s.S v) :=
  inner_cloudGrad hφ s v

/-- The trace of `C M Cᵀ U` in the singular vectors of `C`. -/
theorem trL_svd (C M U : L (n + 1)) (q p : OrthonormalBasis (Fin (n + 1)) ℝ (Euc (n + 1)))
    (s : Fin (n + 1) → ℝ) (hCp : ∀ i, ContinuousLinearMap.adjoint C (p i) = s i • q i)
    (hU : ∀ u v, ⟪u, U v⟫ = ⟪v, U u⟫) :
    trL (C ∘L M ∘L ContinuousLinearMap.adjoint C ∘L U) =
      ∑ m, ∑ j, s m * s j * ⟪q m, M (q j)⟫ * ⟪p m, U (p j)⟫ := by
  rw [trL_eq_sum _ p]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e : ContinuousLinearMap.adjoint C (U (p m)) = ∑ j, ⟪p j, U (p m)⟫ • (s j • q j) := by
    conv_lhs => rw [← p.sum_repr' (U (p m))]
    rw [map_sum]
    simp only [map_smul, hCp]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left, hCp, e, real_inner_smul_left, map_sum, inner_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, real_inner_smul_right, real_inner_smul_right, hU (p j) (p m)]
  ring

/-- **Lemma C.7 of the paper for one cloud, on the objects of the run.** -/
theorem widthC_cloud {φ : Euc (n + 1) → ℝ} {Lφ : ℝ≥0} (hφl : LipschitzWith Lφ φ)
    (hφc : ConvexOn ℝ Set.univ φ) (st sT : LGState (n + 1)) (hAS : ∀ x, st.A (st.S x) = x)
    (hSA : ∀ x, st.S (st.A x) = x) {K : Set (Euc (n + 1))} (hKne : K.Nonempty) (hKc : Convex ℝ K)
    (hKcl : IsClosed K) {R : ℝ≥0} (hKR : ∀ y ∈ K, ‖y‖ ≤ R) (ℓ : ℝ)
    (hlev : ∀ y ∈ K, φ (sT.mu + sT.A y) ≤ ℓ) {N : ℕ} (hN : 1 ≤ N) :
    trL (ContinuousLinearMap.adjoint (st.S ∘L sT.A) ∘L cloudM φ st ∘L (st.S ∘L sT.A) ∘L
        cloudM (supportFn K) (frameState (n + 1))) ≤
      2 * (N : ℝ) ^ 2 * ‖st.S ∘L sT.A‖ * (ℓ - cloudMean φ st + trL (cloudM φ st) +
        ⟪cloudGrad φ st, st.mu - (sT.mu + sT.A (cloudGrad (supportFn K) (frameState (n + 1))))⟫ +
        (1 / 2) ^ N * (((‖st.S ∘L sT.A‖ * (Lφ * ‖st.A‖)) ^ 2 + R ^ 2) / 2)) := by
  set C : L (n + 1) := ContinuousLinearMap.adjoint (st.S ∘L sT.A) with hCd
  have hCt : ContinuousLinearMap.adjoint C = st.S ∘L sT.A := by
    rw [hCd, ContinuousLinearMap.adjoint_adjoint]
  have hCn : ‖ContinuousLinearMap.adjoint C‖ = ‖C‖ := LinearIsometryEquiv.norm_map _ _
  set F : Euc (n + 1) → ℝ := fun z => φ (st.play z) with hF
  set h := supportFn K with hh
  set σ := cloudGrad h (frameState (n + 1)) with hσ
  set a := st.S (sT.mu - st.mu) with ha
  -- the loss in the coordinates of the cloud
  have hFl : LipschitzWith (Lφ * ‖st.A‖₊) F := by
    have hA : LipschitzWith ‖st.A‖₊ (fun z : Euc (n + 1) => st.mu + st.A z) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, coe_nnNorm]
        exact st.A.le_opNorm _
    exact hφl.comp hA
  have hFc : ConvexOn ℝ Set.univ F := by
    have h1 := (hφc.translate_right st.mu).comp_linearMap (st.A : Euc (n + 1) →ₗ[ℝ] Euc (n + 1))
    simp only [Set.preimage_univ] at h1
    exact h1
  have hhl : LipschitzWith R h := Chaos.lipschitz_supportFn hKne hKR
  have hlev' : ∀ y ∈ K, F (a + ContinuousLinearMap.adjoint C y) ≤ ℓ := by
    intro y hy
    have e : st.play (a + ContinuousLinearMap.adjoint C y) = sT.mu + sT.A y := by
      rw [hCt, LGState.play, ha, ContinuousLinearMap.comp_apply, ← map_add, hAS]
      abel
    simp only [hF, e]
    exact hlev y hy
  obtain ⟨q, p, s, hs0, hs1, -, hCp⟩ := SVD.exists_svd finrank_euclideanSpace_fin C
  have key := widthC_one hFl hFc C a ℓ hKne hKc hKcl hKR hlev' q p s hs0 hs1 hCp hN
  -- the Stein forms as the objects of the run
  have hMF : ∀ u v, sM F u v = ⟪u, cloudM φ st v⟫ := fun u v => (inner_cloudM_sM hφl st u v).symm
  have hU : ∀ u v, sM h u v = ⟪u, cloudM h (frameState (n + 1)) v⟫ := fun u v => by
    rw [inner_cloudM_sM hhl]
    simp only [frameState_play]
  have hVF : ∀ u, sV F u = ⟪ContinuousLinearMap.adjoint st.A (cloudGrad φ st), u⟫ := fun u => by
    rw [ContinuousLinearMap.adjoint_inner_left, inner_cloudGrad_sV hφl, hSA]
  have hVH : ∀ u, sV h u = ⟪σ, u⟫ := fun u => by
    rw [hσ, inner_cloudGrad_sV hhl, frameState_S, ContinuousLinearMap.id_apply]
    simp only [frameState_play]
  set g' := ContinuousLinearMap.adjoint st.A (cloudGrad φ st) with hg'
  have e1 : ∑ i, ⟪q i, a⟫ * sV F (q i) = ⟪cloudGrad φ st, sT.mu - st.mu⟫ := by
    simp only [hVF]
    calc ∑ i, ⟪q i, a⟫ * ⟪g', q i⟫ = ⟪g', a⟫ := by
          rw [← q.sum_inner_mul_inner g' a]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = ⟪cloudGrad φ st, sT.mu - st.mu⟫ := by
          rw [hg', ContinuousLinearMap.adjoint_inner_left, ha, hAS]
  have e2 : ∑ j, s j * sV F (q j) * sV h (p j) = ⟪cloudGrad φ st, sT.A σ⟫ := by
    simp only [hVF, hVH]
    have hσe : ContinuousLinearMap.adjoint C σ = ∑ j, ⟪p j, σ⟫ • (s j • q j) := by
      conv_lhs => rw [← p.sum_repr' σ]
      rw [map_sum]
      simp only [map_smul, hCp]
    calc ∑ j, s j * ⟪g', q j⟫ * ⟪σ, p j⟫ = ⟪g', ContinuousLinearMap.adjoint C σ⟫ := by
          rw [hσe, inner_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm (p j) σ]
          ring
      _ = ⟪cloudGrad φ st, sT.A σ⟫ := by
          rw [hg', ContinuousLinearMap.adjoint_inner_left, hCt, ContinuousLinearMap.comp_apply, hAS]
  have e3 : ∑ i, sM F (q i) (q i) = trL (cloudM φ st) := by
    rw [trL_eq_sum _ q]
    exact Finset.sum_congr rfl fun i _ => hMF _ _
  have e4 : trL (C ∘L cloudM φ st ∘L ContinuousLinearMap.adjoint C ∘L cloudM h (frameState (n + 1))) =
      ∑ m, ∑ j, s m * s j * sM F (q m) (q j) * sM h (p m) (p j) := by
    rw [trL_svd C _ _ q p s hCp (fun u v => by rw [← hU, ← hU, sM_comm])]
    simp only [hMF, hU]
  have e5 : ∫ x, F x ∂(stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))) = cloudMean φ st := rfl
  have e6 : ⟪cloudGrad φ st, st.mu - (sT.mu + sT.A σ)⟫ =
      -⟪cloudGrad φ st, sT.mu - st.mu⟫ - ⟪cloudGrad φ st, sT.A σ⟫ := by
    rw [inner_sub_right, inner_add_right, inner_sub_right]
    ring
  rw [← hCt, e4, hCn]
  refine key.trans (le_of_eq ?_)
  rw [Finset.sum_sub_distrib, e1, e2, e3, e5, e6]
  push_cast
  ring

end BcoDim.Width
