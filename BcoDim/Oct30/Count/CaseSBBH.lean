/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.CaseSFrame
public import BcoDim.Oct30.Count.PosSqrt

@[expose] public section

/-!
# Lemma 7.7 of the paper, Case S: Lemma 7.6 on the events of the two frames

Lemma 7.6 of the paper, its deterministic part at one parameter `θ` and one direction
`g` of the top octave, for the sub-leader of an inner octave.

* The metric `M' = I/(4D²) + AᵀA/(4a²) + α'² g'g'ᵀ + 4 α² g̃g̃ᵀ` as an operator (`hMetric`), its inverse square root
  `R⁻¹ = M'^{-1/2}` (`hRinv`), the setting `BBHyp` for every convex `5/2`-Lipschitz `e₂`
  (`hRinv_bbHyp`), and `R⁻¹ q` jointly measurable in `(A, g', g̃, q)`.
* The data of Case S: `A = R L⋆ B_g` (`sA`), `g̃ = b_g g⋆` (`sGt`), `κ₃ = D^{3/8}` (`topKappa3`); `Ψ = bbPsi` for these
  (`sPsi_eq_bbPsi'`), the setting `BBHyp` for them (`sBBHyp`), and `A`, `g̃` measurable in `(θ, g)`.
* Item (d) at the comparator `v` of the inner octaves (`sBB_neg`): if `v` leads `g'` by more than `τ₁'`, the black box
  loss is negative at a point of the unit ball; the level `λ'` only has to exceed `f(x°) + 16.4 κ₂ G` and
  `f(x°) + 2 h₁ + 29 s κ₂ G`.
-/

open MeasureTheory Real
open scoped RealInnerProductSpace

namespace BcoDim.Oct30.Count

open Anchor

/-! ### The metric of Lemma 7.6 of the paper -/

section Metric

variable {d : ℕ}

/-- The metric `M' = I/(4D²) + AᵀA/(4a²) + α'² g'g'ᵀ + 4 α² g̃g̃ᵀ`, `a = 2.1`, `α' = 320 κ₃`, `α = 320 κ₂`. -/
noncomputable def hMetric (Dd κ₂ κ₃ : ℝ) (A : L d) (g' gt : Euc d) : L d :=
  (1 / (4 * Dd ^ 2)) • ContinuousLinearMap.id ℝ (Euc d) +
    (1 / (4 * 2.1 ^ 2) : ℝ) • (ContinuousLinearMap.adjoint A ∘L A) + (320 * κ₃) ^ 2 • rankOne g' +
      (4 * (320 * κ₂) ^ 2) • rankOne gt

lemma hMetric_inner (Dd κ₂ κ₃ : ℝ) (A : L d) (g' gt y z : Euc d) :
    ⟪hMetric Dd κ₂ κ₃ A g' gt y, z⟫ = 1 / (4 * Dd ^ 2) * ⟪y, z⟫ + 1 / (4 * 2.1 ^ 2) * ⟪A y, A z⟫ +
      (320 * κ₃) ^ 2 * (⟪g', y⟫ * ⟪g', z⟫) + 4 * (320 * κ₂) ^ 2 * (⟪gt, y⟫ * ⟪gt, z⟫) := by
  simp only [hMetric, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, inner_add_left, real_inner_smul_left, inner_rankOne,
    ContinuousLinearMap.adjoint_inner_left]

lemma hMetric_symm (Dd κ₂ κ₃ : ℝ) (A : L d) (g' gt x y : Euc d) :
    ⟪hMetric Dd κ₂ κ₃ A g' gt x, y⟫ = ⟪x, hMetric Dd κ₂ κ₃ A g' gt y⟫ := by
  rw [real_inner_comm (hMetric Dd κ₂ κ₃ A g' gt y) x, hMetric_inner, hMetric_inner, real_inner_comm x y,
    real_inner_comm (A x) (A y)]
  ring

lemma hMetric_form (Dd κ₂ κ₃ : ℝ) (A : L d) (g' gt y : Euc d) :
    ⟪hMetric Dd κ₂ κ₃ A g' gt y, y⟫ = bbForm Dd A κ₂ κ₃ g' gt y := by
  rw [hMetric_inner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, bbForm]
  ring

lemma hMetric_pos (Dd κ₂ κ₃ : ℝ) (A : L d) (g' gt y : Euc d) :
    1 / (4 * Dd ^ 2) * ‖y‖ ^ 2 ≤ ⟪hMetric Dd κ₂ κ₃ A g' gt y, y⟫ := by
  rw [hMetric_form, bbForm]
  have h1 : 0 ≤ ‖A y‖ ^ 2 / (4 * 2.1 ^ 2) := by positivity
  have h2 : 0 ≤ (320 * κ₃) ^ 2 * ⟪g', y⟫ ^ 2 := by positivity
  have h3 : 0 ≤ 4 * (320 * κ₂) ^ 2 * ⟪gt, y⟫ ^ 2 := by positivity
  have e : 1 / (4 * Dd ^ 2) * ‖y‖ ^ 2 = ‖y‖ ^ 2 / (4 * Dd ^ 2) := by ring
  linarith

/-- `R⁻¹ = M'^{-1/2}`. -/
noncomputable def hRinv (Dd κ₂ κ₃ : ℝ) (A : L d) (g' gt : Euc d) : L d := opSqrtInv (hMetric Dd κ₂ κ₃ A g' gt)

/-- The setting of Lemma 7.6 of the paper at `R⁻¹ = M'^{-1/2}`, for every convex `5/2`-Lipschitz `e₂`. -/
theorem hRinv_bbHyp {e2 : Euc d → ℝ} {cE Dd κ₂ κ₃ : ℝ} {A : L d} {g' gt : Euc d} (he : ConvexOn ℝ Set.univ e2)
    (hl : ∀ x y, |e2 x - e2 y| ≤ 5 / 2 * ‖x - y‖) (hc : 0 < cE) (hκ₂ : 0 ≤ κ₂) (hκ₃ : 0 < κ₃) (hD : 0 < Dd) :
    BBHyp e2 cE A κ₂ κ₃ Dd g' gt (hRinv Dd κ₂ κ₃ A g' gt) where
  e2_convex := he
  e2_lip := hl
  cE_pos := hc
  κ₂_nonneg := hκ₂
  κ₃_pos := hκ₃
  D_pos := hD
  form q := by
    have hc0 : 0 < 1 / (4 * Dd ^ 2) := by positivity
    rw [norm_sq_eq_opSqrtInv (hMetric_symm Dd κ₂ κ₃ A g' gt) hc0 (hMetric_pos Dd κ₂ κ₃ A g' gt) q, hRinv,
      hMetric_form]

lemma continuous_hMetric (Dd κ₂ κ₃ : ℝ) :
    Continuous fun p : L d × (Euc d × Euc d) => hMetric Dd κ₂ κ₃ p.1 p.2.1 p.2.2 := by
  have hadj : Continuous fun A : L d => ContinuousLinearMap.adjoint A :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Euc d) (F := Euc d)).continuous
  have hc : Continuous fun p : L d × (Euc d × Euc d) => ContinuousLinearMap.adjoint p.1 ∘L p.1 :=
    (hadj.comp continuous_fst).clm_comp continuous_fst
  have hr1 : Continuous fun p : L d × (Euc d × Euc d) => rankOne p.2.1 := continuous_rankOne.comp continuous_snd.fst
  have hr2 : Continuous fun p : L d × (Euc d × Euc d) => rankOne p.2.2 := continuous_rankOne.comp continuous_snd.snd
  have h := (((continuous_const : Continuous fun _ : L d × (Euc d × Euc d) =>
    (1 / (4 * Dd ^ 2)) • ContinuousLinearMap.id ℝ (Euc d)).add (hc.const_smul (1 / (4 * 2.1 ^ 2) : ℝ))).add
      (hr1.const_smul ((320 * κ₃) ^ 2))).add (hr2.const_smul (4 * (320 * κ₂) ^ 2))
  exact h

/-- `((A, g', g̃), q) ↦ R⁻¹ q`, jointly measurable. -/
lemma measurable_hRinv_apply (Dd κ₂ κ₃ : ℝ) :
    Measurable fun p : (L d × (Euc d × Euc d)) × Euc d => hRinv Dd κ₂ κ₃ p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  have h := measurable_opSqrtInv_apply (continuous_hMetric (d := d) Dd κ₂ κ₃).measurable
  exact h

end Metric

/-! ### The data of Case S -/

variable {D : ℕ}

/-- `κ₃ = D^{3/8}`, the band of the inner octaves. -/
noncomputable def topKappa3 (D : ℕ) : ℝ := (D : ℝ) ^ (3 / 8 : ℝ)

lemma topKappa3_pos (hD : 1 ≤ D) : 0 < topKappa3 D := by
  have : (0 : ℝ) < D := by exact_mod_cast hD
  unfold topKappa3
  positivity

/-- `A = R L⋆ B_g`. -/
noncomputable def sA (k : LGConst) (G : ℝ) (θ : TopParam D) (g : Euc D) : L D :=
  (f2Sqrt θ.1.2.2 (sRz k D G)).comp (θ.2.2.2.1.comp (sB G θ g))

lemma sA_apply (k : LGConst) (G : ℝ) (θ : TopParam D) (g y : Euc D) :
    sA k G θ g y = f2Equiv θ.1.2.2 (sRz k D G) (θ.2.2.2.1 (sB G θ g y)) := rfl

/-- `g̃ = b_g g⋆`. -/
noncomputable def sGt (G : ℝ) (θ : TopParam D) (g : Euc D) : Euc D :=
  hingeB (topKappa2 D) G D (sDir θ g) • sDir θ g

/-- `e₂ = ext ε`, the localised loss of Lemma 4.8 of the paper in the coordinates `w`. -/
noncomputable def sE2 (k : LGConst) (G : ℝ) (f : Euc D → ℝ) (θ : TopParam D) : Euc D → ℝ :=
  ext (f2Loss f θ.1.1 (f2Equiv θ.1.2.2 (sRz k D G)))

/-- `w⋆ = R(m⋆ - m₁)`. -/
noncomputable def sWs (k : LGConst) (G : ℝ) (θ : TopParam D) : Euc D :=
  f2Equiv θ.1.2.2 (sRz k D G) (θ.2.2.1 - θ.1.1)

lemma sPsi_eq_bbPsi' (k : LGConst) (G : ℝ) (f : Euc D → ℝ) (θ : TopParam D) (g : Euc D) :
    sPsi k G f θ g = bbPsi (sE2 k G f θ) f2cE (sWs k G θ) (sA k G θ g) (topKappa2 D) G (sGt G θ g) :=
  sPsi_eq_bbPsi

/-- The setting of Lemma 7.6 of the paper for the data of Case S, at every depth `D_d > 0` and direction `g'`. -/
theorem sBBHyp {k : LGConst} {G : ℝ} {f : Euc D → ℝ} (hf : f ∈ LossB D) (hD : 1 ≤ D) (θ : TopParam D)
    (g : Euc D) {Dd : ℝ} (hDd : 0 < Dd) (g' : Euc D) :
    BBHyp (sE2 k G f θ) f2cE (sA k G θ g) (topKappa2 D) (topKappa3 D) Dd g' (sGt G θ g)
      (hRinv Dd (topKappa2 D) (topKappa3 D) (sA k G θ g) g' (sGt G θ g)) := by
  have hε := f2Loss_mem (m1 := θ.1.1) hf (f2Equiv_norm_sq θ.1.2.2 (sRz k D G))
  exact hRinv_bbHyp (LossB.ext_convex hε) (ext_lip hε) f2cE_pos topKappa2_nonneg (topKappa3_pos hD) hDd

lemma measurable_sGt (G : ℝ) : Measurable fun p : TopParam D × Euc D => sGt G p.1 p.2 := by
  have hv : Measurable fun p : TopParam D × Euc D => sDir p.1 p.2 := measurable_sDir
  have hb : Measurable fun p : TopParam D × Euc D => hingeB (topKappa2 D) G D (sDir p.1 p.2) := by
    unfold hingeB
    exact measurable_const.min (measurable_const.div (measurable_const.mul hv.norm))
  exact hb.smul hv

/-- `B_g` as an operator, measurable in `(θ, g)`. -/
lemma measurable_sBop (G : ℝ) : Measurable fun p : TopParam D × Euc D => sB G p.1 p.2 := by
  have hv : Measurable fun p : TopParam D × Euc D => sDir p.1 p.2 := measurable_sDir
  have hu : Measurable fun p : TopParam D × Euc D => unitDir (sDir p.1 p.2) := by
    unfold unitDir
    exact hv.norm.inv.smul hv
  have hb : Measurable fun p : TopParam D × Euc D => hingeB (topKappa2 D) G D (sDir p.1 p.2) := by
    unfold hingeB
    exact measurable_const.min (measurable_const.div (measurable_const.mul hv.norm))
  have hr : Measurable fun p : TopParam D × Euc D => rankOne (unitDir (sDir p.1 p.2)) :=
    continuous_rankOne.measurable.comp hu
  have e : (fun p : TopParam D × Euc D => sB G p.1 p.2) = fun p => ContinuousLinearMap.id ℝ (Euc D) -
      (1 - hingeB (topKappa2 D) G D (sDir p.1 p.2)) • rankOne (unitDir (sDir p.1 p.2)) := rfl
  rw [e]
  exact measurable_const.sub ((measurable_const.sub hb).smul hr)

/-- `A = R L⋆ B_g` as an operator, measurable in `(θ, g)`. -/
lemma measurable_sA (k : LGConst) (G : ℝ) : Measurable fun p : TopParam D × Euc D => sA k G p.1 p.2 := by
  have hcomp : Continuous fun q : L D × L D => q.1.comp q.2 := continuous_fst.clm_comp continuous_snd
  have hR : Measurable fun p : TopParam D × Euc D => f2Sqrt p.1.1.2.2 (sRz k D G) :=
    (measurable_f2Sqrt (sRz k D G)).comp measurable_fst.fst.snd.snd
  have hL : Measurable fun p : TopParam D × Euc D => p.1.2.2.2.1 := measurable_fst.snd.snd.snd.fst
  have h1 : Measurable fun p : TopParam D × Euc D => p.1.2.2.2.1.comp (sB G p.1 p.2) :=
    hcomp.measurable.comp (hL.prodMk (measurable_sBop G))
  have h2 := hcomp.measurable.comp (hR.prodMk h1)
  exact h2

/-! ### Item (d) at the comparator of the inner octaves -/

section Neg

variable {k : LGConst} {C : ℝ} {a : ℕ} {G : ℝ} {f : Euc D → ℝ} {xo : Euc D} {θ : TopParam D} {g : Euc D}

/-- **Lemma 7.6 of the paper** at the comparator `v = cV` of the inner octaves, at depth `D_d ≥ 1.01 D⋆ + C_w`: if
`⟪g', v⟫ > τ₁'`, the loss of the black box is negative at a point of the unit ball. -/
theorem sBB_neg (hf : f ∈ LossB D) (hxo : xo ∈ Metric.closedBall (0 : Euc D) 1)
    (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) (H : FaLeaderHyp k C a G f xo θ) (hG : 0 < G)
    (hκ : 1 ≤ topKappa D) (hk : k.Valid) (hD : 1 ≤ D) (hh1 : topH1 D G ≤ 1)
    (hu : 3 * G / 80 < ⟪g, topComp xo θ⟫) (hg : g ∈ topDir θ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {Dd G' lam : ℝ} (hDd : 1.01 * topDS k D G + hingeCw (topKappa2 D) G D ≤ Dd) (hG' : 0 < G')
    (hlam0 : f xo + 16.4 * topKappa2 D * G < lam)
    (hlamv : f xo + 2 * topH1 D G + 29 * s * topKappa2 D * G < lam)
    {g' : Euc D} (hlead : 3 * G' / 80 < ⟪g', cV G s xo θ g⟫) (hk3 : topKappa3 D * G' ≤ 1 / 24)
    (hk2 : topKappa2 D * G ≤ 1 / 48) :
    ∃ q : Euc D, ‖q‖ ≤ 1 ∧
      bbPhi (sPsi k G f θ g) f2cE lam (topKappa3 D) G' g'
        (hRinv Dd (topKappa2 D) (topKappa3 D) (sA k G θ g) g' (sGt G θ g)) q < 0 := by
  have hC := hingeCw_pos (topKappa2 D) G D
  have hDd0 : 0 < Dd := by have := topDS_nonneg k D G; linarith
  have HB := sBBHyp (k := k) (G := G) hf hD θ g hDd0 g'
  have hv := cV_spec hf hxo hmin H hG hκ hu hk hD hh1 hg hs0 hs1
  have hgt := inner_gt_cV hu hG H hg s
  have HH := sF_hingeHyp hf H hG
  have hΨ0 : bbPsi (sE2 k G f θ) f2cE (sWs k G θ) (sA k G θ g) (topKappa2 D) G (sGt G θ g) 0 < lam := by
    rw [← sPsi_eq_bbPsi']
    have := hingeSq_zero HH D (sDir θ g)
    unfold sPsi
    linarith
  have hΨv : bbPsi (sE2 k G f θ) f2cE (sWs k G θ) (sA k G θ g) (topKappa2 D) G (sGt G θ g) (cV G s xo θ g) < lam := by
    rw [← sPsi_eq_bbPsi']
    have hJ := le_smoothed_of_convex (sPsi_convex (g := g) hf H hG)
      (add_nonneg (mul_nonneg (mul_nonneg frameCE_pos.le (by norm_num)) (Real.sqrt_nonneg _)) (by positivity) :
        (0 : ℝ) ≤ frameCE * (5 / 2) * √(2 / D) + 1 / √D) (sPsi_lip hf H hG hD) s (cV G s xo θ g)
    linarith [hv.1]
  have hAv : ‖sA k G θ g (cV G s xo θ g)‖ ≤ 2.1 := by
    rw [sA_apply]
    exact norm_A_cV_le hu hG H hg hf hxo hmin hκ hk hD hh1 hs0 hs1
  have hτ : 0 ≤ 3 * G / 80 := by positivity
  obtain ⟨q, hq, hneg⟩ := HB.bbPhi_neg (sWs k G θ) hG' (hv.2.trans hDd) hAv
    (by rw [sGt, hgt]; exact mul_nonneg (by linarith) hτ)
    (by rw [sGt, hgt]; nlinarith) hΨ0 hΨv hlead hk3 hk2
  refine ⟨q, hq, ?_⟩
  rw [sPsi_eq_bbPsi']
  exact hneg

end Neg

end BcoDim.Oct30.Count
