/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Spec.Solve
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# The cut and its cone as the frame moves

For the cut `psCut P m L = {w : |w| ≤ C_K K, |m + L (R w)| ≤ C_E}` of the frame `(m, L)` and the cone
`perspCone (psCut P m L) λ = {(p, z) : z ≥ λ, p/z ∈ psCut P m L}`:

* the cut is closed and convex, and holds `0` when `|m| ≤ C_E` (`psCut_isClosed`, `psCut_convex`, `zero_mem_psCut`);
* the graph `{(i, x) : x ∈ cone of the cut of i}` is closed in the input and the point (`isClosed_psCone_graph`);
* when `|m| < C_E` (a Slater point: `0` is interior to the second constraint), every point `(p, z)` of the cone is the
  limit, as `t → 1⁻`, of the points `(t p, z)`, which stay in the cone of every input near `i`
  (`mem_closure_psCone_stay`).
-/

@[expose] public section

open Filter Topology Set

open BcoDim.Lib

namespace BcoDim.Persp.ProjMeasAux

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The cut is closed. -/
theorem psCut_isClosed (P : PSParams) (m : F) (L : E →L[ℝ] F) : IsClosed (psCut P m L) := by
  have h : psCut P m L = {w : E | ‖w‖ ≤ P.CK * P.K} ∩ {w : E | ‖m + L (P.R • w)‖ ≤ P.CE} := rfl
  rw [h]
  exact (isClosed_le continuous_norm continuous_const).inter (isClosed_le (by fun_prop) continuous_const)

/-- The cut is convex. -/
theorem psCut_convex (P : PSParams) (m : F) (L : E →L[ℝ] F) : Convex ℝ (psCut P m L) := by
  intro w₁ h₁ w₂ h₂ a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  refine ⟨?_, ?_⟩
  · calc ‖a • w₁ + (1 - a) • w₂‖ ≤ ‖a • w₁‖ + ‖(1 - a) • w₂‖ := norm_add_le _ _
      _ = a * ‖w₁‖ + (1 - a) * ‖w₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (P.CK * P.K) + (1 - a) * (P.CK * P.K) := by
        gcongr
        · exact h₁.1
        · exact h₂.1
      _ = P.CK * P.K := by ring
  · have e : m + L (P.R • (a • w₁ + (1 - a) • w₂)) =
        a • (m + L (P.R • w₁)) + (1 - a) • (m + L (P.R • w₂)) := by
      simp only [map_smul, map_add]
      module
    rw [e]
    calc ‖a • (m + L (P.R • w₁)) + (1 - a) • (m + L (P.R • w₂))‖
        ≤ ‖a • (m + L (P.R • w₁))‖ + ‖(1 - a) • (m + L (P.R • w₂))‖ := norm_add_le _ _
      _ = a * ‖m + L (P.R • w₁)‖ + (1 - a) * ‖m + L (P.R • w₂)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * P.CE + (1 - a) * P.CE := by
        gcongr
        · exact h₁.2
        · exact h₂.2
      _ = P.CE := by ring

/-- The cut holds `0` when the centre is within `C_E`. -/
theorem zero_mem_psCut (P : PSParams) (hV : P.Valid) {m : F} (L : E →L[ℝ] F) (hm : ‖m‖ ≤ P.CE) :
    (0 : E) ∈ psCut P m L := by
  refine ⟨?_, ?_⟩
  · have hCK : (0 : ℝ) ≤ P.CK := le_trans zero_le_one hV.CK_ge
    rw [norm_zero]
    positivity
  · simpa using hm

/-- The graph of the cone of the cut is closed in the input and the point. -/
theorem isClosed_psCone_graph (P : PSParams) (hV : P.Valid) :
    IsClosed {q : PSIn E F × (E × ℝ) | q.2 ∈ perspCone (psCut P q.1.1 q.1.2.1) P.lam} := by
  have hlam : 0 < P.lam := by
    have hK : (0 : ℝ) < P.K := by exact_mod_cast lt_of_lt_of_le (by norm_num) hV.K_ge
    unfold PSParams.lam
    positivity
  set T : Set (PSIn E F × (E × ℝ)) := {q | P.lam ≤ q.2.2} with hT
  have hTc : IsClosed T := isClosed_le continuous_const (by fun_prop)
  have hinv : ContinuousOn (fun q : PSIn E F × (E × ℝ) => q.2.2⁻¹) T :=
    (continuous_snd.snd.continuousOn).inv₀ fun q hq => (hlam.trans_le hq).ne'
  have hw : ContinuousOn (fun q : PSIn E F × (E × ℝ) => q.2.2⁻¹ • q.2.1) T :=
    hinv.smul continuous_snd.fst.continuousOn
  have hL : ContinuousOn (fun q : PSIn E F × (E × ℝ) => q.1.1 + q.1.2.1 (P.R • (q.2.2⁻¹ • q.2.1))) T :=
    continuous_fst.fst.continuousOn.add
      ((continuous_fst.snd.fst.continuousOn).clm_apply (continuousOn_const.smul hw))
  have hg : ContinuousOn (fun q : PSIn E F × (E × ℝ) =>
      (‖q.2.2⁻¹ • q.2.1‖, ‖q.1.1 + q.1.2.1 (P.R • (q.2.2⁻¹ • q.2.1))‖)) T :=
    hw.norm.prodMk hL.norm
  have h := hg.preimage_isClosed_of_isClosed hTc (isClosed_Iic.prod isClosed_Iic :
    IsClosed (Iic (P.CK * P.K) ×ˢ Iic P.CE))
  convert h using 1
  ext q
  simp only [perspCone, psCut, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_prod, mem_Iic, hT]

/-- **Slater**: when `|m| < C_E`, every point of the cone is a limit of points that stay in the cone of every input
near `i`. -/
theorem mem_closure_psCone_stay (P : PSParams) (S : Set (PSIn E F)) (i : PSIn E F) (hi : ‖i.1‖ < P.CE)
    (c : E × ℝ) (hc : c ∈ perspCone (psCut P i.1 i.2.1) P.lam) :
    c ∈ closure {c' : E × ℝ | ∀ᶠ i' in 𝓝[S] i, c' ∈ perspCone (psCut P i'.1 i'.2.1) P.lam} := by
  obtain ⟨p, z⟩ := c
  obtain ⟨hz, hw1, hw2⟩ := hc
  simp only at hz hw1 hw2
  set w : E := z⁻¹ • p with hw
  have hγ : Tendsto (fun t : ℝ => (t • p, z)) (𝓝[<] 1) (𝓝 (p, z)) := by
    have hc : Continuous fun t : ℝ => (t • p, z) := by fun_prop
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    simpa using this
  apply mem_closure_of_tendsto hγ
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  obtain ⟨ht0, ht1⟩ := ht
  -- the scaled point is strictly inside the second constraint at `i`
  have hstrict : ‖i.1 + i.2.1 (P.R • (t • w))‖ < P.CE := by
    have e : i.1 + i.2.1 (P.R • (t • w)) = (1 - t) • i.1 + t • (i.1 + i.2.1 (P.R • w)) := by
      simp only [map_smul]
      module
    rw [e]
    calc ‖(1 - t) • i.1 + t • (i.1 + i.2.1 (P.R • w))‖
        ≤ ‖(1 - t) • i.1‖ + ‖t • (i.1 + i.2.1 (P.R • w))‖ := norm_add_le _ _
      _ = (1 - t) * ‖i.1‖ + t * ‖i.1 + i.2.1 (P.R • w)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0.le]
      _ < (1 - t) * P.CE + t * P.CE := by
        have h1 : (1 - t) * ‖i.1‖ < (1 - t) * P.CE := mul_lt_mul_of_pos_left hi (by linarith)
        have h2 : t * ‖i.1 + i.2.1 (P.R • w)‖ ≤ t * P.CE := mul_le_mul_of_nonneg_left hw2 ht0.le
        linarith
      _ = P.CE := by ring
  -- and it stays strictly inside near `i`
  have hopen : IsOpen {i' : PSIn E F | ‖i'.1 + i'.2.1 (P.R • (t • w))‖ < P.CE} :=
    isOpen_lt (continuous_fst.add (continuous_snd.fst.clm_apply continuous_const)).norm continuous_const
  filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hstrict)] with i' hi'
  have e2 : z⁻¹ • (t • p) = t • w := by rw [hw, smul_comm]
  refine ⟨hz, ?_, ?_⟩
  · simp only
    rw [e2, norm_smul, Real.norm_of_nonneg ht0.le]
    calc t * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht1.le (norm_nonneg _)
      _ = ‖w‖ := one_mul _
      _ ≤ P.CK * P.K := hw1
  · simp only
    rw [e2]
    exact hi'.le

end BcoDim.Persp.ProjMeasAux
