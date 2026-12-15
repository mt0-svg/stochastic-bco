/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.CutPS
public import BcoDim.PMain.CutWidth
public import BcoDim.Stage.Spec.Lift
public import BcoDim.PRun.Spec.Run

/-!
# Bridge e: the stage's frame on the far body `R S` (Lemma "The cut" (d), (e))

The stage of route PS reads its error on the far body `K_out = R S`, `S = {w ∈ cut : M(w) ≤ B + 1}` the set of the
solve's cut and kernel, fixed before the first stage. `stageFrame_at`: on link 1's checks and good event at the level
`h/2` and on the reference value's good event, `StageFrame'` holds for the loss in the frame at `K_out = R S`:

* the loss in the frame is convex, `(5/2)(2/n)^{1/2}`-Lipschitz and at least `f⋆` (`frameLoss_convex`, `frameLoss_lip`,
  `frameLoss_ge`), with `C_L = 2^{1/2}`;
* `0 ∈ S` (`|m₀| ≤ 1 + h/2 ≤ C_E` and `M(0) ≤ 1/4`), `R S ⊆ K R B₂ ⊆ 3D B₂` when `K R ≤ 2D`, so `R S` is bounded;
* the width of `R S` is at most `13 C_w log^{a_w}(2n/(h/2)) n ≤ w` (`width_cut_le` on Lemma "The cut" (d), `cut_sub`).

Junk values: `√(S.n)` with `S.n = n ≥ 1` is read through `√(2/n) = √2/√n`, true at every `n`; `M` divides by
`h > 0`; the logarithm is read at `2n/(h/2) ≥ 1`, a hypothesis.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Pointwise

namespace BcoDim.PMain

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count BcoDim.Main BcoDim.Persp BcoDim.PRun BcoDim.Stage

variable {n : ℕ} {f : Euc n → ℝ} {fr : LinkFrame n}

/-- **Bridge e: the stage's frame** on the far body `R S`. -/
theorem stageFrame_at (S : StageParams) (P : Persp.PSParams) (C : PRun.PSParams) (hn : S.n = n)
    (hCL : S.CL = √2) (hDpos : 0 < S.D) (hC : CutConsts P) (hh : 0 < P.h) (hh1 : P.h ≤ 4 / 5) (hRR : P.R = S.R)
    (hRpos : 0 < S.R) (hCK : P.CK = 1) (hK : (P.K : ℝ) = C.K) (hf : f ∈ LossB n) {xo : Euc n}
    (hxo : f xo = minB f) {k : Anchor.LGConst} (hok : LinkFrameOK k (P.h / 2) fr) {Cw : ℝ} {aw : ℕ} {v : Euc n}
    (hgood : Link1Good k Cw aw (P.h / 2) f xo v fr) {fref : ℝ}
    (href : |fref - smoothed (frameLoss f fr) (1 / 2) 0| ≤ P.h / 4) (hCw : 0 ≤ Cw)
    (hlog : 1 ≤ 2 * (n : ℝ) / (P.h / 2))
    (hD1pos : 0 < (Anchor.anchorPar k n (Anchor.anchorHorizon k n (P.h / 2))).D1)
    (hD1KR : (Anchor.anchorPar k n (Anchor.anchorHorizon k n (P.h / 2))).D1 ≤ C.K * S.R)
    (hKRD1 : C.K * S.R ≤ 2 * (Anchor.anchorPar k n (Anchor.anchorHorizon k n (P.h / 2))).D1)
    (hKRD : C.K * S.R ≤ 2 * S.D) (hw : 13 * Cw * Real.log (2 * n / (P.h / 2)) ^ aw * n ≤ S.w) :
    StageFrame' S (frameLoss f fr) (f xo)
      (S.R • {w | w ∈ psCut P fr.1 fr.2.1 ∧ psM P (frameLoss f fr) fref w ≤ P.B + 1}) := by
  set Sset := {w | w ∈ psCut P fr.1 fr.2.1 ∧ psM P (frameLoss f fr) fref w ≤ P.B + 1} with hSset
  have hK0 : 0 ≤ C.K := by
    have := hD1pos.trans_le hD1KR
    exact nonneg_of_mul_nonneg_left this.le hRpos
  -- the far body inside `K R B₂`
  have hball : ∀ x ∈ S.R • Sset, ‖x‖ ≤ C.K * S.R := by
    rintro _ ⟨w, hw, rfl⟩
    have h1 := hw.1.1
    rw [hCK, one_mul, hK] at h1
    rw [norm_smul, Real.norm_of_nonneg hRpos.le, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 hRpos.le
  have hsub : S.R • Sset ⊆ {x | frameLoss f fr x ≤ f xo + 7 / 2 * P.h} ∩ Metric.closedBall 0 (C.K * S.R) := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨?_, mem_closedBall_zero_iff.2 (hball _ ⟨w, hw, rfl⟩)⟩
    have h := cut_sub P hC hh hf hok hgood href hw.2
    rw [hRR] at h
    exact h
  refine ⟨by rw [finrank_euclideanSpace_fin, hn], frameLoss_convex hf, ?_, frameLoss_ge hf hxo, ?_, ?_, ?_, ?_⟩
  · intro x y
    have e : 5 / 2 * S.CL / √(S.n : ℝ) = 5 / 2 * √(2 / (n : ℝ)) := by
      rw [hCL, hn, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [e]
    exact frameLoss_lip hf hok x y
  · -- `0 ∈ R S`
    refine ⟨0, ⟨⟨?_, ?_⟩, ?_⟩, smul_zero _⟩
    · rw [norm_zero]
      have := hC.CE_eq
      rw [hCK, one_mul]
      exact_mod_cast Nat.cast_nonneg _
    · obtain ⟨-, hem⟩ := cutPS_anchor hf hok hgood
      have hm := norm_centre_le hf hxo hh.le hem
      rw [smul_zero, map_zero, add_zero, hC.CE_eq]
      linarith
    · show (smoothed (frameLoss f fr) (1 / 2) (P.R • (0 : Euc n)) - fref) / P.h ≤ P.B + 1
      rw [smul_zero, hC.B_eq, div_le_iff₀ hh]
      rw [abs_le] at href
      linarith [href.1]
  · intro x hx
    rw [mem_closedBall_zero_iff]
    linarith [hball x hx]
  · exact (Metric.isBounded_closedBall (x := (0 : Euc n)) (r := C.K * S.R)).subset fun x hx =>
      mem_closedBall_zero_iff.2 (hball x hx)
  · exact (width_cut_le hf hxo hh hok hgood hCw hlog hD1pos hD1KR hKRD1 hsub).trans hw

end BcoDim.PMain
