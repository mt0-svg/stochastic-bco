/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.Centre.Good
public import BcoDim.Stage.Mom.Item3

@[expose] public section

/-!
# The stage at (R') at every level of the centre

`lemmaStage_at`: in the regime (R'), the stage `stageN` of the parameters serves every frame with the plays and the
bill of `StageSpec'` (`stageN_bound_le`, `stageN_ecostN_le`, which read no centre) and the good event at the shares
of every level `Λ` (`stage_goodN_at` with item 3 at the moment `p`, `Mom.item3Mom`). `lemmaStageAt` is its packaged
form. `bbuAt_four_le`: at the level `4` the burn-in share is at most the share `b_bu` of `StageSpec'`.
-/

open MeasureTheory
open scoped ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage

open BcoDim BcoDim.Count BcoDim.Stage.N3

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The stage at (R') at every level of the centre: `stageN` serves every frame of (R') under every noise of the
class (N3), with the shares of the level `Λ` and the failure `p_st`. -/
theorem lemmaStage_at (S : StageParams) (hR : S.Regime') (φ : E → ℝ) (ψs : ℝ) (Kout : Set E)
    (hF : StageFrame' S φ ψs Kout) : StageSpecAt S φ ψs Kout (stageN S.toOctParams) :=
  ⟨stageN_bound_le S.toOctParams,
    fun _ hN Λ y V hV hy => stage_goodN_at S φ hR (Mom.item3Mom S hR) hF hN Λ y V hV hy,
    fun _ hN y w => stageN_ecostN_le hR.toRegimeCore (hF.toFrame hR) hN y w⟩

end BcoDim.Stage

/-- The stage lemma at (R') at every level of the centre. -/
theorem BcoDim.Stage.lemmaStageAt : BcoDim.Stage.LemmaStageAt := by
  intro E _ _ _ _ _ S hR
  exact ⟨BcoDim.Stage.N3.stageN S.toOctParams, fun φ ψs Kout hF => BcoDim.Stage.lemmaStage_at S hR φ ψs Kout hF⟩

/-- At the level `4` the burn-in share is at most the share of `StageSpec'`: `(8)^{1/2} R ≤ 3R` and
`(R²/(2C₀))^{1/2} + 3R ≤ (R²/(2C₀) + 16R²)^{1/2}`. -/
theorem BcoDim.StageParams.bbuAt_four_le (S : BcoDim.StageParams) (hR : S.Regime') : S.bbuAt 4 ≤ S.bbu := by
  have hRp := hR.pos_R
  have hu : 0 ≤ S.unitInv := by
    have := S.γ_pos hR
    have := S.D_pos hR
    have := hR.pos_G
    unfold BcoDim.StageParams.unitInv
    positivity
  have h8 : √(2 * 4 : ℝ) ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h3 := BcoDim.Stage.item5_sqrt S.toOctParams hR.toRegimeCore
  have hx := Real.exp_pos (-(S.M : ℝ))
  unfold BcoDim.StageParams.bbuAt BcoDim.StageParams.bbu
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hx.le) hu
  have h8R : √(2 * 4 : ℝ) * S.R ≤ 3 * S.R := mul_le_mul_of_nonneg_right h8 hRp.le
  set a := √(2 * 4 : ℝ) * S.R with ha
  set b := √(S.R ^ 2 / (2 * S.C0)) with hb
  linarith
