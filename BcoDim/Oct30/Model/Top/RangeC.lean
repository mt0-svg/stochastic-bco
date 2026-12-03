/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Model.Top.TopAsymp
public import BcoDim.Oct30.Model.Top.TopBillB

@[expose] public section

/-!
# The middle range of Theorem 1.1 of the paper

`StageRangeBound c₁ D₀ C s` (Model/Top/Ranges.lean) from link 1 (`Link1N`), Lemma 4.8 of the paper (`Frame2N`),
Lemma 7.7 of the paper (`FaLeaderN3`), Theorem 6.3 of the paper (`OctFParamN`), link 3 (`LemmaStageN`) and
Lemma 5.2 of the paper (`LemmaSmoothPhi`):`c₁ = min(c₁^{FA}, 1/(200(a+3)))`, `s = 2a + c + 12`,
through `stageRange_of_asymp`
(Model/Top/Stage.lean) and `exists_topAsymp` (Model/Top/TopAsymp.lean) with the bounds of the octave of
Model/Top/TopBillB.lean.
-/

open Real

namespace BcoDim.Oct30.TopOct

open BcoDim.Oct30.Anchor BcoDim.Oct30.Count

variable {k : LGConst} {C : ℝ} {a : ℕ}

/-- **The middle range**: for `D ≥ D₀` and `exp(-D^{c₁}) ≤ G < D^{-7/15}`,
`Q_D(G) ≤ C D^{44/15} log^s(2D/G)`. -/
theorem stageRangeN (hk : k.Valid) (hH : k.HorizonOK) (hL : Link1N k C a) (hF : Frame2N k C a)
    (hFA : FaLeaderN3 k C a) (hOF : OctFParamN) (hSt : LemmaStageN) (hSm : LemmaSmoothPhi) :
    ∃ c1 : ℝ, 0 < c1 ∧ ∃ (D0 : ℕ) (CS : ℝ) (s : ℕ), StageRangeBound c1 D0 CS s := by
  obtain ⟨Co, Cb, cF, D0F, c1F, hc1F, hFA'⟩ := hFA
  have hc1 : 0 < min c1F (1 / (200 * ((a : ℝ) + 3))) := lt_min hc1F (by positivity)
  obtain ⟨KO, bO⟩ := bill_BO (k := k) (C := C) (a := a) (Co := Co) (c := cF) hk hH
  obtain ⟨KM, bM⟩ := bill_Mb (k := k) (C := C) (a := a) (Cb := Cb) (c := cF) hk hH
  obtain ⟨D0, CS, hA⟩ := exists_topAsymp (Co := Co) (Cb := Cb) hk hH hc1 (min_le_right _ _) bO bM
  exact ⟨_, hc1, max D0 D0F, CS, 2 * a + cF + 12,
    stageRange_of_asymp hk hH hL hF hOF hSt hSm hFA' (min_le_left _ _) hA⟩

end BcoDim.Oct30.TopOct
