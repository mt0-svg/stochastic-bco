/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.AWGood
public import BcoDim.Field.Width.CentreSum
public import BcoDim.Field.Width.URun
public import BcoDim.Field.Width.ULemma
public import BcoDim.Field.Width.CSEvents
public import BcoDim.Field.Width.Sandwich
public import BcoDim.Field.Anchor.Spec.P1

@[expose] public section

/-!
# The good event of Proposition C.1 of the paper under a field noise

The declaration of `BcoDim/Width/AWGood.lean` that reads the setting of the run, `Blk.awGoodF`: under the field hypotheses
`P1F` and `3 d L_P ≤ n`, except on an event of probability at most `13/n`, the run under a setting `G : LGSettingF d Ω`
meets `ModGood`, `Sandwich` and `CentreIneq` at every horizon. The union of the six bad events is that of the N3 file,
each bound being its F form (`measure_GJ_compl_leF`, `measure_mix_leF`, `measure_GA_compl_leF`, `measure_GB_compl_leF`,
`lemmaSF`, `TheoremMODF` through `P1F`). Every deterministic declaration of the N3 file is used under its original name.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace
open BcoDim.Anchor

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Probability

namespace BcoDim.Width

variable {d : ℕ}

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

/-- **The good event of Proposition C.1 of the paper.** Off an event of probability at most `13/n`: `ModGood`,
`Sandwich` and `CentreIneq` at every `T ≤ n` and every `y` with `‖S_T(y - μ_T)‖ ≤ D₁`. -/
theorem awGoodF (hP1 : P1F) (hL : 3 * d * (anchorPar k d n).LP ≤ n) {φ : Euc d → ℝ}
    (hφc : ConvexOn ℝ Set.univ φ) (hφl : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {xs : Euc d}
    (hxs : ∀ x, φ xs ≤ φ x) (hxsn : ‖xs‖ ≤ √(d : ℝ)) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω) :
    G.P {ω | ¬ (ModGood (anchorPar k d n) φ σ xs (G.wseq ω) (G.zseq ω) ∧
        Sandwich (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) ∧
        ∀ T ≤ n, ∀ y : Euc d,
          ‖((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) T).S
              (y - ((anchorPar k d n).run φ σ (G.wseq ω) (G.zseq ω) T).mu)‖ ≤ (anchorPar k d n).D1 →
          CentreIneq (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) T y)} ≤ ENNReal.ofReal (13 / n) := by
  obtain ⟨hMOD, -, hCF, hBA, hBB, hPsi, hBC, hFY, hRM⟩ := hP1
  have hφ : Continuous φ := hφl.continuous
  have hn : (0 : ℝ) < n := hb.n_pos
  have hn1 : (1 : ℝ) ≤ n := by have := hb.two_le_n; exact_mod_cast (by omega : 1 ≤ n)
  have h1 := hMOD k hb.valid d n hb.one_le_d hb.two_le_n hb.size φ hφc hφl xs hxsn
    (fun x => (mul_nonpos_of_nonneg_of_nonpos (by have := hb.eta_pos; positivity) (sub_nonpos.2 (hxs x))).trans
      (by have := hb.Fmax_pos; positivity)) σ hσ0 hσ1 Ω G
  have h2 := hb.lemmaSF hCF hBB hRM hL hφc hφl hσ0 hσ1 Ω G
  have h3 := hb.measure_GJ_compl_leF hRM hφ σ xs G
  have h4 := hb.measure_mix_leF hRM hφ σ xs G
  have h5 := hb.measure_GA_compl_leF hRM hPsi hφ hφc hφl hσ0 hσ1 xs G
  have h6 := hb.measure_GB_compl_leF hRM hBC hφ hφc hφl hσ0 hσ1 xs G
  refine (measure_le_of_subset_union6 G.P ?_ h1 h2 h3 h4 h5 h6).trans ?_
  swap
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 1 / (n : ℝ) ^ 2 ≤ 1 / n := by
      rw [div_le_div_iff₀ (by positivity) hn]
      nlinarith
    have e : (6 : ℝ) / n + 3 / n + 1 / n ^ 2 + 1 / n + 1 / n + 1 / n = 12 / n + 1 / n ^ 2 := by ring
    have e2 : (13 : ℝ) / n = 12 / n + 1 / n := by ring
    rw [e, e2]
    linarith
  · intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_exists, not_and, not_le] at hcon
    obtain ⟨⟨⟨⟨⟨hMG, hS⟩, hJ⟩, hmix⟩, hA⟩, hB⟩ := hcon
    exact hω ⟨hMG, hS ⟨hMG.1, hMG.2.1⟩, fun T hT y hy => hb.centreSum_pathF hBA hBB hFY hφ hφc hφl hσ0 hσ1 hxs G ω
      hMG (hS ⟨hMG.1, hMG.2.1⟩) (fun t ht h0 => hJ t ht h0) hmix (fun T' hT' => hA T' hT')
      (fun t ht ht1 hg => hB t ht ht1 hg) hT hy⟩

end Blk

end BcoDim.Width
