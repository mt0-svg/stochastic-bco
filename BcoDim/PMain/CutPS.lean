/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PRun.CutSolve
public import BcoDim.Count.SmoothedFacts

/-!
# Lemma "The cut" (c), (d): the comparator's half and the sublevel of the set `S`

Lemma "The cut" (b), (c), in the frame `fr = (m₀, L₁, S₁)` of link 1 at the level `h/2`, on its checks and its good event,
and on the reference value's good event `|f_ref - F_{1/2}(0)| ≤ h/4`, with `φ = frameLoss f fr`, the solve's cut
`psCut P m₀ L₁` and kernel `M = psM P φ f_ref` at the constants of `CutConsts` (`C_E = 2`, `B = 5/4`), and the
comparator `u = (1 - s) S₁(x° - m₀)` for `0 ≤ s ≤ 1` (`s` the stage's probe scale), `ū = u/R`:

* (c) `cut_half`: `ū/2` lies in the cut and `M(ū/2) ≤ 3/4 + s/2 ≤ B`, by convexity along the anchor's cloud:
  `F_{1/2}(u/2) ≤ e(m₀ + L₁ u)/2 + F₁(0)/2` (`smoothed_frameLoss_le` at the scale `1/2`), with
  `m₀ + L₁ u = (1 - s) x° + s m₀`, so `e(m₀ + L₁ u) ≤ f⋆ + s h`, and `F₁(0) ≤ f⋆ + h`, `f_ref ≥ f⋆ - h/4`; and
  `|m₀ + L₁ (u/2)| ≤ ((1 + s)/2)(1 + h/2) + (1 - s)/2 ≤ 2`.
* (d) `cut_sub`: on `S = {w ∈ cut : M(w) ≤ B + 1}`, `φ(R w) ≤ F_{1/2}(R w) = h M(w) + f_ref ≤ f⋆ + 7h/2`.

Junk values: `M` divides by `h > 0`, a hypothesis; `R⁻¹` is read at `R > 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace BcoDim.PMain

open BcoDim.Lib.Bandit BcoDim.Count BcoDim.Main BcoDim.Persp BcoDim.PRun

variable {n : ℕ} {f : Euc n → ℝ} {fr : LinkFrame n}

/-- The comparator of route PS in the frame, `u = (1 - s) S₁(x° - m₀)`. -/
noncomputable def compPS (s : ℝ) (fr : LinkFrame n) (xo : Euc n) : Euc n := (1 - s) • fr.2.2 (xo - fr.1)

/-- The start of route PS in the frame, `x₀ = (1 - s) S₁(retr c - m₀)`. -/
noncomputable def startPS (s : ℝ) (fr : LinkFrame n) (c : Euc n) : Euc n := (1 - s) • fr.2.2 (retr c - fr.1)

/-- Link 1's good event at the level `h/2` gives `F₁(0) ≤ f⋆ + h` and `e(m₀) ≤ f⋆ + h`. -/
theorem cutPS_anchor (hf : f ∈ LossB n) {k : Anchor.LGConst} {h : ℝ} (hok : LinkFrameOK k (h / 2) fr)
    {Cw : ℝ} {aw : ℕ} {xo v : Euc n} (hgood : Link1Good k Cw aw (h / 2) f xo v fr) :
    smoothed (frameLoss f fr) 1 0 ≤ f xo + h ∧ ext f fr.1 ≤ f xo + h := by
  have h1 : smoothed (frameLoss f fr) 1 0 ≤ f xo + h := by
    have := hgood.1
    rw [← smoothed_one_zero_eq] at this
    linarith
  refine ⟨h1, ?_⟩
  have h0 := frameLoss_zero_le_smoothed_one hf hok
  simp only [frameLoss, map_zero, add_zero] at h0
  linarith

/-- **Lemma "The cut" (c)**: `ū/2` lies in the cut at level at most `B`. -/
theorem cut_half (P : Persp.PSParams) (hC : CutConsts P) (hh : 0 < P.h) (hh1 : P.h ≤ 4 / 5) (hR : 0 < P.R)
    (hf : f ∈ LossB n) {xo : Euc n} (hxo : f xo = minB f) (hxoB : ‖xo‖ ≤ 1) {k : Anchor.LGConst}
    (hok : LinkFrameOK k (P.h / 2) fr) {Cw : ℝ} {aw : ℕ} {v : Euc n} (hgood : Link1Good k Cw aw (P.h / 2) f xo v fr)
    {fref : ℝ} (href : |fref - smoothed (frameLoss f fr) (1 / 2) 0| ≤ P.h / 4) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hub : ‖P.R⁻¹ • compPS s fr xo‖ ≤ P.CK * P.K) :
    (1 / 2 : ℝ) • (P.R⁻¹ • compPS s fr xo) ∈ psCut P fr.1 fr.2.1 ∧
      psM P (frameLoss f fr) fref ((1 / 2 : ℝ) • (P.R⁻¹ • compPS s fr xo)) ≤ P.B := by
  set m := fr.1
  set A := fr.2.1
  set Sm := fr.2.2
  set u := compPS s fr xo with hu
  have hAS : ∀ y, A (Sm y) = y := fun y => by
    have := congrArg (fun F : Euc n →L[ℝ] Euc n => F y) hok.2.2
    simpa using this
  have hSA : ∀ y, Sm (A y) = y := fun y => by
    have := congrArg (fun F : Euc n →L[ℝ] Euc n => F y) hok.2.1
    simpa using this
  have hRu : P.R • ((1 / 2 : ℝ) • (P.R⁻¹ • u)) = (1 / 2 : ℝ) • u := by
    rw [smul_smul, smul_smul]
    congr 1
    field_simp
  have hAu : A u = (1 - s) • (xo - m) := by
    rw [hu, compPS, map_smul, hAS]
  obtain ⟨hF1, hem⟩ := cutPS_anchor hf hok hgood
  have hm : ‖m‖ ≤ 1 + P.h / 2 := norm_centre_le hf hxo hh.le hem
  have hpt : m + A u = (1 - s) • xo + s • m := by
    rw [hAu, smul_sub]
    module
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have : 0 ≤ P.CK * P.K := (norm_nonneg _).trans hub
    linarith
  · rw [hRu, map_smul, hAu, hC.CE_eq]
    have e : m + (1 / 2 : ℝ) • ((1 - s) • (xo - m)) = ((1 + s) / 2) • m + ((1 - s) / 2) • xo := by module
    rw [e]
    calc ‖((1 + s) / 2) • m + ((1 - s) / 2) • xo‖ ≤ (1 + s) / 2 * ‖m‖ + (1 - s) / 2 * ‖xo‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
      _ ≤ (1 + s) / 2 * (1 + P.h / 2) + (1 - s) / 2 * 1 := by
          gcongr
      _ ≤ 2 := by nlinarith
  · -- the kernel at `ū/2`
    have hsm := smoothed_frameLoss_le hf hok (s := 1 / 2) (by norm_num) (by norm_num) (m + A u)
    have e1 : (1 - 1 / 2 : ℝ) • Sm (m + A u - fr.1) = (1 / 2 : ℝ) • u := by
      rw [show m + A u - fr.1 = A u by simp [m], hSA]
      norm_num
    rw [e1] at hsm
    have hconv := (LossB.ext_convex hf).2 (Set.mem_univ xo) (Set.mem_univ m) (by linarith : 0 ≤ 1 - s) hs0
      (by ring : 1 - s + s = 1)
    simp only [smul_eq_mul] at hconv
    have hxoe : ext f xo = f xo := LossB.ext_eq_of_mem hf (by simpa using hxoB)
    have hcl : ∫ w, ext f (fr.1 + fr.2.1 w) ∂(stdGaussian (Euc n)) ≤ f xo + P.h := by
      rw [← smoothed_one_zero_eq]
      exact hF1
    have hlip := frameLoss_lip hf hok
    have hlow : f xo ≤ smoothed (frameLoss f fr) (1 / 2) 0 :=
      smoothed_lower (by positivity) hlip (frameLoss_ge hf hxo) (1 / 2) 0
    have hfr : f xo - P.h / 4 ≤ fref := by
      rw [abs_le] at href
      linarith [href.1]
    have hval : smoothed (frameLoss f fr) (1 / 2) ((1 / 2 : ℝ) • u) ≤ f xo + (s * P.h + P.h) / 2 := by
      rw [hpt] at hsm
      have : ext f ((1 - s) • xo + s • m) ≤ f xo + s * P.h := by
        refine hconv.trans ?_
        rw [hxoe]
        nlinarith
      linarith
    unfold psM
    rw [hRu, hC.B_eq, div_le_iff₀ hh]
    nlinarith

/-- **Lemma "The cut" (d)**: on `S = {w ∈ cut : M(w) ≤ B + 1}` the loss in the frame is at most `f⋆ + 7h/2` at `R w`. -/
theorem cut_sub (P : Persp.PSParams) (hC : CutConsts P) (hh : 0 < P.h) (hf : f ∈ LossB n) {xo : Euc n}
    {k : Anchor.LGConst} (hok : LinkFrameOK k (P.h / 2) fr) {Cw : ℝ} {aw : ℕ} {v : Euc n}
    (hgood : Link1Good k Cw aw (P.h / 2) f xo v fr) {fref : ℝ}
    (href : |fref - smoothed (frameLoss f fr) (1 / 2) 0| ≤ P.h / 4) {w : Euc n}
    (hw : psM P (frameLoss f fr) fref w ≤ P.B + 1) :
    frameLoss f fr (P.R • w) ≤ f xo + 7 / 2 * P.h := by
  obtain ⟨hF1, -⟩ := cutPS_anchor hf hok hgood
  have hlip := frameLoss_lip hf hok
  have hL0 : (0 : ℝ) ≤ 5 / 2 * √(2 / (n : ℝ)) := by positivity
  have hj : frameLoss f fr (P.R • w) ≤ smoothed (frameLoss f fr) (1 / 2) (P.R • w) := by
    have h := Origin.smoothed_le_smoothed_of_le (Euc n) (frameLoss f fr) _ 0 (1 / 2) hL0 hlip
      (frameLoss_convex hf) le_rfl (by norm_num) (P.R • w)
    have e : smoothed (frameLoss f fr) 0 (P.R • w) = frameLoss f fr (P.R • w) := by simp [smoothed]
    rwa [e] at h
  have hmono := Origin.smoothed_le_smoothed_of_le (Euc n) (frameLoss f fr) _ (1 / 2) 1 hL0 hlip
    (frameLoss_convex hf) (by norm_num) (by norm_num) 0
  have hM : smoothed (frameLoss f fr) (1 / 2) (P.R • w) ≤ P.h * (P.B + 1) + fref := by
    have e : psM P (frameLoss f fr) fref w = (smoothed (frameLoss f fr) (1 / 2) (P.R • w) - fref) / P.h := rfl
    rw [e, div_le_iff₀ hh] at hw
    linarith
  rw [hC.B_eq] at hM
  rw [abs_le] at href
  linarith [href.2]

end BcoDim.PMain
