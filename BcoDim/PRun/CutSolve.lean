/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Spec.Solve
public import BcoDim.Main.Frame
public import BcoDim.Origin.Gauss.Mono

/-!
# Lemma "The cut", the solve's part: (S1) to (S7) from link 1's good event and the reference value

Lemma "The cut" (a) and the anchor's level: in the frame `fr = (m₀, L₁, S₁)` of link 1 run at level `h/2`, on
its good event (`Link1Good` at `h/2`: `F₁(0) - f⋆ ≤ h`, `F_s(x) = E φ(x + s W)`, `φ = e(m₀ + L₁ ·)` the loss in the
frame) and on the reference value's good event `|f_ref - F_{1/2}(0)| ≤ h/4`:

* (a) `|m₀| ≤ 1 + h/2` (`e(m₀) ≤ F₁(0) ≤ f⋆ + h` by Jensen, and `e(y) ≥ f⋆ + 2(|y| - 1)` outside the ball);
* (b) `|M(0)| ≤ 1/4` for `M(w) = (F_{1/2}(R w) - f_ref)/h`, so `M(0) ≤ B = 5/4 ≤ M(0) + 3/2`;
* (f) `|f_ref - f⋆| ≤ 5h/4 ≤ 1`;
* the anchor's level `F_{1/2}(0) - f⋆ ≤ F₁(0) - f⋆ ≤ h` (the smoothing grows with the scale for a convex loss).

With the frame's bounds on every path (`‖L₁‖ ≤ (2/d)^{1/2}`, `LinkFrameOK`) and the facts of the radial extension
(convex, `5/2`-Lipschitz, `e - f⋆ ≤ (5/2)(|y| + 1)`), these are the solve's hypotheses `PSHyp` at the constants
`C_m = 3/2`, `C_E = 2`, `β_B = 3/2`, `γ_max = 1`, `B = 5/4` (`CutConsts`) for every input `a` with `|a| ≤ C_a`
(`cut_psHyp`), billed in the frame's currency `ofReal(φ - f⋆)`.

Junk values: `M` divides by `h > 0`, a hypothesis; `h ≤ 4/5` makes `5h/4 ≤ 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BcoDim.PRun

open BcoDim.Lib.Bandit BcoDim.Count BcoDim.Main BcoDim.Persp

/-- The solve's constants fixed by Lemma "The cut": `C_m = 3/2`, `C_E = 2`, `β_B = 3/2`, `γ_max = 1`, `B = 5/4`. -/
structure CutConsts (P : PSParams) : Prop where
  Cm_eq : P.Cm = 3 / 2
  CE_eq : P.CE = 2
  βB_eq : P.βB = 3 / 2
  γmax_eq : P.γmax = 1
  B_eq : P.B = 5 / 4

variable {n : ℕ} {f : Euc n → ℝ} {fr : LinkFrame n}

/-- The loss in the frame at `0` is at most its Gaussian mean `F₁(0)` (Jensen). -/
theorem frameLoss_zero_le_smoothed_one (hf : f ∈ LossB n) {k : Anchor.LGConst} {hl : ℝ} (hok : LinkFrameOK k hl fr) :
    frameLoss f fr 0 ≤ smoothed (frameLoss f fr) 1 0 := by
  have h := Origin.smoothed_le_smoothed_of_le (Euc n) (frameLoss f fr) (5 / 2 * √(2 / (n : ℝ))) 0 1
    (by positivity) (frameLoss_lip hf hok) (frameLoss_convex hf) le_rfl zero_le_one 0
  have e : smoothed (frameLoss f fr) 0 0 = frameLoss f fr 0 := by
    simp [smoothed]
  rwa [e] at h

/-- `F₁(0)` is the Gaussian mean of link 1's good event. -/
theorem smoothed_one_zero_eq (f : Euc n → ℝ) (fr : LinkFrame n) :
    smoothed (frameLoss f fr) 1 0 = ∫ w, ext f (fr.1 + fr.2.1 w) ∂(stdGaussian (Euc n)) := by
  simp [smoothed, frameLoss]

/-- (a): the frame's centre is within `1 + h/2` of `0` when `e(m₀) ≤ f⋆ + h`. -/
theorem norm_centre_le (hf : f ∈ LossB n) {xo : Euc n} (hxo : f xo = minB f) {h : ℝ} (hh : 0 ≤ h)
    (hm : ext f fr.1 ≤ f xo + h) : ‖fr.1‖ ≤ 1 + h / 2 := by
  by_cases h1 : ‖fr.1‖ ≤ 1
  · linarith
  · push Not at h1
    have hx := (radialExtFacts n f hf).2.2.2 fr.1 h1.le
    have hmin : minB f ≤ f (retr fr.1) := LossB.minB_le hf (retr_mem fr.1)
    linarith

/-- **Lemma "The cut", the solve's part**: on link 1's good event at level `h/2` and the reference value's good event,
the loss in the frame meets (S1) to (S7) at every input `(m₀, L₁, f_ref, a, s)` with `|a| ≤ C_a`. -/
theorem cut_psHyp (P : PSParams) (hC : CutConsts P) (hd : P.d = n) (hh : 0 < P.h) (hh1 : P.h ≤ 4 / 5)
    (hf : f ∈ LossB n) {xo v : Euc n} (hxo : f xo = minB f) (hxoB : ‖xo‖ ≤ 1) {k : Anchor.LGConst} {hl : ℝ}
    (hok : LinkFrameOK k hl fr) {Cw : ℝ} {aw : ℕ} (hgood : Link1Good k Cw aw (P.h / 2) f xo v fr) {fref : ℝ}
    (href : |fref - smoothed (frameLoss f fr) (1 / 2) 0| ≤ P.h / 4) {a s : Euc n} (ha : ‖a‖ ≤ P.Ca) :
    PSHyp P (frameLoss f fr) (fun z => ENNReal.ofReal (frameLoss f fr z - f xo)) (f xo)
      ((fr.1, fr.2.1, fref, a, s) : PSIn (Euc n) (Euc n)) := by
  have hlip := frameLoss_lip hf hok
  have hL0 : (0 : ℝ) ≤ 5 / 2 * √(2 / (n : ℝ)) := by positivity
  have hF1 : smoothed (frameLoss f fr) 1 0 - f xo ≤ P.h := by
    have := hgood.1
    rw [← smoothed_one_zero_eq] at this
    linarith
  have hmono := Origin.smoothed_le_smoothed_of_le (Euc n) (frameLoss f fr) _ (1 / 2) 1 hL0 hlip
    (frameLoss_convex hf) (by norm_num) (by norm_num) 0
  have hlow : f xo ≤ smoothed (frameLoss f fr) (1 / 2) 0 := by
    have h := Origin.smoothed_le_smoothed_of_le (Euc n) (frameLoss f fr) _ 0 (1 / 2) hL0 hlip
      (frameLoss_convex hf) le_rfl (by norm_num) 0
    have e : smoothed (frameLoss f fr) 0 0 = frameLoss f fr 0 := by simp [smoothed]
    linarith [frameLoss_ge hf hxo (fr := fr) 0]
  have hM0 : psM P (frameLoss f fr) fref 0 = (smoothed (frameLoss f fr) (1 / 2) 0 - fref) / P.h := by
    simp [psM]
  have hM0le : |psM P (frameLoss f fr) fref 0| ≤ 1 / 4 := by
    rw [hM0, abs_div, abs_of_pos hh, div_le_iff₀ hh, abs_sub_comm]
    linarith
  have hext : LipschitzWith (5 / 2) (ext f) := LossB.ext_lipschitz hf
  refine
    { m_le := ?_, L_le := ?_, convex := frameLoss_convex hf, lip := ?_, ge := frameLoss_ge hf hxo, le := ?_,
      bill := fun _ => le_rfl, fref := ?_, level_le := ?_, level_ge := ?_, anchor := ?_, a_le := ha }
  · -- (a)
    have hm : ext f fr.1 ≤ f xo + P.h := by
      have h0 := frameLoss_zero_le_smoothed_one hf hok
      simp only [frameLoss, map_zero, add_zero] at h0
      linarith
    have := norm_centre_le hf hxo hh.le hm
    show ‖fr.1‖ ≤ P.Cm
    rw [hC.Cm_eq]
    linarith
  · show ‖fr.2.1‖ ≤ √(2 / (P.d : ℝ))
    rw [hd]
    exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (linkFrameOK_norm_A_le hok)
  · intro x y
    have h := hext.dist_le_mul (fr.1 + fr.2.1 x) (fr.1 + fr.2.1 y)
    rw [Real.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub] at h
    simpa [frameLoss] using h
  · intro x
    have h := hext.dist_le_mul (fr.1 + fr.2.1 x) xo
    rw [Real.dist_eq, dist_eq_norm, LossB.ext_eq_of_mem hf (x := xo) (by simpa using hxoB)] at h
    have h2 : ‖fr.1 + fr.2.1 x - xo‖ ≤ ‖fr.1 + fr.2.1 x‖ + 1 := (norm_sub_le _ _).trans (by linarith)
    have h3 := le_abs_self (ext f (fr.1 + fr.2.1 x) - f xo)
    show ext f (fr.1 + fr.2.1 x) - f xo ≤ 5 / 2 * (‖fr.1 + fr.2.1 x‖ + 1)
    push_cast at h
    nlinarith
  · -- (f)
    show |fref - f xo| ≤ 1
    rw [abs_le] at href ⊢
    constructor <;> linarith
  · -- (b), the upper side
    show psM P (frameLoss f fr) fref 0 ≤ P.B
    rw [hC.B_eq]
    linarith [le_abs_self (psM P (frameLoss f fr) fref 0)]
  · -- (b), the lower side
    show P.B ≤ psM P (frameLoss f fr) fref 0 + P.βB
    rw [hC.B_eq, hC.βB_eq]
    linarith [neg_abs_le (psM P (frameLoss f fr) fref 0)]
  · -- the anchor's level
    show smoothed (frameLoss f fr) (1 / 2) 0 - f xo ≤ P.γmax * P.h
    rw [hC.γmax_eq, one_mul]
    linarith

end BcoDim.PRun
