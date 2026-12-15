/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Frame
public import BcoDim.Link1.WidthMeas
public import BcoDim.PRun.CutSolve
public import BcoDim.Lib.Probability.Gaussian.Width

/-!
# Lemma "The cut" (e): the width of the far body of route PS

Lemma "The cut" (d). In the frame `fr = (m₀, L₁, S₁)` of link 1 at the level `h/2`, on its checks and its good event,
a set `X` inside the sublevel `{φ ≤ f⋆ + 7h/2}` of the loss in the frame `φ = frameLoss f fr`, cut at the radius
`K R` with `D₁ ≤ K R ≤ 2 D₁`, has Gaussian width at most `13 C_w log^{a_w}(2n/(h/2)) n`.

Proof: the dilation of ratio `D₁/(K R)` about `0` (`gaussianWidth_le_of_dilate`) with `φ(0) ≤ F₁(0) ≤ f⋆ + h`
(Jensen and link 1's (1a)), and link 1's width bound (1c) on the sublevel sets cut at `D₁` (in the frame's
coordinates, `cutFrame = {φ ≤ ℓ} ∩ D₁ B₂`), read as `wbar ℓ = C_w L^{a_w} (max(ℓ - f⋆, 0)/(h/2) + 1) n` (below `f⋆`
the sublevel set is empty, of width `0`): the width is at most
`(K R/D₁) wbar(f⋆ + h + (D₁/(K R)) (7h/2)) = C_w L^{a_w} n (3 K R/D₁ + 7) ≤ 13 C_w L^{a_w} n`.

Junk values: `log(2n/(h/2))` is read at `2n/(h/2) ≥ 1`, a hypothesis; `D₁ > 0` and `h > 0` are hypotheses.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

namespace BcoDim.PMain

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count BcoDim.Main Anchor

/-- Link 1's cut set in the frame's coordinates: `{φ ≤ ℓ₀} ∩ D₁ B₂` (as `BcoDim.Main.cutFrame_eq_frameLoss`). -/
lemma cutWidth_cutFrame_eq {n : ℕ} {f : Euc n → ℝ} {fr : LinkFrame n} {k : LGConst} {h : ℝ}
    (hok : LinkFrameOK k h fr) (p : LGPar n) (l0 : ℝ) :
    cutFrame p (ext f) l0 ⟨fr.1, fr.2.1, fr.2.2, 0⟩ = {x | frameLoss f fr x ≤ l0} ∩ Metric.closedBall 0 p.D1 := by
  rw [cutFrame_eq_cutU p (ext f) l0 hok.2.1 hok.2.2]
  ext u
  simp only [cutU, frameLoss, Set.mem_ofPred_eq, Set.mem_inter_iff, mem_closedBall_zero_iff]
  exact and_comm

/-- The Gaussian width of the empty set is `0`. -/
lemma cutWidth_gaussianWidth_empty (n : ℕ) : gaussianWidth (∅ : Set (Euc n)) (stdGaussian (Euc n)) = 0 := by
  have h0 : ∀ ξ : Euc n, supportFn (∅ : Set (Euc n)) ξ = 0 := fun ξ => by
    unfold supportFn
    exact Real.iSup_of_isEmpty _
  unfold gaussianWidth
  simp [h0]

/-- The arithmetic of the dilation: with `t = D₁/(K R) ∈ [1/2, 1]`, `(K R/D₁) c (3 + 7 t) ≤ 13 c` for `c ≥ 0`. -/
lemma cutWidth_arith {D1 KR c : ℝ} (hD1 : 0 < D1) (hD1KR : D1 ≤ KR) (hKR : KR ≤ 2 * D1) (hc : 0 ≤ c) :
    KR / D1 * (c * (3 + 7 * (D1 / KR))) ≤ 13 * c := by
  have hKRpos : 0 < KR := lt_of_lt_of_le hD1 hD1KR
  have hs : KR / D1 * (D1 / KR) = 1 := by field_simp
  have hs2 : KR / D1 ≤ 2 := by rw [div_le_iff₀ hD1]; linarith
  have e : KR / D1 * (c * (3 + 7 * (D1 / KR))) = c * (3 * (KR / D1)) + 7 * c := by
    linear_combination (7 * c) * hs
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hs2 hc]

/-- **Lemma "The cut" (e)**: the width of a set inside the sublevel `{φ ≤ f⋆ + 7h/2}` cut at `K R ∈ [D₁, 2D₁]`. -/
theorem width_cut_le {n : ℕ} {f : Euc n → ℝ} (hf : f ∈ LossB n) {xo : Euc n} (hxo : f xo = minB f)
    {fr : LinkFrame n} {k : LGConst} {Cw : ℝ} {aw : ℕ} {h : ℝ} (hh : 0 < h) (hok : LinkFrameOK k (h / 2) fr)
    {v : Euc n} (hgood : Link1Good k Cw aw (h / 2) f xo v fr) (hCw : 0 ≤ Cw)
    (hlog : 1 ≤ 2 * (n : ℝ) / (h / 2)) {K R : ℝ}
    (hD1 : 0 < (anchorPar k n (anchorHorizon k n (h / 2))).D1)
    (hD1KR : (anchorPar k n (anchorHorizon k n (h / 2))).D1 ≤ K * R)
    (hKR : K * R ≤ 2 * (anchorPar k n (anchorHorizon k n (h / 2))).D1) {X : Set (Euc n)}
    (hX : X ⊆ {x | frameLoss f fr x ≤ f xo + 7 / 2 * h} ∩ Metric.closedBall 0 (K * R)) :
    gaussianWidth X (stdGaussian (Euc n)) ≤ 13 * Cw * Real.log (2 * n / (h / 2)) ^ aw * n := by
  set D1 := (anchorPar k n (anchorHorizon k n (h / 2))).D1 with hD1def
  have hlog0 : 0 ≤ Real.log (2 * (n : ℝ) / (h / 2)) := Real.log_nonneg hlog
  have hKR0 : 0 < K * R := lt_of_lt_of_le hD1 hD1KR
  -- (1c) on the sublevel sets cut at `D₁`, as a width bound `wbar ℓ`
  have hwidth : ∀ ℓ : ℝ, gaussianWidth ({x | frameLoss f fr x ≤ ℓ} ∩ Metric.closedBall 0 D1) (stdGaussian (Euc n)) ≤
      Cw * Real.log (2 * (n : ℝ) / (h / 2)) ^ aw * (max (ℓ - f xo) 0 / (h / 2) + 1) * n := by
    intro ℓ
    by_cases hℓ : f xo ≤ ℓ
    · have h1 := hgood.2.2.2 ℓ hℓ
      rw [cutWidth_cutFrame_eq hok] at h1
      rw [max_eq_left (show (0 : ℝ) ≤ ℓ - f xo by linarith)]
      exact h1
    · push Not at hℓ
      have hempty : {x | frameLoss f fr x ≤ ℓ} ∩ Metric.closedBall 0 D1 = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun x hx => ?_
        have h1 : frameLoss f fr x ≤ ℓ := hx.1
        have h2 := frameLoss_ge hf hxo (fr := fr) x
        linarith
      rw [hempty, cutWidth_gaussianWidth_empty]
      exact mul_nonneg (mul_nonneg (mul_nonneg hCw (pow_nonneg hlog0 aw))
        (add_nonneg (div_nonneg (le_max_right _ _) (by linarith)) zero_le_one)) (Nat.cast_nonneg n)
  -- the value at `0`: `φ(0) ≤ F₁(0) ≤ f⋆ + h`
  have hφ0 : frameLoss f fr 0 ≤ f xo + h := by
    have h0 := BcoDim.PRun.frameLoss_zero_le_smoothed_one hf hok
    rw [BcoDim.PRun.smoothed_one_zero_eq] at h0
    have hg : ∫ w, ext f (fr.1 + fr.2.1 w) ∂(stdGaussian (Euc n)) - f xo ≤ 2 * (h / 2) := hgood.1
    linarith
  -- the dilation of ratio `D₁/(K R)` about `0`
  have key := gaussianWidth_le_of_dilate (Euc n) (frameLoss f fr) 0 D1 (K * R) (f xo + 7 / 2 * h) (f xo) h
    (fun ℓ => Cw * Real.log (2 * (n : ℝ) / (h / 2)) ^ aw * (max (ℓ - f xo) 0 / (h / 2) + 1) * n) X
    (frameLoss_convex hf) hD1 hD1KR (fun x => frameLoss_ge hf hxo (fr := fr) x) hφ0 hwidth hX
  -- the wbar argument: `max (h + t (7h/2)) 0`, with `t = D₁/(K R) ∈ [1/2, 1]`
  have ht0 : 0 ≤ D1 / (K * R) := div_nonneg hD1.le hKR0.le
  have harg : max (f xo + h + D1 / (K * R) * (f xo + 7 / 2 * h - f xo) - f xo) 0 = h + D1 / (K * R) * (7 / 2 * h) := by
    have e1 : f xo + h + D1 / (K * R) * (f xo + 7 / 2 * h - f xo) - f xo = h + D1 / (K * R) * (7 / 2 * h) := by ring
    rw [e1, max_eq_left]
    have : 0 ≤ D1 / (K * R) * (7 / 2 * h) := mul_nonneg ht0 (by linarith)
    linarith
  have hdiv : (h + D1 / (K * R) * (7 / 2 * h)) / (h / 2) + 1 = 3 + 7 * (D1 / (K * R)) := by
    field_simp
    ring
  rw [harg, hdiv] at key
  have hc : 0 ≤ Cw * Real.log (2 * (n : ℝ) / (h / 2)) ^ aw * n :=
    mul_nonneg (mul_nonneg hCw (pow_nonneg hlog0 aw)) (Nat.cast_nonneg n)
  have ar := cutWidth_arith hD1 hD1KR hKR hc
  calc gaussianWidth X (stdGaussian (Euc n))
      ≤ K * R / D1 * (Cw * Real.log (2 * (n : ℝ) / (h / 2)) ^ aw * (3 + 7 * (D1 / (K * R))) * n) := key
    _ = K * R / D1 * ((Cw * Real.log (2 * (n : ℝ) / (h / 2)) ^ aw * n) * (3 + 7 * (D1 / (K * R)))) := by ring
    _ ≤ 13 * (Cw * Real.log (2 * (n : ℝ) / (h / 2)) ^ aw * n) := ar
    _ = 13 * Cw * Real.log (2 * (n : ℝ) / (h / 2)) ^ aw * n := by ring

end BcoDim.PMain
