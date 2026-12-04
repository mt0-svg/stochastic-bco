/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.RunFrame
public import BcoDim.Stage.Spec.Lift
public import BcoDim.Main.FarBody
public import BcoDim.FarBody.Kout

@[expose] public section

/-!
# The stage's hypotheses of the run at a good frame

At a point `P` of the inputs `inputs18 k C a`, on a frame `fr = (m, A, S)` that passes link 1's checks and its good
event, and at an origin `o` of the origin's event, with `φ = frameLoss f fr`, the kernel `M = smoothed φ (1/2)` and the
comparator `u = frameComp P fr x°`:

* `cutFrame_eq_frameLoss`: link 1's cut set is `{φ ≤ ℓ₀} ∩ D₁ B₂` in the frame's coordinates (`S A = A S = I`);
* `runKout_spec`: the far body `runKout` (the hull of the cut low set of `M` at `o`, of `0` and of `u`, at the radius
  `2 D`, `D = (1 + ρ_o) D₁`) holds `o`, `u` and the cut set, and meets the stage's frame `StageFrame'` (Lemma 7.3 of the
  paper with link 1's width bound `w_n n ((ℓ₀ - f(x°))/h₁ + 1)`, `e = φ ≤ M` by Jensen,
  `φ(0) = e(m) ≤ f(x°) + C₁ h`, the width
  at most `w♯`);
* `stageHyp_frame`: the run's `StageHyp` for the stage of the stage lemma read as a gradient estimate;
* `stage_cost_good`, `stage_cost_far`: the stage's bill at a good centre (`Φ(y) - f(x°) ≤ 2 E_max G`, test point
  `y + m_y`) and within `ρ = 2 K R₀ E_max^{1/2}` of the start (test point `x₀`).
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Main

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count BcoDim.Stage BcoDim.Origin Anchor

section Cut

variable {n : ℕ} {f : Euc n → ℝ} {fr : LinkFrame n}

/-- Link 1's cut set in the frame's coordinates: `{φ ≤ ℓ₀} ∩ D₁ B₂`. -/
theorem cutFrame_eq_frameLoss {k : LGConst} {h : ℝ} (hok : LinkFrameOK k h fr) (p : LGPar n) (l0 : ℝ) :
    cutFrame p (ext f) l0 ⟨fr.1, fr.2.1, fr.2.2, 0⟩ = {x | frameLoss f fr x ≤ l0} ∩ Metric.closedBall 0 p.D1 := by
  rw [cutFrame_eq_cutU p (ext f) l0 hok.2.1 hok.2.2]
  ext u
  simp only [cutU, frameLoss, Set.mem_ofPred_eq, Set.mem_inter_iff, mem_closedBall_zero_iff]
  exact and_comm

end Cut

/-- The far body of the run at a frame: the hull of the cut low set of the kernel at the origin `o` (cut `b₀`, radius
`2 D`), of `0` and of the comparator. -/
noncomputable def runKout (P : Point) (f : Euc P.n → ℝ) (fr : LinkFrame P.n) (xo o : Euc P.n) : Set (Euc P.n) :=
  FarBody.kout (smoothed (frameLoss f fr) (1 / 2)) o (frameComp P fr xo) P.count.b0 (2 * ((1 + P.A.ρo) * P.D1))

/-- The constants of `abs18` at a point of `inputs18 k C a`. -/
theorem Point.A_eq {P : Point} {k : LGConst} {C : ℝ} {a : ℕ} (hP : P.toInputs = inputs18 k C a) : P.A = abs18 := by
  rw [show P.A = P.toInputs.A from rfl, hP]
  rfl

/-- Lemma 5.2 of the paper at the stage's parameters for the loss in the frame. -/
theorem smoothPhiAt_frame (P : Point) (hV : P.Valid) {f : Euc P.n → ℝ} (hf : f ∈ LossB P.n) {xo : Euc P.n}
    (hxm : f xo = minB f) {fr : LinkFrame P.n} {k : LGConst} {h : ℝ} (hok : LinkFrameOK k h fr) :
    SmoothPhiAt P.stage.toOctParams (smoothed (frameLoss f fr) P.stage.s) (f xo) := by
  have hΛ : (0 : ℝ) ≤ 5 / 2 * √(2 / (P.n : ℝ)) := by positivity
  have hlip := frameLoss_lip hf hok
  have hreg := hV.stage.toRegimeCore
  have hfhlip : ∀ x y, |smoothed (frameLoss f fr) P.stage.s x - smoothed (frameLoss f fr) P.stage.s y| ≤
      5 / 2 * P.stage.CL / √(P.stage.n : ℝ) * ‖x - y‖ := by
    have e : 5 / 2 * P.stage.CL / √(P.stage.n : ℝ) = 5 / 2 * √(2 / (P.n : ℝ)) := by
      show 5 / 2 * √2 / √(P.n : ℝ) = _
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [e]
    exact lip_smoothed hΛ hlip _
  exact lemmaSmoothPhi (Euc P.n) P.stage.toOctParams (smoothed (frameLoss f fr) P.stage.s) (f xo)
    finrank_euclideanSpace_fin hreg.pos_n hreg.pos_G hreg.pos_R hreg.CL_pos hreg.C0_ge.2 hreg.C0_ge.1
    (convexOn_smoothed hΛ hlip (frameLoss_convex hf) _) hfhlip (le_smoothed hΛ hlip (frameLoss_ge hf hxm) _)

/-- **The far body at a good frame**: it holds the origin, the comparator and the cut set, and meets the stage's
frame. -/
theorem runKout_spec (P : Point) (hV : P.Valid) (hp : P.Pos) {k : LGConst} {C : ℝ} {a : ℕ}
    (hP : P.toInputs = inputs18 k C a) {f : Euc P.n → ℝ} (hf : f ∈ LossB P.n) {xo : Euc P.n}
    (hxm : f xo = minB f) {fr : LinkFrame P.n} (hok : LinkFrameOK k P.h1 fr) {v : Euc P.n}
    (hgood : Link1Good k C a P.h1 f xo v fr) {o : Euc P.n}
    (ho : OriginEvent P.origin P.A (frameLoss f fr) (f xo) (o, false)) (hu : ‖frameComp P fr xo‖ ≤ P.D1)
    (hol : ‖o‖ ≤ P.A.ρo * P.D1) :
    StageFrame' P.stage (frameLoss f fr) (f xo) (runKout P f fr xo o) ∧ o ∈ runKout P f fr xo o ∧
      frameComp P fr xo ∈ runKout P f fr xo o ∧
      ∀ v, smoothed (frameLoss f fr) (1 / 2) v ≤ smoothed (frameLoss f fr) (1 / 2) o + P.count.b0 →
        ‖v - o‖ ≤ P.count.R → v ∈ runKout P f fr xo o := by
  have hΛ : (0 : ℝ) ≤ 5 / 2 * √(2 / (P.n : ℝ)) := by positivity
  have hlip := frameLoss_lip hf hok
  have hconv := frameLoss_convex (fr := fr) hf
  have hlow : ∀ z, f xo ≤ frameLoss f fr z := frameLoss_ge hf hxm
  have hM := convexOn_smoothed hΛ hlip hconv (1 / 2)
  have hMc : Continuous (smoothed (frameLoss f fr) (1 / 2)) := continuous_of_lip (lip_smoothed hΛ hlip _)
  have hle : ∀ x, frameLoss f fr x ≤ smoothed (frameLoss f fr) (1 / 2) x :=
    N3.self_le_smoothedN hconv hΛ hlip (1 / 2)
  have he0 : frameLoss f fr 0 ≤ f xo + P.A.C1 * P.h := by
    have h0 : frameLoss f fr 0 = ext f fr.1 := by simp [frameLoss]
    have e : 2 * P.h1 = P.A.C1 * P.h := by
      show 2 * (P.A.C1 * P.h / 2) = _
      ring
    rw [h0]
    linarith [ext_centre_le_mean hf hok, hgood.1]
  have hn0 : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hD10 : 0 < P.D1 := by linarith [hp.D1_ge]
  have hρo : 0 ≤ P.A.ρo := hV.count.ρo_nonneg
  have hW : 0 ≤ P.wn * P.n := mul_nonneg hp.wn_nonneg (by positivity)
  have hD1 : (anchorPar k P.n (anchorHorizon k P.n P.h1)).D1 = P.D1 := by rw [P.D1_eq hP, P.n1_eq hP]
  have hwidth : ∀ ℓ, f xo ≤ ℓ → gaussianWidth ({x | frameLoss f fr x ≤ ℓ} ∩ Metric.closedBall 0 P.D1)
      (stdGaussian (Euc P.n)) ≤ P.wn * P.n * ((ℓ - f xo) / P.h1 + 1) := by
    intro ℓ hℓ
    have h := hgood.2.2.2 ℓ hℓ
    rw [cutFrame_eq_frameLoss hok, hD1] at h
    rw [P.wn_eq hP]
    calc gaussianWidth ({x | frameLoss f fr x ≤ ℓ} ∩ Metric.closedBall 0 P.D1) (stdGaussian (Euc P.n))
        ≤ C * log (2 * P.n / P.h1) ^ a * ((ℓ - f xo) / P.h1 + 1) * P.n := h
      _ = C * log (2 * P.n / P.h1) ^ a * P.n * ((ℓ - f xo) / P.h1 + 1) := by ring
  have hlev : smoothed (frameLoss f fr) (1 / 2) o ≤ f xo + P.A.lo * (P.A.C1 * P.h) := by
    have h : smoothed (frameLoss f fr) (1 / 2) o - f xo ≤ P.A.lo * (P.A.C1 * P.h) := ho.2.2.1
    linarith
  have hb0 : 0 ≤ P.count.b0 := (mul_pos hV.peel.Cb_pos hV.peel.h_pos).le
  obtain ⟨_, hKcomp, h0K, huK, hoK, hcutK, hKball, hKw⟩ :=
    FarBody.kout_admissible (Euc P.n) (smoothed (frameLoss f fr) (1 / 2)) (frameLoss f fr) o (frameComp P fr xo)
      (f xo) (P.A.C1 * P.h) P.D1 P.A.ρo P.h1 (P.wn * P.n) (P.A.lo * (P.A.C1 * P.h)) P.count.b0 hM hMc hconv hle
      hlow he0 hD10 hρo hp.h1_pos hW hwidth hol hlev hu hb0
  refine ⟨⟨finrank_euclideanSpace_fin, hconv, ?_, hlow, h0K, hKball, hKcomp.isBounded, ?_⟩, hoK, huK, ?_⟩
  · have e : 5 / 2 * P.stage.CL / √(P.stage.n : ℝ) = 5 / 2 * √(2 / (P.n : ℝ)) := by
      show 5 / 2 * √2 / √(P.n : ℝ) = _
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [e]
    exact hlip
  · refine hKw.trans (le_of_eq_of_le ?_ (P.kout_width_le_wsharp hp.h1_pos hp.h_pos.le hW hV.peel.cap))
    show _ = _ + (1 + 2 * P.A.ρo) * P.D1 / √(2 * π)
    have e : P.A.lo * (P.A.C1 * P.h) + P.count.b0 = P.A.lo * P.A.C1 * P.h + P.Cb * P.h := by
      show _ + P.Cb * P.h = _
      ring
    rw [e]
    rfl
  · intro v hv hvo
    refine hcutK ⟨hv, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hvo


/-- The smoothed loss at the start: `f̂(x₀) - f(x°) ≤ 41 G/40` (`f(retr c) ≤ f(x°) + G`, smoothing along the segment
to the cloud, `2h₁/κ = G/40` at `abs18`). -/
theorem smoothed_frameX0_le (P : Point) (hp : P.Pos) {k : LGConst} {C : ℝ} {a : ℕ}
    (hP : P.toInputs = inputs18 k C a) {f : Euc P.n → ℝ} (hf : f ∈ LossB P.n) {xo : Euc P.n}
    {fr : LinkFrame P.n} (hok : LinkFrameOK k P.h1 fr) {v : Euc P.n} (hgood : Link1Good k C a P.h1 f xo v fr)
    {c : Euc P.n} (hc : f (retr c) ≤ f xo + P.G) :
    smoothed (frameLoss f fr) P.stage.s (frameX0 P fr c) - f xo ≤ 41 / 40 * P.G := by
  have hA := Point.A_eq hP
  have hC1 : P.A.C1 = 1 := by rw [hA]; rfl
  have hDen : P.A.hDen = 40 := by rw [hA]; rfl
  have hκ : 1 ≤ P.κ := hp.κ_ge
  have hκ0 : 0 < P.κ := by linarith
  have hs0 : 0 ≤ 1 / P.κ := by positivity
  have hs1 : 1 / P.κ ≤ 1 := by rw [div_le_one hκ0]; exact hκ
  have h2h : 1 / P.κ * (2 * P.h1) = P.G / 40 := by
    have e : P.h1 = P.A.C1 * (P.κ * P.G / P.A.hDen) / 2 := rfl
    rw [e, hC1, hDen]
    field_simp
  have hmean : ∫ w, ext f (fr.1 + fr.2.1 w) ∂(gam P.n) ≤ f xo + 2 * P.h1 := by linarith [hgood.1]
  have h := smoothed_frameLoss_le hf hok hs0 hs1 (retr c)
  rw [LossB.ext_eq_of_mem hf (retr_mem c)] at h
  have h1 : (1 - 1 / P.κ) * f (retr c) ≤ (1 - 1 / P.κ) * (f xo + P.G) :=
    mul_le_mul_of_nonneg_left hc (by linarith)
  have h2 : 1 / P.κ * ∫ w, ext f (fr.1 + fr.2.1 w) ∂(gam P.n) ≤ 1 / P.κ * (f xo + 2 * P.h1) :=
    mul_le_mul_of_nonneg_left hmean hs0
  have h3 : 0 ≤ 1 / P.κ * P.G := by have := hp.G_pos; positivity
  show smoothed (frameLoss f fr) (1 / P.κ) ((1 - 1 / P.κ) • fr.2.2 (retr c - fr.1)) - f xo ≤ _
  linarith

/-- The smoothed loss at the comparator: `f̂(u) - f(x°) ≤ G/40` (smoothing along the segment from `x°` to the cloud,
`2h₁/κ = G/40` at `abs18`). -/
theorem smoothed_frameComp_le (P : Point) (hp : P.Pos) {k : LGConst} {C : ℝ} {a : ℕ}
    (hP : P.toInputs = inputs18 k C a) {f : Euc P.n → ℝ} (hf : f ∈ LossB P.n) {xo : Euc P.n}
    (hxo : xo ∈ Metric.closedBall (0 : Euc P.n) 1) {fr : LinkFrame P.n} (hok : LinkFrameOK k P.h1 fr) {v : Euc P.n}
    (hgood : Link1Good k C a P.h1 f xo v fr) :
    smoothed (frameLoss f fr) P.stage.s (frameComp P fr xo) - f xo ≤ P.G / 40 := by
  have hA := Point.A_eq hP
  have hC1 : P.A.C1 = 1 := by rw [hA]; rfl
  have hDen : P.A.hDen = 40 := by rw [hA]; rfl
  have hκ : 1 ≤ P.κ := hp.κ_ge
  have hκ0 : 0 < P.κ := by linarith
  have hs0 : 0 ≤ 1 / P.κ := by positivity
  have hs1 : 1 / P.κ ≤ 1 := by rw [div_le_one hκ0]; exact hκ
  have h2h : 1 / P.κ * (2 * P.h1) = P.G / 40 := by
    have e : P.h1 = P.A.C1 * (P.κ * P.G / P.A.hDen) / 2 := rfl
    rw [e, hC1, hDen]
    field_simp
  have hmean : ∫ w, ext f (fr.1 + fr.2.1 w) ∂(gam P.n) ≤ f xo + 2 * P.h1 := by linarith [hgood.1]
  have h := smoothed_frameLoss_le hf hok hs0 hs1 xo
  rw [LossB.ext_eq_of_mem hf hxo] at h
  have h2 : 1 / P.κ * ∫ w, ext f (fr.1 + fr.2.1 w) ∂(gam P.n) ≤ 1 / P.κ * (f xo + 2 * P.h1) :=
    mul_le_mul_of_nonneg_left hmean hs0
  show smoothed (frameLoss f fr) (1 / P.κ) ((1 - 1 / P.κ) • fr.2.2 (xo - fr.1)) - f xo ≤ _
  linarith

section Cost

variable (P : Point) (hV : P.Valid) (hp : P.Pos) {f : Euc P.n → ℝ} (hf : f ∈ LossB P.n) {xo : Euc P.n}
  (hxm : f xo = minB f) {fr : LinkFrame P.n} {k : LGConst} {h : ℝ} (hok : LinkFrameOK k h fr) {Kout : Set (Euc P.n)}
  {St : Machine (Euc P.n) (Euc P.n) (Euc P.n)} (hS : StageSpec' P.stage (frameLoss f fr) (f xo) Kout St)
include hV hp hf hxm hok hS

/-- The stage's bill at a good centre, `Φ(y) - f(x°) ≤ 2 E_max G`: at most `T_st (22/5 E_max G + G/C₀)` (test point
`y + m_y`: `f̂(y + m_y) ≤ Φ(y)` and `‖m_y‖² ≤ R₀²/(2C₀) + 4γ(Φ(y) - f(x°))`). -/
theorem stage_cost_good {N : NoiseSeq} (hN : N ∈ noiseN3) {y : Euc P.n}
    (hy : freeEnergy (smoothed (frameLoss f fr) P.stage.s) P.stage.ν P.stage.γ y - f xo ≤ 2 * P.A.Emax * P.G) :
    St.ecostN N (frameLoss f fr) (octBill (frameLoss f fr) (f xo)) y ≤
      ENNReal.ofReal (stagePlaysN P.stage.toOctParams * (22 / 5 * P.A.Emax * P.G + P.G / P.C0)) := by
  have hSP := smoothPhiAt_frame P hV hf hxm hok
  set m := gibbsMean (smoothed (frameLoss f fr) P.stage.s) P.stage.ν P.stage.γ y with hm
  set X := freeEnergy (smoothed (frameLoss f fr) P.stage.s) P.stage.ν P.stage.γ y - f xo with hX
  refine (hS.cost N hN y m).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have h1 : smoothed (frameLoss f fr) P.stage.s (y + m) ≤
      freeEnergy (smoothed (frameLoss f fr) P.stage.s) P.stage.ν P.stage.γ y := hSP.mean_le y
  have h2 : ‖m‖ ^ 2 ≤ P.R0 ^ 2 / (2 * P.C0) + 4 * P.stage.γ * X := hSP.mean_sq y
  have h3 : 0 ≤ X := by have := hSP.lower y; rw [hX]; linarith
  have hG := hp.G_pos
  have hR := hp.R0_pos
  have hC0 : 25 ≤ P.C0 := hp.C0_ge
  have hγ : P.stage.γ = P.R0 ^ 2 / P.G := rfl
  have hγ0 : 0 < P.stage.γ := by rw [hγ]; positivity
  have hq : ‖m‖ ^ 2 / P.stage.γ ≤ P.G / (2 * P.C0) + 4 * X := by
    rw [div_le_iff₀ hγ0]
    refine h2.trans (le_of_eq ?_)
    rw [hγ]
    field_simp
  have e1 : 3 / 10 * ‖m‖ ^ 2 / P.stage.γ = 3 / 10 * (‖m‖ ^ 2 / P.stage.γ) := by ring
  have hSG : P.stage.G = P.G := rfl
  have hSC : P.stage.C0 = P.C0 := rfl
  have ht : 0 ≤ P.G / P.C0 := by positivity
  have e2 : P.G / (2 * P.C0) = P.G / P.C0 / 2 := by ring
  have e3 : P.G / (3 * P.C0) = P.G / P.C0 / 3 := by ring
  rw [e1, hSG, hSC, e3]
  rw [e2] at hq
  have hy' : X ≤ 2 * P.A.Emax * P.G := hy
  nlinarith

omit hf hxm hok in
/-- The stage's bill within `2 K R₀ E_max^{1/2}` of a point `x₀` with `f̂(x₀) - f(x°) ≤ 41 G/40`: at most
`T_st ((41/40 + (6/5) K² E_max) G + G/C₀)` (test point `x₀`). -/
theorem stage_cost_far {N : NoiseSeq} (hN : N ∈ noiseN3) {x0 y : Euc P.n}
    (hx0 : smoothed (frameLoss f fr) P.stage.s x0 - f xo ≤ 41 / 40 * P.G)
    (hy : ‖y - x0‖ ≤ 2 * P.count.K * (P.count.R0 * √P.count.Emax)) :
    St.ecostN N (frameLoss f fr) (octBill (frameLoss f fr) (f xo)) y ≤
      ENNReal.ofReal (stagePlaysN P.stage.toOctParams *
        ((41 / 40 + 6 / 5 * P.K ^ 2 * P.A.Emax) * P.G + P.G / P.C0)) := by
  refine (hS.cost N hN y (x0 - y)).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [add_sub_cancel]
  have hG := hp.G_pos
  have hR := hp.R0_pos
  have hC0 : 25 ≤ P.C0 := hp.C0_ge
  have hE : 0 < P.A.Emax := hV.count.Emax_pos
  have hγ : P.stage.γ = P.R0 ^ 2 / P.G := rfl
  have hγ0 : 0 < P.stage.γ := by rw [hγ]; positivity
  have hw : ‖x0 - y‖ ^ 2 ≤ 4 * P.K ^ 2 * P.R0 ^ 2 * P.A.Emax := by
    rw [norm_sub_rev]
    have h0 := norm_nonneg (y - x0)
    have hsq := pow_le_pow_left₀ h0 hy 2
    have e : (2 * (P.count.K : ℝ) * (P.count.R0 * √P.count.Emax)) ^ 2 = 4 * P.K ^ 2 * P.R0 ^ 2 * P.A.Emax := by
      show (2 * (P.K : ℝ) * (P.R0 * √P.A.Emax)) ^ 2 = _
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hE.le]
      ring
    rw [e] at hsq
    exact hsq
  have hq : ‖x0 - y‖ ^ 2 / P.stage.γ ≤ 4 * P.K ^ 2 * P.A.Emax * P.G := by
    rw [div_le_iff₀ hγ0]
    refine hw.trans (le_of_eq ?_)
    rw [hγ]
    field_simp
  have e1 : 3 / 10 * ‖x0 - y‖ ^ 2 / P.stage.γ = 3 / 10 * (‖x0 - y‖ ^ 2 / P.stage.γ) := by ring
  have hSG : P.stage.G = P.G := rfl
  have hSC : P.stage.C0 = P.C0 := rfl
  have ht : 0 ≤ P.G / P.C0 := by positivity
  have e3 : P.G / (3 * P.C0) = P.G / P.C0 / 3 := by ring
  rw [e1, hSG, hSC, e3]
  nlinarith

end Cost

end BcoDim.Main
