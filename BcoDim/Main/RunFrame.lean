/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.Run
public import BcoDim.Main.Frame
public import BcoDim.Main.Link1
public import BcoDim.Main.Spec.Valid
public import BcoDim.Origin.Spec.OriginHP
public import BcoDim.Stage.SmoothPhi.Lemma
public import BcoDim.Stage.N3.Cost

@[expose] public section

/-!
# The frame of the run at a point of the parameters

At a point `P` of the parameters, link 1 at the level `h₁ = C₁ h/2` hands on a frame `fr = (m, A, S)` on its good
event at the input `retr c` (`Link1Good`: (1a) `E e(m + A W) ≤ f(x°) + 2h₁`, (1b) `‖S(x° - m)‖ ≤ D₁` and
`‖S(retr c - m)‖ ≤ (1 + ρ)^{1/2} D₁`), and the origin outputs `o` on its event. In the frame the run plays against
`φ = frameLoss f fr`, with `Φ` the free energy of `f̂ = smoothed φ (1/κ)` at the stage's temperature and step, the kernel
`M = smoothed φ (1/2)` with its Stein gradient, the comparator `u = (1 - 1/κ) S(x° - m)` (`frameComp`) and the start
`x₀ = (1 - 1/κ) S(retr c - m)` (`frameX0`). `runFrame_at` proves the run's `RunFrame` there:

* `Φ` is convex, `1/γ`-smooth with gradient `-m_y/γ`, `Φ ≥ f(x°)` and `Φ ≤ f̂ + G/50` (Lemma 5.2 of the paper
  at the stage's parameters, `γ = R₀²/G = 2γ_a`);
* `M` is convex, at least `f(x°)`, with gradient `steinGrad φ (1/2)`; the origin's event gives the bounds at `o`, with
  `dTest C₁ h/η = ρ_o D₁` at `η = c' h/D₁`;
* smoothing along the segment to the cloud (`smoothed_frameLoss_le`) gives `f̂(u) ≤ f(x°) + 2h₁/κ` and
  `f̂(x₀) ≤ f(x°) + G + 2h₁/κ`, with `2h₁/κ = C₁ G/hDen`; so `Φ(u) - f(x°) ≤ (C₁/hDen + 1/50) G` and
  `Φ(x₀) - f(x°) ≤ (1 + C₁/hDen + 1/50) G`, which are `uLev G` and `E₀ G` at the constants `abs18`;
* `‖x₀ - u‖ ≤ (1 + √2) D₁` from (1b) and `ρ ≤ 1`;
* Lemma 3.4 of the paper at the centre `0` (`inner_steinGrad_le_lead`): for a convex Lipschitz
  `φ` and `M = smoothed φ (1/2)`,
  `⟪∇M(v), u⟫ ≤ 2⟪∇M(v), v⟫ + φ(u) + E φ(W) - 2 M(v)`. The proof needs no subgradient: the first-order inequality of
  the convex differentiable `M` between `v` and `u/2`, and `M(u/2) = E φ((u + W)/2) ≤ (φ(u) + E φ(W))/2`. Here
  `φ(u) ≤ f(x°) + 2h₁/κ` by convexity of `e` on the segment from `x°` to `m` and Jensen's `e(m) ≤ E e(m + A W)`, and
  `E φ(W) = E e(m + A W) ≤ f(x°) + C₁ h`, so the additive term is `C₁ h + cmpLev G`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace BcoDim.Main

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count BcoDim.Stage BcoDim.Origin Anchor

section Lead

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- Lemma 3.4 of the paper at the centre `0` for the kernel `M = smoothed φ (1/2)` of a convex Lipschitz `φ`:
`⟪∇M(v), u⟫ ≤ 2⟪∇M(v), v⟫ + φ(u) + E φ(W) - 2 M(v)`, with `E φ(W) = smoothed φ 1 0`. -/
theorem inner_steinGrad_le_lead {φ : E → ℝ} {L : ℝ} (hL : 0 ≤ L) (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    (hc : ConvexOn ℝ Set.univ φ) (u v : E) :
    ⟪steinGrad φ (1 / 2) v, u⟫ ≤
      2 * ⟪steinGrad φ (1 / 2) v, v⟫ + (φ u + smoothed φ 1 0) - 2 * smoothed φ (1 / 2) v := by
  have hM := convexOn_smoothed hL hφ hc (1 / 2)
  have hg : ∀ x, HasGradientAt (smoothed φ (1 / 2)) (steinGrad φ (1 / 2) x) x :=
    fun x => hasGradientAt_smoothed hL hφ (by norm_num) x
  have h1 := convex_ineq hM hg v ((1 / 2 : ℝ) • u)
  have h2 : smoothed φ (1 / 2) ((1 / 2 : ℝ) • u) ≤ 1 / 2 * φ u + 1 / 2 * smoothed φ 1 0 := by
    have hi1 := integrable_comp_affine hL hφ ((1 / 2 : ℝ) • u) (1 / 2)
    have hi2 := integrable_comp_affine hL hφ 0 1
    have hpt : ∀ w, φ ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w) ≤ 1 / 2 * φ u + 1 / 2 * φ (0 + (1 : ℝ) • w) := by
      intro w
      rw [zero_add, one_smul]
      have := hc.2 (Set.mem_univ u) (Set.mem_univ w) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa only [smul_eq_mul] using this
    unfold smoothed
    calc ∫ w, φ ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w) ∂stdGaussian E
        ≤ ∫ w, (1 / 2 * φ u + 1 / 2 * φ (0 + (1 : ℝ) • w)) ∂stdGaussian E :=
          integral_mono hi1 ((integrable_const _).add (hi2.const_mul _)) hpt
      _ = 1 / 2 * φ u + 1 / 2 * ∫ w, φ (0 + (1 : ℝ) • w) ∂stdGaussian E := by
          rw [integral_add (integrable_const _) (hi2.const_mul _), integral_const, integral_const_mul]
          simp
  rw [inner_sub_right, real_inner_smul_right] at h1
  linarith

end Lead

section Frame

variable {n : ℕ} {f : Euc n → ℝ} {fr : LinkFrame n}

/-- Convexity of `e` on the segment from `p` to the centre: `φ((1 - s) S(p - m)) ≤ (1 - s) e(p) + s e(m)` for
`0 ≤ s ≤ 1`. -/
theorem frameLoss_segment_le (hf : f ∈ LossB n) {k : Anchor.LGConst} {h : ℝ} (hok : LinkFrameOK k h fr) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (p : Euc n) :
    frameLoss f fr ((1 - s) • fr.2.2 (p - fr.1)) ≤ (1 - s) * ext f p + s * ext f fr.1 := by
  have hAS : ∀ y, fr.2.1 (fr.2.2 y) = y := fun y => by
    have := congrArg (fun F : Euc n →L[ℝ] Euc n => F y) hok.2.2
    simpa using this
  have e1 : fr.1 + fr.2.1 ((1 - s) • fr.2.2 (p - fr.1)) = (1 - s) • p + s • fr.1 := by
    rw [map_smul, hAS]
    module
  show ext f (fr.1 + fr.2.1 ((1 - s) • fr.2.2 (p - fr.1))) ≤ _
  rw [e1]
  have hc := (LossB.ext_convex hf).2 (Set.mem_univ p) (Set.mem_univ fr.1) (by linarith : 0 ≤ 1 - s) hs0
    (by ring : 1 - s + s = 1)
  simpa only [smul_eq_mul] using hc

/-- The cloud's mean is the loss in the frame smoothed at scale one at the centre. -/
theorem smoothed_frameLoss_one_zero :
    smoothed (frameLoss f fr) 1 0 = ∫ w, ext f (fr.1 + fr.2.1 w) ∂(gam n) := by
  simp only [smoothed, frameLoss, zero_add, one_smul]

/-- Jensen at the centre: `e(m) ≤ E e(m + A W)`. -/
theorem ext_centre_le_mean (hf : f ∈ LossB n) {k : Anchor.LGConst} {h : ℝ} (hok : LinkFrameOK k h fr) :
    ext f fr.1 ≤ ∫ w, ext f (fr.1 + fr.2.1 w) ∂(gam n) := by
  have hJ := N3.self_le_smoothedN (frameLoss_convex (fr := fr) hf) (by positivity) (frameLoss_lip hf hok) 1 0
  rw [smoothed_frameLoss_one_zero] at hJ
  simpa [frameLoss] using hJ

end Frame

/-- The comparator of the run in the frame, `u = (1 - 1/κ) S(x° - m)`. -/
noncomputable def frameComp (P : Point) (fr : LinkFrame P.n) (xo : Euc P.n) : Euc P.n :=
  (1 - 1 / P.κ) • fr.2.2 (xo - fr.1)

/-- The start of the run in the frame, `x₀ = (1 - 1/κ) S(retr c - m)`. -/
noncomputable def frameX0 (P : Point) (fr : LinkFrame P.n) (c : Euc P.n) : Euc P.n :=
  (1 - 1 / P.κ) • fr.2.2 (retr c - fr.1)

theorem continuous_frameX0 (P : Point) :
    Continuous fun q : LinkFrame P.n × Euc P.n => frameX0 P q.1 q.2 := by
  unfold frameX0
  have hS : Continuous fun q : LinkFrame P.n × Euc P.n => q.1.2.2 := continuous_fst.snd.snd
  have hm : Continuous fun q : LinkFrame P.n × Euc P.n => q.1.1 := continuous_fst.fst
  have hr : Continuous fun q : LinkFrame P.n × Euc P.n => retr q.2 := continuous_retr.comp continuous_snd
  exact (hS.clm_apply (hr.sub hm)).const_smul (1 - 1 / P.κ)

theorem measurable_frameX0 (P : Point) : Measurable fun q : LinkFrame P.n × Euc P.n => frameX0 P q.1 q.2 :=
  (continuous_frameX0 P).measurable

/-- **The frame of the run** at a point of the inputs `inputs18 k C a`: on link 1's checks and good event at the input
`retr c` (with `f(retr c) ≤ f(x°) + G` and `ρ ≤ 1`) and on the origin's event at `o`, the free energy of the loss in
the frame smoothed at `1/κ`, the kernel `smoothed φ (1/2)`, the comparator `frameComp` and the start `frameX0` meet
`RunFrame` at the count's parameters. -/
theorem runFrame_at (P : Point) (hV : P.Valid) (hp : P.Pos) (hI : P.toInputs.Valid) {k : Anchor.LGConst} {C : ℝ}
    {a : ℕ} (hP : P.toInputs = inputs18 k C a) {f : Euc P.n → ℝ} (hf : f ∈ LossB P.n) {xo : Euc P.n}
    (hxo : xo ∈ Metric.closedBall 0 1) (hmin : ∀ x ∈ Metric.closedBall (0 : Euc P.n) 1, f xo ≤ f x)
    {fr : LinkFrame P.n} {c : Euc P.n} (hok : LinkFrameOK k P.h1 fr)
    (hgood : Link1Good k C a P.h1 f xo (retr c) fr) (hc : f (retr c) ≤ f xo + P.G)
    (hρ : linkRho k P.h1 f xo (retr c) ≤ 1) {o : Euc P.n}
    (ho : OriginEvent P.origin P.A (frameLoss f fr) (f xo) (o, false)) :
    RunFrame P.count (freeEnergy (smoothed (frameLoss f fr) P.stage.s) P.stage.ν P.stage.γ)
      (fun y => (-P.stage.γ⁻¹) • gibbsMean (smoothed (frameLoss f fr) P.stage.s) P.stage.ν P.stage.γ y)
      (smoothed (frameLoss f fr) (1 / 2)) (steinGrad (frameLoss f fr) (1 / 2)) (f xo) o
      (frameComp P fr xo) (frameX0 P fr c) := by
  -- the absolute constants at `abs18`
  have hA : P.A = abs18 := by rw [show P.A = P.toInputs.A from rfl, hP]; rfl
  have hC1 : P.A.C1 = 1 := by rw [hA]; rfl
  have hDen : P.A.hDen = 40 := by rw [hA]; rfl
  have hcmp : P.A.cmpLev = 1 / 40 := by rw [hA]; rfl
  have hgap : P.A.gapE = 1 / 50 := by rw [hA]; rfl
  have hE0 : P.A.E0 = 1045 / 1000 := by rw [hA]; rfl
  -- the scale `1/κ` and the level
  have hκ : 1 ≤ P.κ := hp.κ_ge
  have hκ0 : 0 < P.κ := by linarith
  have hs0 : 0 ≤ 1 / P.κ := by positivity
  have hs1 : 1 / P.κ ≤ 1 := by rw [div_le_one hκ0]; exact hκ
  have hG : 0 < P.G := hp.G_pos
  have h2h : 1 / P.κ * (2 * P.h1) = P.G / 40 := by
    have e : P.h1 = P.A.C1 * (P.κ * P.G / P.A.hDen) / 2 := rfl
    rw [e, hC1, hDen]
    field_simp
  -- the loss in the frame
  have hΛ : (0 : ℝ) ≤ 5 / 2 * √(2 / (P.n : ℝ)) := by positivity
  have hlip := frameLoss_lip hf hok
  have hconv := frameLoss_convex (fr := fr) hf
  have hxmin : f xo = minB f :=
    le_antisymm (le_csInf ⟨f xo, Set.mem_image_of_mem f hxo⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hmin x hx))
      (LossB.minB_le hf hxo)
  have hlow : ∀ z, f xo ≤ frameLoss f fr z := frameLoss_ge hf hxmin
  have hxe : ext f xo = f xo := LossB.ext_eq_of_mem hf hxo
  have hmean : ∫ w, ext f (fr.1 + fr.2.1 w) ∂(gam P.n) ≤ f xo + 2 * P.h1 := by linarith [hgood.1]
  -- the depths of (1b)
  have hD1 : (anchorPar k P.n (anchorHorizon k P.n P.h1)).D1 = P.D1 := by rw [P.D1_eq hP, P.n1_eq hP]
  have hn0 : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hD10 : 0 < P.D1 := by linarith [hp.D1_ge]
  have hu : ‖fr.2.2 (xo - fr.1)‖ ≤ P.D1 := hD1 ▸ hgood.2.1
  have hv : ‖fr.2.2 (retr c - fr.1)‖ ≤ √(1 + linkRho k P.h1 f xo (retr c)) * P.D1 := hD1 ▸ hgood.2.2.1
  -- Lemma 5.2 of the paper at the stage's parameters
  have hreg := hV.stage.toRegimeCore
  have hfhlip : ∀ x y, |smoothed (frameLoss f fr) P.stage.s x - smoothed (frameLoss f fr) P.stage.s y| ≤
      5 / 2 * P.stage.CL / √(P.stage.n : ℝ) * ‖x - y‖ := by
    have e : 5 / 2 * P.stage.CL / √(P.stage.n : ℝ) = 5 / 2 * √(2 / (P.n : ℝ)) := by
      show 5 / 2 * √2 / √(P.n : ℝ) = _
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [e]
    exact lip_smoothed hΛ hlip _
  have hSP := lemmaSmoothPhi (Euc P.n) P.stage.toOctParams (smoothed (frameLoss f fr) P.stage.s) (f xo)
    finrank_euclideanSpace_fin hreg.pos_n hreg.pos_G hreg.pos_R hreg.CL_pos hreg.C0_ge.2 hreg.C0_ge.1
    (convexOn_smoothed hΛ hlip hconv _) hfhlip (le_smoothed hΛ hlip hlow _)
  have hle : ∀ y, freeEnergy (smoothed (frameLoss f fr) P.stage.s) P.stage.ν P.stage.γ y ≤
      smoothed (frameLoss f fr) P.stage.s y + P.G / 50 := hSP.le_add
  -- the smoothed loss at the comparator and at the start
  have hfu : smoothed (frameLoss f fr) P.stage.s (frameComp P fr xo) ≤ f xo + P.G / 40 := by
    have h := smoothed_frameLoss_le hf hok hs0 hs1 xo
    rw [hxe] at h
    have h2 : 1 / P.κ * ∫ w, ext f (fr.1 + fr.2.1 w) ∂(gam P.n) ≤ 1 / P.κ * (f xo + 2 * P.h1) :=
      mul_le_mul_of_nonneg_left hmean hs0
    show smoothed (frameLoss f fr) (1 / P.κ) ((1 - 1 / P.κ) • fr.2.2 (xo - fr.1)) ≤ _
    linarith
  have hfx : smoothed (frameLoss f fr) P.stage.s (frameX0 P fr c) ≤ f xo + P.G + P.G / 40 := by
    have h := smoothed_frameLoss_le hf hok hs0 hs1 (retr c)
    rw [LossB.ext_eq_of_mem hf (retr_mem c)] at h
    have h1 : (1 - 1 / P.κ) * f (retr c) ≤ (1 - 1 / P.κ) * (f xo + P.G) :=
      mul_le_mul_of_nonneg_left hc (by linarith)
    have h2 : 1 / P.κ * ∫ w, ext f (fr.1 + fr.2.1 w) ∂(gam P.n) ≤ 1 / P.κ * (f xo + 2 * P.h1) :=
      mul_le_mul_of_nonneg_left hmean hs0
    have h3 : 0 ≤ 1 / P.κ * P.G := by positivity
    show smoothed (frameLoss f fr) (1 / P.κ) ((1 - 1 / P.κ) • fr.2.2 (retr c - fr.1)) ≤ _
    linarith
  refine
    { smooth := ?_
      Φ_ge := hSP.lower
      M_convex := convexOn_smoothed hΛ hlip hconv _
      M_ge := fun v => le_smoothed hΛ hlip hlow _ v
      M_grad := fun v => hasGradientAt_smoothed hΛ hlip (by norm_num) v
      q₀_le := ho.2.1
      Mo_le := ho.2.2.1
      o_le := ?_
      u_le := ?_
      Φu_le := ?_
      start := ?_
      start_u := ?_
      lead := ?_ }
  · have e : 1 / (2 * P.count.γa) = 1 / P.stage.γ := by
      show 1 / (2 * (P.R0 ^ 2 / (2 * P.G))) = 1 / (P.R0 ^ 2 / P.G)
      ring
    rw [e]
    simpa only [one_div] using hSP.firstOrder
  · have h : ‖o‖ ≤ P.A.dTest * (P.A.C1 * P.h) / P.η := ho.2.2.2
    have hcp : P.A.cp ≠ 0 := hI.abs.cp_pos.ne'
    have hh : P.h ≠ 0 := hp.h_pos.ne'
    have e : P.A.dTest * (P.A.C1 * P.h) / P.η = P.A.ρo * P.D1 := by
      unfold Point.η Abs.ρo
      field_simp
    show ‖o‖ ≤ P.A.ρo * P.D1
    rw [← e]
    exact h
  · show ‖(1 - 1 / P.κ) • fr.2.2 (xo - fr.1)‖ ≤ P.D1
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    have hn := norm_nonneg (fr.2.2 (xo - fr.1))
    nlinarith
  · show _ ≤ (P.A.cmpLev + P.A.gapE) * P.G
    rw [hcmp, hgap]
    linarith [hle (frameComp P fr xo)]
  · show _ ≤ P.A.E0 * P.G
    rw [hE0]
    linarith [hle (frameX0 P fr c)]
  · show ‖(1 - 1 / P.κ) • fr.2.2 (retr c - fr.1) - (1 - 1 / P.κ) • fr.2.2 (xo - fr.1)‖ ≤ (1 + √2) * P.D1
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by linarith)]
    have hρ2 : √(1 + linkRho k P.h1 f xo (retr c)) ≤ √2 := Real.sqrt_le_sqrt (by linarith)
    have h1 : ‖fr.2.2 (retr c - fr.1) - fr.2.2 (xo - fr.1)‖ ≤ √2 * P.D1 + P.D1 := by
      refine (norm_sub_le _ _).trans ?_
      have : √(1 + linkRho k P.h1 f xo (retr c)) * P.D1 ≤ √2 * P.D1 :=
        mul_le_mul_of_nonneg_right hρ2 hD10.le
      linarith
    have hn := norm_nonneg (fr.2.2 (retr c - fr.1) - fr.2.2 (xo - fr.1))
    nlinarith
  · intro v
    have hl := inner_steinGrad_le_lead hΛ hlip hconv (frameComp P fr xo) v
    have hφu : frameLoss f fr (frameComp P fr xo) ≤ f xo + P.G / 40 := by
      have h := frameLoss_segment_le hf hok hs0 hs1 xo
      rw [hxe] at h
      have h2 : 1 / P.κ * ext f fr.1 ≤ 1 / P.κ * (f xo + 2 * P.h1) :=
        mul_le_mul_of_nonneg_left ((ext_centre_le_mean hf hok).trans hmean) hs0
      show frameLoss f fr ((1 - 1 / P.κ) • fr.2.2 (xo - fr.1)) ≤ _
      linarith
    have hW : smoothed (frameLoss f fr) 1 0 ≤ f xo + P.A.C1 * P.h := by
      rw [smoothed_frameLoss_one_zero]
      have e : 2 * P.h1 = P.A.C1 * P.h := by
        show 2 * (P.A.C1 * P.h / 2) = _
        ring
      linarith
    show _ ≤ 2 * _ + (P.A.C1 * P.h + P.A.cmpLev * P.G) - 2 * _
    rw [hcmp]
    linarith

end BcoDim.Main
