/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Model.Top.TopParams
public import BcoDim.Oct30.Stage.Width

@[expose] public section

/-!
# The frame (F1) to (F4) of the top octave

At a parameter `θ = (fr₁, λ_t, fr)` of the top octave, the loss
`φ(z) = e(m₁ + A₁ z)` (`topLoss`, `e = ext f`), the lower bound `ψ⋆ = f(x°)`, the comparator `u = (1 - 1/κ) S₁(x° - m₁)`
(`topComp`), the start `x₀ = (1 - 1/κ) S₁(retr c - m₁)` (`topX0`) for a centre `c` of excess at most `G`, and the far
body `K_out = {z : |z| ≤ 3 D₁, φ(z) ≤ λ_t + 2 κ₂ G}` (`topKout`) meet (F1) to (F4) of `OctFrame` for the parameters
`topP` (`topOctFrame`), on the events that link 1 hands on (`LinkFrameOK`, `Link1Good` at the input `retr c`), the
window of the level (`E e(m₁ + A₁ W) + 3.5 h₁ ≤ λ_t ≤ E e(m₁ + A₁ W) + 4.5 h₁`) and `ρ_{retr c} ≤ 1`.

* (F2), (F3): Gaussian smoothing at the scale `1/κ` and convexity of `e` along the segment from `p` to the cloud,
  `f̂((1 - 1/κ) S₁(p - m₁)) ≤ (1 - 1/κ) e(p) + E e(m₁ + A₁ W)/κ` (`smoothed_frame_le`), with
  `E e(m₁ + A₁ W) ≤ f(x°) + 2 h₁` and `2 h₁/κ = G/40`.
* (F4), the padding: `K_out ⊆ 3 K'` for the cut level set `K'` of (1c) at the level `ℓ₀ = λ_t + 2 κ₂ G` (convexity of
  `φ` between `z` and `0`, `φ(0) = e(m₁) ≤ ℓ₀`), so `w(K_out) ≤ 3 w(K') ≤ 3 C log^a(2D/h₁) (7.5 + 160 D^{3/10}) D`
  by (1c), `(ℓ₀ - f(x°))/h₁ ≤ 6.5 + 2 κ₂ G/h₁` and `κ₂/κ = D^{3/10}`; the padding `R₀` of `topP` is written to cover it.
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace BcoDim.Oct30.TopOct

open BcoDim.Oct30.Anchor BcoDim.Oct30.Count

variable {D : ℕ}

/-- The start of the top octave, `x₀ = (1 - 1/κ) S₁(retr c - m₁)`. -/
noncomputable def topX0 (D : ℕ) (θ : TopParam D) (c : Euc D) : Euc D :=
  (1 - 1 / topKappa D) • θ.1.2.2 (retr c - θ.1.1)

lemma sqrt_two_log_128_le' : √(2 * log 128) ≤ 3.2 := by
  have h : log 128 = 7 * log 2 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]
    norm_num
  have h2 := Real.log_two_lt_d9
  rw [Real.sqrt_le_left (by norm_num), h]
  nlinarith

section Frame

variable {f : Euc D → ℝ} {θ : TopParam D}

/-- The loss of the top octave is convex. -/
lemma topLoss_convex (hf : f ∈ LossB D) : ConvexOn ℝ Set.univ (topLoss f θ) := by
  have h1 := ((LossB.ext_convex hf).translate_right θ.1.1).comp_linearMap (θ.1.2.1 : Euc D →ₗ[ℝ] Euc D)
  exact ⟨convex_univ, fun x _ y _ a b ha hb hab => h1.2 trivial trivial ha hb hab⟩

/-- The loss of the top octave is `(5/2) (2/D)^{1/2}`-Lipschitz on `LinkFrameOK`. -/
lemma topLoss_lip (hf : f ∈ LossB D) {k : LGConst} {h : ℝ} (hok : LinkFrameOK k h θ.1) (x y : Euc D) :
    |topLoss f θ x - topLoss f θ y| ≤ 5 / 2 * √(2 / (D : ℝ)) * ‖x - y‖ := by
  unfold topLoss
  refine (ext_lip hf _ _).trans ?_
  rw [add_sub_add_left_eq_sub, ← map_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left (linkFrameOK_norm_A_le hok (x - y)) (by norm_num)

/-- **Smoothing along the segment to the cloud.** For a point `p` and `0 ≤ s ≤ 1`,
`f̂((1 - s) S₁(p - m₁)) ≤ (1 - s) e(p) + s E e(m₁ + A₁ W)`, `f̂ = smoothed φ s`. -/
lemma smoothed_frame_le (hf : f ∈ LossB D) {k : LGConst} {h : ℝ} (hok : LinkFrameOK k h θ.1) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (p : Euc D) :
    smoothed (topLoss f θ) s ((1 - s) • θ.1.2.2 (p - θ.1.1)) ≤
      (1 - s) * ext f p + s * ∫ w, ext f (θ.1.1 + θ.1.2.1 w) ∂(gam D) := by
  set m := θ.1.1
  set A := θ.1.2.1
  set S := θ.1.2.2
  have hAS : ∀ y, A (S y) = y := fun y => by
    have := congrArg (fun F : L D => F y) hok.2.2
    simpa using this
  have hpt : ∀ w, topLoss f θ ((1 - s) • S (p - m) + s • w) ≤ (1 - s) * ext f p + s * ext f (m + A w) := by
    intro w
    have e1 : m + A ((1 - s) • S (p - m) + s • w) = (1 - s) • p + s • (m + A w) := by
      rw [map_add, map_smul, map_smul, hAS]
      module
    show ext f (m + A ((1 - s) • S (p - m) + s • w)) ≤ _
    rw [e1]
    have hc := (LossB.ext_convex hf).2 (Set.mem_univ p) (Set.mem_univ (m + A w)) (by linarith : 0 ≤ 1 - s) hs0
      (by ring : 1 - s + s = 1)
    simpa only [smul_eq_mul] using hc
  have hlip := topLoss_lip hf hok
  have hint1 : Integrable (fun w => topLoss f θ ((1 - s) • S (p - m) + s • w)) (gam D) :=
    Stage.integrable_comp_affine (by positivity) hlip _ s
  have hint2 : Integrable (fun w => ext f (m + A w)) (gam D) := by
    simpa [topLoss] using Stage.integrable_comp_affine (by positivity) hlip 0 1
  unfold smoothed
  calc ∫ w, topLoss f θ ((1 - s) • S (p - m) + s • w) ∂(gam D)
      ≤ ∫ w, ((1 - s) * ext f p + s * ext f (m + A w)) ∂(gam D) :=
        integral_mono hint1 ((integrable_const _).add (hint2.const_mul s)) hpt
    _ = (1 - s) * ext f p + s * ∫ w, ext f (m + A w) ∂(gam D) := by
        rw [integral_add (integrable_const _) (hint2.const_mul s), integral_const, integral_const_mul]
        simp

end Frame

section Top

variable {k : LGConst} {C : ℝ} {a : ℕ} {G : ℝ} {f : Euc D → ℝ} {xo : Euc D} {θ : TopParam D} {c : Euc D}

/-- **(F1) to (F4) at the top.** On the events of link 1 at the input `retr c` and of the level, with
`ρ_{retr c} ≤ 1`, the loss, the comparator, the start and the far body of the top octave meet `OctFrame` for the
parameters `topP`. -/
theorem topOctFrame (hk : k.Valid) (hD : 1 ≤ D) (hG : 0 < G) (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ)))
    (hf : f ∈ LossB D) (hxo : xo ∈ Metric.closedBall (0 : Euc D) 1)
    (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) (hc : f (retr c) ≤ f xo + G)
    (hok : LinkFrameOK k (topH1 D G) θ.1) (hgood : Link1Good k C a (topH1 D G) f xo (retr c) θ.1)
    (hlev : ∫ w, ext f (θ.1.1 + θ.1.2.1 w) ∂(gam D) + 3.5 * topH1 D G ≤ θ.2.1 ∧
      θ.2.1 ≤ ∫ w, ext f (θ.1.1 + θ.1.2.1 w) ∂(gam D) + 4.5 * topH1 D G)
    (hrho : linkRho k (topH1 D G) f xo (retr c) ≤ 1) :
    OctFrame (topP k C a D G) (topLoss f θ) (f xo) (topComp xo θ) (topX0 D θ c) (topKout k G f θ) := by
  set m := θ.1.1 with hm
  set A := θ.1.2.1 with hA
  set S := θ.1.2.2 with hS
  set κ := topKappa D with hκdef
  set h₁ := topH1 D G with hh₁
  set D₁ := topD1 k D G with hD₁
  set mean := ∫ w, ext f (m + A w) ∂(gam D) with hmean
  have hD1r : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hκ : 1 ≤ κ := one_le_topKappa hD
  have hκ0 : 0 < κ := by linarith
  have hs0 : 0 ≤ 1 / κ := by positivity
  have hs1 : 1 / κ ≤ 1 := by rw [div_le_one hκ0]; exact hκ
  have hh0 : 0 < h₁ := topH1_pos hD hG
  have hD₁0 : 0 < D₁ := topD1_pos hk hD G
  have hSA : ∀ y, S (A y) = y := fun y => by
    have := congrArg (fun F : L D => F y) hok.2.1
    simpa using this
  have hAS : ∀ y, A (S y) = y := fun y => by
    have := congrArg (fun F : L D => F y) hok.2.2
    simpa using this
  have hxe : ext f xo = f xo := LossB.ext_eq_of_mem hf hxo
  have hfle : ∀ x, f xo ≤ ext f x := fxo_le_ext hf hxo hmin
  have hm_mean : ext f m ≤ mean := le_integral_cloud (by norm_num) (LossB.ext_convex hf) (ext_lip hf) m A
  have hmean_le : mean ≤ f xo + 2 * h₁ := by
    have := hgood.1
    linarith
  have h2h : 2 * h₁ * (1 / κ) = G / 40 := by
    rw [hh₁]; unfold topH1; field_simp; ring
  have hlam1 := hlev.1
  have hlam2 := hlev.2
  have hκ2 : 0 ≤ topKappa2 D := by unfold topKappa2; positivity
  have hφ0 : topLoss f θ 0 = ext f m := by simp [topLoss, hm]
  have hconv := topLoss_convex (θ := θ) hf
  have hlip := topLoss_lip hf hok
  have hcomp : topComp xo θ = (1 - 1 / κ) • S (xo - m) := rfl
  have hx0 : topX0 D θ c = (1 - 1 / κ) • S (retr c - m) := rfl
  have hcomp_norm : ‖topComp xo θ‖ ≤ D₁ := by
    rw [hcomp, norm_smul, Real.norm_of_nonneg (by linarith)]
    have hd : ‖S (xo - m)‖ ≤ D₁ := hgood.2.1
    have hn := norm_nonneg (S (xo - m))
    calc (1 - 1 / κ) * ‖S (xo - m)‖ ≤ 1 * ‖S (xo - m)‖ := by gcongr; linarith
      _ ≤ D₁ := by rw [one_mul]; exact hd
  have hφv : topLoss f θ (topComp xo θ) ≤ θ.2.1 - 3.5 * h₁ := by
    have e1 : m + A (topComp xo θ) = (1 - 1 / κ) • xo + (1 / κ) • m := by
      rw [hcomp, map_smul, hAS]
      module
    show ext f (m + A (topComp xo θ)) ≤ _
    rw [e1]
    have hcv := (LossB.ext_convex hf).2 (Set.mem_univ xo) (Set.mem_univ m) (by linarith : 0 ≤ 1 - 1 / κ) hs0
      (by ring : 1 - 1 / κ + 1 / κ = 1)
    simp only [smul_eq_mul] at hcv
    rw [hxe] at hcv
    have := hfle m
    nlinarith
  have hl0 : f xo ≤ θ.2.1 + 2 * topKappa2 D * G := by
    have := hfle m
    have : 0 ≤ 2 * topKappa2 D * G := by positivity
    linarith
  refine
    { dim := by show Module.finrank ℝ (Euc D) = D; exact finrank_euclideanSpace_fin
      convex := hconv
      lip := fun x y => ?_
      lower := fun y => hfle _
      comp_norm := hcomp_norm
      comp_val := ?_
      start_dist := ?_
      start_val := ?_
      kout_convex := ?_
      kout_zero := ?_
      kout_v := ?_
      kout_ball := ?_
      kout_bdd := ?_
      padding := ?_ }
  · show |topLoss f θ x - topLoss f θ y| ≤ 5 / 2 * √2 / √(D : ℝ) * ‖x - y‖
    have e : 5 / 2 * √2 / √(D : ℝ) = 5 / 2 * √(2 / (D : ℝ)) := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [e]; exact hlip x y
  · show smoothed (topLoss f θ) (1 / κ) (topComp xo θ) ≤ f xo + G / 40
    have h := smoothed_frame_le hf hok hs0 hs1 xo
    rw [← hcomp, hxe] at h
    nlinarith
  · show ‖topX0 D θ c - topComp xo θ‖ ≤ (1 + √2) * D₁
    have hρ : √(1 + linkRho k h₁ f xo (retr c)) ≤ √2 := Real.sqrt_le_sqrt (by linarith)
    have hv : ‖S (retr c - m)‖ ≤ √(1 + linkRho k h₁ f xo (retr c)) * D₁ := hgood.2.2.1
    have hd : ‖S (xo - m)‖ ≤ D₁ := hgood.2.1
    have e : topX0 D θ c - topComp xo θ = (1 - 1 / κ) • (S (retr c - m) - S (xo - m)) := by
      rw [hx0, hcomp, smul_sub]
    rw [e, norm_smul, Real.norm_of_nonneg (by linarith)]
    have h1 : ‖S (retr c - m) - S (xo - m)‖ ≤ √2 * D₁ + D₁ := by
      refine (norm_sub_le _ _).trans ?_
      have : √(1 + linkRho k h₁ f xo (retr c)) * D₁ ≤ √2 * D₁ := mul_le_mul_of_nonneg_right hρ hD₁0.le
      linarith
    have hn := norm_nonneg (S (retr c - m) - S (xo - m))
    calc (1 - 1 / κ) * ‖S (retr c - m) - S (xo - m)‖ ≤ 1 * ‖S (retr c - m) - S (xo - m)‖ := by
          gcongr; linarith
      _ ≤ (1 + √2) * D₁ := by linarith
  · show smoothed (topLoss f θ) (1 / κ) (topX0 D θ c) ≤ f xo + 1.025 * G
    have h := smoothed_frame_le hf hok hs0 hs1 (retr c)
    rw [← hx0, LossB.ext_eq_of_mem hf (retr_mem c)] at h
    have : (1 - 1 / κ) * f (retr c) ≤ (1 - 1 / κ) * (f xo + G) := mul_le_mul_of_nonneg_left hc (by linarith)
    nlinarith
  · intro x hx y hy p q hp hq hpq
    refine ⟨?_, ?_⟩
    · calc ‖p • x + q • y‖ ≤ p * ‖x‖ + q * ‖y‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hp, Real.norm_of_nonneg hq]
        _ ≤ p * (3 * D₁) + q * (3 * D₁) := by gcongr; exacts [hx.1, hy.1]
        _ = 3 * D₁ := by rw [← add_mul, hpq, one_mul]
    · have h := hconv.2 (Set.mem_univ x) (Set.mem_univ y) hp hq hpq
      simp only [smul_eq_mul] at h
      have h1 : p * topLoss f θ x ≤ p * (θ.2.1 + 2 * topKappa2 D * G) := mul_le_mul_of_nonneg_left hx.2 hp
      have h2 : q * topLoss f θ y ≤ q * (θ.2.1 + 2 * topKappa2 D * G) := mul_le_mul_of_nonneg_left hy.2 hq
      have : p * (θ.2.1 + 2 * topKappa2 D * G) + q * (θ.2.1 + 2 * topKappa2 D * G) =
          θ.2.1 + 2 * topKappa2 D * G := by rw [← add_mul, hpq, one_mul]
      linarith
  · refine ⟨by rw [norm_zero]; positivity, ?_⟩
    rw [hφ0]
    have : 0 ≤ 2 * topKappa2 D * G := by positivity
    linarith
  · refine ⟨by linarith, ?_⟩
    have : 0 ≤ 2 * topKappa2 D * G := by positivity
    linarith
  · intro z hz
    exact mem_closedBall_zero_iff.2 hz.1
  · exact (Metric.isBounded_closedBall (x := (0 : Euc D)) (r := 3 * D₁)).subset
      fun z hz => mem_closedBall_zero_iff.2 hz.1
  · -- the padding
    set l0 := θ.2.1 + 2 * topKappa2 D * G with hl0def
    set p := anchorPar k D (anchorHorizon k D h₁) with hp
    set cut := cutFrame p (ext f) l0 ⟨m, A, S, 0⟩ with hcut
    set Kout := topKout k G f θ with hKout
    have hcutW := hgood.2.2.2 l0 hl0
    have hcut_norm : ∀ z ∈ cut, ‖z‖ ≤ D₁ := by
      rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
      exact hy
    have hKout_norm : ∀ z ∈ Kout, ‖z‖ ≤ 3 * D₁ := fun z hz => hz.1
    have h0K : (0 : Euc D) ∈ Kout := by
      refine ⟨by rw [norm_zero]; positivity, ?_⟩
      rw [hφ0]
      have : 0 ≤ 2 * topKappa2 D * G := by positivity
      linarith
    have hsub : ∀ z ∈ Kout, (1 / 3 : ℝ) • z ∈ cut := by
      intro z hz
      refine ⟨m + A ((1 / 3 : ℝ) • z), ⟨?_, ?_⟩, ?_⟩
      · show ext f (m + A ((1 / 3 : ℝ) • z)) ≤ l0
        have hcv := hconv.2 (Set.mem_univ z) (Set.mem_univ (0 : Euc D)) (by norm_num : (0 : ℝ) ≤ 1 / 3)
          (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
        simp only [smul_zero, add_zero, smul_eq_mul] at hcv
        rw [hφ0] at hcv
        have hz2 := hz.2
        have : ext f m ≤ l0 := by
          have : 0 ≤ 2 * topKappa2 D * G := by positivity
          linarith
        show topLoss f θ ((1 / 3 : ℝ) • z) ≤ l0
        nlinarith
      · show ‖S (m + A ((1 / 3 : ℝ) • z) - m)‖ ≤ D₁
        rw [add_sub_cancel_left, hSA, norm_smul]
        have := hz.1
        rw [Real.norm_of_nonneg (by norm_num)]
        linarith
      · show S (m + A ((1 / 3 : ℝ) • z) - m) = (1 / 3 : ℝ) • z
        rw [add_sub_cancel_left, hSA]
    have hKne : Kout.Nonempty := ⟨0, h0K⟩
    have hcutne : cut.Nonempty := ⟨_, hsub 0 h0K⟩
    have hsupp : ∀ ξ, supportFn Kout ξ ≤ 3 * supportFn cut ξ := by
      intro ξ
      have : Nonempty Kout := hKne.to_subtype
      refine ciSup_le fun x => ?_
      have h1 := Stage.le_supportFn hcut_norm (hsub x x.2) ξ
      rw [inner_smul_left] at h1
      simp only [conj_trivial] at h1
      linarith
    have hKb : Bornology.IsBounded Kout :=
      (Metric.isBounded_closedBall (x := (0 : Euc D)) (r := 3 * D₁)).subset
        fun z hz => mem_closedBall_zero_iff.2 hz.1
    have hcutb : Bornology.IsBounded cut :=
      (Metric.isBounded_closedBall (x := (0 : Euc D)) (r := D₁)).subset
        fun z hz => mem_closedBall_zero_iff.2 (hcut_norm z hz)
    have hW : gaussianWidth Kout (stdGaussian (Euc D)) ≤ 3 * gaussianWidth cut (gam D) := by
      unfold gaussianWidth
      rw [← integral_const_mul]
      exact integral_mono (Stage.integrable_supportFn hKne hKb)
        ((Stage.integrable_supportFn hcutne hcutb).const_mul 3) hsupp
    have hW0 : 0 ≤ gaussianWidth Kout (stdGaussian (Euc D)) := by
      unfold gaussianWidth
      refine integral_nonneg fun ξ => ?_
      have := Stage.le_supportFn hKout_norm h0K ξ
      rwa [inner_zero_left] at this
    -- the level against `h₁`
    have hratio : (l0 - f xo) / h₁ + 1 ≤ 7.5 + 160 * (D : ℝ) ^ (3 / 10 : ℝ) := by
      have e2 : 2 * topKappa2 D * G / h₁ = 160 * (D : ℝ) ^ (3 / 10 : ℝ) := by
        rw [topKappa2_eq hD, hh₁]
        have hκne : topKappa D ≠ 0 := hκ0.ne'
        unfold topH1
        field_simp
        ring
      have e1 : (l0 - f xo) / h₁ = (θ.2.1 - f xo) / h₁ + 2 * topKappa2 D * G / h₁ := by
        rw [hl0def]; field_simp; ring
      have hq : (θ.2.1 - f xo) / h₁ ≤ 6.5 := by
        rw [div_le_iff₀ hh0]; linarith
      rw [e1, e2]
      linarith
    have hL0 : 0 ≤ topL1 D G := topL1_nonneg hD hG hGD
    have hrat0 : 0 ≤ (l0 - f xo) / h₁ + 1 := by
      have : 0 ≤ (l0 - f xo) / h₁ := div_nonneg (by linarith) hh0.le
      linarith
    have hwidth : gaussianWidth cut (gam D) ≤ max C 0 * topL1 D G ^ a * (7.5 + 160 * (D : ℝ) ^ (3 / 10 : ℝ)) * D := by
      refine hcutW.trans ?_
      have hLa : 0 ≤ topL1 D G ^ a := pow_nonneg hL0 a
      have hD0 : (0 : ℝ) ≤ D := by linarith
      calc C * log (2 * D / h₁) ^ a * ((l0 - f xo) / h₁ + 1) * D
          ≤ max C 0 * topL1 D G ^ a * ((l0 - f xo) / h₁ + 1) * D := by
            unfold topL1
            gcongr
            exact le_max_left _ _
        _ ≤ max C 0 * topL1 D G ^ a * (7.5 + 160 * (D : ℝ) ^ (3 / 10 : ℝ)) * D := by
            have := le_max_right C 0
            gcongr
    -- the padding
    show topCpad * (gaussianWidth Kout (stdGaussian (Euc D)) + D₁ * √(2 * log 128)) /
        √(topC0 √2 (topR0 k C a D G) G D * D) ≤ topR0 k C a D G
    have hC0 := topC0_ge √2 (topR0 k C a D G) G D
    have hsq : 5 * √(D : ℝ) ≤ √(topC0 √2 (topR0 k C a D G) G D * D) := by
      rw [Real.sqrt_mul (by linarith)]
      have : (5 : ℝ) ≤ √(topC0 √2 (topR0 k C a D G) G D) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
    have hsD : 0 < √(D : ℝ) := Real.sqrt_pos.2 (by linarith)
    have hlog := sqrt_two_log_128_le'
    have hnum : gaussianWidth Kout (stdGaussian (Euc D)) + D₁ * √(2 * log 128) ≤
        3 * (max C 0 * topL1 D G ^ a * (7.5 + 160 * (D : ℝ) ^ (3 / 10 : ℝ)) * D) + 3.2 * D₁ := by
      have : D₁ * √(2 * log 128) ≤ D₁ * 3.2 := mul_le_mul_of_nonneg_left hlog hD₁0.le
      have hgam : gaussianWidth cut (gam D) = gaussianWidth cut (stdGaussian (Euc D)) := rfl
      linarith
    have hnum0 : 0 ≤ gaussianWidth Kout (stdGaussian (Euc D)) + D₁ * √(2 * log 128) := by positivity
    have hR := rpow_le_topR0 (C := C) (a := a) hk hD hG hGD
    have hCp : (0 : ℝ) ≤ topCpad := by unfold topCpad; norm_num
    calc topCpad * (gaussianWidth Kout (stdGaussian (Euc D)) + D₁ * √(2 * log 128)) /
          √(topC0 √2 (topR0 k C a D G) G D * D)
        ≤ topCpad * (gaussianWidth Kout (stdGaussian (Euc D)) + D₁ * √(2 * log 128)) / (5 * √(D : ℝ)) :=
          div_le_div_of_nonneg_left (mul_nonneg hCp hnum0) (by positivity) hsq
      _ ≤ topCpad * (3 * (max C 0 * topL1 D G ^ a * (7.5 + 160 * (D : ℝ) ^ (3 / 10 : ℝ)) * D) +
            3.2 * D₁) / (5 * √(D : ℝ)) := by gcongr
      _ ≤ topR0 k C a D G := by
          unfold topR0
          have : 0 ≤ (D : ℝ) ^ (4 / 5 : ℝ) := by positivity
          linarith

end Top

end BcoDim.Oct30.TopOct
