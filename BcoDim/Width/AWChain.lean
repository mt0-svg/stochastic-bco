/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.AWFrame
public import BcoDim.Width.AWLogDet
public import BcoDim.Anchor.Learner.AnchorM

@[expose] public section

/-!
# The width chain of Proposition C.1 of the paper on one path

On a path meeting `ModGood`, `Sandwich` and `CentreIneq` (the good event of
`Blk.awGood`), for `T ≤ n`, a level `ℓ₀ ≥ f(x_o)` and a cut-off `N ≥ 1`, the cut level set `K` in the frame of the
cloud `T` (`cutFrame`) has `(1 - ε_S) w(K) ≤ awBound p N (ℓ₀ - f(x_o))` (`Blk.width_chain`):

* (E1) `w(K) ≤ tr U`, `U` the frame matrix of the support function of `K`;
* (E2) `(1 - ε_S) tr U ≤ tr(Q₀ U) + W Σ_{1 ≤ r < T} tr(Q_r U)`, `Q₀ = (S_0 A_T)ᵀ(S_0 A_T)`,
  `Q_r = (S_r A_T)ᵀ M_r (S_r A_T)`, from (S1) at `T`;
* (E3) `tr(Q₀ U) ≤ 2^{1/2} (2 + δ/2) d` at the centring `S_T(x_o - μ_T)`;
* (E4) `tr(Q_r U) ≤ 2 N² ϱ^{1/2} β_r` by Lemma C.7 of the paper (`widthC_cloud`), `0 < ‖S_r A_T‖ ≤ ϱ^{1/2}` by (S2);
* (E5) `W Σ_r β_r ≤ awBracket` by `CentreIneq` at `σ' = μ_T + A_T σ̃` (`σ̃ ∈ K`, the Steiner point), `F_r ≥ (2/5) f(x_o)`
  and the trace sum (`Blk.trace_sum_le`).
-/

open MeasureTheory Real Finset Metric
open scoped RealInnerProductSpace NNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Width

open BcoDim.Anchor

variable {d : ℕ}

/-- The tail of Lemma C.7 of the paper, `τ̄ = 2^{-N} (2ϱ + D₁²)/2`. -/
noncomputable def awTail (p : LGPar d) (N : ℕ) : ℝ := (1 / 2) ^ N * (2 * rhoS p + p.D1 ^ 2) / 2

/-- The bracket of the chain, `λ/4 (d + 16 F_max + Ξ) + W n (4/5) δ + 3 c d log((1 + ε_S) Σ_max⁻¹/d²) + W n τ̄`. -/
noncomputable def awBracket (p : LGPar d) (N : ℕ) (δ : ℝ) : ℝ :=
  p.lam / 4 * (d + 16 * p.Fmax + xiCS p) + p.wRead * p.n * (4 / 5 * δ) +
    3 * (cLD p * (d * log ((1 + p.epsS) * p.SigInvMax / (d : ℝ) ^ 2))) + p.wRead * p.n * awTail p N

/-- The bound of the chain, `2^{1/2} (2 + δ/2) d + 2 N² ϱ^{1/2} awBracket`. -/
noncomputable def awBound (p : LGPar d) (N : ℕ) (δ : ℝ) : ℝ :=
  √2 * (2 + δ / 2) * d + 2 * (N : ℝ) ^ 2 * √(rhoS p) * awBracket p N δ

/-- `Q_r = (S_r A_T)ᵀ M_r (S_r A_T)`. -/
noncomputable def awQ (φ : Euc d → ℝ) (s sT : LGState d) : L d :=
  ContinuousLinearMap.adjoint (s.S ∘L sT.A) ∘L (cloudM φ s ∘L (s.S ∘L sT.A))

theorem inner_awQ (φ : Euc d → ℝ) (s sT : LGState d) (x : Euc d) :
    ⟪x, awQ φ s sT x⟫ = ⟪s.S (sT.A x), cloudM φ s (s.S (sT.A x))⟫ := by
  simp only [awQ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

/-- The cut level set in the frame of the cloud: `K = {u : e(μ + A u) ≤ ℓ₀} ∩ B(0, D₁)`. -/
theorem cutFrame_eq (p : LGPar d) (e : Euc d → ℝ) (l0 : ℝ) (s : LGState d) (hSA : ∀ x, s.S (s.A x) = x)
    (hAS : ∀ x, s.A (s.S x) = x) :
    cutFrame p e l0 s = {u | e (s.mu + s.A u) ≤ l0} ∩ closedBall 0 p.D1 := by
  ext u
  simp only [cutFrame, Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    have e1 : s.mu + s.A (s.S (y - s.mu)) = y := by rw [hAS]; abel
    exact ⟨by rw [e1]; exact hy1, hy2⟩
  · rintro ⟨h1, h2⟩
    have e1 : s.mu + s.A u - s.mu = s.A u := by abel
    exact ⟨s.mu + s.A u, ⟨h1, by rw [e1, hSA]; exact h2⟩, by rw [e1, hSA]⟩

namespace Blk

variable {k : LGConst} {m n : ℕ} (hb : Blk k (m + 1) n)
include hb

/-- **The width chain on one path.** -/
theorem width_chain (hR : RadialExtFacts) {f : Euc (m + 1) → ℝ} (hf : f ∈ LossB (m + 1)) {xo : Euc (m + 1)}
    (hxo : xo ∈ closedBall (0 : Euc (m + 1)) 1) (hmin : ∀ x ∈ closedBall (0 : Euc (m + 1)) 1, f xo ≤ f x)
    {w : ℕ → Euc (m + 1)} {z : ℕ → ℝ}
    (hMG : ModGood (anchorPar k (m + 1) n) (anchorLoss f) (2 / 5) xo w z)
    (hS : Sandwich (anchorPar k (m + 1) n) (anchorLoss f) (2 / 5) w z)
    (hC : ∀ T ≤ n, ∀ y : Euc (m + 1),
      ‖((anchorPar k (m + 1) n).run (anchorLoss f) (2 / 5) w z T).S
          (y - ((anchorPar k (m + 1) n).run (anchorLoss f) (2 / 5) w z T).mu)‖ ≤ (anchorPar k (m + 1) n).D1 →
      CentreIneq (anchorPar k (m + 1) n) (anchorLoss f) (2 / 5) w z T y)
    {T : ℕ} (hT : T ≤ n) {l0 : ℝ} (hl0 : f xo ≤ l0) {N : ℕ} (hN : 1 ≤ N) :
    (1 - (anchorPar k (m + 1) n).epsS) *
        gaussianWidth (cutFrame (anchorPar k (m + 1) n) (ext f) l0
          ((anchorPar k (m + 1) n).run (anchorLoss f) (2 / 5) w z T)) (gam (m + 1)) ≤
      awBound (anchorPar k (m + 1) n) N (l0 - f xo) := by
  set p := anchorPar k (m + 1) n with hp
  set φ := anchorLoss f with hφdef
  set sT := p.run φ (2 / 5) w z T with hsT
  set K := cutFrame p (ext f) l0 sT with hK
  set δ := l0 - f xo with hδ
  set dR : ℝ := ((m + 1 : ℕ) : ℝ) with hdR_def
  have hδ0 : 0 ≤ δ := by rw [hδ]; linarith
  have hd : 1 ≤ m + 1 := hb.one_le_d
  have hdR : (0 : ℝ) < dR := hb.d_pos
  have hφc : ConvexOn ℝ Set.univ φ := anchorLoss_convex hR hf
  have hφl : LipschitzWith 1 φ := anchorLoss_lip hR hf
  have hxs : ∀ x, φ xo ≤ φ x := anchorLoss_min hxo hmin
  have hxo1 : ‖xo‖ ≤ 1 := mem_closedBall_zero_iff.1 hxo
  have hext := hR (m + 1) f hf
  have hexo : ext f xo = f xo := ext_of_norm_le f hxo1
  have hst : StabRun p φ (2 / 5) w z := ⟨hMG.1, hMG.2.1⟩
  have hTn : T ≤ p.n := hT
  have hSAT : ∀ x, sT.S (sT.A x) = x := hb.run_SA φ (2 / 5) w z T
  have hAST : ∀ x, sT.A (sT.S x) = x := hb.run_AS φ (2 / 5) w z T
  have hdep : ‖sT.S (xo - sT.mu)‖ < p.D1 := (anchorM_item1 hR hb.valid hd hf hxo hmin hMG hT).2
  have hε1 : p.epsS ≤ 1 / 10 := hb.size.K4
  have hW0 : 0 ≤ p.wRead := hb.wRead_pos.le
  have hlam0 : 0 ≤ p.lam := hb.lam_pos.le
  have heta0 : 0 ≤ p.eta := hb.eta_pos.le
  have hWe : p.wRead = p.lam / 4 * (p.eta / 2) := by rw [Blk.wRead_eq, Blk.kap_eq]; ring
  have hsig : √dR * p.sig1 = 1 := by
    rw [Blk.sig1_eq, mul_div_assoc', Real.mul_self_sqrt hdR.le, div_self hdR.ne']
  have hdd : √dR * √dR = dR := Real.mul_self_sqrt hdR.le
  have hAT : ‖sT.A‖ ≤ √2 * p.sig1 := hb.opNorm_A_le (hst.1 T hT)
  have hsig0 : 0 ≤ p.sig1 := hb.sig1_pos.le
  have hsig1 : p.sig1 ≤ 1 := by
    have h := hb.sig1_sq
    have h1 : p.sig1 ^ 2 ≤ 1 := by rw [h]; exact div_le_one_of_le₀ hb.one_le_d_real hdR.le
    nlinarith
  -- the level set of `e`
  have hlev : ∀ y, ext f y ≤ l0 → ‖y‖ ≤ 1 + δ / 2 := by
    intro y hy
    by_cases h1 : ‖y‖ ≤ 1
    · linarith
    · have h2 := hext.2.2.2 y (not_le.1 h1).le
      have h3 := hmin _ (retr_mem_ball y)
      rw [hδ]
      linarith
  -- the cut set
  have hKeq : K = {u | ext f (sT.mu + sT.A u) ≤ l0} ∩ closedBall 0 p.D1 :=
    cutFrame_eq p (ext f) l0 sT hSAT hAST
  have hmemK : ∀ u, u ∈ K ↔ ext f (sT.mu + sT.A u) ≤ l0 ∧ ‖u‖ ≤ p.D1 := by
    intro u
    rw [hKeq]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_closedBall, dist_zero_right]
  have hKne : K.Nonempty := by
    refine ⟨sT.S (xo - sT.mu), (hmemK _).2 ⟨?_, hdep.le⟩⟩
    have e1 : sT.mu + sT.A (sT.S (xo - sT.mu)) = xo := by rw [hAST]; abel
    rw [e1, hexo]
    exact hl0
  have hKR : ∀ u ∈ K, ‖u‖ ≤ ((⟨p.D1, hb.D1_pos.le⟩ : ℝ≥0) : ℝ) := fun u hu => ((hmemK u).1 hu).2
  have hgc : ConvexOn ℝ Set.univ (fun u => ext f (sT.mu + sT.A u)) := by
    have h1 := (hext.2.1.translate_right sT.mu).comp_linearMap (sT.A : Euc (m + 1) →ₗ[ℝ] Euc (m + 1))
    simp only [Set.preimage_univ] at h1
    exact h1
  have hKc : Convex ℝ K := by
    rw [hKeq]
    refine Convex.inter ?_ (convex_closedBall _ _)
    have h := hgc.convex_le l0
    simpa only [Set.mem_univ, true_and, Set.sep_univ] using h
  have hKcl : IsClosed K := by
    rw [hKeq]
    refine IsClosed.inter (isClosed_le ?_ continuous_const) isClosed_closedBall
    exact hext.2.2.1.continuous.comp (continuous_const.add sT.A.continuous)
  have hlevK : ∀ u ∈ K, φ (sT.mu + sT.A u) ≤ 2 / 5 * l0 := by
    intro u hu
    have h := ((hmemK u).1 hu).1
    show 2 / 5 * ext f _ ≤ _
    linarith
  -- the frame matrix and the Steiner point
  set U := cloudM (supportFn K) (frameState (m + 1)) with hU
  have hUs := frame_isSymmetric hKne hKR
  have hUp := frame_psd hKne hKR
  set σt := cloudGrad (supportFn K) (frameState (m + 1)) with hσt
  have hσK : σt ∈ K := cloudGrad_frame_mem hKne hKR hKc hKcl
  set σ' := sT.mu + sT.A σt with hσ'
  have hσ'K : ext f σ' ≤ l0 ∧ ‖σt‖ ≤ p.D1 := (hmemK σt).1 hσK
  -- (E1)
  have hE1 : gaussianWidth K (gam (m + 1)) ≤ trL U := gaussianWidth_le_trL hKne hKR
  -- (E2)
  have hS0 : ∀ y, (p.run φ (2 / 5) w z 0).S y = √dR • y := fun y => by
    rw [run_zero]; exact hb.init_S_apply y
  have hE2 : (1 - p.epsS) * trL U ≤
      trL ((ContinuousLinearMap.adjoint ((p.run φ (2 / 5) w z 0).S ∘L sT.A) ∘L
          ((p.run φ (2 / 5) w z 0).S ∘L sT.A)) ∘L U) +
        p.wRead * ∑ r ∈ Ico 1 T, trL (awQ φ (p.run φ (2 / 5) w z r) sT ∘L U) := by
    refine trL_comp_mono hUs hUp (Ico 1 T) _ (fun r => awQ φ (p.run φ (2 / 5) w z r) sT) fun x => ?_
    have h0 : ⟪x, (ContinuousLinearMap.adjoint ((p.run φ (2 / 5) w z 0).S ∘L sT.A) ∘L
        ((p.run φ (2 / 5) w z 0).S ∘L sT.A)) x⟫ = ‖(p.run φ (2 / 5) w z 0).S (sT.A x)‖ ^ 2 := by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        real_inner_self_eq_norm_sq]
    have hr : ∀ r, ⟪x, awQ φ (p.run φ (2 / 5) w z r) sT x⟫ =
        ⟪sT.A x, cloudHess φ (p.run φ (2 / 5) w z r) (sT.A x)⟫ := fun r => by
      rw [inner_awQ]
      exact ((hb.cloudM_run_facts hφc hφl r).2.2 (sT.A x)).symm
    rw [h0, Finset.sum_congr rfl fun r _ => hr r]
    have hq := (abs_le.1 (hS.2 T hTn (sT.A x))).2
    rw [hSAT] at hq
    simp only [qR] at hq
    linarith
  -- (E3)
  have hC0 : ‖(p.run φ (2 / 5) w z 0).S ∘L sT.A‖ ≤ √2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [ContinuousLinearMap.comp_apply, hS0, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc √dR * ‖sT.A x‖ ≤ √dR * (√2 * p.sig1 * ‖x‖) :=
          mul_le_mul_of_nonneg_left ((sT.A.le_opNorm x).trans
            (mul_le_mul_of_nonneg_right hAT (norm_nonneg _))) (Real.sqrt_nonneg _)
      _ = √2 * ‖x‖ * (√dR * p.sig1) := by ring
      _ = √2 * ‖x‖ := by rw [hsig, mul_one]
  have hRE : ∀ u ∈ K, ‖((p.run φ (2 / 5) w z 0).S ∘L sT.A) (u - sT.S (xo - sT.mu))‖ ≤ √dR * (2 + δ / 2) := by
    intro u hu
    have hu' := (hmemK u).1 hu
    have e1 : sT.A (u - sT.S (xo - sT.mu)) = (sT.mu + sT.A u) - xo := by
      rw [map_sub, hAST]; abel
    rw [ContinuousLinearMap.comp_apply, e1, hS0, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    calc ‖sT.mu + sT.A u - xo‖ ≤ ‖sT.mu + sT.A u‖ + ‖xo‖ := norm_sub_le _ _
      _ ≤ (1 + δ / 2) + 1 := add_le_add (hlev _ hu'.1) hxo1
      _ = 2 + δ / 2 := by ring
  have hE3 : trL ((ContinuousLinearMap.adjoint ((p.run φ (2 / 5) w z 0).S ∘L sT.A) ∘L
      ((p.run φ (2 / 5) w z 0).S ∘L sT.A)) ∘L U) ≤ √2 * (2 + δ / 2) * dR := by
    refine (trL_start_le hKne hKR hKc hKcl _ _ hRE).trans ?_
    calc √dR * (2 + δ / 2) * ‖(p.run φ (2 / 5) w z 0).S ∘L sT.A‖ * √((m + 1 : ℕ) : ℝ)
        ≤ √dR * (2 + δ / 2) * √2 * √dR := by gcongr
      _ = √2 * (2 + δ / 2) * (√dR * √dR) := by ring
      _ = √2 * (2 + δ / 2) * dR := by rw [hdd]
  -- (E4)
  set τb := awTail p N with hτb
  have hτb0 : 0 ≤ τb := by
    rw [hτb, awTail]
    have := rhoS_nonneg p
    positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hE4 : ∀ r ∈ Ico 1 T, trL (awQ φ (p.run φ (2 / 5) w z r) sT ∘L U) ≤ 2 * (N : ℝ) ^ 2 * √(rhoS p) *
      (2 / 5 * l0 - cloudMean φ (p.run φ (2 / 5) w z r) + trL (cloudM φ (p.run φ (2 / 5) w z r)) +
        ⟪cloudGrad φ (p.run φ (2 / 5) w z r), (p.run φ (2 / 5) w z r).mu - σ'⟫ + τb) := by
    intro r hr
    obtain ⟨hr1, hrT⟩ := Finset.mem_Ico.1 hr
    have hrn : r ≤ n := by omega
    set sr := p.run φ (2 / 5) w z r with hsr
    have hSAr : ∀ x, sr.S (sr.A x) = x := hb.run_SA φ (2 / 5) w z r
    have hASr : ∀ x, sr.A (sr.S x) = x := hb.run_AS φ (2 / 5) w z r
    have hWC := widthC_cloud hφl hφc sr sT hASr hSAr hKne hKc hKcl hKR (2 / 5 * l0) hlevK hN
    rw [← hσt, ← hσ'] at hWC
    have heq : awQ φ sr sT ∘L U =
        ContinuousLinearMap.adjoint (sr.S ∘L sT.A) ∘L cloudM φ sr ∘L (sr.S ∘L sT.A) ∘L U := rfl
    rw [heq]
    -- `τ_r ≥ 0`
    have hτ0 : 0 ≤ trL (ContinuousLinearMap.adjoint (sr.S ∘L sT.A) ∘L cloudM φ sr ∘L (sr.S ∘L sT.A) ∘L U) := by
      rw [← heq]
      refine trL_comp_nonneg hUs hUp fun x => ?_
      rw [inner_awQ]
      exact (hb.cloudM_run_facts hφc hφl r).2.1 _
    -- `‖S_r A_T‖ ≤ ϱ^{1/2}`
    have hCn : ‖sr.S ∘L sT.A‖ ≤ √(rhoS p) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
      have h := hS.1 r T (by omega) hTn (sT.A x)
      rw [hSAT] at h
      rw [ContinuousLinearMap.comp_apply]
      calc ‖sr.S (sT.A x)‖ = √(‖sr.S (sT.A x)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ √(rhoS p * ‖x‖ ^ 2) := Real.sqrt_le_sqrt h
        _ = √(rhoS p) * ‖x‖ := by rw [Real.sqrt_mul (rhoS_nonneg p), Real.sqrt_sq (norm_nonneg _)]
    -- `‖S_r A_T‖ > 0`
    have hCpos : 0 < ‖sr.S ∘L sT.A‖ := by
      set v : Euc (m + 1) := EuclideanSpace.single 0 1 with hv
      have hv1 : ‖v‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (m + 1))).1 0
      have hCv : (sr.S ∘L sT.A) (sT.S (sr.A v)) = v := by
        rw [ContinuousLinearMap.comp_apply, hAST, hSAr]
      have h1 : ‖v‖ ≤ ‖sr.S ∘L sT.A‖ * ‖sT.S (sr.A v)‖ := by
        calc ‖v‖ = ‖(sr.S ∘L sT.A) (sT.S (sr.A v))‖ := by rw [hCv]
          _ ≤ _ := (sr.S ∘L sT.A).le_opNorm _
      by_contra h0
      have h0' : ‖sr.S ∘L sT.A‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
      rw [h0', zero_mul, hv1] at h1
      linarith
    -- the tail
    have hAr : ‖sr.A‖ ≤ √2 * p.sig1 := hb.opNorm_A_le (hst.1 r hrn)
    have htail : (1 / 2) ^ N * (((‖sr.S ∘L sT.A‖ * (((1 : ℝ≥0) : ℝ) * ‖sr.A‖)) ^ 2 +
        ((⟨p.D1, hb.D1_pos.le⟩ : ℝ≥0) : ℝ) ^ 2) / 2) ≤ τb := by
      have eD : ((⟨p.D1, hb.D1_pos.le⟩ : ℝ≥0) : ℝ) = p.D1 := rfl
      rw [hτb, awTail, NNReal.coe_one, one_mul, eD]
      have h1 : ‖sr.S ∘L sT.A‖ * ‖sr.A‖ ≤ √(rhoS p) * (√2 * p.sig1) :=
        mul_le_mul hCn hAr (norm_nonneg _) (Real.sqrt_nonneg _)
      have h2 : (‖sr.S ∘L sT.A‖ * ‖sr.A‖) ^ 2 ≤ 2 * rhoS p := by
        calc (‖sr.S ∘L sT.A‖ * ‖sr.A‖) ^ 2 ≤ (√(rhoS p) * (√2 * p.sig1)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h1 2
          _ = rhoS p * 2 * p.sig1 ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (rhoS_nonneg p), Real.sq_sqrt (by norm_num)]; ring
          _ ≤ rhoS p * 2 * 1 := by
              have := rhoS_nonneg p
              gcongr
              exact pow_le_one₀ hsig0 hsig1
          _ = 2 * rhoS p := by ring
      have h3 : (0 : ℝ) ≤ (1 / 2) ^ N := by positivity
      calc (1 / 2) ^ N * (((‖sr.S ∘L sT.A‖ * ‖sr.A‖) ^ 2 + p.D1 ^ 2) / 2)
          ≤ (1 / 2) ^ N * ((2 * rhoS p + p.D1 ^ 2) / 2) := by gcongr
        _ = (1 / 2) ^ N * (2 * rhoS p + p.D1 ^ 2) / 2 := by ring
    -- assembling
    set β := 2 / 5 * l0 - cloudMean φ sr + trL (cloudM φ sr) + ⟪cloudGrad φ sr, sr.mu - σ'⟫ + τb with hβ
    have hWC' : trL (ContinuousLinearMap.adjoint (sr.S ∘L sT.A) ∘L cloudM φ sr ∘L (sr.S ∘L sT.A) ∘L U) ≤
        2 * (N : ℝ) ^ 2 * ‖sr.S ∘L sT.A‖ * β := by
      refine hWC.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [hβ]
      exact add_le_add le_rfl htail
    have hpos : 0 < 2 * (N : ℝ) ^ 2 * ‖sr.S ∘L sT.A‖ := by positivity
    have hβ0 : 0 ≤ β := (mul_nonneg_iff_of_pos_left hpos).1 (hτ0.trans hWC')
    calc _ ≤ 2 * (N : ℝ) ^ 2 * ‖sr.S ∘L sT.A‖ * β := hWC'
      _ ≤ 2 * (N : ℝ) ^ 2 * √(rhoS p) * β :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCn (by positivity)) hβ0
  -- (E5)
  have hCI := hC T hT σ' (by
    have e1 : σ' - sT.mu = sT.A σt := by rw [hσ']; abel
    rw [e1, hSAT]
    exact hσ'K.2)
  unfold CentreIneq at hCI
  have hD1sq : p.D1 ^ 2 = 2 * p.Fmax := Real.sq_sqrt (by have := hb.Fmax_pos; linarith)
  have hσn : dR / 2 * ‖σ'‖ ^ 2 ≤ dR + 16 * p.Fmax := by
    have hdep' : ‖sT.S (sT.mu - xo)‖ ≤ p.D1 := by
      rw [← norm_neg, ← map_neg, neg_sub]
      exact hdep.le
    have h1 : ‖σ' - xo‖ ≤ ‖sT.A‖ * (2 * p.D1) := by
      have e : σ' - xo = sT.A (sT.S (sT.mu - xo) + σt) := by rw [map_add, hAST, hσ']; abel
      rw [e]
      refine (sT.A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      calc ‖sT.S (sT.mu - xo) + σt‖ ≤ ‖sT.S (sT.mu - xo)‖ + ‖σt‖ := norm_add_le _ _
        _ ≤ p.D1 + p.D1 := add_le_add hdep' hσ'K.2
        _ = 2 * p.D1 := by ring
    have h2 : ‖sT.A‖ ^ 2 ≤ 2 / dR := by
      calc ‖sT.A‖ ^ 2 ≤ (√2 * p.sig1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hAT 2
        _ = 2 * p.sig1 ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
        _ = 2 / dR := by rw [hb.sig1_sq]; ring
    have h3 : ‖σ' - xo‖ ^ 2 ≤ 16 * p.Fmax / dR := by
      calc ‖σ' - xo‖ ^ 2 ≤ (‖sT.A‖ * (2 * p.D1)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = ‖sT.A‖ ^ 2 * (4 * p.D1 ^ 2) := by ring
        _ ≤ 2 / dR * (4 * p.D1 ^ 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = 16 * p.Fmax / dR := by rw [hD1sq]; ring
    have h4 : ‖σ'‖ ≤ ‖xo‖ + ‖σ' - xo‖ := by
      calc ‖σ'‖ = ‖xo + (σ' - xo)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have h5 : ‖σ'‖ ^ 2 ≤ 2 + 2 * (16 * p.Fmax / dR) := by
      have h6 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      have h7 : ‖xo‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hxo1
      have h8 := sq_nonneg (‖xo‖ - ‖σ' - xo‖)
      have e : (‖xo‖ + ‖σ' - xo‖) ^ 2 = 2 * ‖xo‖ ^ 2 + 2 * ‖σ' - xo‖ ^ 2 - (‖xo‖ - ‖σ' - xo‖) ^ 2 := by ring
      rw [e] at h6
      linarith
    calc dR / 2 * ‖σ'‖ ^ 2 ≤ dR / 2 * (2 + 2 * (16 * p.Fmax / dR)) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = dR + 16 * p.Fmax := by field_simp
  have hφσ' : φ σ' ≤ 2 / 5 * l0 := by
    show 2 / 5 * ext f σ' ≤ _
    linarith [hσ'K.1]
  have hφxo : φ xo = 2 / 5 * f xo := by
    show 2 / 5 * ext f xo = _
    rw [hexo]
  have hFr : ∀ r, 2 / 5 * f xo ≤ cloudMean φ (p.run φ (2 / 5) w z r) := fun r => by
    have h1 := le_cloudMean hφc hφl (p.run φ (2 / 5) w z r)
    have h2 := hxs (p.run φ (2 / 5) w z r).mu
    linarith
  have hTS := hb.trace_sum_le hφc hφl hst hS hT
  -- the sums
  set c : ℝ := ((Ico 1 T).card : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  have hcn : c ≤ p.n := by
    rw [hc, Nat.card_Ico]
    exact_mod_cast (by omega : T - 1 ≤ n)
  set SA := ∑ r ∈ Ico 1 T, ⟪cloudGrad φ (p.run φ (2 / 5) w z r), (p.run φ (2 / 5) w z r).mu - σ'⟫ with hSA
  set SM := ∑ r ∈ Ico 1 T, trL (cloudM φ (p.run φ (2 / 5) w z r)) with hSM
  set SF := ∑ r ∈ Ico 1 T, cloudMean φ (p.run φ (2 / 5) w z r) with hSF
  have hsumβ : ∑ r ∈ Ico 1 T, (2 / 5 * l0 - cloudMean φ (p.run φ (2 / 5) w z r) +
      trL (cloudM φ (p.run φ (2 / 5) w z r)) +
        ⟪cloudGrad φ (p.run φ (2 / 5) w z r), (p.run φ (2 / 5) w z r).mu - σ'⟫ + τb) =
      c * (2 / 5 * l0) - SF + SM + SA + c * τb := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc, hSA, hSM, hSF]
  have hCI' : p.eta / 2 * SA ≤ dR / 2 * ‖σ'‖ ^ 2 + xiCS p + p.eta / 2 * (2 * SM + c * φ σ' - SF) := by
    have e : ∑ t ∈ Ico 1 T, (2 * trL (cloudM φ (p.run φ (2 / 5) w z t)) + φ σ' -
        cloudMean φ (p.run φ (2 / 5) w z t)) = 2 * SM + c * φ σ' - SF := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc, hSM, hSF,
        Finset.mul_sum]
    rw [← e]
    exact hCI
  have hSF' : c * (2 / 5 * f xo) ≤ SF := by
    have h := Finset.sum_le_sum fun r (_ : r ∈ Ico 1 T) => hFr r
    rwa [Finset.sum_const, nsmul_eq_mul] at h
  have hE5 : p.wRead * ∑ r ∈ Ico 1 T, (2 / 5 * l0 - cloudMean φ (p.run φ (2 / 5) w z r) +
      trL (cloudM φ (p.run φ (2 / 5) w z r)) +
        ⟪cloudGrad φ (p.run φ (2 / 5) w z r), (p.run φ (2 / 5) w z r).mu - σ'⟫ + τb) ≤
      awBracket p N δ := by
    rw [hsumβ, awBracket, ← hτb]
    have h1 : p.wRead * SA ≤ p.lam / 4 * (dR / 2 * ‖σ'‖ ^ 2 + xiCS p) +
        p.wRead * (2 * SM + c * φ σ' - SF) := by
      have := mul_le_mul_of_nonneg_left hCI' (by positivity : (0 : ℝ) ≤ p.lam / 4)
      rw [hWe]
      linarith
    have h2 : p.lam / 4 * (dR / 2 * ‖σ'‖ ^ 2 + xiCS p) ≤ p.lam / 4 * (dR + 16 * p.Fmax + xiCS p) := by
      have : dR / 2 * ‖σ'‖ ^ 2 + xiCS p ≤ dR + 16 * p.Fmax + xiCS p := by linarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h3 : p.wRead * (c * (2 / 5 * f xo)) ≤ p.wRead * SF := mul_le_mul_of_nonneg_left hSF' hW0
    have h4 : p.wRead * (c * φ σ') ≤ p.wRead * (c * (2 / 5 * l0)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hφσ' hc0) hW0
    have h5 : p.wRead * (c * (4 / 5 * δ)) ≤ p.wRead * (p.n * (4 / 5 * δ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcn (by positivity)) hW0
    have h6 : p.wRead * (c * τb) ≤ p.wRead * (p.n * τb) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcn hτb0) hW0
    have h7 : p.wRead * SM ≤ cLD p * (dR * log ((1 + p.epsS) * p.SigInvMax / dR ^ 2)) := hTS
    have e1 : p.wRead * (c * (4 / 5 * δ)) = p.wRead * (c * (2 / 5 * l0)) * 2 - p.wRead * (c * (2 / 5 * f xo)) * 2 := by
      rw [hδ]; ring
    rw [← hdR_def]
    linarith
  -- the chain
  have hsum4 : p.wRead * ∑ r ∈ Ico 1 T, trL (awQ φ (p.run φ (2 / 5) w z r) sT ∘L U) ≤
      2 * (N : ℝ) ^ 2 * √(rhoS p) * awBracket p N δ := by
    calc p.wRead * ∑ r ∈ Ico 1 T, trL (awQ φ (p.run φ (2 / 5) w z r) sT ∘L U)
        ≤ p.wRead * ∑ r ∈ Ico 1 T, 2 * (N : ℝ) ^ 2 * √(rhoS p) *
          (2 / 5 * l0 - cloudMean φ (p.run φ (2 / 5) w z r) + trL (cloudM φ (p.run φ (2 / 5) w z r)) +
            ⟪cloudGrad φ (p.run φ (2 / 5) w z r), (p.run φ (2 / 5) w z r).mu - σ'⟫ + τb) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hE4) hW0
      _ = 2 * (N : ℝ) ^ 2 * √(rhoS p) * (p.wRead * ∑ r ∈ Ico 1 T,
          (2 / 5 * l0 - cloudMean φ (p.run φ (2 / 5) w z r) + trL (cloudM φ (p.run φ (2 / 5) w z r)) +
            ⟪cloudGrad φ (p.run φ (2 / 5) w z r), (p.run φ (2 / 5) w z r).mu - σ'⟫ + τb)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 2 * (N : ℝ) ^ 2 * √(rhoS p) * awBracket p N δ :=
          mul_le_mul_of_nonneg_left hE5 (by positivity)
  have hε0 : 0 ≤ 1 - p.epsS := by linarith
  calc (1 - p.epsS) * gaussianWidth K (gam (m + 1)) ≤ (1 - p.epsS) * trL U :=
        mul_le_mul_of_nonneg_left hE1 hε0
    _ ≤ _ := hE2
    _ ≤ √2 * (2 + δ / 2) * dR + 2 * (N : ℝ) ^ 2 * √(rhoS p) * awBracket p N δ := add_le_add hE3 hsum4
    _ = awBound p N δ := by rw [awBound]

end Blk

end BcoDim.Width
