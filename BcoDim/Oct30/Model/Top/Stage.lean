/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Model.Top.Run
public import BcoDim.Oct30.Model.Top.TopBill
public import BcoDim.Oct30.Interfaces.Count.OctF
public import BcoDim.Oct30.Count.SmoothedFacts
public import BcoDim.Oct30.Count.AnchorConst

@[expose] public section

/-!
# The top octave

`StageRangeBound` of Model/Top/Ranges.lean from link 1 (`Link1N`), Lemma 4.8 of the paper (`Frame2N`),
Lemma 7.7 of the paper (`FaLeaderN3`), Theorem 6.3 of the paper (`OctFParamN`), link 3 (`LemmaStageN`) and
Lemma 5.2 of the paper (`LemmaSmoothPhi`), given
the facts of large `D` collected in `TopAsympAt` (Model/Top/TopBill.lean).

The stage of the top octave is the exit (`exitStage`, Model/Top/Exit.lean) of the run `runM` (Model/Top/Run.lean):
link 1 from `retr c` at level `h₁ = κ G/80`, the level `λ_t` read from the first cloud, Lemma 4.8 of the paper at
level `h₂` and gauge radius `1.1 D₁`, then Theorem 6.3 of the paper at the parameters `topP` with link 3's stage and
the oracle of Lemma 7.7 of the paper,
the parameter `θ = (fr₁, λ_t, fr)` in its input. Every phase runs at confidence `δ = G/D⁶`.

* The good sets: `goodT1` (link 1 passes its checks and (1a) to (1c) hold), the window `lvWin` of the level,
  `goodT3` (the good event of Lemma 4.8 of the paper and its every-path facts). On them the hypotheses of
  Lemma 7.7 of the paper hold (`faHyp_of`), and Theorem 6.3 of the paper applies (`oct_at`).
* `run_fail_cost`: the run misses `0.46 G` with probability at most `4/5` and bills at most `topRunR`.
* `stageRange_of_asymp`: with the exit, `StageRangeBound`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal RealInnerProductSpace

namespace BcoDim.Oct30.TopOct

open BcoDim.Oct30.Anchor BcoDim.Oct30.Count BcoDim.Oct30.Level

variable {D : ℕ}

/-! ### Every-path facts -/

/-- The output law gives probability zero to the complement of a measurable set that holds every output. -/
lemma olawN_compl_eq_zero {X ι α : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace α]
    (M : Machine X ι α) {S : Set α} (hS : MeasurableSet S) {ℓ : X → ℝ} (hℓ : Measurable ℓ) {i : ι}
    (h : ∀ (ω : M.Ω) (z : ℕ → ℝ), M.out (M.final ℓ (M.init i ω) z) ∈ S) (N : NoiseSeq) :
    M.olawN N ℓ i Sᶜ = 0 := by
  unfold Machine.olawN
  rw [Measure.map_apply (M.measurable_out_final hℓ i) hS.compl]
  have e : (fun p : M.Ω × (ℕ → ℝ) => M.out (M.final ℓ (M.init i p.1) p.2)) ⁻¹' Sᶜ = ∅ := by
    ext p
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
    exact h p.1 p.2
  rw [e, measure_empty]

lemma compl_and_subset {α : Type} (P Q : α → Prop) :
    {x | P x ∧ Q x}ᶜ ⊆ {x | ¬ P x} ∪ {x | ¬ Q x} := by
  intro x hx
  by_cases hp : P x
  · exact Or.inr fun hq => hx ⟨hp, hq⟩
  · exact Or.inl hp

/-- The second frames that pass the every-path checks of Lemma 4.8 of the paper form a closed set. -/
lemma isClosed_frame2PathOK (r : ℝ) (fr₁ : LinkFrame D) :
    IsClosed {fr : LinkFrame D | Frame2PathOK r fr₁ fr} := by
  have hg : Continuous fun y : Euc D => ellGauge r fr₁.2.2 y := by
    unfold ellGauge
    exact Real.continuous_sqrt.comp
      (((continuous_norm.pow 2).div_const _).add (((fr₁.2.2.continuous.norm).pow 2).div_const _))
  have h1 : IsClosed {fr : LinkFrame D | fr.2.2.comp fr.2.1 = ContinuousLinearMap.id ℝ (Euc D)} :=
    isClosed_eq (continuous_snd.snd.clm_comp continuous_snd.fst) continuous_const
  have h2 : IsClosed {fr : LinkFrame D | fr.2.1.comp fr.2.2 = ContinuousLinearMap.id ℝ (Euc D)} :=
    isClosed_eq (continuous_snd.fst.clm_comp continuous_snd.snd) continuous_const
  have h3 : IsClosed {fr : LinkFrame D | ∀ y : Euc D, ellGauge r fr₁.2.2 (fr.2.1 y) ≤ √(2 / (D : ℝ)) * ‖y‖} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun y =>
      isClosed_le (hg.comp (continuous_snd.fst.clm_apply continuous_const)) continuous_const
  have e : {fr : LinkFrame D | Frame2PathOK r fr₁ fr} =
      {fr : LinkFrame D | fr.2.2.comp fr.2.1 = ContinuousLinearMap.id ℝ (Euc D)} ∩
        ({fr : LinkFrame D | fr.2.1.comp fr.2.2 = ContinuousLinearMap.id ℝ (Euc D)} ∩
          {fr : LinkFrame D | ∀ y : Euc D, ellGauge r fr₁.2.2 (fr.2.1 y) ≤ √(2 / (D : ℝ)) * ‖y‖}) := by
    ext fr
    rfl
  rw [e]
  exact h1.inter (h2.inter h3)

/-! ### The good sets and the failure of each phase -/

/-- The good set of link 1: the checks of Rule STOP and (1a) to (1c). -/
def goodT1 (k : LGConst) (C : ℝ) (a : ℕ) (h : ℝ) (f : Euc D → ℝ) (xo v : Euc D) : Set (LinkFrame D) :=
  {fr | LinkFrameOK k h fr ∧ Link1Good k C a h f xo v fr}

/-- The good set of Lemma 4.8 of the paper: (2a) to (2c) and the every-path facts. -/
def goodT3 (k : LGConst) (C : ℝ) (a : ℕ) (h₂ r : ℝ) (f : Euc D → ℝ) (xo : Euc D) (fr₁ : LinkFrame D) :
    Set (LinkFrame D) :=
  {fr | Frame2Good k C a h₂ r fr₁ f xo fr ∧ Frame2PathOK r fr₁ fr}

variable {k : LGConst} {C : ℝ} {a : ℕ} {f : Euc D → ℝ} {xo : Euc D} {N : NoiseSeq}

/-- Link 1 leaves its good set with the probability of its bad event. -/
lemma link1_bad (hℓ : Measurable (physOracle f)) {L : Machine (Euc D) (Euc D) (LinkFrame D)} {h : ℝ} {v : Euc D}
    {p : ℝ}
    (hok : ∀ (ℓ : Euc D → ℝ) (v : Euc D) (ω : L.Ω) (z : ℕ → ℝ), LinkFrameOK k h (L.out (L.final ℓ (L.init v ω) z)))
    (hgood : L.olawN N (physOracle f) v {fr | ¬ Link1Good k C a h f xo v fr} ≤ ENNReal.ofReal p) :
    L.olawN N (physOracle f) v (goodT1 k C a h f xo v)ᶜ ≤ ENNReal.ofReal p := by
  have h0 : L.olawN N (physOracle f) v {fr | ¬ LinkFrameOK k h fr} = 0 :=
    olawN_compl_eq_zero L (S := {fr | LinkFrameOK k h fr}) (isClosed_linkFrameOK k h).measurableSet hℓ
      (fun ω z => hok (physOracle f) v ω z) N
  calc L.olawN N (physOracle f) v (goodT1 k C a h f xo v)ᶜ
      ≤ L.olawN N (physOracle f) v ({fr | ¬ LinkFrameOK k h fr} ∪ {fr | ¬ Link1Good k C a h f xo v fr}) :=
        measure_mono (compl_and_subset _ _)
    _ ≤ _ := measure_union_le _ _
    _ ≤ 0 + ENNReal.ofReal p := by rw [h0]; exact add_le_add le_rfl hgood
    _ = _ := zero_add _

/-- Lemma 4.8 of the paper leaves its good set with the probability of its bad event. -/
lemma frame2_bad (hℓ : Measurable (physOracle f)) {F2 : Machine (Euc D) (LinkFrame D) (LinkFrame D)} {h₂ r : ℝ}
    {fr₁ : LinkFrame D} {p : ℝ}
    (hok : ∀ (ℓ : Euc D → ℝ) (fr₁ : LinkFrame D) (ω : F2.Ω) (z : ℕ → ℝ),
      Frame2PathOK r fr₁ (F2.out (F2.final ℓ (F2.init fr₁ ω) z)))
    (hgood : F2.olawN N (physOracle f) fr₁ {fr | ¬ Frame2Good k C a h₂ r fr₁ f xo fr} ≤ ENNReal.ofReal p) :
    F2.olawN N (physOracle f) fr₁ (goodT3 k C a h₂ r f xo fr₁)ᶜ ≤ ENNReal.ofReal p := by
  have h0 : F2.olawN N (physOracle f) fr₁ {fr | ¬ Frame2PathOK r fr₁ fr} = 0 :=
    olawN_compl_eq_zero F2 (S := {fr | Frame2PathOK r fr₁ fr}) (isClosed_frame2PathOK r fr₁).measurableSet hℓ
      (fun ω z => hok (physOracle f) fr₁ ω z) N
  calc F2.olawN N (physOracle f) fr₁ (goodT3 k C a h₂ r f xo fr₁)ᶜ
      ≤ F2.olawN N (physOracle f) fr₁ ({fr | ¬ Frame2Good k C a h₂ r fr₁ f xo fr} ∪
          {fr | ¬ Frame2PathOK r fr₁ fr}) :=
        measure_mono (compl_and_subset _ _)
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal p + 0 := by rw [h0]; exact add_le_add hgood le_rfl
    _ = _ := add_zero _

/-- The level leaves its window with probability at most `δ`, after `⌈32 log(4/δ)/h²⌉` reads, for `D ≥ 13`. -/
lemma level_bad (hN : N ∈ noiseN3) (hf : f ∈ LossB D) (hD : 13 ≤ D) {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (hδ1 : δ < 1) (c : Euc D) {fr₁ : LinkFrame D} (hok : LinkFrameOK k h fr₁) :
    (levelM D ⌈32 * log (4 / δ) / h ^ 2⌉₊ h).olawN N (physOracle f) (c, fr₁) (lvWin f h fr₁)ᶜ ≤
      ENNReal.ofReal δ := by
  set Nr := ⌈32 * log (4 / δ) / h ^ 2⌉₊ with hNr
  have hD1 : 1 ≤ D := by omega
  have hA : ‖fr₁.2.1‖ ≤ √(2 / (D : ℝ)) :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (linkFrameOK_norm_A_le hok)
  have hlog : 0 < log (4 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  have hNr0 : 0 < Nr := Nat.ceil_pos.2 (by positivity)
  have hNrge : 32 * log (4 / δ) / h ^ 2 ≤ Nr := Nat.le_ceil _
  have hx : log (4 / δ) ≤ Nr * h ^ 2 / 32 := by
    rw [div_le_iff₀ (by positivity)] at hNrge
    linarith
  have e1 : exp (-(Nr * h ^ 2 / 32)) ≤ δ / 4 := by
    calc exp (-(Nr * h ^ 2 / 32)) ≤ exp (-log (4 / δ)) := Real.exp_le_exp.2 (by linarith)
      _ = δ / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have e2 : exp (-(Nr * h ^ 2 * D / 400)) ≤ δ / 4 := by
    refine le_trans (Real.exp_le_exp.2 ?_) e1
    have : (13 : ℝ) ≤ D := by exact_mod_cast hD
    have : 0 ≤ (Nr : ℝ) * h ^ 2 := by positivity
    nlinarith
  calc (levelM D Nr h).olawN N (physOracle f) (c, fr₁) (lvWin f h fr₁)ᶜ
      ≤ 2 * ENNReal.ofReal (exp (-(Nr * h ^ 2 * D / 400))) + 2 * ENNReal.ofReal (exp (-(Nr * h ^ 2 / 32))) :=
        levelM_olawN_bad hN hf hD1 hNr0 hh.le (c, fr₁) hA
    _ ≤ 2 * ENNReal.ofReal (δ / 4) + 2 * ENNReal.ofReal (δ / 4) := by gcongr
    _ = ENNReal.ofReal δ := by
        have e : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
        rw [e, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-! ### The `ρ` of the two anchors -/

/-- `η n Δ/F_max ≤ (c_η/(C_D C_F)) (C_hor^{1/2} log⁴(2d/h)/h + 1) Δ'` for `0 ≤ Δ ≤ Δ'`. -/
lemma rho_le_of (hk : k.Valid) (hH : k.HorizonOK) (hd : 1 ≤ D) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {Δ Δm : ℝ}
    (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ Δm) :
    (anchorPar k D (anchorHorizon k D h)).eta * anchorHorizon k D h * Δ /
        (anchorPar k D (anchorHorizon k D h)).Fmax ≤
      k.ceta / (k.CD * k.CF) * (√k.Chor * log (2 * D / h) ^ 4 / h + 1) * Δm := by
  have hE := eta_horizon_div_Fmax_le hk hd hh hh1 (hH D hd h hh hh1).1
  have hce := hk.pos.1
  have hCF : 0 < k.CF := by linarith [hk.pos.2.2]
  have hCD : 0 < k.CD := by linarith [hk.R2]
  have hY : 0 ≤ k.ceta / (k.CD * k.CF) * (√k.Chor * log (2 * D / h) ^ 4 / h + 1) := by positivity
  calc (anchorPar k D (anchorHorizon k D h)).eta * anchorHorizon k D h * Δ /
        (anchorPar k D (anchorHorizon k D h)).Fmax
      = (anchorPar k D (anchorHorizon k D h)).eta * anchorHorizon k D h /
          (anchorPar k D (anchorHorizon k D h)).Fmax * Δ := by ring
    _ ≤ k.ceta / (k.CD * k.CF) * (√k.Chor * log (2 * D / h) ^ 4 / h + 1) * Δ :=
        mul_le_mul_of_nonneg_right hE hΔ0
    _ ≤ _ := mul_le_mul_of_nonneg_left hΔ hY

variable {G : ℝ}

/-- `ρ_{retr c} ≤ 1` at the top. -/
lemma linkRho_top_le (hk : k.Valid) (hH : k.HorizonOK) (hD : 1 ≤ D) (hG : 0 < G)
    (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) (hf : f ∈ LossB D) (hxo : xo ∈ Metric.closedBall (0 : Euc D) 1)
    (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) {c : Euc D} (hc : f (retr c) ≤ f xo + G)
    (hrho : k.ceta / (k.CD * k.CF) * (√k.Chor * log (2 * D / topH1 D G) ^ 4 / topH1 D G + 1) * (2 / 5 * G) ≤ 1) :
    linkRho k (topH1 D G) f xo (retr c) ≤ 1 := by
  obtain ⟨-, hh1⟩ := topH1_bounds hD hG hGD
  have hh0 := topH1_pos hD hG
  have e1 : ext f (retr c) = f (retr c) := LossB.ext_eq_of_mem hf (retr_mem c)
  have e2 : ext f xo = f xo := LossB.ext_eq_of_mem hf hxo
  have h0 : f xo ≤ f (retr c) := hmin _ (retr_mem c)
  unfold linkRho anchorLoss
  rw [e1, e2]
  refine le_trans (rho_le_of hk hH hD hh0 (by linarith) (Δm := 2 / 5 * G) (by nlinarith) (by nlinarith)) hrho

/-- The norm of the first centre: `‖m₁‖ ≤ 1 + h₁` on the good event of link 1. -/
lemma norm_m1_le_of (hf : f ∈ LossB D) (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x)
    (hG : 0 < G) {fr₁ : LinkFrame D} {v : Euc D} (h1 : fr₁ ∈ goodT1 k C a (topH1 D G) f xo v) :
    ‖fr₁.1‖ ≤ 1 + topH1 D G := by
  have hJ : ext f fr₁.1 ≤ ∫ w, ext f (fr₁.1 + fr₁.2.1 w) ∂(gam D) :=
    ext_m1_le_mean (θ := (fr₁, 0, fr₁)) hf
  have hm := h1.2.1
  have hh : 0 ≤ topH1 D G := topH1_nonneg hG
  rcases le_or_gt ‖fr₁.1‖ 1 with hm1 | hm1
  · linarith
  · have h4 := (radialExtFacts D f hf).2.2.2 fr₁.1 hm1.le
    have hge := hmin (retr fr₁.1) (retr_mem fr₁.1)
    linarith

/-- The gauge of `x° - m₁` at radius `1.1 D₁` is at most `1` on the good event of link 1. -/
lemma ellGauge_top_le (hk : k.Valid) (hD : 1 ≤ D) (hf : f ∈ LossB D) (hxo : xo ∈ Metric.closedBall (0 : Euc D) 1)
    (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) (hG : 0 < G)
    (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) {fr₁ : LinkFrame D} {v : Euc D}
    (h1 : fr₁ ∈ goodT1 k C a (topH1 D G) f xo v) :
    ellGauge (1.1 * topD1 k D G) fr₁.2.2 (xo - fr₁.1) ≤ 1 := by
  have hD1 := topD1_pos hk hD G
  have hm := norm_m1_le_of hf hmin hG h1
  obtain ⟨-, hh1⟩ := topH1_bounds hD hG hGD
  have hxo1 : ‖xo‖ ≤ 1 := mem_closedBall_zero_iff.1 hxo
  have hy : ‖xo - fr₁.1‖ ≤ 2.0125 := by
    calc ‖xo - fr₁.1‖ ≤ ‖xo‖ + ‖fr₁.1‖ := norm_sub_le _ _
      _ ≤ 2.0125 := by linarith
  have hS : ‖fr₁.2.2 (xo - fr₁.1)‖ ≤ topD1 k D G := h1.2.2.1
  unfold ellGauge
  rw [Real.sqrt_le_one]
  have t1 : ‖xo - fr₁.1‖ ^ 2 / 18 ≤ 2.0125 ^ 2 / 18 := by
    gcongr
  have t2 : ‖fr₁.2.2 (xo - fr₁.1)‖ ^ 2 / (2 * (1.1 * topD1 k D G) ^ 2) ≤ 1 / 2.42 := by
    rw [div_le_iff₀ (by positivity)]
    have : ‖fr₁.2.2 (xo - fr₁.1)‖ ^ 2 ≤ topD1 k D G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hS 2
    nlinarith
  norm_num at t1 t2 ⊢
  linarith


/-! ### The hypotheses of Lemma 7.7 of the paper and the octave at `θ` -/

/-- `ρ₁ ≤ 1/100` on the good event of link 1, since `e(m₁) - f(x°) ≤ 2 h₁` there. -/
lemma frame2Rho_top_le (hk : k.Valid) (hH : k.HorizonOK) (hD : 1 ≤ D) (hG : 0 < G)
    (hf : f ∈ LossB D) (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) (h2le : topH2 D G ≤ 1 / 10)
    (hrho2 : k.ceta / (k.CD * k.CF) * (√k.Chor * log (2 * D / topH2 D G) ^ 4 / topH2 D G + 1) *
      (2 / 5 * (2 * topH1 D G / frameCE)) ≤ 1 / 100)
    {fr₁ : LinkFrame D} {v : Euc D} (h1 : fr₁ ∈ goodT1 k C a (topH1 D G) f xo v) :
    frame2Rho k (topH2 D G) f xo fr₁.1 ≤ 1 / 100 := by
  have hh2 := topH2_pos hD hG
  have hJ : ext f fr₁.1 ≤ ∫ w, ext f (fr₁.1 + fr₁.2.1 w) ∂(gam D) := ext_m1_le_mean (θ := (fr₁, 0, fr₁)) hf
  have hm := h1.2.1
  have h0 : f xo ≤ ext f fr₁.1 := (hmin _ (retr_mem fr₁.1)).trans (le_ext f fr₁.1)
  have hcE := frameCE_bounds'.1
  unfold frame2Rho
  refine le_trans (rho_le_of hk hH hD hh2 (by linarith) (Δm := 2 / 5 * (2 * topH1 D G / frameCE)) ?_ ?_) hrho2
  · have : 0 ≤ (ext f fr₁.1 - f xo) / frameCE := div_nonneg (by linarith) (by linarith)
    positivity
  · have : (ext f fr₁.1 - f xo) / frameCE ≤ 2 * topH1 D G / frameCE :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    linarith

/-- On the good sets, the hypotheses of Lemma 7.7 of the paper hold at `θ = (fr₁, λ_t, fr)`. -/
lemma faHyp_of (hk : k.Valid) (hH : k.HorizonOK) (hD : 1 ≤ D) (hG : 0 < G)
    (hf : f ∈ LossB D) (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) (h2le : topH2 D G ≤ 1 / 10)
    (hrho2 : k.ceta / (k.CD * k.CF) * (√k.Chor * log (2 * D / topH2 D G) ^ 4 / topH2 D G + 1) *
      (2 / 5 * (2 * topH1 D G / frameCE)) ≤ 1 / 100)
    {fr₁ : LinkFrame D} {l : ℝ} {fr : LinkFrame D} {v : Euc D}
    (h1 : fr₁ ∈ goodT1 k C a (topH1 D G) f xo v) (h2 : l ∈ lvWin f (topH1 D G) fr₁)
    (h3 : fr ∈ goodT3 k C a (topH2 D G) (1.1 * topD1 k D G) f xo fr₁) :
    FaLeaderHyp k C a G f xo (fr₁, l, fr) where
  inv := ⟨h1.1.2.1, h1.1.2.2⟩
  stop := h1.1.1.1
  mean := by have := h1.2.1; linarith
  depth := h1.2.2.1
  level := h2
  rho := frame2Rho_top_le hk hH hD hG hf hmin h2le hrho2 h1
  frame2 := h3.1
  path2 := h3.2

/-- The conclusion of Theorem 6.3 of the paper (`OctFParamN`) for the machine `M` of the stage `St` and the
oracle `O`. -/
def OctMSpec (P : OctParams) (St : Machine (Euc D) (TopParam D × Euc D) (Euc D))
    (O : Machine (Euc D) (TopParam D × Euc D) (Bool × Euc D))
    (M : Machine (Euc D) (TopParam D × (Euc D × Euc D)) (Euc D)) : Prop :=
  ∀ (θ : TopParam D) (φ : Euc D → ℝ) (ψs : ℝ) (v x0 w0 : Euc D) (Kout Dir : Set (Euc D)) (pst δL : ℝ) (co : ℝ≥0∞),
    Regime P →
    OctFrame P φ ψs v x0 Kout →
    SmoothPhiAt P (smoothed φ P.s) ψs →
    StageSpecN P pst φ ψs Kout (St.comap (Prod.mk θ) measurable_prodMk_left) →
    ThresholdOracleN P 2 δL φ v Kout Dir (O.comap (Prod.mk θ) measurable_prodMk_left) →
    (∀ g : Euc D, ⟪x0, g⟫ = 0 → ⟪w0, g⟫ = 0 → g ∈ Dir) →
    (∀ N ∈ noiseN3, ∀ g : Euc D, O.ecostN N φ (octBill φ ψs) (θ, g) ≤ co) →
    ∀ N ∈ noiseN3,
    (∀ a : ℝ, 0 < a → M.olawN N φ (θ, (w0, x0)) {x | a * P.G < φ x - ψs} ≤
        P.K * ENNReal.ofReal pst + P.Ntot * ENNReal.ofReal δL + ENNReal.ofReal (0.34 / a)) ∧
    M.ecostN N φ (octBill φ ψs) (θ, (w0, x0)) ≤
      P.K * ((stagePlaysN P : ℝ≥0∞) * ENNReal.ofReal (5 * P.G)) +
        P.K * ((stagePlaysN P : ℝ≥0∞) * ENNReal.ofReal (P.G * (1 + 908 * (P.D / P.R) ^ 2))) *
          min 1 (P.K * ENNReal.ofReal pst + P.Ntot * ENNReal.ofReal δL) +
        P.Ntot * co + ENNReal.ofReal (0.64 * P.G * (⌈100 * P.C0 * P.κ ^ 2 * P.R ^ 2 * P.n / P.G ^ 2⌉₊ : ℕ)) +
        ENNReal.ofReal (P.G * (⌈100 * P.C0 * P.κ ^ 2 * P.R ^ 2 * P.n / P.G ^ 2⌉₊ : ℕ) *
            (0.07 + 91 * (P.D / P.R) ^ 2)) *
          min 1 (P.K * ENNReal.ofReal pst + P.Ntot * ENNReal.ofReal δL)

lemma nat_mul_ofReal (n : ℕ) (b : ℝ) : (n : ℝ≥0∞) * ENNReal.ofReal b = ENNReal.ofReal (n * b) := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

/-- The bill of Theorem 6.3 of the paper is at most its real form `octBillR`. -/
lemma octBill_le {P : OctParams} (hG : 0 ≤ P.G) {pst δL cor : ℝ} (hp : 0 ≤ pst) (hδ : 0 ≤ δL) (hc : 0 ≤ cor) :
    (P.K : ℝ≥0∞) * ((stagePlaysN P : ℝ≥0∞) * ENNReal.ofReal (5 * P.G)) +
        P.K * ((stagePlaysN P : ℝ≥0∞) * ENNReal.ofReal (P.G * (1 + 908 * (P.D / P.R) ^ 2))) *
          min 1 (P.K * ENNReal.ofReal pst + P.Ntot * ENNReal.ofReal δL) +
        P.Ntot * ENNReal.ofReal cor +
        ENNReal.ofReal (0.64 * P.G * (⌈100 * P.C0 * P.κ ^ 2 * P.R ^ 2 * P.n / P.G ^ 2⌉₊ : ℕ)) +
        ENNReal.ofReal (P.G * (⌈100 * P.C0 * P.κ ^ 2 * P.R ^ 2 * P.n / P.G ^ 2⌉₊ : ℕ) *
            (0.07 + 91 * (P.D / P.R) ^ 2)) *
          min 1 (P.K * ENNReal.ofReal pst + P.Ntot * ENNReal.ofReal δL) ≤
      ENNReal.ofReal (octBillR P pst δL cor) := by
  have hT : (0 : ℝ) ≤ (⌈100 * P.C0 * P.κ ^ 2 * P.R ^ 2 * P.n / P.G ^ 2⌉₊ : ℕ) := Nat.cast_nonneg _
  have hx : min 1 ((P.K : ℝ≥0∞) * ENNReal.ofReal pst + P.Ntot * ENNReal.ofReal δL) ≤
      ENNReal.ofReal (P.K * pst + P.Ntot * δL) := by
    refine (min_le_right _ _).trans (le_of_eq ?_)
    rw [nat_mul_ofReal, nat_mul_ofReal, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hDR : 0 ≤ (P.D / P.R) ^ 2 := sq_nonneg _
  have e1 : (P.K : ℝ≥0∞) * ((stagePlaysN P : ℝ≥0∞) * ENNReal.ofReal (5 * P.G)) =
      ENNReal.ofReal (P.K * ((stagePlaysN P : ℝ) * (5 * P.G))) := by
    rw [nat_mul_ofReal, nat_mul_ofReal]
  have e2 : (P.K : ℝ≥0∞) * ((stagePlaysN P : ℝ≥0∞) * ENNReal.ofReal (P.G * (1 + 908 * (P.D / P.R) ^ 2))) =
      ENNReal.ofReal (P.K * ((stagePlaysN P : ℝ) * (P.G * (1 + 908 * (P.D / P.R) ^ 2)))) := by
    rw [nat_mul_ofReal, nat_mul_ofReal]
  have e3 : (P.Ntot : ℝ≥0∞) * ENNReal.ofReal cor = ENNReal.ofReal (P.Ntot * cor) := nat_mul_ofReal _ _
  rw [e1, e2, e3]
  calc _ ≤ ENNReal.ofReal (P.K * ((stagePlaysN P : ℝ) * (5 * P.G))) +
        ENNReal.ofReal (P.K * ((stagePlaysN P : ℝ) * (P.G * (1 + 908 * (P.D / P.R) ^ 2)))) *
          ENNReal.ofReal (P.K * pst + P.Ntot * δL) +
        ENNReal.ofReal (P.Ntot * cor) +
        ENNReal.ofReal (0.64 * P.G * (⌈100 * P.C0 * P.κ ^ 2 * P.R ^ 2 * P.n / P.G ^ 2⌉₊ : ℕ)) +
        ENNReal.ofReal (P.G * (⌈100 * P.C0 * P.κ ^ 2 * P.R ^ 2 * P.n / P.G ^ 2⌉₊ : ℕ) *
            (0.07 + 91 * (P.D / P.R) ^ 2)) *
          ENNReal.ofReal (P.K * pst + P.Ntot * δL) := by
        gcongr
    _ = ENNReal.ofReal (octBillR P pst δL cor) := by
        unfold octBillR finTR
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- **The octave at `θ = (fr₁, λ_t, fr)`**: on the good sets, Theorem 6.3 of the paper applies at the top
parameters, with link 3's stage and the oracle of Lemma 7.7 of the paper. -/
theorem oct_at (hk : k.Valid) (hH : k.HorizonOK) (hD : 1 ≤ D) (hG : 0 < G) (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ)))
    (hf : f ∈ LossB D) (hxo : xo ∈ Metric.closedBall (0 : Euc D) 1)
    (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) {c : Euc D} (hc : f (retr c) ≤ f xo + G)
    (hreg : Regime (topP k C a D G)) (hSm : LemmaSmoothPhi)
    (hrho1 : linkRho k (topH1 D G) f xo (retr c) ≤ 1)
    (hrho2 : k.ceta / (k.CD * k.CF) * (√k.Chor * log (2 * D / topH2 D G) ^ 4 / topH2 D G + 1) *
      (2 / 5 * (2 * topH1 D G / frameCE)) ≤ 1 / 100) (h2le : topH2 D G ≤ 1 / 10)
    {St : Machine (Euc D) (Euc D) (Euc D)}
    (hSt : ∀ (φ : Euc D → ℝ) (ψs : ℝ) (Kout : Set (Euc D)), StageFrame (topP k C a D G) φ ψs Kout →
      StageSpecN (topP k C a D G) (topPst k C a D G) φ ψs Kout St)
    {O : Machine (Euc D) (TopParam D × Euc D) (Bool × Euc D)} {δL cor : ℝ} (hδL : 0 ≤ δL) (hcor : 0 ≤ cor)
    (hO : ∀ θ : TopParam D, FaLeaderHyp k C a G f xo θ →
      ThresholdOracleN (topP k C a D G) 2 δL (topLoss f θ) (topComp xo θ) (topKout k G f θ) (topDir θ)
          (O.comap (Prod.mk θ) measurable_prodMk_left) ∧
        ∀ N ∈ noiseN3, ∀ g : Euc D, O.ecostN N (topLoss f θ) (octBill (topLoss f θ) (f xo)) (θ, g) ≤
          ENNReal.ofReal cor)
    {M : Machine (Euc D) (TopParam D × (Euc D × Euc D)) (Euc D)}
    (hM : OctMSpec (topP k C a D G) (St.comap Prod.snd measurable_snd) O M)
    {fr₁ : LinkFrame D} {l : ℝ} {fr : LinkFrame D}
    (h1 : fr₁ ∈ goodT1 k C a (topH1 D G) f xo (retr c)) (h2 : l ∈ lvWin f (topH1 D G) fr₁)
    (h3 : fr ∈ goodT3 k C a (topH2 D G) (1.1 * topD1 k D G) f xo fr₁) (hN : N ∈ noiseN3) :
    (∀ a' : ℝ, 0 < a' →
      M.olawN N (topLoss f (fr₁, l, fr)) ((fr₁, l, fr), (fr₁.2.2 (fr.1 - fr₁.1), topX0 D (fr₁, l, fr) c))
          {x | a' * G < topLoss f (fr₁, l, fr) x - f xo} ≤
        (topP k C a D G).K * ENNReal.ofReal (topPst k C a D G) + (topP k C a D G).Ntot * ENNReal.ofReal δL +
          ENNReal.ofReal (0.34 / a')) ∧
    M.ecostN N (topLoss f (fr₁, l, fr)) (octBill (topLoss f (fr₁, l, fr)) (f xo))
        ((fr₁, l, fr), (fr₁.2.2 (fr.1 - fr₁.1), topX0 D (fr₁, l, fr) c)) ≤
      ENNReal.ofReal (octBillR (topP k C a D G) (topPst k C a D G) δL cor) := by
  have hyp : FaLeaderHyp k C a G f xo (fr₁, l, fr) := faHyp_of hk hH hD hG hf hmin h2le hrho2 h1 h2 h3
  have hframe := topOctFrame (θ := (fr₁, l, fr)) hk hD hG hGD hf hxo hmin hc h1.1 h1.2 h2 hrho1
  have hsm : SmoothPhiAt (topP k C a D G) (smoothed (topLoss f (fr₁, l, fr)) (topP k C a D G).s) (f xo) :=
    smoothPhiAt_of (L := 5 / 2 * (topP k C a D G).CL / Real.sqrt (topP k C a D G).n)
      (by show (0 : ℝ) ≤ 5 / 2 * √2 / √(D : ℝ); positivity) hframe.lip hSm hreg hframe.dim rfl hframe.convex
      hframe.lower
  have hst : StageSpecN (topP k C a D G) (topPst k C a D G) (topLoss f (fr₁, l, fr)) (f xo)
      (topKout k G f (fr₁, l, fr))
      ((St.comap Prod.snd measurable_snd).comap (Prod.mk (fr₁, l, fr)) measurable_prodMk_left) :=
    hSt _ _ _ hframe.toStageFrame
  obtain ⟨horc, hcost⟩ := hO (fr₁, l, fr) hyp
  have hdir : ∀ g : Euc D, ⟪topX0 D (fr₁, l, fr) c, g⟫ = 0 → ⟪fr₁.2.2 (fr.1 - fr₁.1), g⟫ = 0 →
      g ∈ topDir (fr₁, l, fr) := fun _ _ hw => hw
  have hpst : 0 ≤ topPst k C a D G := by unfold topPst; positivity
  obtain ⟨hol, hec⟩ := hM (fr₁, l, fr) (topLoss f (fr₁, l, fr)) (f xo) (topComp xo (fr₁, l, fr))
    (topX0 D (fr₁, l, fr) c) (fr₁.2.2 (fr.1 - fr₁.1)) (topKout k G f (fr₁, l, fr)) (topDir (fr₁, l, fr))
    (topPst k C a D G) δL (ENNReal.ofReal cor) hreg hframe hsm hst horc hdir hcost N hN
  exact ⟨hol, hec.trans (octBill_le hG.le hpst hδL hcor)⟩

/-! ### The real pieces of the bill -/

lemma topDelta_pos (hD : 1 ≤ D) (hG : 0 < G) : 0 < topDelta D G := by
  unfold topDelta
  have : (0 : ℝ) < D := by exact_mod_cast hD
  positivity

lemma topLogO_nonneg (hD : 1 ≤ D) (hG : 0 < G) (hG1 : G ≤ 1) : 0 ≤ topLogO D G := by
  unfold topLogO topDelta
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have h6 : (1 : ℝ) ≤ (D : ℝ) ^ 6 := one_le_pow₀ hD'
  have h1 : G / (D : ℝ) ^ 6 ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have h2 : G / (D : ℝ) ^ 6 * G ≤ 1 :=
    calc G / (D : ℝ) ^ 6 * G ≤ 1 * 1 := mul_le_mul h1 hG1 hG.le zero_le_one
      _ = 1 := one_mul 1
  apply Real.log_nonneg
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma topCo_nonneg {Co : ℝ} {cF : ℕ} (hD : 1 ≤ D) (hG : 0 < G) (hG1 : G ≤ 1) : 0 ≤ topCo Co cF D G := by
  have := topLogO_nonneg hD hG hG1
  have := one_le_topKappa2 hD
  unfold topCo
  positivity

lemma topOb_nonneg {Cb : ℝ} {cF : ℕ} (hD : 1 ≤ D) (hG : 0 < G) (hG1 : G ≤ 1) : 0 ≤ topOb Cb cF D G := by
  have := topLogO_nonneg hD hG hG1
  unfold topOb
  positivity

lemma topPst_nonneg : 0 ≤ topPst k C a D G := by
  unfold topPst
  positivity

lemma topPL_nonneg (hD : 1 ≤ D) (hG : 0 < G) : 0 ≤ topPL k C D G := by
  have := topDelta_pos hD hG
  unfold topPL topN1
  positivity

lemma topPF_nonneg (hD : 1 ≤ D) (hG : 0 < G) : 0 ≤ topPF k C D G := by
  have := topDelta_pos hD hG
  unfold topPF topN2
  positivity

lemma topMb_nonneg {Cb : ℝ} {cF : ℕ} (hD : 1 ≤ D) (hG : 0 < G) (hG1 : G ≤ 1) :
    0 ≤ topMb k C a Cb cF D G := by
  have := topOb_nonneg (Cb := Cb) (cF := cF) hD hG hG1
  unfold topMb octBoundR finTR
  positivity

lemma topF2b_nonneg : 0 ≤ topF2b k C D G := by
  unfold topF2b topN2
  positivity

lemma topBL_nonneg (hD : 1 ≤ D) (hG : 0 < G) : 0 ≤ topBL k C D G := by
  have := topH1_pos hD hG
  unfold topBL topN1
  positivity

lemma topBV_nonneg (hD : 1 ≤ D) (hG : 0 < G) : 0 ≤ topBV D G := by
  have := topH1_pos hD hG
  unfold topBV
  positivity

lemma topBF_nonneg (hD : 1 ≤ D) (hG : 0 < G) : 0 ≤ topBF k C D G := by
  have := topH2_pos hD hG
  have := frameCE_bounds'.1
  unfold topBF topN2
  positivity

lemma topBO_nonneg {Co : ℝ} {cF : ℕ} (hD : 1 ≤ D) (hG : 0 < G) (hG1 : G ≤ 1) : 0 ≤ topBO k C a Co cF D G := by
  have := topCo_nonneg (Co := Co) (cF := cF) hD hG hG1
  have := topDelta_pos hD hG
  have := topPst_nonneg (k := k) (C := C) (a := a) (D := D) (G := G)
  have hPG : 0 < (topP k C a D G).G := hG
  unfold topBO octBillR finTR
  positivity

lemma topRunR_nonneg {Co Cb : ℝ} {cF : ℕ} (hD : 1 ≤ D) (hG : 0 < G) (hG1 : G ≤ 1) :
    0 ≤ topRunR k C a Co Cb cF D G := by
  have := topBL_nonneg (k := k) (C := C) hD hG
  have := topBV_nonneg hD hG
  have := topBF_nonneg (k := k) (C := C) hD hG
  have := topBO_nonneg (k := k) (C := C) (a := a) (Co := Co) (cF := cF) hD hG hG1
  have := topMb_nonneg (k := k) (C := C) (a := a) (Cb := Cb) (cF := cF) hD hG hG1
  have := topF2b_nonneg (k := k) (C := C) (D := D) (G := G)
  have := topPL_nonneg (k := k) (C := C) hD hG
  have := topPF_nonneg (k := k) (C := C) hD hG
  have := topDelta_pos hD hG
  unfold topRunR
  positivity

/-- `K p_st ≤ 1/32` in the regime (R), since `R ≤ D`. -/
lemma topK_pst_le (hreg : Regime (topP k C a D G)) :
    ((topP k C a D G).K : ℝ) * topPst k C a D G ≤ 1 / 32 := by
  unfold topPst
  have hR := hreg.pos_R
  have hRD := hreg.R_le_D
  have hD0 : 0 < (topP k C a D G).D := lt_of_lt_of_le hR hRD
  have hq : ((topP k C a D G).R / (topP k C a D G).D) ^ 2 ≤ 1 := by
    have h1 : (topP k C a D G).R / (topP k C a D G).D ≤ 1 := (div_le_one hD0).2 hRD
    have h0 : 0 ≤ (topP k C a D G).R / (topP k C a D G).D := by positivity
    nlinarith
  rcases Nat.eq_zero_or_pos (topP k C a D G).K with hK | hK
  · rw [hK]
    norm_num
  · have hK' : (0 : ℝ) < (topP k C a D G).K := by exact_mod_cast hK
    have e : ((topP k C a D G).K : ℝ) * (((topP k C a D G).R / (topP k C a D G).D) ^ 2 /
        (32 * (topP k C a D G).K)) = ((topP k C a D G).R / (topP k C a D G).D) ^ 2 / 32 := by
      field_simp
    rw [e]
    linarith

lemma cast_two_mul_le {n : ℕ} {X p : ℝ} (hn : (n : ℝ) ≤ X) (hp : 0 ≤ p) :
    (n : ℝ≥0∞) * 2 * ENNReal.ofReal p ≤ ENNReal.ofReal (X * 2 * p) := by
  have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [e2, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by gcongr)

/-- The Gaussian width of `{0}` is `0`. -/
lemma gaussianWidth_singleton_zero (μ : Measure (Euc D)) : gaussianWidth ({0} : Set (Euc D)) μ = 0 := by
  have h : ∀ ξ : Euc D, supportFn ({0} : Set (Euc D)) ξ = 0 := by
    intro ξ
    unfold supportFn
    have : Unique ({0} : Set (Euc D)) := Set.uniqueSingleton 0
    rw [ciSup_unique]
    have h0 : ((default : ({0} : Set (Euc D))) : Euc D) = 0 :=
      Set.mem_singleton_iff.1 (default : ({0} : Set (Euc D))).2
    rw [h0, inner_zero_left]
  unfold gaussianWidth
  simp [h]

/-- A stage frame at the top parameters, for the loss `0` and the far body `{0}`: link 3's stage meets its length
bound through it. -/
lemma trivStageFrame (hk : k.Valid) (hD : 1 ≤ D) (hG : 0 < G) (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) :
    StageFrame (topP k C a D G) (fun _ : Euc D => (0 : ℝ)) 0 {0} where
  dim := by show Module.finrank ℝ (Euc D) = D; exact finrank_euclideanSpace_fin
  convex := convexOn_const 0 convex_univ
  lip := fun x y => by
    show |(0 : ℝ) - 0| ≤ 5 / 2 * √2 / √(D : ℝ) * ‖x - y‖
    simp only [sub_self, abs_zero]
    positivity
  lower := fun _ => le_rfl
  kout_zero := Set.mem_singleton 0
  kout_ball := by
    have := topD1_pos hk hD G
    exact Set.singleton_subset_iff.2 (Metric.mem_closedBall_self (by show (0 : ℝ) ≤ 3 * topD1 k D G; positivity))
  kout_bdd := Bornology.isBounded_singleton
  padding := by
    have hD₁0 := topD1_pos hk hD G
    have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
    show topCpad * (gaussianWidth ({0} : Set (Euc D)) (stdGaussian (Euc D)) + topD1 k D G * √(2 * log 128)) /
        √(topC0 √2 (topR0 k C a D G) G D * D) ≤ topR0 k C a D G
    rw [gaussianWidth_singleton_zero, zero_add]
    have hC0 := topC0_ge √2 (topR0 k C a D G) G D
    have hsq : 5 * √(D : ℝ) ≤ √(topC0 √2 (topR0 k C a D G) G D * D) := by
      rw [Real.sqrt_mul (by linarith)]
      have : (5 : ℝ) ≤ √(topC0 √2 (topR0 k C a D G) G D) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
    have hsD : 0 < √(D : ℝ) := Real.sqrt_pos.2 (by linarith)
    have hlog := sqrt_two_log_128_le'
    have hCp : (0 : ℝ) ≤ topCpad := by unfold topCpad; norm_num
    have hL := topL1_nonneg hD hG hGD
    have hnum : topD1 k D G * √(2 * log 128) ≤
        3 * (max C 0 * topL1 D G ^ a * (7.5 + 160 * (D : ℝ) ^ (3 / 10 : ℝ)) * D) + 3.2 * topD1 k D G := by
      have h1 : topD1 k D G * √(2 * log 128) ≤ topD1 k D G * 3.2 := mul_le_mul_of_nonneg_left hlog hD₁0.le
      have h2 : 0 ≤ max C 0 * topL1 D G ^ a * (7.5 + 160 * (D : ℝ) ^ (3 / 10 : ℝ)) * D := by
        have := le_max_right C 0
        positivity
      linarith
    calc topCpad * (topD1 k D G * √(2 * log 128)) / √(topC0 √2 (topR0 k C a D G) G D * D)
        ≤ topCpad * (topD1 k D G * √(2 * log 128)) / (5 * √(D : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      _ ≤ topCpad * (3 * (max C 0 * topL1 D G ^ a * (7.5 + 160 * (D : ℝ) ^ (3 / 10 : ℝ)) * D) +
            3.2 * topD1 k D G) / (5 * √(D : ℝ)) := by gcongr
      _ ≤ topR0 k C a D G := by
          unfold topR0
          have : 0 ≤ (D : ℝ) ^ (4 / 5 : ℝ) := by positivity
          linarith

/-! ### The run -/

lemma ofReal_four_fifths : ENNReal.ofReal (4 / 5) = 4 / 5 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

/-- **The run of the top octave**: it misses `0.46 G` with probability at most `4/5` and bills at most `topRunR`, for
machines of link 1, Lemma 4.8 of the paper, link 3, Lemma 7.7 of the paper and Theorem 6.3 of the
paper at the confidence `δ = G/D⁶`. -/
theorem run_fail_cost {Co Cb : ℝ} {cF : ℕ} {CS : ℝ} {s : ℕ} (hk : k.Valid) (hH : k.HorizonOK) (hG : 0 < G)
    (hG1 : G ≤ 1) (hGD : G < (D : ℝ) ^ (-(7 / 15 : ℝ))) (H : TopAsympAt k C a Co Cb cF CS s D G)
    (hSm : LemmaSmoothPhi) (hf : f ∈ LossB D) (hxo : xo ∈ Metric.closedBall (0 : Euc D) 1)
    (hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) {c : Euc D} (hc : excess f c ≤ G)
    {L : Machine (Euc D) (Euc D) (LinkFrame D)}
    (hLok : ∀ (ℓ : Euc D → ℝ) (v : Euc D) (ω : L.Ω) (z : ℕ → ℝ),
      LinkFrameOK k (topH1 D G) (L.out (L.final ℓ (L.init v ω) z)))
    (hLs : ∀ N ∈ noiseN3,
      (∀ v : Euc D, L.ecostN N (physOracle f) (physBill f) v ≤
        ENNReal.ofReal ((1 + C * log (2 / topDelta D G) ^ 2 / (topH1 D G ^ 2 * anchorHorizon k D (topH1 D G))) *
          (topH1 D G * anchorHorizon k D (topH1 D G) / 2 + 12))) ∧
      ∀ v : Euc D, ‖v‖ ≤ √(D : ℝ) → linkRho k (topH1 D G) f xo v ≤ 9.9 →
        L.olawN N (physOracle f) v {fr | ¬ Link1Good k C a (topH1 D G) f xo v fr} ≤
          ENNReal.ofReal (C / anchorHorizon k D (topH1 D G) + topDelta D G))
    {F2 : Machine (Euc D) (LinkFrame D) (LinkFrame D)}
    (hF2ok : ∀ (ℓ : Euc D → ℝ) (fr₁ : LinkFrame D) (ω : F2.Ω) (z : ℕ → ℝ),
      Frame2PathOK (1.1 * topD1 k D G) fr₁ (F2.out (F2.final ℓ (F2.init fr₁ ω) z)))
    (hF2b : (F2.bound : ℝ) ≤ anchorHorizon k D (topH2 D G) + C * log (2 / topDelta D G) ^ 2 / topH2 D G ^ 2)
    (hF2s : ∀ N ∈ noiseN3, ∀ fr₁ : LinkFrame D, ellGauge (1.1 * topD1 k D G) fr₁.2.2 (xo - fr₁.1) ≤ 1 →
      F2.ecostN N (physOracle f) (physBill f) fr₁ ≤
          ENNReal.ofReal (frameCE * ((1 + C * log (2 / topDelta D G) ^ 2 /
            (topH2 D G ^ 2 * anchorHorizon k D (topH2 D G))) * (topH2 D G * anchorHorizon k D (topH2 D G) / 2 + 12))) ∧
        (frame2Rho k (topH2 D G) f xo fr₁.1 ≤ 9.9 →
          F2.olawN N (physOracle f) fr₁ {fr | ¬ Frame2Good k C a (topH2 D G) (1.1 * topD1 k D G) fr₁ f xo fr} ≤
            ENNReal.ofReal (C / anchorHorizon k D (topH2 D G) + topDelta D G)))
    {St : Machine (Euc D) (Euc D) (Euc D)}
    (hSt : ∀ (φ : Euc D → ℝ) (ψs : ℝ) (Kout : Set (Euc D)), StageFrame (topP k C a D G) φ ψs Kout →
      StageSpecN (topP k C a D G) (topPst k C a D G) φ ψs Kout St)
    {O : Machine (Euc D) (TopParam D × Euc D) (Bool × Euc D)}
    (hO : ∀ θ : TopParam D, FaLeaderHyp k C a G f xo θ →
      ThresholdOracleN (topP k C a D G) 2 (topDelta D G) (topLoss f θ) (topComp xo θ) (topKout k G f θ) (topDir θ)
          (O.comap (Prod.mk θ) measurable_prodMk_left) ∧
        ∀ N ∈ noiseN3, ∀ g : Euc D, O.ecostN N (topLoss f θ) (octBill (topLoss f θ) (f xo)) (θ, g) ≤
          ENNReal.ofReal (topCo Co cF D G))
    {M : Machine (Euc D) (TopParam D × (Euc D × Euc D)) (Euc D)}
    (hM : OctMSpec (topP k C a D G) (St.comap Prod.snd measurable_snd) O M)
    (hMb : (M.bound : ℝ) ≤ topMb k C a Cb cF D G) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (runM L (topNr D G) (topH1 D G) F2 M).olawN N (physOracle f) c {y | excess f y ≤ 23 / 50 * G}ᶜ ≤ 4 / 5 ∧
      (runM L (topNr D G) (topH1 D G) F2 M).ecostN N (physOracle f) (physBill f) c ≤
        ENNReal.ofReal (topRunR k C a Co Cb cF D G) := by
  have hD : 1 ≤ D := by have := H.D_ge; omega
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hℓ := LossB.measurable_physOracle hf
  have hxoeq : f xo = minB f := (minB_eq_of_min hxo hmin).symm
  have hδ := topDelta_pos hD hG
  have hh1 := topH1_pos hD hG
  have hh2 := topH2_pos hD hG
  have hcE : (10.6 : ℝ) ≤ frameCE := frameCE_bounds'.1
  have hc' : f (retr c) ≤ f xo + G := by
    have e : excess f c = f (retr c) - minB f := rfl
    rw [e, ← hxoeq] at hc
    linarith
  have hrho1 := linkRho_top_le hk hH hD hG hGD hf hxo hmin hc' H.rho1
  have hmix : (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 ≤ 1 := by norm_num
  have hA : MeasurableSet ({y | excess f y ≤ 23 / 50 * G}ᶜ : Set (Euc D)) :=
    (measurableSet_le (measurable_excess hf) measurable_const).compl
  have hPL := topPL_nonneg (k := k) (C := C) hD hG
  have hPF := topPF_nonneg (k := k) (C := C) hD hG
  have hpst := topPst_nonneg (k := k) (C := C) (a := a) (D := D) (G := G)
  have hBL := topBL_nonneg (k := k) (C := C) hD hG
  have hBV := topBV_nonneg hD hG
  have hBF := topBF_nonneg (k := k) (C := C) hD hG
  have hBO := topBO_nonneg (k := k) (C := C) (a := a) (Co := Co) (cF := cF) hD hG hG1
  have hMb0 := topMb_nonneg (k := k) (C := C) (a := a) (Cb := Cb) (cF := cF) hD hG hG1
  have hF20 := topF2b_nonneg (k := k) (C := C) (D := D) (G := G)
  -- the four phases
  have h1 : ∀ N ∈ noiseN3, L.olawN N (physOracle f) (retr c) (goodT1 k C a (topH1 D G) f xo (retr c))ᶜ ≤
      ENNReal.ofReal (topPL k C D G) := by
    intro N hN
    have hv : ‖retr c‖ ≤ √(D : ℝ) := (norm_retr_le c).trans (Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt hDr))
    refine link1_bad hℓ hLok (((hLs N hN).2 (retr c) hv (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_))
    unfold topPL topN1
    gcongr
    exact le_max_left C 0
  have h2 : ∀ N ∈ noiseN3, ∀ fr₁ ∈ goodT1 k C a (topH1 D G) f xo (retr c),
      (levelM D (topNr D G) (topH1 D G)).olawN N (physOracle f) (c, fr₁) (lvWin f (topH1 D G) fr₁)ᶜ ≤
        ENNReal.ofReal (topDelta D G) :=
    fun N hN fr₁ hfr => level_bad hN hf H.D_ge hh1 hδ H.delta_lt c hfr.1
  have h3 : ∀ N ∈ noiseN3, ∀ fr₁ ∈ goodT1 k C a (topH1 D G) f xo (retr c),
      F2.olawN N (physOracle f) fr₁ (goodT3 k C a (topH2 D G) (1.1 * topD1 k D G) f xo fr₁)ᶜ ≤
        ENNReal.ofReal (topPF k C D G) := by
    intro N hN fr₁ hfr
    have hg := ellGauge_top_le hk hD hf hxo hmin hG hGD hfr
    have hr := frame2Rho_top_le hk hH hD hG hf hmin H.h2_le H.rho2 hfr
    refine frame2_bad hℓ hF2ok (((hF2s N hN fr₁ hg).2 (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_))
    unfold topPF topN2
    gcongr
    exact le_max_left C 0
  have h4 : ∀ N ∈ noiseN3, ∀ fr₁ ∈ goodT1 k C a (topH1 D G) f xo (retr c), ∀ l ∈ lvWin f (topH1 D G) fr₁,
      ∀ fr ∈ goodT3 k C a (topH2 D G) (1.1 * topD1 k D G) f xo fr₁,
      (octSim M).olawN N (physOracle f) (prep (((c, fr₁), l), fr)) {y | excess f y ≤ 23 / 50 * G}ᶜ ≤
        (topP k C a D G).K * ENNReal.ofReal (topPst k C a D G) +
          (topP k C a D G).Ntot * ENNReal.ofReal (topDelta D G) + ENNReal.ofReal (0.34 / (23 / 50)) := by
    intro N hN fr₁ hfr₁ l hl fr hfr
    have hN' := complSeq_mem_noiseN3 hN hmix
    have key := (oct_at hk hH hD hG hGD hf hxo hmin hc' H.regime hSm hrho1 H.rho2 H.h2_le hSt hδ.le
      (topCo_nonneg hD hG hG1) hO hM hfr₁ hl hfr hN').1 (23 / 50) (by norm_num)
    have hmt : Measurable (topPt (fr₁, l, fr)) := measurable_topPt.comp measurable_prodMk_left
    show (octSim M).olawN N (physOracle f)
      ((fr₁, l, fr), (fr₁.2.2 (fr.1 - fr₁.1), topX0 D (fr₁, l, fr) c)) _ ≤ _
    rw [octSim_olawN hf M N (fr₁, l, fr) _, Measure.map_apply hmt hA]
    refine le_trans (measure_mono ?_) key
    intro x hx
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx ⊢
    have h5 := excess_le_ext (f := f) (topPt (fr₁, l, fr) x)
    have e : topLoss f (fr₁, l, fr) x = ext f (topPt (fr₁, l, fr) x) := rfl
    rw [e]
    linarith
  -- the bills of the phases
  have b1 : ∀ N ∈ noiseN3, L.ecostN N (physOracle f) (physBill f) (retr c) ≤ ENNReal.ofReal (topBL k C D G) := by
    intro N hN
    refine ((hLs N hN).1 (retr c)).trans (ENNReal.ofReal_le_ofReal ?_)
    unfold topBL topLam topN1
    gcongr
    exact le_max_left C 0
  have b2 : ∀ N ∈ noiseN3, ∀ fr₁ ∈ goodT1 k C a (topH1 D G) f xo (retr c),
      (levelM D (topNr D G) (topH1 D G)).ecostN N (physOracle f) (physBill f) (c, fr₁) ≤
        ENNReal.ofReal (topBV D G) := by
    intro N hN fr₁ hfr
    refine (levelM_ecostN_le hf hxoeq (topNr D G) (topH1 D G) (c, fr₁)).trans ?_
    rw [nat_mul_ofReal]
    apply ENNReal.ofReal_le_ofReal
    unfold topBV
    have hm : cloudMeanFr f fr₁ - f xo ≤ 2 * topH1 D G := hfr.2.1
    exact mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
  have b3 : ∀ N ∈ noiseN3, ∀ fr₁ ∈ goodT1 k C a (topH1 D G) f xo (retr c),
      F2.ecostN N (physOracle f) (physBill f) fr₁ ≤ ENNReal.ofReal (topBF k C D G) := by
    intro N hN fr₁ hfr
    refine ((hF2s N hN fr₁ (ellGauge_top_le hk hD hf hxo hmin hG hGD hfr)).1).trans (ENNReal.ofReal_le_ofReal ?_)
    unfold topBF topLam topN2
    gcongr
    exact le_max_left C 0
  have b4 : ∀ N ∈ noiseN3, ∀ fr₁ ∈ goodT1 k C a (topH1 D G) f xo (retr c), ∀ l ∈ lvWin f (topH1 D G) fr₁,
      ∀ fr ∈ goodT3 k C a (topH2 D G) (1.1 * topD1 k D G) f xo fr₁,
      (octSim M).ecostN N (physOracle f) (physBill f) (prep (((c, fr₁), l), fr)) ≤
        ENNReal.ofReal (topBO k C a Co cF D G) := by
    intro N hN fr₁ hfr₁ l hl fr hfr
    have hN' := complSeq_mem_noiseN3 hN hmix
    exact (octSim_ecostN_le hf hxoeq M N (fr₁, l, fr) _).trans
      (oct_at hk hH hD hG hGD hf hxo hmin hc' H.regime hSm hrho1 H.rho2 H.h2_le hSt hδ.le
        (topCo_nonneg hD hG hG1) hO hM hfr₁ hl hfr hN').2
  constructor
  · refine (run_olawN_le hf c hA h1 h2 h3 h4 hN).trans ?_
    have e : ENNReal.ofReal (topPL k C D G) + (ENNReal.ofReal (topDelta D G) + (ENNReal.ofReal (topPF k C D G) +
        ((topP k C a D G).K * ENNReal.ofReal (topPst k C a D G) +
          (topP k C a D G).Ntot * ENNReal.ofReal (topDelta D G) + ENNReal.ofReal (0.34 / (23 / 50))))) =
        ENNReal.ofReal (topPL k C D G + (topDelta D G + (topPF k C D G +
          ((topP k C a D G).K * topPst k C a D G + (topP k C a D G).Ntot * topDelta D G + 0.34 / (23 / 50))))) := by
      rw [nat_mul_ofReal, nat_mul_ofReal]
      rw [ENNReal.ofReal_add, ENNReal.ofReal_add, ENNReal.ofReal_add, ENNReal.ofReal_add, ENNReal.ofReal_add] <;>
        positivity
    rw [e, ← ofReal_four_fifths]
    apply ENNReal.ofReal_le_ofReal
    have hfail := H.fail
    have hK := topK_pst_le H.regime
    have e2 : ((topP k C a D G).Ntot + 3 : ℝ) * topDelta D G =
        (topP k C a D G).Ntot * topDelta D G + 3 * topDelta D G := by ring
    have e3 : (0.34 : ℝ) / (23 / 50) ≤ 0.73914 := by norm_num
    unfold topPL topPF
    linarith
  · refine (run_ecostN_le hf c h1 h2 h3 b1 b2 b3 b4 hN).trans ?_
    have hF2' : (F2.bound : ℝ) ≤ topF2b k C D G := by
      refine hF2b.trans ?_
      unfold topF2b topLam topN2
      gcongr
      exact le_max_left C 0
    have hX1 : ((topNr D G + (F2.bound + M.bound) : ℕ) : ℝ) ≤
        (topNr D G : ℝ) + (topF2b k C D G + topMb k C a Cb cF D G) := by
      push_cast
      linarith
    have hX2 : ((F2.bound + M.bound : ℕ) : ℝ) ≤ topF2b k C D G + topMb k C a Cb cF D G := by
      push_cast
      linarith
    calc _ ≤ ENNReal.ofReal (topBL k C D G) + (ENNReal.ofReal (((topNr D G : ℝ) + (topF2b k C D G +
            topMb k C a Cb cF D G)) * 2 * topPL k C D G) + (ENNReal.ofReal (topBV D G) +
          (ENNReal.ofReal ((topF2b k C D G + topMb k C a Cb cF D G) * 2 * topDelta D G) +
            (ENNReal.ofReal (topBF k C D G) + (ENNReal.ofReal (topMb k C a Cb cF D G * 2 * topPF k C D G) +
              ENNReal.ofReal (topBO k C a Co cF D G)))))) :=
          add_le_add le_rfl (add_le_add (cast_two_mul_le hX1 hPL) (add_le_add le_rfl
            (add_le_add (cast_two_mul_le hX2 hδ.le) (add_le_add le_rfl
              (add_le_add (cast_two_mul_le hMb hPF) le_rfl)))))
      _ = ENNReal.ofReal (topBL k C D G + (((topNr D G : ℝ) + (topF2b k C D G + topMb k C a Cb cF D G)) * 2 *
            topPL k C D G + (topBV D G + ((topF2b k C D G + topMb k C a Cb cF D G) * 2 * topDelta D G +
              (topBF k C D G + (topMb k C a Cb cF D G * 2 * topPF k C D G + topBO k C a Co cF D G)))))) := by
          rw [ENNReal.ofReal_add, ENNReal.ofReal_add, ENNReal.ofReal_add, ENNReal.ofReal_add, ENNReal.ofReal_add,
            ENNReal.ofReal_add] <;> positivity
      _ = ENNReal.ofReal (topRunR k C a Co Cb cF D G) := by
          congr 1
          unfold topRunR
          ring

/-! ### The middle range -/

/-- The conclusion of Lemma 7.7 of the paper (`FaLeaderN3`) for its constants `C_o`, `C_b`, `c`, `D₀`, `c₁`. -/
def FaLeaderAt (k : LGConst) (C : ℝ) (a : ℕ) (Co Cb : ℝ) (cF D0 : ℕ) (c1 : ℝ) : Prop :=
  ∀ D : ℕ, D0 ≤ D → ∀ G : ℝ, 0 < G →
  G < (D : ℝ) ^ (-(7 / 15 : ℝ)) → Real.exp (-(D : ℝ) ^ c1) ≤ G →
  ∀ δL : ℝ, 0 < δL → δL < 1 →
  ∃ O : Machine (Euc D) (TopParam D × Euc D) (Bool × Euc D),
    (O.bound : ℝ) ≤ Cb * (D : ℝ) ^ 5 * log (2 * D / (δL * G)) ^ cF / G ^ 2 ∧
    ∀ P : OctParams, P.n = D → P.G = G → P.D = topD1 k D G →
    ∀ f ∈ LossB D, ∀ xo ∈ Metric.closedBall (0 : Euc D) 1, (∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) →
    ∀ θ : TopParam D, FaLeaderHyp k C a G f xo θ →
      ThresholdOracleN P 2 δL (topLoss f θ) (topComp xo θ) (topKout k G f θ) (topDir θ)
          (O.comap (Prod.mk θ) measurable_prodMk_left) ∧
        ∀ N ∈ noiseN3, ∀ g : Euc D, O.ecostN N (topLoss f θ) (octBill (topLoss f θ) (f xo)) (θ, g) ≤
          ENNReal.ofReal (Co * (D : ℝ) ^ (23 / 8 : ℝ) * log (2 * D / (δL * G)) ^ cF / (topKappa2 D * G))

lemma three_quarters_eq : (3 / 4 : ℝ≥0∞) = 1 - 1 / 4 :=
  ENNReal.eq_sub_of_add_eq (ENNReal.div_ne_top (by norm_num) (by norm_num))
    (by rw [ENNReal.div_add_div_same, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)])

/-- **The middle range from the facts of large `D`**: link 1, Lemma 4.8 of the paper, Theorem 6.3 of the paper,
link 3, Lemma 5.2 of the paper and Lemma 7.7 of the paper give `StageRangeBound` wherever `TopAsympAt` holds,
through the exit of the run. -/
theorem stageRange_of_asymp (hk : k.Valid) (hH : k.HorizonOK) (hL : Link1N k C a) (hF : Frame2N k C a)
    (hOF : OctFParamN) (hSt : LemmaStageN) (hSm : LemmaSmoothPhi) {Co Cb : ℝ} {cF D0F : ℕ} {c1F : ℝ}
    (hFA : FaLeaderAt k C a Co Cb cF D0F c1F) {c1 : ℝ} (hc1 : c1 ≤ c1F) {D0 : ℕ} {CS : ℝ} {s : ℕ}
    (hA : ∀ D : ℕ, D0 ≤ D → ∀ G : ℝ, 0 < G → G ≤ 1 → exp (-(D : ℝ) ^ c1) ≤ G →
      G < (D : ℝ) ^ (-(7 / 15 : ℝ)) → TopAsympAt k C a Co Cb cF CS s D G) :
    StageRangeBound c1 (max D0 D0F) CS s := by
  intro D hD0 hD1 G hG hG1 hexp hGD
  have H := hA D (le_of_max_le_left hD0) G hG hG1 hexp hGD
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hδ := topDelta_pos hD1 hG
  have hh1 := topH1_pos hD1 hG
  have hh2 := topH2_pos hD1 hG
  obtain ⟨-, hh1le⟩ := topH1_bounds hD1 hG hGD
  have hexpF : exp (-(D : ℝ) ^ c1F) ≤ G := by
    refine le_trans (Real.exp_le_exp.2 ?_) hexp
    have := Real.rpow_le_rpow_of_exponent_le hDr hc1
    linarith
  have hLO : 0 ≤ log (2 * D / (topDelta D G * G)) := topLogO_nonneg hD1 hG hG1
  obtain ⟨L, hLok, -, hLs⟩ := hL D hD1 (topH1 D G) hh1 (by linarith) (topDelta D G) hδ H.delta_lt
  obtain ⟨F2, hF2ok, hF2b, hF2s⟩ := hF D hD1 (1.1 * topD1 k D G) (by have := topD1_pos hk hD1 G; positivity)
    (topH2 D G) hh2 H.h2_le (topDelta D G) hδ H.delta_lt
  obtain ⟨O, hOb, hOs⟩ := hFA D (le_of_max_le_right hD0) G hG hGD hexpF (topDelta D G) hδ H.delta_lt
  obtain ⟨St, hStS⟩ := hSt (Euc D) (topP k C a D G) H.regime
  obtain ⟨M, hMb, hMs⟩ := hOF (Euc D) (topP k C a D G) (topP_tau0_pos hG) (TopParam D)
    (St.comap (Prod.snd : TopParam D × Euc D → Euc D) measurable_snd) O
  have hStb : ((St.comap (Prod.snd : TopParam D × Euc D → Euc D) measurable_snd).bound : ℝ) ≤
      stagePlaysN (topP k C a D G) := by
    exact_mod_cast (hStS _ _ _ (trivStageFrame hk hD1 hG hGD)).plays
  have hOb' : (O.bound : ℝ) ≤ topOb Cb cF D G := by
    refine hOb.trans ?_
    unfold topOb topLogO
    gcongr
    exact le_max_left Cb 0
  have hMb' : (M.bound : ℝ) ≤ topMb k C a Cb cF D G := by
    have h := (Nat.cast_le (α := ℝ)).2 hMb
    push_cast at h
    refine h.trans ?_
    unfold topMb octBoundR finTR
    gcongr
  have hcost : ∀ f ∈ LossB D, ∀ N ∈ noiseN3, ∀ c : Euc D, excess f c ≤ G →
      (exitStage (runM L (topNr D G) (topH1 D G) F2 M) G).ecostN N (physOracle f) (physBill f) c ≤
          ENNReal.ofReal (topExitR k C a Co Cb cF D G) ∧
        (exitStage (runM L (topNr D G) (topH1 D G) F2 M) G).olawN N (physOracle f) c
          {y | excess f y ≤ G / 2}ᶜ ≤ 1 / 4 := by
    intro f hf N hN c hc
    obtain ⟨xo, hxo, hxo'⟩ := LossB.exists_minimizer hf
    have hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x := fun x hx => hxo' ▸ LossB.minB_le hf hx
    have hO' : ∀ θ : TopParam D, FaLeaderHyp k C a G f xo θ →
        ThresholdOracleN (topP k C a D G) 2 (topDelta D G) (topLoss f θ) (topComp xo θ) (topKout k G f θ)
            (topDir θ) (O.comap (Prod.mk θ) measurable_prodMk_left) ∧
          ∀ N ∈ noiseN3, ∀ g : Euc D, O.ecostN N (topLoss f θ) (octBill (topLoss f θ) (f xo)) (θ, g) ≤
            ENNReal.ofReal (topCo Co cF D G) := by
      intro θ hθ
      obtain ⟨horc, hco⟩ := hOs (topP k C a D G) rfl rfl rfl f hf xo hxo hmin θ hθ
      refine ⟨horc, fun N hN g => (hco N hN g).trans (ENNReal.ofReal_le_ofReal ?_)⟩
      have hk2 := one_le_topKappa2 hD1
      unfold topCo topLogO
      gcongr
      exact le_max_left Co 0
    have hrun := fun (N' : NoiseSeq) (hN' : N' ∈ noiseN3) =>
      run_fail_cost (N := N') hk hH hG hG1 hGD H hSm hf hxo hmin hc hLok (hLs f hf xo hxo hmin) hF2ok hF2b
        (hF2s f hf xo hxo hmin) hStS hO' hMs hMb' hN'
    obtain ⟨hec, hol⟩ := exitStage_spec hG hG1 hf hc (fun N' hN' => (hrun N' hN').1) (fun N' hN' => (hrun N' hN').2)
      hN
    refine ⟨hec.trans (le_of_eq ?_), hol⟩
    have hR := topRunR_nonneg (k := k) (C := C) (a := a) (Co := Co) (Cb := Cb) (cF := cF) hD1 hG hG1
    have hE : 0 ≤ 200000 * (exitM G : ℝ) / G := by positivity
    unfold topExitR
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add hR hE, ENNReal.ofReal_ofNat]
  have hsucc : OctaveSucceedsN D G (exitStage (runM L (topNr D G) (topH1 D G) F2 M) G) := by
    intro f hf N hN c hc
    have hA : MeasurableSet {y : Euc D | excess f y ≤ G / 2} :=
      measurableSet_le (measurable_excess hf) measurable_const
    have h := (hcost f hf N hN c hc).2
    rw [prob_compl_eq_one_sub hA, tsub_le_iff_right] at h
    rw [three_quarters_eq, tsub_le_iff_left]
    exact h
  calc octavePriceN D G ≤ stagePriceN D G (exitStage (runM L (topNr D G) (topH1 D G) F2 M) G) := by
        unfold octavePriceN
        exact iInf₂_le _ hsucc
    _ ≤ ENNReal.ofReal (CS * (D : ℝ) ^ (44 / 15 : ℝ) * log (2 * D / G) ^ s) := by
        unfold stagePriceN
        refine iSup₂_le fun f hf => iSup₂_le fun N hN => iSup₂_le fun c hc => ?_
        refine (mul_le_mul_of_nonneg_left (hcost f hf N hN c hc).1 zero_le).trans ?_
        rw [← ENNReal.ofReal_mul hG.le]
        exact ENNReal.ofReal_le_ofReal H.bill

end BcoDim.Oct30.TopOct
