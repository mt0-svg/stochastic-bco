/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Link1.Good
public import BcoDim.Anchor.Learner.AnchorM
public import BcoDim.Link1.Run
public import BcoDim.Link1.SelProb

@[expose] public section

/-!
# Link 1

`link1N`: from Proposition C.1 of the paper under the noise class N3 (`Link1InputsN`), for constants `k` meeting
`k.Valid`, the size conditions and `k.HorizonOK`, there are `C`, `a` with `Link1N k C a`. Theorem 3.3 of the paper,
Lemma 3.5 of the paper, Lemma 3.4 of the paper, the stopping rule of the anchor and the factor identity along the run
are proved in the anchor files (`theoremMODN`, `lemmaAnchorMN`, `lemmaREGTN`, `ruleStopA`, `runFactorInv`). `link1_on`
gives link 1 for the noises of a set `S ⊆ N3` on whose settings the width event is small.

The machine (`link1Machine`): the anchor at level `h` for its `n₁` rounds with the record of its clouds
(`recMachine`, BcoDim/Link1/Run.lean), then the selection (`selMachine`, BcoDim/Link1/Sel.lean) of `selK δ` uniform rounds,
`selN δ h` reads each, the round of least estimate, its frame if it passes the checks and the first frame otherwise.

* Every output passes the checks (`selMachine_out_mem`, `linkFrameOK_init`); the machine plays at most
  `n₁ + 30000 log²(2/δ)/h²` times (`selK_mul_selN_le`).
* The bill (`ecostN_link1_le`): the anchor's `(5/2) F_max/η + 12 ≤ h n₁/2 + 12` (Lemma 3.4 of the paper,
  `k.HorizonOK`), and per read of the selection the mean bill of a recorded cloud, at most `h/2` on the conclusions of
  Theorem 3.3 of the paper at `xo` (item 2 bounds the sum of the clouds' excess means by `F_max/η`; `avgBill_le`) and
  at most `2` off them (probability at most `6/n₁`). The selection's bill does not depend on the noise
  (`ecostN_selMachine`).
* The good event (`olawN_link1_bad_le`): off the conclusions of Theorem 3.3 of the paper at `xo` and at `v` and the
  width event of Proposition C.1 of the paper (probability at most `(12 + |C_W|)/n₁`), the record is good
  (`recOf_mem_goodRec`): every recorded cloud passes the checks (the stopping rule, the factor identity), has
  `‖A‖ ≤ (2/D)^{1/2}`, holds `xo` at depth below `D₁` (the depth bound of Lemma 3.5 of the paper) and `v` below
  `(1 + ρ_v)^{1/2} D₁` (item 2 of Theorem 3.3 of the paper at `v` with `F_r ≥ φ(xo)`) and has the width bound, and at
  least half of the rounds have mean at most `f(xo) + h` (the count of good rounds of Lemma 3.5 of the paper). On a good record the
  selection misses with probability at most `δ` under every noise of N3 (`sel_goodN`, from `selMachine_olawN_bad` and
  `selFail_le`); the good records form a
  measurable set (`measurableSet_goodRec`), which is what the composition under a noise sequence
  (`olawN_bind_apply_le`) asks of the bound.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim

open Anchor

namespace Link1

variable {D : ℕ}

/-! ### The standing hypotheses -/

/-- The hypotheses of link 1 at `(D, h)` for the loss `f` and its minimiser `xo` on the ball. -/
structure Hyp (k : LGConst) (D : ℕ) (h : ℝ) (f : Euc D → ℝ) (xo : Euc D) : Prop where
  valid : k.Valid
  size : ∀ d n : ℕ, 1 ≤ d → 2 ≤ n → (anchorPar k d n).SizeOK
  hor : k.HorizonOK
  one_le_D : 1 ≤ D
  h_pos : 0 < h
  h_le : h ≤ 1
  loss : f ∈ LossB D
  xo_mem : xo ∈ Metric.closedBall (0 : Euc D) 1
  xo_min : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x

namespace Hyp

variable {k : LGConst} {h : ℝ} {f : Euc D → ℝ} {xo : Euc D} (H : Hyp k D h f xo)
include H

lemma two_le_n : 2 ≤ anchorHorizon k D h := (H.hor D H.one_le_D h H.h_pos H.h_le).1

lemma n_pos : (0 : ℝ) < anchorHorizon k D h := by
  have := H.two_le_n
  exact_mod_cast (show 0 < anchorHorizon k D h by omega)

lemma sizeOK : (anchorPar k D (anchorHorizon k D h)).SizeOK := H.size D _ H.one_le_D H.two_le_n

lemma blk : Width.Blk k D (anchorHorizon k D h) :=
  Width.blk_of_p1Step p1Step H.valid H.one_le_D H.two_le_n H.sizeOK

lemma fxo_eq : f xo = minB f := by
  obtain ⟨x₀, hx₀, hfx₀⟩ := LossB.exists_minimizer H.loss
  exact le_antisymm (hfx₀ ▸ H.xo_min x₀ hx₀) (LossB.minB_le H.loss H.xo_mem)

lemma ext_xo : ext f xo = f xo := LossB.ext_eq_of_mem H.loss H.xo_mem

lemma ext_ge (x : Euc D) : f xo ≤ ext f x := H.fxo_eq ▸ LossB.minB_le_ext H.loss x

lemma phi_min (x : Euc D) : anchorLoss f xo ≤ anchorLoss f x := by
  unfold anchorLoss
  rw [H.ext_xo]
  have := H.ext_ge x
  linarith

lemma xo_norm : ‖xo‖ ≤ √(D : ℝ) := by
  refine (mem_closedBall_zero_iff.1 H.xo_mem).trans ?_
  rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
  exact Real.sqrt_le_sqrt (by exact_mod_cast H.one_le_D)

/-- `5 F_max/η ≤ h n₁` (`k.HorizonOK`) in the form `(5/2) F_max/η ≤ h n₁/2`. -/
lemma horizon : 5 / 2 * ((anchorPar k D (anchorHorizon k D h)).Fmax / (anchorPar k D (anchorHorizon k D h)).eta) ≤
    h * anchorHorizon k D h / 2 := by
  have h2 := (H.hor D H.one_le_D h H.h_pos H.h_le).2.1
  rw [div_le_iff₀ H.n_pos] at h2
  linarith

end Hyp

/-! ### The record -/

lemma recOf_lt (p : LGPar D) (f : Euc D → ℝ) (w : ℕ → Euc D) (z : ℕ → ℝ) {T u : ℕ} (hu : u < T) :
    recOf p f w z T u = Alone.toTup (p.run (anchorLoss f) (2 / 5) w z u) := by
  unfold recOf
  exact ite_eq_left hu

variable {k : LGConst} {h : ℝ} {f : Euc D → ℝ} {xo : Euc D}

/-- The mean of `e = ext f` on a cloud is `5/2` times that of the anchor's loss. -/
lemma integral_ext_eq (s : LGState D) :
    ∫ x, ext f (s.mu + s.A x) ∂gam D = 5 / 2 * cloudMean (anchorLoss f) s := by
  unfold cloudMean anchorLoss LGState.play
  rw [integral_const_mul]
  ring

/-! ### The bill of the selection -/

/-- On the conclusions of Theorem 3.3 of the paper at `xo`, the mean bill of a recorded cloud is at most `h/2`. -/
lemma avgBill_le (H : Hyp k D h f xo) {m : ℕ} (hm : m + 1 = anchorHorizon k D h) {w : ℕ → Euc D} {z : ℕ → ℝ}
    (hG : ModGood (anchorPar k D (anchorHorizon k D h)) (anchorLoss f) (2 / 5) xo w z) :
    (m + 1 : ℝ≥0∞)⁻¹ * ∑ b : Fin (m + 1),
      ∫⁻ x, physBill f ((recOf (anchorPar k D (anchorHorizon k D h)) f w z (anchorHorizon k D h) b).1 +
        (recOf (anchorPar k D (anchorHorizon k D h)) f w z (anchorHorizon k D h) b).2.1 x) ∂gam D ≤
      ENNReal.ofReal (h / 2) := by
  set n := anchorHorizon k D h with hn
  set p := anchorPar k D n with hp
  set s : ℕ → LGState D := fun t => p.run (anchorLoss f) (2 / 5) w z t with hs
  have hb := H.blk
  set Y : ℝ := ∑ r ∈ range n, (∫ x, ext f ((s r).mu + (s r).A x) ∂gam D - f xo) with hY
  -- each cloud: the bill is at most the excess mean of `e`
  have hcl : ∀ r : ℕ, ∫⁻ x, physBill f ((s r).mu + (s r).A x) ∂gam D ≤
      ENNReal.ofReal (∫ x, ext f ((s r).mu + (s r).A x) ∂gam D - f xo) := fun r => by
    have hint := integrable_lip_play (LossB.ext_lipschitz H.loss) (s r).mu (s r).A
    calc ∫⁻ x, physBill f ((s r).mu + (s r).A x) ∂gam D
        ≤ ∫⁻ x, ENNReal.ofReal (ext f ((s r).mu + (s r).A x) - f xo) ∂gam D :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (H.fxo_eq ▸ excess_le_ext (f := f) _)
      _ = ENNReal.ofReal (∫ x, (ext f ((s r).mu + (s r).A x) - f xo) ∂gam D) :=
          (ofReal_integral_eq_lintegral_ofReal (hint.sub (integrable_const _))
            (ae_of_all _ fun x => sub_nonneg.2 (H.ext_ge _))).symm
      _ = ENNReal.ofReal (∫ x, ext f ((s r).mu + (s r).A x) ∂gam D - f xo) := by
          rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
  have hnn : ∀ r : ℕ, 0 ≤ ∫ x, ext f ((s r).mu + (s r).A x) ∂gam D - f xo := fun r => by
    have h1 : ∫ _x : Euc D, f xo ∂gam D ≤ ∫ x, ext f ((s r).mu + (s r).A x) ∂gam D :=
      integral_mono (integrable_const _) (integrable_lip_play (LossB.ext_lipschitz H.loss) (s r).mu (s r).A)
        fun x => H.ext_ge _
    rw [integral_const, probReal_univ, one_smul] at h1
    linarith
  -- the sum over the record is at most `ofReal Y`
  have hsum : ∑ b : Fin (m + 1), ∫⁻ x, physBill f ((recOf p f w z n b).1 + (recOf p f w z n b).2.1 x) ∂gam D ≤
      ENNReal.ofReal Y := by
    calc ∑ b : Fin (m + 1), ∫⁻ x, physBill f ((recOf p f w z n b).1 + (recOf p f w z n b).2.1 x) ∂gam D
        = ∑ b : Fin (m + 1), ∫⁻ x, physBill f ((s b).mu + (s b).A x) ∂gam D := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [recOf_lt p f w z (show (b : ℕ) < n by have := b.isLt; omega)]
          rfl
      _ ≤ ∑ b : Fin (m + 1), ENNReal.ofReal (∫ x, ext f ((s b).mu + (s b).A x) ∂gam D - f xo) :=
          Finset.sum_le_sum fun b _ => hcl b
      _ = ENNReal.ofReal (∑ b : Fin (m + 1), (∫ x, ext f ((s b).mu + (s b).A x) ∂gam D - f xo)) :=
          (ENNReal.ofReal_sum_of_nonneg (s := univ)
            (f := fun b : Fin (m + 1) => ∫ x, ext f ((s b).mu + (s b).A x) ∂gam D - f xo) fun b _ => hnn b).symm
      _ = ENNReal.ofReal Y := by
          rw [hY, ← hm]
          congr 1
          exact Fin.sum_univ_eq_sum_range (fun r => ∫ x, ext f ((s r).mu + (s r).A x) ∂gam D - f xo) (m + 1)
  -- item 2 of Theorem 3.3 of the paper at `t = n₁`
  have hY2 : Y ≤ h * n / 2 := by
    have hmg := hG.2.2 n le_rfl
    have hpot : 0 ≤ pot (s n) xo := by unfold pot; positivity
    have he : ∑ r ∈ range n, (cloudMean (anchorLoss f) (s r) - anchorLoss f xo) = 2 / 5 * Y := by
      rw [hY, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [integral_ext_eq (s r)]
      unfold anchorLoss
      rw [H.ext_xo]
      ring
    have hη := Width.Blk.eta_pos hb
    have hlt : p.eta * (2 / 5 * Y) < p.Fmax := by
      rw [← he]
      linarith
    have hY' : Y < 5 / 2 * (p.Fmax / p.eta) := by
      rw [mul_div_assoc', lt_div_iff₀ hη]
      linarith
    linarith [H.horizon]
  have hcast : ((m : ℝ≥0∞) + 1) = ENNReal.ofReal (n : ℝ) := by
    rw [ENNReal.ofReal_natCast, ← hm, Nat.cast_succ]
  calc (m + 1 : ℝ≥0∞)⁻¹ * ∑ b : Fin (m + 1),
        ∫⁻ x, physBill f ((recOf p f w z n b).1 + (recOf p f w z n b).2.1 x) ∂gam D
      ≤ (ENNReal.ofReal (n : ℝ))⁻¹ * ENNReal.ofReal Y := by
        rw [hcast]
        exact mul_le_mul_right hsum _
    _ = ENNReal.ofReal ((n : ℝ)⁻¹ * Y) := by
        rw [← ENNReal.ofReal_inv_of_pos H.n_pos, ENNReal.ofReal_mul (inv_nonneg.2 H.n_pos.le)]
    _ ≤ ENNReal.ofReal (h / 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [inv_mul_le_iff₀ H.n_pos]
        linarith

/-! ### The selection on the good event -/

/-- The frames that pass the checks. -/
def okSet (k : LGConst) (h : ℝ) : Set (LinkFrame D) := {fr | LinkFrameOK k h fr}

lemma measurableSet_okSet (k : LGConst) (h : ℝ) : MeasurableSet (okSet (D := D) k h) :=
  (isClosed_linkFrameOK k h).measurableSet

/-- The good records: every candidate frame passes the checks and has `‖A‖ ≤ (2/D)^{1/2}`, every frame of mean at
most `f(xo) + 2h` is in the good event, and at most half of the rounds have mean above `f(xo) + h`. -/
def goodRec (k : LGConst) (C : ℝ) (a : ℕ) (h : ℝ) (f : Euc D → ℝ) (xo v : Euc D) (m : ℕ) :
    Set (ℕ → Alone.Tup D) :=
  {y | (∀ b : Fin (m + 1), frOf (y b) ∈ okSet k h) ∧ (∀ b : Fin (m + 1), ‖(y b).2.1‖ ≤ (lamD D : ℝ)) ∧
    (∀ b : Fin (m + 1), cloudF f (v, y) b ≤ f xo + 2 * h → frOf (y b) ∈ goodM k C a h f xo v) ∧
    2 * (univ.filter fun b : Fin (m + 1) => f xo + h < cloudF f (v, y) b).card ≤ m + 1}

lemma measurable_cloudF_rec (hf : f ∈ LossB D) (v : Euc D) (b : ℕ) :
    Measurable fun y : ℕ → Alone.Tup D => cloudF f (v, y) b := by
  have hb : Measurable fun y : ℕ → Alone.Tup D => y b := measurable_pi_apply b
  have h := (measurable_cloudInt (LossB.ext_lipschitz hf).continuous).comp (hb.fst.prodMk hb.snd.fst)
  unfold cloudF cloudG
  exact h

lemma measurableSet_goodRec (hf : f ∈ LossB D) (k : LGConst) (C : ℝ) (a : ℕ) (h : ℝ) (v : Euc D) (m : ℕ) :
    MeasurableSet (goodRec k C a h f xo v m) := by
  have hcF := measurable_cloudF_rec hf v
  have hfr : ∀ b : ℕ, Measurable fun y : ℕ → Alone.Tup D => frOf (y b) :=
    fun b => measurable_frOf.comp (measurable_pi_apply b)
  have hcard : Measurable fun y : ℕ → Alone.Tup D =>
      (univ.filter fun b : Fin (m + 1) => f xo + h < cloudF f (v, y) b).card := by
    simp_rw [Finset.card_filter]
    exact Finset.measurable_sum _ fun b _ =>
      Measurable.ite (measurableSet_lt measurable_const (hcF b)) measurable_const measurable_const
  refine measurableSet_setOfPred.2 (Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_ ?_)))
  · exact Measurable.forall fun b => measurableSet_setOfPred.1 ((hfr b) (measurableSet_okSet k h))
  · exact Measurable.forall fun b => measurableSet_setOfPred.1
      (measurableSet_le (measurable_pi_apply (b : ℕ)).snd.fst.norm measurable_const)
  · exact Measurable.forall fun b =>
      Measurable.imp (measurableSet_setOfPred.1 (measurableSet_le (hcF b) measurable_const))
        (measurableSet_setOfPred.1 ((hfr b) (measurableSet_goodM hf)))
  · exact measurableSet_setOfPred.1 (hcard (Set.to_countable {n : ℕ | 2 * n ≤ m + 1}).measurableSet)

/-- On the conclusions of Theorem 3.3 of the paper at `xo` and at `v` and on the width event, the record is good. -/
theorem recOf_mem_goodRec (H : Hyp k D h f xo) {v : Euc D} {C CW : ℝ} {a : ℕ} (hC : CW ≤ C) {m : ℕ}
    (hm : m + 1 = anchorHorizon k D h) {w : ℕ → Euc D} {z : ℕ → ℝ}
    (hGx : ModGood (anchorPar k D (anchorHorizon k D h)) (anchorLoss f) (2 / 5) xo w z)
    (hGv : ModGood (anchorPar k D (anchorHorizon k D h)) (anchorLoss f) (2 / 5) v w z)
    (hWd : ∀ T ≤ anchorHorizon k D h, ∀ l0 : ℝ, f xo ≤ l0 →
      gaussianWidth (cutFrame (anchorPar k D (anchorHorizon k D h)) (ext f) l0
        ((anchorPar k D (anchorHorizon k D h)).run (anchorLoss f) (2 / 5) w z T)) (gam D) ≤
        CW * log (2 * D / h) ^ a * ((l0 - f xo) / h + 1) * D) :
    recOf (anchorPar k D (anchorHorizon k D h)) f w z (anchorHorizon k D h) ∈ goodRec k C a h f xo v m := by
  set n := anchorHorizon k D h with hn
  set p := anchorPar k D n with hp
  set s : ℕ → LGState D := fun t => p.run (anchorLoss f) (2 / 5) w z t with hs
  have hb := H.blk
  have hη := Width.Blk.eta_pos hb
  have hF := Width.Blk.Fmax_pos hb
  have hφc := anchorLoss_convex radialExtFacts H.loss
  have hφL := anchorLoss_lip radialExtFacts H.loss
  have hAM := (lemmaAnchorMN radialExtFacts k H.valid H.size H.hor D H.one_le_D f H.loss xo H.xo_mem H.xo_min h
    H.h_pos H.h_le).1 w z hGx
  have hstop : ∀ t ≤ n, p.StopOK (s t) := fun t ht =>
    ruleStopA k D n H.one_le_D H.valid _ hφc hφL xo H.phi_min (mem_closedBall_zero_iff.1 H.xo_mem) _ w z hGx t ht
  have hinv : ∀ t, (s t).S.comp (s t).A = ContinuousLinearMap.id ℝ (Euc D) ∧
      (s t).A.comp (s t).S = ContinuousLinearMap.id ℝ (Euc D) := fun t =>
    runFactorInv k H.valid D n H.one_le_D H.two_le_n H.sizeOK (anchorLoss f) (2 / 5) w z t
  have hlt : ∀ b : Fin (m + 1), (b : ℕ) < n := fun b => by have := b.isLt; omega
  have hrec : ∀ b : Fin (m + 1), recOf p f w z n b = Alone.toTup (s b) := fun b => recOf_lt p f w z (hlt b)
  have hOKb : ∀ b : Fin (m + 1), frOf (Alone.toTup (s b)) ∈ okSet k h := fun b =>
    ⟨hstop b (hlt b).le, (hinv b).1, (hinv b).2⟩
  have hLipb : ∀ b : Fin (m + 1), ‖(s b).A‖ ≤ (lamD D : ℝ) := fun b => by
    have h1 := (hstop b (hlt b).le).1
    have h2 : ‖ContinuousLinearMap.adjoint (s b).A‖ ≤ √(2 / (D : ℝ)) :=
      ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => by
        calc ‖ContinuousLinearMap.adjoint (s b).A x‖ = √(‖ContinuousLinearMap.adjoint (s b).A x‖ ^ 2) :=
              (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ √(2 / D * ‖x‖ ^ 2) := Real.sqrt_le_sqrt (h1 x)
          _ = √(2 / (D : ℝ)) * ‖x‖ := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
    rw [coe_lamD, ← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (s b).A]
    exact h2
  have hcF : ∀ b : Fin (m + 1), cloudF f (v, recOf p f w z n) b = 5 / 2 * cloudMean (anchorLoss f) (s b) :=
    fun b => by
      show ∫ x, ext f ((recOf p f w z n b).1 + (recOf p f w z n b).2.1 x) ∂gam D = _
      rw [hrec b]
      exact integral_ext_eq (s b)
  -- at least half of the rounds have mean at most `f(xo) + h` (the count of good rounds of Lemma 3.5 of the paper)
  have hhalf : 2 * (univ.filter fun b : Fin (m + 1) => f xo + h < cloudF f (v, recOf p f w z n) b).card ≤
      m + 1 := by
    set Gr := (range n).filter fun t => 5 / 2 * cloudMean (anchorLoss f) (s t) - f xo ≤ h with hGr
    have h2 : n ≤ 2 * Gr.card := hAM.2
    have hsub : (univ.filter fun b : Fin (m + 1) => f xo + h < cloudF f (v, recOf p f w z n) b).map
        Fin.valEmbedding ⊆ range n \ Gr := by
      intro t ht
      rw [Finset.mem_map] at ht
      obtain ⟨b, hb', rfl⟩ := ht
      rw [Finset.mem_filter, hcF b] at hb'
      rw [Finset.mem_sdiff, Finset.mem_range, hGr, Finset.mem_filter, Finset.mem_range]
      refine ⟨hlt b, fun hg => ?_⟩
      have := hg.2
      simp only [Fin.valEmbedding_apply] at this
      linarith [hb'.2]
    have hc := Finset.card_le_card hsub
    rw [Finset.card_map] at hc
    have hc2 := Finset.card_sdiff_add_card_eq_card (show Gr ⊆ range n from Finset.filter_subset
      (fun t => 5 / 2 * cloudMean (anchorLoss f) (s t) - f xo ≤ h) (range n))
    rw [Finset.card_range] at hc2
    omega
  -- every round of mean at most `f(xo) + 2h` gives a frame of the good event
  have hgood : ∀ b : Fin (m + 1), cloudF f (v, recOf p f w z n) b ≤ f xo + 2 * h →
      frOf ((v, recOf p f w z n).2 b) ∈ goodM k C a h f xo v := fun b hbF => by
    have hbn : (b : ℕ) ≤ n := (hlt b).le
    show frOf (recOf p f w z n b) ∈ goodM k C a h f xo v
    rw [hrec b]
    have h1a : ∫ x, ext f ((s b).mu + (s b).A x) ∂gam D - f xo ≤ 2 * h := by
      rw [integral_ext_eq (s b)]
      rw [hcF b] at hbF
      linarith
    refine ⟨hOKb b, h1a, (hAM.1 b hbn).2.le, ?_, fun l0 hl0 => ?_⟩
    · -- (1b) at `v`: item 2 of Theorem 3.3 of the paper at `v`, the cloud means at least `φ(xo)`
      have hpot : pot (s b) v + p.eta * ∑ r ∈ range b, (cloudMean (anchorLoss f) (s r) - anchorLoss f v) <
          p.Fmax := hGv.2.2 b hbn
      have hcm : ∀ r, anchorLoss f xo ≤ cloudMean (anchorLoss f) (s r) := fun r =>
        (H.phi_min _).trans (le_cloudMean hφc hφL (s r))
      have hsum : (b : ℝ) * (anchorLoss f xo - anchorLoss f v) ≤
          ∑ r ∈ range b, (cloudMean (anchorLoss f) (s r) - anchorLoss f v) := by
        have := Finset.sum_le_sum (s := range (b : ℕ)) fun r _ => sub_le_sub_right (hcm r) (anchorLoss f v)
        rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
      have hvx : 0 ≤ anchorLoss f v - anchorLoss f xo := sub_nonneg.2 (H.phi_min v)
      have hbn' : (b : ℝ) ≤ n := by exact_mod_cast hbn
      have hpot' : pot (s b) v < p.Fmax + p.eta * n * (anchorLoss f v - anchorLoss f xo) := by
        have e1 := mul_le_mul_of_nonneg_left hsum hη.le
        have e2 : p.eta * (b * (anchorLoss f v - anchorLoss f xo)) ≤
            p.eta * (n * (anchorLoss f v - anchorLoss f xo)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbn' hvx) hη.le
        nlinarith
      have hρ : (1 + linkRho k h f xo v) * (2 * p.Fmax) =
          2 * (p.Fmax + p.eta * n * (anchorLoss f v - anchorLoss f xo)) := by
        unfold linkRho
        field_simp
        ring
      have hρ0 : 0 ≤ 1 + linkRho k h f xo v := by
        unfold linkRho
        have := div_nonneg (mul_nonneg (mul_nonneg hη.le (Nat.cast_nonneg n)) hvx) hF.le
        linarith
      have hsq : ‖(s b).S (v - (s b).mu)‖ ^ 2 ≤ 2 * (p.Fmax + p.eta * n * (anchorLoss f v - anchorLoss f xo)) := by
        have e : ‖(s b).S (v - (s b).mu)‖ = ‖(s b).S ((s b).mu - v)‖ := by rw [← neg_sub, map_neg, norm_neg]
        unfold pot at hpot'
        rw [e]
        linarith
      show ‖(s b).S (v - (s b).mu)‖ ≤ √(1 + linkRho k h f xo v) * √(2 * p.Fmax)
      rw [← Real.sqrt_mul hρ0, hρ]
      have := Real.abs_le_sqrt hsq
      rwa [abs_of_nonneg (norm_nonneg _)] at this
    · -- (1c): the width event at the round `b`, read on the cut set in the coordinates `u`
      have hw : gaussianWidth (cutFrame p (ext f) l0 (s b)) (gam D) ≤
          CW * log (2 * D / h) ^ a * ((l0 - f xo) / h + 1) * D := hWd b hbn l0 hl0
      have e : cutFrame p (ext f) l0 (s b) = cutU (ext f) p.D1 l0 (s b).mu (s b).A :=
        cutFrame_eq_cutU p (ext f) l0 (hinv b).1 (hinv b).2 (s b).yprev
      rw [e] at hw
      have hL : 0 ≤ log (2 * D / h) := Real.log_nonneg (by
        rw [le_div_iff₀ H.h_pos]
        have : (1 : ℝ) ≤ D := by exact_mod_cast H.one_le_D
        linarith [H.h_le])
      have hY : 0 ≤ (l0 - f xo) / h + 1 := by
        have := div_nonneg (sub_nonneg.2 hl0) H.h_pos.le
        linarith
      have hX : 0 ≤ log (2 * D / h) ^ a * ((l0 - f xo) / h + 1) * D :=
        mul_nonneg (mul_nonneg (pow_nonneg hL a) hY) (Nat.cast_nonneg D)
      show widthU (ext f) p.D1 l0 (s b).mu (s b).A ≤ C * log (2 * D / h) ^ a * ((l0 - f xo) / h + 1) * D
      calc widthU (ext f) p.D1 l0 (s b).mu (s b).A ≤ CW * log (2 * D / h) ^ a * ((l0 - f xo) / h + 1) * D := hw
        _ = CW * (log (2 * D / h) ^ a * ((l0 - f xo) / h + 1) * D) := by ring
        _ ≤ C * (log (2 * D / h) ^ a * ((l0 - f xo) / h + 1) * D) := mul_le_mul_of_nonneg_right hC hX
        _ = C * log (2 * D / h) ^ a * ((l0 - f xo) / h + 1) * D := by ring
  refine ⟨fun b => ?_, fun b => ?_, hgood, hhalf⟩
  · rw [hrec b]
    exact hOKb b
  · rw [hrec b]
    exact hLipb b

/-- On a good record the selection misses the good event with probability at most `δ`, under every noise of the
class N3. -/
theorem sel_goodN (H : Hyp k D h f xo) {v : Euc D} {C : ℝ} {a : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {m : ℕ}
    (dflt : LinkFrame D) {y : ℕ → Alone.Tup D} (hy : y ∈ goodRec k C a h f xo v m) {nz : NoiseSeq}
    (hnz : nz ∈ noiseN3) :
    (selMachine (okSet k h) (measurableSet_okSet k h) dflt m (selN δ h) (selK δ)).olawN nz (physOracle f) (v, y)
      (goodM k C a h f xo v)ᶜ ≤ ENNReal.ofReal δ :=
  (selMachine_olawN_bad hnz (OK := okSet k h) (hOK := measurableSet_okSet k h) (dflt := dflt) (i := (v, y))
    (c0 := f xo) (m := m) (N := selN δ h) (k := selK δ) H.loss (measurableSet_goodM H.loss) (Λ := lamD D)
    (selN_pos hδ0 hδ1 H.h_pos) (selK_pos hδ0 hδ1) H.h_pos.le hy.1 hy.2.1 hy.2.2.1 hy.2.2.2).trans
    (selFail_le H.one_le_D hδ0 hδ1 H.h_pos)

/-! ### The machine -/

/-- The frame handed on when the selected cloud fails the checks: the first cloud's. -/
noncomputable def dfltFrame (k : LGConst) (D : ℕ) (h : ℝ) : LinkFrame D :=
  frOf (Alone.toTup (anchorPar k D (anchorHorizon k D h)).init)

/-- The machine of link 1: the anchor with the record of its clouds, then the selection. -/
noncomputable def link1Machine (k : LGConst) (D : ℕ) (h δ : ℝ) : Machine (Euc D) (Euc D) (LinkFrame D) :=
  Machine.bind (recMachine (anchorPar k D (anchorHorizon k D h)) (anchorHorizon k D h))
    (selMachine (okSet k h) (measurableSet_okSet k h) (dfltFrame k D h) (anchorHorizon k D h - 1) (selN δ h)
      (selK δ))

lemma link1Machine_out_ok (hk : k.Valid) (hD : 1 ≤ D) (hn : 2 ≤ anchorHorizon k D h)
    (hS : (anchorPar k D (anchorHorizon k D h)).SizeOK) {δ : ℝ} (s : (link1Machine k D h δ).S) :
    LinkFrameOK k h ((link1Machine k D h δ).out s) := by
  have hd : dfltFrame k D h ∈ okSet k h := linkFrameOK_init hk hD hn hS
  rcases s with x | s
  · exact selMachine_out_mem hd _
  · exact selMachine_out_mem hd s

lemma link1Machine_bound (δ : ℝ) :
    (link1Machine k D h δ).bound = anchorHorizon k D h + selK δ * selN δ h := rfl

/-! ### The bill -/

/-- The bill under the noise laws `nz ∈ noiseN3`: `(1 + selK selN/n₁)(h n₁/2 + 12)`. -/
theorem ecostN_link1_le (H : Hyp k D h f xo) {δ : ℝ} {nz : NoiseSeq} (hnz : nz ∈ noiseN3) (v : Euc D) :
    (link1Machine k D h δ).ecostN nz (physOracle f) (physBill f) v ≤
      ENNReal.ofReal ((1 + (selK δ * selN δ h : ℝ) / anchorHorizon k D h) * (h * anchorHorizon k D h / 2 + 12)) := by
  unfold link1Machine
  have hf := H.loss
  have hℓ := LossB.measurable_physOracle hf
  have hbm := LossB.measurable_physBill hf
  -- the selection's bill does not depend on the noise
  refine (Machine.ecostN_bind_le _ _ shiftClosed_noiseN3 hℓ hbm v
    (g := fun y => (selMachine (okSet k h) (measurableSet_okSet k h) (dfltFrame k D h) (anchorHorizon k D h - 1)
      (selN δ h) (selK δ)).ecostN nz (physOracle f) (physBill f) (v, y))
    ((Machine.measurable_ecostN _ hℓ hbm).comp measurable_prodMk_left)
    (fun N' _ y => le_of_eq ((ecostN_selMachine hbm _).trans (ecostN_selMachine hbm _).symm)) hnz).trans ?_
  set n := anchorHorizon k D h with hn
  set p := anchorPar k D n with hp
  set m := n - 1 with hm'
  have hm : m + 1 = n := by have := H.two_le_n; omega
  set KN : ℕ := selK δ * selN δ h with hKN
  set P := (Alone.settingN D nz hnz).P with hP
  have hPp : IsProbabilityMeasure P := (Alone.settingN D nz hnz).isProb
  have hb := H.blk
  have hη := Width.Blk.eta_pos hb
  have hF := Width.Blk.Fmax_pos hb
  -- the anchor's bill
  have h1 : (recMachine p n).ecostN nz (physOracle f) (physBill f) v ≤ ENNReal.ofReal (h * n / 2 + 12) :=
    (ecostN_recMachine_le lemmaREGTN H.valid H.one_le_D H.two_le_n H.sizeOK hf hnz v).trans
      (ENNReal.ofReal_le_ofReal (by linarith [H.horizon]))
  -- the event off which item 2 of Theorem 3.3 of the paper holds at `xo`
  set Bx := {ω : (ℕ → Euc D) × (ℕ → ℝ) | ¬ ModGood p (anchorLoss f) (2 / 5) xo ω.1 ω.2} with hBx
  have hBxP : P Bx ≤ ENNReal.ofReal (6 / n) :=
    theoremMODN k H.valid D n H.one_le_D H.two_le_n H.sizeOK _ (anchorLoss_convex radialExtFacts hf)
      (anchorLoss_lip radialExtFacts hf) xo H.xo_norm
      (fun x => by nlinarith [H.phi_min x, mul_nonneg hη.le (Nat.cast_nonneg n)]) (2 / 5) (by norm_num)
      (by norm_num) _ (Alone.settingN D nz hnz)
  set T := toMeasurable P Bx with hT'
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  -- the mean bill of the record
  set Q : (ℕ → Alone.Tup D) → ℝ≥0∞ := fun y =>
    (m + 1 : ℝ≥0∞)⁻¹ * ∑ b : Fin (m + 1), ∫⁻ x, physBill f ((y b).1 + (y b).2.1 x) ∂gam D with hQ'
  have hQ : ∀ ω : (ℕ → Euc D) × (ℕ → ℝ), Q (recOf p f ω.1 ω.2 n) ≤
      2 * T.indicator (1 : (ℕ → Euc D) × (ℕ → ℝ) → ℝ≥0∞) ω + ENNReal.ofReal (h / 2) := fun ω => by
    by_cases hω : ω ∈ T
    · rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
      refine le_add_right ?_
      calc Q (recOf p f ω.1 ω.2 n) ≤ (m + 1 : ℝ≥0∞)⁻¹ * ∑ _b : Fin (m + 1), (2 : ℝ≥0∞) := by
            refine mul_le_mul_right (Finset.sum_le_sum fun b _ => ?_) _
            calc ∫⁻ x, physBill f (((recOf p f ω.1 ω.2 n) b).1 + ((recOf p f ω.1 ω.2 n) b).2.1 x) ∂gam D
                ≤ ∫⁻ _x, (2 : ℝ≥0∞) ∂gam D := lintegral_mono fun x => LossB.physBill_le_two hf _
              _ = 2 := by rw [lintegral_const, measure_univ, mul_one]
        _ = 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, Nat.cast_add,
              Nat.cast_one, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
    · have hG : ModGood p (anchorLoss f) (2 / 5) xo ω.1 ω.2 := by
        by_contra hc
        exact hω (subset_toMeasurable P Bx hc)
      rw [Set.indicator_of_notMem hω, mul_zero, zero_add]
      exact avgBill_le H hm hG
  have h2 : ∫⁻ y, (selMachine (okSet k h) (measurableSet_okSet k h) (dfltFrame k D h) m (selN δ h)
      (selK δ)).ecostN nz (physOracle f) (physBill f) (v, y) ∂((recMachine p n).olawN nz (physOracle f) v) ≤
      KN * (2 * ENNReal.ofReal (6 / n) + ENNReal.ofReal (h / 2)) := by
    rw [olawN_recMachine p n f hnz v]
    refine (lintegral_map_le _ (measurable_recOf p n f hf).aemeasurable).trans ?_
    calc ∫⁻ ω, (selMachine (okSet k h) (measurableSet_okSet k h) (dfltFrame k D h) m (selN δ h)
          (selK δ)).ecostN nz (physOracle f) (physBill f) (v, recOf p f ω.1 ω.2 n) ∂P
        = ∫⁻ ω, (KN : ℝ≥0∞) * Q (recOf p f ω.1 ω.2 n) ∂P := by
          refine lintegral_congr fun ω => ?_
          rw [ecostN_selMachine (LossB.measurable_physBill hf), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∫⁻ ω, (KN : ℝ≥0∞) * (2 * T.indicator (1 : (ℕ → Euc D) × (ℕ → ℝ) → ℝ≥0∞) ω +
          ENNReal.ofReal (h / 2)) ∂P :=
          lintegral_mono fun ω => mul_le_mul_right (hQ ω) _
      _ = KN * (2 * P T + ENNReal.ofReal (h / 2)) := by
          have hm1 : Measurable fun ω => 2 * T.indicator (1 : (ℕ → Euc D) × (ℕ → ℝ) → ℝ≥0∞) ω +
              ENNReal.ofReal (h / 2) := (measurable_const.mul (measurable_one.indicator hT)).add measurable_const
          rw [lintegral_const_mul _ hm1]
          congr 1
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (measurable_one.indicator hT),
            lintegral_indicator_one hT, lintegral_const, measure_univ, mul_one]
      _ ≤ KN * (2 * ENNReal.ofReal (6 / n) + ENNReal.ofReal (h / 2)) := by
          rw [measure_toMeasurable]
          exact mul_le_mul_right (add_le_add (mul_le_mul_right hBxP 2) le_rfl) _
  have hn0 : (0 : ℝ) < n := H.n_pos
  have hA : 0 ≤ h * n / 2 + 12 := by nlinarith [H.h_pos]
  have hh2 : 0 ≤ h / 2 := by linarith [H.h_pos]
  have h6 : 0 ≤ 2 * (6 / (n : ℝ)) := by positivity
  have hB : 0 ≤ (KN : ℝ) * (2 * (6 / n) + h / 2) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  calc _ ≤ ENNReal.ofReal (h * n / 2 + 12) + KN * (2 * ENNReal.ofReal (6 / n) + ENNReal.ofReal (h / 2)) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (h * n / 2 + 12 + KN * (2 * (6 / n) + h / 2)) := by
        rw [show (2 : ℝ≥0∞) * ENNReal.ofReal (6 / n) = ENNReal.ofReal (2 * (6 / n)) by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat],
          ← ENNReal.ofReal_add h6 hh2, ← ENNReal.ofReal_natCast KN,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add hA hB]
    _ = ENNReal.ofReal ((1 + (selK δ * selN δ h : ℝ) / n) * (h * n / 2 + 12)) := by
        congr 1
        rw [hKN]
        push_cast
        field_simp
        ring
/-! ### The good event -/

/-- The good event of link 1 fails with probability at most `(12 + |C_W|)/n₁ + δ` under the noise laws
`nz ∈ noiseN3`, when the width event fails with probability at most `C_W/n₁` on the setting of `nz`. -/
theorem olawN_link1_bad_le (H : Hyp k D h f xo) {C CW : ℝ} {a : ℕ} (hC : CW ≤ C) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {nz : NoiseSeq} (hnz : nz ∈ noiseN3)
    (hWd : (Alone.settingN D nz hnz).P {ω | ¬ ∀ T ≤ anchorHorizon k D h, ∀ l0 : ℝ, f xo ≤ l0 →
      gaussianWidth (cutFrame (anchorPar k D (anchorHorizon k D h)) (ext f) l0
        ((anchorPar k D (anchorHorizon k D h)).run (anchorLoss f) (2 / 5) ω.1 ω.2 T)) (gam D) ≤
        CW * log (2 * D / h) ^ a * ((l0 - f xo) / h + 1) * D} ≤ ENNReal.ofReal (CW / anchorHorizon k D h))
    {v : Euc D} (hv : ‖v‖ ≤ √(D : ℝ)) (hρ : linkRho k h f xo v ≤ 9.9) :
    (link1Machine k D h δ).olawN nz (physOracle f) v {fr | ¬ Link1Good k C a h f xo v fr} ≤
      ENNReal.ofReal ((12 + |CW|) / anchorHorizon k D h + δ) := by
  unfold link1Machine
  have hf := H.loss
  have hℓ := LossB.measurable_physOracle hf
  set n := anchorHorizon k D h with hn
  set p := anchorPar k D n with hp
  set m := n - 1 with hm'
  have hm : m + 1 = n := by have := H.two_le_n; omega
  set P := (Alone.settingN D nz hnz).P with hP
  have hPp : IsProbabilityMeasure P := (Alone.settingN D nz hnz).isProb
  have hb := H.blk
  have hη := Width.Blk.eta_pos hb
  have hF := Width.Blk.Fmax_pos hb
  have hn0 : (0 : ℝ) < n := H.n_pos
  have hφc := anchorLoss_convex radialExtFacts hf
  have hφL := anchorLoss_lip radialExtFacts hf
  set Bx := {ω : (ℕ → Euc D) × (ℕ → ℝ) | ¬ ModGood p (anchorLoss f) (2 / 5) xo ω.1 ω.2} with hBx
  set Bv := {ω : (ℕ → Euc D) × (ℕ → ℝ) | ¬ ModGood p (anchorLoss f) (2 / 5) v ω.1 ω.2} with hBv
  set Bw := {ω : (ℕ → Euc D) × (ℕ → ℝ) | ¬ ∀ T ≤ n, ∀ l0 : ℝ, f xo ≤ l0 →
      gaussianWidth (cutFrame p (ext f) l0 (p.run (anchorLoss f) (2 / 5) ω.1 ω.2 T)) (gam D) ≤
        CW * log (2 * D / h) ^ a * ((l0 - f xo) / h + 1) * D} with hBw
  have hBxP : P Bx ≤ ENNReal.ofReal (6 / n) :=
    theoremMODN k H.valid D n H.one_le_D H.two_le_n H.sizeOK _ hφc hφL xo H.xo_norm
      (fun x => by nlinarith [H.phi_min x, mul_nonneg hη.le (Nat.cast_nonneg n)]) (2 / 5) (by norm_num)
      (by norm_num) _ (Alone.settingN D nz hnz)
  have hρ' : p.eta * n * (anchorLoss f v - anchorLoss f xo) ≤ 9.9 * p.Fmax := by
    have h' := hρ
    unfold linkRho at h'
    rwa [div_le_iff₀ hF] at h'
  have hBvP : P Bv ≤ ENNReal.ofReal (6 / n) :=
    theoremMODN k H.valid D n H.one_le_D H.two_le_n H.sizeOK _ hφc hφL v hv
      (fun x => by nlinarith [H.phi_min x, mul_nonneg hη.le (Nat.cast_nonneg n)]) (2 / 5) (by norm_num)
      (by norm_num) _ (Alone.settingN D nz hnz)
  have hBwP : P Bw ≤ ENNReal.ofReal (|CW| / n) :=
    hWd.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_abs_self CW) hn0.le))
  set T := toMeasurable P (Bx ∪ Bv ∪ Bw) with hT'
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hPT : P T ≤ ENNReal.ofReal (6 / n) + ENNReal.ofReal (6 / n) + ENNReal.ofReal (|CW| / n) := by
    rw [measure_toMeasurable]
    calc P (Bx ∪ Bv ∪ Bw) ≤ P (Bx ∪ Bv) + P Bw := measure_union_le _ _
      _ ≤ P Bx + P Bv + P Bw := add_le_add (measure_union_le _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add hBxP hBvP) hBwP
  -- off `T` the record is good
  have hrec : ∀ ω : (ℕ → Euc D) × (ℕ → ℝ), ω ∉ T → recOf p f ω.1 ω.2 n ∈ goodRec k C a h f xo v m := fun ω hω => by
    have hnB : ω ∉ Bx ∪ Bv ∪ Bw := fun h' => hω (subset_toMeasurable _ _ h')
    have hx : ModGood p (anchorLoss f) (2 / 5) xo ω.1 ω.2 := by
      by_contra hc
      exact hnB (Or.inl (Or.inl hc))
    have hv' : ModGood p (anchorLoss f) (2 / 5) v ω.1 ω.2 := by
      by_contra hc
      exact hnB (Or.inl (Or.inr hc))
    have hw : ∀ T ≤ n, ∀ l0 : ℝ, f xo ≤ l0 →
        gaussianWidth (cutFrame p (ext f) l0 (p.run (anchorLoss f) (2 / 5) ω.1 ω.2 T)) (gam D) ≤
          CW * log (2 * D / h) ^ a * ((l0 - f xo) / h + 1) * D := by
      by_contra hc
      exact hnB (Or.inr hc)
    exact recOf_mem_goodRec H hC hm hx hv' hw
  -- the selection's miss, bounded under every noise of N3 by a function of the record
  set Gd := goodRec k C a h f xo v m with hGd'
  have hGd : MeasurableSet Gd := measurableSet_goodRec hf k C a h v m
  have hg : Measurable fun y => Gdᶜ.indicator (1 : (ℕ → Alone.Tup D) → ℝ≥0∞) y + ENNReal.ofReal δ :=
    (measurable_one.indicator hGd.compl).add measurable_const
  have hsel : ∀ N' ∈ noiseN3, ∀ y, (selMachine (okSet k h) (measurableSet_okSet k h) (dfltFrame k D h) m
      (selN δ h) (selK δ)).olawN N' (physOracle f) (v, y) (goodM k C a h f xo v)ᶜ ≤
      Gdᶜ.indicator (1 : (ℕ → Alone.Tup D) → ℝ≥0∞) y + ENNReal.ofReal δ := fun N' hN' y => by
    by_cases hy : y ∈ Gd
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hy), zero_add]
      exact sel_goodN H hδ0 hδ1 (dfltFrame k D h) hy hN'
    · rw [Set.indicator_of_mem (show y ∈ Gdᶜ from hy), Pi.one_apply]
      exact le_add_right prob_le_one
  have hgT : ∀ ω : (ℕ → Euc D) × (ℕ → ℝ),
      Gdᶜ.indicator (1 : (ℕ → Alone.Tup D) → ℝ≥0∞) (recOf p f ω.1 ω.2 n) + ENNReal.ofReal δ ≤
        T.indicator (1 : (ℕ → Euc D) × (ℕ → ℝ) → ℝ≥0∞) ω + ENNReal.ofReal δ := fun ω => by
    refine add_le_add ?_ le_rfl
    by_cases hω : ω ∈ T
    · rw [Set.indicator_of_mem hω, Pi.one_apply]
      by_cases hy : recOf p f ω.1 ω.2 n ∈ Gdᶜ
      · rw [Set.indicator_of_mem hy, Pi.one_apply]
      · rw [Set.indicator_of_notMem hy]
        exact zero_le_one
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 (hrec ω hω)), Set.indicator_of_notMem hω]
  calc _ ≤ _ := measure_mono (show {fr | ¬ Link1Good k C a h f xo v fr} ⊆ (goodM k C a h f xo v)ᶜ from
        fun fr hfr hg => hfr (goodM_subset hg))
    _ ≤ ∫⁻ y, (Gdᶜ.indicator (1 : (ℕ → Alone.Tup D) → ℝ≥0∞) y + ENNReal.ofReal δ)
          ∂((recMachine p n).olawN nz (physOracle f) v) :=
        Machine.olawN_bind_apply_le _ _ shiftClosed_noiseN3 hℓ v (measurableSet_goodM hf).compl hg hsel hnz
    _ ≤ ∫⁻ ω, (Gdᶜ.indicator (1 : (ℕ → Alone.Tup D) → ℝ≥0∞) (recOf p f ω.1 ω.2 n) + ENNReal.ofReal δ) ∂P := by
        rw [olawN_recMachine p n f hnz v]
        exact lintegral_map_le _ (measurable_recOf p n f hf).aemeasurable
    _ ≤ ∫⁻ ω, (T.indicator (1 : (ℕ → Euc D) × (ℕ → ℝ) → ℝ≥0∞) ω + ENNReal.ofReal δ) ∂P := lintegral_mono hgT
    _ = P T + ENNReal.ofReal δ := by
        rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hT, lintegral_const, measure_univ,
          mul_one]
    _ ≤ ENNReal.ofReal (6 / n) + ENNReal.ofReal (6 / n) + ENNReal.ofReal (|CW| / n) + ENNReal.ofReal δ :=
        add_le_add hPT le_rfl
    _ = ENNReal.ofReal ((12 + |CW|) / n + δ) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) hδ0.le]
        congr 1
        ring

/-! ### Link 1 -/

/-- Link 1 for the noises of a set `S ⊆ N3` on whose settings the width event of Proposition C.1 of the paper fails
with probability at most `C_W/n₁`, with the constant `|C_W| + 12 + 30000`. -/
theorem link1_on {S : Set NoiseSeq} (hSN : S ⊆ noiseN3) (k : LGConst) (hk : k.Valid)
    (hS : ∀ d n : ℕ, 1 ≤ d → 2 ≤ n → (anchorPar k d n).SizeOK) (hH : k.HorizonOK) {CW : ℝ} {a : ℕ}
    (hWd : ∀ D : ℕ, 1 ≤ D → ∀ f : Euc D → ℝ, f ∈ LossB D → ∀ xo ∈ Metric.closedBall (0 : Euc D) 1,
      (∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) → ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ nz (hnz : nz ∈ S), (Alone.settingN D nz (hSN hnz)).P {ω | ¬ ∀ T ≤ anchorHorizon k D h, ∀ l0 : ℝ,
        f xo ≤ l0 → gaussianWidth (cutFrame (anchorPar k D (anchorHorizon k D h)) (ext f) l0
          ((anchorPar k D (anchorHorizon k D h)).run (anchorLoss f) (2 / 5) ω.1 ω.2 T)) (gam D) ≤
          CW * log (2 * D / h) ^ a * ((l0 - f xo) / h + 1) * D} ≤ ENNReal.ofReal (CW / anchorHorizon k D h)) :
    ∀ D : ℕ, 1 ≤ D → ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ M : Machine (Euc D) (Euc D) (LinkFrame D),
      (∀ (ℓ : Euc D → ℝ) (v : Euc D) (ω : M.Ω) (z : ℕ → ℝ), LinkFrameOK k h (M.out (M.final ℓ (M.init v ω) z))) ∧
      (M.bound : ℝ) ≤ anchorHorizon k D h + (|CW| + 12 + 30000) * log (2 / δ) ^ 2 / h ^ 2 ∧
      ∀ f ∈ LossB D, ∀ xo ∈ Metric.closedBall (0 : Euc D) 1, (∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) →
      ∀ nz ∈ S,
      (∀ v : Euc D, M.ecostN nz (physOracle f) (physBill f) v ≤
        ENNReal.ofReal ((1 + (|CW| + 12 + 30000) * log (2 / δ) ^ 2 / (h ^ 2 * anchorHorizon k D h)) *
          (h * anchorHorizon k D h / 2 + 12))) ∧
      ∀ v : Euc D, ‖v‖ ≤ √(D : ℝ) → linkRho k h f xo v ≤ 9.9 →
        M.olawN nz (physOracle f) v {fr | ¬ Link1Good k (|CW| + 12 + 30000) a h f xo v fr} ≤
          ENNReal.ofReal ((|CW| + 12 + 30000) / anchorHorizon k D h + δ) := by
  intro D hD h hh0 hh1 δ hδ0 hδ1
  have hn2 : 2 ≤ anchorHorizon k D h := (hH D hD h hh0 hh1).1
  have hnpos : (0 : ℝ) < anchorHorizon k D h := by exact_mod_cast (show 0 < anchorHorizon k D h by omega)
  have hKN := selK_mul_selN_le hδ0 hδ1 hh0 hh1
  have hL2 : 0 ≤ log (2 / δ) ^ 2 / h ^ 2 := by positivity
  have hKN' : (selK δ : ℝ) * selN δ h ≤ (|CW| + 12 + 30000) * log (2 / δ) ^ 2 / h ^ 2 := by
    have : (30000 : ℝ) * log (2 / δ) ^ 2 / h ^ 2 ≤ (|CW| + 12 + 30000) * log (2 / δ) ^ 2 / h ^ 2 := by
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg CW]) hL2
    linarith
  refine ⟨link1Machine k D h δ, fun ℓ v ω z => link1Machine_out_ok hk hD hn2 (hS D _ hD hn2) _, ?_,
    fun f hf xo hxo hmin nz hnz => ?_⟩
  · rw [link1Machine_bound]
    push_cast
    linarith
  · have H : Hyp k D h f xo := ⟨hk, hS, hH, hD, hh0, hh1, hf, hxo, hmin⟩
    refine ⟨fun v => (ecostN_link1_le H (hSN hnz) v).trans (ENNReal.ofReal_le_ofReal ?_), fun v hv hρ => ?_⟩
    · have hpos : 0 ≤ h * anchorHorizon k D h / 2 + 12 := by positivity
      refine mul_le_mul_of_nonneg_right ?_ hpos
      have : (selK δ * selN δ h : ℝ) / anchorHorizon k D h ≤
          (|CW| + 12 + 30000) * log (2 / δ) ^ 2 / (h ^ 2 * anchorHorizon k D h) := by
        rw [← div_div]
        exact div_le_div_of_nonneg_right hKN' hnpos.le
      linarith
    · refine (olawN_link1_bad_le H ((le_abs_self CW).trans (by linarith [abs_nonneg CW])) hδ0 hδ1 (hSN hnz)
        (hWd D hD f hf xo hxo hmin h hh0 hh1 nz hnz) hv hρ).trans (ENNReal.ofReal_le_ofReal ?_)
      have : (12 + |CW|) / anchorHorizon k D h ≤ (|CW| + 12 + 30000) / anchorHorizon k D h :=
        div_le_div_of_nonneg_right (by linarith) hnpos.le
      linarith

/-- **Link 1** under the noise class N3, from Proposition C.1 of the paper under N3, for constants `k` meeting the
conditions of the anchor. -/
theorem link1N (hW : Link1InputsN) (k : LGConst) (hk : k.Valid)
    (hS : ∀ d n : ℕ, 1 ≤ d → 2 ≤ n → (anchorPar k d n).SizeOK) (hH : k.HorizonOK) : ∃ C a, Link1N k C a := by
  obtain ⟨CW, a, hWd⟩ := hW radialExtFacts k hk hS hH
  exact ⟨|CW| + 12 + 30000, a, link1_on subset_rfl k hk hS hH
    fun D hD f hf xo hxo hmin h hh0 hh1 nz hnz => hWd D hD f hf xo hxo hmin h hh0 hh1 _ (Alone.settingN D nz hnz)⟩

end Link1

end BcoDim
