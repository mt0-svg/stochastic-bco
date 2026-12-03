/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Model.Top.WidthMeas
public import BcoDim.Oct30.Anchor.Learner.Stab
public import BcoDim.Oct30.Anchor.Learner.RunFactor
public import BcoDim.Oct30.Model.Top.Link1Sel

@[expose] public section

/-!
# Link 1: the measurable good event, the first frame, the sizes of the selection

* `goodM`: the good event of link 1 with (1c) read on the cut set in the coordinates `u` (`widthU`,
  Top/WidthMeas.lean) and the checks of `LinkFrameOK`; it is measurable (`measurableSet_goodM`) and lies in the good
  event `Link1Good` (`goodM_subset`), on which the two cut sets agree since `S A = A S = I`.
* `linkFrameOK_init`: the frame of the first cloud, `(0, σ₁ I, σ₁⁻¹ I)`, passes the checks; the selection outputs it
  when its candidate fails them, so every output passes them.
* `selK δ = ⌈2 log(2/δ)⌉` rounds of `selN δ h = ⌈400 log(8 selK/δ)/h²⌉` reads: `selFail_le` bounds the bound of
  `selMachine_olawN_bad` (Top/Link1SelProb.lean) by `δ` for clouds with `‖A‖ ≤ (2/D)^{1/2}`, and `selK_mul_selN_le`
  bounds the reads by `30000 log²(2/δ)/h²`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

namespace BcoDim.Oct30

open Anchor

namespace Link1

variable {D : ℕ}

/-! ### The measurable good event -/

/-- The good event of link 1 with (1c) on the cut set in the coordinates `u`, and the checks of `LinkFrameOK`. -/
def goodM (k : LGConst) (C : ℝ) (a : ℕ) (h : ℝ) (f : Euc D → ℝ) (xo v : Euc D) : Set (LinkFrame D) :=
  {fr | LinkFrameOK k h fr ∧
    ∫ w, ext f (fr.1 + fr.2.1 w) ∂(gam D) - f xo ≤ 2 * h ∧
    ‖fr.2.2 (xo - fr.1)‖ ≤ (anchorPar k D (anchorHorizon k D h)).D1 ∧
    ‖fr.2.2 (v - fr.1)‖ ≤ √(1 + linkRho k h f xo v) * (anchorPar k D (anchorHorizon k D h)).D1 ∧
    ∀ l0 : ℝ, f xo ≤ l0 → widthU (ext f) (anchorPar k D (anchorHorizon k D h)).D1 l0 fr.1 fr.2.1 ≤
      C * log (2 * D / h) ^ a * ((l0 - f xo) / h + 1) * D}

variable {k : LGConst} {C : ℝ} {a : ℕ} {h : ℝ} {f : Euc D → ℝ} {xo v : Euc D}

lemma measurableSet_goodM (hf : f ∈ LossB D) : MeasurableSet (goodM k C a h f xo v) := by
  have he : Continuous (ext f) := (LossB.ext_lipschitz hf).continuous
  have hp : Measurable fun fr : LinkFrame D => (fr.1, fr.2.1) := measurable_fst.prodMk measurable_snd.fst
  have h1 : MeasurableSet {fr : LinkFrame D | LinkFrameOK k h fr} := (isClosed_linkFrameOK k h).measurableSet
  have h2 : MeasurableSet {fr : LinkFrame D | ∫ w, ext f (fr.1 + fr.2.1 w) ∂(gam D) - f xo ≤ 2 * h} :=
    measurableSet_le (((measurable_cloudInt he).comp hp).sub_const _) measurable_const
  have hc : ∀ y : Euc D, Continuous fun fr : LinkFrame D => ‖fr.2.2 (y - fr.1)‖ := fun y =>
    (continuous_snd.snd.clm_apply (continuous_const.sub continuous_fst)).norm
  have h3 : MeasurableSet {fr : LinkFrame D | ‖fr.2.2 (xo - fr.1)‖ ≤ (anchorPar k D (anchorHorizon k D h)).D1} :=
    (isClosed_le (hc xo) continuous_const).measurableSet
  have h4 : MeasurableSet {fr : LinkFrame D |
      ‖fr.2.2 (v - fr.1)‖ ≤ √(1 + linkRho k h f xo v) * (anchorPar k D (anchorHorizon k D h)).D1} :=
    (isClosed_le (hc v) continuous_const).measurableSet
  have hB : Continuous fun l0 : ℝ => C * log (2 * D / h) ^ a * ((l0 - f xo) / h + 1) * D :=
    (continuous_const.mul (((continuous_id.sub continuous_const).div_const h).add continuous_const)).mul
      continuous_const
  have h5 := hp (measurableSet_widthOK he (anchorPar k D (anchorHorizon k D h)).D1 (f xo) hB)
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

/-- The measurable good event lies in the good event of link 1. -/
lemma goodM_subset : goodM k C a h f xo v ⊆ {fr | Link1Good k C a h f xo v fr} := by
  rintro fr ⟨hok, h1, h2, h3, h4⟩
  refine ⟨h1, h2, h3, fun l0 hl0 => ?_⟩
  rw [cutFrame_eq_cutU _ _ _ hok.2.1 hok.2.2]
  exact h4 l0 hl0

/-! ### The first frame passes the checks -/

/-- The frame of the first cloud passes the checks of Rule STOP and `S A = A S = I`. -/
lemma linkFrameOK_init (hk : k.Valid) (hD : 1 ≤ D) (hn : 2 ≤ anchorHorizon k D h)
    (hS : (anchorPar k D (anchorHorizon k D h)).SizeOK) :
    LinkFrameOK k h (frOf (Alone.toTup (anchorPar k D (anchorHorizon k D h)).init)) := by
  set n := anchorHorizon k D h
  have hb : Width.Blk k D n := Width.blk_of_p1Step p1Step hk hD hn hS
  have hst := Anchor.Blk.stabAB_init hb
  have hfi := runFactorInv k hk D n hD hn hS (fun _ => 0) 0 (fun _ => 0) (fun _ => 0) 0
  refine ⟨⟨fun x => ?_, hst.2, ?_⟩, hfi.1, hfi.2⟩
  · have h1 := hst.1 x
    have hs : 2 * (anchorPar k D n).sig1 ^ 2 = 2 / D := by
      rw [Width.Blk.sig1_sq hb]
      ring
    rw [hs] at h1
    exact h1
  · show ‖(anchorPar k D n).x0‖ ≤ 1 + √(2 / (D : ℝ)) * √(2 * (anchorPar k D n).Fmax)
    rw [show (anchorPar k D n).x0 = 0 from rfl, norm_zero]
    positivity

/-! ### The sizes of the selection -/

/-- The rounds of the selection, `⌈2 log(2/δ)⌉`. -/
noncomputable def selK (δ : ℝ) : ℕ := ⌈2 * log (2 / δ)⌉₊

/-- The reads per round, `⌈400 log(8 selK/δ)/h²⌉`. -/
noncomputable def selN (δ h : ℝ) : ℕ := ⌈400 * log (8 * selK δ / δ) / h ^ 2⌉₊

variable {δ : ℝ}

lemma half_le_log (hδ0 : 0 < δ) (hδ1 : δ < 1) : 1 / 2 ≤ log (2 / δ) := by
  have h2 : log 2 ≤ log (2 / δ) := log_le_log two_pos (by rw [le_div_iff₀ hδ0]; linarith)
  linarith [Real.log_two_gt_d9]

lemma selK_pos (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 < selK δ :=
  Nat.lt_ceil.2 (by have := half_le_log hδ0 hδ1; push_cast; linarith)

lemma selK_le (hδ0 : 0 < δ) (hδ1 : δ < 1) : (selK δ : ℝ) ≤ 4 * log (2 / δ) := by
  have hL := half_le_log hδ0 hδ1
  have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * log (2 / δ) by linarith)
  unfold selK
  linarith

lemma inv_two_pow_selK_le (hδ0 : 0 < δ) (hδ1 : δ < 1) : (2 : ℝ)⁻¹ ^ selK δ ≤ δ / 2 := by
  have hL := half_le_log hδ0 hδ1
  have hk : 2 * log (2 / δ) ≤ selK δ := Nat.le_ceil _
  have hl2 := Real.log_two_gt_d9
  have h1 : log (2 / δ) ≤ selK δ * log 2 := by nlinarith
  have h2 : 2 / δ ≤ (2 : ℝ) ^ selK δ := by
    rw [← Real.exp_log (show (0 : ℝ) < 2 / δ by positivity), ← Real.rpow_natCast, Real.rpow_def_of_pos two_pos,
      mul_comm]
    exact Real.exp_le_exp.2 h1
  rw [inv_pow]
  calc ((2 : ℝ) ^ selK δ)⁻¹ ≤ (2 / δ)⁻¹ := inv_anti₀ (by positivity) h2
    _ = δ / 2 := by rw [inv_div]

lemma log_selK_le (hδ0 : 0 < δ) (hδ1 : δ < 1) : log (8 * selK δ / δ) ≤ 17 * log (2 / δ) := by
  have hL := half_le_log hδ0 hδ1
  have hk := selK_le hδ0 hδ1
  have hk0 : (0 : ℝ) < selK δ := by exact_mod_cast selK_pos hδ0 hδ1
  have e : 8 * (selK δ : ℝ) / δ = (4 * selK δ) * (2 / δ) := by
    field_simp
    ring
  rw [e, Real.log_mul (by positivity) (by positivity)]
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 * selK δ by positivity)
  linarith

lemma selN_pos (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 0 < h) : 0 < selN δ h := by
  have hk0 : (0 : ℝ) < selK δ := by exact_mod_cast selK_pos hδ0 hδ1
  have h8 : 1 < 8 * (selK δ : ℝ) / δ := by
    rw [lt_div_iff₀ hδ0]
    have : (1 : ℝ) ≤ selK δ := by exact_mod_cast selK_pos hδ0 hδ1
    linarith
  exact Nat.lt_ceil.2 (by push_cast; have := Real.log_pos h8; positivity)

/-- The reads of the selection: `selK selN ≤ 30000 log²(2/δ)/h²`. -/
lemma selK_mul_selN_le (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 0 < h) (hh1 : h ≤ 1) :
    (selK δ : ℝ) * selN δ h ≤ 30000 * log (2 / δ) ^ 2 / h ^ 2 := by
  have hL := half_le_log hδ0 hδ1
  have hk := selK_le hδ0 hδ1
  have hk0 : (0 : ℝ) ≤ selK δ := Nat.cast_nonneg _
  have hlog := log_selK_le hδ0 hδ1
  have hh2 : 0 < h ^ 2 := by positivity
  have hh21 : h ^ 2 ≤ 1 := pow_le_one₀ hh.le hh1
  have hN : (selN δ h : ℝ) ≤ 7000 * log (2 / δ) / h ^ 2 := by
    have h0 : 0 ≤ 400 * log (8 * selK δ / δ) / h ^ 2 := by
      have := (selN_pos hδ0 hδ1 hh)
      have h8 : 1 ≤ 8 * (selK δ : ℝ) / δ := by
        rw [le_div_iff₀ hδ0]
        have : (1 : ℝ) ≤ selK δ := by exact_mod_cast selK_pos hδ0 hδ1
        linarith
      have := Real.log_nonneg h8
      positivity
    have h1 := Nat.ceil_lt_add_one h0
    have h2 : 400 * log (8 * selK δ / δ) / h ^ 2 ≤ 6800 * log (2 / δ) / h ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) hh2.le
    have h3 : (1 : ℝ) ≤ 200 * log (2 / δ) / h ^ 2 := by
      rw [le_div_iff₀ hh2]
      nlinarith
    have e : 6800 * log (2 / δ) / h ^ 2 + 200 * log (2 / δ) / h ^ 2 = 7000 * log (2 / δ) / h ^ 2 := by ring
    unfold selN at h1 ⊢
    linarith
  calc (selK δ : ℝ) * selN δ h ≤ 4 * log (2 / δ) * (7000 * log (2 / δ) / h ^ 2) :=
        mul_le_mul hk hN (Nat.cast_nonneg _) (by linarith)
    _ ≤ 30000 * log (2 / δ) ^ 2 / h ^ 2 := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hh2]
        nlinarith [sq_nonneg (log (2 / δ))]

/-- The tail of one read block: `exp(-selN h²/400) ≤ δ/(8 selK)`. -/
lemma exp_selN_le (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 0 < h) :
    exp (-(selN δ h * h ^ 2 / 400)) ≤ δ / (8 * selK δ) := by
  have hk0 : (0 : ℝ) < selK δ := by exact_mod_cast selK_pos hδ0 hδ1
  have hN : 400 * log (8 * selK δ / δ) / h ^ 2 ≤ selN δ h := Nat.le_ceil _
  have hh2 : 0 < h ^ 2 := by positivity
  have h1 : log (8 * selK δ / δ) ≤ selN δ h * h ^ 2 / 400 := by
    rw [div_le_iff₀ hh2] at hN
    linarith
  calc exp (-(selN δ h * h ^ 2 / 400)) ≤ exp (-log (8 * selK δ / δ)) := Real.exp_le_exp.2 (by linarith)
    _ = δ / (8 * selK δ) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]

/-- The bound `(2/D)^{1/2}` on the factors of the clouds (Rule STOP). -/
noncomputable def lamD (D : ℕ) : ℝ≥0 := ⟨√(2 / (D : ℝ)), Real.sqrt_nonneg _⟩

lemma coe_lamD (D : ℕ) : (lamD D : ℝ) = √(2 / (D : ℝ)) := rfl

/-- The bound of `selMachine_olawN_bad` at `selK`, `selN` and `‖A‖ ≤ (2/D)^{1/2}` is at most `δ`. -/
lemma selFail_le (hD : 1 ≤ D) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 0 < h) :
    (2⁻¹ : ℝ≥0∞) ^ selK δ + selK δ * (2 * ENNReal.ofReal (exp (-(selN δ h * h / 4) ^ 2 /
      (2 * (selN δ h * (((5 / 2 : ℝ≥0) * lamD D : ℝ≥0) : ℝ) ^ 2)))) +
        2 * ENNReal.ofReal (exp (-(selN δ h * h / 4) ^ 2 / (2 * selN δ h)))) ≤ ENNReal.ofReal δ := by
  have hk0 : (0 : ℝ) < selK δ := by exact_mod_cast selK_pos hδ0 hδ1
  have hN0 : (0 : ℝ) < selN δ h := by exact_mod_cast selN_pos hδ0 hδ1 hh
  have hD0 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hE := exp_selN_le hδ0 hδ1 hh
  set N : ℝ := (selN δ h : ℝ)
  set K : ℝ := (selK δ : ℝ)
  have hcast : ((((5 / 2 : ℝ≥0) * lamD D : ℝ≥0) : ℝ)) = 5 / 2 * √(2 / (D : ℝ)) := by
    rw [NNReal.coe_mul, coe_lamD]
    norm_num
  have e1 : (N * h / 4) ^ 2 / (2 * (N * (5 / 2 * √(2 / (D : ℝ))) ^ 2)) = N * h ^ 2 * D / 400 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have b1 : exp (-(N * h / 4) ^ 2 / (2 * (N * (((5 / 2 : ℝ≥0) * lamD D : ℝ≥0) :
      ℝ) ^ 2))) ≤ δ / (8 * K) := by
    rw [hcast, neg_div, e1]
    refine le_trans (Real.exp_le_exp.2 ?_) hE
    have : N * h ^ 2 / 400 ≤ N * h ^ 2 * D / 400 := by
      have : 0 ≤ N * h ^ 2 := by positivity
      nlinarith
    linarith
  have b2 : exp (-(N * h / 4) ^ 2 / (2 * N)) ≤ δ / (8 * K) := by
    refine le_trans (Real.exp_le_exp.2 ?_) hE
    have e2 : (N * h / 4) ^ 2 / (2 * N) = N * h ^ 2 / 32 := by
      field_simp
      ring
    rw [neg_div, e2]
    have : 0 ≤ N * h ^ 2 := by positivity
    linarith
  have b0 : (2⁻¹ : ℝ≥0∞) ^ selK δ ≤ ENNReal.ofReal (δ / 2) := by
    rw [show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) by
      rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat], ← ENNReal.ofReal_pow (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (inv_two_pow_selK_le hδ0 hδ1)
  have hy : 0 ≤ δ / (8 * K) := by positivity
  calc _ ≤ ENNReal.ofReal (δ / 2) + (selK δ : ℝ≥0∞) * (2 * ENNReal.ofReal (δ / (8 * K)) +
        2 * ENNReal.ofReal (δ / (8 * K))) :=
        add_le_add b0 (mul_le_mul_right (add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal b1) 2)
          (mul_le_mul_right (ENNReal.ofReal_le_ofReal b2) 2)) _)
    _ = ENNReal.ofReal (δ / 2 + K * (2 * (δ / (8 * K)) + 2 * (δ / (8 * K)))) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    _ = ENNReal.ofReal δ := by
        congr 1
        field_simp
        ring

end Link1

end BcoDim.Oct30
