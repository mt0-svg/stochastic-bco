/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Model.Top.Link1Good
public import BcoDim.Oct30.Model.Top.Link1SelProb

@[expose] public section

/-!
# The level `λ_t` of the top octave

step 2 of Algorithm 8.1 of the paper and the event (2b) as `FaLeaderHyp.level` reads it:
after link 1 has handed on the first frame `fr₁ = (m₁, A₁, S₁)`, read the cloud
`m₁ + A₁ W` `N_r` times with fresh Gaussian vectors, correct each read `y` at `x` by `β(max(1, |x|))`, and set
`λ_t` to the mean of the corrected reads plus `4 h`. Off two events of small probability the mean is within `h/2` of
`E e(m₁ + A₁ W)`, so `λ_t` lies in the window `[E e(m₁ + A₁ W) + 3.5 h, E e(m₁ + A₁ W) + 4.5 h]`.

The machine is the read schedule of the selection of link 1 (`selPt`, `selEst`, Top/Link1Sel.lean) on the record
whose every round is `fr₁` (`lvIn`), one candidate, `N_r` reads: `levelM`. Its input is the pair `(c, fr₁)` of the
run (the supplied centre and the first frame).

* `levelM_olawN_bad`: the level leaves the window with probability at most
  `2 exp(-N_r h² D/400) + 2 exp(-N_r h²/32)` under every noise of the class N3, when `‖A₁‖ ≤ (2/D)^{1/2}`
  (`selSeed_selEW_le`, `noise_selEz_leN`, `selEst_close`).
* `levelM_ecostN_le`: its expected bill is `N_r` times the mean bill of the cloud, at most
  `N_r (E e(m₁ + A₁ W) - f(x°))` for a minimiser `x°`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

namespace BcoDim.Oct30

open Anchor Link1

namespace Level

variable {D : ℕ}

/-- The record whose every round is the first frame. -/
def lvIn (q : Euc D × LinkFrame D) : SelIn D := (q.1, fun _ => (q.2.1, q.2.2.1, q.2.2.2, 0))

lemma measurable_lvIn : Measurable (lvIn (D := D)) :=
  measurable_fst.prodMk (measurable_pi_iff.2 fun _ =>
    measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk (measurable_snd.snd.snd.prodMk measurable_const)))

/-- The level: the mean of the `N_r` corrected reads plus `4 h`. -/
noncomputable def lvOut (Nr : ℕ) (h : ℝ) (q : SelIn D × SelSeed D 0) (H : ℕ → ℝ) : ℝ := selEst Nr q H 0 + 4 * h

lemma measurable_lvOut (Nr : ℕ) (h : ℝ) :
    Measurable fun p : (SelIn D × SelSeed D 0) × (ℕ → ℝ) => lvOut Nr h p.1 p.2 := by
  have hx : ∀ t, Measurable fun p : (SelIn D × SelSeed D 0) × (ℕ → ℝ) => max (1 : ℝ) ‖selPt Nr t p.1‖ :=
    fun t => measurable_const.max ((measurable_selPt Nr t).comp measurable_fst).norm
  unfold lvOut selEst
  refine ((Finset.measurable_sum _ fun r _ => ?_).div_const _).add_const _
  exact ((measurable_pi_apply _).comp measurable_snd).add (measurable_betaR.comp (hx _))

/-- **The level machine**: `N_r` reads of the cloud of the first frame, then the mean plus `4 h`. -/
noncomputable def levelM (D Nr : ℕ) (h : ℝ) : Machine (Euc D) (Euc D × LinkFrame D) ℝ :=
  (fixedRead (selSeed D 0) Nr (pt := selPt Nr) (measurable_selPt Nr) (g := lvOut Nr h)
    (measurable_lvOut Nr h)).comap lvIn measurable_lvIn

lemma levelM_bound (Nr : ℕ) (h : ℝ) : (levelM D Nr h).bound = Nr := rfl

/-- The mean of `e = ext f` on the cloud of a frame. -/
noncomputable def cloudMeanFr (f : Euc D → ℝ) (fr : LinkFrame D) : ℝ := ∫ w, ext f (fr.1 + fr.2.1 w) ∂gam D

/-- The window of the level. -/
def lvWin (f : Euc D → ℝ) (h : ℝ) (fr : LinkFrame D) : Set ℝ :=
  {l | cloudMeanFr f fr + 3.5 * h ≤ l ∧ l ≤ cloudMeanFr f fr + 4.5 * h}

lemma measurableSet_lvWin (f : Euc D → ℝ) (h : ℝ) (fr : LinkFrame D) : MeasurableSet (lvWin f h fr) :=
  (measurableSet_le measurable_const measurable_id).inter (measurableSet_le measurable_id measurable_const)

variable {f : Euc D → ℝ}

lemma cloudF_lvIn (q : Euc D × LinkFrame D) (a : ℕ) : cloudF f (lvIn q) a = cloudMeanFr f q.2 := rfl

/-- **The level leaves its window** with probability at most `2 exp(-N_r h² D/400) + 2 exp(-N_r h²/32)`. -/
theorem levelM_olawN_bad {N : NoiseSeq} (hN : N ∈ noiseN3) (hf : f ∈ LossB D) (hD : 1 ≤ D) {Nr : ℕ}
    (hNr : 0 < Nr) {h : ℝ} (hh : 0 ≤ h) (q : Euc D × LinkFrame D) (hA : ‖q.2.2.1‖ ≤ √(2 / (D : ℝ))) :
    (levelM D Nr h).olawN N (physOracle f) q (lvWin f h q.2)ᶜ ≤
      2 * ENNReal.ofReal (exp (-(Nr * h ^ 2 * D / 400))) + 2 * ENNReal.ofReal (exp (-(Nr * h ^ 2 / 32))) := by
  set i := lvIn q with hi
  have hmeasI : Measurable ((lvWin f h q.2)ᶜ.indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator (measurableSet_lvWin f h q.2).compl
  have hEW := measurableSet_selEW (m := 0) (i := i) (N := Nr) (h := h) hf 0
  have hEz := measurableSet_selEz (N := Nr) (h := h) 0
  have hLip : ∀ a : Fin (0 + 1), ‖(i.2 a).2.1‖ ≤ lamD D := fun _ => by rw [coe_lamD]; exact hA
  rw [levelM, Machine.olawN_comap, ← lintegral_indicator_one (measurableSet_lvWin f h q.2).compl,
    Machine.lintegral_olawN_fixedRead _ _ _ _ (LossB.measurable_physOracle hf) i hmeasI]
  have hpt : ∀ (ω : SelSeed D 0) (z : ℕ → ℝ), (lvWin f h q.2)ᶜ.indicator (1 : ℝ → ℝ≥0∞)
      (lvOut Nr h (i, ω) (fixedHist (physOracle f) (selPt Nr) Nr (i, ω) z)) ≤
      (selEW f i Nr h 0).indicator (1 : SelSeed D 0 → ℝ≥0∞) ω + (selEz Nr h 0).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) z := by
    intro ω z
    have hle1 : ∀ x : ℝ, (lvWin f h q.2)ᶜ.indicator (1 : ℝ → ℝ≥0∞) x ≤ 1 := fun x => by
      by_cases hx : x ∈ (lvWin f h q.2)ᶜ <;> simp [hx]
    by_cases hW : ω ∈ selEW f i Nr h 0
    · rw [Set.indicator_of_mem hW]
      exact (hle1 _).trans le_self_add
    by_cases hz : z ∈ selEz Nr h 0
    · rw [Set.indicator_of_mem hz]
      exact (hle1 _).trans le_add_self
    have hc := selEst_close (k := 1) hNr Nat.one_pos ω z hW hz
    rw [one_mul, cloudF_lvIn] at hc
    have hin : lvOut Nr h (i, ω) (fixedHist (physOracle f) (selPt Nr) Nr (i, ω) z) ∈ lvWin f h q.2 := by
      have hc' := abs_lt.1 hc
      unfold lvOut lvWin
      constructor <;> linarith [hc'.1, hc'.2]
    rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hin)]
    exact zero_le
  calc ∫⁻ ω, ∫⁻ z, (lvWin f h q.2)ᶜ.indicator 1
        (lvOut Nr h (i, ω) (fixedHist (physOracle f) (selPt Nr) Nr (i, ω) z)) ∂noiseOf N ∂selSeed D 0
      ≤ ∫⁻ ω, ∫⁻ z, ((selEW f i Nr h 0).indicator (1 : SelSeed D 0 → ℝ≥0∞) ω +
          (selEz Nr h 0).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) z) ∂noiseOf N ∂selSeed D 0 :=
        lintegral_mono fun ω => lintegral_mono fun z => hpt ω z
    _ = ∫⁻ ω, ((selEW f i Nr h 0).indicator (1 : SelSeed D 0 → ℝ≥0∞) ω + noiseOf N (selEz Nr h 0))
          ∂selSeed D 0 := by
        refine lintegral_congr fun ω => ?_
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_one hEz]
    _ = selSeed D 0 (selEW f i Nr h 0) + noiseOf N (selEz Nr h 0) := by
        rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hEW, lintegral_const, measure_univ,
          mul_one]
    _ ≤ 2 * ENNReal.ofReal (exp (-(Nr * h ^ 2 * D / 400))) + 2 * ENNReal.ofReal (exp (-(Nr * h ^ 2 / 32))) := by
        refine add_le_add ((selSeed_selEW_le hf hLip hNr hh 0).trans (le_of_eq ?_))
          ((noise_selEz_leN hN hh 0).trans (le_of_eq ?_))
        · have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
          have hcast : ((((5 / 2 : ℝ≥0) * lamD D : ℝ≥0) : ℝ)) = 5 / 2 * √(2 / (D : ℝ)) := by
            rw [NNReal.coe_mul, coe_lamD]
            norm_num
          rw [hcast]
          congr 3
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          rcases Nat.eq_zero_or_pos Nr with h0 | h0
          · omega
          have : (0 : ℝ) < Nr := by exact_mod_cast h0
          field_simp
          ring
        · congr 3
          have : (0 : ℝ) < Nr := by exact_mod_cast hNr
          field_simp
          ring

/-- **The bill of the level**: `N_r` times the mean bill of the cloud of the first frame, at most
`N_r (E e(m₁ + A₁ W) - f(x°))`. -/
theorem levelM_ecostN_le {N : NoiseSeq} (hf : f ∈ LossB D) {xo : Euc D} (hfxo : f xo = minB f) (Nr : ℕ) (h : ℝ)
    (q : Euc D × LinkFrame D) :
    (levelM D Nr h).ecostN N (physOracle f) (physBill f) q ≤
      Nr * ENNReal.ofReal (cloudMeanFr f q.2 - f xo) := by
  have hb := LossB.measurable_physBill hf
  have hint := integrable_lip_play (LossB.ext_lipschitz hf) q.2.1 q.2.2.1
  have hcl : ∫⁻ w, physBill f (q.2.1 + q.2.2.1 w) ∂gam D ≤ ENNReal.ofReal (cloudMeanFr f q.2 - f xo) := by
    calc ∫⁻ w, physBill f (q.2.1 + q.2.2.1 w) ∂gam D
        ≤ ∫⁻ w, ENNReal.ofReal (ext f (q.2.1 + q.2.2.1 w) - f xo) ∂gam D :=
          lintegral_mono fun w => ENNReal.ofReal_le_ofReal (hfxo ▸ excess_le_ext (f := f) _)
      _ = ENNReal.ofReal (∫ w, (ext f (q.2.1 + q.2.2.1 w) - f xo) ∂gam D) :=
          (ofReal_integral_eq_lintegral_ofReal (hint.sub (integrable_const _))
            (ae_of_all _ fun w => sub_nonneg.2 (hfxo ▸ LossB.minB_le_ext hf _))).symm
      _ = ENNReal.ofReal (cloudMeanFr f q.2 - f xo) := by
          rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
          rfl
  rw [levelM, Machine.ecostN_comap, Machine.fixedRead_ecostN _ _ _ _ hb,
    lintegral_finsetSum (range Nr) (f := fun t (ω : SelSeed D 0) => physBill f (selPt Nr t (lvIn q, ω)))
      fun t _ => hb.comp ((measurable_selPt Nr t).comp (measurable_const.prodMk measurable_id))]
  calc ∑ t ∈ range Nr, ∫⁻ ω, physBill f (selPt Nr t (lvIn q, ω)) ∂selSeed D 0
      = ∑ _t ∈ range Nr, ∫⁻ w, physBill f (q.2.1 + q.2.2.1 w) ∂gam D := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [lintegral_selPt hb (lvIn q) t]
        rw [show ((0 : ℕ) : ℝ≥0∞) + 1 = 1 by simp, inv_one, one_mul, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
        rfl
    _ ≤ ∑ _t ∈ range Nr, ENNReal.ofReal (cloudMeanFr f q.2 - f xo) := Finset.sum_le_sum fun _ _ => hcl
    _ = Nr * ENNReal.ofReal (cloudMeanFr f q.2 - f xo) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Level

end BcoDim.Oct30
