/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Seed
public import BcoDim.Persp.SlotLaw
public import BcoDim.Persp.Levels
public import BcoDim.Persp.RunMeas
public import BcoDim.Persp.Kernel
public import BcoDim.Persp.TeleBillAuxPath
public import BcoDim.Origin.Gauss.Mono
public import Mathlib.Analysis.Convex.Continuous

/-!
# The bill of the decoded schedule

`psTeleBill_of : PSRunBillSpec → PSTeleBillSpec` (Theorem 6.3 of the paper, the bill). At a level `J` and a shift
`u`, the reads of the run of class `r` have, under the directions and the noise, the law of a run's reads with the
noise laws of its rounds (`psSlot_law`), so they cost at most `2 rate E T_r` in mean (`PSRunBillSpec`), the mean
kept exact. A filler at the frame point `0` costs at most `φ(0) - f⋆ ≤ F_{1/2}(0) - f⋆ ≤ γ_max h ≤ rate` (Jensen,
then (S6)). Path by path the reads' `2 rate T_r` and the fillers' `(6 max_r T_r - 2 Σ_r T_r) rate` add up to
`6 rate max_r T_r ≤ 6 rate N_J`, since `T_r ≤ N` at the run's level and the levels `j₀`, `J`, `J - 1` are at most
`J`. The level and the shift are integrated last (`psSeed_lintegral`), and `6 Σ_J π_J N_J ≤ playsBound`
(`psPlays`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp

namespace TeleBillAux

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F]

/-- The per-play rate is at least the filler's price `γ_max h`. -/
theorem rate_ge (P : PSParams) (hV : P.Valid) : P.γmax * P.h ≤ P.rate := by
  have hZp : 0 ≤ P.Zp := by
    unfold PSParams.Zp
    linarith [psLevels_aux_Z_nonneg P hV, psLevels_aux_Δ0_nonneg P]
  have hpos : 0 ≤ P.h * (P.βB + 4 + 3 * P.ell * P.Zp) :=
    mul_nonneg hV.h_pos.le (by have := hV.βB_nonneg; positivity)
  have e : P.rate = P.γmax * P.h + P.h * (P.βB + 4 + 3 * P.ell * P.Zp) := by
    unfold PSParams.rate
    ring
  linarith

/-- The per-play rate is nonnegative. -/
theorem rate_nonneg (P : PSParams) (hV : P.Valid) : 0 ≤ P.rate :=
  (mul_nonneg hV.γmax_nonneg hV.h_pos.le).trans (rate_ge P hV)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- A filler at the frame point `0` is billed at most the per-play rate. -/
theorem filler {P : PSParams} {φ : E → ℝ} {b : E → ℝ≥0∞} {fs : ℝ} {i : PSIn E F} (hV : P.Valid)
    (hH : PSHyp P φ b fs i) : b 0 ≤ ENNReal.ofReal P.rate := by
  have hL : (0 : ℝ) ≤ 5 / 2 * ‖i.2.1‖ := by positivity
  have hJ := Origin.smoothed_le_smoothed_of_le E φ (5 / 2 * ‖i.2.1‖) 0 (1 / 2) hL (psKernel_lip hH) hH.convex le_rfl
    (by norm_num) 0
  have e : Count.smoothed φ 0 0 = φ 0 := by simp [Count.smoothed]
  have ha := hH.anchor
  have hr := rate_ge P hV
  refine (hH.bill 0).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [e] at hJ
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] in
/-- The alive indicator lies in `[0, 1]`. -/
theorem live_mem (P : PSParams) (φ : E → ℝ) (i : PSIn E F) (j : ℕ) (ξ : ℕ → E × ℝ × ℝ) (n : ℕ) :
    0 ≤ psLive P φ i j ξ n ∧ psLive P φ i j ξ n ≤ 1 := by
  unfold psLive sadLive
  split_ifs <;> norm_num

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] in
/-- A run makes between `0` and `N` steps at its level. -/
theorem turns_mem (P : PSParams) (φ : E → ℝ) (i : PSIn E F) (J : ℕ) (u r : Fin 3) (W : ℕ → E) (z : ℕ → ℝ) :
    0 ≤ psTurns P φ i J u r W z ∧ psTurns P φ i J u r W z ≤ P.Nst (psLev P J u r) := by
  unfold psTurns
  refine ⟨Finset.sum_nonneg fun n _ => (live_mem P φ i _ _ n).1, ?_⟩
  refine (Finset.sum_le_sum fun n _ => (live_mem P φ i _ _ n).2).trans ?_
  simp

/-- At a level `j₀ < J ≤ j₁`, the three runs sit at levels between `j₀` and `J`. -/
theorem lev_mem (P : PSParams) {J : ℕ} (hJ : J ∈ Finset.Ioc P.j0 P.j1) (u r : Fin 3) :
    P.j0 ≤ psLev P J u r ∧ psLev P J u r ≤ J := by
  rw [Finset.mem_Ioc] at hJ
  unfold psLev
  split_ifs <;> omega

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The inputs of a class are measurable in the directions and the noise. -/
theorem classIn_meas (r : Fin 3) :
    Measurable fun q : (ℕ → E) × (ℕ → ℝ) => psClassIn r q.1 q.2 := by
  unfold psClassIn
  refine measurable_pi_iff.2 fun n => ?_
  exact ((measurable_pi_apply _).comp measurable_fst).prodMk
    (((measurable_pi_apply _).comp measurable_snd).prodMk ((measurable_pi_apply _).comp measurable_snd))

/-- The number of steps of a run is measurable in its inputs. -/
theorem steps_meas {P : PSParams} {φ : E → ℝ} {i : PSIn E F} (hV : P.Valid) (hφ : Continuous φ)
    (hm : ‖i.1‖ < P.CE) (j : ℕ) :
    Measurable fun ξ : ℕ → E × ℝ × ℝ => ∑ n ∈ Finset.range (P.Nst j), psLive P φ i j ξ n :=
  Finset.measurable_sum _ fun n _ => ((psRun_measurable E F P φ i j hV hφ hm).2 n).2

/-- The bill of a run's reads is measurable in its inputs. -/
theorem runBill_meas {P : PSParams} {φ : E → ℝ} {b : E → ℝ≥0∞} {i : PSIn E F} (hV : P.Valid)
    (hφ : Continuous φ) (hm : ‖i.1‖ < P.CE) (hb : Measurable b) (j : ℕ) :
    Measurable (psRunBill P φ b i j) := by
  have hst := (psRun_measurable E F P φ i j hV hφ hm).2
  unfold psRunBill
  refine Finset.measurable_sum _ fun n _ => ?_
  have hS := (hst n).1
  have hw : Measurable fun ξ : ℕ → E × ℝ × ℝ =>
      P.R • ((psState P φ i j ξ n).2.1⁻¹ • (psState P φ i j ξ n).1) :=
    (hS.snd.fst.inv.smul hS.fst).const_smul P.R
  have hW : Measurable fun ξ : ℕ → E × ℝ × ℝ => (ξ n).1 := (measurable_pi_apply n).fst
  exact (ENNReal.measurable_ofReal.comp (hst n).2).mul
    ((hb.comp (hw.add (hW.const_smul _))).add (hb.comp (hw.sub (hW.const_smul _))))

/-- The steps of the run of class `r` are measurable in the directions and the noise. -/
theorem turns_meas {P : PSParams} {φ : E → ℝ} {i : PSIn E F} (hV : P.Valid) (hφ : Continuous φ)
    (hm : ‖i.1‖ < P.CE) (J : ℕ) (u r : Fin 3) :
    Measurable fun q : (ℕ → E) × (ℕ → ℝ) => psTurns P φ i J u r q.1 q.2 :=
  (steps_meas hV hφ hm (psLev P J u r)).comp (classIn_meas r)

/-- The decoded bill is measurable in the seed and the noise. -/
theorem billHat_meas {P : PSParams} {φ : E → ℝ} {b : E → ℝ≥0∞} {i : PSIn E F} (hV : P.Valid)
    (hφ : Continuous φ) (hm : ‖i.1‖ < P.CE) (hb : Measurable b) :
    Measurable (psBillHat P φ b i) := by
  have key : ∀ y : ℕ × Fin 3, Measurable fun x : (ℕ → E) × (ℕ → ℝ) => psBillHat P φ b i ((y.1, y.2, x.1), x.2) := by
    intro y
    have hT := turns_meas hV hφ hm y.1 y.2
    have hsup : Measurable fun x : (ℕ → E) × (ℕ → ℝ) =>
        Finset.univ.sup' Finset.univ_nonempty fun r : Fin 3 => psTurns P φ i y.1 y.2 r x.1 x.2 := by
      have h := Finset.measurable_sup' (s := (Finset.univ : Finset (Fin 3))) Finset.univ_nonempty
        (f := fun r (x : (ℕ → E) × (ℕ → ℝ)) => psTurns P φ i y.1 y.2 r x.1 x.2) fun r _ => hT r
      convert h using 1
      ext x
      simp [Finset.sup'_apply]
    have hRB : Measurable fun x : (ℕ → E) × (ℕ → ℝ) =>
        ∑ r : Fin 3, psRunBill P φ b i (psLev P y.1 y.2 r) (psClassIn r x.1 x.2) :=
      Finset.measurable_sum (f := fun r (x : (ℕ → E) × (ℕ → ℝ)) =>
        psRunBill P φ b i (psLev P y.1 y.2 r) (psClassIn r x.1 x.2)) _ fun r _ =>
          (runBill_meas hV hφ hm hb _).comp (classIn_meas r)
    have hsum : Measurable fun x : (ℕ → E) × (ℕ → ℝ) => ∑ r : Fin 3, psTurns P φ i y.1 y.2 r x.1 x.2 :=
      Finset.measurable_sum (f := fun r (x : (ℕ → E) × (ℕ → ℝ)) => psTurns P φ i y.1 y.2 r x.1 x.2) _
        fun r _ => hT r
    have e : (fun x : (ℕ → E) × (ℕ → ℝ) => psBillHat P φ b i ((y.1, y.2, x.1), x.2)) = fun x =>
        ∑ r : Fin 3, psRunBill P φ b i (psLev P y.1 y.2 r) (psClassIn r x.1 x.2) +
          ENNReal.ofReal (6 * (Finset.univ.sup' Finset.univ_nonempty fun r : Fin 3 =>
            psTurns P φ i y.1 y.2 r x.1 x.2) - 2 * ∑ r : Fin 3, psTurns P φ i y.1 y.2 r x.1 x.2) * b 0 :=
      rfl
    rw [e]
    exact hRB.add ((ENNReal.measurable_ofReal.comp ((hsup.const_mul 6).sub (hsum.const_mul 2))).mul_const _)
  have hg : Measurable fun x : ((ℕ → E) × (ℕ → ℝ)) × (ℕ × Fin 3) =>
      psBillHat P φ b i ((x.2.1, x.2.2, x.1.1), x.1.2) :=
    measurable_from_prod_countable_left fun y => key y
  have hr : Measurable fun p : (ℕ × Fin 3 × (ℕ → E)) × (ℕ → ℝ) => ((p.1.2.2, p.2), (p.1.1, p.1.2.1)) := by
    fun_prop
  have e : psBillHat P φ b i = (fun x : ((ℕ → E) × (ℕ → ℝ)) × (ℕ × Fin 3) =>
      psBillHat P φ b i ((x.2.1, x.2.2, x.1.1), x.1.2)) ∘
        fun p : (ℕ × Fin 3 × (ℕ → E)) × (ℕ → ℝ) => ((p.1.2.2, p.2), (p.1.1, p.1.2.1)) := by
    funext p
    rfl
  rw [e]
  exact hg.comp hr

/-- A transfer of an inequality of lower integrals along a measurable map with a given image law. -/
theorem lintegral_le_of_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} {g : α → β} (hg : Measurable g) (hmap : μ.map g = ν) {f h : β → ℝ≥0∞} (hf : Measurable f)
    (hh : Measurable h) (hle : ∫⁻ y, f y ∂ν ≤ ∫⁻ y, h y ∂ν) : ∫⁻ x, f (g x) ∂μ ≤ ∫⁻ x, h (g x) ∂μ := by
  rw [← lintegral_map hf hg, ← lintegral_map hh hg, hmap]
  exact hle

/-- `c E S ≤ E[c S]` for a nonnegative measurable `S` and `c ≥ 0`, with no integrability needed. -/
theorem ofReal_mul_integral_le {β : Type*} [MeasurableSpace β] {ν : Measure β} {S : β → ℝ} (hS : Measurable S)
    (h0 : ∀ y, 0 ≤ S y) {c : ℝ} (hc : 0 ≤ c) :
    ENNReal.ofReal (c * ∫ y, S y ∂ν) ≤ ∫⁻ y, ENNReal.ofReal (c * S y) ∂ν := by
  rw [← integral_const_mul, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun y => mul_nonneg hc (h0 y)) (hS.const_mul c).aestronglyMeasurable]
  exact ENNReal.ofReal_toReal_le

/-- The reads of the run of class `r` cost at most `2 rate T_r` in mean under the directions and the noise. -/
theorem reads (hRB : PSRunBillSpec) {P : PSParams} {φ : E → ℝ} {b : E → ℝ≥0∞} {fs : ℝ} {i : PSIn E F}
    {N : NoiseSeq} (hV : P.Valid) (hR : P.Regime) (hd : Module.finrank ℝ E = P.d) (hb : Measurable b)
    (hH : PSHyp P φ b fs i) (hN : N ∈ noiseN3) (hφ : Continuous φ) (hm : ‖i.1‖ < P.CE) {J : ℕ}
    (hJ : J ∈ Finset.Ioc P.j0 P.j1) (u r : Fin 3) :
    ∫⁻ q, psRunBill P φ b i (psLev P J u r) (psClassIn r q.1 q.2)
        ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N) ≤
      ∫⁻ q, ENNReal.ofReal (2 * P.rate * psTurns P φ i J u r q.1 q.2)
        ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N) := by
  have hlev := lev_mem P hJ u r
  have hJ' := Finset.mem_Ioc.1 hJ
  have hS := steps_meas hV hφ hm (psLev P J u r)
  refine lintegral_le_of_map (classIn_meas r) (psSlot_law E N r) (runBill_meas hV hφ hm hb _)
    (ENNReal.measurable_ofReal.comp (hS.const_mul (2 * P.rate)))
    ((hRB E F P φ b fs i (psLev P J u r) _ _ hV hR hd hb hH (fun n => hN _) (fun n => hN _) hlev.1
      (by omega)).trans ?_)
  exact ofReal_mul_integral_le hS (fun ξ => Finset.sum_nonneg fun n _ => (live_mem P φ i _ ξ n).1)
    (mul_nonneg zero_le_two (rate_nonneg P hV))

/-- At a level `j₀ < J ≤ j₁` and a shift `u`, the decoded bill costs at most `6 rate N_J` in mean under the
directions and the noise. -/
theorem perSeed (hRB : PSRunBillSpec) {P : PSParams} {φ : E → ℝ} {b : E → ℝ≥0∞} {fs : ℝ} {i : PSIn E F}
    {N : NoiseSeq} (hV : P.Valid) (hR : P.Regime) (hd : Module.finrank ℝ E = P.d) (hb : Measurable b)
    (hH : PSHyp P φ b fs i) (hN : N ∈ noiseN3) (hφ : Continuous φ) (hm : ‖i.1‖ < P.CE) {J : ℕ}
    (hJ : J ∈ Finset.Ioc P.j0 P.j1) (u : Fin 3) :
    ∫⁻ q, psBillHat P φ b i ((J, u, q.1), q.2) ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N) ≤
      ENNReal.ofReal (6 * P.rate * P.Nst J) := by
  set μ := (Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N) with hμ
  have hmono := (psPlays P hV hR).1
  have hRBm : ∀ r : Fin 3, Measurable fun q : (ℕ → E) × (ℕ → ℝ) =>
      psRunBill P φ b i (psLev P J u r) (psClassIn r q.1 q.2) :=
    fun r => (runBill_meas hV hφ hm hb _).comp (classIn_meas r)
  have hTm : ∀ r : Fin 3, Measurable fun q : (ℕ → E) × (ℕ → ℝ) =>
      ENNReal.ofReal (2 * P.rate * psTurns P φ i J u r q.1 q.2) :=
    fun r => ENNReal.measurable_ofReal.comp ((turns_meas hV hφ hm J u r).const_mul _)
  have e : ∀ q : (ℕ → E) × (ℕ → ℝ), psBillHat P φ b i ((J, u, q.1), q.2) =
      ∑ r : Fin 3, psRunBill P φ b i (psLev P J u r) (psClassIn r q.1 q.2) +
        ENNReal.ofReal (6 * (Finset.univ.sup' Finset.univ_nonempty fun r : Fin 3 =>
          psTurns P φ i J u r q.1 q.2) - 2 * ∑ r : Fin 3, psTurns P φ i J u r q.1 q.2) * b 0 :=
    fun q => rfl
  simp only [e]
  rw [lintegral_add_left (Finset.measurable_sum _ fun r _ => hRBm r), lintegral_finsetSum _ fun r _ => hRBm r]
  calc ∑ r : Fin 3, ∫⁻ q, psRunBill P φ b i (psLev P J u r) (psClassIn r q.1 q.2) ∂μ +
        ∫⁻ q, ENNReal.ofReal (6 * (Finset.univ.sup' Finset.univ_nonempty fun r : Fin 3 =>
          psTurns P φ i J u r q.1 q.2) - 2 * ∑ r : Fin 3, psTurns P φ i J u r q.1 q.2) * b 0 ∂μ
      ≤ ∑ r : Fin 3, ∫⁻ q, ENNReal.ofReal (2 * P.rate * psTurns P φ i J u r q.1 q.2) ∂μ +
        ∫⁻ q, ENNReal.ofReal (6 * (Finset.univ.sup' Finset.univ_nonempty fun r : Fin 3 =>
          psTurns P φ i J u r q.1 q.2) - 2 * ∑ r : Fin 3, psTurns P φ i J u r q.1 q.2) * b 0 ∂μ := by
        exact add_le_add (Finset.sum_le_sum fun r _ => reads hRB hV hR hd hb hH hN hφ hm hJ u r) le_rfl
    _ = ∫⁻ q, (∑ r : Fin 3, ENNReal.ofReal (2 * P.rate * psTurns P φ i J u r q.1 q.2) +
        ENNReal.ofReal (6 * (Finset.univ.sup' Finset.univ_nonempty fun r : Fin 3 =>
          psTurns P φ i J u r q.1 q.2) - 2 * ∑ r : Fin 3, psTurns P φ i J u r q.1 q.2) * b 0) ∂μ := by
        rw [lintegral_add_left (Finset.measurable_sum _ fun r _ => hTm r), lintegral_finsetSum _ fun r _ => hTm r]
    _ ≤ ∫⁻ _q, ENNReal.ofReal (6 * P.rate * P.Nst J) ∂μ := by
        refine lintegral_mono fun q => ?_
        refine path (fun r : Fin 3 => psTurns P φ i J u r q.1 q.2) P.rate (P.Nst J) (b 0)
          (fun r => (turns_mem P φ i J u r q.1 q.2).1) (fun r => ?_) (rate_nonneg P hV) (filler hV hH)
        exact (turns_mem P φ i J u r q.1 q.2).2.trans (by exact_mod_cast hmono (lev_mem P hJ u r).2)
    _ = ENNReal.ofReal (6 * P.rate * P.Nst J) := by
        rw [lintegral_const, measure_univ, mul_one]

end TeleBillAux

open TeleBillAux in
/-- **Theorem "The solve", bill.** The decoded bill is at most the per-play rate times the bound on the expected
plays. -/
theorem psTeleBill_of (hRB : PSRunBillSpec) : PSTeleBillSpec := by
  intro E F _ _ _ _ _ _ _ _ _ _ P φ b fs i N hV hR hd hb hH hN
  have hφ : Continuous φ := continuousOn_univ.1 (ConvexOn.continuousOn isOpen_univ hH.convex)
  have hm : ‖i.1‖ < P.CE := lt_of_le_of_lt hH.m_le hV.Cm_lt
  have hrate := rate_nonneg P hV
  have hπ := psSeed_aux_piJ_nonneg P hR
  rw [psSeed_lintegral E P N _ (billHat_meas hV hφ hm hb)]
  have h3 : ∀ x : ℝ≥0∞, ∑ _u : Fin 3, (3 : ℝ≥0∞)⁻¹ * x = x := by
    intro x
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, Nat.cast_ofNat,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  calc ∑ j ∈ Finset.Ioc P.j0 P.j1, ENNReal.ofReal (P.πJ j) * ∑ u : Fin 3, (3 : ℝ≥0∞)⁻¹ *
        ∫⁻ q, psBillHat P φ b i ((j, u, q.1), q.2) ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N)
      ≤ ∑ j ∈ Finset.Ioc P.j0 P.j1, ENNReal.ofReal (P.πJ j) * ∑ _u : Fin 3, (3 : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal (6 * P.rate * P.Nst j) := by
        gcongr with j hj u
        exact perSeed hRB hV hR hd hb hH hN hφ hm hj u
    _ = ∑ j ∈ Finset.Ioc P.j0 P.j1, ENNReal.ofReal (P.πJ j * (6 * P.rate * P.Nst j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [h3, ENNReal.ofReal_mul (hπ j)]
    _ = ENNReal.ofReal (∑ j ∈ Finset.Ioc P.j0 P.j1, P.πJ j * (6 * P.rate * P.Nst j)) :=
        (ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hπ j) (by positivity)).symm
    _ ≤ ENNReal.ofReal (P.rate * P.playsBound) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : ∑ j ∈ Finset.Ioc P.j0 P.j1, P.πJ j * (6 * P.rate * P.Nst j) =
            P.rate * (6 * ∑ j ∈ Finset.Ioc P.j0 P.j1, P.πJ j * P.Nst j) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [e]
        exact mul_le_mul_of_nonneg_left (psPlays P hV hR).2 hrate

end BcoDim.Persp
