/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.TeleBill
public import BcoDim.Field.Persp.Spec.Tele
public import BcoDim.Field.Persp.SlotLaw
public import BcoDim.Field.Persp.Seed
public import BcoDim.Field.Persp.RunMeas

/-!
# The bill of the decoded schedule against a random oracle

`psTeleBillF_of : PSRunBillSpecF → PSTeleBillSpecF`, the field form of BcoDim/Persp/TeleBill.lean (the bill of
Theorem "The solve" of the paper). The proof is that of `psTeleBill_of`, with the noise laws replaced by the random oracle `O`: the
inputs of the class `r` have the law `iLaw (psLawsF O)` (`psSlotLawF`), the seed integral is `psSeed_lintegralF` with
the probability measure `O.seqLaw`, and a run is measurable in its inputs with no continuity of the oracle
(`psRunF_measurable`). The lemmas of the N3 file that involve neither the noise nor the run (`rate_ge`, `rate_nonneg`,
`filler`, `lev_mem`, `lintegral_le_of_map`, `ofReal_mul_integral_le`, `path`, `psPlays`) are used as they are.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp

namespace TeleBillAuxF

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F]

omit [FiniteDimensional ℝ E] [BorelSpace E] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- The alive indicator of a run against the oracle `O` lies in `[0, 1]`. -/
theorem live_memF (P : PSParams) (O : ROracle E) (i : PSIn E F) (j : ℕ) (ξ : ℕ → E × O.Θ × O.Θ) (n : ℕ) :
    0 ≤ psLiveF P O i j ξ n ∧ psLiveF P O i j ξ n ≤ 1 := by
  unfold psLiveF sadLive
  split_ifs <;> norm_num

omit [FiniteDimensional ℝ E] [BorelSpace E] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- A run against the oracle `O` makes between `0` and `N` steps at its level. -/
theorem turns_memF (P : PSParams) (O : ROracle E) (i : PSIn E F) (J : ℕ) (u r : Fin 3) (W : ℕ → E)
    (θ : ℕ → O.Θ) :
    0 ≤ psTurnsF P O i J u r W θ ∧ psTurnsF P O i J u r W θ ≤ P.Nst (psLev P J u r) := by
  unfold psTurnsF
  refine ⟨Finset.sum_nonneg fun n _ => (live_memF P O i _ _ n).1, ?_⟩
  refine (Finset.sum_le_sum fun n _ => (live_memF P O i _ _ n).2).trans ?_
  simp

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The inputs of a class are measurable in the directions and the parameters. -/
theorem classIn_measF {Θ : Type} [MeasurableSpace Θ] (r : Fin 3) :
    Measurable fun q : (ℕ → E) × (ℕ → Θ) => psClassInF r q.1 q.2 := by
  unfold psClassInF
  fun_prop

/-- The number of steps of a run against the oracle `O` is measurable in its inputs. -/
theorem stepsF_meas (P : PSParams) (O : ROracle E) (i : PSIn E F) (hP : P.Valid) (hm : ‖i.1‖ < P.CE) (j : ℕ) :
    Measurable fun ξ : ℕ → E × O.Θ × O.Θ => ∑ n ∈ Finset.range (P.Nst j), psLiveF P O i j ξ n :=
  Finset.measurable_sum _ fun n _ => ((psRunF_measurable E F P O i j hP hm).2 n).2

/-- The bill of the reads of a run against the oracle `O` is measurable in its inputs. -/
theorem runBillF_meas (P : PSParams) (O : ROracle E) (b : E → ℝ≥0∞) (i : PSIn E F) (hV : P.Valid)
    (hm : ‖i.1‖ < P.CE) (hb : Measurable b) (j : ℕ) : Measurable (psRunBillF P O b i j) := by
  have hst := (psRunF_measurable E F P O i j hV hm).2
  unfold psRunBillF
  refine Finset.measurable_sum _ fun n _ => ?_
  have hS := (hst n).1
  have hw : Measurable fun ξ : ℕ → E × O.Θ × O.Θ =>
      P.R • ((psStateF P O i j ξ n).2.1⁻¹ • (psStateF P O i j ξ n).1) :=
    (hS.snd.fst.inv.smul hS.fst).const_smul P.R
  have hW : Measurable fun ξ : ℕ → E × O.Θ × O.Θ => (ξ n).1 := (measurable_pi_apply n).fst
  exact (ENNReal.measurable_ofReal.comp (hst n).2).mul
    ((hb.comp (hw.add (hW.const_smul _))).add (hb.comp (hw.sub (hW.const_smul _))))

/-- The number of steps of the run of class `r` is measurable in the directions and the parameters. -/
theorem turnsF_meas (P : PSParams) (O : ROracle E) (i : PSIn E F) (hV : P.Valid) (hm : ‖i.1‖ < P.CE)
    (J : ℕ) (u r : Fin 3) :
    Measurable fun q : (ℕ → E) × (ℕ → O.Θ) => psTurnsF P O i J u r q.1 q.2 :=
  (stepsF_meas P O i hV hm (psLev P J u r)).comp (classIn_measF r)

/-- The decoded bill against the oracle `O` is measurable in the seed and the parameters. -/
theorem billHatF_meas (P : PSParams) (O : ROracle E) (b : E → ℝ≥0∞) (i : PSIn E F) (hV : P.Valid)
    (hm : ‖i.1‖ < P.CE) (hb : Measurable b) : Measurable (psBillHatF P O b i) := by
  have key : ∀ y : ℕ × Fin 3, Measurable fun x : (ℕ → E) × (ℕ → O.Θ) =>
      psBillHatF P O b i ((y.1, y.2, x.1), x.2) := by
    intro y
    have hT := turnsF_meas P O i hV hm y.1 y.2
    have hsup : Measurable fun x : (ℕ → E) × (ℕ → O.Θ) =>
        Finset.univ.sup' Finset.univ_nonempty fun r : Fin 3 => psTurnsF P O i y.1 y.2 r x.1 x.2 := by
      have h := Finset.measurable_sup' (s := (Finset.univ : Finset (Fin 3))) Finset.univ_nonempty
        (f := fun r (x : (ℕ → E) × (ℕ → O.Θ)) => psTurnsF P O i y.1 y.2 r x.1 x.2) fun r _ => hT r
      convert h using 1
      ext x
      simp [Finset.sup'_apply]
    have hRB : Measurable fun x : (ℕ → E) × (ℕ → O.Θ) =>
        ∑ r : Fin 3, psRunBillF P O b i (psLev P y.1 y.2 r) (psClassInF r x.1 x.2) :=
      Finset.measurable_sum (f := fun r (x : (ℕ → E) × (ℕ → O.Θ)) =>
        psRunBillF P O b i (psLev P y.1 y.2 r) (psClassInF r x.1 x.2)) _ fun r _ =>
          (runBillF_meas P O b i hV hm hb _).comp (classIn_measF r)
    have hsum : Measurable fun x : (ℕ → E) × (ℕ → O.Θ) => ∑ r : Fin 3, psTurnsF P O i y.1 y.2 r x.1 x.2 :=
      Finset.measurable_sum (f := fun r (x : (ℕ → E) × (ℕ → O.Θ)) => psTurnsF P O i y.1 y.2 r x.1 x.2) _
        fun r _ => hT r
    have e : (fun x : (ℕ → E) × (ℕ → O.Θ) => psBillHatF P O b i ((y.1, y.2, x.1), x.2)) = fun x =>
        ∑ r : Fin 3, psRunBillF P O b i (psLev P y.1 y.2 r) (psClassInF r x.1 x.2) +
          ENNReal.ofReal (6 * (Finset.univ.sup' Finset.univ_nonempty fun r : Fin 3 =>
            psTurnsF P O i y.1 y.2 r x.1 x.2) - 2 * ∑ r : Fin 3, psTurnsF P O i y.1 y.2 r x.1 x.2) * b 0 :=
      rfl
    rw [e]
    exact hRB.add ((ENNReal.measurable_ofReal.comp ((hsup.const_mul 6).sub (hsum.const_mul 2))).mul_const _)
  have hg : Measurable fun x : ((ℕ → E) × (ℕ → O.Θ)) × (ℕ × Fin 3) =>
      psBillHatF P O b i ((x.2.1, x.2.2, x.1.1), x.1.2) :=
    measurable_from_prod_countable_left fun y => key y
  have hr : Measurable fun p : (ℕ × Fin 3 × (ℕ → E)) × (ℕ → O.Θ) => ((p.1.2.2, p.2), (p.1.1, p.1.2.1)) := by
    fun_prop
  have e : psBillHatF P O b i = (fun x : ((ℕ → E) × (ℕ → O.Θ)) × (ℕ × Fin 3) =>
      psBillHatF P O b i ((x.2.1, x.2.2, x.1.1), x.1.2)) ∘
        fun p : (ℕ × Fin 3 × (ℕ → E)) × (ℕ → O.Θ) => ((p.1.2.2, p.2), (p.1.1, p.1.2.1)) := by
    funext p
    rfl
  rw [e]
  exact hg.comp hr

/-- The reads of the run of class `r` cost at most `2 rate T_r` in mean under the directions and the parameters of
the oracle `O`. -/
theorem readsF (hRB : PSRunBillSpecF) {P : PSParams} {O : ROracle E} {φ : E → ℝ} {b : E → ℝ≥0∞} {fs : ℝ}
    {i : PSIn E F} (hV : P.Valid) (hR : P.Regime) (hd : Module.finrank ℝ E = P.d) (hb : Measurable b)
    (hH : PSHyp P φ b fs i) (hO : PSOracleF O φ i) (hm : ‖i.1‖ < P.CE) {J : ℕ}
    (hJ : J ∈ Finset.Ioc P.j0 P.j1) (u r : Fin 3) :
    ∫⁻ q, psRunBillF P O b i (psLev P J u r) (psClassInF r q.1 q.2)
        ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw ≤
      ∫⁻ q, ENNReal.ofReal (2 * P.rate * psTurnsF P O i J u r q.1 q.2)
        ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw := by
  have hlev := TeleBillAux.lev_mem P hJ u r
  have hJ' := Finset.mem_Ioc.1 hJ
  have hS := stepsF_meas P O i hV hm (psLev P J u r)
  refine TeleBillAux.lintegral_le_of_map (classIn_measF r) (psSlotLawF E O r)
    (runBillF_meas P O b i hV hm hb _) (ENNReal.measurable_ofReal.comp (hS.const_mul (2 * P.rate)))
    ((hRB E F P O φ b fs i (psLev P J u r) hV hR hd hb hH hO hlev.1 (by omega)).trans ?_)
  exact TeleBillAux.ofReal_mul_integral_le hS (fun ξ => Finset.sum_nonneg fun n _ => (live_memF P O i _ ξ n).1)
    (mul_nonneg zero_le_two (TeleBillAux.rate_nonneg P hV))

/-- At a level `j₀ < J ≤ j₁` and a shift `u`, the decoded bill against the oracle `O` costs at most `6 rate N_J` in
mean under the directions and the parameters. -/
theorem perSeedF (hRB : PSRunBillSpecF) {P : PSParams} {O : ROracle E} {φ : E → ℝ} {b : E → ℝ≥0∞} {fs : ℝ}
    {i : PSIn E F} (hV : P.Valid) (hR : P.Regime) (hd : Module.finrank ℝ E = P.d) (hb : Measurable b)
    (hH : PSHyp P φ b fs i) (hO : PSOracleF O φ i) (hm : ‖i.1‖ < P.CE) {J : ℕ}
    (hJ : J ∈ Finset.Ioc P.j0 P.j1) (u : Fin 3) :
    ∫⁻ q, psBillHatF P O b i ((J, u, q.1), q.2)
        ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw ≤
      ENNReal.ofReal (6 * P.rate * P.Nst J) := by
  set μ := (Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw with hμ
  have hmono := (psPlays P hV hR).1
  have hRBm : ∀ r : Fin 3, Measurable fun q : (ℕ → E) × (ℕ → O.Θ) =>
      psRunBillF P O b i (psLev P J u r) (psClassInF r q.1 q.2) :=
    fun r => (runBillF_meas P O b i hV hm hb _).comp (classIn_measF r)
  have hTm : ∀ r : Fin 3, Measurable fun q : (ℕ → E) × (ℕ → O.Θ) =>
      ENNReal.ofReal (2 * P.rate * psTurnsF P O i J u r q.1 q.2) :=
    fun r => ENNReal.measurable_ofReal.comp ((turnsF_meas P O i hV hm J u r).const_mul _)
  have e : ∀ q : (ℕ → E) × (ℕ → O.Θ), psBillHatF P O b i ((J, u, q.1), q.2) =
      ∑ r : Fin 3, psRunBillF P O b i (psLev P J u r) (psClassInF r q.1 q.2) +
        ENNReal.ofReal (6 * (Finset.univ.sup' Finset.univ_nonempty fun r : Fin 3 =>
          psTurnsF P O i J u r q.1 q.2) - 2 * ∑ r : Fin 3, psTurnsF P O i J u r q.1 q.2) * b 0 :=
    fun q => rfl
  simp only [e]
  rw [lintegral_add_left (Finset.measurable_sum _ fun r _ => hRBm r), lintegral_finsetSum _ fun r _ => hRBm r]
  calc ∑ r : Fin 3, ∫⁻ q, psRunBillF P O b i (psLev P J u r) (psClassInF r q.1 q.2) ∂μ +
        ∫⁻ q, ENNReal.ofReal (6 * (Finset.univ.sup' Finset.univ_nonempty fun r : Fin 3 =>
          psTurnsF P O i J u r q.1 q.2) - 2 * ∑ r : Fin 3, psTurnsF P O i J u r q.1 q.2) * b 0 ∂μ
      ≤ ∑ r : Fin 3, ∫⁻ q, ENNReal.ofReal (2 * P.rate * psTurnsF P O i J u r q.1 q.2) ∂μ +
        ∫⁻ q, ENNReal.ofReal (6 * (Finset.univ.sup' Finset.univ_nonempty fun r : Fin 3 =>
          psTurnsF P O i J u r q.1 q.2) - 2 * ∑ r : Fin 3, psTurnsF P O i J u r q.1 q.2) * b 0 ∂μ := by
        exact add_le_add (Finset.sum_le_sum fun r _ => readsF hRB hV hR hd hb hH hO hm hJ u r) le_rfl
    _ = ∫⁻ q, (∑ r : Fin 3, ENNReal.ofReal (2 * P.rate * psTurnsF P O i J u r q.1 q.2) +
        ENNReal.ofReal (6 * (Finset.univ.sup' Finset.univ_nonempty fun r : Fin 3 =>
          psTurnsF P O i J u r q.1 q.2) - 2 * ∑ r : Fin 3, psTurnsF P O i J u r q.1 q.2) * b 0) ∂μ := by
        rw [lintegral_add_left (Finset.measurable_sum _ fun r _ => hTm r), lintegral_finsetSum _ fun r _ => hTm r]
    _ ≤ ∫⁻ _q, ENNReal.ofReal (6 * P.rate * P.Nst J) ∂μ := by
        refine lintegral_mono fun q => ?_
        refine TeleBillAux.path (fun r : Fin 3 => psTurnsF P O i J u r q.1 q.2) P.rate (P.Nst J) (b 0)
          (fun r => (turns_memF P O i J u r q.1 q.2).1) (fun r => ?_) (TeleBillAux.rate_nonneg P hV)
          (TeleBillAux.filler hV hH)
        exact (turns_memF P O i J u r q.1 q.2).2.trans
          (by exact_mod_cast hmono (TeleBillAux.lev_mem P hJ u r).2)
    _ = ENNReal.ofReal (6 * P.rate * P.Nst J) := by
        rw [lintegral_const, measure_univ, mul_one]

end TeleBillAuxF

open TeleBillAuxF in
/-- **Theorem "The solve", bill, against a random oracle.** The decoded bill is at most the per-play rate times the
bound on the expected plays. -/
theorem psTeleBillF_of (hRB : PSRunBillSpecF) : PSTeleBillSpecF := by
  intro E F _ _ _ _ _ _ _ _ _ _ P O φ b fs i hV hR hd hb hH hO
  have hm : ‖i.1‖ < P.CE := lt_of_le_of_lt hH.m_le hV.Cm_lt
  have hrate := TeleBillAux.rate_nonneg P hV
  have hπ := psSeed_aux_piJ_nonneg P hR
  rw [psSeed_lintegralF E (ℕ → O.Θ) P O.seqLaw _ (billHatF_meas P O b i hV hm hb)]
  have h3 : ∀ x : ℝ≥0∞, ∑ _u : Fin 3, (3 : ℝ≥0∞)⁻¹ * x = x := by
    intro x
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, Nat.cast_ofNat,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  calc ∑ j ∈ Finset.Ioc P.j0 P.j1, ENNReal.ofReal (P.πJ j) * ∑ u : Fin 3, (3 : ℝ≥0∞)⁻¹ *
        ∫⁻ q, psBillHatF P O b i ((j, u, q.1), q.2)
          ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw
      ≤ ∑ j ∈ Finset.Ioc P.j0 P.j1, ENNReal.ofReal (P.πJ j) * ∑ _u : Fin 3, (3 : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal (6 * P.rate * P.Nst j) := by
        gcongr with j hj u
        exact perSeedF hRB hV hR hd hb hH hO hm hj u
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
