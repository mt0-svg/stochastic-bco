/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Count.FinalBound
public import BcoDim.Count.FinalIter
public import BcoDim.Field.Count.Pot

@[expose] public section

/-!
# The final stage of Lemma 4.6 of the paper against a random oracle: the iteration

Field port of BcoDim/Count/FinalIter.lean. The `T` pairs of `finalM` against an oracle `O` centred at `φ` with proxy
`1` (`O.Centred φ 1`), through the potential bookkeeping `PotLeF.iterM_idx` (Field/Count/Pot.lean) in place of
`PotLeN.iterM_idx`: the bounds of N3 for every noise sequence of the class become the single bounds for `O`.

* `pair_valF`: one pair, the value potential `valIdx` with bill `0`;
* `pair_billF`: one pair, the bill potential `billIdx`;
* `finalM_valueF`: `E F_c(m_T) - ψ⋆ ≤ F_c(w) - ψ⋆ + ‖c - w‖²/(2ηT) + ηV/2`;
* `finalM_costF`: the expected bill of the final stage is at most `‖c - w‖²/η + T (2(F_c(w) - ψ⋆) + ηV)`.

The potentials `valIdx`, `billIdx`, `valPot`, `finCst`, their measurability and the sets `runFrom`, `centre` are used
by name from BcoDim/Count/FinalIter.lean.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Count

open BcoDim BcoDim.Stage

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

attribute [local instance] inhabE

variable {P : OctParams} {F : FinPar} {φ : E → ℝ} {ψs L : ℝ}

/-- One pair, the value potential, against an oracle centred at `φ` with proxy `1`. -/
theorem pair_valF (H : FinHyp P F φ ψs L) {O : ROracle E} (hO : O.Centred φ 1) {c w : E} (hw : ‖w - c‖ ≤ F.ρ)
    (s : ℕ) :
    PotLeF (pairM F P) O (fun _ => 0) (valIdx P F φ ψs L c w (s + 1)) (valIdx P F φ ψs L c w s) := by
  refine potLeF_zero_bill fun q => ?_
  by_cases hq : q ∈ {q : FinSt E | q.1 = c ∧ q.2.2.2 + (s + 1) = F.T}
  · have hq' : q.1 = c ∧ q.2.2.2 + (s + 1) = F.T := hq
    obtain ⟨hq1, hqT⟩ := hq'
    have hRHS : valIdx P F φ ψs L c w (s + 1) q =
        valPot P F φ ψs w q + ((s + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (finCst P F φ ψs L c w) := by
      unfold valIdx; rw [potOn, ite_eq_left hq]
    have hm1 : Measurable (valIdx P F φ ψs L c w s) :=
      measurable_potOn (measurableSet_runFrom c s F.T) ((measurable_valPot H w).add measurable_const)
    have hm2 : Measurable fun y : FinSt E =>
        ENNReal.ofReal (((q.2.2.2 : ℝ) + 1) * (Fobj P φ F.lam c
          (((q.2.2.2 : ℝ) / (q.2.2.2 + 1)) • q.2.2.1 + (1 / ((q.2.2.2 : ℝ) + 1)) • q.2.1) - ψs)) +
          (s : ℝ≥0∞) * ENNReal.ofReal (finCst P F φ ψs L c w) + ENNReal.ofReal (F.Apot w y) :=
      measurable_const.add (ENNReal.measurable_ofReal.comp (H.measurable_Apot w))
    have htr := lintegral_olawF_pairM_congr (F := F) (P := P) O q hm1 hm2 fun W Hh => by
      have hmem : F.upd P (q, W) Hh ∈ {q' : FinSt E | q'.1 = c ∧ q'.2.2.2 + s = F.T} :=
        ⟨hq1, by show q.2.2.2 + 1 + s = F.T; omega⟩
      unfold valIdx
      rw [potOn, ite_eq_left hmem]
      have e1 : (F.upd P (q, W) Hh).2.2.2 = q.2.2.2 + 1 := rfl
      have e2 : (F.upd P (q, W) Hh).2.2.1 =
          ((q.2.2.2 : ℝ) / (q.2.2.2 + 1)) • q.2.2.1 + (1 / ((q.2.2.2 : ℝ) + 1)) • q.2.1 := rfl
      have e3 : (F.upd P (q, W) Hh).1 = q.1 := rfl
      unfold valPot
      rw [e1, e2, e3, hq1]
      push_cast
      ring
    rw [htr, hRHS, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    have hcore := pair_coreF H hO q (w := w) (by rw [hq1]; exact hw)
    rw [hq1] at hcore
    have hmean := H.Fobj_mean c q.2.2.1 q.2.1 q.2.2.2
    have hC : ENNReal.ofReal (((q.2.2.2 : ℝ) + 1) * (Fobj P φ F.lam c
          (((q.2.2.2 : ℝ) / (q.2.2.2 + 1)) • q.2.2.1 + (1 / ((q.2.2.2 : ℝ) + 1)) • q.2.1) - ψs)) ≤
        ENNReal.ofReal (q.2.2.2 * (Fobj P φ F.lam c q.2.2.1 - ψs)) +
          ENNReal.ofReal (Fobj P φ F.lam c q.2.1 - ψs) :=
      (ENNReal.ofReal_le_ofReal hmean).trans ENNReal.ofReal_add_le
    have hK : ENNReal.ofReal (Fobj P φ F.lam c w - ψs + F.η / 2 * finV E P L) =
        ENNReal.ofReal (finCst P F φ ψs L c w) := rfl
    rw [hK] at hcore
    unfold valPot
    rw [hq1]
    calc _ ≤ ENNReal.ofReal (q.2.2.2 * (Fobj P φ F.lam c q.2.2.1 - ψs)) +
            ENNReal.ofReal (Fobj P φ F.lam c q.2.1 - ψs) + (s : ℝ≥0∞) * ENNReal.ofReal (finCst P F φ ψs L c w) +
            ∫⁻ y, ENNReal.ofReal (F.Apot w y) ∂((pairM F P).olawF O q) := by gcongr
      _ = ENNReal.ofReal (q.2.2.2 * (Fobj P φ F.lam c q.2.2.1 - ψs)) +
            (s : ℝ≥0∞) * ENNReal.ofReal (finCst P F φ ψs L c w) +
            (ENNReal.ofReal (Fobj P φ F.lam c q.2.1 - ψs) +
              ∫⁻ y, ENNReal.ofReal (F.Apot w y) ∂((pairM F P).olawF O q)) := by ring
      _ ≤ ENNReal.ofReal (q.2.2.2 * (Fobj P φ F.lam c q.2.2.1 - ψs)) +
            (s : ℝ≥0∞) * ENNReal.ofReal (finCst P F φ ψs L c w) +
            (ENNReal.ofReal (F.Apot w q) + ENNReal.ofReal (finCst P F φ ψs L c w)) := by gcongr
      _ = _ := by push_cast; ring
  · have hT : valIdx P F φ ψs L c w (s + 1) q = ⊤ := by unfold valIdx; rw [potOn, ite_eq_right hq]
    rw [hT]
    exact le_top

/-- One pair, the bill potential, against an oracle centred at `φ` with proxy `1`. -/
theorem pair_billF (H : FinHyp P F φ ψs L) {O : ROracle E} (hO : O.Centred φ 1) {c w : E} (hw : ‖w - c‖ ≤ F.ρ)
    (s : ℕ) :
    PotLeF (pairM F P) O (octBill φ ψs) (billIdx P F φ ψs L c w (s + 1)) (billIdx P F φ ψs L c w s) := by
  intro q
  by_cases hq : q ∈ {q : FinSt E | q.1 = c}
  · have hq1 : q.1 = c := hq
    have hRHS : billIdx P F φ ψs L c w (s + 1) q = 2 * ENNReal.ofReal (F.Apot w q) +
        ((s + 1 : ℕ) : ℝ≥0∞) * (2 * ENNReal.ofReal (finCst P F φ ψs L c w)) := by
      unfold billIdx; rw [potOn, ite_eq_left hq]
    have hAm : Measurable fun y : FinSt E => ENNReal.ofReal (F.Apot w y) :=
      ENNReal.measurable_ofReal.comp (H.measurable_Apot w)
    have hm1 : Measurable (billIdx P F φ ψs L c w s) :=
      measurable_potOn (measurableSet_centre c) ((measurable_const.mul hAm).add measurable_const)
    have hm2 : Measurable fun y : FinSt E => (s : ℝ≥0∞) * (2 * ENNReal.ofReal (finCst P F φ ψs L c w)) +
        2 * ENNReal.ofReal (F.Apot w y) := measurable_const.add (measurable_const.mul hAm)
    have htr := lintegral_olawF_pairM_congr (F := F) (P := P) O q hm1 hm2 fun W Hh => by
      unfold billIdx
      rw [potOn, ite_eq_left (show F.upd P (q, W) Hh ∈ {q' : FinSt E | q'.1 = c} from hq1)]
      ring
    rw [htr, hRHS, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ hAm, pairM_ecostF H O q]
    have hcore := pair_coreF H hO q (w := w) (by rw [hq1]; exact hw)
    rw [hq1] at hcore
    have hK : ENNReal.ofReal (Fobj P φ F.lam c w - ψs + F.η / 2 * finV E P L) =
        ENNReal.ofReal (finCst P F φ ψs L c w) := rfl
    rw [hK] at hcore
    have hb : ENNReal.ofReal (2 * (smoothed φ P.s q.2.1 - ψs)) ≤ 2 * ENNReal.ofReal (Fobj P φ F.lam c q.2.1 - ψs) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      gcongr
      exact H.smoothed_le_Fobj c q.2.1
    calc _ ≤ 2 * ENNReal.ofReal (Fobj P φ F.lam c q.2.1 - ψs) +
            ((s : ℝ≥0∞) * (2 * ENNReal.ofReal (finCst P F φ ψs L c w)) +
              2 * ∫⁻ y, ENNReal.ofReal (F.Apot w y) ∂((pairM F P).olawF O q)) := by gcongr
      _ = 2 * (ENNReal.ofReal (Fobj P φ F.lam c q.2.1 - ψs) +
              ∫⁻ y, ENNReal.ofReal (F.Apot w y) ∂((pairM F P).olawF O q)) +
            (s : ℝ≥0∞) * (2 * ENNReal.ofReal (finCst P F φ ψs L c w)) := by ring
      _ ≤ 2 * (ENNReal.ofReal (F.Apot w q) + ENNReal.ofReal (finCst P F φ ψs L c w)) +
            (s : ℝ≥0∞) * (2 * ENNReal.ofReal (finCst P F φ ψs L c w)) := by gcongr
      _ = _ := by push_cast; ring
  · have hT : billIdx P F φ ψs L c w (s + 1) q = ⊤ := by unfold billIdx; rw [potOn, ite_eq_right hq]
    rw [hT]
    exact le_top

/-- The value of the final stage against an oracle centred at `φ` with proxy `1`: for `w ∈ B(c, ρ)`,
`E F_c(m_T) - ψ⋆ ≤ F_c(w) - ψ⋆ + ‖c - w‖²/(2ηT) + ηV/2`. -/
theorem finalM_valueF (H : FinHyp P F φ ψs L) (hT : 1 ≤ F.T) {c w : E} (hw : ‖w - c‖ ≤ F.ρ) {O : ROracle E}
    (hO : O.Centred φ 1) :
    ∫⁻ x, ENNReal.ofReal (Fobj P φ F.lam c x - ψs) ∂((finalM F P).olawF O c) ≤
      ENNReal.ofReal (Fobj P φ F.lam c w - ψs + ‖c - w‖ ^ 2 / (2 * F.η * F.T) + F.η / 2 * finV E P L) := by
  have hpot : PotLeF (finalM F P) O (fun _ => 0) (valIdx P F φ ψs L c w F.T ∘ finInit)
      (fun x => ENNReal.ofReal (F.T * (Fobj P φ F.lam c x - ψs))) := by
    refine PotLeF.andThen measurable_const
      (PotLeF.comap measurable_finInit (PotLeF.iterM_idx measurable_const
        (Ψ := valIdx P F φ ψs L c w) (pair_valF H hO hw) F.T))
      (potLeF_pure measurable_finOut fun q => ?_)
    unfold valIdx
    refine le_potOn fun hq => ?_
    obtain ⟨hq1, hqT⟩ := hq
    have hj : (q.2.2.2 : ℝ) = F.T := by exact_mod_cast (by omega : q.2.2.2 = F.T)
    rw [Nat.cast_zero, zero_mul, add_zero]
    unfold valPot
    rw [hq1, hj]
    exact le_self_add
  have h := hpot c
  rw [show (finalM F P).ecostF O (fun _ => 0) c = 0 by
    simp [Machine.ecostF, Machine.costF_zero_bill], zero_add] at h
  have hη := H.η_pos
  have hT0 : (F.T : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ F.T := by exact_mod_cast hT
    linarith
  have hη0 : F.η ≠ 0 := hη.ne'
  have hTe : (F.T : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show F.T ≠ 0 by omega)
  have hR : (valIdx P F φ ψs L c w F.T ∘ finInit) c =
      ENNReal.ofReal (‖c - w‖ ^ 2 / (2 * F.η)) + F.T * ENNReal.ofReal (finCst P F φ ψs L c w) := by
    simp only [Function.comp_apply, valIdx]
    rw [potOn, ite_eq_left (show finInit c ∈ {q : FinSt E | q.1 = c ∧ q.2.2.2 + F.T = F.T} from
      ⟨rfl, by simp [finInit]⟩)]
    simp [valPot, finInit, FinPar.Apot]
  rw [hR] at h
  have hL : ∀ x, ENNReal.ofReal (F.T * (Fobj P φ F.lam c x - ψs)) =
      (F.T : ℝ≥0∞) * ENNReal.ofReal (Fobj P φ F.lam c x - ψs) := fun x => by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  simp_rw [hL] at h
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)] at h
  rw [← ENNReal.mul_le_mul_iff_right hTe (ENNReal.natCast_ne_top _)]
  refine h.trans (le_of_eq ?_)
  have ha : 0 ≤ ‖c - w‖ ^ 2 / (2 * F.η) := by positivity
  have hb := finCst_nonneg H c w
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add ha (mul_nonneg (Nat.cast_nonneg _) hb)]
  congr 1
  unfold finCst
  field_simp
  ring

/-- The bill of the final stage against an oracle centred at `φ` with proxy `1`: for `w ∈ B(c, ρ)`, at most
`‖c - w‖²/η + T (2(F_c(w) - ψ⋆) + ηV)`. -/
theorem finalM_costF (H : FinHyp P F φ ψs L) {c w : E} (hw : ‖w - c‖ ≤ F.ρ) {O : ROracle E} (hO : O.Centred φ 1) :
    (finalM F P).ecostF O (octBill φ ψs) c ≤
      ENNReal.ofReal (‖c - w‖ ^ 2 / F.η + F.T * (2 * (Fobj P φ F.lam c w - ψs) + F.η * finV E P L)) := by
  have hbm : Measurable (octBill φ ψs) := ENNReal.measurable_ofReal.comp (H.measurable_φ.sub_const _)
  have hpot : PotLeF (finalM F P) O (octBill φ ψs) (billIdx P F φ ψs L c w F.T ∘ finInit) (fun _ => 0) :=
    PotLeF.andThen hbm
      (PotLeF.comap measurable_finInit (PotLeF.iterM_idx hbm
        (Ψ := billIdx P F φ ψs L c w) (pair_billF H hO hw) F.T))
      (potLeF_pure measurable_finOut fun _ => by simp)
  have h := hpot c
  rw [lintegral_zero, add_zero] at h
  refine h.trans (le_of_eq ?_)
  have hη := H.η_pos
  have hA : F.Apot w (finInit c) = ‖c - w‖ ^ 2 / (2 * F.η) := by simp [FinPar.Apot, finInit]
  simp only [Function.comp_apply, billIdx]
  rw [potOn, ite_eq_left (show finInit c ∈ {q : FinSt E | q.1 = c} from rfl), hA]
  have ha : 0 ≤ ‖c - w‖ ^ 2 / (2 * F.η) := by positivity
  have hb := finCst_nonneg H c w
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg (Nat.cast_nonneg _) (by positivity))]
  congr 1
  unfold finCst
  field_simp

end BcoDim.Count
