/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.RunLedger
public import BcoDim.Count.LedgerLevel
public import BcoDim.Count.SolveInnerMgf
public import BcoDim.Count.SolveStep
public import BcoDim.Count.TiltClip
public import BcoDim.Count.Bill.SpecFail
public import BcoDim.Count.RunEvents

@[expose] public section

/-!
# The run's failure potential (the events lemma on the run)

The failure potential of the run at the start of a stage (`fail0`), after its tilt (`fail1`) and after its stage
(`fail2`): the indicator that a record has failed its events while the ones before it met theirs and the ledgers
(`Failed`), the indicators of the tilt's and the stage's events of the stage under way, the probabilities of the
events still to come (`p = p_st + δ_T/K + p_v` a stage) and the four ledgers' frozen exponentials (`ledAll`). It is
`⊤` off the run's reachable states.

* Every record before `n` meets its events and the ledgers (`AllOK`) unless the potential is at least `1`
  (`one_le_of_not_allOK`); then the records give `PathFacts` and the induction applies (`allOK_center_good`,
  `allOK_zSum_le`, `allOK_step_le`, `allOK_out_le`).
* Each call's mean of the next value is at most the current one (`fail0_tilt`, `fail1_stage`, `fail2_solve`); the
  value after the tilt is at least `1` at a bad centre (`one_le_fail1`), after the stage at a bad input of the solve
  (`one_le_fail2`, the sign term's share by a record with a null solve error), at an aborted state
  (`one_le_fail0_of_dead`); at the start it is at most `K p_st + 2δ + K p_v + δ_T` (`fail0_init_le`).

`failBill` proves `FailBillSpec` (Bill/SpecFail.lean).
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace ENNReal
open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Count.Run

/-- The indicator of a proposition. -/
noncomputable def indP (P : Prop) : ℝ≥0∞ := by
  classical
  exact if P then 1 else 0

lemma indP_of {P : Prop} (h : P) : indP P = 1 := by
  classical
  simp [indP, h]

lemma indP_of_not {P : Prop} (h : ¬ P) : indP P = 0 := by
  classical
  simp [indP, h]

lemma indP_mono {P Q : Prop} (h : P → Q) : indP P ≤ indP Q := by
  classical
  by_cases hP : P
  · rw [indP_of hP, indP_of (h hP)]
  · rw [indP_of_not hP]; exact zero_le

lemma indP_eq_indicator {α : Type*} (P : Prop) (A : Set α) (x : α) (h : P ↔ x ∈ A) :
    indP P = A.indicator 1 x := by
  classical
  by_cases hx : x ∈ A
  · rw [indP_of (h.2 hx), Set.indicator_of_mem hx, Pi.one_apply]
  · rw [indP_of_not (fun hp => hx (h.1 hp)), Set.indicator_of_notMem hx]

lemma lintegral_indicator_one_le' {α : Type*} [MeasurableSpace α] (μ : Measure α) (A : Set α) :
    ∫⁻ x, A.indicator 1 x ∂μ ≤ μ A := by
  calc ∫⁻ x, A.indicator 1 x ∂μ ≤ ∫⁻ x, (toMeasurable μ A).indicator 1 x ∂μ :=
        lintegral_mono (Set.indicator_le_indicator_of_subset (subset_toMeasurable μ A) (fun _ => zero_le))
    _ = μ A := by rw [lintegral_indicator_one (measurableSet_toMeasurable μ A), measure_toMeasurable]

/-- `β' = β + (m p_v)^{1/2}`, the solve's mean bound per unit of weight. -/
noncomputable def bsP (C : CountParams) : ℝ :=
  C.bsv * C.G / C.D + √(((C.bsv * C.G / C.D) ^ 2 + C.tς) * C.pv)

/-- `m = β² + t_ς`, the solve's second moment bound. -/
noncomputable def mS (C : CountParams) : ℝ := (C.bsv * C.G / C.D) ^ 2 + C.tς

/-- The probability of the events of one stage still to come, `p_st + δ_T/K + p_v`. -/
noncomputable def failP (C : CountParams) : ℝ := C.pst + C.δT / C.K + C.pv

section Ledgers

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (C : CountParams) (grad : E → E) (M : E → ℝ) (o u : E)

/-- The ledger (M-ς). -/
noncomputable def ledSign (h : ℕ → Rec E) (n : ℕ) : ℝ≥0∞ :=
  ledPot C (C.γa * C.wB * C.rς) (C.γa ^ 2 * C.wB ^ 2 * mS C) (fun r _ => incSign C grad M o r)
    (fun _ => C.γa * C.wB * bsP C) h n

/-- The weighted ledger (M-ς). -/
noncomputable def ledPotW (h : ℕ → Rec E) (n : ℕ) : ℝ≥0∞ :=
  ledPot C (C.γa * wA C.γa C.K * C.wB * C.rς) ((C.γa * wA C.γa C.K) ^ 2 * C.wB ^ 2 * mS C)
    (fun r i => incPot C grad M o r i) (fun i => C.γa * wA C.γa (i + 1) * C.wB * bsP C) h n

/-- The ledger (B-ς). -/
noncomputable def ledSq (h : ℕ → Rec E) (n : ℕ) : ℝ≥0∞ :=
  ledPot C (C.γa * C.rς ^ 2) (C.γa ^ 2 * C.rς ^ 2 * mS C) (fun r _ => incSq C M o r) (fun _ => C.γa * mS C) h n

/-- The ledger (M-u). -/
noncomputable def ledU (h : ℕ → Rec E) (n : ℕ) : ℝ≥0∞ :=
  ledPot C (C.γa * C.K * C.D1 * C.rς) ((C.γa * C.K) ^ 2 * C.D1 ^ 2 * mS C) (fun r i => incU C M o u r i)
    (fun i => wa C.γa (i + 1) * C.D1 * bsP C) h n

/-- The four ledgers' exponentials. -/
noncomputable def ledAll (h : ℕ → Rec E) (n : ℕ) : ℝ≥0∞ :=
  ledSign C grad M o h n + ledPotW C grad M o h n + ledSq C M o h n + ledU C M o u h n

end Ledgers

section Consts

variable {C : CountParams}

/-- The constants of the ledgers are positive. -/
lemma ledger_consts (hP : C.toPeelParams.Valid) (hC : C.Valid) :
    0 < C.γa ∧ 0 < C.wB ∧ 0 < C.rς ∧ 0 < mS C ∧ 0 ≤ bsP C ∧ 0 < wA C.γa C.K ∧ (0 : ℝ) < C.K ∧ 0 < C.D1 ∧
      0 ≤ failP C := by
  have hγ := γa_pos_of_valid hP
  have hG := hP.pos_G; have hR := hP.R0_pos; have hD := hP.D_pos
  have hK : (0 : ℝ) < C.K := by exact_mod_cast hP.K_pos
  have hσ := hC.σh_pos; have hb := hC.bsv_pos
  have hΓ : 0 < C.ΓB := by
    unfold CountParams.ΓB
    have h1 : 0 < √C.Emax := Real.sqrt_pos.2 hC.Emax_pos
    have h2 : 0 ≤ 2 * C.eN * C.R0 / C.G := by have := hC.eN_nonneg; positivity
    have h3 : 0 ≤ 2 * C.t0star * C.R0 / C.G := by
      have : 0 ≤ C.t0star := Real.sqrt_nonneg _
      positivity
    linarith
  have hℓ : 0 < C.ℓV := by
    unfold CountParams.ℓV
    have := hC.ℓB_nonneg
    have : 0 < C.bsv * C.R0 / (C.σh * C.D) := by positivity
    linarith
  have htς : 0 < C.tς := by unfold CountParams.tς; positivity
  refine ⟨hγ, ?_, ?_, ?_, ?_, ?_, hK, hC.D1_pos, ?_⟩
  · unfold CountParams.wB; positivity
  · unfold CountParams.rς; positivity
  · unfold mS; positivity
  · unfold bsP; positivity
  · obtain ⟨k, hk⟩ : ∃ k, C.K = k + 1 := ⟨C.K - 1, by have := hP.K_pos; omega⟩
    rw [hk]; exact wA_pos hγ k
  · unfold failP; have := hC.pst_nonneg; have := hC.δT_nonneg; have := hC.pv_nonneg; positivity

/-- The solve's radius is the vote's range plus the bias, `r_ς = ℓ_B σ̂ G/R₀ + b_sv G/D`. -/
lemma rς_eq (hP : C.toPeelParams.Valid) (hC : C.Valid) :
    C.rς = C.ℓB * C.σh * C.G / C.R0 + C.bsv * C.G / C.D := by
  have hR := hP.R0_pos; have hD := hP.D_pos; have hσ := hC.σh_pos
  unfold CountParams.rς CountParams.ℓV
  field_simp

end Consts
section Cross

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {C : CountParams} {grad : E → E} {M : E → ℝ} {gradM : E → E} {o u : E}

/-- A ledger above its level after the record `j < n ≤ K` leaves the exponentials at least `1`. -/
lemma one_le_ledAll (hP : C.toPeelParams.Valid) (hC : C.Valid) {h : ℕ → Rec E} {n j : ℕ} (hj : j < n)
    (hn : n ≤ C.K) (hL : ¬ LedOK C grad M o u h j) : 1 ≤ ledAll C grad M o u h n := by
  obtain ⟨hγ, hwB, hr, hm, hbs, hA, hK, hD1, -⟩ := ledger_consts hP hC
  have hlev := ledger_levels C hP hC
  have hjK : ((j : ℝ) + 1) ≤ C.K := by exact_mod_cast (show j + 1 ≤ C.K by omega)
  have hcard : ∀ a : ℝ, 0 ≤ a → ∑ _i ∈ range (j + 1), a ≤ C.K * a := fun a ha => by
    rw [sum_const, card_range, nsmul_eq_mul]; push_cast; exact mul_le_mul_of_nonneg_right hjK ha
  unfold LedOK at hL
  simp only [not_and_or] at hL
  unfold ledAll
  rcases hL with h1 | h1 | h1 | h1
  · refine le_add_right (le_add_right (le_add_right ?_))
    refine one_le_ledPot (by positivity) hj hn ?_ h1
    show ∑ _i ∈ range (j + 1), C.γa * C.wB * bsP C + ledL C _ _ ≤ _
    have := hcard (C.γa * C.wB * bsP C) (by positivity)
    unfold ledL
    unfold mS bsP at *
    linarith [hlev.1]
  · refine le_add_right (le_add_right (le_add_left ?_))
    refine one_le_ledPot (by positivity) hj hn ?_ h1
    show ∑ i ∈ range (j + 1), C.γa * wA C.γa (i + 1) * C.wB * bsP C + ledL C _ _ ≤ _
    have hs : ∑ i ∈ range (j + 1), C.γa * wA C.γa (i + 1) * C.wB * bsP C ≤
        ∑ _i ∈ range (j + 1), C.γa * wA C.γa C.K * C.wB * bsP C := by
      apply sum_le_sum
      intro i hi
      have hi' : i + 1 ≤ C.K := by simp only [mem_range] at hi; omega
      have := wA_mono hγ hi'
      have : 0 ≤ C.γa * C.wB * bsP C := by positivity
      nlinarith
    have := hcard (C.γa * wA C.γa C.K * C.wB * bsP C) (by positivity)
    unfold ledL
    unfold mS bsP at *
    linarith [hlev.2.1]
  · refine le_add_right (le_add_left ?_)
    refine one_le_ledPot (by positivity) hj hn ?_ h1
    show ∑ _i ∈ range (j + 1), C.γa * mS C + ledL C _ _ ≤ _
    have := hcard (C.γa * mS C) (by positivity)
    unfold ledL
    unfold mS at *
    linarith [hlev.2.2.1]
  · refine le_add_left ?_
    refine one_le_ledPot (by positivity) hj hn ?_ h1
    show ∑ i ∈ range (j + 1), wa C.γa (i + 1) * C.D1 * bsP C + ledL C _ _ ≤ _
    set W := ∑ i ∈ range (j + 1), wa C.γa (i + 1) with hW
    have hWle : W ≤ C.γa * C.K ^ 2 := by
      have : W ≤ ∑ _i ∈ range (j + 1), C.γa * C.K := by
        apply sum_le_sum
        intro i hi
        have hi' : ((i : ℝ) + 1) ≤ C.K := by
          simp only [mem_range] at hi
          exact_mod_cast (show i + 1 ≤ C.K by omega)
        have := (wA_le_and_wa_le hγ (i + 1)).2
        push_cast at this
        nlinarith
      have h2 := hcard (C.γa * C.K) (by positivity)
      nlinarith
    set β := C.bsv * C.G / C.D with hβ
    set s := √((β ^ 2 + C.tς) * C.pv) with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have e1 : ∑ i ∈ range (j + 1), wa C.γa (i + 1) * C.D1 * bsP C = W * C.D1 * β + W * C.D1 * s := by
      rw [← sum_mul, ← sum_mul]
      unfold bsP
      ring
    have hbu : C.bu * C.G = C.D1 * β := by
      have hD := hP.D_pos
      unfold CountParams.bu
      rw [hβ]
      field_simp
    have e2 : W * C.bu * C.G = W * C.D1 * β := by rw [mul_assoc W, hbu]; ring
    have e3 : W * C.D1 * s ≤ C.γa * C.K ^ 2 * C.D1 * s := by
      have := mul_le_mul_of_nonneg_right hWle (mul_nonneg hD1.le hs0)
      nlinarith
    rw [e1]
    unfold ledL
    unfold mS at *
    linarith [hlev.2.2.2]

/-- Unless every record before `n ≤ K` meets its events and the ledgers, the failure's indicator or the ledgers'
exponentials reach `1`. -/
lemma one_le_of_not_allOK (hP : C.toPeelParams.Valid) (hC : C.Valid) {h : ℕ → Rec E} {n : ℕ} (hn : n ≤ C.K)
    (hA : ¬ AllOK C grad M gradM o u h n) :
    1 ≤ indP (Failed C grad M gradM o u h n) + ledAll C grad M o u h n := by
  classical
  have hex : ∃ j, j < n ∧ ¬ (EvRec C grad M gradM o u (h j) ∧ LedOK C grad M o u h j) := by
    by_contra hne
    exact hA fun i hi => by
      by_contra h'
      exact hne ⟨i, hi, h'⟩
  have hj := Nat.find_spec hex
  have hmin : AllOK C grad M gradM o u h (Nat.find hex) := fun i hi => by
    have := Nat.find_min hex hi
    by_contra h'
    exact this ⟨lt_trans hi hj.1, h'⟩
  by_cases hE : EvRec C grad M gradM o u (h (Nat.find hex))
  · have hL : ¬ LedOK C grad M o u h (Nat.find hex) := fun hL => hj.2 ⟨hE, hL⟩
    exact le_add_left (one_le_ledAll hP hC hj.1 hn hL)
  · rw [indP_of ⟨Nat.find hex, hj.1, hmin, hE⟩]
    exact le_add_right le_rfl

end Cross

section Path

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {C : CountParams} {Φ : E → ℝ} {grad : E → E} {M : E → ℝ} {gradM : E → E} {fs : ℝ} {o u x0 : E}

/-- The induction on the records of the run before `n ≤ K` that meet their events and the ledgers. -/
lemma allOK_path (hP : C.toPeelParams.Valid) (hC : C.Valid) (hF : RunFrame C Φ grad M gradM fs o u x0)
    {h : ℕ → Rec E} {n : ℕ} (hn : n ≤ C.K) (hrec : ∀ j < n, RecOK C x0 o h j)
    (hA : AllOK C grad M gradM o u h n) :
    (∀ j < n, ‖xOf C x0 h (j + 1) - xOf C x0 h j‖ ≤ C.R0 * √C.Emax) ∧
    (∀ j ≤ n, ∀ y' : E, wA C.γa (j + 1) • y' = wA C.γa j • xOf C x0 h j + wa C.γa (j + 1) • zOf C x0 h j →
      Φ y' - fs ≤ 2 * C.Emax * C.G) ∧
    C.γa * ∑ j ∈ range n, max ⟪-(rS (h j))ᗮ.starProjection (grad (ry (h j))) - rXs C M o (h j),
      rXs C M o (h j)⟫ 0 ≤ (C.cZB + C.csign) * C.G ∧
    (n = C.K → Φ (xOf C x0 h n) - fs ≤ C.cout * C.G) := by
  have H := path_induction C E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hP hC hn
    (pathFacts_of_run hP hF hrec hA)
  exact ⟨H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2⟩

/-- The kept point of a record whose family is one, with the projection written out. -/
lemma rXs_eq {r : Rec E} (hfam : OnFam (re r)) :
    rXs C M o r = keptPoint C M o (fspan (re r)) (-(fspan (re r))ᗮ.starProjection (rg r)) (rc r) := by
  unfold rXs
  rw [perp_eq hfam]
  rfl

/-- The sign term of a record is the one of the induction. -/
lemma zRec_eq {r : Rec E} (hfam : OnFam (re r)) :
    zRec C grad M o r = ⟪-(rS r)ᗮ.starProjection (grad (ry r)) - rXs C M o r, rXs C M o r⟫ := by
  rw [rXs_eq hfam]
  rfl

/-- On the records before `n ≤ K` that meet their events and the ledgers, the sign terms' sum is within its budget. -/
lemma allOK_zSum_le (hP : C.toPeelParams.Valid) (hC : C.Valid) (hF : RunFrame C Φ grad M gradM fs o u x0)
    {h : ℕ → Rec E} {n : ℕ} (hn : n ≤ C.K) (hrec : ∀ j < n, RecOK C x0 o h j)
    (hA : AllOK C grad M gradM o u h n) : zSum C grad M o h n ≤ (C.cZB + C.csign) * C.G / C.γa := by
  have hγ := γa_pos_of_valid hP
  have H := (allOK_path hP hC hF hn hrec hA).2.2.1
  have heq : zSum C grad M o h n = ∑ j ∈ range n, max ⟪-(rS (h j))ᗮ.starProjection (grad (ry (h j))) -
      rXs C M o (h j), rXs C M o (h j)⟫ 0 := by
    unfold zSum
    refine sum_congr rfl fun j hj => ?_
    rw [zRec_eq ((hrec j (mem_range.1 hj)).fam).1]
  rw [heq, le_div_iff₀ hγ, mul_comm]
  exact H

/-- At a live state of the run before `K` whose records meet their events and the ledgers, the centre is good. -/
lemma allOK_center_good (hP : C.toPeelParams.Valid) (hC : C.Valid) (hF : RunFrame C Φ grad M gradM fs o u x0)
    {s : RS E} (hs : Inv0 C x0 o s) (hal : sdead s = false)
    (hA : AllOK C grad M gradM o u (sh s) (sk s)) : Φ (center C s) - fs ≤ 2 * C.Emax * C.G := by
  have hγ := γa_pos_of_valid hP
  have hrec : ∀ j < sk s, RecOK C x0 o (sh s) j := fun j hj => hs.recs j (by rw [nrec_of_alive hal]; exact hj)
  refine (allOK_path hP hC hF hs.k_le hrec hA).2.1 (sk s) le_rfl _ ?_
  rw [← hs.x_eq, ← hs.z_eq, center, smul_smul, mul_inv_cancel₀ (wA_pos hγ (sk s)).ne', one_smul]

end Path
section Pot

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (C : CountParams) (grad : E → E) (M : E → ℝ) (gradM : E → E) (o u x0 : E)

/-- The tilt's event of the stage under way. -/
def TiltOK (t : RS E) : Prop :=
  ‖(C.lam / C.κf) • sc t - (fspan (famOf t)).starProjection (gradM o)‖ ≤ C.δt

/-- The stage's event of the stage under way. -/
def StOK (t : RS E) : Prop := StageOK C grad M o u (fspan (famOf t)) (center C t) (sg t)

/-- The failure potential at the start of a stage. -/
noncomputable def fail0 (_k : ℕ) (s : RS E) : ℝ≥0∞ := by
  classical
  exact if Inv0 C x0 o s then indP (Failed C grad M gradM o u (sh s) (nrec s)) +
      ENNReal.ofReal (((C.K : ℝ) - nrec s) * failP C) + ledAll C grad M o u (sh s) (nrec s)
    else ⊤

/-- The failure potential after the tilt of stage `k`. -/
noncomputable def fail1 (k : ℕ) (t : RS E) : ℝ≥0∞ := by
  classical
  exact if Inv1 C x0 o t ∧ sk t = k then indP (Failed C grad M gradM o u (sh t) k) +
      indP (AllOK C grad M gradM o u (sh t) k ∧ ¬ TiltOK C gradM o t) +
      ENNReal.ofReal (((C.K : ℝ) - k - 1) * failP C + C.pst + C.pv) + ledAll C grad M o u (sh t) k
    else ⊤

/-- The failure potential after the stage of stage `k`, before the solve. -/
noncomputable def fail2 (k : ℕ) (t : RS E) : ℝ≥0∞ := by
  classical
  exact if Inv2 C x0 o t ∧ sk t = k then indP (Failed C grad M gradM o u (sh t) k) +
      indP (AllOK C grad M gradM o u (sh t) k ∧ ¬ TiltOK C gradM o t) +
      indP (AllOK C grad M gradM o u (sh t) k ∧ ¬ StOK C grad M o u t) +
      ENNReal.ofReal (((C.K : ℝ) - k - 1) * failP C + C.pv) + ledAll C grad M o u (sh t) k
    else fail0 C grad M gradM o u x0 k t

end Pot

section Steps

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {C : CountParams} {Φ : E → ℝ} {grad : E → E} {M : E → ℝ} {gradM : E → E} {fs : ℝ} {o u x0 : E}

lemma indP_le_add {P A B : Prop} (h : P → A ∨ B) : indP P ≤ indP A + indP B := by
  classical
  by_cases hP : P
  · rcases h hP with hA | hB
    · rw [indP_of hP, indP_of hA]; exact le_add_right le_rfl
    · rw [indP_of hP, indP_of hB]; exact le_add_left le_rfl
  · rw [indP_of_not hP]; exact zero_le

lemma lintegral_const_add_add {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (a b : ℝ≥0∞) (f : α → ℝ≥0∞) : ∫⁻ x, a + f x + b ∂μ = a + ∫⁻ x, f x ∂μ + b := by
  rw [lintegral_add_right _ measurable_const, lintegral_add_left measurable_const, lintegral_const,
    lintegral_const, measure_univ, mul_one, mul_one]

lemma ledOK_congr {h h' : ℕ → Rec E} {i : ℕ} (hh : ∀ l ≤ i, h' l = h l) :
    LedOK C grad M o u h' i ↔ LedOK C grad M o u h i := by
  have e : ∀ l ∈ range (i + 1), h' l = h l := fun l hl => hh l (Nat.lt_succ_iff.1 (mem_range.1 hl))
  have e1 : ∑ l ∈ range (i + 1), incSign C grad M o (h' l) = ∑ l ∈ range (i + 1), incSign C grad M o (h l) :=
    sum_congr rfl fun l hl => by rw [e l hl]
  have e2 : ∑ l ∈ range (i + 1), incPot C grad M o (h' l) l = ∑ l ∈ range (i + 1), incPot C grad M o (h l) l :=
    sum_congr rfl fun l hl => by rw [e l hl]
  have e3 : ∑ l ∈ range (i + 1), incSq C M o (h' l) = ∑ l ∈ range (i + 1), incSq C M o (h l) :=
    sum_congr rfl fun l hl => by rw [e l hl]
  have e4 : ∑ l ∈ range (i + 1), incU C M o u (h' l) l = ∑ l ∈ range (i + 1), incU C M o u (h l) l :=
    sum_congr rfl fun l hl => by rw [e l hl]
  unfold LedOK
  rw [e1, e2, e3, e4]

lemma allOK_congr {h h' : ℕ → Rec E} {n : ℕ} (hh : ∀ i < n, h' i = h i) :
    AllOK C grad M gradM o u h' n ↔ AllOK C grad M gradM o u h n := by
  unfold AllOK
  refine forall₂_congr fun i hi => ?_
  rw [hh i hi, ledOK_congr fun l hl => hh l (lt_of_le_of_lt hl hi)]

lemma failed_succ {h h' : ℕ → Rec E} {k : ℕ} (hh : ∀ i < k, h' i = h i)
    (hf : Failed C grad M gradM o u h' (k + 1)) :
    Failed C grad M gradM o u h k ∨
      (AllOK C grad M gradM o u h k ∧ ¬ EvRec C grad M gradM o u (h' k)) := by
  obtain ⟨j, hj, hA, hE⟩ := hf
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · left
    refine ⟨j, hj, (allOK_congr fun i hi => hh i (lt_trans hi hj)).1 hA, ?_⟩
    rwa [hh j hj] at hE
  · right
    exact ⟨(allOK_congr hh).1 hA, hE⟩

lemma fail0_eq {s : RS E} (hs : Inv0 C x0 o s) (k : ℕ) :
    fail0 C grad M gradM o u x0 k s = indP (Failed C grad M gradM o u (sh s) (nrec s)) +
      ENNReal.ofReal (((C.K : ℝ) - nrec s) * failP C) + ledAll C grad M o u (sh s) (nrec s) := by
  simp only [fail0, hs, ↓reduceIte]

lemma fail1_eq {t : RS E} (ht : Inv1 C x0 o t) :
    fail1 C grad M gradM o u x0 (sk t) t = indP (Failed C grad M gradM o u (sh t) (sk t)) +
      indP (AllOK C grad M gradM o u (sh t) (sk t) ∧ ¬ TiltOK C gradM o t) +
      ENNReal.ofReal (((C.K : ℝ) - sk t - 1) * failP C + C.pst + C.pv) + ledAll C grad M o u (sh t) (sk t) := by
  simp only [fail1, ht, and_self, ↓reduceIte]

lemma fail2_eq {t : RS E} (ht : Inv2 C x0 o t) :
    fail2 C grad M gradM o u x0 (sk t) t = indP (Failed C grad M gradM o u (sh t) (sk t)) +
      indP (AllOK C grad M gradM o u (sh t) (sk t) ∧ ¬ TiltOK C gradM o t) +
      indP (AllOK C grad M gradM o u (sh t) (sk t) ∧ ¬ StOK C grad M o u t) +
      ENNReal.ofReal (((C.K : ℝ) - sk t - 1) * failP C + C.pv) + ledAll C grad M o u (sh t) (sk t) := by
  simp only [fail2, ht, and_self, ↓reduceIte]

/-- `(f0)`: the tilt does not raise the failure potential's mean. -/
lemma fail0_tilt (hP : C.toPeelParams.Valid) (hC : C.Valid) (hF : RunFrame C Φ grad M gradM fs o u x0)
    [MeasurableSpace E] [BorelSpace E] {φ : E → ℝ} {Tm : Machine E (E × Fam E) E} (hT : TiltHyp C φ gradM o Tm)
    {N : NoiseSeq} (hN : N ∈ noiseN3) {s : RS E} (hs : Inv0 C x0 o s) (hal : sdead s = false)
    (hk : sk s < C.K) :
    ∫⁻ c, fail1 C grad M gradM o u x0 (sk s) (setTilt C (s, c)) ∂(Tm.olawN N φ (tiltIn s)) ≤
      fail0 C grad M gradM o u x0 (sk s) s := by
  obtain ⟨hγ, -, -, -, -, -, hK, -, hp⟩ := ledger_consts hP hC
  have hlam := lam_pos hP; have hκ := κf_pos hP
  have hcl : 0 ≤ C.κf / C.lam ∧ 0 ≤ C.clip * C.η ∧ C.κf / C.lam * (C.clip * C.η) ≤ C.cmax := by
    refine ⟨div_nonneg hκ.le hlam.le, mul_nonneg hC.clip_nonneg hP.η_pos.le, le_of_eq ?_⟩
    show C.κf / C.lam * (C.clip * C.η) = C.τ0 / (C.CB * C.h) * (C.clip * C.η)
    congr 1
    show C.Ap * C.n / C.h / (C.Ap * C.n * C.CB / C.τ0) = C.τ0 / (C.CB * C.h)
    have := hP.Ap_pos; have := hP.CB_pos; have := hP.τ0_pos; have := hP.h_pos
    have hn : (0 : ℝ) < C.n := by exact_mod_cast hP.pos_n
    field_simp
  have hfam : OnFam (famOf s) := ((famOf_spec E).2 s).1
  set A := indP (Failed C grad M gradM o u (sh s) (sk s))
  set L := ledAll C grad M o u (sh s) (sk s)
  set R := ENNReal.ofReal (((C.K : ℝ) - sk s - 1) * failP C + C.pst + C.pv)
  set v := famOf s
  set S : Set E := {c | C.δt < ‖c - fproj v (gradM o)‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  have hpt : ∀ c, fail1 C grad M gradM o u x0 (sk s) (setTilt C (s, c)) =
      A + indP (AllOK C grad M gradM o u (sh s) (sk s) ∧ ¬ TiltOK C gradM o (setTilt C (s, c))) + (R + L) := by
    intro c
    rw [← add_assoc]
    exact fail1_eq (inv1_setTilt hcl hs hal hk c)
  have hI : ∀ c, indP (AllOK C grad M gradM o u (sh s) (sk s) ∧ ¬ TiltOK C gradM o (setTilt C (s, c))) ≤
      S.indicator 1 c := by
    intro c
    rw [← indP_eq_indicator (c ∈ S) S c Iff.rfl]
    refine indP_mono fun ⟨_, hn⟩ => ?_
    by_contra hc
    apply hn
    show ‖(C.lam / C.κf) • ((C.κf / C.lam) • clipBall (C.clip * C.η) (fproj v c)) -
      (fspan v).starProjection (gradM o)‖ ≤ C.δt
    rw [smul_smul, show C.lam / C.κf * (C.κf / C.lam) = 1 by field_simp, one_smul, starProjection_fspan hfam]
    exact (tiltClip_le E 5 v (C.clip * C.η) c (gradM o) hfam hF.q₀_le).trans (not_lt.1 hc)
  simp_rw [hpt]
  rw [lintegral_const_add_add]
  have hTm : Tm.olawN N φ (tiltIn s) S ≤ ENNReal.ofReal (C.δT / C.K) := by
    have := hT N hN v hfam
    rwa [show tiltIn s = (o, v) by rw [tiltIn, hs.o_eq]]
  have hint : ∫⁻ c, indP (AllOK C grad M gradM o u (sh s) (sk s) ∧ ¬ TiltOK C gradM o (setTilt C (s, c)))
      ∂(Tm.olawN N φ (tiltIn s)) ≤ ENNReal.ofReal (C.δT / C.K) :=
    ((lintegral_mono hI).trans (by rw [lintegral_indicator_one hS])).trans hTm
  rw [fail0_eq hs, nrec_of_alive hal]
  calc A + ∫⁻ c, indP (AllOK C grad M gradM o u (sh s) (sk s) ∧ ¬ TiltOK C gradM o (setTilt C (s, c)))
        ∂(Tm.olawN N φ (tiltIn s)) + (R + L)
      ≤ A + ENNReal.ofReal (C.δT / C.K) + (R + L) := by gcongr
    _ = A + ENNReal.ofReal (((C.K : ℝ) - sk s) * failP C) + L := by
      have hk1 : (sk s : ℝ) + 1 ≤ C.K := by exact_mod_cast hk
      have h1 : 0 ≤ ((C.K : ℝ) - sk s - 1) * failP C := mul_nonneg (by linarith) hp
      rw [← add_assoc, add_assoc A, ← ENNReal.ofReal_add (by have := hC.δT_nonneg; positivity)
        (by have := hC.pst_nonneg; have := hC.pv_nonneg; positivity)]
      congr 3
      unfold failP
      ring

/-- After the stage: the potential at the stage's state is at most the one before it with the stage's event read on
`ĝ` (an abort writes a record that fails its stage's event and adds nothing to the ledgers). -/
lemma fail2_setGh_le (hP : C.toPeelParams.Valid) (hC : C.Valid) {t : RS E} (ht : Inv1 C x0 o t) (g : E) :
    fail2 C grad M gradM o u x0 (sk t) (setGh C (t, g)) ≤
      indP (Failed C grad M gradM o u (sh t) (sk t)) +
        indP (AllOK C grad M gradM o u (sh t) (sk t) ∧ ¬ TiltOK C gradM o t) +
        indP (AllOK C grad M gradM o u (sh t) (sk t) ∧
          ¬ StageOK C grad M o u (fspan (famOf t)) (center C t) g) +
        (ENNReal.ofReal (((C.K : ℝ) - sk t - 1) * failP C + C.pv) + ledAll C grad M o u (sh t) (sk t)) := by
  obtain ⟨hγ, hwB, hr, hm, hbs, hA, hK, hD1, hp⟩ := ledger_consts hP hC
  by_cases hg : ‖g‖ ≤ C.amax
  · have he : setGh C (t, g) = (t.1, t.2.1, (sc t, g), t.2.2.2) := by simp [setGh, hg]
    have h2 := inv2_setGh ht hg
    rw [he] at h2 ⊢
    rw [show sk t = sk ((t.1, t.2.1, (sc t, g), t.2.2.2) : RS E) from rfl, fail2_eq h2]
    exact le_of_eq (add_assoc _ _ _)
  · have hg' : C.amax < ‖g‖ := not_le.1 hg
    obtain ⟨h0, hd⟩ := inv0_setGh_abort ht hg'
    have hn2 : ¬ (Inv2 C x0 o (setGh C (t, g)) ∧ sk (setGh C (t, g)) = sk t) := fun h2 => by
      rw [h2.1.inv1.alive] at hd; exact Bool.false_ne_true hd
    simp only [fail2, hn2, ↓reduceIte]
    rw [fail0_eq h0, nrec_of_dead hd]
    set r : Rec E := (sx t, sxm t, sz t, center C t, famOf t, sc t, g, 0) with hr
    have he : setGh C (t, g) = abortRec t r := by simp [setGh, hg, hr]
    have hsh : sh (setGh C (t, g)) = putRec t r := by rw [he]; rfl
    have hsk : sk (setGh C (t, g)) = sk t := by rw [he]; rfl
    rw [hsh, hsk]
    have hold : ∀ i < sk t, putRec t r i = sh t i := fun i hi => putRec_of_lt hi
    have hself : putRec t r (sk t) = r := putRec_self t r
    have hgate : ¬ ‖rg r‖ ≤ C.amax := hg
    have hfail : indP (Failed C grad M gradM o u (putRec t r) (sk t + 1)) ≤
        indP (Failed C grad M gradM o u (sh t) (sk t)) + indP (AllOK C grad M gradM o u (sh t) (sk t) ∧
          ¬ StageOK C grad M o u (fspan (famOf t)) (center C t) g) :=
      indP_le_add fun hf => (failed_succ hold hf).imp id fun ⟨hA, _⟩ =>
        ⟨hA, fun hS => absurd hS.2.2.2.2 hg⟩
    have hR : ENNReal.ofReal (((C.K : ℝ) - ((sk t + 1 : ℕ) : ℝ)) * failP C) ≤
        ENNReal.ofReal (((C.K : ℝ) - sk t - 1) * failP C + C.pv) :=
      ENNReal.ofReal_le_ofReal (by push_cast; linarith [hC.pv_nonneg])
    have hL : ledAll C grad M o u (putRec t r) (sk t + 1) ≤ ledAll C grad M o u (sh t) (sk t) := by
      unfold ledAll
      refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
      · refine ledPot_succ_le (by positivity) hold ?_
        show incSign C grad M o (putRec t r (sk t)) ≤ C.γa * C.wB * bsP C
        rw [hself]; simp only [incSign, hgate, ↓reduceIte]; positivity
      · refine ledPot_succ_le (by positivity) hold ?_
        show incPot C grad M o (putRec t r (sk t)) (sk t) ≤ C.γa * wA C.γa (sk t + 1) * C.wB * bsP C
        have := wA_pos hγ (sk t)
        rw [hself]; simp only [incPot, hgate, ↓reduceIte]; positivity
      · refine ledPot_succ_le (by positivity) hold ?_
        show incSq C M o (putRec t r (sk t)) ≤ C.γa * mS C
        rw [hself]; simp only [incSq, hgate, ↓reduceIte]; positivity
      · refine ledPot_succ_le (by positivity) hold ?_
        show incU C M o u (putRec t r (sk t)) (sk t) ≤ wa C.γa (sk t + 1) * C.D1 * bsP C
        have := wa_succ_pos hγ (sk t)
        rw [hself]; simp only [incU, hgate, ↓reduceIte]; positivity
    calc _ ≤ indP (Failed C grad M gradM o u (sh t) (sk t)) + indP (AllOK C grad M gradM o u (sh t) (sk t) ∧
            ¬ StageOK C grad M o u (fspan (famOf t)) (center C t) g) +
          ENNReal.ofReal (((C.K : ℝ) - sk t - 1) * failP C + C.pv) + ledAll C grad M o u (sh t) (sk t) :=
          add_le_add (add_le_add hfail hR) hL
      _ ≤ _ := by
        rw [← add_assoc]
        apply add_le_add_left; apply add_le_add_left; apply add_le_add_left; exact le_self_add

/-- `(f1)`: the stage does not raise the failure potential's mean. -/
lemma fail1_stage (hP : C.toPeelParams.Valid) (hC : C.Valid) (hF : RunFrame C Φ grad M gradM fs o u x0)
    [MeasurableSpace E] [BorelSpace E] {φ : E → ℝ} {St : Machine E E E} (hSt : StageHyp C φ Φ fs grad M o u St)
    {N : NoiseSeq} (hN : N ∈ noiseN3) {t : RS E} (ht : Inv1 C x0 o t) :
    ∫⁻ g, fail2 C grad M gradM o u x0 (sk t) (setGh C (t, g)) ∂(St.olawN N φ (center C t)) ≤
      fail1 C grad M gradM o u x0 (sk t) t := by
  obtain ⟨-, -, -, -, -, -, -, -, hp⟩ := ledger_consts hP hC
  set A := indP (Failed C grad M gradM o u (sh t) (sk t))
  set T := indP (AllOK C grad M gradM o u (sh t) (sk t) ∧ ¬ TiltOK C gradM o t)
  set R := ENNReal.ofReal (((C.K : ℝ) - sk t - 1) * failP C + C.pv)
  set L := ledAll C grad M o u (sh t) (sk t)
  set V := fspan (famOf t)
  have hint : ∫⁻ g, indP (AllOK C grad M gradM o u (sh t) (sk t) ∧ ¬ StageOK C grad M o u V (center C t) g)
      ∂(St.olawN N φ (center C t)) ≤ ENNReal.ofReal C.pst := by
    by_cases hA : AllOK C grad M gradM o u (sh t) (sk t)
    · have hS : ∀ g, indP (AllOK C grad M gradM o u (sh t) (sk t) ∧ ¬ StageOK C grad M o u V (center C t) g) =
          {g | ¬ StageOK C grad M o u V (center C t) g}.indicator 1 g := fun g =>
        indP_eq_indicator _ _ g ⟨fun h => h.2, fun h => ⟨hA, h⟩⟩
      simp_rw [hS]
      refine (lintegral_indicator_one_le' _ _).trans ?_
      exact hSt N hN (center C t) V ((famOf_spec E).2 t).2.2.2.2.2.2
        (allOK_center_good hP hC hF ht.inv0 ht.alive hA)
    · have hS : ∀ g, indP (AllOK C grad M gradM o u (sh t) (sk t) ∧
          ¬ StageOK C grad M o u V (center C t) g) = 0 := fun g => indP_of_not fun h => hA h.1
      simp_rw [hS, lintegral_zero]
      exact zero_le
  calc _ ≤ ∫⁻ g, (A + T) + indP (AllOK C grad M gradM o u (sh t) (sk t) ∧
          ¬ StageOK C grad M o u V (center C t) g) + (R + L) ∂(St.olawN N φ (center C t)) :=
        lintegral_mono fun g => fail2_setGh_le hP hC ht g
    _ = (A + T) + ∫⁻ g, indP (AllOK C grad M gradM o u (sh t) (sk t) ∧
          ¬ StageOK C grad M o u V (center C t) g) ∂(St.olawN N φ (center C t)) + (R + L) :=
        lintegral_const_add_add _ _ _ _
    _ ≤ (A + T) + ENNReal.ofReal C.pst + (R + L) := by gcongr
    _ = fail1 C grad M gradM o u x0 (sk t) t := by
      rw [fail1_eq ht, ← add_assoc, add_assoc (A + T) (ENNReal.ofReal C.pst) R,
        ← ENNReal.ofReal_add hC.pst_nonneg (by
          have hk1 : (sk t : ℝ) + 1 ≤ C.K := by exact_mod_cast ht.k_lt
          have := hC.pv_nonneg
          nlinarith [mul_nonneg (show (0 : ℝ) ≤ C.K - sk t - 1 by linarith) hp])]
      congr 3
      ring

/-- `(c1)`: after the tilt, a bad centre means an earlier record has failed. -/
lemma one_le_fail1 (hP : C.toPeelParams.Valid) (hC : C.Valid) (hF : RunFrame C Φ grad M gradM fs o u x0)
    {t : RS E} (ht : Inv1 C x0 o t) (hbad : ¬ Φ (center C t) - fs ≤ 2 * C.Emax * C.G) :
    1 ≤ fail1 C grad M gradM o u x0 (sk t) t := by
  have hA : ¬ AllOK C grad M gradM o u (sh t) (sk t) := fun hA =>
    hbad (allOK_center_good hP hC hF ht.inv0 ht.alive hA)
  have h1 := one_le_of_not_allOK hP hC ht.inv0.k_le hA
  rw [fail1_eq ht]
  exact h1.trans (add_le_add (le_add_right (le_add_right le_rfl)) le_rfl)

/-- An aborted state of the run has failed: the potential is at least `1`. -/
lemma one_le_fail0_of_dead (hP : C.toPeelParams.Valid) (hC : C.Valid) (hF : RunFrame C Φ grad M gradM fs o u x0)
    {s : RS E} (hs : Inv0 C x0 o s) (hd : sdead s = true) (k : ℕ) :
    1 ≤ fail0 C grad M gradM o u x0 k s := by
  have hkK : sk s < C.K := hs.dead_lt hd
  have hn : nrec s = sk s + 1 := nrec_of_dead hd
  have hA : ¬ AllOK C grad M gradM o u (sh s) (nrec s) := by
    intro hA
    rcases hs.abort hd with h1 | h1
    · exact absurd (hA (sk s) (by omega)).1.1.2.2.2.2 (not_le.2 h1)
    · exact absurd ((allOK_path hP hC hF (by omega) hs.recs hA).1 (sk s) (by omega)) (not_le.2 h1)
  have h1 := one_le_of_not_allOK hP hC (by omega : nrec s ≤ C.K) hA
  rw [fail0_eq hs]
  exact h1.trans (add_le_add (le_add_right le_rfl) le_rfl)

/-- `(init)`: at the start the potential is at most `K p_st + 2δ + K p_v + δ_T`. -/
lemma fail0_init_le (hP : C.toPeelParams.Valid) (hC : C.Valid) :
    fail0 C grad M gradM o u x0 0 (init (x0, o)) ≤
      ENNReal.ofReal (C.K * C.pst + 2 * C.δc + C.K * C.pv + C.δT) := by
  obtain ⟨hγ, hwB, hr, hm, hbs, hA, hK, hD1, hp⟩ := ledger_consts hP hC
  rw [fail0_eq (inv0_init (C := C) x0 o)]
  have hn : nrec (init (x0, o) : RS E) = 0 := by simp [nrec, sk, sdead, init]
  rw [hn, indP_of_not (fun ⟨j, hj, _⟩ => Nat.not_lt_zero j hj), zero_add, Nat.cast_zero, sub_zero]
  have hδ := hC.δc_pos
  have hL : ledAll C grad M o u (sh (init (x0, o))) 0 ≤ ENNReal.ofReal (2 * C.δc) := by
    unfold ledAll
    have e : ENNReal.ofReal (2 * C.δc) = ENNReal.ofReal (C.δc / 2) + ENNReal.ofReal (C.δc / 2) +
        ENNReal.ofReal (C.δc / 2) + ENNReal.ofReal (C.δc / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    rw [e]
    refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_ <;>
      exact ledPot_zero_le hP hC (by positivity) (by positivity) _
  calc _ ≤ ENNReal.ofReal (C.K * failP C) + ENNReal.ofReal (2 * C.δc) := add_le_add le_rfl hL
    _ = ENNReal.ofReal (C.K * failP C + 2 * C.δc) := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ = _ := by
      congr 1
      unfold failP
      field_simp
      ring

lemma indP_le_add4 {P A B D F : Prop} (h : P → A ∨ B ∨ D ∨ F) :
    indP P ≤ indP A + indP B + indP D + indP F := by
  classical
  by_cases hP : P
  · rw [indP_of hP]
    rcases h hP with hA | hB | hD | hF
    · rw [indP_of hA]; exact le_add_right (le_add_right (le_add_right le_rfl))
    · rw [indP_of hB]; exact le_add_right (le_add_right le_add_self)
    · rw [indP_of hD]; exact le_add_right le_add_self
    · rw [indP_of hF]; exact le_add_self
  · rw [indP_of_not hP]; exact zero_le

omit [FiniteDimensional ℝ E] in
lemma neg_mul_truncDot (γ r : ℝ) (W xs x : E) :
    -(γ * truncDot r W (x - xs)) = truncInner γ r (-W) xs x := by
  unfold truncDot truncInner
  split_ifs <;> simp [inner_neg_left]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma mul_truncSqNorm (γ r : ℝ) (xs x : E) : γ * truncSqNorm r (x - xs) = truncSq γ r xs x := by
  unfold truncSqNorm truncSq
  split_ifs <;> simp

omit [FiniteDimensional ℝ E] in
lemma measurable_truncInner [MeasurableSpace E] [BorelSpace E] (γ r : ℝ) (w xs : E) : Measurable (truncInner γ r w xs) := by
  unfold truncInner
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma measurable_truncSq [MeasurableSpace E] [BorelSpace E] (γ r : ℝ) (xs : E) : Measurable (truncSq γ r xs) := by
  unfold truncSq
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma norm_clipWeight_le {Γ : ℝ} (hΓ : 0 ≤ Γ) (w : E) : ‖clipWeight Γ w‖ ≤ Γ := by
  unfold clipWeight
  split_ifs with h
  · exact h
  · simpa using hΓ

omit [FiniteDimensional ℝ E] in
lemma stepUpd_sh (t : RS E) (w : E) : sh (stepUpd C (t, w)) = putRec t (recOf C (t, w)) := by
  unfold stepUpd
  split_ifs <;> rfl

omit [FiniteDimensional ℝ E] in
lemma nrec_stepUpd (t : RS E) (w : E) : nrec (stepUpd C (t, w)) = sk t + 1 := by
  unfold stepUpd
  split_ifs
  · simp [nrec, advance, sk, sdead]
  · simp [nrec, abortRec, sk, sdead]

/-- One ledger through the solve: when the record's increment is a measurable function `f` of the kept part
`Π_{S^⊥} w` of the solve's output, whose exponential moment under the kept part's law is at most `exp(t c_k + B)`,
the ledger's exponential does not rise in mean. -/
lemma ledPot_solve [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ] {t : RS E}
    (hfam : OnFam (famOf t)) {b vv : ℝ} {X : Rec E → ℕ → ℝ} {c : ℕ → ℝ} (hv : 0 ≤ vv) (f : E → ℝ)
    (hf : Measurable f) (hX : ∀ w, X (recOf C (t, w)) (sk t) = f (perp (famOf t) w))
    (hmgf : ∫⁻ x, ENNReal.ofReal (Real.exp (ledT C b vv * f x)) ∂(μ.map (fspan (famOf t))ᗮ.starProjection) ≤
      ENNReal.ofReal (Real.exp (ledT C b vv * c (sk t) + ledB C b vv))) :
    ∫⁻ w, ledPot C b vv X c (putRec t (recOf C (t, w))) (sk t + 1) ∂μ ≤ ledPot C b vv X c (sh t) (sk t) := by
  refine ledPot_step μ measure_univ.le hv (fun w i hi => putRec_of_lt hi) ?_
  have hP : Measurable (fspan (famOf t))ᗮ.starProjection :=
    (fspan (famOf t))ᗮ.starProjection.continuous.measurable
  have hg : Measurable fun x => ENNReal.ofReal (Real.exp (ledT C b vv * f x)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hf.const_mul _))
  rw [lintegral_map hg hP] at hmgf
  refine le_trans (le_of_eq (lintegral_congr fun w => ?_)) hmgf
  rw [putRec_self, hX, perp_eq hfam]

lemma measurable_ledPot_solve {t : RS E} (hfam : OnFam (famOf t)) [MeasurableSpace E] [BorelSpace E]
    {b vv : ℝ} {X : Rec E → ℕ → ℝ} {c : ℕ → ℝ} (f : E → ℝ) (hf : Measurable f)
    (hX : ∀ w, X (recOf C (t, w)) (sk t) = f (perp (famOf t) w)) :
    Measurable fun w => ledPot C b vv X c (putRec t (recOf C (t, w))) (sk t + 1) := by
  refine measurable_ledPot_succ (fun w i hi => putRec_of_lt hi) ?_
  have hP : Measurable (fspan (famOf t))ᗮ.starProjection :=
    (fspan (famOf t))ᗮ.starProjection.continuous.measurable
  have : (fun w => X (putRec t (recOf C (t, w)) (sk t)) (sk t)) = fun w => f ((fspan (famOf t))ᗮ.starProjection w) :=
    funext fun w => by rw [putRec_self, hX, perp_eq hfam]
  rw [this]
  exact hf.comp hP

/-- `(f2)`: the solve does not raise the failure potential's mean. -/
lemma fail2_solve (hP : C.toPeelParams.Valid) (hC : C.Valid) (hF : RunFrame C Φ grad M gradM fs o u x0)
    [MeasurableSpace E] [BorelSpace E] {φ : E → ℝ} {Sv : Machine E (E × Fam E × E × E) E}
    (hSv : SolveHyp C φ M o Sv) {N : NoiseSeq} (hN : N ∈ noiseN3) {t : RS E} (ht : Inv2 C x0 o t) :
    ∫⁻ w, fail0 C grad M gradM o u x0 (sk t + 1) (stepUpd C (t, w)) ∂(Sv.olawN N φ (solveIn t)) ≤
      fail2 C grad M gradM o u x0 (sk t) t := by
  obtain ⟨hγ, hwB, hr, hm, hbs, hAK, hK, hD1, hp⟩ := ledger_consts hP hC
  have hal := ht.inv1.alive
  have hkK := ht.inv1.k_lt
  have hfam : OnFam (famOf t) := ((famOf_spec E).2 t).1
  set μ := Sv.olawN N φ (solveIn t)
  set V := fspan (famOf t)
  set a := -perp (famOf t) (sg t)
  set xs := keptPoint C M o V a (sc t)
  set ν := μ.map Vᗮ.starProjection
  have ha : a ∈ Vᗮ := by
    simp only [a, perp_eq hfam]; exact Submodule.neg_mem _ (Submodule.starProjection_apply_mem _ _)
  have hal' : ‖a‖ ≤ C.amax := by
    simp only [a, norm_neg, perp_eq hfam]
    exact (Submodule.norm_starProjection_apply_le _ _).trans ht.g_le
  have hSO : SolveOutC C xs ν := by
    have := hSv N hN (famOf t) a (sc t) hfam ha hal' ht.inv1.c_mem ht.inv1.c_le
    simp only [μ, ν, xs, V]
    rwa [show solveIn t = (o, famOf t, a, sc t) by rw [solveIn, ht.inv1.inv0.o_eq]]
  have hD := hP.D_pos
  have hpv := hC.pv_nonneg
  have hrr : C.ℓB * C.σh * C.G / C.R0 + C.bsv * C.G / C.D ≤ C.rς := (rς_eq hP hC).ge
  set Wt := clipWeight C.wB (-Vᗮ.starProjection (grad (center C t)) - (2 : ℝ) • xs)
  have hWt : ‖-Wt‖ ≤ C.wB := by rw [norm_neg]; exact norm_clipWeight_le hwB.le _
  have hkK' : sk t + 1 ≤ C.K := hkK
  -- the four ledgers through the solve
  have l1 : ∫⁻ w, ledSign C grad M o (putRec t (recOf C (t, w))) (sk t + 1) ∂μ ≤ ledSign C grad M o (sh t) (sk t) := by
    refine ledPot_solve μ hfam (by positivity) (truncInner C.γa C.rς (-Wt) xs) (measurable_truncInner _ _ _ _)
      (fun w => ?_) ?_
    · show incSign C grad M o (recOf C (t, w)) = _
      simp only [incSign, show ‖rg (recOf C (t, w))‖ ≤ C.amax from ht.g_le, ↓reduceIte]
      exact neg_mul_truncDot _ _ _ _ _
    · exact solveInner_mgf C E ν xs (-Wt) C.γa C.rς C.wB _ _ _ hSO hD hpv hrr hγ.le (chT_nonneg _ _ _) hr.le hWt
        le_rfl (by positivity) le_rfl
  have l2 : ∫⁻ w, ledPotW C grad M o (putRec t (recOf C (t, w))) (sk t + 1) ∂μ ≤
      ledPotW C grad M o (sh t) (sk t) := by
    have hw := wA_mono hγ hkK'
    have hw0 := (wA_pos hγ (sk t)).le
    refine ledPot_solve μ hfam (by positivity) (truncInner (C.γa * wA C.γa (sk t + 1)) C.rς (-Wt) xs)
      (measurable_truncInner _ _ _ _) (fun w => ?_) ?_
    · show incPot C grad M o (recOf C (t, w)) (sk t) = _
      simp only [incPot, show ‖rg (recOf C (t, w))‖ ≤ C.amax from ht.g_le, ↓reduceIte]
      rw [← mul_assoc]
      exact neg_mul_truncDot _ _ _ _ _
    · have hγw : C.γa * wA C.γa (sk t + 1) ≤ C.γa * wA C.γa C.K := mul_le_mul_of_nonneg_left hw hγ.le
      have hγw0 : 0 ≤ C.γa * wA C.γa (sk t + 1) := mul_nonneg hγ.le hw0
      refine solveInner_mgf C E ν xs (-Wt) _ C.rς C.wB _ _ _ hSO hD hpv hrr hγw0 (chT_nonneg _ _ _)
        hr.le hWt ?_ (by positivity) ?_
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγw hwB.le) hr.le
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγw0 hγw 2)
          (sq_nonneg _)) hm.le
  have l3 : ∫⁻ w, ledSq C M o (putRec t (recOf C (t, w))) (sk t + 1) ∂μ ≤ ledSq C M o (sh t) (sk t) := by
    refine ledPot_solve μ hfam (by positivity) (truncSq C.γa C.rς xs) (measurable_truncSq _ _ _)
      (fun w => ?_) ?_
    · show incSq C M o (recOf C (t, w)) = _
      simp only [incSq, show ‖rg (recOf C (t, w))‖ ≤ C.amax from ht.g_le, ↓reduceIte]
      exact mul_truncSqNorm _ _ _ _
    · exact (solveStep_bounds C E ν xs 0 C.γa C.rς 0 _ hSO hD hpv hrr).2.2 hγ.le (chT_nonneg _ _ _) hr.le
        (by positivity)
  have l4 : ∫⁻ w, ledU C M o u (putRec t (recOf C (t, w))) (sk t + 1) ∂μ ≤ ledU C M o u (sh t) (sk t) := by
    have hwa := (wA_le_and_wa_le hγ (sk t + 1)).2
    have hwa0 := (wa_succ_pos hγ (sk t)).le
    have hk1 : ((sk t + 1 : ℕ) : ℝ) ≤ C.K := by exact_mod_cast hkK'
    have hwaK : wa C.γa (sk t + 1) ≤ C.γa * C.K := hwa.trans (mul_le_mul_of_nonneg_left hk1 hγ.le)
    refine ledPot_solve μ hfam (by positivity) (truncInner (wa C.γa (sk t + 1)) C.rς (-u) xs)
      (measurable_truncInner _ _ _ _) (fun w => ?_) ?_
    · show incU C M o u (recOf C (t, w)) (sk t) = _
      simp only [incU, show ‖rg (recOf C (t, w))‖ ≤ C.amax from ht.g_le, ↓reduceIte]
      exact neg_mul_truncDot _ _ _ _ _
    · refine solveInner_mgf C E ν xs (-u) _ C.rς C.D1 _ _ _ hSO hD hpv hrr hwa0 (chT_nonneg _ _ _) hr.le
        (by rw [norm_neg]; exact hF.u_le) ?_ (by positivity) ?_
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwaK hD1.le) hr.le
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hwa0 hwaK 2)
          (sq_nonneg _)) hm.le
  have hm1 : Measurable fun w => ledSign C grad M o (putRec t (recOf C (t, w))) (sk t + 1) :=
    measurable_ledPot_solve hfam (truncInner C.γa C.rς (-Wt) xs) (measurable_truncInner C.γa C.rς (-Wt) xs)
      fun w => by
      show incSign C grad M o (recOf C (t, w)) = _
      simp only [incSign, show ‖rg (recOf C (t, w))‖ ≤ C.amax from ht.g_le, ↓reduceIte]
      exact neg_mul_truncDot _ _ _ _ _
  have hm2 : Measurable fun w => ledPotW C grad M o (putRec t (recOf C (t, w))) (sk t + 1) :=
    measurable_ledPot_solve hfam (truncInner (C.γa * wA C.γa (sk t + 1)) C.rς (-Wt) xs)
      (measurable_truncInner (C.γa * wA C.γa (sk t + 1)) C.rς (-Wt) xs) fun w => by
      show incPot C grad M o (recOf C (t, w)) (sk t) = _
      simp only [incPot, show ‖rg (recOf C (t, w))‖ ≤ C.amax from ht.g_le, ↓reduceIte]
      rw [← mul_assoc]
      exact neg_mul_truncDot _ _ _ _ _
  have hm3 : Measurable fun w => ledSq C M o (putRec t (recOf C (t, w))) (sk t + 1) :=
    measurable_ledPot_solve hfam (truncSq C.γa C.rς xs) (measurable_truncSq C.γa C.rς xs) fun w => by
      show incSq C M o (recOf C (t, w)) = _
      simp only [incSq, show ‖rg (recOf C (t, w))‖ ≤ C.amax from ht.g_le, ↓reduceIte]
      exact mul_truncSqNorm _ _ _ _
  have hL : ∫⁻ w, ledAll C grad M o u (putRec t (recOf C (t, w))) (sk t + 1) ∂μ ≤
      ledAll C grad M o u (sh t) (sk t) := by
    have hm12 : Measurable fun w => ledSign C grad M o (putRec t (recOf C (t, w))) (sk t + 1) +
        ledPotW C grad M o (putRec t (recOf C (t, w))) (sk t + 1) := hm1.add hm2
    have hm123 : Measurable fun w => ledSign C grad M o (putRec t (recOf C (t, w))) (sk t + 1) +
        ledPotW C grad M o (putRec t (recOf C (t, w))) (sk t + 1) +
        ledSq C M o (putRec t (recOf C (t, w))) (sk t + 1) := hm12.add hm3
    unfold ledAll
    rw [lintegral_add_left hm123, lintegral_add_left hm12, lintegral_add_left hm1]
    exact add_le_add (add_le_add (add_le_add l1 l2) l3) l4
  -- the solve's event
  set ev : Set E := {w | C.rς < ‖perp (famOf t) w - xs‖}
  have hPm : Measurable Vᗮ.starProjection := Vᗮ.starProjection.continuous.measurable
  have hB : MeasurableSet {x : E | C.rς < ‖x - xs‖} := measurableSet_lt measurable_const (by fun_prop)
  have hev_eq : ev = Vᗮ.starProjection ⁻¹' {x : E | C.rς < ‖x - xs‖} := by
    ext w; simp only [ev, Set.mem_ofPred_eq, Set.mem_preimage, perp_eq hfam, V]
  have hev : MeasurableSet ev := by rw [hev_eq]; exact hPm hB
  have hμev : μ ev ≤ ENNReal.ofReal C.pv := by
    rw [hev_eq, ← Measure.map_apply hPm hB]
    exact (solveStep_bounds C E ν xs 0 0 C.rς 0 0 hSO hD hpv hrr).1
  -- the pointwise bound
  set A := indP (Failed C grad M gradM o u (sh t) (sk t))
  set T := indP (AllOK C grad M gradM o u (sh t) (sk t) ∧ ¬ TiltOK C gradM o t)
  set S := indP (AllOK C grad M gradM o u (sh t) (sk t) ∧ ¬ StOK C grad M o u t)
  set R0 := ENNReal.ofReal (((C.K : ℝ) - ((sk t + 1 : ℕ) : ℝ)) * failP C)
  have hpt : ∀ w, fail0 C grad M gradM o u x0 (sk t + 1) (stepUpd C (t, w)) ≤
      (A + T + S) + (ev.indicator 1 w + ledAll C grad M o u (putRec t (recOf C (t, w))) (sk t + 1)) + R0 := by
    intro w
    rw [fail0_eq (inv0_stepUpd ht w), stepUpd_sh, nrec_stepUpd]
    have hold : ∀ i < sk t, putRec t (recOf C (t, w)) i = sh t i := fun i hi => putRec_of_lt hi
    have hf : indP (Failed C grad M gradM o u (putRec t (recOf C (t, w))) (sk t + 1)) ≤
        A + T + S + ev.indicator 1 w := by
      rw [← indP_eq_indicator (w ∈ ev) ev w Iff.rfl]
      refine indP_le_add4 fun hf => ?_
      rcases failed_succ hold hf with h1 | ⟨hA, hE⟩
      · exact Or.inl h1
      · rw [putRec_self] at hE
        by_cases hS : StOK C grad M o u t
        · by_cases hT : TiltOK C gradM o t
          · refine Or.inr (Or.inr (Or.inr ?_))
            by_contra hw
            exact hE ⟨hS, hT, not_lt.1 hw⟩
          · exact Or.inr (Or.inl ⟨hA, hT⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hA, hS⟩))
    calc _ ≤ (A + T + S + ev.indicator 1 w) + R0 + ledAll C grad M o u (putRec t (recOf C (t, w))) (sk t + 1) := by
          gcongr
      _ = _ := by ring
  calc _ ≤ ∫⁻ w, (A + T + S) + (ev.indicator 1 w + ledAll C grad M o u (putRec t (recOf C (t, w))) (sk t + 1)) + R0
          ∂μ := lintegral_mono hpt
    _ = (A + T + S) + (μ ev + ∫⁻ w, ledAll C grad M o u (putRec t (recOf C (t, w))) (sk t + 1) ∂μ) + R0 := by
      rw [lintegral_const_add_add, lintegral_add_left (measurable_one.indicator hev), lintegral_indicator_one hev]
    _ ≤ (A + T + S) + (ENNReal.ofReal C.pv + ledAll C grad M o u (sh t) (sk t)) + R0 := by gcongr
    _ = fail2 C grad M gradM o u x0 (sk t) t := by
      rw [fail2_eq ht]
      have h1 : 0 ≤ ((C.K : ℝ) - ((sk t + 1 : ℕ) : ℝ)) * failP C := by
        have : ((sk t + 1 : ℕ) : ℝ) ≤ C.K := by exact_mod_cast hkK'
        exact mul_nonneg (by linarith) hp
      rw [show (A + T + S) + (ENNReal.ofReal C.pv + ledAll C grad M o u (sh t) (sk t)) + R0 =
          A + T + S + (R0 + ENNReal.ofReal C.pv) + ledAll C grad M o u (sh t) (sk t) by ring,
        ← ENNReal.ofReal_add h1 hpv]
      congr 3
      push_cast
      ring

/-- Every record's increment of the four ledgers is `0` at a null solve error. -/
lemma incs_zero {r : Rec E} (h0 : rT r - rXs C M o r = 0) (i : ℕ) :
    incSign C grad M o r = 0 ∧ incPot C grad M o r i = 0 ∧ incSq C M o r = 0 ∧ incU C M o u r i = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [incSign, incPot, incSq, incU, h0, truncDot, truncSqNorm, inner_zero_right, norm_zero, ite_self,
      mul_zero, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]

/-- With every record before `k < K` good and a record at `k` whose increments are `0`, the ledgers after `k` are
below their levels. -/
lemma ledOK_of_zero (hP : C.toPeelParams.Valid) (hC : C.Valid) {h : ℕ → Rec E} {k : ℕ}
    (hA : AllOK C grad M gradM o u h k)
    (h0 : incSign C grad M o (h k) = 0 ∧ incPot C grad M o (h k) k = 0 ∧ incSq C M o (h k) = 0 ∧
      incU C M o u (h k) k = 0) :
    LedOK C grad M o u h k := by
  obtain ⟨hγ, hwB, hr, hm, hbs, hAK, hK, hD1, hp⟩ := ledger_consts hP hC
  have hlev := ledger_levels C hP hC
  have hlam := lamδ_pos hC
  have hG := hP.pos_G; have hD := hP.D_pos
  have hbu : 0 ≤ C.bu * C.G := by unfold CountParams.bu; have := hC.bsv_pos; positivity
  have l1 : 0 ≤ C.mς * C.G := le_trans (by unfold bsP mS at *; positivity) hlev.1
  have l2 : 0 ≤ wA C.γa C.K * C.mς * C.G := le_trans (by unfold bsP mS at *; positivity) hlev.2.1
  have l3 : 0 ≤ C.bς * C.G := le_trans (by unfold mS at *; positivity) hlev.2.2.1
  have l4 : 0 ≤ C.mu * C.D ^ 2 := le_trans (by unfold mS at *; positivity) hlev.2.2.2
  obtain ⟨e1, e2, e3, e4⟩ := h0
  unfold LedOK
  simp only [sum_range_succ, e1, e2, e3, e4, add_zero]
  rcases k with _ | k
  · simp only [range_zero, sum_empty, zero_add]
    refine ⟨l1, l2, l3, ?_⟩
    have : 0 ≤ wa C.γa 1 := (wa_succ_pos hγ 0).le
    nlinarith [mul_nonneg this hbu]
  · obtain ⟨-, k1, k2, k3, k4⟩ := hA k (Nat.lt_succ_self k)
    refine ⟨k1, k2, k3, k4.trans ?_⟩
    have := (wa_succ_pos hγ (k + 1)).le
    nlinarith [mul_nonneg this hbu]

/-- The sign terms' share fits at a good stage: with every record before `k` good and the stage's and the tilt's
events, a record at `k` with a null solve error is good, so the induction at `k + 1` bounds the sign terms. -/
lemma share_of_good (hP : C.toPeelParams.Valid) (hC : C.Valid) (hF : RunFrame C Φ grad M gradM fs o u x0)
    {t : RS E} (ht : Inv2 C x0 o t) (hA : AllOK C grad M gradM o u (sh t) (sk t)) (hSt : StOK C grad M o u t)
    (hTi : TiltOK C gradM o t) :
    zSum C grad M o (sh t) (sk t) + max (zPre C grad M o t) 0 ≤ (C.cZB + C.csign) * C.G / C.γa := by
  obtain ⟨hγ, hwB, hr, hm, hbs, hAK, hK, hD1, hp⟩ := ledger_consts hP hC
  have hal := ht.inv1.alive
  have hkK := ht.inv1.k_lt
  have hfam : OnFam (famOf t) := ((famOf_spec E).2 t).1
  set xs := keptPoint C M o (fspan (famOf t)) (-perp (famOf t) (sg t)) (sc t)
  set r : Rec E := recOf C (t, xs) with hr_def
  have hxs : xs ∈ (fspan (famOf t))ᗮ := (rec_peel hP hF r hfam ht.inv1.c_mem ht.inv1.c_le).1
  have hT : rT r = xs := by
    show perp (famOf t) xs = xs
    rw [perp_eq hfam]
    exact Submodule.starProjection_eq_self_iff.2 hxs
  have h0 : rT r - rXs C M o r = 0 := by rw [hT]; exact sub_self xs
  have hold : ∀ i < sk t, putRec t r i = sh t i := fun i hi => putRec_of_lt hi
  have hself : putRec t r (sk t) = r := putRec_self t r
  have hrec : ∀ j < sk t + 1, RecOK C x0 o (putRec t r) j :=
    recs_putRec ht.inv1.inv0 hal rfl rfl rfl rfl rfl ht.inv1.c_mem ht.inv1.c_le (by rw [hT]; exact hxs)
  have hA0 : AllOK C grad M gradM o u (putRec t r) (sk t) := (allOK_congr hold).2 hA
  have hA' : AllOK C grad M gradM o u (putRec t r) (sk t + 1) := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact hA0 i hi
    · refine ⟨?_, ledOK_of_zero hP hC hA0 (by rw [hself]; exact incs_zero h0 _)⟩
      rw [hself]
      exact ⟨hSt, hTi, by rw [h0, norm_zero]; exact hr.le⟩
  have hz := allOK_zSum_le hP hC hF (Nat.succ_le_of_lt hkK) hrec hA'
  have heq : zSum C grad M o (putRec t r) (sk t + 1) = zSum C grad M o (sh t) (sk t) + max (zPre C grad M o t) 0 := by
    unfold zSum
    rw [sum_range_succ, hself]
    congr 1
    exact sum_congr rfl fun j hj => by rw [hold j (mem_range.1 hj)]
  rw [← heq]
  exact hz

/-- `(c2)`: after the stage, a bad input of the solve means a failure. -/
lemma one_le_fail2 (hP : C.toPeelParams.Valid) (hC : C.Valid) (hF : RunFrame C Φ grad M gradM fs o u x0)
    {t : RS E} (ht : Inv2 C x0 o t)
    (hbad : ¬ GoodPre C ((C.cZB + C.csign) * C.G / C.γa) Φ grad M gradM fs o u t) :
    1 ≤ fail2 C grad M gradM o u x0 (sk t) t := by
  rw [fail2_eq ht]
  by_cases hA : AllOK C grad M gradM o u (sh t) (sk t)
  · have hc := allOK_center_good hP hC hF ht.inv1.inv0 ht.inv1.alive hA
    by_cases hS : StOK C grad M o u t
    · by_cases hT : TiltOK C gradM o t
      · exact absurd ⟨hc, hS, hT, share_of_good hP hC hF ht hA hS hT⟩ hbad
      · rw [indP_of (And.intro hA hT)]
        exact le_add_right (le_add_right (le_add_right le_add_self))
    · rw [indP_of (And.intro hA hS)]
      exact le_add_right (le_add_right le_add_self)
  · exact (one_le_of_not_allOK hP hC ht.inv1.inv0.k_le hA).trans
      (add_le_add (le_add_right (le_add_right (le_add_right le_rfl))) le_rfl)

end Steps

/-- The run's failure potential as the bill reads it (`FailBillSpec`). -/
theorem failBill : FailBillSpec := by
  intro C E _ _ _ _ _ hP hC St Tm Sv φ Φ M grad gradM fs o u x0 _ hF hSt hT hSv
  refine ⟨fail0 C grad M gradM o u x0, fail1 C grad M gradM o u x0, fail2 C grad M gradM o u x0,
    ?_, ?_, ?_, ?_, ?_, fail0_init_le hP hC⟩
  · intro k hk N hN s hs _ hal hsk
    subst hsk
    exact fail0_tilt hP hC hF hT hN hs hal hk
  · intro k _ N hN t ht _ htk
    subst htk
    exact fail1_stage hP hC hF hSt hN ht
  · intro k _ N hN t ht _ htk
    subst htk
    exact fail2_solve hP hC hF hSv hN ht
  · intro k _ t ht _ htk hbad
    subst htk
    exact one_le_fail1 hP hC hF ht hbad
  · intro k _ t ht _ htk hbad
    subst htk
    exact one_le_fail2 hP hC hF ht hbad

end BcoDim.Count.Run
