/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.RunFree
public import BcoDim.Oct30.Count.OctF

@[expose] public section

/-!
# The expected bill of the run whether or not a comparator exists

Through the machine of RunM.lean: RunCost.lean with the potential of the failures
`fPot` of RunFree.lean, and the start `x₀` in place of the comparator where the bill of a stage off the good event is
asked.

* `dist_center_le0`: on a path (`PathOK`), the centre of a live stage is within `53 D` of the start
  (`3√2 (k + 1) R ≤ (48 + 3√2) D`).
* The potential of the bill with `t` stages left: `t c_g + t c_b ρ_t + (N_tot - c) c_o` on a path state, `⊤` off
  them, where `ρ_t = fPot`, `c_g` bounds the bill of a stage at a good state (`RCore0`), `c_b` the bill of a stage
  whose centre is within `53 D` of `x₀`, `c_o` the bill of a call of the oracle.

The expected bill of the run is at most `K c_g + K c_b min(1, K p_st + N_tot δ_L) + N_tot c_o`;
On almost every path at most `K` stages and `N_tot` calls, and a live run has moved at most
`3√2 R` per stage.

The class N3: `fPeelCostPot_slotN`, `fCostPot_stageN` (through `PotLeN`), `runM_cost_freeN`, `runM_pathBd_freeN`,
the bounds of the stage and the oracle asked under every noise of N3; one transition is stated under one noise
sequence (`fPeelCostPot_callN`, `fCostPot_stage_liveN`), and its Gaussian case keeps the former name.
-/

open MeasureTheory RealInnerProductSpace Submodule
open scoped ENNReal

namespace BcoDim.Oct30.Count

open BcoDim.Oct30

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {m N : ℕ}

attribute [local instance] inhabE

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On every path, the centre of a live stage is within `53 D` of the start. -/
lemma dist_center_le0 {P : OctParams} {Φ : E → ℝ} {grad : E → E} {fs : ℝ} {x0 : E}
    (hp : FreeHyp P Φ grad fs x0) {r : RunSt E m} (h : PathOK P x0 r) (hal : rdead r = false) (hk : rk r < P.K) :
    ‖x0 - center P r‖ ≤ 53 * P.D := by
  have hγ := hp.pos_γa
  have hR := hp.pos_R
  have hD := hp.pos_D
  obtain ⟨hmom, hx0, hxm⟩ := h.2.2 hal
  have hc := center_sub_x hγ hmom
  have hcx : ‖center P r - rx r‖ ≤ 3 * √2 * P.R := by
    rw [hc, norm_smul, Real.norm_eq_abs]
    have hb := abs_wβ_le hγ (rk r + 1)
    calc |wβ P.γa (rk r + 1)| * ‖rx r - rxm r‖ ≤ 1 * (3 * √2 * P.R) :=
          mul_le_mul hb hxm (norm_nonneg _) zero_le_one
      _ = 3 * √2 * P.R := one_mul _
  have hkK : (rk r : ℝ) + 1 ≤ P.K := by exact_mod_cast hk
  have hs := sqrt_two_le
  have hs0 := Real.sqrt_nonneg 2
  have hKR := hp.K_le
  have h3 : ((rk r : ℝ) + 1) * (3 * √2 * P.R) ≤ (48 + 3 * √2) * P.D := by
    have h1 : ((rk r : ℝ) + 1) * P.R ≤ (8 * √2 + 1) * P.D :=
      (mul_le_mul_of_nonneg_right hkK hR.le).trans hKR
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have : ((rk r : ℝ) + 1) * (3 * √2 * P.R) = 3 * √2 * (((rk r : ℝ) + 1) * P.R) := by ring
    rw [this]
    calc 3 * √2 * (((rk r : ℝ) + 1) * P.R) ≤ 3 * √2 * ((8 * √2 + 1) * P.D) := by gcongr
      _ = (48 + 3 * √2) * P.D := by nlinarith
  calc ‖x0 - center P r‖ = ‖(x0 - rx r) - (center P r - rx r)‖ := by congr 1; abel
    _ ≤ ‖x0 - rx r‖ + ‖center P r - rx r‖ := norm_sub_le _ _
    _ ≤ rk r * (3 * √2 * P.R) + 3 * √2 * P.R := by
        rw [norm_sub_rev x0 (rx r)]
        exact add_le_add hx0 hcx
    _ = ((rk r : ℝ) + 1) * (3 * √2 * P.R) := by ring
    _ ≤ 53 * P.D := by nlinarith

section Pots

variable (P : OctParams) (Φ : E → ℝ) (grad : E → E) (fs : ℝ) (x0 w0 : E) (Kout : Set E) (pst δL : ℝ≥0∞)
  (cg cb co : ℝ≥0∞)

open Classical in
/-- The potential of the bill, with `t` stages left. -/
noncomputable def fCostPot (t : ℕ) (r : RunSt E m) : ℝ≥0∞ :=
  if PathOK P x0 r then
    t * cg + t * cb * fPot P Φ fs x0 w0 pst δL t r + ((P.Ntot - rcalls r : ℕ) : ℝ≥0∞) * co
  else ⊤

open Classical in
/-- The potential of the bill inside a peel, with `t` stages left after the stage. -/
noncomputable def fPeelCostPot (t : ℕ) (p : PeelSt E m N) : ℝ≥0∞ :=
  if PPathOK P x0 p then
    t * cg + t * cb * fPeelPot P Φ grad fs x0 w0 Kout pst δL t p + ((P.Ntot - rcalls (pr p) : ℕ) : ℝ≥0∞) * co
  else ⊤

end Pots

section Path

variable {P : OctParams} {Φ : E → ℝ} {grad : E → E} {fs : ℝ} {x0 w0 : E} {Kout : Set E} {pst δL : ℝ≥0∞}
  {cg cb co : ℝ≥0∞} {ℓ : E → ℝ} {b : E → ℝ≥0∞}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma fCostPot_of {t : ℕ} {r : RunSt E m} (h : PathOK P x0 r) :
    fCostPot P Φ fs x0 w0 pst δL cg cb co t r =
      t * cg + t * cb * fPot P Φ fs x0 w0 pst δL t r + ((P.Ntot - rcalls r : ℕ) : ℝ≥0∞) * co := by
  unfold fCostPot; rw [ite_eq_left h]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma fCostPot_of_not {t : ℕ} {r : RunSt E m} (h : ¬ PathOK P x0 r) :
    fCostPot P Φ fs x0 w0 pst δL cg cb co t r = ⊤ := by
  unfold fCostPot; rw [ite_eq_right h]

omit [MeasurableSpace E] [BorelSpace E] in
lemma fPeelCostPot_of {t : ℕ} {p : PeelSt E m N} (h : PPathOK P x0 p) :
    fPeelCostPot P Φ grad fs x0 w0 Kout pst δL cg cb co t p =
      t * cg + t * cb * fPeelPot P Φ grad fs x0 w0 Kout pst δL t p +
        ((P.Ntot - rcalls (pr p) : ℕ) : ℝ≥0∞) * co := by
  unfold fPeelCostPot; rw [ite_eq_left h]

omit [MeasurableSpace E] [BorelSpace E] in
lemma fPeelCostPot_of_not {t : ℕ} {p : PeelSt E m N} (h : ¬ PPathOK P x0 p) :
    fPeelCostPot P Φ grad fs x0 w0 Kout pst δL cg cb co t p = ⊤ := by
  unfold fPeelCostPot; rw [ite_eq_right h]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A transition of the peel that costs nothing and keeps the calls. -/
lemma fPeelCostPot_mono {p q : PeelSt E m N} {t : ℕ} (hpq : PPathOK P x0 p → PPathOK P x0 q)
    (hc : rcalls (pr q) = rcalls (pr p))
    (hpot : fPeelPot P Φ grad fs x0 w0 Kout pst δL t q ≤ fPeelPot P Φ grad fs x0 w0 Kout pst δL t p) :
    fPeelCostPot P Φ grad fs x0 w0 Kout pst δL cg cb co t q ≤
      fPeelCostPot P Φ grad fs x0 w0 Kout pst δL cg cb co t p := by
  by_cases h : PPathOK P x0 p
  · rw [fPeelCostPot_of (hpq h), fPeelCostPot_of h, hc]
    gcongr
  · rw [fPeelCostPot_of_not h]; exact le_top

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A skipped stage. -/
lemma fCostPot_skip_le {r : RunSt E m} (hr : rdead r = true ∨ P.K ≤ rk r) (t : ℕ) :
    fCostPot P Φ fs x0 w0 pst δL cg cb co t r ≤ fCostPot P Φ fs x0 w0 pst δL cg cb co (t + 1) r := by
  by_cases h : PathOK P x0 r
  · rw [fCostPot_of h, fCostPot_of h]
    have ht : (t : ℝ≥0∞) ≤ ((t + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.le_succ t
    gcongr
    exact fPot_skip_le hr t
  · rw [fCostPot_of_not (t := t + 1) h]; exact le_top

variable (hp : FreeHyp P Φ grad fs x0)
include hp

omit [MeasurableSpace E] [BorelSpace E] in
/-- The step after the peel. -/
lemma fCostPot_finish (hm : P.K + 2 ≤ m) (t : ℕ) (p : PeelSt E m N) :
    fCostPot P Φ fs x0 w0 pst δL cg cb co t (finish P p) ≤
      fPeelCostPot P Φ grad fs x0 w0 Kout pst δL cg cb co t p := by
  by_cases h : PPathOK P x0 p
  · rw [fCostPot_of (pathOK_finish hp.pos_γa h), fPeelCostPot_of h, rcalls_finish]
    gcongr
    exact fPot_finish hp hm t p
  · rw [fPeelCostPot_of_not h]; exact le_top

omit [BorelSpace E] in
/-- A call of the oracle pays `c_o`. -/
lemma fPeelCostPot_callN (O : Machine E E (Bool × E)) {Dir : Set E} (Nz : NoiseSeq)
    (hO : ∀ g ∈ Dir, O.olawN Nz ℓ g {o | ¬ (o.1 = true → o.2 ∈ Kout)} ≤ δL)
    (hOb : ∀ g, O.olawN Nz ℓ g {o | ¬ (o.1 = true → ‖o.2‖ ≤ 2 * P.D ∧ P.τ1 - P.τ0 / 8 < ⟪g, o.2⟫)} = 0)
    (hDir : ∀ g : E, ⟪x0, g⟫ = 0 → ⟪w0, g⟫ = 0 → g ∈ Dir) (hOc : ∀ g, O.ecostN Nz ℓ b g ≤ co) (hcb : cb ≠ ⊤)
    {p : PeelSt E m N} (hdd : ¬ (rdead (pr p) = true ∨ pdone p = true)) (hcap : ¬ P.Ntot ≤ rcalls (pr p))
    (t : ℕ) :
    O.ecostN Nz ℓ b (peelPoint P p) +
        ∫⁻ o, fPeelCostPot P Φ grad fs x0 w0 Kout pst δL cg cb co t (callUpd (p, o)) ∂(O.olawN Nz ℓ (peelPoint P p)) ≤
      fPeelCostPot P Φ grad fs x0 w0 Kout pst δL cg cb co t p := by
  by_cases h : PPathOK P x0 p
  · have hc : rcalls (pr p) < P.Ntot := Nat.lt_of_not_le hcap
    set C : ℝ≥0∞ := t * cg + ((P.Ntot - (rcalls (pr p) + 1) : ℕ) : ℝ≥0∞) * co with hC
    have hpt : ∀ o, fPeelCostPot P Φ grad fs x0 w0 Kout pst δL cg cb co t (callUpd (p, o)) =
        C + (t * cb) * fPeelPot P Φ grad fs x0 w0 Kout pst δL t (callUpd (p, o)) := by
      intro o
      rw [fPeelCostPot_of (pPathOK_callUpd h hc o), rcalls_callUpd, hC]
      ring
    have htcb : (t : ℝ≥0∞) * cb ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top t) hcb
    have hint : ∫⁻ o, fPeelCostPot P Φ grad fs x0 w0 Kout pst δL cg cb co t (callUpd (p, o))
          ∂(O.olawN Nz ℓ (peelPoint P p)) ≤
        C + (t * cb) * fPeelPot P Φ grad fs x0 w0 Kout pst δL t p := by
      simp_rw [hpt]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul' _ _ htcb]
      gcongr
      exact fPeelPot_callN hp O Nz hO hOb hDir hdd hc t
    have e : P.Ntot - rcalls (pr p) = (P.Ntot - (rcalls (pr p) + 1)) + 1 := by omega
    calc O.ecostN Nz ℓ b (peelPoint P p) + ∫⁻ o, fPeelCostPot P Φ grad fs x0 w0 Kout pst δL cg cb co t
            (callUpd (p, o)) ∂(O.olawN Nz ℓ (peelPoint P p))
        ≤ co + (C + (t * cb) * fPeelPot P Φ grad fs x0 w0 Kout pst δL t p) := add_le_add (hOc _) hint
      _ = fPeelCostPot P Φ grad fs x0 w0 Kout pst δL cg cb co t p := by
          rw [fPeelCostPot_of h, e, hC]; push_cast; ring
  · rw [fPeelCostPot_of_not h]; exact le_top

omit [BorelSpace E] in
/-- A live stage pays `c_g` at a good state and `c_b` otherwise. -/
lemma fCostPot_stage_liveN (St : Machine E E E) (Nz : NoiseSeq)
    (hSt : ∀ r : RunSt E m, RCore0 P Φ fs x0 w0 r → rk r < P.K →
      St.olawN Nz ℓ (center P r) {xb | ¬ SGood P grad Kout (center P r) (fspan (re r)) xb} ≤ pst)
    (hStg : ∀ r : RunSt E m, RCore0 P Φ fs x0 w0 r → rk r < P.K → St.ecostN Nz ℓ b (center P r) ≤ cg)
    (hStb : ∀ r : RunSt E m, ‖x0 - center P r‖ ≤ 53 * P.D → St.ecostN Nz ℓ b (center P r) ≤ cb) (hcb : cb ≠ ⊤)
    {r : RunSt E m} (hr : ¬ (rdead r = true ∨ P.K ≤ rk r)) (t : ℕ) :
    St.ecostN Nz ℓ b (center P r) + ∫⁻ xb, fPeelCostPot P Φ grad fs x0 w0 Kout pst δL cg cb co t
        (peelInit (N := N) P (r, xb)) ∂(St.olawN Nz ℓ (center P r)) ≤
      fCostPot P Φ fs x0 w0 pst δL cg cb co (t + 1) r := by
  by_cases h : PathOK P x0 r
  · have hal : rdead r = false := by simpa using (not_or.mp hr).1
    have hk : rk r < P.K := Nat.lt_of_not_le (not_or.mp hr).2
    set C : ℝ≥0∞ := t * cg + ((P.Ntot - rcalls r : ℕ) : ℝ≥0∞) * co with hC
    set ρ := fPot P Φ fs x0 w0 pst δL (t + 1) r with hρ
    have hpt : ∀ xb, fPeelCostPot P Φ grad fs x0 w0 Kout pst δL cg cb co t (peelInit (N := N) P (r, xb)) =
        C + (t * cb) * fPeelPot P Φ grad fs x0 w0 Kout pst δL t (peelInit (N := N) P (r, xb)) := by
      intro xb
      rw [fPeelCostPot_of (pPathOK_peelInit h hr xb), rcalls_peelInit, hC]
      ring
    have htcb : (t : ℝ≥0∞) * cb ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top t) hcb
    have hint : ∫⁻ xb, fPeelCostPot P Φ grad fs x0 w0 Kout pst δL cg cb co t (peelInit (N := N) P (r, xb))
          ∂(St.olawN Nz ℓ (center P r)) ≤ C + (t * cb) * ρ := by
      simp_rw [hpt]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul' _ _ htcb]
      gcongr
      exact fPot_stage_liveN hp.pos_G St Nz hSt hr t
    have hcost : St.ecostN Nz ℓ b (center P r) ≤ cg + cb * ρ := by
      by_cases hg : RGood0T P Φ fs x0 w0 (t + 1) r
      · exact (hStg r hg.1 hk).trans le_self_add
      · rw [hρ, fPot_bad hg hal, mul_one]
        exact (hStb r (dist_center_le0 hp h hal hk)).trans le_add_self
    calc St.ecostN Nz ℓ b (center P r) + ∫⁻ xb, fPeelCostPot P Φ grad fs x0 w0 Kout pst δL cg cb co t
            (peelInit (N := N) P (r, xb)) ∂(St.olawN Nz ℓ (center P r))
        ≤ (cg + cb * ρ) + (C + (t * cb) * ρ) := add_le_add hcost hint
      _ = fCostPot P Φ fs x0 w0 pst δL cg cb co (t + 1) r := by
          rw [fCostPot_of h, hC]; push_cast; ring
  · rw [fCostPot_of_not h]; exact le_top

variable (hℓ : Measurable ℓ) (hb : Measurable b) (O : Machine E E (Bool × E)) (hτ : 0 < P.τ0) {Dir : Set E}
include hℓ hb

/-- One slot of the peel under the class N3, as a potential of the bill. -/
lemma fPeelCostPot_slotN (hO : ∀ Nz ∈ noiseN3, ∀ g ∈ Dir, O.olawN Nz ℓ g {o | ¬ (o.1 = true → o.2 ∈ Kout)} ≤ δL)
    (hOb : ∀ Nz ∈ noiseN3, ∀ g,
      O.olawN Nz ℓ g {o | ¬ (o.1 = true → ‖o.2‖ ≤ 2 * P.D ∧ P.τ1 - P.τ0 / 8 < ⟪g, o.2⟫)} = 0)
    (hDir : ∀ g : E, ⟪x0, g⟫ = 0 → ⟪w0, g⟫ = 0 → g ∈ Dir) (hOc : ∀ Nz ∈ noiseN3, ∀ g, O.ecostN Nz ℓ b g ≤ co)
    (hcb : cb ≠ ⊤) (t : ℕ) :
    PotLeN (slotM (m := m) (N := N) P O hτ) ℓ b
      (fPeelCostPot P Φ grad fs x0 w0 Kout pst δL cg cb co t)
      (fPeelCostPot P Φ grad fs x0 w0 Kout pst δL cg cb co t) := by
  unfold slotM callM
  refine PotLeN.condM' hℓ hb measurableSet_deadOrDone
    (potLeN_pure _ fun p => le_potOn fun _ => le_rfl)
    (PotLeN.condM' hℓ hb (measurableSet_small P hτ) (potLeN_pure _ fun p => le_potOn fun _ => le_potOn fun hdd =>
        fPeelCostPot_mono pPathOK_setDone rfl (fPeelPot_setDone_le hdd t))
      (PotLeN.condM' hℓ hb (measurableSet_cap P)
        (potLeN_pure _ fun p => le_potOn fun _ => le_potOn fun _ => le_potOn fun _ =>
          fPeelCostPot_mono pPathOK_setDead rfl (fPeelPot_setDead_le t))
        (PotLeN.bind hℓ hb (fun Nz hNz p => le_potOn fun hc' => le_potOn fun _ => le_potOn fun hdd => ?_)
          (potLeN_pure _ fun _ => le_rfl))))
  rw [Machine.ecostN_comap, Machine.olawN_comap]
  exact fPeelCostPot_callN hp O Nz (hO Nz hNz) (hOb Nz hNz) hDir (hOc Nz hNz) hcb hdd hc' t

/-- One stage under the class N3, as a potential of the bill. -/
lemma fCostPot_stageN (hm : P.K + 2 ≤ m) (St : Machine E E E)
    (hSt : ∀ Nz ∈ noiseN3, ∀ r : RunSt E m, RCore0 P Φ fs x0 w0 r → rk r < P.K →
      St.olawN Nz ℓ (center P r) {xb | ¬ SGood P grad Kout (center P r) (fspan (re r)) xb} ≤ pst)
    (hO : ∀ Nz ∈ noiseN3, ∀ g ∈ Dir, O.olawN Nz ℓ g {o | ¬ (o.1 = true → o.2 ∈ Kout)} ≤ δL)
    (hOb : ∀ Nz ∈ noiseN3, ∀ g,
      O.olawN Nz ℓ g {o | ¬ (o.1 = true → ‖o.2‖ ≤ 2 * P.D ∧ P.τ1 - P.τ0 / 8 < ⟪g, o.2⟫)} = 0)
    (hDir : ∀ g : E, ⟪x0, g⟫ = 0 → ⟪w0, g⟫ = 0 → g ∈ Dir)
    (hStg : ∀ Nz ∈ noiseN3, ∀ r : RunSt E m, RCore0 P Φ fs x0 w0 r → rk r < P.K →
      St.ecostN Nz ℓ b (center P r) ≤ cg)
    (hStb : ∀ Nz ∈ noiseN3, ∀ r : RunSt E m, ‖x0 - center P r‖ ≤ 53 * P.D → St.ecostN Nz ℓ b (center P r) ≤ cb)
    (hOc : ∀ Nz ∈ noiseN3, ∀ g, O.ecostN Nz ℓ b g ≤ co) (hcb : cb ≠ ⊤) (t : ℕ) :
    PotLeN (stageM (m := m) (N := N) P St O hτ) ℓ b
      (fCostPot P Φ fs x0 w0 pst δL cg cb co (t + 1)) (fCostPot P Φ fs x0 w0 pst δL cg cb co t) := by
  have hpeel : PotLeN (iterM (slotM (m := m) (N := N) P O hτ) N) ℓ b
      (fPeelCostPot P Φ grad fs x0 w0 Kout pst δL cg cb co t)
      (fPeelCostPot P Φ grad fs x0 w0 Kout pst δL cg cb co t) :=
    PotLeN.iterM hℓ hb (fPeelCostPot_slotN hp hℓ hb O hτ hO hOb hDir hOc hcb t) N
  unfold stageM liveStage
  refine PotLeN.condM' hℓ hb (measurableSet_skip P)
    (potLeN_pure _ fun r => le_potOn fun hr => fCostPot_skip_le hr t)
    (PotLeN.bind hℓ hb (fun Nz hNz r => le_potOn fun hr => ?_)
      (PotLeN.andThen hℓ hb (PotLeN.comap _ hpeel) (potLeN_pure _ fun p => fCostPot_finish hp hm t p)))
  rw [Machine.ecostN_comap, Machine.olawN_comap]
  exact fCostPot_stage_liveN hp St Nz (hSt Nz hNz) (hStg Nz hNz) (hStb Nz hNz) hcb hr t

end Path

/-- The expected bill of the run under every noise of the noise class of Lemma 2.1 of the paper, the hypotheses
on the stage and the oracle asked for every `N ∈ noiseN3`. -/
theorem runM_cost_freeN {P : OctParams} {Φ : E → ℝ} {grad : E → E} {fs : ℝ} {x0 w0 : E} {Kout : Set E}
    {pst δL cg cb co : ℝ≥0∞} {ℓ : E → ℝ} {b : E → ℝ≥0∞}
    (hp : FreeHyp P Φ grad fs x0) (hℓ : Measurable ℓ) (hb : Measurable b)
    (St : Machine E E E) (O : Machine E E (Bool × E)) (hτ : 0 < P.τ0) {Dir : Set E}
    (hSt : ∀ Nz ∈ noiseN3, ∀ r : RunSt E (P.K + 2), RCore0 P Φ fs x0 w0 r → rk r < P.K →
      St.olawN Nz ℓ (center P r) {xb | ¬ SGood P grad Kout (center P r) (fspan (re r)) xb} ≤ pst)
    (hO : ∀ Nz ∈ noiseN3, ∀ g ∈ Dir, O.olawN Nz ℓ g {o | ¬ (o.1 = true → o.2 ∈ Kout)} ≤ δL)
    (hOb : ∀ Nz ∈ noiseN3, ∀ g,
      O.olawN Nz ℓ g {o | ¬ (o.1 = true → ‖o.2‖ ≤ 2 * P.D ∧ P.τ1 - P.τ0 / 8 < ⟪g, o.2⟫)} = 0)
    (hDir : ∀ g : E, ⟪x0, g⟫ = 0 → ⟪w0, g⟫ = 0 → g ∈ Dir)
    (hStg : ∀ Nz ∈ noiseN3, ∀ r : RunSt E (P.K + 2), RCore0 P Φ fs x0 w0 r → rk r < P.K →
      St.ecostN Nz ℓ b (center P r) ≤ cg)
    (hStb : ∀ Nz ∈ noiseN3, ∀ r : RunSt E (P.K + 2), ‖x0 - center P r‖ ≤ 53 * P.D →
      St.ecostN Nz ℓ b (center P r) ≤ cb)
    (hOc : ∀ Nz ∈ noiseN3, ∀ g, O.ecostN Nz ℓ b g ≤ co) (hcb : cb ≠ ⊤) {Nz : NoiseSeq} (hNz : Nz ∈ noiseN3) :
    (runM P St O hτ).ecostN Nz ℓ b (initRun w0 x0) ≤
      P.K * cg + P.K * cb * min 1 (P.K * pst + P.Ntot * δL) + P.Ntot * co := by
  have hpot := PotLeN.iterM_idx hℓ hb
    (Ψ := fun t => fCostPot (m := P.K + 2) P Φ fs x0 w0 pst δL cg cb co t)
    (fun t => fCostPot_stageN (N := P.Ntot + 1) (grad := grad) (Kout := Kout) hp hℓ hb O hτ le_rfl St hSt hO hOb
      hDir hStg hStb hOc hcb t) P.K Nz hNz (initRun w0 x0)
  have hK0 : P.K ≤ rk (initRun (m := P.K + 2) w0 x0) + P.K := Nat.le_add_left _ _
  have hinit : fCostPot P Φ fs x0 w0 pst δL cg cb co P.K (initRun (m := P.K + 2) w0 x0) =
      P.K * cg + P.K * cb * min 1 (P.K * pst + P.Ntot * δL) + P.Ntot * co := by
    rw [fCostPot_of (pathOK_init hp.pos_R w0), fPot_of ⟨rgood0_init (by omega), hK0⟩]
    simp [budget, initRun, rcalls]
  calc (runM P St O hτ).ecostN Nz ℓ b (initRun w0 x0)
      ≤ (runM P St O hτ).ecostN Nz ℓ b (initRun w0 x0) +
          ∫⁻ r, fCostPot P Φ fs x0 w0 pst δL cg cb co 0 r ∂((runM P St O hτ).olawN Nz ℓ (initRun w0 x0)) :=
        le_self_add
    _ ≤ fCostPot P Φ fs x0 w0 pst δL cg cb co P.K (initRun w0 x0) := hpot
    _ = P.K * cg + P.K * cb * min 1 (P.K * pst + P.Ntot * δL) + P.Ntot * co := hinit

/-- The path bound of the run under every noise of the noise class of Lemma 2.1 of the paper. -/
theorem runM_pathBd_freeN {P : OctParams} {Φ : E → ℝ} {grad : E → E} {fs : ℝ} {x0 w0 : E} {Kout : Set E}
    {pst δL : ℝ≥0∞} {ℓ : E → ℝ} (hp : FreeHyp P Φ grad fs x0) (hℓ : Measurable ℓ)
    (St : Machine E E E) (O : Machine E E (Bool × E)) (hτ : 0 < P.τ0) {Dir : Set E}
    (hSt : ∀ Nz ∈ noiseN3, ∀ r : RunSt E (P.K + 2), RCore0 P Φ fs x0 w0 r → rk r < P.K →
      St.olawN Nz ℓ (center P r) {xb | ¬ SGood P grad Kout (center P r) (fspan (re r)) xb} ≤ pst)
    (hO : ∀ Nz ∈ noiseN3, ∀ g ∈ Dir, O.olawN Nz ℓ g {o | ¬ (o.1 = true → o.2 ∈ Kout)} ≤ δL)
    (hOb : ∀ Nz ∈ noiseN3, ∀ g,
      O.olawN Nz ℓ g {o | ¬ (o.1 = true → ‖o.2‖ ≤ 2 * P.D ∧ P.τ1 - P.τ0 / 8 < ⟪g, o.2⟫)} = 0)
    (hDir : ∀ g : E, ⟪x0, g⟫ = 0 → ⟪w0, g⟫ = 0 → g ∈ Dir) {Nz : NoiseSeq} (hNz : Nz ∈ noiseN3) :
    ∀ᵐ r ∂((runM P St O hτ).olawN Nz ℓ (initRun w0 x0)), rk r ≤ P.K ∧ rcalls r ≤ P.Ntot ∧
      (rdead r = false → ‖rx r - x0‖ ≤ rk r * (3 * √2 * P.R)) := by
  have hb : Measurable fun _ : E => (0 : ℝ≥0∞) := measurable_const
  have hpot := PotLeN.iterM_idx hℓ hb
    (Ψ := fun t => fCostPot (m := P.K + 2) P Φ fs x0 w0 pst δL 0 0 0 t)
    (fun t => fCostPot_stageN (N := P.Ntot + 1) (grad := grad) (Kout := Kout) hp hℓ hb O hτ le_rfl St hSt hO hOb
      hDir (fun _ _ _ _ _ => (rp_ecostN_zero _ _ _).le) (fun _ _ _ _ => (rp_ecostN_zero _ _ _).le)
      (fun _ _ _ => (rp_ecostN_zero _ _ _).le) ENNReal.zero_ne_top t) P.K Nz hNz (initRun w0 x0)
  have hinit : fCostPot P Φ fs x0 w0 pst δL 0 0 0 P.K (initRun (m := P.K + 2) w0 x0) = 0 := by
    rw [fCostPot_of (pathOK_init hp.pos_R w0)]
    simp
  rw [hinit, rp_ecostN_zero, zero_add] at hpot
  set Q := {r : RunSt E (P.K + 2) | rk r ≤ P.K ∧ rcalls r ≤ P.Ntot ∧
      (rdead r = false → ‖rx r - x0‖ ≤ rk r * (3 * √2 * P.R))} with hQdef
  have hQ : MeasurableSet Q := measurableSet_pathBd (P := P) x0
  have hle : ∀ r, Qᶜ.indicator (fun _ => (⊤ : ℝ≥0∞)) r ≤ fCostPot P Φ fs x0 w0 pst δL 0 0 0 0 r := by
    intro r
    by_cases hr : r ∈ Qᶜ
    · have hn : ¬ PathOK P x0 r := fun hP => hr ⟨hP.1, hP.2.1, fun hd => (hP.2.2 hd).2.1⟩
      rw [Set.indicator_of_mem hr, fCostPot_of_not hn]
    · rw [Set.indicator_of_notMem hr]
      exact zero_le
  have h0 := (lintegral_mono hle).trans hpot
  rw [lintegral_indicator_const hQ.compl, nonpos_iff_eq_zero, mul_eq_zero] at h0
  rw [ae_iff]
  rcases h0 with h | h
  · exact absurd h ENNReal.top_ne_zero
  · exact h

end BcoDim.Oct30.Count
