/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.RunProb

@[expose] public section

/-!
# The expected bill of the run of Theorem 6.2 of the paper

Item 5 of Theorem 6.2 of the paper, the bill, through the machine of RunM.lean.

* `PathOK`, `PPathOK`: what holds on every path, good or not: at most `K` stages and `N_tot` calls, and while alive
  the momentum identity, `|x_k - x_0| ≤ k · 3√2 R` and `|x_k - x_{k-1}| ≤ 3√2 R` (the abort of the step); inside a
  peel, the centre of its stage. `dist_center_le`: on such a path the centre of a stage is within `55 D` of `u`.
* The potential of the bill with `t` stages left, on a path state: `t c_g + t c_b ρ_t + (N_tot - c) c_o`, where `ρ_t`
  is the potential of the failures (`runPot` of RunProb.lean), `c_g` bounds the bill of a stage at a good state,
  `c_b` the bill of a stage whose centre is within `55 D` of `u`, `c_o` the bill of a call of the oracle; `⊤` off the
  path states. A stage at a good state pays `c_g`; one at a state that is not good pays `c_b`, and the potential
  of the failures is then `1`; a call pays `c_o`.

The expected bill of the run is at most `K c_g + K c_b min(1, K p_st + N_tot δ_L) + N_tot c_o`.

`runM_costN`: the same bound under every noise sequence of the class N3, when the stage and the oracle meet their
bounds under every noise sequence of the class (`peelCostPot_slotN`, `runCostPot_stageN` through `PotLeN`); the
bounds of one transition are stated under one noise sequence (`peelCostPot_callN`, `runCostPot_stage_liveN`), and
their Gaussian cases keep the former names.
-/

open MeasureTheory RealInnerProductSpace Submodule
open scoped ENNReal

namespace BcoDim.Oct30.Count

open BcoDim.Oct30

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {m N : ℕ}

attribute [local instance] inhabE

section Defs

variable (P : OctParams) (x0 : E)

/-- What holds on every path of the run. -/
def PathOK (r : RunSt E m) : Prop :=
  rk r ≤ P.K ∧ rcalls r ≤ P.Ntot ∧ (rdead r = false →
    P.γa • (rz r - rx r) = (wa P.γa (rk r) - P.γa) • (rx r - rxm r) ∧
      ‖rx r - x0‖ ≤ rk r * (3 * √2 * P.R) ∧ ‖rx r - rxm r‖ ≤ 3 * √2 * P.R)

/-- What holds on every path inside a peel. -/
def PPathOK (p : PeelSt E m N) : Prop :=
  PathOK P x0 (pr p) ∧ (rdead (pr p) = false → rk (pr p) < P.K ∧ py p = center P (pr p))

end Defs

section Paths

variable {P : OctParams} {x0 : E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma pathOK_init (hR : 0 < P.R) (w0 : E) : PathOK P x0 (initRun (m := m) w0 x0) := by
  refine ⟨Nat.zero_le _, Nat.zero_le _, fun _ => ?_⟩
  show P.γa • (x0 - x0) = (wa P.γa 0 - P.γa) • (x0 - x0) ∧ ‖x0 - x0‖ ≤ ((0 : ℕ) : ℝ) * (3 * √2 * P.R) ∧
    ‖x0 - x0‖ ≤ 3 * √2 * P.R
  simp only [sub_self, smul_zero, norm_zero, CharP.cast_eq_zero, zero_mul, le_refl, true_and]
  positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma pPathOK_peelInit {r : RunSt E m} (h : PathOK P x0 r) (hr : ¬ (rdead r = true ∨ P.K ≤ rk r)) (xb : E) :
    PPathOK P x0 (peelInit (N := N) P (r, xb)) := by
  have hal : rdead r = false := by simpa using (not_or.mp hr).1
  have hk : rk r < P.K := Nat.lt_of_not_le (not_or.mp hr).2
  exact ⟨⟨h.1, h.2.1, fun _ => h.2.2 hal⟩, fun _ => ⟨hk, rfl⟩⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma pPathOK_setDone {p : PeelSt E m N} (h : PPathOK P x0 p) : PPathOK P x0 (setDone p) := ⟨h.1, h.2⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma pPathOK_setDead {p : PeelSt E m N} (h : PPathOK P x0 p) : PPathOK P x0 (setDead p) := by
  have hd : rdead (pr (setDead p)) = true := rfl
  exact ⟨⟨h.1.1, h.1.2.1, fun h' => by rw [hd] at h'; exact absurd h' (by decide)⟩,
    fun h' => by rw [hd] at h'; exact absurd h' (by decide)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma pPathOK_callUpd {p : PeelSt E m N} (h : PPathOK P x0 p) (hc : rcalls (pr p) < P.Ntot) (o : Bool × E) :
    PPathOK P x0 (callUpd (p, o)) := by
  obtain ⟨b, x⟩ := o
  cases b
  · exact ⟨⟨h.1.1, hc, h.1.2.2⟩, h.2⟩
  · exact ⟨⟨h.1.1, hc, h.1.2.2⟩, h.2⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- The step: a dead peel passes on, a long step aborts, and otherwise the step is at most `3√2 R`. -/
lemma pathOK_finish (hγ : 0 < P.γa) {p : PeelSt E m N} (h : PPathOK P x0 p) : PathOK P x0 (finish P p) := by
  unfold finish
  split_ifs with hd habort
  · exact h.1
  · refine ⟨h.1.1, h.1.2.1, fun h' => ?_⟩
    have hd' : rdead ((p.1.1, (rk (pr p), rcalls (pr p), true)) : RunSt E m) = true := rfl
    rw [hd'] at h'; exact absurd h' (by decide)
  · have hal : rdead (pr p) = false := by simpa using hd
    obtain ⟨hk, hy⟩ := h.2 hal
    obtain ⟨hmom, hx0, hxm⟩ := h.1.2.2 hal
    have hstep : ‖rx (stepNext P p) - rx (pr p)‖ ≤ 3 * √2 * P.R := not_lt.mp habort
    refine ⟨Nat.succ_le_of_lt hk, h.1.2.1, fun _ => ⟨?_, ?_, hstep⟩⟩
    · show P.γa • (rz (pr p) - wa P.γa (rk (pr p) + 1) • stepG P p - (py p - P.γa • stepG P p)) =
        (wa P.γa (rk (pr p) + 1) - P.γa) • (py p - P.γa • stepG P p - rx (pr p))
      have hyeq : wA P.γa (rk (pr p) + 1) • py p =
          wA P.γa (rk (pr p)) • rx (pr p) + wa P.γa (rk (pr p) + 1) • rz (pr p) := by
        rw [hy]; exact center_eq hγ (pr p)
      exact momentum (wa_succ_pos hγ _).ne' (wA_succ _) (wa_sq hγ _) hyeq
    · show ‖rx (stepNext P p) - x0‖ ≤ ((rk (pr p) + 1 : ℕ) : ℝ) * (3 * √2 * P.R)
      calc ‖rx (stepNext P p) - x0‖ = ‖(rx (stepNext P p) - rx (pr p)) + (rx (pr p) - x0)‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ ‖rx (stepNext P p) - rx (pr p)‖ + ‖rx (pr p) - x0‖ := norm_add_le _ _
        _ ≤ 3 * √2 * P.R + rk (pr p) * (3 * √2 * P.R) := add_le_add hstep hx0
        _ = ((rk (pr p) + 1 : ℕ) : ℝ) * (3 * √2 * P.R) := by push_cast; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Item 5: on every path, the centre of a live stage is within `55 D` of the comparator. -/
lemma dist_center_le {Φ : E → ℝ} {grad : E → E} {fs : ℝ} {u : E}
    (hp : PathHyp Φ grad fs P.γa P.G P.D P.R 0.001 0.0085 P.K x0 u) {r : RunSt E m} (h : PathOK P x0 r)
    (hal : rdead r = false) (hk : rk r < P.K) : ‖u - center P r‖ ≤ 55 * P.D := by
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
  calc ‖u - center P r‖ = ‖(u - x0) + (x0 - rx r) - (center P r - rx r)‖ := by congr 1; abel
    _ ≤ ‖u - x0‖ + ‖x0 - rx r‖ + ‖center P r - rx r‖ := by
        exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (1 + √2) * P.D + rk r * (3 * √2 * P.R) + 3 * √2 * P.R := by
        rw [norm_sub_rev u x0, norm_sub_rev x0 (rx r)]
        exact add_le_add (add_le_add hp.start_dist hx0) hcx
    _ = (1 + √2) * P.D + ((rk r : ℝ) + 1) * (3 * √2 * P.R) := by ring
    _ ≤ 55 * P.D := by nlinarith

end Paths

section Pots

variable (P : OctParams) (Φ : E → ℝ) (grad : E → E) (fs : ℝ) (x0 u w0 : E) (Kout : Set E) (pst δL : ℝ≥0∞)
  (cg cb co : ℝ≥0∞)

open Classical in
/-- The potential of the bill, with `t` stages left. -/
noncomputable def runCostPot (t : ℕ) (r : RunSt E m) : ℝ≥0∞ :=
  if PathOK P x0 r then
    t * cg + t * cb * runPot P Φ fs x0 u w0 pst δL t r + ((P.Ntot - rcalls r : ℕ) : ℝ≥0∞) * co
  else ⊤

open Classical in
/-- The potential of the bill inside a peel, with `t` stages left after the stage and `s` slots left. -/
noncomputable def peelCostPot (t s : ℕ) (p : PeelSt E m N) : ℝ≥0∞ :=
  if PPathOK P x0 p then
    t * cg + t * cb * peelPot P Φ grad fs x0 u w0 Kout pst δL t s p + ((P.Ntot - rcalls (pr p) : ℕ) : ℝ≥0∞) * co
  else ⊤

end Pots

section Path

variable {P : OctParams} {Φ : E → ℝ} {grad : E → E} {fs : ℝ} {x0 u w0 : E} {Kout : Set E} {pst δL : ℝ≥0∞}
  {cg cb co : ℝ≥0∞} {ℓ : E → ℝ} {b : E → ℝ≥0∞}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma runCostPot_of {t : ℕ} {r : RunSt E m} (h : PathOK P x0 r) :
    runCostPot P Φ fs x0 u w0 pst δL cg cb co t r =
      t * cg + t * cb * runPot P Φ fs x0 u w0 pst δL t r + ((P.Ntot - rcalls r : ℕ) : ℝ≥0∞) * co := by
  unfold runCostPot; rw [ite_eq_left h]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma runCostPot_of_not {t : ℕ} {r : RunSt E m} (h : ¬ PathOK P x0 r) :
    runCostPot P Φ fs x0 u w0 pst δL cg cb co t r = ⊤ := by
  unfold runCostPot; rw [ite_eq_right h]

omit [MeasurableSpace E] [BorelSpace E] in
lemma peelCostPot_of {t s : ℕ} {p : PeelSt E m N} (h : PPathOK P x0 p) :
    peelCostPot P Φ grad fs x0 u w0 Kout pst δL cg cb co t s p =
      t * cg + t * cb * peelPot P Φ grad fs x0 u w0 Kout pst δL t s p +
        ((P.Ntot - rcalls (pr p) : ℕ) : ℝ≥0∞) * co := by
  unfold peelCostPot; rw [ite_eq_left h]

omit [MeasurableSpace E] [BorelSpace E] in
lemma peelCostPot_of_not {t s : ℕ} {p : PeelSt E m N} (h : ¬ PPathOK P x0 p) :
    peelCostPot P Φ grad fs x0 u w0 Kout pst δL cg cb co t s p = ⊤ := by
  unfold peelCostPot; rw [ite_eq_right h]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A transition of the peel that costs nothing and keeps the calls. -/
lemma peelCostPot_mono {p q : PeelSt E m N} {t s s' : ℕ} (hpq : PPathOK P x0 p → PPathOK P x0 q)
    (hc : rcalls (pr q) = rcalls (pr p))
    (hpot : peelPot P Φ grad fs x0 u w0 Kout pst δL t s' q ≤ peelPot P Φ grad fs x0 u w0 Kout pst δL t s p) :
    peelCostPot P Φ grad fs x0 u w0 Kout pst δL cg cb co t s' q ≤
      peelCostPot P Φ grad fs x0 u w0 Kout pst δL cg cb co t s p := by
  by_cases h : PPathOK P x0 p
  · rw [peelCostPot_of (hpq h), peelCostPot_of h, hc]
    gcongr
  · rw [peelCostPot_of_not h]; exact le_top

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A skipped stage. -/
lemma runCostPot_skip_le {r : RunSt E m} (hr : rdead r = true ∨ P.K ≤ rk r) (t : ℕ) :
    runCostPot P Φ fs x0 u w0 pst δL cg cb co t r ≤ runCostPot P Φ fs x0 u w0 pst δL cg cb co (t + 1) r := by
  by_cases h : PathOK P x0 r
  · rw [runCostPot_of h, runCostPot_of h]
    have ht : (t : ℝ≥0∞) ≤ ((t + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.le_succ t
    gcongr
    exact runPot_skip_le hr t
  · rw [runCostPot_of_not (t := t + 1) h]; exact le_top

variable (hp : PathHyp Φ grad fs P.γa P.G P.D P.R 0.001 0.0085 P.K x0 u)
include hp

omit [MeasurableSpace E] [BorelSpace E] in
/-- The step after the peel. -/
lemma runCostPot_finish (hm : P.K + 2 ≤ m) (hNt : P.Ntot ≤ N) (t : ℕ) (p : PeelSt E m N) :
    runCostPot P Φ fs x0 u w0 pst δL cg cb co t (finish P p) ≤
      peelCostPot P Φ grad fs x0 u w0 Kout pst δL cg cb co t 0 p := by
  by_cases h : PPathOK P x0 p
  · rw [runCostPot_of (pathOK_finish hp.pos_γa h), peelCostPot_of h, rcalls_finish]
    gcongr
    exact runPot_finish hp hm hNt t p
  · rw [peelCostPot_of_not h]; exact le_top

omit [BorelSpace E] in
/-- A call of the oracle pays `c_o`. -/
lemma peelCostPot_callN (O : Machine E E (Bool × E)) {Dir : Set E} (Nz : NoiseSeq) (hNt : P.Ntot ≤ N)
    (hO : ∀ g ∈ Dir, O.olawN Nz ℓ g {o | ¬ OracleGood P u Kout g o} ≤ δL)
    (hOb : ∀ g, O.olawN Nz ℓ g {o | ¬ (o.1 = true → ‖o.2‖ ≤ 2 * P.D ∧ P.τ1 - P.τ0 / 8 < ⟪g, o.2⟫)} = 0)
    (hDir : ∀ g : E, ⟪x0, g⟫ = 0 → ⟪w0, g⟫ = 0 → g ∈ Dir) (hOc : ∀ g, O.ecostN Nz ℓ b g ≤ co) (hcb : cb ≠ ⊤)
    {p : PeelSt E m N} (hdd : ¬ (rdead (pr p) = true ∨ pdone p = true)) (hcap : ¬ P.Ntot ≤ rcalls (pr p))
    (t s : ℕ) :
    O.ecostN Nz ℓ b (peelPoint P p) +
        ∫⁻ o, peelCostPot P Φ grad fs x0 u w0 Kout pst δL cg cb co t s (callUpd (p, o))
          ∂(O.olawN Nz ℓ (peelPoint P p)) ≤
      peelCostPot P Φ grad fs x0 u w0 Kout pst δL cg cb co t (s + 1) p := by
  by_cases h : PPathOK P x0 p
  · have hc : rcalls (pr p) < P.Ntot := Nat.lt_of_not_le hcap
    set C : ℝ≥0∞ := t * cg + ((P.Ntot - (rcalls (pr p) + 1) : ℕ) : ℝ≥0∞) * co with hC
    have hpt : ∀ o, peelCostPot P Φ grad fs x0 u w0 Kout pst δL cg cb co t s (callUpd (p, o)) =
        C + (t * cb) * peelPot P Φ grad fs x0 u w0 Kout pst δL t s (callUpd (p, o)) := by
      intro o
      rw [peelCostPot_of (pPathOK_callUpd h hc o), rcalls_callUpd, hC]
      ring
    have htcb : (t : ℝ≥0∞) * cb ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top t) hcb
    have hint : ∫⁻ o, peelCostPot P Φ grad fs x0 u w0 Kout pst δL cg cb co t s (callUpd (p, o))
          ∂(O.olawN Nz ℓ (peelPoint P p)) ≤
        C + (t * cb) * peelPot P Φ grad fs x0 u w0 Kout pst δL t (s + 1) p := by
      simp_rw [hpt]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul' _ _ htcb]
      gcongr
      exact lintegral_peelPot_callN hp O Nz hNt hO hOb hDir hdd t s
    have e : P.Ntot - rcalls (pr p) = (P.Ntot - (rcalls (pr p) + 1)) + 1 := by omega
    calc O.ecostN Nz ℓ b (peelPoint P p) + ∫⁻ o, peelCostPot P Φ grad fs x0 u w0 Kout pst δL cg cb co t s
            (callUpd (p, o)) ∂(O.olawN Nz ℓ (peelPoint P p))
        ≤ co + (C + (t * cb) * peelPot P Φ grad fs x0 u w0 Kout pst δL t (s + 1) p) := add_le_add (hOc _) hint
      _ = peelCostPot P Φ grad fs x0 u w0 Kout pst δL cg cb co t (s + 1) p := by
          rw [peelCostPot_of h, e, hC]; push_cast; ring
  · rw [peelCostPot_of_not h]; exact le_top

omit [BorelSpace E] in
/-- A live stage pays `c_g` at a good state and `c_b` otherwise. -/
lemma runCostPot_stage_liveN (hu : u ∈ Kout) (St : Machine E E E) (Nz : NoiseSeq)
    (hSt : ∀ r : RunSt E m, RGood P Φ fs x0 u w0 r → rk r < P.K →
      St.olawN Nz ℓ (center P r) {xb | ¬ SGood P grad Kout (center P r) (fspan (re r)) xb} ≤ pst)
    (hStg : ∀ r : RunSt E m, RGood P Φ fs x0 u w0 r → rk r < P.K → St.ecostN Nz ℓ b (center P r) ≤ cg)
    (hStb : ∀ r : RunSt E m, ‖u - center P r‖ ≤ 55 * P.D → St.ecostN Nz ℓ b (center P r) ≤ cb) (hcb : cb ≠ ⊤)
    {r : RunSt E m} (hr : ¬ (rdead r = true ∨ P.K ≤ rk r)) (t : ℕ) :
    St.ecostN Nz ℓ b (center P r) + ∫⁻ xb, peelCostPot P Φ grad fs x0 u w0 Kout pst δL cg cb co t N
        (peelInit (N := N) P (r, xb)) ∂(St.olawN Nz ℓ (center P r)) ≤
      runCostPot P Φ fs x0 u w0 pst δL cg cb co (t + 1) r := by
  by_cases h : PathOK P x0 r
  · have hal : rdead r = false := by simpa using (not_or.mp hr).1
    have hk : rk r < P.K := Nat.lt_of_not_le (not_or.mp hr).2
    set C : ℝ≥0∞ := t * cg + ((P.Ntot - rcalls r : ℕ) : ℝ≥0∞) * co with hC
    set ρ := runPot P Φ fs x0 u w0 pst δL (t + 1) r with hρ
    have hpt : ∀ xb, peelCostPot P Φ grad fs x0 u w0 Kout pst δL cg cb co t N (peelInit (N := N) P (r, xb)) =
        C + (t * cb) * peelPot P Φ grad fs x0 u w0 Kout pst δL t N (peelInit (N := N) P (r, xb)) := by
      intro xb
      rw [peelCostPot_of (pPathOK_peelInit h hr xb), rcalls_peelInit, hC]
      ring
    have htcb : (t : ℝ≥0∞) * cb ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top t) hcb
    have hint : ∫⁻ xb, peelCostPot P Φ grad fs x0 u w0 Kout pst δL cg cb co t N (peelInit (N := N) P (r, xb))
          ∂(St.olawN Nz ℓ (center P r)) ≤ C + (t * cb) * ρ := by
      simp_rw [hpt]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul' _ _ htcb]
      gcongr
      exact lintegral_runPot_stageN hp hu St Nz hSt hr t
    have hcost : St.ecostN Nz ℓ b (center P r) ≤ cg + cb * ρ := by
      by_cases hg : RGoodT P Φ fs x0 u w0 (t + 1) r
      · exact (hStg r hg.1 hk).trans le_self_add
      · rw [hρ, runPot_of_not hg, mul_one]
        exact (hStb r (dist_center_le hp h hal hk)).trans le_add_self
    calc St.ecostN Nz ℓ b (center P r) + ∫⁻ xb, peelCostPot P Φ grad fs x0 u w0 Kout pst δL cg cb co t N
            (peelInit (N := N) P (r, xb)) ∂(St.olawN Nz ℓ (center P r))
        ≤ (cg + cb * ρ) + (C + (t * cb) * ρ) := add_le_add hcost hint
      _ = runCostPot P Φ fs x0 u w0 pst δL cg cb co (t + 1) r := by
          rw [runCostPot_of h, hC]; push_cast; ring
  · rw [runCostPot_of_not h]; exact le_top

variable (hℓ : Measurable ℓ) (hb : Measurable b) (O : Machine E E (Bool × E)) (hτ : 0 < P.τ0) {Dir : Set E}
include hℓ hb

/-- One slot of the peel under the class N3, as a potential of the bill. -/
lemma peelCostPot_slotN (hNt : P.Ntot ≤ N)
    (hO : ∀ Nz ∈ noiseN3, ∀ g ∈ Dir, O.olawN Nz ℓ g {o | ¬ OracleGood P u Kout g o} ≤ δL)
    (hOb : ∀ Nz ∈ noiseN3, ∀ g,
      O.olawN Nz ℓ g {o | ¬ (o.1 = true → ‖o.2‖ ≤ 2 * P.D ∧ P.τ1 - P.τ0 / 8 < ⟪g, o.2⟫)} = 0)
    (hDir : ∀ g : E, ⟪x0, g⟫ = 0 → ⟪w0, g⟫ = 0 → g ∈ Dir) (hOc : ∀ Nz ∈ noiseN3, ∀ g, O.ecostN Nz ℓ b g ≤ co)
    (hcb : cb ≠ ⊤) (t s : ℕ) :
    PotLeN (slotM (m := m) (N := N) P O hτ) ℓ b
      (peelCostPot P Φ grad fs x0 u w0 Kout pst δL cg cb co t (s + 1))
      (peelCostPot P Φ grad fs x0 u w0 Kout pst δL cg cb co t s) := by
  unfold slotM callM
  refine PotLeN.condM' hℓ hb measurableSet_deadOrDone
    (potLeN_pure _ fun p => le_potOn fun hp' => peelCostPot_mono (fun h => h) rfl (peelPot_id_le hp' t s))
    (PotLeN.condM' hℓ hb (measurableSet_small P hτ) (potLeN_pure _ fun p => le_potOn fun hs' => le_potOn fun hdd =>
        peelCostPot_mono pPathOK_setDone rfl (peelPot_setDone_le hp hdd hs' t s))
      (PotLeN.condM' hℓ hb (measurableSet_cap P)
        (potLeN_pure _ fun p => le_potOn fun hc' => le_potOn fun _ => le_potOn fun hdd =>
          peelCostPot_mono pPathOK_setDead rfl (peelPot_setDead_le hp hdd hc' t s))
        (PotLeN.bind hℓ hb (fun Nz hNz p => le_potOn fun hc' => le_potOn fun _ => le_potOn fun hdd => ?_)
          (potLeN_pure _ fun _ => le_rfl))))
  rw [Machine.ecostN_comap, Machine.olawN_comap]
  exact peelCostPot_callN hp O Nz hNt (hO Nz hNz) (hOb Nz hNz) hDir (hOc Nz hNz) hcb hdd hc' t s

/-- One stage under the class N3, as a potential of the bill. -/
lemma runCostPot_stageN (hm : P.K + 2 ≤ m) (hNt : P.Ntot ≤ N) (hu : u ∈ Kout) (St : Machine E E E)
    (hSt : ∀ Nz ∈ noiseN3, ∀ r : RunSt E m, RGood P Φ fs x0 u w0 r → rk r < P.K →
      St.olawN Nz ℓ (center P r) {xb | ¬ SGood P grad Kout (center P r) (fspan (re r)) xb} ≤ pst)
    (hO : ∀ Nz ∈ noiseN3, ∀ g ∈ Dir, O.olawN Nz ℓ g {o | ¬ OracleGood P u Kout g o} ≤ δL)
    (hOb : ∀ Nz ∈ noiseN3, ∀ g,
      O.olawN Nz ℓ g {o | ¬ (o.1 = true → ‖o.2‖ ≤ 2 * P.D ∧ P.τ1 - P.τ0 / 8 < ⟪g, o.2⟫)} = 0)
    (hDir : ∀ g : E, ⟪x0, g⟫ = 0 → ⟪w0, g⟫ = 0 → g ∈ Dir)
    (hStg : ∀ Nz ∈ noiseN3, ∀ r : RunSt E m, RGood P Φ fs x0 u w0 r → rk r < P.K →
      St.ecostN Nz ℓ b (center P r) ≤ cg)
    (hStb : ∀ Nz ∈ noiseN3, ∀ r : RunSt E m, ‖u - center P r‖ ≤ 55 * P.D → St.ecostN Nz ℓ b (center P r) ≤ cb)
    (hOc : ∀ Nz ∈ noiseN3, ∀ g, O.ecostN Nz ℓ b g ≤ co) (hcb : cb ≠ ⊤) (t : ℕ) :
    PotLeN (stageM (m := m) (N := N) P St O hτ) ℓ b
      (runCostPot P Φ fs x0 u w0 pst δL cg cb co (t + 1)) (runCostPot P Φ fs x0 u w0 pst δL cg cb co t) := by
  have hpeel : PotLeN (iterM (slotM (m := m) (N := N) P O hτ) N) ℓ b
      (peelCostPot P Φ grad fs x0 u w0 Kout pst δL cg cb co t N)
      (peelCostPot P Φ grad fs x0 u w0 Kout pst δL cg cb co t 0) :=
    PotLeN.iterM_idx hℓ hb (Ψ := fun s => peelCostPot P Φ grad fs x0 u w0 Kout pst δL cg cb co t s)
      (fun s => peelCostPot_slotN hp hℓ hb O hτ hNt hO hOb hDir hOc hcb t s) N
  unfold stageM liveStage
  refine PotLeN.condM' hℓ hb (measurableSet_skip P)
    (potLeN_pure _ fun r => le_potOn fun hr => runCostPot_skip_le hr t)
    (PotLeN.bind hℓ hb (fun Nz hNz r => le_potOn fun hr => ?_)
      (PotLeN.andThen hℓ hb (PotLeN.comap _ hpeel) (potLeN_pure _ fun p => runCostPot_finish hp hm hNt t p)))
  rw [Machine.ecostN_comap, Machine.olawN_comap]
  exact runCostPot_stage_liveN hp hu St Nz (hSt Nz hNz) (hStg Nz hNz) (hStb Nz hNz) hcb hr t

end Path

/-- Theorem 6.2 of the paper, the bill, under the class N3: for every noise sequence of the class, the expected
bill of the run is at most `K c_g + K c_b min(1, K p_st + N_tot δ_L) + N_tot c_o`, when the stage and the oracle
meet their bounds under every noise sequence of the class. -/
theorem runM_costN {P : OctParams} {Φ : E → ℝ} {grad : E → E} {fs : ℝ} {x0 u w0 : E} {Kout : Set E}
    {pst δL cg cb co : ℝ≥0∞} {ℓ : E → ℝ} {b : E → ℝ≥0∞}
    (hp : PathHyp Φ grad fs P.γa P.G P.D P.R 0.001 0.0085 P.K x0 u) (hℓ : Measurable ℓ) (hb : Measurable b)
    (St : Machine E E E) (O : Machine E E (Bool × E)) (hτ : 0 < P.τ0) {Dir : Set E} (hu : u ∈ Kout)
    (hSt : ∀ Nz ∈ noiseN3, ∀ r : RunSt E (P.K + 2), RGood P Φ fs x0 u w0 r → rk r < P.K →
      St.olawN Nz ℓ (center P r) {xb | ¬ SGood P grad Kout (center P r) (fspan (re r)) xb} ≤ pst)
    (hO : ∀ Nz ∈ noiseN3, ∀ g ∈ Dir, O.olawN Nz ℓ g {o | ¬ OracleGood P u Kout g o} ≤ δL)
    (hOb : ∀ Nz ∈ noiseN3, ∀ g,
      O.olawN Nz ℓ g {o | ¬ (o.1 = true → ‖o.2‖ ≤ 2 * P.D ∧ P.τ1 - P.τ0 / 8 < ⟪g, o.2⟫)} = 0)
    (hDir : ∀ g : E, ⟪x0, g⟫ = 0 → ⟪w0, g⟫ = 0 → g ∈ Dir)
    (hStg : ∀ Nz ∈ noiseN3, ∀ r : RunSt E (P.K + 2), RGood P Φ fs x0 u w0 r → rk r < P.K →
      St.ecostN Nz ℓ b (center P r) ≤ cg)
    (hStb : ∀ Nz ∈ noiseN3, ∀ r : RunSt E (P.K + 2), ‖u - center P r‖ ≤ 55 * P.D →
      St.ecostN Nz ℓ b (center P r) ≤ cb)
    (hOc : ∀ Nz ∈ noiseN3, ∀ g, O.ecostN Nz ℓ b g ≤ co) (hcb : cb ≠ ⊤) {Nz : NoiseSeq} (hNz : Nz ∈ noiseN3) :
    (runM P St O hτ).ecostN Nz ℓ b (initRun w0 x0) ≤
      P.K * cg + P.K * cb * min 1 (P.K * pst + P.Ntot * δL) + P.Ntot * co := by
  have hpot := PotLeN.iterM_idx hℓ hb
    (Ψ := fun t => runCostPot (m := P.K + 2) P Φ fs x0 u w0 pst δL cg cb co t)
    (fun t => runCostPot_stageN (grad := grad) (Kout := Kout) hp hℓ hb O hτ le_rfl (Nat.le_succ _) hu St hSt hO
      hOb hDir hStg hStb hOc hcb t) P.K Nz hNz (initRun w0 x0)
  have hK0 : P.K ≤ rk (initRun (m := P.K + 2) w0 x0) + P.K := Nat.le_add_left _ _
  have hinit : runCostPot P Φ fs x0 u w0 pst δL cg cb co P.K (initRun (m := P.K + 2) w0 x0) =
      P.K * cg + P.K * cb * min 1 (P.K * pst + P.Ntot * δL) + P.Ntot * co := by
    rw [runCostPot_of (pathOK_init hp.pos_R w0), runPot_of ⟨rgood_init hp (by omega), hK0⟩]
    simp [budget, initRun, rcalls]
  calc (runM P St O hτ).ecostN Nz ℓ b (initRun w0 x0)
      ≤ (runM P St O hτ).ecostN Nz ℓ b (initRun w0 x0) +
          ∫⁻ r, runCostPot P Φ fs x0 u w0 pst δL cg cb co 0 r ∂((runM P St O hτ).olawN Nz ℓ (initRun w0 x0)) :=
        le_self_add
    _ ≤ runCostPot P Φ fs x0 u w0 pst δL cg cb co P.K (initRun w0 x0) := hpot
    _ = P.K * cg + P.K * cb * min 1 (P.K * pst + P.Ntot * δL) + P.Ntot * co := hinit

end BcoDim.Oct30.Count
