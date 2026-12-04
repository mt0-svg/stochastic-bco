/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.RunDefs
public import BcoDim.Count.Bill.Stage

/-!
# The run's output within `K R₀ E_max^{1/2}` of the start

On every path the run moves its iterate by at most `R₀ E_max^{1/2}` a stage (a longer step aborts, `stepUpd`), runs at
most `K` stages (`stageM` skips after stage `K`), and outputs `x₀` after an abort (`outOf`). So under every noise
sequence its output lies within `K R₀ E_max^{1/2}` of `x₀` almost surely (`runM_out_near`). The proof is a potential of
bill `0` through the machine, `0` on the states that meet the invariant and `⊤` elsewhere: `OutInv` at a stage's
start and end, `OutInv1` after the tilt, `OutInv2` after the stage's call.
-/

public section

open MeasureTheory
open scoped ENNReal
open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Count.Run

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] (C : CountParams)

attribute [local instance] inhab

/-- At a stage's start or end: `x₀` kept, at most `K` stages done, and, unless aborted, the iterate within
`k R₀ E_max^{1/2}` of `x₀`. -/
def OutInv (x0 : E) (s : RS E) : Prop :=
  sx0 s = x0 ∧ sk s ≤ C.K ∧ (sdead s = false → ‖sx s - x0‖ ≤ sk s * (C.R0 * √C.Emax))

/-- After the tilt of a live stage: `x₀` kept, a stage left, not aborted, the iterate within `k R₀ E_max^{1/2}`. -/
def OutInv1 (x0 : E) (t : RS E) : Prop :=
  sx0 t = x0 ∧ sk t < C.K ∧ sdead t = false ∧ ‖sx t - x0‖ ≤ sk t * (C.R0 * √C.Emax)

/-- After the stage's call: as `OutInv1`, the abort allowed. -/
def OutInv2 (x0 : E) (t : RS E) : Prop :=
  sx0 t = x0 ∧ sk t < C.K ∧ (sdead t = false → ‖sx t - x0‖ ≤ sk t * (C.R0 * √C.Emax))

/-- The potential of an invariant: `0` on it, `⊤` off it. -/
noncomputable def potOf (P : RS E → Prop) (s : RS E) : ℝ≥0∞ := by
  classical
  exact if P s then 0 else ⊤

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma potOf_of {P : RS E → Prop} {s : RS E} (h : P s) : potOf P s = 0 := by
  unfold potOf
  simp [h]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma potOf_of_not {P : RS E → Prop} {s : RS E} (h : ¬ P s) : potOf P s = ⊤ := by
  unfold potOf
  simp [h]

/-- The mean of any function under a Dirac mass is at most its value there. -/
private lemma lintegral_dirac_le' {α : Type} [MeasurableSpace α] (f : α → ℝ≥0∞) (a : α) :
    ∫⁻ x, f x ∂(Measure.dirac a) ≤ f a := by
  obtain ⟨g, hg, hgle, hgeq⟩ := exists_measurable_le_lintegral_eq (Measure.dirac a) f
  rw [hgeq, lintegral_dirac' a hg]
  exact hgle a

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma ecostN_zero {ι α : Type} [MeasurableSpace ι] [MeasurableSpace α] (M : Machine E ι α) (N : NoiseSeq)
    (φ : E → ℝ) (i : ι) : M.ecostN N φ 0 i = 0 := by
  simp [Machine.ecostN, Machine.cost]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma outInv_init (x0 o : E) : OutInv C x0 (init (x0, o)) := by
  refine ⟨rfl, Nat.zero_le _, fun _ => ?_⟩
  show ‖x0 - x0‖ ≤ ((0 : ℕ) : ℝ) * (C.R0 * √C.Emax)
  simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma outInv1_setTilt {x0 : E} {s : RS E} (hs : OutInv C x0 s) (hl : ¬ (sdead s = true ∨ C.K ≤ sk s)) (c : E) :
    OutInv1 C x0 (setTilt C (s, c)) := by
  have hd : sdead s = false := by simpa using (not_or.1 hl).1
  exact ⟨hs.1, show sk s < C.K by have := (not_or.1 hl).2; omega, hd, hs.2.2 hd⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma outInv2_setGh {x0 : E} {t : RS E} (ht : OutInv1 C x0 t) (g : E) : OutInv2 C x0 (setGh C (t, g)) := by
  unfold setGh
  split_ifs
  · exact ⟨ht.1, ht.2.1, fun _ => ht.2.2.2⟩
  · exact ⟨ht.1, ht.2.1, fun h => absurd h (by simp [abortRec, sdead])⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma outInv_stepUpd {x0 : E} {t : RS E} (ht : OutInv2 C x0 t) (hd : sdead t = false) (w : E) :
    OutInv C x0 (stepUpd C (t, w)) := by
  unfold stepUpd
  split_ifs with h
  · refine ⟨ht.1, ht.2.1, fun _ => ?_⟩
    show ‖stepX C (t, w) - x0‖ ≤ ((sk t + 1 : ℕ) : ℝ) * (C.R0 * √C.Emax)
    have h2 := ht.2.2 hd
    have h3 : ‖stepX C (t, w) - x0‖ ≤ ‖stepX C (t, w) - sx t‖ + ‖sx t - x0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    push_cast
    linarith
  · exact ⟨ht.1, ht.2.1.le, fun h => absurd h (by simp [abortRec, sdead])⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma outInv_of_outInv2_dead {x0 : E} {t : RS E} (ht : OutInv2 C x0 t) (hd : sdead t = true) : OutInv C x0 t :=
  ⟨ht.1, ht.2.1.le, fun h => absurd hd (by simp [h])⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma norm_outOf_sub_le {x0 : E} {s : RS E} (hs : OutInv C x0 s) (hr : 0 ≤ C.R0 * √C.Emax) :
    ‖outOf s - x0‖ ≤ C.K * (C.R0 * √C.Emax) := by
  unfold outOf
  cases hd : sdead s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (hs.2.2 hd).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs.2.1) hr)
  · simp only [↓reduceIte, hs.1, sub_self, norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hr

variable (St : Machine E E E) (Tm : Machine E (E × Fam E) E) (Sv : Machine E (E × Fam E × E × E) E)

/-- A stage keeps the invariant: the potential of `OutInv` with bill `0`, from every state and under every noise
sequence. -/
lemma stageM_outInv {φ : E → ℝ} (hφ : Measurable φ) (x0 : E) (N : NoiseSeq) (s : RS E) :
    (stageM C St Tm Sv).ecostN N φ 0 s + ∫⁻ s', potOf (OutInv C x0) s' ∂((stageM C St Tm Sv).olawN N φ s) ≤
      potOf (OutInv C x0) s := by
  by_cases hs : OutInv C x0 s
  swap
  · rw [potOf_of_not hs]; exact le_top
  by_cases hskip : sdead s = true ∨ C.K ≤ sk s
  · exact stageM_pot_skip C St Tm Sv hφ measurable_zero _ N hskip
  rw [stageM_pot_live C St Tm Sv hφ measurable_zero _ N hskip, potOf_of hs]
  -- the solve
  have h₂ : ∀ N' ∈ (Set.univ : Set NoiseSeq), ∀ t, (solveQ C Sv).ecostN N' φ 0 t +
      ∫⁻ s', potOf (OutInv C x0) s' ∂((solveQ C Sv).olawN N' φ t) ≤ potOf (OutInv2 C x0) t := by
    intro N' _ t
    by_cases ht : OutInv2 C x0 t
    swap
    · rw [potOf_of_not ht]; exact le_top
    cases hd : sdead t
    · refine (solveQ_pot_live C Sv hφ measurable_zero _ N' hd).trans (le_of_eq ?_)
      rw [ecostN_zero, potOf_of ht, zero_add]
      have : (fun w => potOf (OutInv C x0) (stepUpd C (t, w))) = fun _ => 0 :=
        funext fun w => potOf_of (outInv_stepUpd C ht hd w)
      rw [this, lintegral_zero]
    · exact (solveQ_pot_dead C Sv hφ measurable_zero _ N' hd).trans
        (by rw [potOf_of (outInv_of_outInv2_dead C ht hd)]; exact zero_le)
  -- the stage's call
  have h₁ : ∀ N' ∈ (Set.univ : Set NoiseSeq), ∀ t, St.ecostN N' φ 0 (center C t) +
      ∫⁻ g, potOf (OutInv2 C x0) (setGh C (t, g)) ∂(St.olawN N' φ (center C t)) ≤ potOf (OutInv1 C x0) t := by
    intro N' _ t
    by_cases ht : OutInv1 C x0 t
    swap
    · rw [potOf_of_not ht]; exact le_top
    rw [ecostN_zero, potOf_of ht, zero_add]
    have : (fun g => potOf (OutInv2 C x0) (setGh C (t, g))) = fun _ => 0 :=
      funext fun g => potOf_of (outInv2_setGh C ht g)
    rw [this, lintegral_zero]
  have hin : ∀ N' ∈ (Set.univ : Set NoiseSeq), ∀ t,
      (Machine.andThen (stageQ C St) (solveQ C Sv)).ecostN N' φ 0 t +
      ∫⁻ s', potOf (OutInv C x0) s' ∂((Machine.andThen (stageQ C St) (solveQ C Sv)).olawN N' φ t) ≤
        potOf (OutInv1 C x0) t := fun N' hN' t =>
    (Machine.ecostN_add_lintegral_andThen_le shiftClosed_univ hφ measurable_zero (stageQ C St) (solveQ C Sv) t h₂
      hN').trans ((stageQ_pot C St hφ measurable_zero _ N' t).trans (h₁ N' hN' t))
  refine ((Machine.ecostN_add_lintegral_andThen_le shiftClosed_univ hφ measurable_zero (tiltQ C Tm) _ s hin
    (Set.mem_univ N)).trans (tiltQ_pot C Tm hφ measurable_zero _ N s)).trans (le_of_eq ?_)
  rw [ecostN_zero, zero_add]
  have : (fun c => potOf (OutInv1 C x0) (setTilt C (s, c))) = fun _ => 0 :=
    funext fun c => potOf_of (outInv1_setTilt C hs hskip c)
  rw [this, lintegral_zero]

/-- **The run's output is near its start**: on every path the run's output lies within `K R₀ E_max^{1/2}` of `x₀`,
so almost surely under its law, for every noise sequence. -/
theorem runM_out_near {φ : E → ℝ} (hφ : Measurable φ) (hr : 0 ≤ C.R0 * √C.Emax) (N : NoiseSeq) (x0 o : E) :
    ∀ᵐ x ∂((runM C St Tm Sv).olawN N φ (x0, o)), ‖x - x0‖ ≤ C.K * (C.R0 * √C.Emax) := by
  have hA : MeasurableSet {x : E | (C.K : ℝ) * (C.R0 * √C.Emax) < ‖x - x0‖} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [ae_iff]
  simp only [not_le]
  rw [runM, Machine.olawN_pure_andThen hφ measurable_init _ _ hA,
    Machine.olawN_andThen_pure hφ _ measurable_outOf _ hA]
  have h := Machine.seqM_pot_le shiftClosed_univ hφ measurable_zero (fun _ => stageM C St Tm Sv)
    (Ψ := fun _ => potOf (OutInv C x0)) 0 (Set.mem_univ N) (init (x0, o)) C.K
    fun j _ _ N' _ s => stageM_outInv C St Tm Sv hφ x0 N' s
  simp only [zero_add] at h
  have h0 : (Machine.seqM (fun _ => stageM C St Tm Sv) 0).ecostN N φ 0 (init (x0, o)) +
      ∫⁻ s, potOf (OutInv C x0) s ∂((Machine.seqM (fun _ => stageM C St Tm Sv) 0).olawN N φ (init (x0, o))) ≤
      0 := by
    rw [Machine.seqM, Machine.ecostN_pure, Machine.olawN_pure, zero_add]
    exact (lintegral_dirac_le' _ _).trans (le_of_eq (potOf_of (outInv_init C x0 o)))
  have hint : ∫⁻ s, potOf (OutInv C x0) s
      ∂((Machine.seqM (fun _ => stageM C St Tm Sv) C.K).olawN N φ (init (x0, o))) = 0 :=
    le_antisymm (le_add_self.trans (h.trans h0)) zero_le
  refine le_antisymm ?_ zero_le
  unfold stagesM
  rw [← hint, ← lintegral_indicator_one (measurable_outOf hA)]
  refine lintegral_mono fun s => ?_
  by_cases hs : OutInv C x0 s
  · rw [Set.indicator_of_notMem]
    · exact zero_le
    · exact not_lt.2 (norm_outOf_sub_le C hs hr)
  · rw [potOf_of_not hs]; exact le_top

end BcoDim.Count.Run
