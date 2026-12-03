/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Stage.BatchUla.Ula
public import BcoDim.Oct30.Stage.BatchUla.Tilde

@[expose] public section

/-!
# Two coupled chains of a stage under independent steps of different laws

Items 3 and 4 of Algorithm 5.4 of the paper compare two chains of the form of a stage, driven by
the same input `ξ_k` at step `k`, the inputs independent of laws `μ k`. If one step brings the mean squared gap of the
points from `‖x - x'‖²` to at most `ρ ‖x - x'‖² + c_k`, the gap after `j` steps is at most `D_j`, with `D₀ = 0` and
`D_{j+1} = ρ D_j + c_j` (`lintegral_cDist_le`), the ghost sum of the squared gaps at most `Σ_{j<m} D_{j+1}`
(`lintegral_cGhost_le`), and `(1 - ρ) Σ_{j<m} D_{j+1} ≤ Σ_{j<m} c_j` (`dSeq_sum_le`). The second-half means over
`m ≤ 2b` steps are then within `Σ_{j<m} c_j/((1 - ρ) b)` in mean square (`lintegral_cOut_le`). This is the ghost sum
of Tilde.lean with constants that depend on the step.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BcoDim.Oct30.Stage.N3

open BcoDim.Oct30 BcoDim.Oct30.Stage

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {Ξ : Type} [MeasurableSpace Ξ]

section Seq

/-- The recursion of the mean squared gap: `D₀ = 0`, `D_{j+1} = ρ D_j + c_j`. -/
def dSeq (ρ : ℝ) (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => ρ * dSeq ρ c j + c j

theorem dSeq_nonneg {ρ : ℝ} {c : ℕ → ℝ} (hρ : 0 ≤ ρ) (hc : ∀ k, 0 ≤ c k) : ∀ j, 0 ≤ dSeq ρ c j
  | 0 => le_refl 0
  | j + 1 => by
    have := dSeq_nonneg hρ hc j
    have := hc j
    show 0 ≤ ρ * dSeq ρ c j + c j
    positivity

/-- `(1 - ρ) Σ_{j<m} D_{j+1} + ρ D_m = Σ_{j<m} c_j`. -/
theorem dSeq_sum_eq (ρ : ℝ) (c : ℕ → ℝ) : ∀ m : ℕ,
    (1 - ρ) * ∑ j ∈ Finset.range m, dSeq ρ c (j + 1) + ρ * dSeq ρ c m = ∑ j ∈ Finset.range m, c j
  | 0 => by simp [dSeq]
  | m + 1 => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← dSeq_sum_eq ρ c m]
    show (1 - ρ) * (∑ j ∈ Finset.range m, dSeq ρ c (j + 1) + (ρ * dSeq ρ c m + c m)) +
      ρ * (ρ * dSeq ρ c m + c m) = _
    ring

theorem dSeq_sum_le {ρ : ℝ} {c : ℕ → ℝ} (hρ : 0 ≤ ρ) (hc : ∀ k, 0 ≤ c k) (m : ℕ) :
    (1 - ρ) * ∑ j ∈ Finset.range m, dSeq ρ c (j + 1) ≤ ∑ j ∈ Finset.range m, c j := by
  have := dSeq_sum_eq ρ c m
  have := mul_nonneg hρ (dSeq_nonneg hρ hc m)
  linarith

end Seq

section Couple

variable (b : ℕ) (X X' : StState E → Ξ → E)

/-- A step of a chain of the form of a stage: the new point `X q ξ`, added to the second-half sum from count `b` on,
and the count. -/
def cStep (q : StState E) (ξ : Ξ) : StState E :=
  (q.1, X q ξ, q.2.2.1 + (if b ≤ q.2.2.2 then X q ξ else 0), q.2.2.2 + 1)

/-- The joint step of two such chains with the ghost sum of their squared gaps. -/
def cJoint (q : JState E) (ξ : Ξ) : JState E :=
  (cStep b X q.1 ξ, cStep b X' q.2.1 ξ, q.2.2 + if b ≤ q.1.2.2.2 then ‖X q.1 ξ - X' q.2.1 ξ‖ ^ 2 else 0)

theorem measurable_cStep (hX : Measurable fun p : StState E × Ξ => X p.1 p.2) :
    Measurable fun p : StState E × Ξ => cStep b X p.1 p.2 := by
  have hk : Measurable fun p : StState E × Ξ => p.1.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hset : MeasurableSet {p : StState E × Ξ | b ≤ p.1.2.2.2} :=
    hk (MeasurableSet.of_discrete (s := {k : ℕ | b ≤ k}))
  have hS : Measurable fun p : StState E × Ξ => p.1.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  unfold cStep
  exact (measurable_fst.comp measurable_fst).prodMk (hX.prodMk ((hS.add (Measurable.ite hset hX measurable_const)).prodMk
    (hk.add_const 1)))

theorem measurable_cJoint (hX : Measurable fun p : StState E × Ξ => X p.1 p.2)
    (hX' : Measurable fun p : StState E × Ξ => X' p.1 p.2) :
    Measurable fun p : JState E × Ξ => cJoint b X X' p.1 p.2 := by
  have h1 : Measurable fun p : JState E × Ξ => cStep b X p.1.1 p.2 :=
    (measurable_cStep b X hX).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h2 : Measurable fun p : JState E × Ξ => cStep b X' p.1.2.1 p.2 :=
    (measurable_cStep b X' hX').comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hk : Measurable fun p : JState E × Ξ => p.1.1.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))
  have hset : MeasurableSet {p : JState E × Ξ | b ≤ p.1.1.2.2.2} :=
    hk (MeasurableSet.of_discrete (s := {k : ℕ | b ≤ k}))
  have hd : Measurable fun p : JState E × Ξ => ‖X p.1.1 p.2 - X' p.1.2.1 p.2‖ ^ 2 :=
    ((hX.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
      (hX'.comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))).norm.pow_const 2
  unfold cJoint
  exact h1.prodMk (h2.prodMk ((measurable_snd.comp (measurable_snd.comp measurable_fst)).add
    (Measurable.ite hset hd measurable_const)))

/-- The pathwise invariant of the joint path: the same centre and count, a nonnegative ghost sum `Q`, and
`‖S - S'‖² ≤ (k - b) Q`. -/
def cInv (q : JState E) : Prop :=
  q.1.1 = q.2.1.1 ∧ q.1.2.2.2 = q.2.1.2.2.2 ∧ 0 ≤ q.2.2 ∧
    ‖q.1.2.2.1 - q.2.1.2.2.1‖ ^ 2 ≤ ((q.1.2.2.2 - b : ℕ) : ℝ) * q.2.2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ] in
theorem cInv_step (q : JState E) (ξ : Ξ) (hq : cInv b q) : cInv b (cJoint b X X' q ξ) := by
  obtain ⟨hc, hk, hQ, hΔ⟩ := hq
  refine ⟨hc, by simp only [cJoint, cStep, hk], ?_, ?_⟩
  · show 0 ≤ q.2.2 + if b ≤ q.1.2.2.2 then ‖X q.1 ξ - X' q.2.1 ξ‖ ^ 2 else 0
    split_ifs
    · positivity
    · rw [add_zero]; exact hQ
  · show ‖(q.1.2.2.1 + if b ≤ q.1.2.2.2 then X q.1 ξ else 0) - (q.2.1.2.2.1 + if b ≤ q.2.1.2.2.2 then X' q.2.1 ξ else 0)‖
        ^ 2 ≤ ((q.1.2.2.2 + 1 - b : ℕ) : ℝ) * (q.2.2 + if b ≤ q.1.2.2.2 then ‖X q.1 ξ - X' q.2.1 ξ‖ ^ 2 else 0)
    rw [← hk]
    by_cases hb : b ≤ q.1.2.2.2
    · simp only [hb, ↓reduceIte]
      have e1 : q.1.2.2.1 + X q.1 ξ - (q.2.1.2.2.1 + X' q.2.1 ξ) =
          (q.1.2.2.1 - q.2.1.2.2.1) + (X q.1 ξ - X' q.2.1 ξ) := by abel
      have e2 : q.1.2.2.2 + 1 - b = (q.1.2.2.2 - b) + 1 := by omega
      rw [e1, e2]
      exact norm_add_sq_le_succ hQ hΔ
    · simp only [hb, ↓reduceIte, add_zero]
      have e2 : q.1.2.2.2 + 1 - b = 0 := by omega
      have e3 : q.1.2.2.2 - b = 0 := by omega
      rw [e3, Nat.cast_zero, zero_mul] at hΔ
      rw [e2, Nat.cast_zero, zero_mul]
      exact hΔ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ] in
theorem pathMap_cJoint_fst (m : ℕ) (q : JState E) (ω : Fin m → Ξ) :
    (pathMap (cJoint b X X') m q ω).1 = pathMap (cStep b X) m q.1 ω :=
  pathMap_semiconj (cJoint b X X') (cStep b X) Prod.fst (fun _ _ => rfl) m q ω

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ] in
theorem pathMap_cJoint_snd (m : ℕ) (q : JState E) (ω : Fin m → Ξ) :
    (pathMap (cJoint b X X') m q ω).2.1 = pathMap (cStep b X') m q.2.1 ω :=
  pathMap_semiconj (cJoint b X X') (cStep b X') (fun q => q.2.1) (fun _ _ => rfl) m q ω

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ] in
/-- The count of the joint path: `k` grows by one a step. -/
theorem pathMap_cJoint_count (m : ℕ) (q : JState E) (ω : Fin m → Ξ) :
    (pathMap (cJoint b X X') m q ω).1.2.2.2 = q.1.2.2.2 + m := by
  have := pathMap_semiconj (cJoint b X X') (fun k (_ : Ξ) => k + 1) (fun q : JState E => q.1.2.2.2)
    (fun _ _ => rfl) m q ω
  rw [this, pathMap_succ_count]

variable {X X'} (μ : ℕ → Measure Ξ) [hμ : ∀ k, IsProbabilityMeasure (μ k)] {ρ : ℝ} {c : ℕ → ℝ}

/-- The hypothesis on one step: from two states with the same centre, the mean squared gap of the new points is at
most `ρ ‖x - x'‖² + c_k` under the law `μ k` of step `k`. -/
def CStepHyp (X X' : StState E → Ξ → E) (μ : ℕ → Measure Ξ) (ρ : ℝ) (c : ℕ → ℝ) : Prop :=
  ∀ (k : ℕ) (q q' : StState E), q.1 = q'.1 →
    ∫⁻ ξ, ENNReal.ofReal (‖X q ξ - X' q' ξ‖ ^ 2) ∂μ k ≤ ENNReal.ofReal (ρ * ‖q.2.1 - q'.2.1‖ ^ 2 + c k)

/-- `E ‖x_m - x'_m‖² ≤ D_m` along the joint path from a state with `x = x'` and the same centre. -/
theorem lintegral_cDist_le (hX : Measurable fun p : StState E × Ξ => X p.1 p.2)
    (hX' : Measurable fun p : StState E × Ξ => X' p.1 p.2) (hρ : 0 ≤ ρ) (hc : ∀ k, 0 ≤ c k)
    (hS : CStepHyp X X' μ ρ c) (q : JState E) (hq : cInv b q) (h0 : q.1.2.1 = q.2.1.2.1) :
    ∀ m : ℕ, ∫⁻ ω, ENNReal.ofReal (‖(pathMap (cJoint b X X') m q ω).1.2.1 -
      (pathMap (cJoint b X X') m q ω).2.1.2.1‖ ^ 2) ∂(Measure.pi fun k : Fin m => μ k) ≤
      ENNReal.ofReal (dSeq ρ c m) := by
  have hD : Measurable fun q : JState E => ENNReal.ofReal (‖q.1.2.1 - q.2.1.2.1‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp (((measurable_fst.comp (measurable_snd.comp measurable_fst)).sub
      (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))).norm.pow_const 2)
  intro m
  induction m with
  | zero =>
    simp only [pathMap, h0, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      ENNReal.ofReal_zero, lintegral_const, zero_mul]
    exact zero_le
  | succ m ih =>
    rw [lintegral_pathMap_succ_pi (cJoint b X X') (fun k : Fin (m + 1) => μ k) (measurable_cJoint b X X' hX hX') hD q]
    have hstep : ∀ ω : Fin m → Ξ,
        ∫⁻ ξ, ENNReal.ofReal (‖(cJoint b X X' (pathMap (cJoint b X X') m q ω) ξ).1.2.1 -
          (cJoint b X X' (pathMap (cJoint b X X') m q ω) ξ).2.1.2.1‖ ^ 2) ∂μ m ≤
        ENNReal.ofReal ρ * ENNReal.ofReal (‖(pathMap (cJoint b X X') m q ω).1.2.1 -
          (pathMap (cJoint b X X') m q ω).2.1.2.1‖ ^ 2) + ENNReal.ofReal (c m) := fun ω => by
      have hinv := pathMap_inv (cJoint b X X') (fun q ξ hq => cInv_step b X X' q ξ hq) m q ω hq
      refine (hS m _ _ hinv.1).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_add (by positivity) (hc m), ENNReal.ofReal_mul hρ]
    refine (lintegral_mono hstep).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const,
      measure_univ, mul_one]
    calc ENNReal.ofReal ρ * ∫⁻ ω, ENNReal.ofReal (‖(pathMap (cJoint b X X') m q ω).1.2.1 -
            (pathMap (cJoint b X X') m q ω).2.1.2.1‖ ^ 2) ∂(Measure.pi fun k : Fin m => μ k) +
          ENNReal.ofReal (c m)
        ≤ ENNReal.ofReal ρ * ENNReal.ofReal (dSeq ρ c m) + ENNReal.ofReal (c m) := by gcongr
      _ = ENNReal.ofReal (dSeq ρ c (m + 1)) := by
          rw [← ENNReal.ofReal_mul hρ, ← ENNReal.ofReal_add (mul_nonneg hρ (dSeq_nonneg hρ hc m)) (hc m)]
          rfl

/-- The ghost sum: `E Q_m ≤ Σ_{j<m} D_{j+1}` from `x = x'` and `Q = 0`. -/
theorem lintegral_cGhost_le (hX : Measurable fun p : StState E × Ξ => X p.1 p.2)
    (hX' : Measurable fun p : StState E × Ξ => X' p.1 p.2) (hρ : 0 ≤ ρ) (hc : ∀ k, 0 ≤ c k)
    (hS : CStepHyp X X' μ ρ c) (q : JState E) (hq : cInv b q) (h0 : q.1.2.1 = q.2.1.2.1) (hQ : q.2.2 = 0) :
    ∀ m : ℕ, ∫⁻ ω, ENNReal.ofReal ((pathMap (cJoint b X X') m q ω).2.2) ∂(Measure.pi fun k : Fin m => μ k) ≤
      ENNReal.ofReal (∑ j ∈ Finset.range m, dSeq ρ c (j + 1)) := by
  have hG : Measurable fun q : JState E => ENNReal.ofReal q.2.2 :=
    ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_snd)
  have hD : Measurable fun q : JState E => ENNReal.ofReal (‖q.1.2.1 - q.2.1.2.1‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp (((measurable_fst.comp (measurable_snd.comp measurable_fst)).sub
      (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))).norm.pow_const 2)
  have hpm := measurable_pathMap (cJoint b X X') (measurable_cJoint b X X' hX hX')
  intro m
  induction m with
  | zero =>
    simp only [pathMap, hQ, ENNReal.ofReal_zero, lintegral_const, zero_mul]
    exact zero_le
  | succ m ih =>
    rw [lintegral_pathMap_succ_pi (cJoint b X X') (fun k : Fin (m + 1) => μ k) (measurable_cJoint b X X' hX hX') hG q]
    have hD1 := lintegral_cDist_le b μ hX hX' hρ hc hS q hq h0 (m + 1)
    rw [lintegral_pathMap_succ_pi (cJoint b X X') (fun k : Fin (m + 1) => μ k) (measurable_cJoint b X X' hX hX') hD q]
      at hD1
    have hQnn : ∀ ω : Fin m → Ξ, 0 ≤ (pathMap (cJoint b X X') m q ω).2.2 := fun ω =>
      (pathMap_inv (cJoint b X X') (fun q ξ hq => cInv_step b X X' q ξ hq) m q ω hq).2.2.1
    have hpt : ∀ ω : Fin m → Ξ, ∀ ξ : Ξ,
        ENNReal.ofReal (cJoint b X X' (pathMap (cJoint b X X') m q ω) ξ).2.2 ≤
          ENNReal.ofReal (pathMap (cJoint b X X') m q ω).2.2 +
            ENNReal.ofReal (‖(cJoint b X X' (pathMap (cJoint b X X') m q ω) ξ).1.2.1 -
              (cJoint b X X' (pathMap (cJoint b X X') m q ω) ξ).2.1.2.1‖ ^ 2) := fun ω ξ => by
      rw [← ENNReal.ofReal_add (hQnn ω) (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      show (pathMap (cJoint b X X') m q ω).2.2 + (if b ≤ (pathMap (cJoint b X X') m q ω).1.2.2.2 then _ else 0) ≤ _
      split_ifs
      · exact le_refl _
      · rw [add_zero]; exact le_add_of_nonneg_right (sq_nonneg _)
    have hin : ∀ ω : Fin m → Ξ,
        ∫⁻ ξ, ENNReal.ofReal (cJoint b X X' (pathMap (cJoint b X X') m q ω) ξ).2.2 ∂μ m ≤
          ENNReal.ofReal (pathMap (cJoint b X X') m q ω).2.2 +
            ∫⁻ ξ, ENNReal.ofReal (‖(cJoint b X X' (pathMap (cJoint b X X') m q ω) ξ).1.2.1 -
              (cJoint b X X' (pathMap (cJoint b X X') m q ω) ξ).2.1.2.1‖ ^ 2) ∂μ m := fun ω => by
      refine (lintegral_mono (hpt ω)).trans (le_of_eq ?_)
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    have hQm : Measurable fun ω : Fin m → Ξ => ENNReal.ofReal (pathMap (cJoint b X X') m q ω).2.2 :=
      hG.comp (hpm m |>.comp (measurable_const.prodMk measurable_id))
    refine (lintegral_mono hin).trans ?_
    rw [lintegral_add_left hQm, Finset.sum_range_succ,
      ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => dSeq_nonneg hρ hc (j + 1)) (dSeq_nonneg hρ hc (m + 1))]
    exact add_le_add ih hD1

/-- The second-half means of two coupled chains of `m ≤ 2b` steps from `(y, 0, 0, 0)`:
`E ‖S_m/b - S'_m/b‖² ≤ Σ_{j<m} c_j/((1 - ρ) b)`. -/
theorem lintegral_cOut_le (hX : Measurable fun p : StState E × Ξ => X p.1 p.2)
    (hX' : Measurable fun p : StState E × Ξ => X' p.1 p.2) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hc : ∀ k, 0 ≤ c k)
    (hS : CStepHyp X X' μ ρ c) (hb : 0 < b) (y : E) {m : ℕ} (hm : m ≤ 2 * b) :
    ∫⁻ ω, ENNReal.ofReal (‖(b : ℝ)⁻¹ • (pathMap (cStep b X) m (stageInit y) ω).2.2.1 -
        (b : ℝ)⁻¹ • (pathMap (cStep b X') m (stageInit y) ω).2.2.1‖ ^ 2) ∂(Measure.pi fun k : Fin m => μ k) ≤
      ENNReal.ofReal ((∑ j ∈ Finset.range m, c j) / ((1 - ρ) * b)) := by
  set q0 : JState E := (stageInit y, stageInit y, 0)
  have hq0 : cInv b q0 := ⟨rfl, rfl, le_refl _, by simp [q0, stageInit]⟩
  have hbR : (0 : ℝ) < b := Nat.cast_pos.2 hb
  have hpt : ∀ ω : Fin m → Ξ,
      ENNReal.ofReal (‖(b : ℝ)⁻¹ • (pathMap (cStep b X) m (stageInit y) ω).2.2.1 -
        (b : ℝ)⁻¹ • (pathMap (cStep b X') m (stageInit y) ω).2.2.1‖ ^ 2) ≤
      ENNReal.ofReal ((b : ℝ)⁻¹) * ENNReal.ofReal ((pathMap (cJoint b X X') m q0 ω).2.2) := by
    intro ω
    have hinv := pathMap_inv (cJoint b X X') (fun q ξ hq => cInv_step b X X' q ξ hq) m q0 ω hq0
    have hcnt : (pathMap (cJoint b X X') m q0 ω).1.2.2.2 - b ≤ b := by
      rw [pathMap_cJoint_count]
      show 0 + m - b ≤ b
      omega
    have hΔ := hinv.2.2.2
    have hQ := hinv.2.2.1
    have hΔ' : ‖(pathMap (cJoint b X X') m q0 ω).1.2.2.1 - (pathMap (cJoint b X X') m q0 ω).2.1.2.2.1‖ ^ 2 ≤
        (b : ℝ) * (pathMap (cJoint b X X') m q0 ω).2.2 :=
      hΔ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt) hQ)
    rw [← pathMap_cJoint_fst b X X' m q0 ω, ← pathMap_cJoint_snd b X X' m q0 ω,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hbR.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, abs_inv, abs_of_pos hbR]
    have e : (b : ℝ)⁻¹ * (pathMap (cJoint b X X') m q0 ω).2.2 =
        (b : ℝ)⁻¹ ^ 2 * ((b : ℝ) * (pathMap (cJoint b X X') m q0 ω).2.2) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hΔ' (by positivity)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hG := lintegral_cGhost_le b μ hX hX' hρ hc hS q0 hq0 rfl rfl m
  have hsum := dSeq_sum_le hρ hc m
  have h1ρ : 0 < 1 - ρ := by linarith
  have hA : ∑ j ∈ Finset.range m, dSeq ρ c (j + 1) ≤ (∑ j ∈ Finset.range m, c j) / (1 - ρ) := by
    rw [le_div_iff₀ h1ρ, mul_comm]; exact hsum
  calc ENNReal.ofReal ((b : ℝ)⁻¹) * ∫⁻ ω, ENNReal.ofReal (pathMap (cJoint b X X') m q0 ω).2.2
        ∂(Measure.pi fun k : Fin m => μ k)
      ≤ ENNReal.ofReal ((b : ℝ)⁻¹) * ENNReal.ofReal ((∑ j ∈ Finset.range m, c j) / (1 - ρ)) :=
        mul_le_mul_right (hG.trans (ENNReal.ofReal_le_ofReal hA)) _
    _ = ENNReal.ofReal ((∑ j ∈ Finset.range m, c j) / ((1 - ρ) * b)) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hbR.le)]
        congr 1
        field_simp

end Couple

end

end BcoDim.Oct30.Stage.N3
