/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.Mom.Couple

@[expose] public section

/-!
# The coupling of two chains when the second reads the state of the first

`Mom.coupleR` couples two chains of the form of a stage driven by the same inputs, each step reading its own state.
In the field stage the chain `x̃` with the exact gradient injects the noise `-k Σ_i ζ̄_i W_i + k (2 B₀ P)^{1/2} Ξ`, where
the means `ζ̄_i` over the probe and the padding `P` are read at the stage's point `z = c + x`: the step of `x̃` reads the
state of `x`. Here the second step map is `X' : StState E → StState E → Ξ → E`, its first argument the state of the
first chain, and the joint step is `coupleRF_joint`. The proofs are those of `Mom.coupleR` with `X' q.1` in place of
`X'`; the hypothesis on one step is `CStepHypRF` (the `r`-th mean of the gap of the new points is at most
`ρ ‖x - x'‖^r + c_k` from any two states with the same centre), and the conclusion bounds the second-half means of the
two components of the joint path (`coupleRF_lintegral_out_le`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage.Mom

open BcoDim BcoDim.Count BcoDim.Stage BcoDim.Stage.N3

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {Ξ : Type} [MeasurableSpace Ξ]

/-- The hypothesis on one step at the exponent `r` when the second chain reads the state of the first: from two
states with the same centre, `E ‖X q ξ - X' q q' ξ‖^r ≤ ρ ‖x - x'‖^r + c_k` under the law `μ k` of step `k`. -/
def CStepHypRF {E : Type} [NormedAddCommGroup E] {Ξ : Type} [MeasurableSpace Ξ] (r : ℕ)
    (X : StState E → Ξ → E) (X' : StState E → StState E → Ξ → E) (μ : ℕ → Measure Ξ) (ρ : ℝ) (c : ℕ → ℝ) : Prop :=
  ∀ (k : ℕ) (q q' : StState E), q.1 = q'.1 →
    ∫⁻ ξ, ENNReal.ofReal (‖X q ξ - X' q q' ξ‖ ^ r) ∂μ k ≤ ENNReal.ofReal (ρ * ‖q.2.1 - q'.2.1‖ ^ r + c k)

section Couple

variable (r b : ℕ) (X : StState E → Ξ → E) (X' : StState E → StState E → Ξ → E)

/-- The joint step of two chains at the exponent `r`, the second reading the state of the first. -/
def coupleRF_joint (q : JState E) (ξ : Ξ) : JState E :=
  (cStep b X q.1 ξ, cStep b (X' q.1) q.2.1 ξ,
    q.2.2 + if b ≤ q.1.2.2.2 then ‖X q.1 ξ - X' q.1 q.2.1 ξ‖ ^ r else 0)

theorem coupleRF_measurable_joint (hX : Measurable fun p : StState E × Ξ => X p.1 p.2)
    (hX' : Measurable fun p : (StState E × StState E) × Ξ => X' p.1.1 p.1.2 p.2) :
    Measurable fun p : JState E × Ξ => coupleRF_joint r b X X' p.1 p.2 := by
  have h1 : Measurable fun p : JState E × Ξ => cStep b X p.1.1 p.2 :=
    (measurable_cStep b X hX).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hX'2 : Measurable fun p : JState E × Ξ => X' p.1.1 p.1.2.1 p.2 :=
    hX'.comp (((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd)
  have hk : Measurable fun p : JState E × Ξ => p.1.1.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))
  have hk' : Measurable fun p : JState E × Ξ => p.1.2.1.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_fst.comp (measurable_snd.comp measurable_fst))))
  have hS' : Measurable fun p : JState E × Ξ => p.1.2.1.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_fst.comp (measurable_snd.comp measurable_fst))))
  have hset : MeasurableSet {p : JState E × Ξ | b ≤ p.1.1.2.2.2} :=
    hk (MeasurableSet.of_discrete (s := {k : ℕ | b ≤ k}))
  have hset' : MeasurableSet {p : JState E × Ξ | b ≤ p.1.2.1.2.2.2} :=
    hk' (MeasurableSet.of_discrete (s := {k : ℕ | b ≤ k}))
  have h2 : Measurable fun p : JState E × Ξ => cStep b (X' p.1.1) p.1.2.1 p.2 := by
    unfold cStep
    exact (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
      (hX'2.prodMk ((hS'.add (Measurable.ite hset' hX'2 measurable_const)).prodMk (hk'.add_const 1)))
  have hd : Measurable fun p : JState E × Ξ => ‖X p.1.1 p.2 - X' p.1.1 p.1.2.1 p.2‖ ^ r :=
    ((hX.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub hX'2).norm.pow_const r
  unfold coupleRF_joint
  exact h1.prodMk (h2.prodMk ((measurable_snd.comp (measurable_snd.comp measurable_fst)).add
    (Measurable.ite hset hd measurable_const)))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ] in
theorem coupleRF_inv_step (hr : 1 ≤ r) (q : JState E) (ξ : Ξ) (hq : coupleR_inv r b q) :
    coupleR_inv r b (coupleRF_joint r b X X' q ξ) := by
  obtain ⟨hc, hk, hQ, hΔ⟩ := hq
  refine ⟨hc, by simp only [coupleRF_joint, cStep, hk], ?_, ?_⟩
  · show 0 ≤ q.2.2 + if b ≤ q.1.2.2.2 then ‖X q.1 ξ - X' q.1 q.2.1 ξ‖ ^ r else 0
    split_ifs
    · positivity
    · rw [add_zero]; exact hQ
  · show ‖(q.1.2.2.1 + if b ≤ q.1.2.2.2 then X q.1 ξ else 0) -
        (q.2.1.2.2.1 + if b ≤ q.2.1.2.2.2 then X' q.1 q.2.1 ξ else 0)‖ ^ r ≤
        ((q.1.2.2.2 + 1 - b : ℕ) : ℝ) ^ (r - 1) *
          (q.2.2 + if b ≤ q.1.2.2.2 then ‖X q.1 ξ - X' q.1 q.2.1 ξ‖ ^ r else 0)
    rw [← hk]
    by_cases hb : b ≤ q.1.2.2.2
    · simp only [hb, ↓reduceIte]
      have e1 : q.1.2.2.1 + X q.1 ξ - (q.2.1.2.2.1 + X' q.1 q.2.1 ξ) =
          (q.1.2.2.1 - q.2.1.2.2.1) + (X q.1 ξ - X' q.1 q.2.1 ξ) := by abel
      have e2 : q.1.2.2.2 + 1 - b = (q.1.2.2.2 - b) + 1 := by omega
      rw [e1, e2]
      exact coupleR_norm_add_pow_le r (q.1.2.2.2 - b) hr hQ hΔ
    · simp only [hb, ↓reduceIte, add_zero]
      have e2 : q.1.2.2.2 + 1 - b = 0 := by omega
      have e3 : q.1.2.2.2 - b = 0 := by omega
      rw [e3, Nat.cast_zero] at hΔ
      rw [e2, Nat.cast_zero]
      exact hΔ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ] in
/-- The first component of the joint path is the path of the first chain. -/
theorem coupleRF_pathMap_fst (m : ℕ) (q : JState E) (ω : Fin m → Ξ) :
    (pathMap (coupleRF_joint r b X X') m q ω).1 = pathMap (cStep b X) m q.1 ω :=
  pathMap_semiconj (coupleRF_joint r b X X') (cStep b X) Prod.fst (fun _ _ => rfl) m q ω

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ] in
/-- The count of the joint path: `k` grows by one a step. -/
theorem coupleRF_pathMap_count (m : ℕ) (q : JState E) (ω : Fin m → Ξ) :
    (pathMap (coupleRF_joint r b X X') m q ω).1.2.2.2 = q.1.2.2.2 + m := by
  have := pathMap_semiconj (coupleRF_joint r b X X') (fun k (_ : Ξ) => k + 1) (fun q : JState E => q.1.2.2.2)
    (fun _ _ => rfl) m q ω
  rw [this, pathMap_succ_count]

variable {X X'} (μ : ℕ → Measure Ξ) [hμ : ∀ k, IsProbabilityMeasure (μ k)] {ρ : ℝ} {c : ℕ → ℝ}

/-- `E ‖x_m - x'_m‖^r ≤ D_m` along the joint path from a state with `x = x'` and the same centre. -/
theorem coupleRF_lintegral_dist_le (hr : 1 ≤ r) (hX : Measurable fun p : StState E × Ξ => X p.1 p.2)
    (hX' : Measurable fun p : (StState E × StState E) × Ξ => X' p.1.1 p.1.2 p.2) (hρ : 0 ≤ ρ) (hc : ∀ k, 0 ≤ c k)
    (hS : CStepHypRF r X X' μ ρ c) (q : JState E) (hq : coupleR_inv r b q) (h0 : q.1.2.1 = q.2.1.2.1) :
    ∀ m : ℕ, ∫⁻ ω, ENNReal.ofReal (‖(pathMap (coupleRF_joint r b X X') m q ω).1.2.1 -
      (pathMap (coupleRF_joint r b X X') m q ω).2.1.2.1‖ ^ r) ∂(Measure.pi fun k : Fin m => μ k) ≤
      ENNReal.ofReal (dSeq ρ c m) := by
  have hr0 : r ≠ 0 := by omega
  have hD : Measurable fun q : JState E => ENNReal.ofReal (‖q.1.2.1 - q.2.1.2.1‖ ^ r) :=
    ENNReal.measurable_ofReal.comp (((measurable_fst.comp (measurable_snd.comp measurable_fst)).sub
      (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))).norm.pow_const r)
  intro m
  induction m with
  | zero =>
    simp only [pathMap, h0, sub_self, norm_zero, zero_pow hr0, ENNReal.ofReal_zero, lintegral_const, zero_mul]
    exact zero_le
  | succ m ih =>
    rw [lintegral_pathMap_succ_pi (coupleRF_joint r b X X') (fun k : Fin (m + 1) => μ k)
      (coupleRF_measurable_joint r b X X' hX hX') hD q]
    have hstep : ∀ ω : Fin m → Ξ,
        ∫⁻ ξ, ENNReal.ofReal (‖(coupleRF_joint r b X X' (pathMap (coupleRF_joint r b X X') m q ω) ξ).1.2.1 -
          (coupleRF_joint r b X X' (pathMap (coupleRF_joint r b X X') m q ω) ξ).2.1.2.1‖ ^ r) ∂μ m ≤
        ENNReal.ofReal ρ * ENNReal.ofReal (‖(pathMap (coupleRF_joint r b X X') m q ω).1.2.1 -
          (pathMap (coupleRF_joint r b X X') m q ω).2.1.2.1‖ ^ r) + ENNReal.ofReal (c m) := fun ω => by
      have hinv := pathMap_inv (coupleRF_joint r b X X')
        (fun q ξ hq => coupleRF_inv_step r b X X' hr q ξ hq) m q ω hq
      refine (hS m _ _ hinv.1).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_add (by positivity) (hc m), ENNReal.ofReal_mul hρ]
    refine (lintegral_mono hstep).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const,
      measure_univ, mul_one]
    calc ENNReal.ofReal ρ * ∫⁻ ω, ENNReal.ofReal (‖(pathMap (coupleRF_joint r b X X') m q ω).1.2.1 -
            (pathMap (coupleRF_joint r b X X') m q ω).2.1.2.1‖ ^ r) ∂(Measure.pi fun k : Fin m => μ k) +
          ENNReal.ofReal (c m)
        ≤ ENNReal.ofReal ρ * ENNReal.ofReal (dSeq ρ c m) + ENNReal.ofReal (c m) := by gcongr
      _ = ENNReal.ofReal (dSeq ρ c (m + 1)) := by
          rw [← ENNReal.ofReal_mul hρ, ← ENNReal.ofReal_add (mul_nonneg hρ (dSeq_nonneg hρ hc m)) (hc m)]
          rfl

/-- The ghost sum: `E Q_m ≤ Σ_{j<m} D_{j+1}` from `x = x'` and `Q = 0`. -/
theorem coupleRF_lintegral_ghost_le (hr : 1 ≤ r) (hX : Measurable fun p : StState E × Ξ => X p.1 p.2)
    (hX' : Measurable fun p : (StState E × StState E) × Ξ => X' p.1.1 p.1.2 p.2) (hρ : 0 ≤ ρ) (hc : ∀ k, 0 ≤ c k)
    (hS : CStepHypRF r X X' μ ρ c) (q : JState E) (hq : coupleR_inv r b q) (h0 : q.1.2.1 = q.2.1.2.1)
    (hQ : q.2.2 = 0) :
    ∀ m : ℕ, ∫⁻ ω, ENNReal.ofReal ((pathMap (coupleRF_joint r b X X') m q ω).2.2)
        ∂(Measure.pi fun k : Fin m => μ k) ≤
      ENNReal.ofReal (∑ j ∈ Finset.range m, dSeq ρ c (j + 1)) := by
  have hG : Measurable fun q : JState E => ENNReal.ofReal q.2.2 :=
    ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_snd)
  have hD : Measurable fun q : JState E => ENNReal.ofReal (‖q.1.2.1 - q.2.1.2.1‖ ^ r) :=
    ENNReal.measurable_ofReal.comp (((measurable_fst.comp (measurable_snd.comp measurable_fst)).sub
      (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))).norm.pow_const r)
  have hpm := measurable_pathMap (coupleRF_joint r b X X') (coupleRF_measurable_joint r b X X' hX hX')
  intro m
  induction m with
  | zero =>
    simp only [pathMap, hQ, ENNReal.ofReal_zero, lintegral_const, zero_mul]
    exact zero_le
  | succ m ih =>
    rw [lintegral_pathMap_succ_pi (coupleRF_joint r b X X') (fun k : Fin (m + 1) => μ k)
      (coupleRF_measurable_joint r b X X' hX hX') hG q]
    have hD1 := coupleRF_lintegral_dist_le r b μ hr hX hX' hρ hc hS q hq h0 (m + 1)
    rw [lintegral_pathMap_succ_pi (coupleRF_joint r b X X') (fun k : Fin (m + 1) => μ k)
      (coupleRF_measurable_joint r b X X' hX hX') hD q] at hD1
    have hQnn : ∀ ω : Fin m → Ξ, 0 ≤ (pathMap (coupleRF_joint r b X X') m q ω).2.2 := fun ω =>
      (pathMap_inv (coupleRF_joint r b X X') (fun q ξ hq => coupleRF_inv_step r b X X' hr q ξ hq) m q ω hq).2.2.1
    have hpt : ∀ ω : Fin m → Ξ, ∀ ξ : Ξ,
        ENNReal.ofReal (coupleRF_joint r b X X' (pathMap (coupleRF_joint r b X X') m q ω) ξ).2.2 ≤
          ENNReal.ofReal (pathMap (coupleRF_joint r b X X') m q ω).2.2 +
            ENNReal.ofReal (‖(coupleRF_joint r b X X' (pathMap (coupleRF_joint r b X X') m q ω) ξ).1.2.1 -
              (coupleRF_joint r b X X' (pathMap (coupleRF_joint r b X X') m q ω) ξ).2.1.2.1‖ ^ r) := fun ω ξ => by
      rw [← ENNReal.ofReal_add (hQnn ω) (pow_nonneg (norm_nonneg _) r)]
      refine ENNReal.ofReal_le_ofReal ?_
      show (pathMap (coupleRF_joint r b X X') m q ω).2.2 +
        (if b ≤ (pathMap (coupleRF_joint r b X X') m q ω).1.2.2.2 then _ else 0) ≤ _
      split_ifs
      · exact le_refl _
      · rw [add_zero]; exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) r)
    have hin : ∀ ω : Fin m → Ξ,
        ∫⁻ ξ, ENNReal.ofReal (coupleRF_joint r b X X' (pathMap (coupleRF_joint r b X X') m q ω) ξ).2.2 ∂μ m ≤
          ENNReal.ofReal (pathMap (coupleRF_joint r b X X') m q ω).2.2 +
            ∫⁻ ξ, ENNReal.ofReal (‖(coupleRF_joint r b X X' (pathMap (coupleRF_joint r b X X') m q ω) ξ).1.2.1 -
              (coupleRF_joint r b X X' (pathMap (coupleRF_joint r b X X') m q ω) ξ).2.1.2.1‖ ^ r) ∂μ m :=
      fun ω => by
        refine (lintegral_mono (hpt ω)).trans (le_of_eq ?_)
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    have hQm : Measurable fun ω : Fin m → Ξ => ENNReal.ofReal (pathMap (coupleRF_joint r b X X') m q ω).2.2 :=
      hG.comp (hpm m |>.comp (measurable_const.prodMk measurable_id))
    refine (lintegral_mono hin).trans ?_
    rw [lintegral_add_left hQm, Finset.sum_range_succ,
      ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => dSeq_nonneg hρ hc (j + 1)) (dSeq_nonneg hρ hc (m + 1))]
    exact add_le_add ih hD1

/-- The second-half means of the two components of the joint path of `m ≤ 2b` steps from `(y, 0, 0, 0)` twice:
`E ‖S_m/b - S'_m/b‖^r ≤ Σ_{j<m} c_j/((1 - ρ) b)`. -/
theorem coupleRF_lintegral_out_le (hr : 1 ≤ r) (hX : Measurable fun p : StState E × Ξ => X p.1 p.2)
    (hX' : Measurable fun p : (StState E × StState E) × Ξ => X' p.1.1 p.1.2 p.2) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hc : ∀ k, 0 ≤ c k) (hS : CStepHypRF r X X' μ ρ c) (hb : 0 < b) (y : E) {m : ℕ} (hm : m ≤ 2 * b) :
    ∫⁻ ω, ENNReal.ofReal (‖(b : ℝ)⁻¹ • (pathMap (coupleRF_joint r b X X') m (stageInit y, stageInit y, 0) ω).1.2.2.1 -
        (b : ℝ)⁻¹ • (pathMap (coupleRF_joint r b X X') m (stageInit y, stageInit y, 0) ω).2.1.2.2.1‖ ^ r)
        ∂(Measure.pi fun k : Fin m => μ k) ≤
      ENNReal.ofReal ((∑ j ∈ Finset.range m, c j) / ((1 - ρ) * b)) := by
  set q0 : JState E := (stageInit y, stageInit y, 0)
  have hr0 : r ≠ 0 := by omega
  have hq0 : coupleR_inv r b q0 := by
    refine ⟨rfl, rfl, le_refl _, ?_⟩
    simp [q0, stageInit, hr0]
  have hbR : (0 : ℝ) < b := Nat.cast_pos.2 hb
  have hpt : ∀ ω : Fin m → Ξ,
      ENNReal.ofReal (‖(b : ℝ)⁻¹ • (pathMap (coupleRF_joint r b X X') m q0 ω).1.2.2.1 -
        (b : ℝ)⁻¹ • (pathMap (coupleRF_joint r b X X') m q0 ω).2.1.2.2.1‖ ^ r) ≤
      ENNReal.ofReal ((b : ℝ)⁻¹) * ENNReal.ofReal ((pathMap (coupleRF_joint r b X X') m q0 ω).2.2) := by
    intro ω
    have hinv := pathMap_inv (coupleRF_joint r b X X') (fun q ξ hq => coupleRF_inv_step r b X X' hr q ξ hq) m q0 ω
      hq0
    have hcnt : (pathMap (coupleRF_joint r b X X') m q0 ω).1.2.2.2 - b ≤ b := by
      rw [coupleRF_pathMap_count]
      show 0 + m - b ≤ b
      omega
    have hΔ := hinv.2.2.2
    have hQ := hinv.2.2.1
    have hΔ' : ‖(pathMap (coupleRF_joint r b X X') m q0 ω).1.2.2.1 -
        (pathMap (coupleRF_joint r b X X') m q0 ω).2.1.2.2.1‖ ^ r ≤
        (b : ℝ) ^ (r - 1) * (pathMap (coupleRF_joint r b X X') m q0 ω).2.2 :=
      hΔ.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hcnt) _) hQ)
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hbR.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, abs_inv, abs_of_pos hbR]
    have hpow : (0 : ℝ) ≤ ((b : ℝ)⁻¹) ^ r := by positivity
    refine (mul_le_mul_of_nonneg_left hΔ' hpow).trans (le_of_eq ?_)
    rw [← mul_assoc, coupleR_inv_pow_mul hr hbR]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hG := coupleRF_lintegral_ghost_le r b μ hr hX hX' hρ hc hS q0 hq0 rfl rfl m
  have hsum := dSeq_sum_le hρ hc m
  have h1ρ : 0 < 1 - ρ := by linarith
  have hA : ∑ j ∈ Finset.range m, dSeq ρ c (j + 1) ≤ (∑ j ∈ Finset.range m, c j) / (1 - ρ) := by
    rw [le_div_iff₀ h1ρ, mul_comm]; exact hsum
  calc ENNReal.ofReal ((b : ℝ)⁻¹) * ∫⁻ ω, ENNReal.ofReal (pathMap (coupleRF_joint r b X X') m q0 ω).2.2
        ∂(Measure.pi fun k : Fin m => μ k)
      ≤ ENNReal.ofReal ((b : ℝ)⁻¹) * ENNReal.ofReal ((∑ j ∈ Finset.range m, c j) / (1 - ρ)) :=
        mul_le_mul_right (hG.trans (ENNReal.ofReal_le_ofReal hA)) _
    _ = ENNReal.ofReal ((∑ j ∈ Finset.range m, c j) / ((1 - ρ) * b)) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hbR.le)]
        congr 1
        field_simp

end Couple

end

end BcoDim.Stage.Mom
