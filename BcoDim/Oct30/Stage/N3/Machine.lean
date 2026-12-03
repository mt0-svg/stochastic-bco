/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Stage.BatchUla.Machine
public import BcoDim.Oct30.Stage.N3.Stat
public import BcoDim.Oct30.Interfaces.Stage.AntiConc
public import BcoDim.Oct30.Interfaces.Stage.BatchUla
public import BcoDim.Oct30.Model.FixedRead
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ReduceModChar
public import Std.Tactic.BVDecide.Normalize.Bool

@[expose] public section

/-!
# The calibrated stage as a machine (class N3)

The stage of Algorithm 5.4 of the paper, with the fair-coin choice of the calibration pairs. Step `m` reads
`4 B₀` rounds in `B₀` blocks of four; the seed of the step is a coin per block, `B₀` directions
`W_i = V (castSucc i)` and a padding direction `Ξ = V (last B₀)`, all fresh (`seedLaw`). In block `i`, the coin
`c i = true` plays `c + x + s W_i, c + x - s W_i, c + x, c + x`, the coin `false` plays
`c + x, c + x, c + x + s W_i, c + x - s W_i` (`stepPtN`). The read difference of the stage pair is
`pairD (c i) i H`, that of the calibration pair `pairD (!c i) i H`, which is the noise difference alone.

With `h' = h/2` (the step `η/2`), `a' = 1/(2 T_B) = h'/γ` and `P = padP B₀ c H`, the point moves to
`x' = (1 - a') x - h' ĝ + (η κ/4)(2 B₀ P)^{1/2} Ξ`, `ĝ = (1/B₀) Σ_i (κ/2) pairD (c i) i H W_i` (`stepXN`); the
padding keeps the temperature `ν = (η/2) κ²/2` of the record. The stage runs `2 M ⌈2T/B₀⌉` steps (`nstepsN`)
and outputs the mean of the second half. It plays `8 M B₀ ⌈2T/B₀⌉ ≤ 4 stagePlays P` times
(`stageN_bound_le`).
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Oct30.Stage.N3

open BcoDim.Oct30 BcoDim.Oct30.Count BcoDim.Oct30.Machine BcoDim.Oct30.Stage

noncomputable section

/-- The batches of a relaxation time at the step `h/2`: `⌈2T/B₀⌉`. -/
def nbN (P : OctParams) : ℕ := ⌈2 * P.T / P.B0⌉₊

/-- The burn-in, `M ⌈2T/B₀⌉` steps. -/
def burnN (P : OctParams) : ℕ := P.M * nbN P

/-- The steps of a stage, `2 M ⌈2T/B₀⌉`. -/
def nstepsN (P : OctParams) : ℕ := 2 * burnN P

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The seed of a step: a coin per block and `B₀ + 1` directions. -/
abbrev SeedN (E : Type) (B : ℕ) := (Fin B → Bool) × (Fin (B + 1) → E)

variable (E) in
/-- The law of the seed of a step: fair coins and independent standard Gaussians. -/
def seedLaw (B : ℕ) : Measure (SeedN E B) := (coins B).prod (Measure.pi fun _ : Fin (B + 1) => stdGaussian E)

instance (B : ℕ) : IsProbabilityMeasure (seedLaw E B) := by unfold seedLaw; infer_instance

/-- The coin of block `i`, `true` past the blocks. -/
def coinOf {B : ℕ} (c : Fin B → Bool) (i : ℕ) : Bool := if h : i < B then c ⟨i, h⟩ else true

theorem coinOf_fin {B : ℕ} (c : Fin B → Bool) (i : Fin B) : coinOf c i = c i := by
  simp only [coinOf, i.2, ↓reduceDIte]

/-- The sign of play `r` of a block whose coin is `b`: `±1` on the stage pair, `0` on the calibration pair. -/
def playSgn : Bool → ℕ → ℝ
  | true, 0 => 1
  | true, 1 => -1
  | false, 2 => 1
  | false, 3 => -1
  | _, _ => 0

/-- Play `t` of a step: `c + x + σ s W_{t/4}`, with `σ = playSgn (coin of block t/4) (t mod 4)`. -/
def stepPtN (P : OctParams) (t : ℕ) (q : StState E × SeedN E P.B0) : E :=
  q.1.1 + q.1.2.1 + (playSgn (coinOf q.2.1 (t / 4)) (t % 4) * P.s) • dirOf q.2.2 (t / 4)

theorem measurable_stepPtN (P : OctParams) (t : ℕ) : Measurable (stepPtN (E := E) P t) := by
  have hc : Measurable fun q : StState E × SeedN E P.B0 => playSgn (coinOf q.2.1 (t / 4)) (t % 4) * P.s :=
    (measurable_of_countable (fun c : Fin P.B0 → Bool => playSgn (coinOf c (t / 4)) (t % 4) * P.s)).comp
      (measurable_fst.comp measurable_snd)
  exact ((measurable_fst.comp measurable_fst).add (measurable_fst.comp (measurable_snd.comp measurable_fst))).add
    (hc.smul ((measurable_dirOf _).comp (measurable_snd.comp measurable_snd)))

/-- A function of the coins and of a second argument, measurable in the second for each choice of the coins,
is measurable. -/
theorem measurable_of_coins {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {B : ℕ}
    {f : α → Fin B → Bool} (hf : Measurable f) {g : (Fin B → Bool) → α → β} (hg : ∀ c, Measurable (g c)) :
    Measurable fun a => g (f a) a :=
  (measurable_from_prod_countable_right (f := fun p : (Fin B → Bool) × α => g p.1 p.2) hg).comp
    (hf.prodMk measurable_id)

/-- The batch gradient estimate `(1/B₀) Σ_i (κ/2) D_i W_i`, `D_i` the read difference of the stage pair of
block `i`. -/
def batchGradN (P : OctParams) (c : Fin P.B0 → Bool) (V : Fin (P.B0 + 1) → E) (H : ℕ → ℝ) : E :=
  (P.B0 : ℝ)⁻¹ • ∑ i : Fin P.B0, (P.κ / 2 * pairD (c i) i H) • V i.castSucc

/-- The point after a step: `(1 - 1/(2 T_B)) x - (h/2) ĝ + (η κ/4)(2 B₀ P)^{1/2} Ξ`. -/
def stepXN (P : OctParams) (q : StState E × SeedN E P.B0) (H : ℕ → ℝ) : E :=
  (1 - (2 * P.TB)⁻¹) • q.1.2.1 - (P.h / 2) • batchGradN P q.2.1 q.2.2 H +
    (P.η * P.κ / 4 * Real.sqrt (2 * P.B0 * padP P.B0 q.2.1 H)) • q.2.2 (Fin.last P.B0)

/-- One step: the new point, the second-half sum (the new point is added from step `M ⌈2T/B₀⌉` on), the
count. -/
def stepNextN (P : OctParams) (q : StState E × SeedN E P.B0) (H : ℕ → ℝ) : StState E :=
  (q.1.1, stepXN P q H, q.1.2.2.1 + (if burnN P ≤ q.1.2.2.2 then stepXN P q H else 0), q.1.2.2.2 + 1)

theorem measurable_stepXN (P : OctParams) :
    Measurable fun p : (StState E × SeedN E P.B0) × (ℕ → ℝ) => stepXN P p.1 p.2 := by
  refine measurable_of_coins (f := fun p : (StState E × SeedN E P.B0) × (ℕ → ℝ) => p.1.2.1)
    (g := fun c p => (1 - (2 * P.TB)⁻¹) • p.1.1.2.1 - (P.h / 2) • batchGradN P c p.1.2.2 p.2 +
      (P.η * P.κ / 4 * Real.sqrt (2 * P.B0 * padP P.B0 c p.2)) • p.1.2.2 (Fin.last P.B0))
    (measurable_fst.comp (measurable_snd.comp measurable_fst)) fun c => ?_
  have hV : Measurable fun p : (StState E × SeedN E P.B0) × (ℕ → ℝ) => p.1.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hH : Measurable fun p : (StState E × SeedN E P.B0) × (ℕ → ℝ) => p.2 := measurable_snd
  have hx : Measurable fun p : (StState E × SeedN E P.B0) × (ℕ → ℝ) => p.1.1.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
  have hg : Measurable fun p : (StState E × SeedN E P.B0) × (ℕ → ℝ) => batchGradN P c p.1.2.2 p.2 := by
    unfold batchGradN
    refine Measurable.const_smul (Finset.measurable_sum _ fun i _ => ?_) _
    exact (measurable_const.mul ((measurable_pairD _ _).comp hH)).smul ((measurable_pi_apply _).comp hV)
  have hp : Measurable fun p : (StState E × SeedN E P.B0) × (ℕ → ℝ) => padP P.B0 c p.2 :=
    (measurable_padP P.B0 c).comp hH
  exact ((hx.const_smul _).sub (hg.const_smul _)).add
    ((measurable_const.mul ((measurable_const.mul hp).sqrt)).smul ((measurable_pi_apply _).comp hV))

theorem measurable_stepNextN (P : OctParams) :
    Measurable fun p : (StState E × SeedN E P.B0) × (ℕ → ℝ) => stepNextN P p.1 p.2 := by
  unfold stepNextN
  have hk : Measurable fun p : (StState E × SeedN E P.B0) × (ℕ → ℝ) => p.1.1.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))
  have hS : Measurable fun p : (StState E × SeedN E P.B0) × (ℕ → ℝ) => p.1.1.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))
  have hset : MeasurableSet {p : (StState E × SeedN E P.B0) × (ℕ → ℝ) | burnN P ≤ p.1.1.2.2.2} :=
    hk (MeasurableSet.of_discrete (s := {k : ℕ | burnN P ≤ k}))
  exact (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
    ((measurable_stepXN P).prodMk ((hS.add (Measurable.ite hset (measurable_stepXN P) measurable_const)).prodMk
      (hk.add_const 1)))

/-- One step of the calibrated stage: `4 B₀` reads, then `stepNextN`. -/
def stageStepN (P : OctParams) : Machine E (StState E) (StState E) :=
  fixedRead (seedLaw E P.B0) (4 * P.B0) (measurable_stepPtN P) (measurable_stepNextN P)

/-- The output of a stage: the second-half mean `x̄ = S/(M ⌈2T/B₀⌉)`. -/
def stageOutN (P : OctParams) (q : StState E) : E := ((burnN P : ℝ))⁻¹ • q.2.2.1

omit [FiniteDimensional ℝ E] in
theorem measurable_stageOutN (P : OctParams) : Measurable (stageOutN (E := E) P) :=
  (measurable_fst.comp (measurable_snd.comp measurable_snd)).const_smul _

/-- The calibrated stage: `nstepsN P` steps from `(y, 0, 0, 0)`, then the second-half mean. -/
def stageN (P : OctParams) : Machine E E E :=
  andThen (pure stageInit measurable_stageInit)
    (andThen (iter (stageStepN P) (nstepsN P)) (pure (stageOutN P) (measurable_stageOutN P)))

theorem stageN_bound (P : OctParams) : (stageN (E := E) P).bound = nstepsN P * (4 * P.B0) := by
  show 0 + ((iter (stageStepN (E := E) P) (nstepsN P)).bound + 0) = _
  rw [Nat.zero_add, Nat.add_zero, bound_iter]
  rfl

/-- The plays of the calibrated stage: `8 M B₀ ⌈2T/B₀⌉ ≤ 16 M (⌈T⌉ + B₀) = stagePlaysN P`. -/
theorem stageN_bound_le (P : OctParams) : (stageN (E := E) P).bound ≤ stagePlaysN P := by
  rw [stageN_bound]
  unfold nstepsN burnN stagePlaysN stagePlays
  have key : P.B0 * nbN P ≤ 2 * ⌈P.T⌉₊ + P.B0 := by
    unfold nbN
    rcases Nat.eq_zero_or_pos P.B0 with h0 | hpos
    · rw [h0, zero_mul]
      exact Nat.zero_le _
    · have hB : (0 : ℝ) < P.B0 := by exact_mod_cast hpos
      have h1 : (P.B0 : ℝ) * ⌈2 * P.T / P.B0⌉₊ < 2 * ⌈P.T⌉₊ + P.B0 := by
        rcases le_or_gt (2 * P.T / P.B0) 0 with hT | hT
        · rw [Nat.ceil_eq_zero.mpr hT]
          push_cast
          rw [mul_zero]
          positivity
        · have hc := Nat.ceil_lt_add_one hT.le
          have hT' : P.T ≤ ⌈P.T⌉₊ := Nat.le_ceil _
          calc (P.B0 : ℝ) * ⌈2 * P.T / P.B0⌉₊ < P.B0 * (2 * P.T / P.B0 + 1) := mul_lt_mul_of_pos_left hc hB
            _ = 2 * P.T + P.B0 := by field_simp
            _ ≤ 2 * ⌈P.T⌉₊ + P.B0 := by linarith
      exact_mod_cast h1.le
  calc 2 * (P.M * nbN P) * (4 * P.B0) = 8 * P.M * (P.B0 * nbN P) := by ring
    _ ≤ 8 * P.M * (2 * ⌈P.T⌉₊ + P.B0) := Nat.mul_le_mul_left _ key
    _ ≤ 4 * (4 * P.M * (⌈P.T⌉₊ + P.B0)) := by nlinarith [Nat.zero_le (P.M * P.B0)]

/-! ### The reads of a step -/

section Hist

variable (P : OctParams) (φ : E → ℝ) (q : StState E) (c : Fin P.B0 → Bool) (V : Fin (P.B0 + 1) → E)
  (z : ℕ → ℝ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem stepHistN (i : Fin P.B0) {r : ℕ} (hr : r < 4) :
    fixedHist φ (stepPtN P) (4 * P.B0) (q, (c, V)) z (4 * i + r) =
      φ (q.1 + q.2.1 + (playSgn (c i) r * P.s) • V i.castSucc) + z (4 * i + r) := by
  have hlt : 4 * (i : ℕ) + r < 4 * P.B0 := by omega
  have hd : (4 * (i : ℕ) + r) / 4 = i := by omega
  have hm : (4 * (i : ℕ) + r) % 4 = r := by omega
  have hV : dirOf V (i : ℕ) = V i.castSucc := by
    have : (i : ℕ) < P.B0 + 1 := by omega
    simp only [dirOf, this, ↓reduceDIte]
    rfl
  simp only [fixedHist, hlt, ↓reduceIte, stepPtN, hd, hm, coinOf_fin, hV]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The read difference of the stage pair of block `i`: the antithetic difference plus the noise
difference. -/
theorem pairD_stage_hist (i : Fin P.B0) :
    pairD (c i) i (fixedHist φ (stepPtN P) (4 * P.B0) (q, (c, V)) z) =
      φ (q.1 + q.2.1 + P.s • V i.castSucc) - φ (q.1 + q.2.1 - P.s • V i.castSucc) + pairD (c i) i z := by
  rcases hci : c i with _ | _
  · simp only [pairD]
    rw [stepHistN P φ q c V z i (by norm_num : 2 < 4), stepHistN P φ q c V z i (by norm_num : 3 < 4), hci]
    simp only [playSgn, one_mul, neg_one_mul, neg_smul, ← sub_eq_add_neg]
    ring
  · simp only [pairD]
    rw [show 4 * (i : ℕ) = 4 * i + 0 from rfl, stepHistN P φ q c V z i (by norm_num : 0 < 4),
      stepHistN P φ q c V z i (by norm_num : 1 < 4), hci]
    simp only [playSgn, one_mul, neg_one_mul, neg_smul, ← sub_eq_add_neg, add_zero]
    ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The read difference of the calibration pair of block `i` is the noise difference. -/
theorem pairD_cal_hist (i : Fin P.B0) :
    pairD (!c i) i (fixedHist φ (stepPtN P) (4 * P.B0) (q, (c, V)) z) = pairD (!c i) i z := by
  rcases hci : c i with _ | _
  · simp only [Bool.not_false, pairD]
    rw [show 4 * (i : ℕ) = 4 * i + 0 from rfl, stepHistN P φ q c V z i (by norm_num : 0 < 4),
      stepHistN P φ q c V z i (by norm_num : 1 < 4), hci]
    simp only [playSgn, zero_mul, zero_smul, add_zero]
    ring
  · simp only [Bool.not_true, pairD]
    rw [stepHistN P φ q c V z i (by norm_num : 2 < 4), stepHistN P φ q c V z i (by norm_num : 3 < 4), hci]
    simp only [playSgn, zero_mul, zero_smul, add_zero]
    ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem padP_hist :
    padP P.B0 c (fixedHist φ (stepPtN P) (4 * P.B0) (q, (c, V)) z) = padP P.B0 c z := by
  unfold padP sqSum
  simp_rw [pairD_cal_hist P φ q c V z]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The point after a step in closed form: `x' - w = v - Σ_i ζ_i u_i + p Ξ`, with `ζ_i = pairD (c i) i z`
the noise of the stage pair of block `i`, `v = (1 - a')x - w - (h'/B₀) Σ_i X(W_i)`, `u_i = (h' κ/(2B₀)) W_i`
and `p = (η κ/4)(2 B₀ padP)^{1/2}`. -/
theorem stepXN_sub_eq (w : E) :
    stepXN P (q, (c, V)) (fixedHist φ (stepPtN P) (4 * P.B0) (q, (c, V)) z) - w =
      ((1 - (2 * P.TB)⁻¹) • q.2.1 - w - (P.h / 2 / P.B0) • ∑ i : Fin P.B0, pairEst P φ (q.1 + q.2.1) (V i.castSucc)) -
        ∑ i : Fin P.B0, pairD (c i) i z • ((P.h / 2 * P.κ / (2 * P.B0)) • V i.castSucc) +
        (P.η * P.κ / 4 * Real.sqrt (2 * P.B0 * padP P.B0 c z)) • V (Fin.last P.B0) := by
  have hsum : ∑ i : Fin P.B0, (P.h / 2 * (P.B0 : ℝ)⁻¹) • ((P.κ / 2 *
      pairD (c i) i (fixedHist φ (stepPtN P) (4 * P.B0) (q, (c, V)) z)) • V i.castSucc) =
      (P.h / 2 / P.B0) • ∑ i : Fin P.B0, pairEst P φ (q.1 + q.2.1) (V i.castSucc) +
        ∑ i : Fin P.B0, pairD (c i) i z • ((P.h / 2 * P.κ / (2 * P.B0)) • V i.castSucc) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pairD_stage_hist]
    unfold pairEst
    rw [smul_smul, smul_smul, smul_smul, ← add_smul]
    congr 1
    ring
  unfold stepXN batchGradN
  simp only
  rw [padP_hist, smul_smul, Finset.smul_sum, hsum]
  abel

end Hist

end

end BcoDim.Oct30.Stage.N3
