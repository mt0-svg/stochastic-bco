/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Model.Near.Step
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.TotallySplit

@[expose] public section

/-!
# The leader core: the mean play of a learner

Lemma 7.2 of the paper and Lemma 7.6 of the paper run a
learner `B` for `T` rounds on a loss `φ ∈ LossB D` and keep the mean `q̄` of its physical plays; by Jensen's
inequality the excess of `φ` at `q̄` is at most the mean excess of the plays, so its expectation is at most the
expected regret of the first `T` plays over `T`.

* `runMean B T`: `B` run for exactly `T` rounds (after its halt it plays its output, as `Machine.playPt`), the sum of
  the points `retr x_t` carried in the state; the output is `q̄ = T⁻¹ Σ_{t < T} retr x_t`.
* `runMean_traj`, `runMean_final`: along a run, the learner's state is that of a run of `B`.
* its expected bill is the bill of the first `T` plays of `B`.
* `E (φ(q̄) - min φ)` is at most the expected loss of the first `T` plays, divided by `T`.
* `runMean_ecostN`, `runMean_lintegral_excessN`: the same under any noise sequence `N`, with `elvalN`.
-/

open MeasureTheory ProbabilityTheory Real Set Metric
open scoped ENNReal

namespace BcoDim.Oct30.Count

variable {D : ℕ} {ι : Type} [MeasurableSpace ι]

/-- The step of `runMean`: the learner steps unless halted, the counter moves, the point played is added. -/
noncomputable def rmStep (B : Machine (Euc D) ι (Euc D)) (s : B.S × ℕ × Euc D) (y : ℝ) : B.S × ℕ × Euc D := by
  classical
  exact ((if s.1 ∈ B.halt then s.1 else B.step s.1 y), s.2.1 + 1, s.2.2 + retr (B.playPt s.1))

lemma measurable_rmStep (B : Machine (Euc D) ι (Euc D)) :
    Measurable fun p : (B.S × ℕ × Euc D) × ℝ => rmStep B p.1 p.2 := by
  classical
  unfold rmStep
  have h1 : Measurable fun p : (B.S × ℕ × Euc D) × ℝ => p.1.1 := measurable_fst.comp measurable_fst
  have hstep : Measurable fun p : (B.S × ℕ × Euc D) × ℝ => B.step p.1.1 p.2 :=
    B.measurable_step.comp (h1.prodMk measurable_snd)
  have hite : Measurable fun p : (B.S × ℕ × Euc D) × ℝ =>
      (if p.1.1 ∈ B.halt then p.1.1 else B.step p.1.1 p.2) :=
    Measurable.ite (h1 B.measurableSet_halt) h1 hstep
  have hc : Measurable fun p : (B.S × ℕ × Euc D) × ℝ => p.1.2.1 + 1 :=
    (measurable_of_countable (fun n : ℕ => n + 1)).comp
      (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have hr : Measurable fun p : (B.S × ℕ × Euc D) × ℝ => retr (B.playPt p.1.1) :=
    ((continuous_retr (D := D)).measurable.comp B.measurable_playPt).comp h1
  have hsum : Measurable fun p : (B.S × ℕ × Euc D) × ℝ => p.1.2.2 + retr (B.playPt p.1.1) :=
    (measurable_snd.comp (measurable_snd.comp measurable_fst)).add hr
  exact hite.prodMk (hc.prodMk hsum)

lemma rm_feed_count (B : Machine (Euc D) ι (Euc D)) (T : ℕ) (s : B.S × ℕ × Euc D) (hs : s.2.1 = 0)
    (y : ℕ → ℝ) : ∀ t, (feed (rmStep B) {s : B.S × ℕ × Euc D | T ≤ s.2.1} s y t).2.1 = min t T
  | 0 => by show s.2.1 = min 0 T; rw [hs, Nat.zero_min]
  | t + 1 => by
    have ih := rm_feed_count B T s hs y t
    by_cases h : feed (rmStep B) {s : B.S × ℕ × Euc D | T ≤ s.2.1} s y t ∈ {s : B.S × ℕ × Euc D | T ≤ s.2.1}
    · rw [feed_succ_of_mem h, ih]
      have h' : T ≤ min t T := ih ▸ h
      omega
    · rw [feed_succ_of_not_mem h]
      have h' : ¬ T ≤ min t T := ih ▸ h
      show (feed (rmStep B) {s : B.S × ℕ × Euc D | T ≤ s.2.1} s y t).2.1 + 1 = _
      rw [ih]
      omega

/-- The learner `B` run for exactly `T` rounds, returning the mean of its physical points. -/
@[reducible] noncomputable def runMean (B : Machine (Euc D) ι (Euc D)) (T : ℕ) : Machine (Euc D) ι (Euc D) where
  S := B.S × ℕ × Euc D
  Ω := B.Ω
  μ := B.μ
  init i ω := (B.init i ω, 0, 0)
  act s := B.playPt s.1
  step := rmStep B
  halt := {s | T ≤ s.2.1}
  out s := (T : ℝ)⁻¹ • s.2.2
  bound := T
  measurable_init := B.measurable_init.prodMk measurable_const
  measurable_act := B.measurable_playPt.comp measurable_fst
  measurable_step := measurable_rmStep B
  measurableSet_halt := (measurable_fst.comp measurable_snd) (MeasurableSet.of_discrete : MeasurableSet (Ici T))
  measurable_out := by fun_prop
  halts i ω y := by
    show T ≤ (feed (rmStep B) {s : B.S × ℕ × Euc D | T ≤ s.2.1} (B.init i ω, 0, 0) y T).2.1
    rw [rm_feed_count B T _ rfl y T, min_self]

variable (B : Machine (Euc D) ι (Euc D)) (T : ℕ) {ℓ : Euc D → ℝ} {b : Euc D → ENNReal}

/-- Along a run of `runMean`, the learner's state is that of a run of `B`, and the sum holds its points. -/
lemma runMean_traj (s : B.S) (z : ℕ → ℝ) : ∀ t, t ≤ T →
    (runMean B T).traj ℓ (s, 0, 0) z t =
      (B.traj ℓ s z t, t, ∑ u ∈ Finset.range t, retr (B.playPt (B.traj ℓ s z u)))
  | 0, _ => by simp [Machine.traj]
  | t + 1, ht => by
    have ih := runMean_traj s z t (by omega)
    have hnot : (runMean B T).traj ℓ (s, 0, 0) z t ∉ (runMean B T).halt := by
      rw [ih]
      show ¬ T ≤ t
      omega
    rw [Machine.traj_succ_of_not_mem hnot, ih]
    show rmStep B (B.traj ℓ s z t, t, ∑ u ∈ Finset.range t, retr (B.playPt (B.traj ℓ s z u)))
      (ℓ (B.playPt (B.traj ℓ s z t)) + z t) = _
    unfold rmStep
    rw [Finset.sum_range_succ]
    by_cases hb : B.traj ℓ s z t ∈ B.halt
    · rw [ite_eq_left hb, Machine.traj_succ_of_mem hb]
    · rw [ite_eq_right hb, Machine.traj_succ_of_not_mem hb, Machine.playPt_of_not_mem B hb]

lemma runMean_final (s : B.S) (z : ℕ → ℝ) :
    (runMean B T).final ℓ (s, 0, 0) z =
      (B.traj ℓ s z T, T, ∑ u ∈ Finset.range T, retr (B.playPt (B.traj ℓ s z u))) :=
  runMean_traj B T s z T le_rfl

/-- The bill of a run of `runMean` is that of the first `T` plays of `B`. -/
lemma runMean_cost (s : B.S) (z : ℕ → ℝ) : (runMean B T).cost ℓ b (s, 0, 0) z = B.playN ℓ b T s z := by
  unfold Machine.cost Machine.playN
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t < T := Finset.mem_range.1 ht
  rw [runMean_traj B T s z t ht'.le]
  have hm : ((B.traj ℓ s z t, t, ∑ u ∈ Finset.range t, retr (B.playPt (B.traj ℓ s z u))) :
      (runMean B T).S) ∈ (runMean B T).haltᶜ := fun h => absurd (show T ≤ t from h) (by omega)
  rw [Set.indicator_of_mem hm]

/-- The output of a run: the mean of the physical points of the first `T` plays of `B`. -/
lemma runMean_out (s : B.S) (z : ℕ → ℝ) :
    (runMean B T).out ((runMean B T).final ℓ (s, 0, 0) z) =
      (T : ℝ)⁻¹ • ∑ u ∈ Finset.range T, retr (B.playPt (B.traj ℓ s z u)) := by
  rw [runMean_final]

/-- Jensen's inequality for the mean of `T` points of the unit ball. -/
lemma excess_mean_le {φ : Euc D → ℝ} (hφ : φ ∈ LossB D) (hT : 1 ≤ T) (p : ℕ → Euc D) :
    excess φ ((T : ℝ)⁻¹ • ∑ u ∈ Finset.range T, retr (p u)) ≤
      (T : ℝ)⁻¹ * ∑ u ∈ Finset.range T, excess φ (p u) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hw1 : ∑ _u ∈ Finset.range T, (T : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hT0.ne']
  have hmem : (T : ℝ)⁻¹ • ∑ u ∈ Finset.range T, retr (p u) ∈ closedBall (0 : Euc D) 1 := by
    rw [Finset.smul_sum]
    exact (convex_closedBall (0 : Euc D) 1).sum_mem (fun _ _ => inv_nonneg.2 hT0.le) hw1
      (fun u _ => retr_mem (p u))
  have hJ := hφ.1.map_sum_le (t := Finset.range T) (w := fun _ => (T : ℝ)⁻¹) (p := fun u => retr (p u))
    (fun _ _ => inv_nonneg.2 hT0.le) hw1 (fun u _ => retr_mem (p u))
  simp only [smul_eq_mul] at hJ
  rw [← Finset.smul_sum, ← Finset.mul_sum] at hJ
  unfold excess
  rw [retr_of_norm_le (mem_closedBall_zero_iff.1 hmem), Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hT0.ne', one_mul]
  linarith

lemma measurable_playN_init (hℓ : Measurable ℓ) (hb : Measurable b) (i : ι) :
    Measurable fun p : B.Ω × (ℕ → ℝ) => B.playN ℓ b T (B.init i p.1) p.2 :=
  (B.measurable_playN hℓ hb T).comp ((B.measurable_init.comp (measurable_const.prodMk measurable_fst)).prodMk
    measurable_snd)

/-! ### Under a noise sequence -/

lemma lintegral_playN_initN (hℓ : Measurable ℓ) (hb : Measurable b) (N : NoiseSeq) (i : ι) :
    ∫⁻ p, B.playN ℓ b T (B.init i p.1) p.2 ∂B.PN N = B.elvalN N ℓ b T i := by
  unfold Machine.elvalN Machine.lvalN Machine.PN
  exact lintegral_prod _ (measurable_playN_init B T hℓ hb i).aemeasurable

/-- The expected bill of `runMean` under `N` is the expected bill of the first `T` plays of `B` under `N`. -/
theorem runMean_ecostN (hℓ : Measurable ℓ) (hb : Measurable b) (N : NoiseSeq) (i : ι) :
    (runMean B T).ecostN N ℓ b i = B.elvalN N ℓ b T i := by
  rw [← lintegral_playN_initN B T hℓ hb N i]
  exact lintegral_congr fun p => runMean_cost B T _ _

lemma lintegral_out_final_leN {g : Euc D → ENNReal} (hg : Measurable g) (hℓ : Measurable ℓ) (hb : Measurable b)
    (N : NoiseSeq) (i : ι) (c : ENNReal)
    (hpt : ∀ (s : B.S) (z : ℕ → ℝ), g ((runMean B T).out ((runMean B T).final ℓ (s, 0, 0) z)) ≤
      c * B.playN ℓ b T s z) :
    ∫⁻ q, g q ∂((runMean B T).olawN N ℓ i) ≤ c * B.elvalN N ℓ b T i := by
  unfold Machine.olawN
  rw [lintegral_map hg ((runMean B T).measurable_out_final hℓ i), ← lintegral_playN_initN B T hℓ hb N i,
    ← lintegral_const_mul _ (measurable_playN_init B T hℓ hb i)]
  exact lintegral_mono fun p => hpt _ _

/-- **The mean play** under `N`: the expected excess of `φ` at the output of `runMean` is at most the expected
regret of the first `T` plays of `B` under `N` over `T`. -/
theorem runMean_lintegral_excessN {φ : Euc D → ℝ} (hφ : φ ∈ LossB D) (hT : 1 ≤ T) (N : NoiseSeq) (i : ι) :
    ∫⁻ q, ENNReal.ofReal (excess φ q) ∂((runMean B T).olawN N (physOracle φ) i) ≤
      (T : ℝ≥0∞)⁻¹ * B.elvalN N (physOracle φ) (physBill φ) T i := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hex : Measurable fun q => ENNReal.ofReal (excess φ q) :=
    ENNReal.measurable_ofReal.comp ((LossB.measurable_physOracle hφ).sub_const _)
  refine lintegral_out_final_leN B T hex (LossB.measurable_physOracle hφ) (LossB.measurable_physBill hφ) N i _
    fun s z => ?_
  rw [runMean_out]
  refine (ENNReal.ofReal_le_ofReal (excess_mean_le T hφ hT _)).trans ?_
  rw [ENNReal.ofReal_mul (inv_nonneg.2 hT0.le), ENNReal.ofReal_inv_of_pos hT0, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun u _ => LossB.excess_nonneg hφ _]
  rfl

end BcoDim.Oct30.Count
