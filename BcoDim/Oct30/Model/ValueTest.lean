/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Model.Screen

@[expose] public section

/-!
# The value test: one point against two levels, by batches that stop as soon as they decide

The value tests of Lemma 7.2 of the paper (c) and of Lemma 7.7 of the paper (a):
the point `x = px i` is read in batches, level `k ≤ L` reading it `n k` times; after level `k` the test
accepts if the mean of the level plus its half-width `w k` is below `hi`, rejects if the mean minus `w k` is above
`lo`, and otherwise goes on; after the last level it accepts exactly when the mean plus `w L` is below `hi`. The test
stops reading as soon as it decides, so a point far from the band `[lo, hi]` costs only the first levels.

* on the event `Good` that the noise mean of every level is within its half-width, an
  accepted point has `ℓ x < hi` and a rejected one `lo ≤ ℓ x` (for `lo ≤ hi - 2 w L`);
* `Good` fails with probability at most `Σ_k 2 exp (- n k (w k)^2 / 2)`;
* level `k ≥ 1` is read only if `hi - 2 w (k - 1) ≤ ℓ x ≤ lo + 2 w (k - 1)` on `Good`, so the
  expected bill is at most `Σ_k n k b x [k = 0 or x in the band of level k - 1] + N b x P(not Good)`.

Each holds under every noise sequence `N` of the class N3 (Model/N3/Class.lean): `vtest_olawN_compl_le`,
`VTestPar.noiseOf_not_good_le` (for `N ∈ noiseN3`, with the same bound) and `vtest_ecostN_le`; the names above are
their Gaussian cases.
-/

open MeasureTheory ProbabilityTheory Real

namespace BcoDim.Oct30

/-- The parameters of a value test: the last level `L`, the number `n k` of reads of level `k`, the half-width `w k`
of its interval, and the two levels `lo` and `hi`. -/
structure VTestPar where
  /-- The last level. -/
  L : ℕ
  /-- The number of reads of each level. -/
  n : ℕ → ℕ
  /-- The half-width of the interval of each level. -/
  w : ℕ → ℝ
  /-- The level above which a point is rejected. -/
  lo : ℝ
  /-- The level below which a point is accepted. -/
  hi : ℝ

namespace VTestPar

variable (P : VTestPar)

/-- The first read of level `k`. -/
def start (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, P.n j

/-- The largest number of reads. -/
def N : ℕ := P.start (P.L + 1)

lemma start_zero : P.start 0 = 0 := Finset.sum_range_zero _

lemma start_succ (k : ℕ) : P.start (k + 1) = P.start k + P.n k := Finset.sum_range_succ _ _

lemma start_mono : Monotone P.start := fun _ _ hab =>
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hab)

lemma card_Ico_start (k : ℕ) : (Finset.Ico (P.start k) (P.start (k + 1))).card = P.n k := by
  rw [Nat.card_Ico, P.start_succ, Nat.add_sub_cancel_left]

/-- The mean of level `k` in the history `h`. -/
noncomputable def mean (k : ℕ) (h : ℕ → ℝ) : ℝ :=
  (∑ u ∈ Finset.Ico (P.start k) (P.start (k + 1)), h u) / P.n k

/-- Level `k` decides: its interval lies below `hi` or above `lo`. -/
def Stop (k : ℕ) (h : ℕ → ℝ) : Prop := P.mean k h + P.w k < P.hi ∨ P.lo < P.mean k h - P.w k

/-- After `t` reads the test has stopped: every level was read, or a completed level decided. -/
def Halted (t : ℕ) (h : ℕ → ℝ) : Prop := P.N ≤ t ∨ ∃ k ≤ P.L, P.start (k + 1) ≤ t ∧ P.Stop k h

/-- The answer: the first level that decides (the last level if none does) has its interval below `hi`. -/
def Acc (h : ℕ → ℝ) : Prop := ∃ k ≤ P.L, (∀ j < k, ¬ P.Stop j h) ∧ P.mean k h + P.w k < P.hi

/-- The answer as a boolean. -/
noncomputable def accB (h : ℕ → ℝ) : Bool := by classical exact if P.Acc h then true else false

/-- The event that the noise mean of every level is within its half-width. -/
def Good (z : ℕ → ℝ) : Prop := ∀ k ≤ P.L, |P.mean k z| ≤ P.w k

/-- Level `k` is read on the good event only if the value `v` is in its band: `k = 0`, or `v` within `2 w (k - 1)`
of the two levels in the sense `hi - 2 w (k - 1) ≤ v ≤ lo + 2 w (k - 1)`. -/
def Band (k : ℕ) (v : ℝ) : Prop := k = 0 ∨ (P.hi - 2 * P.w (k - 1) ≤ v ∧ v ≤ P.lo + 2 * P.w (k - 1))

noncomputable instance (k : ℕ) (v : ℝ) : Decidable (P.Band k v) := by
  unfold Band; infer_instance

lemma measurable_mean (k : ℕ) : Measurable (P.mean k) := by
  unfold mean
  exact (Finset.measurable_fun_sum _ fun u _ => measurable_pi_apply u).div_const _

lemma measurableSet_stop (k : ℕ) : MeasurableSet {h : ℕ → ℝ | P.Stop k h} :=
  (measurableSet_lt ((P.measurable_mean k).add measurable_const) measurable_const).union
    (measurableSet_lt measurable_const ((P.measurable_mean k).sub measurable_const))

lemma measurableSet_halted (t : ℕ) : MeasurableSet {h : ℕ → ℝ | P.Halted t h} := by
  have : {h : ℕ → ℝ | P.Halted t h} =
      {_h | P.N ≤ t} ∪ ⋃ k ∈ Finset.range (P.L + 1), {_h | P.start (k + 1) ≤ t} ∩ {h | P.Stop k h} := by
    ext h
    simp only [Halted, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range,
      exists_prop, Nat.lt_succ_iff]
  rw [this]
  exact (MeasurableSet.const _).union (Finset.measurableSet_biUnion _ fun k _ =>
    (MeasurableSet.const _).inter (P.measurableSet_stop k))

lemma measurableSet_acc : MeasurableSet {h : ℕ → ℝ | P.Acc h} := by
  have : {h : ℕ → ℝ | P.Acc h} = ⋃ k ∈ Finset.range (P.L + 1),
      ((⋂ j ∈ Finset.range k, {h | P.Stop j h}ᶜ) ∩ {h | P.mean k h + P.w k < P.hi}) := by
    ext h
    simp only [Acc, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
      Finset.mem_range, exists_prop, Nat.lt_succ_iff]
  rw [this]
  exact Finset.measurableSet_biUnion _ fun k _ =>
    (Finset.measurableSet_biInter _ fun j _ => (P.measurableSet_stop j).compl).inter
      (measurableSet_lt ((P.measurable_mean k).add measurable_const) measurable_const)

lemma measurable_accB : Measurable P.accB := by
  unfold accB
  exact Measurable.ite P.measurableSet_acc measurable_const measurable_const

/-- The halted states of the machine. -/
lemma measurableSet_haltState {Y : Type} [MeasurableSpace Y] :
    MeasurableSet {s : ℕ × (Y × (ℕ → ℝ)) | P.Halted s.1 s.2.2} := by
  have : {s : ℕ × (Y × (ℕ → ℝ)) | P.Halted s.1 s.2.2} =
      ⋃ t : ℕ, Prod.fst ⁻¹' {t} ∩ (fun s : ℕ × (Y × (ℕ → ℝ)) => s.2.2) ⁻¹' {h | P.Halted t h} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨s.1, rfl, h⟩, fun ⟨t, ht, h⟩ => by rw [ht]; exact h⟩
  rw [this]
  exact MeasurableSet.iUnion fun t => (measurable_fst (measurableSet_singleton t)).inter
    ((measurable_snd.comp measurable_snd) (P.measurableSet_halted t))

/-- A counter that advances at every step until the halt: at time `t` the state is halted or its counter is `t`. -/
lemma feed_halted_or {Y : Type} {step : ℕ × Y → ℝ → ℕ × Y} (hstep : ∀ s a, (step s a).1 = s.1 + 1)
    {H : Set (ℕ × Y)} (s₀ : Y) (y : ℕ → ℝ) : ∀ t, feed step H (0, s₀) y t ∈ H ∨ (feed step H (0, s₀) y t).1 = t
  | 0 => Or.inr rfl
  | t + 1 => by
    rcases feed_halted_or hstep s₀ y t with h | h
    · left; rw [feed_succ_of_mem h]; exact h
    · by_cases hm : feed step H (0, s₀) y t ∈ H
      · left; rw [feed_succ_of_mem hm]; exact hm
      · right; rw [feed_succ_of_not_mem hm, hstep, h]

/-! ### The noise -/

lemma mean_eq_wsum (k : ℕ) (z : ℕ → ℝ) :
    P.mean k z = ∑ t ∈ Finset.Ico (P.start k) (P.start (k + 1)), (1 / (P.n k : ℝ)) * z t := by
  unfold mean
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun t _ => by ring

/-- The good event fails with probability at most `Σ_k 2 exp (- n k (w k)^2 / 2)`, under every noise sequence of
the class N3. -/
theorem noiseOf_not_good_le {N : NoiseSeq} (hN : N ∈ noiseN3) (hn : ∀ k ≤ P.L, P.n k ≠ 0)
    (hw : ∀ k ≤ P.L, 0 ≤ P.w k) :
    noiseOf N {z | ¬ P.Good z} ≤
      ∑ k ∈ Finset.range (P.L + 1), 2 * ENNReal.ofReal (exp (-(P.n k * P.w k ^ 2) / 2)) := by
  have hsub : {z | ¬ P.Good z} ⊆ ⋃ k ∈ Finset.range (P.L + 1), {z : ℕ → ℝ | P.w k ≤ |P.mean k z|} := by
    intro z hz
    simp only [Good, Set.mem_ofPred_eq, not_forall, not_le] at hz
    obtain ⟨k, hk, hlt⟩ := hz
    exact Set.mem_biUnion (Finset.mem_range.2 (by omega)) hlt.le
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k hk => ?_))
  have hk' : k ≤ P.L := by rw [Finset.mem_range] at hk; omega
  have hn' : (P.n k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hn k hk')
  have h := noiseOf_wsum_abs hN (Finset.Ico (P.start k) (P.start (k + 1))) (fun _ => 1 / (P.n k : ℝ))
    (hw k hk')
  have hsq : ∑ t ∈ Finset.Ico (P.start k) (P.start (k + 1)), (1 / (P.n k : ℝ)) ^ 2 = 1 / (P.n k : ℝ) := by
    rw [Finset.sum_const, P.card_Ico_start, nsmul_eq_mul]
    field_simp
  rw [hsq] at h
  simp_rw [← P.mean_eq_wsum] at h
  refine h.trans (le_of_eq ?_)
  congr 3
  field_simp

end VTestPar

/-! ### The machine -/

variable {X ι β : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace β]

/-- The observations of the test of `x` before round `t`. -/
noncomputable def vHist (ℓ : X → ℝ) (x : X) (z : ℕ → ℝ) (t : ℕ) : ℕ → ℝ :=
  fun u => if u < t then ℓ x + z u else 0

/-- The value test of the point `px i`; its output is `g i a`, with `a` its answer (`true`: accepted). Its state is
the round, the input and the observations so far. -/
@[reducible] noncomputable def vtest (P : VTestPar) {px : ι → X} (hpx : Measurable px) {g : ι → Bool → β}
    (hg : Measurable fun p : ι × Bool => g p.1 p.2) : Machine X ι β where
  S := ℕ × (ι × (ℕ → ℝ))
  Ω := Unit
  μ := Measure.dirac ()
  init i _ := (0, (i, 0))
  act s := px s.2.1
  step s a := (s.1 + 1, (s.2.1, Function.update s.2.2 s.1 a))
  halt := {s | P.Halted s.1 s.2.2}
  out s := g s.2.1 (P.accB s.2.2)
  bound := P.N
  measurable_init := measurable_const.prodMk (measurable_fst.prodMk measurable_const)
  measurable_act := hpx.comp (measurable_fst.comp measurable_snd)
  measurable_step := by
    have hF : Measurable fun q : ℕ × ((ι × (ℕ → ℝ)) × ℝ) =>
        ((q.1 + 1, (q.2.1.1, Function.update q.2.1.2 q.1 q.2.2)) : ℕ × (ι × (ℕ → ℝ))) :=
      measurable_from_prod_countable_right fun t => by
        dsimp only
        have hu : Measurable fun y : (ι × (ℕ → ℝ)) × ℝ => Function.update y.1.2 t y.2 :=
          measurable_update'.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
        exact measurable_const.prodMk ((measurable_fst.comp measurable_fst).prodMk hu)
    have hG : Measurable fun p : (ℕ × (ι × (ℕ → ℝ))) × ℝ => (p.1.1, (p.1.2, p.2)) :=
      (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact hF.comp hG
  measurableSet_halt := P.measurableSet_haltState
  measurable_out := hg.comp ((measurable_fst.comp measurable_snd).prodMk
    (P.measurable_accB.comp (measurable_snd.comp measurable_snd)))
  halts := fun i _ y => by
    rcases VTestPar.feed_halted_or (Y := ι × (ℕ → ℝ)) (step := fun s a => (s.1 + 1, (s.2.1, Function.update s.2.2 s.1 a))) (fun _ _ => rfl) (i, 0) y P.N with h | h
    · exact h
    · show P.Halted _ _
      exact Or.inl h.ge

namespace Machine

section VTest

variable (P : VTestPar) {px : ι → X} (hpx : Measurable px) {g : ι → Bool → β}
  (hg : Measurable fun p : ι × Bool => g p.1 p.2) {ℓ : X → ℝ} {b : X → ENNReal}

/-- Before the test stops, its state is the round, the input and the observations so far. -/
lemma vtest_traj (i : ι) (z : ℕ → ℝ) : ∀ t, (∀ t' < t, ¬ P.Halted t' (vHist ℓ (px i) z t')) →
    (vtest P hpx hg).traj ℓ ((vtest P hpx hg).init i ()) z t = (t, (i, vHist ℓ (px i) z t))
  | 0, _ => by
    refine Prod.ext rfl (Prod.ext rfl (funext fun u => ?_))
    simp only [traj_zero, vHist, not_lt_zero, ite_false]
    rfl
  | t + 1, h => by
    have ih := vtest_traj i z t fun t' ht' => h t' (by omega)
    have hnm : (vtest P hpx hg).traj ℓ ((vtest P hpx hg).init i ()) z t ∉ (vtest P hpx hg).halt := by
      rw [ih]; exact h t (by omega)
    rw [traj_succ_of_not_mem hnm, ih]
    refine Prod.ext rfl (Prod.ext rfl (funext fun u => ?_))
    show Function.update _ t _ u = _
    unfold vHist
    rcases lt_trichotomy u t with hu | rfl | hu
    · simp only [Function.update_of_ne hu.ne, hu, show u < t + 1 by omega, ↓reduceIte]
    · simp only [Function.update_self, show u < u + 1 by omega, ↓reduceIte]
    · simp only [Function.update_of_ne (show u ≠ t by omega), show ¬ u < t by omega,
        show ¬ u < t + 1 by omega, ↓reduceIte]

omit [MeasurableSpace X] in
lemma exists_halted (x : X) (z : ℕ → ℝ) : ∃ t, P.Halted t (vHist ℓ x z t) := ⟨P.N, Or.inl le_rfl⟩

/-- The round at which the test of `x` stops on the noise `z`. -/
noncomputable def tStop (ℓ : X → ℝ) (x : X) (z : ℕ → ℝ) : ℕ := by
  classical exact Nat.find (exists_halted P (ℓ := ℓ) x z)

omit [MeasurableSpace X] in
lemma tStop_spec (x : X) (z : ℕ → ℝ) : P.Halted (tStop P ℓ x z) (vHist ℓ x z (tStop P ℓ x z)) := by
  classical
  unfold tStop
  exact Nat.find_spec (exists_halted P x z)

omit [MeasurableSpace X] in
lemma tStop_min (x : X) (z : ℕ → ℝ) {t : ℕ} (ht : t < tStop P ℓ x z) : ¬ P.Halted t (vHist ℓ x z t) := by
  classical
  unfold tStop at ht
  exact Nat.find_min (exists_halted P x z) ht

omit [MeasurableSpace X] in
lemma tStop_le (x : X) (z : ℕ → ℝ) : tStop P ℓ x z ≤ P.N := by
  classical
  unfold tStop
  exact Nat.find_min' (exists_halted P x z) (Or.inl le_rfl)

lemma vtest_traj_stop (i : ι) (z : ℕ → ℝ) :
    (vtest P hpx hg).traj ℓ ((vtest P hpx hg).init i ()) z (tStop P ℓ (px i) z) =
      (tStop P ℓ (px i) z, (i, vHist ℓ (px i) z (tStop P ℓ (px i) z))) :=
  vtest_traj P hpx hg i z _ fun _ ht' => tStop_min P (px i) z ht'

lemma vtest_traj_ge (i : ι) (z : ℕ → ℝ) {t : ℕ} (ht : tStop P ℓ (px i) z ≤ t) :
    (vtest P hpx hg).traj ℓ ((vtest P hpx hg).init i ()) z t =
      (tStop P ℓ (px i) z, (i, vHist ℓ (px i) z (tStop P ℓ (px i) z))) := by
  have hmem : (vtest P hpx hg).traj ℓ ((vtest P hpx hg).init i ()) z (tStop P ℓ (px i) z) ∈
      (vtest P hpx hg).halt := by
    rw [vtest_traj_stop]; exact tStop_spec P (px i) z
  rw [traj_stays hmem t ht, vtest_traj_stop]

/-- The bill of a run: the reads before the stop. -/
lemma vtest_cost (i : ι) (z : ℕ → ℝ) :
    (vtest P hpx hg).cost ℓ b ((vtest P hpx hg).init i ()) z =
      ∑ t ∈ Finset.range P.N, if t < tStop P ℓ (px i) z then b (px i) else 0 := by
  unfold cost
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs with ht
  · have hnm : (vtest P hpx hg).traj ℓ ((vtest P hpx hg).init i ()) z t ∈ (vtest P hpx hg).haltᶜ := by
      rw [vtest_traj P hpx hg i z t fun t' ht' => tStop_min P (px i) z (by omega)]
      exact tStop_min P (px i) z ht
    rw [Set.indicator_of_mem hnm, vtest_traj P hpx hg i z t fun t' ht' => tStop_min P (px i) z (by omega)]
  · have hm : (vtest P hpx hg).traj ℓ ((vtest P hpx hg).init i ()) z t ∈ (vtest P hpx hg).halt := by
      rw [vtest_traj_ge P hpx hg i z (not_lt.1 ht)]; exact tStop_spec P (px i) z
    rw [Set.indicator_of_notMem (fun h => absurd hm h)]

omit [MeasurableSpace X] in
/-- A completed level reads the point: its mean is the value plus the noise mean. -/
lemma mean_vHist (x : X) (z : ℕ → ℝ) {k t : ℕ} (hn : P.n k ≠ 0) (ht : P.start (k + 1) ≤ t) :
    P.mean k (vHist ℓ x z t) = ℓ x + P.mean k z := by
  unfold VTestPar.mean vHist
  rw [Finset.sum_congr rfl fun u hu => ite_eq_left (by rw [Finset.mem_Ico] at hu; omega), Finset.sum_add_distrib,
    Finset.sum_const, P.card_Ico_start, nsmul_eq_mul, add_div]
  have hn' : (P.n k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  field_simp

omit [MeasurableSpace X] in
/-- On the good event, an accepted point has value below `hi`, a rejected one at least `lo`. -/
lemma vtest_answer (hn : ∀ k ≤ P.L, P.n k ≠ 0) (hL : P.lo ≤ P.hi - 2 * P.w P.L) (x : X) {z : ℕ → ℝ}
    (hz : P.Good z) :
    (P.accB (vHist ℓ x z (tStop P ℓ x z)) = true → ℓ x < P.hi) ∧
      (P.accB (vHist ℓ x z (tStop P ℓ x z)) = false → P.lo ≤ ℓ x) := by
  classical
  set T := tStop P ℓ x z
  have hH := tStop_spec P (ℓ := ℓ) x z
  have hmean : ∀ k ≤ P.L, P.start (k + 1) ≤ T → P.mean k (vHist ℓ x z T) = ℓ x + P.mean k z :=
    fun k hk hkT => mean_vHist P x z (hn k hk) hkT
  constructor
  · intro hacc
    have hA : P.Acc (vHist ℓ x z T) := by
      unfold VTestPar.accB at hacc
      by_contra h
      rw [ite_eq_right h] at hacc
      exact absurd hacc (by decide)
    obtain ⟨k, hk, hbefore, hlt⟩ := hA
    have hkT : P.start (k + 1) ≤ T := by
      rcases hH with hN | ⟨k', hk', hst, hstop⟩
      · exact (P.start_mono (show k + 1 ≤ P.L + 1 by omega)).trans hN
      · by_cases hkk : k' < k
        · exact absurd hstop (hbefore k' hkk)
        · exact (P.start_mono (show k + 1 ≤ k' + 1 by omega)).trans hst
    rw [hmean k hk hkT] at hlt
    have := (abs_le.1 (hz k hk)).1
    linarith
  · intro hrej
    have hA : ¬ P.Acc (vHist ℓ x z T) := by
      intro h
      unfold VTestPar.accB at hrej
      rw [ite_eq_left h] at hrej
      exact absurd hrej (by decide)
    by_cases hQ : ∃ k, k ≤ P.L ∧ P.start (k + 1) ≤ T ∧ P.Stop k (vHist ℓ x z T)
    · obtain ⟨hk, hkT, hstop⟩ := Nat.find_spec hQ
      set k := Nat.find hQ
      have hbefore : ∀ j < k, ¬ P.Stop j (vHist ℓ x z T) := by
        intro j hj hs
        exact Nat.find_min hQ hj ⟨by omega, (P.start_mono (show j + 1 ≤ k + 1 by omega)).trans hkT, hs⟩
      have hnot : ¬ (P.mean k (vHist ℓ x z T) + P.w k < P.hi) := fun h => hA ⟨k, hk, hbefore, h⟩
      rcases hstop with h | h
      · exact absurd h hnot
      · rw [hmean k hk hkT] at h
        have := (abs_le.1 (hz k hk)).2
        linarith
    · have hN : P.N ≤ T := by
        rcases hH with hN | ⟨k', hk', hst, hstop⟩
        · exact hN
        · exact absurd ⟨k', hk', hst, hstop⟩ hQ
      have hLT : P.start (P.L + 1) ≤ T := hN
      have hbefore : ∀ j < P.L, ¬ P.Stop j (vHist ℓ x z T) := fun j hj hs =>
        hQ ⟨j, hj.le, (P.start_mono (show j + 1 ≤ P.L + 1 by omega)).trans hLT, hs⟩
      have hnot : ¬ (P.mean P.L (vHist ℓ x z T) + P.w P.L < P.hi) := fun h => hA ⟨P.L, le_rfl, hbefore, h⟩
      rw [hmean P.L le_rfl hLT] at hnot
      have := (abs_le.1 (hz P.L le_rfl)).2
      linarith

/-- The law of the answer under `N`: on the good event the output lies in every set that holds the outputs the
answer allows. -/
theorem vtest_olawN_compl_le (hℓ : Measurable ℓ) (hn : ∀ k ≤ P.L, P.n k ≠ 0) (hL : P.lo ≤ P.hi - 2 * P.w P.L)
    (N : NoiseSeq) (i : ι) {A : Set β} (hA : MeasurableSet A)
    (hgA : ∀ a : Bool, (a = true → ℓ (px i) < P.hi) → (a = false → P.lo ≤ ℓ (px i)) → g i a ∈ A) :
    (vtest P hpx hg).olawN N ℓ i Aᶜ ≤ noiseOf N {z | ¬ P.Good z} := by
  unfold olawN
  rw [Measure.map_apply ((vtest P hpx hg).measurable_out_final hℓ i) hA.compl]
  calc (vtest P hpx hg).PN N ((fun p => (vtest P hpx hg).out ((vtest P hpx hg).final ℓ
          ((vtest P hpx hg).init i p.1) p.2)) ⁻¹' Aᶜ)
      ≤ (vtest P hpx hg).PN N (Set.univ ×ˢ {z | ¬ P.Good z}) := by
        refine measure_mono fun p hp => ⟨trivial, fun hgood => hp ?_⟩
        have hfin : (vtest P hpx hg).final ℓ ((vtest P hpx hg).init i p.1) p.2 =
            (tStop P ℓ (px i) p.2, (i, vHist ℓ (px i) p.2 (tStop P ℓ (px i) p.2))) :=
          vtest_traj_ge P hpx hg i p.2 (tStop_le P (px i) p.2)
        show g _ _ ∈ A
        rw [hfin]
        obtain ⟨h1, h2⟩ := vtest_answer P hn hL (px i) hgood
        exact hgA _ h1 h2
    _ = noiseOf N {z | ¬ P.Good z} := by
        rw [Machine.PN, Measure.prod_prod, measure_univ, one_mul]

omit [MeasurableSpace X] in
/-- On the good event the test reads level `k` only if the value is in the band of level `k`. -/
lemma vtest_reads_good (hn : ∀ k ≤ P.L, P.n k ≠ 0) (x : X) {z : ℕ → ℝ} (hz : P.Good z) (c : ENNReal) :
    ∑ t ∈ Finset.range P.N, (if t < tStop P ℓ x z then c else 0) ≤
      ∑ k ∈ Finset.range (P.L + 1), (P.n k : ENNReal) * (if P.Band k (ℓ x) then c else 0) := by
  have hblocks := sum_Ico_blocks P.start P.start_mono (fun t => if t < tStop P ℓ x z then c else 0) (P.L + 1)
  rw [P.start_zero, ← Finset.range_eq_Ico] at hblocks
  rw [show P.N = P.start (P.L + 1) from rfl, hblocks]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' : k ≤ P.L := by rw [Finset.mem_range] at hk; omega
  by_cases hc : P.Band k (ℓ x)
  · rw [ite_eq_left hc]
    calc ∑ t ∈ Finset.Ico (P.start k) (P.start (k + 1)), (if t < tStop P ℓ x z then c else 0)
        ≤ ∑ _t ∈ Finset.Ico (P.start k) (P.start (k + 1)), c :=
          Finset.sum_le_sum fun t _ => by split_ifs <;> simp
      _ = P.n k * c := by rw [Finset.sum_const, P.card_Ico_start, nsmul_eq_mul]
  · rw [ite_eq_right hc, mul_zero]
    refine le_of_eq (Finset.sum_eq_zero fun t ht => ?_)
    refine ite_eq_right fun htT => hc ?_
    right
    rw [Finset.mem_Ico] at ht
    have hk1 : 1 ≤ k := by
      by_contra h0
      exact hc (Or.inl (by omega))
    have hnot := tStop_min P x z htT
    have hlev : P.start (k - 1 + 1) ≤ t := by rw [Nat.sub_add_cancel hk1]; exact ht.1
    have hns : ¬ P.Stop (k - 1) (vHist ℓ x z t) := fun hs => hnot (Or.inr ⟨k - 1, by omega, hlev, hs⟩)
    rw [VTestPar.Stop, mean_vHist P x z (hn (k - 1) (by omega)) hlev, not_or, not_lt, not_lt] at hns
    have := abs_le.1 (hz (k - 1) (by omega))
    constructor <;> linarith [hns.1, hns.2, this.1, this.2]

lemma vtest_ecostN (hℓ : Measurable ℓ) (hb : Measurable b) (N : NoiseSeq) (i : ι) :
    (vtest P hpx hg).ecostN N ℓ b i =
      ∫⁻ z, (vtest P hpx hg).cost ℓ b ((vtest P hpx hg).init i ()) z ∂noiseOf N := by
  rw [ecostN_eq_valN (M := vtest P hpx hg) hℓ hb]
  change ∫⁻ ω, _ ∂(Measure.dirac ()) = _
  rw [lintegral_dirac]
  simp only [valN, add_zero]
  rfl

/-- The expected bill of a value test under `N`: on the good event level `k` is read only if the value is in its
band; off the good event every read costs `b x`. -/
theorem vtest_ecostN_le (hℓ : Measurable ℓ) (hb : Measurable b) (hn : ∀ k ≤ P.L, P.n k ≠ 0) (N : NoiseSeq)
    (i : ι) :
    (vtest P hpx hg).ecostN N ℓ b i ≤
      ∑ k ∈ Finset.range (P.L + 1), (P.n k : ENNReal) * (if P.Band k (ℓ (px i)) then b (px i) else 0) +
        P.N * b (px i) * noiseOf N {z | ¬ P.Good z} := by
  set A := ∑ k ∈ Finset.range (P.L + 1), (P.n k : ENNReal) * (if P.Band k (ℓ (px i)) then b (px i) else 0)
  rw [vtest_ecostN P hpx hg hℓ hb N i]
  calc ∫⁻ z, (vtest P hpx hg).cost ℓ b ((vtest P hpx hg).init i ()) z ∂noiseOf N
      ≤ ∫⁻ z, (A + {z | ¬ P.Good z}.indicator (fun _ => (P.N : ENNReal) * b (px i)) z) ∂noiseOf N := by
        refine lintegral_mono fun z => ?_
        rw [vtest_cost]
        by_cases hz : P.Good z
        · exact (vtest_reads_good P hn (px i) hz (b (px i))).trans le_self_add
        · rw [Set.indicator_of_mem (show z ∈ {z | ¬ P.Good z} from hz)]
          refine le_trans ?_ le_add_self
          calc ∑ t ∈ Finset.range P.N, (if t < tStop P ℓ (px i) z then b (px i) else 0)
              ≤ ∑ _t ∈ Finset.range P.N, b (px i) := Finset.sum_le_sum fun t _ => by split_ifs <;> simp
            _ = P.N * b (px i) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = A + ∫⁻ z, {z | ¬ P.Good z}.indicator (fun _ => (P.N : ENNReal) * b (px i)) z ∂noiseOf N :=
        lintegral_const_add_prob _ _
    _ ≤ A + P.N * b (px i) * noiseOf N {z | ¬ P.Good z} := add_le_add le_rfl (lintegral_indicator_const_le _ _)

end VTest

end Machine

end BcoDim.Oct30
