/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.N3.Moments
public import BcoDim.Lib.Bandit.N3.Run

@[expose] public section

/-!
# The screened comparison of a candidate with the centre

The comparisons of Proposition 2.6 of the paper and of Lemma 2.5 of the paper, with the dyadic screens of Lemma 2.4 of
the paper. A screen estimates the
difference `Δ = ℓ y - ℓ c` of the oracle at a candidate `y` and at the centre `c` level after level: level `k` reads
`n k` pairs (the candidate in round `2u`, the centre in round `2u + 1`) and passes if its mean is at most `θ + w k`;
once a level fails, the candidate's rounds read the centre. The output is the mean of the last level `L` if every
level passed, `2 θ` otherwise.

The rounds are fixed in advance, so the noise of level `k` is a fixed linear form `nz k` of the noise sequence,
whatever the screen decides. On the event `Good` that `|nz k| ≤ w k` at every level:
* the output is `2 θ` or within `w L` of `Δ`, and within `w L` of `Δ` if `Δ ≤ θ`;
* the candidate is read at level `k + 1` only if `Δ ≤ θ + 2 w k` (`le_of_AB_succ`), so a candidate far above the
  centre is read at the coarse levels only (`screen_cost_eq`).
`Good` fails with probability at most `Σ_k 2 exp (- n k (w k)^2 / 4)` (`noiseOf_not_good_le`), by Mathlib's
Hoeffding bound for independent sub-Gaussian variables, under every noise sequence of the class N3. The bill and the
output law hold under any noise sequence `N` (`screen_ecostN_le`, `screen_olawN_compl_le`); the names without `N` are
the Gaussian case `N = gaussSeq`.
-/

open MeasureTheory ProbabilityTheory Real

namespace BcoDim.Lib.Bandit

/-! ### Sums by pairs and by blocks -/

lemma sum_Ico_pairs {M : Type*} [AddCommMonoid M] (F : ℕ → M) {a b : ℕ} (hab : a ≤ b) :
    ∑ t ∈ Finset.Ico (2 * a) (2 * b), F t = ∑ u ∈ Finset.Ico a b, (F (2 * u) + F (2 * u + 1)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [show 2 * (b + 1) = 2 * b + 1 + 1 by ring,
      Finset.sum_Ico_succ_top (show 2 * a ≤ 2 * b + 1 by omega),
      Finset.sum_Ico_succ_top (show 2 * a ≤ 2 * b by omega), ih, Finset.sum_Ico_succ_top hab, add_assoc]

lemma sum_Ico_blocks {M : Type*} [AddCommMonoid M] (S : ℕ → ℕ) (hS : Monotone S) (G : ℕ → M) :
    ∀ m, ∑ u ∈ Finset.Ico (S 0) (S m), G u =
      ∑ k ∈ Finset.range m, ∑ u ∈ Finset.Ico (S k) (S (k + 1)), G u
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, ← sum_Ico_blocks S hS G m,
      Finset.sum_Ico_consecutive _ (hS (Nat.zero_le m)) (hS (Nat.le_succ m))]

/-! ### The parameters of a screen -/

/-- The parameters of a screen: the last level `L`, the number `n k` of pairs of reads of level `k`, the half-width
`w k` of its test and the threshold `θ`. -/
structure ScreenPar where
  /-- The last level. -/
  L : ℕ
  /-- The number of pairs of reads of each level. -/
  n : ℕ → ℕ
  /-- The half-width of the test of each level. -/
  w : ℕ → ℝ
  /-- The threshold. -/
  θ : ℝ

namespace ScreenPar

variable (P : ScreenPar)

/-- The first pair of level `k`. -/
def start (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, P.n j

/-- The number of rounds of a screen. -/
def N : ℕ := 2 * P.start (P.L + 1)

lemma start_zero : P.start 0 = 0 := Finset.sum_range_zero _

lemma start_succ (k : ℕ) : P.start (k + 1) = P.start k + P.n k := Finset.sum_range_succ _ _

lemma start_mono : Monotone P.start := fun _ _ hab =>
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hab)

lemma card_Ico_start (k : ℕ) : (Finset.Ico (P.start k) (P.start (k + 1))).card = P.n k := by
  rw [Nat.card_Ico, P.start_succ, Nat.add_sub_cancel_left]

/-- The mean of level `k` in the history `h`: the average over its pairs of the read of the candidate minus the read
of the centre. -/
noncomputable def bmean (k : ℕ) (h : ℕ → ℝ) : ℝ :=
  (∑ u ∈ Finset.Ico (P.start k) (P.start (k + 1)), (h (2 * u) - h (2 * u + 1))) / P.n k

/-- The noise of level `k`. -/
noncomputable def nz (k : ℕ) (z : ℕ → ℝ) : ℝ :=
  (∑ u ∈ Finset.Ico (P.start k) (P.start (k + 1)), (z (2 * u) - z (2 * u + 1))) / P.n k

/-- Level `k` passes its test. -/
def Passes (k : ℕ) (h : ℕ → ℝ) : Prop := P.bmean k h ≤ P.θ + P.w k

/-- Every level completed before the pair `u` passed. -/
def alive (u : ℕ) (h : ℕ → ℝ) : Prop := ∀ k ≤ P.L, P.start (k + 1) ≤ u → P.Passes k h

/-- Every level before `k` passed. -/
def AB (k : ℕ) (h : ℕ → ℝ) : Prop := ∀ j < k, P.Passes j h

noncomputable instance (k : ℕ) (h : ℕ → ℝ) : Decidable (P.AB k h) := by
  unfold AB Passes; infer_instance

/-- The event that the noise of every level is within its half-width. -/
def Good (z : ℕ → ℝ) : Prop := ∀ k ≤ P.L, |P.nz k z| ≤ P.w k

/-- The output: the mean of the last level if every level passed, `2 θ` otherwise. -/
noncomputable def est (h : ℕ → ℝ) : ℝ := if P.AB (P.L + 1) h then P.bmean P.L h else 2 * P.θ

/-- The histories with which round `t` reads the candidate. -/
def readsCand (t : ℕ) : Set (ℕ → ℝ) := {h | t % 2 = 0 ∧ P.alive (t / 2) h}

lemma measurable_bmean (k : ℕ) : Measurable (P.bmean k) := by
  unfold bmean
  exact (Finset.measurable_fun_sum _ fun u _ =>
    (measurable_pi_apply (2 * u)).sub (measurable_pi_apply (2 * u + 1))).div_const _

lemma measurableSet_passes (k : ℕ) : MeasurableSet {h : ℕ → ℝ | P.Passes k h} :=
  measurableSet_le (P.measurable_bmean k) measurable_const

/-- A set of the form `{a | p → a ∈ s}` with `s` measurable is measurable. -/
lemma measurableSet_imp {α : Type*} [MeasurableSpace α] (p : Prop) {s : Set α} (hs : MeasurableSet s) :
    MeasurableSet {a | p → a ∈ s} := by
  by_cases hp : p
  · convert hs using 1; ext a; simp only [Set.mem_ofPred_eq, hp, true_implies]
  · convert MeasurableSet.univ using 1; ext a; simp only [Set.mem_ofPred_eq, hp, false_implies, Set.mem_univ]

lemma measurableSet_alive (u : ℕ) : MeasurableSet {h : ℕ → ℝ | P.alive u h} := by
  have : {h : ℕ → ℝ | P.alive u h} = ⋂ k : ℕ, {h | (k ≤ P.L ∧ P.start (k + 1) ≤ u) → h ∈ {h | P.Passes k h}} := by
    ext h; simp only [alive, Set.mem_ofPred_eq, Set.mem_iInter, and_imp]
  rw [this]
  exact MeasurableSet.iInter fun k => measurableSet_imp _ (P.measurableSet_passes k)

lemma measurableSet_AB (k : ℕ) : MeasurableSet {h : ℕ → ℝ | P.AB k h} := by
  have : {h : ℕ → ℝ | P.AB k h} = ⋂ j : ℕ, {h | j < k → h ∈ {h | P.Passes j h}} := by
    ext h; simp only [AB, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [this]
  exact MeasurableSet.iInter fun j => measurableSet_imp _ (P.measurableSet_passes j)

lemma measurable_est : Measurable P.est := by
  unfold est
  exact Measurable.ite (P.measurableSet_AB _) (P.measurable_bmean P.L) measurable_const

lemma measurableSet_readsCand (t : ℕ) : MeasurableSet (P.readsCand t) :=
  (MeasurableSet.const _).inter (P.measurableSet_alive _)

/-! ### Locality: a level reads only its own rounds -/

lemma bmean_congr {h h' : ℕ → ℝ} {k : ℕ} (hh : ∀ v < 2 * P.start (k + 1), h v = h' v) :
    P.bmean k h = P.bmean k h' := by
  unfold bmean
  congr 1
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mem_Ico] at hu
  rw [hh _ (by omega), hh _ (by omega)]

lemma alive_congr {h h' : ℕ → ℝ} {u : ℕ} (hh : ∀ v < 2 * u, h v = h' v) : P.alive u h ↔ P.alive u h' := by
  unfold alive Passes
  refine forall_congr' fun k => imp_congr_right fun _ => imp_congr_right fun hk => ?_
  rw [P.bmean_congr fun v hv => hh v (by omega)]

lemma alive_iff_AB {h : ℕ → ℝ} {k u : ℕ} (hk : k ≤ P.L) (hu : P.start k ≤ u) (hu' : u < P.start (k + 1)) :
    P.alive u h ↔ P.AB k h := by
  constructor
  · intro ha j hj
    exact ha j (by omega) ((P.start_mono (show j + 1 ≤ k by omega)).trans hu)
  · intro hab j hj hju
    refine hab j ?_
    by_contra hjk
    have := P.start_mono (show k + 1 ≤ j + 1 by omega)
    omega

lemma AB_succ {h : ℕ → ℝ} {k : ℕ} : P.AB (k + 1) h ↔ P.AB k h ∧ P.Passes k h := by
  constructor
  · intro hab
    exact ⟨fun j hj => hab j (by omega), hab k (by omega)⟩
  · rintro ⟨hab, hp⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact hab j hj
    · exact hp

/-! ### The probability of the bad event -/

lemma nz_eq_wsum (k : ℕ) (z : ℕ → ℝ) : P.nz k z = ∑ t ∈ Finset.Ico (2 * P.start k) (2 * P.start (k + 1)),
    ((if t % 2 = 0 then 1 else -1) / (P.n k : ℝ)) * z t := by
  rw [sum_Ico_pairs _ (P.start_mono (show k ≤ k + 1 by omega))]
  unfold nz
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [ite_eq_left (show 2 * u % 2 = 0 by omega), ite_eq_right (show ¬ (2 * u + 1) % 2 = 0 by omega)]
  ring

lemma sum_sq_coeff (k : ℕ) (hn : P.n k ≠ 0) : ∑ t ∈ Finset.Ico (2 * P.start k) (2 * P.start (k + 1)),
    ((if t % 2 = 0 then 1 else -1) / (P.n k : ℝ)) ^ 2 = (2 : ℝ) / P.n k := by
  rw [sum_Ico_pairs _ (P.start_mono (show k ≤ k + 1 by omega))]
  have hterm : ∀ u ∈ Finset.Ico (P.start k) (P.start (k + 1)),
      ((if 2 * u % 2 = 0 then 1 else -1) / (P.n k : ℝ)) ^ 2 +
        ((if (2 * u + 1) % 2 = 0 then 1 else -1) / (P.n k : ℝ)) ^ 2 = 2 / (P.n k : ℝ) ^ 2 := by
    intro u _
    rw [ite_eq_left (show 2 * u % 2 = 0 by omega), ite_eq_right (show ¬ (2 * u + 1) % 2 = 0 by omega)]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, P.card_Ico_start, nsmul_eq_mul]
  have : (P.n k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  field_simp

/-- The good event fails with probability at most `Σ_k 2 exp (- n k (w k)^2 / 4)`, under every noise sequence of
the class N3. -/
theorem noiseOf_not_good_le {N : NoiseSeq} (hN : N ∈ noiseN3) (hn : ∀ k ≤ P.L, P.n k ≠ 0)
    (hw : ∀ k ≤ P.L, 0 ≤ P.w k) :
    noiseOf N {z | ¬ P.Good z} ≤
      ∑ k ∈ Finset.range (P.L + 1), 2 * ENNReal.ofReal (exp (-(P.n k * P.w k ^ 2) / 4)) := by
  have hsub : {z | ¬ P.Good z} ⊆ ⋃ k ∈ Finset.range (P.L + 1), {z : ℕ → ℝ | P.w k ≤ |P.nz k z|} := by
    intro z hz
    simp only [Good, Set.mem_ofPred_eq, not_forall, not_le] at hz
    obtain ⟨k, hk, hlt⟩ := hz
    exact Set.mem_biUnion (Finset.mem_range.2 (by omega)) hlt.le
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k hk => ?_))
  have hk' : k ≤ P.L := by rw [Finset.mem_range] at hk; omega
  have h := noiseOf_wsum_abs hN (Finset.Ico (2 * P.start k) (2 * P.start (k + 1)))
    (fun t => (if t % 2 = 0 then 1 else -1) / (P.n k : ℝ)) (hw k hk')
  rw [P.sum_sq_coeff k (hn k hk')] at h
  simp_rw [← P.nz_eq_wsum] at h
  refine h.trans (le_of_eq ?_)
  congr 3
  have : (P.n k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hn k hk')
  field_simp
  ring

end ScreenPar

lemma feed_fst_of_counter {Y : Type} (N : ℕ) {step : ℕ × Y → ℝ → ℕ × Y} (hstep : ∀ s a, (step s a).1 = s.1 + 1)
    (s₀ : Y) (y : ℕ → ℝ) : ∀ t ≤ N, (feed step {s | N ≤ s.1} (0, s₀) y t).1 = t
  | 0, _ => rfl
  | t + 1, ht => by
    have ih := feed_fst_of_counter N hstep s₀ y t (by omega)
    rw [feed_succ_of_not_mem (by simp only [Set.mem_ofPred_eq, ih]; omega), hstep, ih]

/-! ### The rule of a screen and the histories it produces -/

variable {X ι β : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace β]

namespace ScreenPar

/-- The point a screen reads in round `t`, from its input and its history. -/
noncomputable def pick (P : ScreenPar) (pc py : ι → X) (t : ℕ) (x : ι × (ℕ → ℝ)) : X := by
  classical exact if x.2 ∈ P.readsCand t then py x.1 else pc x.1

lemma measurable_pick (P : ScreenPar) {pc py : ι → X} (hpc : Measurable pc) (hpy : Measurable py)
    (t : ℕ) : Measurable (P.pick pc py t) := by
  unfold pick
  exact Measurable.ite (measurable_snd (P.measurableSet_readsCand t)) (hpy.comp measurable_fst)
    (hpc.comp measurable_fst)

section Hist

variable (P : ScreenPar) {pc py : ι → X}

omit [MeasurableSpace X] [MeasurableSpace ι] in
/-- The point read in the first round of a pair of level `k`. -/
lemma pick_even (h : ℕ → ℝ) (i : ι) {k u : ℕ} (hk : k ≤ P.L) (hu : P.start k ≤ u)
    (hu' : u < P.start (k + 1)) : P.pick pc py (2 * u) (i, h) = if P.AB k h then py i else pc i := by
  unfold pick
  have hiff : h ∈ P.readsCand (2 * u) ↔ P.AB k h := by
    show (2 * u % 2 = 0 ∧ P.alive (2 * u / 2) h) ↔ _
    rw [show 2 * u / 2 = u by omega, P.alive_iff_AB hk hu hu']
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  by_cases h' : P.AB k h
  · rw [ite_eq_left (hiff.2 h'), ite_eq_left h']
  · rw [ite_eq_right (mt hiff.1 h'), ite_eq_right h']

omit [MeasurableSpace X] [MeasurableSpace ι] in
/-- The point read in the second round of a pair: the centre. -/
lemma pick_odd (h : ℕ → ℝ) (i : ι) (u : ℕ) : P.pick pc py (2 * u + 1) (i, h) = pc i := by
  unfold pick
  rw [ite_eq_right]
  rintro ⟨h1, -⟩
  omega

/-- `H` is the history of a screen from the input `i` on the noise `z`: every round `u < N` observes the oracle at
the point the rule reads, plus the noise. -/
def IsHist (pc py : ι → X) (ℓ : X → ℝ) (i : ι) (z : ℕ → ℝ) (H : ℕ → ℝ) : Prop :=
  ∀ u < P.N, H u = ℓ (P.pick pc py u (i, H)) + z u

variable {P} {ℓ : X → ℝ} {i : ι} {z : ℕ → ℝ} {H : ℕ → ℝ}

omit [MeasurableSpace X] [MeasurableSpace ι] in
/-- The mean of level `k` of a history: the difference read at the level plus its noise. -/
lemma bmean_of_hist (hH : P.IsHist pc py ℓ i z H) {k : ℕ} (hk : k ≤ P.L) (hn : P.n k ≠ 0) :
    P.bmean k H = (if P.AB k H then ℓ (py i) - ℓ (pc i) else 0) + P.nz k z := by
  have hN : 2 * P.start (k + 1) ≤ P.N := by
    unfold N
    have := P.start_mono (show k + 1 ≤ P.L + 1 by omega)
    omega
  have hterm : ∀ u ∈ Finset.Ico (P.start k) (P.start (k + 1)), H (2 * u) - H (2 * u + 1) =
      (if P.AB k H then ℓ (py i) - ℓ (pc i) else 0) + (z (2 * u) - z (2 * u + 1)) := by
    intro u hu
    rw [Finset.mem_Ico] at hu
    rw [hH (2 * u) (by omega), hH (2 * u + 1) (by omega), P.pick_even H i hk hu.1 hu.2, P.pick_odd]
    split_ifs <;> ring
  unfold bmean nz
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, P.card_Ico_start, nsmul_eq_mul,
    add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn)]

section Good

variable (hH : P.IsHist pc py ℓ i z H) (hn : ∀ k ≤ P.L, P.n k ≠ 0) (hz : P.Good z)
include hH hn hz

omit [MeasurableSpace X] [MeasurableSpace ι] in
/-- A candidate at most `θ` above the centre passes every level. -/
lemma AB_of_le (hΔ : ℓ (py i) - ℓ (pc i) ≤ P.θ) (k : ℕ) (hk : k ≤ P.L + 1) : P.AB k H := by
  induction k with
  | zero => exact fun _ hj => absurd hj (Nat.not_lt_zero _)
  | succ k ih =>
    have ih' := ih (by omega)
    refine P.AB_succ.2 ⟨ih', ?_⟩
    unfold Passes
    rw [bmean_of_hist hH (by omega) (hn k (by omega)), ite_eq_left ih']
    have := (abs_le.1 (hz k (by omega))).2
    linarith

omit [MeasurableSpace X] [MeasurableSpace ι] in
/-- A candidate read at level `k + 1` is at most `θ + 2 w k` above the centre. -/
lemma le_of_AB_succ {k : ℕ} (hk : k ≤ P.L) (hab : P.AB (k + 1) H) :
    ℓ (py i) - ℓ (pc i) ≤ P.θ + 2 * P.w k := by
  obtain ⟨h1, h2⟩ := P.AB_succ.1 hab
  unfold Passes at h2
  rw [bmean_of_hist hH hk (hn k hk), ite_eq_left h1] at h2
  have := (abs_le.1 (hz k hk)).1
  linarith

omit [MeasurableSpace X] [MeasurableSpace ι] in
/-- The estimate is `2 θ` or within `w L` of the difference. -/
lemma est_spec : P.est H = 2 * P.θ ∨ |P.est H - (ℓ (py i) - ℓ (pc i))| ≤ P.w P.L := by
  unfold est
  by_cases hab : P.AB (P.L + 1) H
  · right
    rw [ite_eq_left hab, bmean_of_hist hH le_rfl (hn _ le_rfl), ite_eq_left (P.AB_succ.1 hab).1]
    simpa using hz P.L le_rfl
  · left
    rw [ite_eq_right hab]

omit [MeasurableSpace X] [MeasurableSpace ι] in
/-- The estimate of a candidate at most `θ` above the centre is within `w L` of the difference. -/
lemma est_of_le (hΔ : ℓ (py i) - ℓ (pc i) ≤ P.θ) : |P.est H - (ℓ (py i) - ℓ (pc i))| ≤ P.w P.L := by
  have hab := AB_of_le hH hn hz hΔ (P.L + 1) le_rfl
  unfold est
  rw [ite_eq_left hab, bmean_of_hist hH le_rfl (hn _ le_rfl), ite_eq_left (P.AB_succ.1 hab).1]
  simpa using hz P.L le_rfl

end Good

end Hist

end ScreenPar

/-! ### The machine -/

/-- The screen comparing the candidate `py i` with the centre `pc i`; its output is `g i e`, with `e` the estimate
`P.est` of `ℓ (py i) - ℓ (pc i)`. Its state is the round, the input and the observations so far. -/
@[reducible] noncomputable def screen (P : ScreenPar) {pc py : ι → X} (hpc : Measurable pc) (hpy : Measurable py)
    {g : ι → ℝ → β} (hg : Measurable fun p : ι × ℝ => g p.1 p.2) : Machine X ι β where
  S := ℕ × (ι × (ℕ → ℝ))
  Ω := Unit
  μ := Measure.dirac ()
  init i _ := (0, (i, 0))
  act s := P.pick pc py s.1 s.2
  step s a := (s.1 + 1, (s.2.1, Function.update s.2.2 s.1 a))
  halt := {s | P.N ≤ s.1}
  out s := g s.2.1 (P.est s.2.2)
  bound := P.N
  measurable_init := measurable_const.prodMk (measurable_fst.prodMk measurable_const)
  measurable_act := measurable_from_prod_countable_right fun t => P.measurable_pick hpc hpy t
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
  measurableSet_halt := by
    have h : MeasurableSet ((Prod.fst : ℕ × (ι × (ℕ → ℝ)) → ℕ) ⁻¹' {t | P.N ≤ t}) :=
      measurable_fst MeasurableSet.of_discrete
    rwa [Set.preimage_ofPred_eq] at h
  measurable_out := hg.comp ((measurable_fst.comp measurable_snd).prodMk
    (P.measurable_est.comp (measurable_snd.comp measurable_snd)))
  halts := fun i _ y => by
    show P.N ≤ _
    rw [feed_fst_of_counter P.N (fun _ _ => rfl) (i, 0) y P.N le_rfl]

namespace Machine

section Screen

variable (P : ScreenPar) {pc py : ι → X} (hpc : Measurable pc) (hpy : Measurable py) {g : ι → ℝ → β}
  (hg : Measurable fun p : ι × ℝ => g p.1 p.2) {ℓ : X → ℝ} {b : X → ENNReal}

/-- The state of a screen in round `t ≤ N`: the round, the input and the observations of the rounds before. -/
lemma screen_traj (i : ι) (z : ℕ → ℝ) : ∀ t ≤ P.N,
    (screen P hpc hpy hg).traj ℓ ((screen P hpc hpy hg).init i ()) z t =
      (t, (i, fun u => if u < t then (screen P hpc hpy hg).obs ℓ ((screen P hpc hpy hg).init i ()) z u else 0))
  | 0, _ => by
    refine Prod.ext rfl (Prod.ext rfl (funext fun u => ?_))
    simp only [traj_zero, not_lt_zero, ite_false]
    rfl
  | t + 1, ht => by
    have ih := screen_traj i z t (by omega)
    have hnm : (screen P hpc hpy hg).traj ℓ ((screen P hpc hpy hg).init i ()) z t ∉ (screen P hpc hpy hg).halt := by
      rw [ih]; show ¬ P.N ≤ t; omega
    rw [traj_succ_of_not_mem hnm]
    change (screen P hpc hpy hg).step _ ((screen P hpc hpy hg).obs ℓ ((screen P hpc hpy hg).init i ()) z t) = _
    rw [ih]
    refine Prod.ext rfl (Prod.ext rfl (funext fun u => ?_))
    show Function.update _ t _ u = _
    dsimp only
    rcases lt_trichotomy u t with hu | rfl | hu
    · simp only [Function.update_of_ne hu.ne, hu, show u < t + 1 by omega, ↓reduceIte]
    · simp only [Function.update_self, show u < u + 1 by omega, ↓reduceIte]
    · simp only [Function.update_of_ne (show u ≠ t by omega), show ¬ u < t by omega,
        show ¬ u < t + 1 by omega, ↓reduceIte]

/-- The history of a screen at its end. -/
noncomputable def screenHist (ℓ : X → ℝ) (i : ι) (z : ℕ → ℝ) : ℕ → ℝ :=
  ((screen P hpc hpy hg).traj ℓ ((screen P hpc hpy hg).init i ()) z P.N).2.2

lemma screenHist_apply (i : ι) (z : ℕ → ℝ) (u : ℕ) :
    screenHist P hpc hpy hg ℓ i z u =
      if u < P.N then (screen P hpc hpy hg).obs ℓ ((screen P hpc hpy hg).init i ()) z u else 0 := by
  unfold screenHist
  rw [screen_traj P hpc hpy hg i z P.N le_rfl]

lemma measurable_screenHist (hℓ : Measurable ℓ) (i : ι) : Measurable (screenHist P hpc hpy hg ℓ i) :=
  measurable_snd.comp (measurable_snd.comp ((measurable_traj (M := screen P hpc hpy hg) hℓ P.N).comp
    (measurable_const.prodMk measurable_id)))

/-- The point read in round `t < N`, through the history at the end. -/
lemma screen_act (i : ι) (z : ℕ → ℝ) {t : ℕ} (ht : t < P.N) :
    (screen P hpc hpy hg).act ((screen P hpc hpy hg).traj ℓ ((screen P hpc hpy hg).init i ()) z t) =
      P.pick pc py t (i, screenHist P hpc hpy hg ℓ i z) := by
  rw [screen_traj P hpc hpy hg i z t ht.le]
  show P.pick pc py t (i, _) = _
  unfold ScreenPar.pick
  have hiff : (fun u => if u < t then (screen P hpc hpy hg).obs ℓ ((screen P hpc hpy hg).init i ()) z u else 0) ∈
      P.readsCand t ↔ screenHist P hpc hpy hg ℓ i z ∈ P.readsCand t := by
    refine and_congr_right fun _ => P.alive_congr fun v hv => ?_
    rw [screenHist_apply, ite_eq_left (show v < t by omega), ite_eq_left (show v < P.N by omega)]
  by_cases h : screenHist P hpc hpy hg ℓ i z ∈ P.readsCand t
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h]

/-- The history at the end is a history of the rule. -/
lemma isHist_screenHist (i : ι) (z : ℕ → ℝ) : P.IsHist pc py ℓ i z (screenHist P hpc hpy hg ℓ i z) := by
  intro u hu
  rw [screenHist_apply, ite_eq_left hu, ← screen_act P hpc hpy hg i z hu]
  rfl

/-- The bill of a screen: level `k` reads `n k` times the candidate (or the centre, once a level failed) and `n k`
times the centre. -/
lemma screen_cost_eq (i : ι) (z : ℕ → ℝ) :
    (screen P hpc hpy hg).cost ℓ b ((screen P hpc hpy hg).init i ()) z = ∑ k ∈ Finset.range (P.L + 1),
      (P.n k : ENNReal) * (b (if P.AB k (screenHist P hpc hpy hg ℓ i z) then py i else pc i) + b (pc i)) := by
  have hplay : ∀ t ∈ Finset.range P.N, (screen P hpc hpy hg).haltᶜ.indicator
      (fun s' => b ((screen P hpc hpy hg).act s')) ((screen P hpc hpy hg).traj ℓ ((screen P hpc hpy hg).init i ()) z t) =
      b (P.pick pc py t (i, screenHist P hpc hpy hg ℓ i z)) := by
    intro t ht
    rw [Finset.mem_range] at ht
    have hnm : (screen P hpc hpy hg).traj ℓ ((screen P hpc hpy hg).init i ()) z t ∈ (screen P hpc hpy hg).haltᶜ := by
      rw [screen_traj P hpc hpy hg i z t ht.le]; show ¬ P.N ≤ t; omega
    rw [Set.indicator_of_mem hnm, screen_act P hpc hpy hg i z ht]
  unfold cost
  change ∑ t ∈ Finset.range P.N, _ = _
  rw [Finset.sum_congr rfl hplay, Finset.range_eq_Ico, show (0 : ℕ) = 2 * 0 by rfl, ScreenPar.N,
    sum_Ico_pairs _ (Nat.zero_le _), ← P.start_zero, sum_Ico_blocks P.start P.start_mono _ (P.L + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hblock : ∀ u ∈ Finset.Ico (P.start k) (P.start (k + 1)),
      b (P.pick pc py (2 * u) (i, screenHist P hpc hpy hg ℓ i z)) +
        b (P.pick pc py (2 * u + 1) (i, screenHist P hpc hpy hg ℓ i z)) =
        b (if P.AB k (screenHist P hpc hpy hg ℓ i z) then py i else pc i) + b (pc i) := by
    intro u hu
    rw [Finset.mem_Ico] at hu
    rw [P.pick_even _ i (by omega) hu.1 hu.2, P.pick_odd]
  rw [Finset.sum_congr rfl hblock, Finset.sum_const, P.card_Ico_start, nsmul_eq_mul]

lemma screen_ecostN (hℓ : Measurable ℓ) (hb : Measurable b) (N : NoiseSeq) (i : ι) :
    (screen P hpc hpy hg).ecostN N ℓ b i =
      ∫⁻ z, (screen P hpc hpy hg).cost ℓ b ((screen P hpc hpy hg).init i ()) z ∂noiseOf N := by
  rw [ecostN_eq_valN (M := screen P hpc hpy hg) hℓ hb]
  change ∫⁻ ω, _ ∂(Measure.dirac ()) = _
  rw [lintegral_dirac]
  simp only [valN, add_zero]
  rfl

/-- The expected bill of a screen under `N`: a bound `A` on the good event, a bound `B` everywhere. -/
lemma screen_ecostN_le (hℓ : Measurable ℓ) (hb : Measurable b) (N : NoiseSeq) (i : ι) {A B : ENNReal}
    (hA : ∀ z, P.Good z → (screen P hpc hpy hg).cost ℓ b ((screen P hpc hpy hg).init i ()) z ≤ A)
    (hB : ∀ z, (screen P hpc hpy hg).cost ℓ b ((screen P hpc hpy hg).init i ()) z ≤ B) :
    (screen P hpc hpy hg).ecostN N ℓ b i ≤ A + B * noiseOf N {z | ¬ P.Good z} := by
  rw [screen_ecostN P hpc hpy hg hℓ hb]
  calc ∫⁻ z, (screen P hpc hpy hg).cost ℓ b ((screen P hpc hpy hg).init i ()) z ∂noiseOf N
      ≤ ∫⁻ z, (A + {z | ¬ P.Good z}.indicator (fun _ => B) z) ∂noiseOf N := by
        refine lintegral_mono fun z => ?_
        by_cases hz : P.Good z
        · exact (hA z hz).trans le_self_add
        · rw [Set.indicator_of_mem (show z ∈ {z | ¬ P.Good z} from hz)]
          exact (hB z).trans le_add_self
    _ = A + ∫⁻ z, {z | ¬ P.Good z}.indicator (fun _ => B) z ∂noiseOf N := lintegral_const_add_prob _ _
    _ ≤ A + B * noiseOf N {z | ¬ P.Good z} := add_le_add le_rfl (lintegral_indicator_const_le _ _)

/-- The law of the output of a screen under `N`. -/
lemma screen_olawN_apply (hℓ : Measurable ℓ) (N : NoiseSeq) (i : ι) {A : Set β} (hA : MeasurableSet A) :
    (screen P hpc hpy hg).olawN N ℓ i A =
      noiseOf N {z | g i (P.est (screenHist P hpc hpy hg ℓ i z)) ∈ A} := by
  have hF : Measurable fun z => g i (P.est (screenHist P hpc hpy hg ℓ i z)) :=
    hg.comp (measurable_const.prodMk (P.measurable_est.comp (measurable_screenHist P hpc hpy hg hℓ i)))
  rw [olawN_apply (M := screen P hpc hpy hg) hℓ i hA]
  change ∫⁻ ω, _ ∂(Measure.dirac ()) = _
  rw [lintegral_dirac]
  simp only [valN, costN_zero_bill, zero_add]
  show _ = noiseOf N ((fun z => g i (P.est (screenHist P hpc hpy hg ℓ i z))) ⁻¹' A)
  rw [← lintegral_indicator_one (hF hA)]
  refine lintegral_congr fun z => ?_
  have h2 : ((screen P hpc hpy hg).traj ℓ (0, (i, 0)) z P.N).2.1 = i :=
    congrArg (fun s => s.2.1) (screen_traj P hpc hpy hg (ℓ := ℓ) i z P.N le_rfl)
  show A.indicator 1 (g ((screen P hpc hpy hg).traj ℓ (0, (i, 0)) z P.N).2.1
    (P.est ((screen P hpc hpy hg).traj ℓ (0, (i, 0)) z P.N).2.2)) = _
  rw [h2]
  rfl

/-- On the good event the output lies in every set that holds the outputs the estimate allows, under `N`. -/
theorem screen_olawN_compl_le (hℓ : Measurable ℓ) (hn : ∀ k ≤ P.L, P.n k ≠ 0) (N : NoiseSeq) (i : ι)
    {A : Set β} (hA : MeasurableSet A)
    (hgA : ∀ e, (e = 2 * P.θ ∨ |e - (ℓ (py i) - ℓ (pc i))| ≤ P.w P.L) →
      (ℓ (py i) - ℓ (pc i) ≤ P.θ → |e - (ℓ (py i) - ℓ (pc i))| ≤ P.w P.L) → g i e ∈ A) :
    (screen P hpc hpy hg).olawN N ℓ i Aᶜ ≤ noiseOf N {z | ¬ P.Good z} := by
  rw [screen_olawN_apply P hpc hpy hg hℓ N i hA.compl]
  refine measure_mono fun z hz hgood => hz ?_
  have hH := isHist_screenHist P hpc hpy hg (ℓ := ℓ) i z
  exact hgA _ (ScreenPar.est_spec hH hn hgood) (ScreenPar.est_of_le hH hn hgood)

end Screen

end Machine

end BcoDim.Lib.Bandit
