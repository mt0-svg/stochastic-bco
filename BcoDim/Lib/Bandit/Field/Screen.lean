/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Screen
public import BcoDim.Lib.Bandit.Field.Moments
public import BcoDim.Lib.Bandit.Field.Run

@[expose] public section

/-!
# The screened comparison of a candidate with the centre against a random oracle

The field form of `BcoDim.Lib.Bandit.Screen`. The rounds read a random oracle `O : ROracle X` (Field/Run.lean): a round
whose parameter is `θ t` observes `O.ev (θ t) x` at the point `x` it plays. The mean `φ` of the oracle is given, with
`O.Centred φ (1 / 4)` (Field/Class.lean) as the hypothesis on the noise. The machine `screen` of the original file is
used unchanged; the semantics (`trajF`, `costF`, `ecostF`, `olawF`) and the good event change.

The rule of the screen is the original one. The noise of a level is no longer a fixed linear form of a noise sequence,
since the point read in a round depends on the history. Within level `k` the plays are fixed at the level's start
(`pick_even`, `pick_odd`): the candidate `py i` on the even rounds and the centre `pc i` on the odd rounds while the
screen is alive, the centre on both after a failure. So the noise of level `k` is one of two linear forms of the
oracle at queries fixed in advance:

* `ScreenPar.nzF φ k a b θ`: the mean over the pairs of level `k` of `ξ (2u) a - ξ (2u+1) b`, where
  `ξ t x = O.ev (θ t) x - φ x`;
* `ScreenPar.GoodF φ a b θ`: `|nzF k a b| ≤ w k` and `|nzF k b b| ≤ w k` at every level `k ≤ L`;
* `ScreenPar.seqLaw_not_goodF_le`: `GoodF` fails with probability at most `Σ_k 4 exp (-(n k * w k ^ 2))` under
  `O.seqLaw`, by Hoeffding's bound for sub-Gaussian sums (`ROracle.seqLaw_wsum_abs`);
  `ScreenPar.seqLaw_not_goodF_le_exp` gives the bound in the shape of the original, `Σ_k 2 exp (-(n k * w k ^ 2) / 4)`,
  under `1 ≤ n k * w k ^ 2`.

On the good event the deterministic conclusions are those of the original with `ℓ` replaced by `φ`: while the candidate
is read, the level's mean of observed differences is `φ (py i) - φ (pc i)` plus `nzF k (py i) (pc i)`
(`ScreenPar.bmean_of_histF`); `ScreenPar.est_specF` and `ScreenPar.est_of_leF` bound the output, and
`Machine.screen_costF_eq`, `Machine.screen_ecostF_le`, `Machine.screen_olawF_compl_le` the bill and the output law.

The noise-free names (`ScreenPar`, `start`, `N`, `bmean`, `AB`, `est`, `pick`, `pick_even`, `pick_odd`, `screen`, the
sums by pairs and by blocks, `ScreenPar.sum_sq_coeff`, `ScreenPar.nz_eq_wsum`) are those of the original file.
-/

open MeasureTheory ProbabilityTheory Real

namespace BcoDim.Lib.Bandit

namespace ScreenPar

variable {X : Type} [MeasurableSpace X] (P : ScreenPar)

/-- The noise of level `k` at the candidate `a` (the even rounds) and at the centre `b` (the odd rounds), against the
oracle `O` of mean `φ` with parameters `θ`: the mean over the pairs of level `k` of `ξ (2u) a - ξ (2u+1) b`, where
`ξ t x = O.ev (θ t) x - φ x`. -/
noncomputable def nzF {O : ROracle X} (φ : X → ℝ) (k : ℕ) (a b : X) (θ : ℕ → O.Θ) : ℝ :=
  (∑ u ∈ Finset.Ico (P.start k) (P.start (k + 1)),
    ((O.ev (θ (2 * u)) a - φ a) - (O.ev (θ (2 * u + 1)) b - φ b))) / P.n k

/-- The good event of the field: at every level `k ≤ L`, the noise of the candidate `a` against the centre `b`, and
the noise of the centre against itself, is within the half-width `w k`. -/
def GoodF {O : ROracle X} (φ : X → ℝ) (a b : X) (θ : ℕ → O.Θ) : Prop :=
  ∀ k ≤ P.L, |P.nzF φ k a b θ| ≤ P.w k ∧ |P.nzF φ k b b θ| ≤ P.w k

/-- The noise of level `k` as a weighted sum of the oracle noise at the queries of its rounds. -/
lemma nzF_eq_wsum {O : ROracle X} (φ : X → ℝ) (k : ℕ) (a b : X) (θ : ℕ → O.Θ) :
    P.nzF φ k a b θ = ∑ t ∈ Finset.Ico (2 * P.start k) (2 * P.start (k + 1)),
      ((if t % 2 = 0 then 1 else -1) / (P.n k : ℝ)) *
        (O.ev (θ t) (if t % 2 = 0 then a else b) - φ (if t % 2 = 0 then a else b)) := by
  have e : P.nzF φ k a b θ = P.nz k (fun t => O.ev (θ t) (if t % 2 = 0 then a else b) -
      φ (if t % 2 = 0 then a else b)) := by
    unfold nzF nz
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only
    rw [ite_eq_left (show 2 * u % 2 = 0 by omega), ite_eq_right (show ¬ (2 * u + 1) % 2 = 0 by omega)]
  rw [e, P.nz_eq_wsum]

/-- Hoeffding's bound for the noise of one level: the event that its mean at the candidate `a` and the centre `b`
reaches `r` has probability at most `2 exp (-(n k * r ^ 2))`. -/
lemma seqLaw_nzF_abs {O : ROracle X} {φ : X → ℝ} (h : O.Centred φ (1 / 4)) {k : ℕ} (hn : P.n k ≠ 0)
    (a b : X) {r : ℝ} (hr : 0 ≤ r) :
    O.seqLaw {θ : ℕ → O.Θ | r ≤ |P.nzF φ k a b θ|} ≤
      2 * ENNReal.ofReal (Real.exp (-((P.n k : ℝ) * r ^ 2))) := by
  have key := ROracle.seqLaw_wsum_abs h (fun t => if t % 2 = 0 then a else b)
    (Finset.Ico (2 * P.start k) (2 * P.start (k + 1)))
    (fun t => (if t % 2 = 0 then 1 else -1) / (P.n k : ℝ)) hr
  simp only [P.sum_sq_coeff k hn] at key
  have hset : {θ : ℕ → O.Θ | r ≤ |P.nzF φ k a b θ|} = {θ : ℕ → O.Θ | r ≤ |∑ t ∈ Finset.Ico (2 * P.start k)
      (2 * P.start (k + 1)), ((if t % 2 = 0 then 1 else -1) / (P.n k : ℝ)) *
        (O.ev (θ t) (if t % 2 = 0 then a else b) - φ (if t % 2 = 0 then a else b))|} := by
    simp only [P.nzF_eq_wsum]
  have h14 : ((1 / 4 : NNReal) : ℝ) = 1 / 4 := by norm_num
  have hn' : (P.n k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hexp : -r ^ 2 / (2 * ((1 / 4 : NNReal) : ℝ) * (2 / (P.n k : ℝ))) = -((P.n k : ℝ) * r ^ 2) := by
    rw [h14]
    field_simp
    ring
  rw [hset]
  rw [hexp] at key
  exact key

/-- `GoodF` fails with probability at most `Σ_k 4 exp (-(n k * w k ^ 2))` under `O.seqLaw`, for the candidate `a` and
the centre `b`. -/
theorem seqLaw_not_goodF_le {O : ROracle X} {φ : X → ℝ} (h : O.Centred φ (1 / 4))
    (hn : ∀ k ≤ P.L, P.n k ≠ 0) (hw : ∀ k ≤ P.L, 0 ≤ P.w k) (a b : X) :
    O.seqLaw {θ : ℕ → O.Θ | ¬ P.GoodF φ a b θ} ≤
      ∑ k ∈ Finset.range (P.L + 1), 4 * ENNReal.ofReal (Real.exp (-((P.n k : ℝ) * P.w k ^ 2))) := by
  have hsub : {θ : ℕ → O.Θ | ¬ P.GoodF φ a b θ} ⊆
      ⋃ k ∈ Finset.range (P.L + 1), ({θ : ℕ → O.Θ | P.w k ≤ |P.nzF φ k a b θ|} ∪
        {θ : ℕ → O.Θ | P.w k ≤ |P.nzF φ k b b θ|}) := by
    intro θ hθ
    simp only [GoodF, Set.mem_ofPred_eq, not_forall, not_and_or, not_le, exists_prop] at hθ
    obtain ⟨k, hk, hlt⟩ := hθ
    have hmem : k ∈ Finset.range (P.L + 1) := Finset.mem_range.2 (by omega)
    refine Set.mem_biUnion hmem ?_
    rcases hlt with hlt | hlt
    · exact Or.inl hlt.le
    · exact Or.inr hlt.le
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum fun k hk => ?_))
  have hk' : k ≤ P.L := by rw [Finset.mem_range] at hk; omega
  refine (measure_union_le _ _).trans ?_
  have h1 := P.seqLaw_nzF_abs h (hn k hk') a b (hw k hk')
  have h2 := P.seqLaw_nzF_abs h (hn k hk') b b (hw k hk')
  exact (add_le_add h1 h2).trans (le_of_eq (by ring))

/-- The bound of `seqLaw_not_goodF_le` in the shape of the original `noiseOf_not_good_le`, when every level has
`1 ≤ n k * w k ^ 2`. -/
theorem seqLaw_not_goodF_le_exp {O : ROracle X} {φ : X → ℝ} (h : O.Centred φ (1 / 4))
    (hn : ∀ k ≤ P.L, P.n k ≠ 0) (hw : ∀ k ≤ P.L, 0 ≤ P.w k) (hbig : ∀ k ≤ P.L, 1 ≤ (P.n k : ℝ) * P.w k ^ 2)
    (a b : X) :
    O.seqLaw {θ : ℕ → O.Θ | ¬ P.GoodF φ a b θ} ≤
      ∑ k ∈ Finset.range (P.L + 1), 2 * ENNReal.ofReal (Real.exp (-((P.n k : ℝ) * P.w k ^ 2) / 4)) := by
  refine (P.seqLaw_not_goodF_le h hn hw a b).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk' : k ≤ P.L := by rw [Finset.mem_range] at hk; omega
  set x : ℝ := (P.n k : ℝ) * P.w k ^ 2 with hxdef
  have hx : 1 ≤ x := hbig k hk'
  have h2 : (2 : ℝ) ≤ Real.exp (3 / 4) := by
    have := Real.quadratic_le_exp_of_nonneg (x := 3 / 4) (by norm_num)
    nlinarith
  have h3 : 2 * Real.exp (-(3 / 4)) ≤ 1 := by
    rw [Real.exp_neg]
    calc 2 * (Real.exp (3 / 4))⁻¹ = 2 / Real.exp (3 / 4) := by ring
      _ ≤ 1 := by rw [div_le_one (Real.exp_pos _)]; exact h2
  have hsplit : Real.exp (-x) = Real.exp (-x / 4) * Real.exp (-(3 * x / 4)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hle : Real.exp (-(3 * x / 4)) ≤ Real.exp (-(3 / 4)) := Real.exp_le_exp.2 (by linarith)
  have key : 4 * Real.exp (-x) ≤ 2 * Real.exp (-x / 4) := by
    calc 4 * Real.exp (-x) = 4 * Real.exp (-x / 4) * Real.exp (-(3 * x / 4)) := by rw [hsplit]; ring
      _ ≤ 4 * Real.exp (-x / 4) * Real.exp (-(3 / 4)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 2 * Real.exp (-x / 4) * (2 * Real.exp (-(3 / 4))) := by ring
      _ ≤ 2 * Real.exp (-x / 4) * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 2 * Real.exp (-x / 4) := mul_one _
  calc 4 * ENNReal.ofReal (Real.exp (-x))
      = ENNReal.ofReal (4 * Real.exp (-x)) := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal (2 * Real.exp (-x / 4)) := ENNReal.ofReal_le_ofReal key
    _ = 2 * ENNReal.ofReal (Real.exp (-x / 4)) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

end ScreenPar

namespace ScreenPar

section Hist

variable {X ι : Type} [MeasurableSpace X] [MeasurableSpace ι] (P : ScreenPar) {O : ROracle X}

/-- `H` is the history of a field screen from the input `i` against the parameters `θ`: every round `u < N` observes
the oracle at the point the rule reads. -/
def IsHistF (pc py : ι → X) (i : ι) (θ : ℕ → O.Θ) (H : ℕ → ℝ) : Prop :=
  ∀ u < P.N, H u = O.ev (θ u) (P.pick pc py u (i, H))

variable {pc py : ι → X} {i : ι} {θ : ℕ → O.Θ} {H : ℕ → ℝ}

omit [MeasurableSpace ι] in
/-- The mean of level `k` of a history: the difference of the centred reads of the level's point and the centre, plus
the noise `nzF` at the point the level reads. -/
lemma bmean_of_histF {φ : X → ℝ} (hH : P.IsHistF pc py i θ H) {k : ℕ} (hk : k ≤ P.L) (hn : P.n k ≠ 0) :
    P.bmean k H = (if P.AB k H then φ (py i) - φ (pc i) else 0) +
      P.nzF φ k (if P.AB k H then py i else pc i) (pc i) θ := by
  have hN : 2 * P.start (k + 1) ≤ P.N := by
    unfold N
    have := P.start_mono (show k + 1 ≤ P.L + 1 by omega)
    omega
  have hterm : ∀ u ∈ Finset.Ico (P.start k) (P.start (k + 1)),
      H (2 * u) - H (2 * u + 1) = (if P.AB k H then φ (py i) - φ (pc i) else 0) +
        ((O.ev (θ (2 * u)) (if P.AB k H then py i else pc i) -
            φ (if P.AB k H then py i else pc i)) -
          (O.ev (θ (2 * u + 1)) (pc i) - φ (pc i))) := by
    intro u hu
    rw [Finset.mem_Ico] at hu
    rw [hH (2 * u) (by omega), hH (2 * u + 1) (by omega), P.pick_even H i hk hu.1 hu.2, P.pick_odd]
    split_ifs <;> ring
  unfold bmean nzF
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, P.card_Ico_start, nsmul_eq_mul,
    add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn)]

section Good

variable {φ : X → ℝ}

omit [MeasurableSpace ι] in
/-- A candidate at most `θ` above the centre passes every level. -/
lemma AB_of_leF (hH : P.IsHistF pc py i θ H) (hn : ∀ k ≤ P.L, P.n k ≠ 0)
    (hz : P.GoodF φ (py i) (pc i) θ) (hΔ : φ (py i) - φ (pc i) ≤ P.θ) (k : ℕ) (hk : k ≤ P.L + 1) :
    P.AB k H := by
  induction k with
  | zero => exact fun _ hj => absurd hj (Nat.not_lt_zero _)
  | succ k ih =>
    have ih' := ih (by omega)
    refine P.AB_succ.2 ⟨ih', ?_⟩
    unfold Passes
    rw [bmean_of_histF (φ := φ) P hH (by omega) (hn k (by omega)), ite_eq_left ih', ite_eq_left ih']
    have := (abs_le.1 (hz k (by omega)).1).2
    linarith

omit [MeasurableSpace ι] in
/-- A candidate read at level `k + 1` is at most `θ + 2 w k` above the centre. -/
lemma le_of_AB_succF (hH : P.IsHistF pc py i θ H) (hn : ∀ k ≤ P.L, P.n k ≠ 0)
    (hz : P.GoodF φ (py i) (pc i) θ) {k : ℕ} (hk : k ≤ P.L) (hab : P.AB (k + 1) H) :
    φ (py i) - φ (pc i) ≤ P.θ + 2 * P.w k := by
  obtain ⟨h1, h2⟩ := P.AB_succ.1 hab
  unfold Passes at h2
  rw [bmean_of_histF (φ := φ) P hH hk (hn k hk), ite_eq_left h1, ite_eq_left h1] at h2
  have := (abs_le.1 (hz k hk).1).1
  linarith

omit [MeasurableSpace ι] in
/-- The estimate is `2 θ` or within `w L` of the difference. -/
lemma est_specF (hH : P.IsHistF pc py i θ H) (hn : ∀ k ≤ P.L, P.n k ≠ 0)
    (hz : P.GoodF φ (py i) (pc i) θ) :
    P.est H = 2 * P.θ ∨ |P.est H - (φ (py i) - φ (pc i))| ≤ P.w P.L := by
  unfold est
  by_cases hab : P.AB (P.L + 1) H
  · right
    rw [ite_eq_left hab, bmean_of_histF (φ := φ) P hH le_rfl (hn _ le_rfl)]
    simp only [(P.AB_succ.1 hab).1, ↓reduceIte]
    simpa using (hz P.L le_rfl).1
  · left
    rw [ite_eq_right hab]

omit [MeasurableSpace ι] in
/-- The estimate of a candidate at most `θ` above the centre is within `w L` of the difference. -/
lemma est_of_leF (hH : P.IsHistF pc py i θ H) (hn : ∀ k ≤ P.L, P.n k ≠ 0)
    (hz : P.GoodF φ (py i) (pc i) θ) (hΔ : φ (py i) - φ (pc i) ≤ P.θ) :
    |P.est H - (φ (py i) - φ (pc i))| ≤ P.w P.L := by
  have hab := P.AB_of_leF hH hn hz hΔ (P.L + 1) le_rfl
  unfold est
  rw [ite_eq_left hab, bmean_of_histF (φ := φ) P hH le_rfl (hn _ le_rfl)]
  simp only [(P.AB_succ.1 hab).1, ↓reduceIte]
  simpa using (hz P.L le_rfl).1

end Good

end Hist

end ScreenPar

/-! ### The machine against a random oracle -/

namespace Machine

section ScreenF

variable {X ι β : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace β]

/-- The observation of round `u` of a run from the state `s` against `O` and `θ`: the oracle at the point the round
plays. -/
noncomputable def obsF (M : Machine X ι β) (O : ROracle X) (s : M.S) (θ : ℕ → O.Θ) (u : ℕ) : ℝ :=
  O.ev (θ u) (M.act (M.trajF O s θ u))

variable (P : ScreenPar) {pc py : ι → X} (hpc : Measurable pc) (hpy : Measurable py) {g : ι → ℝ → β}
  (hg : Measurable fun p : ι × ℝ => g p.1 p.2)

/-- The state of a screen in round `t ≤ N`: the round, the input and the observations of the rounds before. -/
lemma screen_trajF (O : ROracle X) (i : ι) (θ : ℕ → O.Θ) : ∀ t ≤ P.N,
    (screen P hpc hpy hg).trajF O ((screen P hpc hpy hg).init i ()) θ t =
      (t, (i, fun u => if u < t then (screen P hpc hpy hg).obsF O ((screen P hpc hpy hg).init i ()) θ u else 0))
  | 0, _ => by
    refine Prod.ext rfl (Prod.ext rfl (funext fun u => ?_))
    simp only [trajF_zero, not_lt_zero, ite_false]
    rfl
  | t + 1, ht => by
    have ih := screen_trajF O i θ t (by omega)
    have hnm : (screen P hpc hpy hg).trajF O ((screen P hpc hpy hg).init i ()) θ t ∉
        (screen P hpc hpy hg).halt := by
      rw [ih]; show ¬ P.N ≤ t; omega
    rw [trajF_succ_of_not_mem hnm, ih]
    refine Prod.ext rfl (Prod.ext rfl (funext fun u => ?_))
    show Function.update _ t _ u = _
    rcases lt_trichotomy u t with hu | rfl | hu
    · simp only [Function.update_of_ne hu.ne, hu, show u < t + 1 by omega, ↓reduceIte]
    · simp only [Function.update_self, show u < u + 1 by omega, ↓reduceIte, obsF, ih]
    · simp only [Function.update_of_ne (show u ≠ t by omega), show ¬ u < t by omega,
        show ¬ u < t + 1 by omega, ↓reduceIte]

/-- The history of a field screen at its end. -/
noncomputable def screenHistF (O : ROracle X) (i : ι) (θ : ℕ → O.Θ) : ℕ → ℝ :=
  ((screen P hpc hpy hg).trajF O ((screen P hpc hpy hg).init i ()) θ P.N).2.2

lemma screenHistF_apply (O : ROracle X) (i : ι) (θ : ℕ → O.Θ) (u : ℕ) :
    screenHistF P hpc hpy hg O i θ u =
      if u < P.N then (screen P hpc hpy hg).obsF O ((screen P hpc hpy hg).init i ()) θ u else 0 := by
  unfold screenHistF
  rw [screen_trajF P hpc hpy hg O i θ P.N le_rfl]

lemma measurable_screenHistF (O : ROracle X) (i : ι) :
    Measurable fun θ : ℕ → O.Θ => screenHistF P hpc hpy hg O i θ :=
  measurable_snd.comp (measurable_snd.comp ((measurable_trajF (M := screen P hpc hpy hg) (O := O) P.N).comp
    (measurable_const.prodMk measurable_id)))

/-- The point read in round `t < N`, through the history at the end. -/
lemma screen_actF (O : ROracle X) (i : ι) (θ : ℕ → O.Θ) {t : ℕ} (ht : t < P.N) :
    (screen P hpc hpy hg).act ((screen P hpc hpy hg).trajF O ((screen P hpc hpy hg).init i ()) θ t) =
      P.pick pc py t (i, screenHistF P hpc hpy hg O i θ) := by
  rw [screen_trajF P hpc hpy hg O i θ t ht.le]
  show P.pick pc py t (i, _) = _
  unfold ScreenPar.pick
  have hiff : (fun u => if u < t then (screen P hpc hpy hg).obsF O ((screen P hpc hpy hg).init i ()) θ u else 0)
      ∈ P.readsCand t ↔ screenHistF P hpc hpy hg O i θ ∈ P.readsCand t := by
    refine and_congr_right fun _ => P.alive_congr fun v hv => ?_
    rw [screenHistF_apply, ite_eq_left (show v < t by omega), ite_eq_left (show v < P.N by omega)]
  by_cases h : screenHistF P hpc hpy hg O i θ ∈ P.readsCand t
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h]

/-- The history at the end is a history of the rule. -/
lemma isHist_screenHistF (O : ROracle X) (i : ι) (θ : ℕ → O.Θ) :
    P.IsHistF pc py i θ (screenHistF P hpc hpy hg O i θ) := by
  intro u hu
  rw [screenHistF_apply, ite_eq_left hu, ← screen_actF P hpc hpy hg O i θ hu]
  rfl

/-- The bill of a field screen: level `k` reads `n k` times the candidate (or the centre, once a level failed) and
`n k` times the centre. -/
lemma screen_costF_eq (O : ROracle X) (b : X → ENNReal) (i : ι) (θ : ℕ → O.Θ) :
    (screen P hpc hpy hg).costF O b (screen P hpc hpy hg).bound ((screen P hpc hpy hg).init i ()) θ =
      ∑ k ∈ Finset.range (P.L + 1),
        (P.n k : ENNReal) * (b (if P.AB k (screenHistF P hpc hpy hg O i θ) then py i else pc i) + b (pc i)) := by
  have hplay : ∀ t ∈ Finset.range P.N, (screen P hpc hpy hg).haltᶜ.indicator
      (fun s' => b ((screen P hpc hpy hg).act s'))
      ((screen P hpc hpy hg).trajF O ((screen P hpc hpy hg).init i ()) θ t) =
      b (P.pick pc py t (i, screenHistF P hpc hpy hg O i θ)) := by
    intro t ht
    rw [Finset.mem_range] at ht
    have hnm : (screen P hpc hpy hg).trajF O ((screen P hpc hpy hg).init i ()) θ t ∈
        (screen P hpc hpy hg).haltᶜ := by
      rw [screen_trajF P hpc hpy hg O i θ t ht.le]; show ¬ P.N ≤ t; omega
    rw [Set.indicator_of_mem hnm, screen_actF P hpc hpy hg O i θ ht]
  unfold costF
  change ∑ t ∈ Finset.range P.N, _ = _
  rw [Finset.sum_congr rfl hplay, Finset.range_eq_Ico, show (0 : ℕ) = 2 * 0 by rfl, ScreenPar.N,
    sum_Ico_pairs _ (Nat.zero_le _), ← P.start_zero, sum_Ico_blocks P.start P.start_mono _ (P.L + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hblock : ∀ u ∈ Finset.Ico (P.start k) (P.start (k + 1)),
      b (P.pick pc py (2 * u) (i, screenHistF P hpc hpy hg O i θ)) +
        b (P.pick pc py (2 * u + 1) (i, screenHistF P hpc hpy hg O i θ)) =
        b (if P.AB k (screenHistF P hpc hpy hg O i θ) then py i else pc i) + b (pc i) := by
    intro u hu
    rw [Finset.mem_Ico] at hu
    rw [P.pick_even _ i (by omega) hu.1 hu.2, P.pick_odd]
  rw [Finset.sum_congr rfl hblock, Finset.sum_const, P.card_Ico_start, nsmul_eq_mul]

/-- The expected bill of a field screen is the integral of its bill over the parameter sequence. -/
lemma screen_ecostF_eq (O : ROracle X) {b : X → ENNReal} (hb : Measurable b) (i : ι) :
    (screen P hpc hpy hg).ecostF O b i =
      ∫⁻ θ, (screen P hpc hpy hg).costF O b (screen P hpc hpy hg).bound
        ((screen P hpc hpy hg).init i ()) θ ∂O.seqLaw := by
  rw [ecostF_eq_valF (M := screen P hpc hpy hg) (O := O) hb i]
  change ∫⁻ ω, _ ∂(Measure.dirac ()) = _
  rw [lintegral_dirac]
  simp only [valF, add_zero]

/-- The expected bill of a field screen: a bound `A` on the good event, a bound `B` everywhere. -/
lemma screen_ecostF_le (O : ROracle X) {b : X → ENNReal} (hb : Measurable b) (i : ι) {φ : X → ℝ} {A B : ENNReal}
    (hA : ∀ θ : ℕ → O.Θ, P.GoodF φ (py i) (pc i) θ →
      (screen P hpc hpy hg).costF O b (screen P hpc hpy hg).bound ((screen P hpc hpy hg).init i ()) θ ≤ A)
    (hB : ∀ θ : ℕ → O.Θ,
      (screen P hpc hpy hg).costF O b (screen P hpc hpy hg).bound ((screen P hpc hpy hg).init i ()) θ ≤ B) :
    (screen P hpc hpy hg).ecostF O b i ≤ A + B * O.seqLaw {θ : ℕ → O.Θ | ¬ P.GoodF φ (py i) (pc i) θ} := by
  rw [screen_ecostF_eq P hpc hpy hg O hb i]
  calc ∫⁻ θ, (screen P hpc hpy hg).costF O b (screen P hpc hpy hg).bound
        ((screen P hpc hpy hg).init i ()) θ ∂O.seqLaw
      ≤ ∫⁻ θ, (A + {θ : ℕ → O.Θ | ¬ P.GoodF φ (py i) (pc i) θ}.indicator (fun _ => B) θ) ∂O.seqLaw := by
        refine lintegral_mono fun θ => ?_
        by_cases hz : P.GoodF φ (py i) (pc i) θ
        · exact (hA θ hz).trans le_self_add
        · rw [Set.indicator_of_mem (show θ ∈ {θ : ℕ → O.Θ | ¬ P.GoodF φ (py i) (pc i) θ} from hz)]
          exact (hB θ).trans le_add_self
    _ = A + ∫⁻ θ, {θ : ℕ → O.Θ | ¬ P.GoodF φ (py i) (pc i) θ}.indicator (fun _ => B) θ ∂O.seqLaw :=
        lintegral_const_add_prob _ _
    _ ≤ A + B * O.seqLaw {θ : ℕ → O.Θ | ¬ P.GoodF φ (py i) (pc i) θ} :=
        add_le_add le_rfl (lintegral_indicator_const_le _ _)

/-- The law of the output of a field screen. -/
lemma screen_olawF_apply (O : ROracle X) (i : ι) {A : Set β} (hA : MeasurableSet A) :
    (screen P hpc hpy hg).olawF O i A =
      O.seqLaw {θ : ℕ → O.Θ | g i (P.est (screenHistF P hpc hpy hg O i θ)) ∈ A} := by
  have hF : Measurable fun θ : ℕ → O.Θ => g i (P.est (screenHistF P hpc hpy hg O i θ)) :=
    hg.comp (measurable_const.prodMk (P.measurable_est.comp (measurable_screenHistF P hpc hpy hg O i)))
  rw [olawF_apply (M := screen P hpc hpy hg) (O := O) i hA]
  change ∫⁻ ω, _ ∂(Measure.dirac ()) = _
  rw [lintegral_dirac]
  simp only [valF, costF_zero_bill, zero_add]
  show _ = O.seqLaw ((fun θ : ℕ → O.Θ => g i (P.est (screenHistF P hpc hpy hg O i θ))) ⁻¹' A)
  rw [← lintegral_indicator_one (hF hA)]
  refine lintegral_congr fun θ => ?_
  have h2 : ((screen P hpc hpy hg).trajF O ((screen P hpc hpy hg).init i ()) θ P.N).2.1 = i :=
    congrArg (fun s => s.2.1) (screen_trajF P hpc hpy hg O i θ P.N le_rfl)
  show A.indicator 1 (g ((screen P hpc hpy hg).trajF O ((screen P hpc hpy hg).init i ()) θ P.N).2.1
    (P.est ((screen P hpc hpy hg).trajF O ((screen P hpc hpy hg).init i ()) θ P.N).2.2)) = _
  rw [h2]
  rfl

/-- On the good event the output lies in every set that holds the outputs the estimate allows. -/
theorem screen_olawF_compl_le (O : ROracle X) (hn : ∀ k ≤ P.L, P.n k ≠ 0) (i : ι) {φ : X → ℝ}
    {A : Set β} (hA : MeasurableSet A)
    (hgA : ∀ e : ℝ, (e = 2 * P.θ ∨ |e - (φ (py i) - φ (pc i))| ≤ P.w P.L) →
      (φ (py i) - φ (pc i) ≤ P.θ → |e - (φ (py i) - φ (pc i))| ≤ P.w P.L) → g i e ∈ A) :
    (screen P hpc hpy hg).olawF O i Aᶜ ≤ O.seqLaw {θ : ℕ → O.Θ | ¬ P.GoodF φ (py i) (pc i) θ} := by
  rw [screen_olawF_apply P hpc hpy hg O i hA.compl]
  refine measure_mono fun θ hθ hgood => hθ ?_
  have hH := isHist_screenHistF P hpc hpy hg O i θ
  exact hgA _ (P.est_specF hH hn hgood) (P.est_of_leF hH hn hgood)

end ScreenF

end Machine

end BcoDim.Lib.Bandit
