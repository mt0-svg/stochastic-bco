/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.LeaderRep
public import BcoDim.Oct30.Count.Leader
public import BcoDim.Oct30.Count.Defs
public import BcoDim.Oct30.Model.PSimulate
public import BcoDim.Oct30.Model.N3.PSimulate
public import BcoDim.Oct30.Model.ParamCount
public import BcoDim.Oct30.Model.ValueTest

@[expose] public section

/-!
# The black-box leader as one machine with its parameter in the input

Lemma 7.2 and Lemma 7.6 of the paper, the part common to both, as a machine `bbLeader` from a parameter `θ`
(in Lemma 7.7 of the paper, the frames, the level and the direction) to a flag and a point, playing points of
`Euc d` against a loss `ℓ` with unit noise:

* the attempt `bbAtt`: a learner `B` (a machine of the physical game on `Euc d`) run for `T` rounds on the loss
  `Φ θ q = r (ℓ (Rinv θ q) + hk θ (Rinv θ q))` (`bbLoss`), each of its plays `q` read by one play of `ℓ` at
  `Rinv θ (retr q)` with the known term `hk θ` added, the read scaled by `r` and an independent Gaussian of variance
  `σ² = 1 - r²` added (`PMachine.simulate`); its candidate is `Rinv θ (retr q̄)` for the mean play `q̄`;
* the test `bbTest`: no play off `lead θ`, else the value test `VP` of `ℓ - lam θ` (the known `- lam θ` added by a
  simulation, so that the levels of `VP` are fixed and the level `lam θ` is read from the parameter);
* `R` rounds and the filter of Count/LeaderRep.lean (`pLeaderOut`, frozen at `θ` it is `leaderOut`).

At every `θ`, with `δ = noise {¬ VP.Good}`:
* `bbLeader_returned`: on every path a returned point is in `lead θ`;
* a returned point has `ℓ - lam θ ≥ hi` with probability at most `R δ`;
* if `Φ θ ∈ LossB d`, `B` has mean regret at most `ε` over its first `T` plays on `LossB d`, and every
  `q` with `excess (Φ θ) q ≤ 4 ε` gives a candidate in `lead θ` with `ℓ - lam θ < lo`, then the procedure stops with
  probability at most `4^{-R} + 2 R δ` (Jensen, then Markov's inequality);
* the bill is at most `R` times the bill of the first `T` plays of `B` on `Φ θ` billed at the
  played points, plus a bound of the bill of one test on `lead θ`;
* `bbLeader_bound`: at most `R (T + N)` plays on every path.

Under the noise class of Lemma 2.1 of the paper, for
`N ∈ noiseN3`: `δ` is any bound of `noiseOf N' {¬ VP.Good}` over `N' ∈ noiseN3`, `r² + σ² ≤ 1`, and the bounds on `B`
are asked under every noise sequence of the class (the attempt sees the completed laws `complSeq r σ N'`); the bill
is at most `R (BA + Ct)` for a bound `BA` of the bill of the first `T` plays of `B` under the class.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BcoDim.Oct30.Count

open BcoDim.Oct30 BcoDim.Oct30.Machine

/-! ### The leader with a parameter -/

section PLeader

variable {Θ X Y : Type} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y] [Inhabited X]
  (PAtt : PMachine Θ X Unit Y) (PTst : PMachine Θ X Y (Bool × Y)) {lead : Θ → Set Y}
  (hlead : MeasurableSet {p : Θ × Y | p.2 ∈ lead p.1})

omit [MeasurableSpace X] [Inhabited X] in
lemma measurableSet_pFound : MeasurableSet {p : Θ × (Bool × Y) | p.2 ∈ {s : Bool × Y | s.1 = true}} :=
  measurableSet_found.preimage measurable_snd

omit [MeasurableSpace X] [Inhabited X] in
include hlead in
lemma measurable_pLrFilter : Measurable fun p : Θ × (Bool × Y) => lrFilter (lead p.1) p.2 := by
  classical
  have hA : MeasurableSet {p : Θ × (Bool × Y) | p.2.1 = true ∧ p.2.2 ∈ lead p.1} :=
    (measurableSet_found.preimage measurable_snd).inter
      (hlead.preimage (measurable_fst.prodMk measurable_snd.snd))
  exact Measurable.ite hA (measurable_const.prodMk measurable_snd.snd) (measurable_const.prodMk measurable_snd.snd)

/-- One round at the parameter. -/
noncomputable def pLrRound : PMachine Θ X (Bool × Y) (Bool × Y) :=
  PMachine.condM (PMachine.pure (fun _ => id) measurable_snd)
    ((PMachine.andThen PAtt PTst).comap (fun _ _ => ()) measurable_const)
    (A := fun _ => {s : Bool × Y | s.1 = true}) measurableSet_pFound

/-- `R` rounds and the filter, at the parameter. -/
noncomputable def pLeaderOut (y0 : Y) (R : ℕ) : PMachine Θ X Unit (Bool × Y) :=
  PMachine.andThen
    (PMachine.andThen (PMachine.pure (fun _ _ => (false, y0)) measurable_const)
      (PMachine.iterM (pLrRound PAtt PTst) R))
    (PMachine.pure (fun θ s => lrFilter (lead θ) s) (measurable_pLrFilter hlead))

lemma freeze_pLrRound (θ : Θ) : (pLrRound PAtt PTst).freeze θ = lrRound (PAtt.freeze θ) (PTst.freeze θ) := rfl

lemma freeze_pLeaderOut (θ : Θ) (y0 : Y) (R : ℕ) :
    (pLeaderOut PAtt PTst hlead y0 R).freeze θ =
      leaderOut (PAtt.freeze θ) (PTst.freeze θ) (PMachine.measurableSet_slice hlead θ) y0 R := by
  unfold pLeaderOut
  rw [PMachine.freeze_andThen, PMachine.freeze_andThen, PMachine.freeze_iterM, freeze_pLrRound]
  rfl

/-- The leader with its parameter in the input. -/
noncomputable def leaderMach (y0 : Y) (R : ℕ) : Machine X Θ (Bool × Y) :=
  (pLeaderOut PAtt PTst hlead y0 R).toMachine.comap (fun θ => (θ, ())) (measurable_id.prodMk measurable_const)

variable {ℓ : X → ℝ} {b : X → ℝ≥0∞}

lemma leaderMach_olawN (N : NoiseSeq) (θ : Θ) (y0 : Y) (R : ℕ) :
    (leaderMach PAtt PTst hlead y0 R).olawN N ℓ θ =
      (leaderOut (PAtt.freeze θ) (PTst.freeze θ) (PMachine.measurableSet_slice hlead θ) y0 R).olawN N ℓ () := by
  rw [leaderMach, olawN_comap, PMachine.olawN_toMachine, freeze_pLeaderOut]

lemma leaderMach_ecostN (N : NoiseSeq) (θ : Θ) (y0 : Y) (R : ℕ) :
    (leaderMach PAtt PTst hlead y0 R).ecostN N ℓ b θ =
      (leaderOut (PAtt.freeze θ) (PTst.freeze θ) (PMachine.measurableSet_slice hlead θ) y0 R).ecostN N ℓ b () := by
  rw [leaderMach, ecostN_comap, PMachine.ecostN_toMachine, freeze_pLeaderOut]

omit [MeasurableSpace Θ] [MeasurableSpace Y] [Inhabited X] in
/-- The run of a machine read through a map of its input is the run of the machine. -/
lemma traj_comap {ι ι' α : Type} [MeasurableSpace ι] [MeasurableSpace ι'] [MeasurableSpace α] (M : Machine X ι α)
    (h : ι' → ι) (hh : Measurable h) (ℓ : X → ℝ) (s : M.S) (z : ℕ → ℝ) :
    ∀ t, (M.comap h hh).traj ℓ s z t = M.traj ℓ s z t
  | 0 => rfl
  | t + 1 => by
    have ih := traj_comap M h hh ℓ s z t
    by_cases hs : M.traj ℓ s z t ∈ M.halt
    · rw [Machine.traj_succ_of_mem (by rw [ih]; exact hs), ih, Machine.traj_succ_of_mem hs]
    · rw [Machine.traj_succ_of_not_mem (by rw [ih]; exact hs), ih, Machine.traj_succ_of_not_mem hs]

/-- Every output value of the leader at `θ` is a value of the filter. -/
lemma pLeaderOut_out_mem (θ : Θ) (y0 : Y) (R : ℕ) (s : (pLeaderOut PAtt PTst hlead y0 R).S) :
    ∃ s', (pLeaderOut PAtt PTst hlead y0 R).out θ s = lrFilter (lead θ) s' := by
  rcases s with x | s₂
  · exact ⟨_, rfl⟩
  · exact ⟨s₂, rfl⟩

/-- On every path a returned point is in `lead θ`. -/
lemma leaderMach_returned (θ : Θ) (y0 : Y) (R : ℕ) (ω : (leaderMach PAtt PTst hlead y0 R).Ω) (z : ℕ → ℝ)
    (h : (runOut (leaderMach PAtt PTst hlead y0 R) ℓ θ ω z).1 = true) :
    (runOut (leaderMach PAtt PTst hlead y0 R) ℓ θ ω z).2 ∈ lead θ := by
  classical
  have e : runOut (leaderMach PAtt PTst hlead y0 R) ℓ θ ω z =
      (pLeaderOut PAtt PTst hlead y0 R).out θ (((pLeaderOut PAtt PTst hlead y0 R).freeze θ).traj ℓ
        ((pLeaderOut PAtt PTst hlead y0 R).init θ () ω) z (pLeaderOut PAtt PTst hlead y0 R).bound) := by
    unfold runOut leaderMach Machine.final
    rw [traj_comap]
    show (pLeaderOut PAtt PTst hlead y0 R).toMachine.out ((pLeaderOut PAtt PTst hlead y0 R).toMachine.traj ℓ
      (θ, (pLeaderOut PAtt PTst hlead y0 R).init θ () ω) z (pLeaderOut PAtt PTst hlead y0 R).bound) = _
    rw [PMachine.traj_toMachine]
  obtain ⟨s', hs'⟩ := pLeaderOut_out_mem PAtt PTst hlead θ y0 R (((pLeaderOut PAtt PTst hlead y0 R).freeze θ).traj ℓ
    ((pLeaderOut PAtt PTst hlead y0 R).init θ () ω) z (pLeaderOut PAtt PTst hlead y0 R).bound)
  rw [e, hs'] at h ⊢
  unfold lrFilter at h ⊢
  split_ifs at h ⊢ with hc
  · exact hc.2

end PLeader

/-! ### The number of plays -/

section Bound

variable {X β : Type} [MeasurableSpace X] [MeasurableSpace β] [Inhabited X]

lemma pIterM_bound {Θ : Type} [MeasurableSpace Θ] (M : PMachine Θ X β β) :
    ∀ n, (PMachine.iterM M n).bound = n * M.bound
  | 0 => by rw [zero_mul]; rfl
  | n + 1 => by
    show M.bound + (PMachine.iterM M n).bound = _
    rw [pIterM_bound M n]
    ring

end Bound

/-! ### The attempt: the black box on its loss, and the image of its mean play -/

section Att

variable {Θ : Type} [MeasurableSpace Θ] {d : ℕ} (B : Machine (Euc d) Unit (Euc d)) (T : ℕ)
  {Rinv : Θ → Euc d → Euc d} (hR : Measurable fun p : Θ × Euc d => Rinv p.1 p.2)
  {hk : Θ → Euc d → ℝ} (hhk : Measurable fun p : Θ × Euc d => hk p.1 p.2) (r σ : ℝ)

include hR in
lemma measurable_bbPt : Measurable fun p : Θ × Euc d => Rinv p.1 (retr p.2) :=
  hR.comp (measurable_fst.prodMk ((continuous_retr (D := d)).measurable.comp measurable_snd))

include hR hhk in
lemma measurable_bbKnown : Measurable fun p : Θ × Euc d => hk p.1 (Rinv p.1 (retr p.2)) :=
  hhk.comp (measurable_fst.prodMk (measurable_bbPt hR))

/-- The loss of the black box at `θ`: `Φ θ q = r (ℓ (Rinv θ q) + hk θ (Rinv θ q))`. -/
noncomputable def bbLoss (ℓ : Euc d → ℝ) (Rinv : Θ → Euc d → Euc d) (hk : Θ → Euc d → ℝ) (r : ℝ) (θ : Θ)
    (q : Euc d) : ℝ :=
  r * (ℓ (Rinv θ q) + hk θ (Rinv θ q))

/-- The attempt: `B` run for `T` rounds on `Φ θ` through the simulation, then `Rinv θ (retr q̄)`. -/
noncomputable def bbAtt : PMachine Θ (Euc d) Unit (Euc d) :=
  PMachine.simulate (PMachine.const (runMean B T)) (A := fun θ q => Rinv θ (retr q)) (measurable_bbPt hR)
    (h := fun θ q => hk θ (Rinv θ (retr q))) (measurable_bbKnown hR hhk) (r := fun _ => r) measurable_const
    (σ := fun _ => σ) measurable_const (g := fun θ q => Rinv θ (retr q)) (measurable_bbPt hR)

variable {ℓ : Euc d → ℝ} {b : Euc d → ℝ≥0∞}

include hR hhk in
lemma measurable_bbLoss_retr (hℓ : Measurable ℓ) (θ : Θ) : Measurable (physOracle (bbLoss ℓ Rinv hk r θ)) :=
  measurable_const.mul ((hℓ.comp ((measurable_bbPt hR).comp measurable_prodMk_left)).add
    ((measurable_bbKnown hR hhk).comp measurable_prodMk_left))

/-- The bill of the attempt under `N`: the bill of the first `T` plays of `B` on `Φ θ`, billed at the played points,
under the completed laws `complSeq r σ N`. -/
lemma bbAtt_ecostN (hℓ : Measurable ℓ) (hb : Measurable b) (N : NoiseSeq) (θ : Θ) :
    ((bbAtt B T hR hhk r σ).freeze θ).ecostN N ℓ b () =
      B.elvalN (complSeq r σ N) (physOracle (bbLoss ℓ Rinv hk r θ)) (fun q => b (Rinv θ (retr q))) T () := by
  rw [← PMachine.ecostN_toMachine]
  unfold bbAtt
  rw [PMachine.ecostN_simulate _ _ _ _ _ _ hℓ hb N θ, PMachine.freeze_const]
  exact runMean_ecostN B T (measurable_bbLoss_retr hR hhk r hℓ θ)
    (hb.comp ((measurable_bbPt hR).comp measurable_prodMk_left)) _ ()

/-- The output law of the attempt under `N`: the image of the law of the mean play under `complSeq r σ N`. -/
lemma bbAtt_olawN (hℓ : Measurable ℓ) (N : NoiseSeq) (θ : Θ) :
    ((bbAtt B T hR hhk r σ).freeze θ).olawN N ℓ () =
      ((runMean B T).olawN (complSeq r σ N) (physOracle (bbLoss ℓ Rinv hk r θ)) ()).map
        (fun q => Rinv θ (retr q)) := by
  rw [← PMachine.olawN_toMachine]
  unfold bbAtt
  rw [PMachine.olawN_simulate _ _ _ _ _ _ hℓ N θ]
  rfl

/-- **Jensen and Markov** under the class N3: if `Φ θ ∈ LossB d`, `r² + σ² ≤ 1` and `B` has mean regret at most `ε`
over its first `T` plays under every noise sequence of the class, a candidate is in `Gd` except with probability at
most `1/4`, when every `q` with `excess (Φ θ) q ≤ 4 ε` gives a candidate in `Gd`. -/
theorem bbAtt_olawN_compl_le (hℓ : Measurable ℓ) (θ : Θ) (hmix : r ^ 2 + σ ^ 2 ≤ 1)
    (hΦ : bbLoss ℓ Rinv hk r θ ∈ LossB d) (hT : 1 ≤ T) {ε : ℝ} (hε : 0 < ε)
    (hB : ∀ N ∈ noiseN3, B.elvalN N (physOracle (bbLoss ℓ Rinv hk r θ)) (physBill (bbLoss ℓ Rinv hk r θ)) T () ≤
      ENNReal.ofReal (ε * T))
    {Gd : Set (Euc d)} (hGd : MeasurableSet Gd)
    (hgood : ∀ q, excess (bbLoss ℓ Rinv hk r θ) q ≤ 4 * ε → Rinv θ (retr q) ∈ Gd) {N : NoiseSeq}
    (hN : N ∈ noiseN3) :
    ((bbAtt B T hR hhk r σ).freeze θ).olawN N ℓ () Gdᶜ ≤ 1 / 4 := by
  set Φ := bbLoss ℓ Rinv hk r θ
  set μ := (runMean B T).olawN (complSeq r σ N) (physOracle Φ) ()
  have hpt : Measurable fun q : Euc d => Rinv θ (retr q) := (measurable_bbPt hR).comp measurable_prodMk_left
  rw [bbAtt_olawN B T hR hhk r σ hℓ N θ, Measure.map_apply hpt hGd.compl]
  have hex : Measurable fun q => ENNReal.ofReal (excess Φ q) :=
    ENNReal.measurable_ofReal.comp ((LossB.measurable_physOracle hΦ).sub_const _)
  have hsub : (fun q => Rinv θ (retr q)) ⁻¹' Gdᶜ ⊆
      {q | ENNReal.ofReal (4 * ε) ≤ ENNReal.ofReal (excess Φ q)} := by
    intro q hq
    simp only [Set.mem_preimage, Set.mem_compl_iff] at hq
    have : 4 * ε < excess Φ q := lt_of_not_ge fun h => hq (hgood q h)
    exact ENNReal.ofReal_le_ofReal this.le
  have hM := mul_meas_ge_le_lintegral₀ (μ := μ) hex.aemeasurable (ENNReal.ofReal (4 * ε))
  have hJ := runMean_lintegral_excessN B T hΦ hT (complSeq r σ N) ()
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hI : ∫⁻ q, ENNReal.ofReal (excess Φ q) ∂μ ≤ ENNReal.ofReal ε := by
    refine hJ.trans ?_
    calc (T : ℝ≥0∞)⁻¹ * B.elvalN (complSeq r σ N) (physOracle Φ) (physBill Φ) T ()
        ≤ (T : ℝ≥0∞)⁻¹ * ENNReal.ofReal (ε * T) := mul_le_mul_right (hB _ (complSeq_mem_noiseN3 hN hmix)) _
      _ = ENNReal.ofReal ε := by
        rw [ENNReal.ofReal_mul hε.le, ENNReal.ofReal_natCast, mul_comm, mul_assoc,
          ENNReal.mul_inv_cancel (by exact_mod_cast hT0.ne') (ENNReal.natCast_ne_top T), mul_one]
  have h4 : ENNReal.ofReal ε * (4 * μ ((fun q => Rinv θ (retr q)) ⁻¹' Gdᶜ)) ≤ ENNReal.ofReal ε * 1 := by
    have h := (mul_le_mul_right (measure_mono hsub) _).trans (hM.trans hI)
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_comm (4 : ℝ≥0∞), mul_assoc] at h
    rwa [mul_one]
  have hε0 : ENNReal.ofReal ε ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hε
  have h1 := (ENNReal.mul_le_mul_iff_right hε0 ENNReal.ofReal_ne_top).1 h4
  rw [one_div, ENNReal.le_inv_iff_mul_le, mul_comm]
  exact h1

end Att

/-! ### Bills of the first plays -/

section Bill

variable {d : ℕ} {ι : Type} [MeasurableSpace ι] (M : Machine (Euc d) ι (Euc d)) {ℓ : Euc d → ℝ}

/-- A bound on the expected loss value under a noise sequence `N`, from a bound on the bill. -/
lemma elvalN_le_of_bill_le {b₁ b₂ : Euc d → ℝ≥0∞} {c k : ℝ≥0∞} (hc : c ≠ ⊤) (h : ∀ q, b₁ q ≤ c * b₂ q + k)
    (N : NoiseSeq) (T : ℕ) (i : ι) : M.elvalN N ℓ b₁ T i ≤ c * M.elvalN N ℓ b₂ T i + T * k := by
  unfold Machine.elvalN Machine.lvalN Machine.playN
  have hsum : ∀ (s : M.S) (z : ℕ → ℝ), ∑ t ∈ Finset.range T, b₁ (M.playPt (M.traj ℓ s z t)) ≤
      c * ∑ t ∈ Finset.range T, b₂ (M.playPt (M.traj ℓ s z t)) + T * k := by
    intro s z
    calc ∑ t ∈ Finset.range T, b₁ (M.playPt (M.traj ℓ s z t))
        ≤ ∑ t ∈ Finset.range T, (c * b₂ (M.playPt (M.traj ℓ s z t)) + k) := Finset.sum_le_sum fun t _ => h _
      _ = c * ∑ t ∈ Finset.range T, b₂ (M.playPt (M.traj ℓ s z t)) + T * k := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ∫⁻ ω, ∫⁻ z, ∑ t ∈ Finset.range T, b₁ (M.playPt (M.traj ℓ (M.init i ω) z t)) ∂noiseOf N ∂M.μ
      ≤ ∫⁻ ω, (c * ∫⁻ z, ∑ t ∈ Finset.range T, b₂ (M.playPt (M.traj ℓ (M.init i ω) z t)) ∂noiseOf N + T * k)
          ∂M.μ := by
        refine lintegral_mono fun ω => ?_
        calc ∫⁻ z, ∑ t ∈ Finset.range T, b₁ (M.playPt (M.traj ℓ (M.init i ω) z t)) ∂noiseOf N
            ≤ ∫⁻ z, (c * ∑ t ∈ Finset.range T, b₂ (M.playPt (M.traj ℓ (M.init i ω) z t)) + T * k) ∂noiseOf N :=
              lintegral_mono fun z => hsum _ z
          _ = c * ∫⁻ z, ∑ t ∈ Finset.range T, b₂ (M.playPt (M.traj ℓ (M.init i ω) z t)) ∂noiseOf N + T * k := by
              rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ hc, lintegral_const,
                measure_univ, mul_one]
    _ = c * ∫⁻ ω, ∫⁻ z, ∑ t ∈ Finset.range T, b₂ (M.playPt (M.traj ℓ (M.init i ω) z t)) ∂noiseOf N ∂M.μ +
          T * k := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ hc, lintegral_const, measure_univ,
          mul_one]

end Bill

/-! ### The test: no play off `lead θ`, else the value test of `ℓ - lam θ` -/

section Test

variable {Θ : Type} [MeasurableSpace Θ] {d : ℕ} (VP : VTestPar) {lam : Θ → ℝ} (hlam : Measurable lam)
  {lead : Θ → Set (Euc d)} (hlead : MeasurableSet {p : Θ × Euc d | p.2 ∈ lead p.1})

/-- The value test of `ℓ - lam θ` at the levels of `VP`: the known term `- lam θ` is added by a simulation. -/
noncomputable def bbVTest : PMachine Θ (Euc d) (Euc d) (Bool × Euc d) :=
  PMachine.simulate (PMachine.const (vtest VP (px := id) measurable_id (g := fun y a => (a, y)) measurable_swapBool))
    (A := fun _ y => y) measurable_snd (h := fun θ _ => -lam θ) (hlam.comp measurable_fst).neg
    (r := fun _ => 1) measurable_const (σ := fun _ => 0) measurable_const (g := fun _ s => s) measurable_snd

/-- The test of a candidate at `θ`. -/
noncomputable def bbTest : PMachine Θ (Euc d) (Euc d) (Bool × Euc d) :=
  PMachine.condM (bbVTest VP hlam)
    (PMachine.pure (fun _ y => (false, y)) (measurable_const.prodMk measurable_snd)) hlead

lemma freeze_bbTest (θ : Θ) :
    (bbTest VP hlam hlead).freeze θ = lrTest (PMachine.measurableSet_slice hlead θ) ((bbVTest VP hlam).freeze θ) :=
  rfl

variable {ℓ : Euc d → ℝ} {b : Euc d → ℝ≥0∞}

/-- The simulated value test has the property `TestSpecN` of a value test of `ℓ - lam θ`, for every bound `δ` of
the probability of the bad event of `VP` under the class N3. -/
lemma testSpecN_bbVTest (hℓ : Measurable ℓ) (hn : ∀ k ≤ VP.L, VP.n k ≠ 0) (hL : VP.lo ≤ VP.hi - 2 * VP.w VP.L)
    {δ : ℝ≥0∞} (hδ : ∀ N ∈ noiseN3, noiseOf N {z | ¬ VP.Good z} ≤ δ) (θ : Θ) :
    TestSpecN ((bbVTest VP hlam).freeze θ) ℓ (lead θ) (fun y => ℓ y - lam θ) VP.lo VP.hi δ := by
  intro N hN y _ A hA hgA
  rw [← PMachine.olawN_toMachine]
  unfold bbVTest
  rw [PMachine.olawN_simulate _ _ _ _ _ _ hℓ N θ y, PMachine.freeze_const, Measure.map_id']
  have hℓ' : Measurable fun q : Euc d => (fun _ : Θ => (1 : ℝ)) θ * (ℓ q + -lam θ) :=
    measurable_const.mul (hℓ.add measurable_const)
  refine (vtest_olawN_compl_le VP measurable_id measurable_swapBool hℓ' hn hL _ y hA
    (fun a h1 h2 => hgA a ?_ ?_)).trans (hδ _ (complSeq_mem_noiseN3 hN (by norm_num)))
  · intro ha
    have := h1 ha
    simp only [id, one_mul] at this
    linarith
  · intro ha
    have := h2 ha
    simp only [id, one_mul] at this
    linarith

/-- The bill of a test under the class N3: on `lead θ`, that of the value test of `ℓ - lam θ`; off `lead θ`,
nothing. -/
lemma bbTest_ecostN_le (hℓ : Measurable ℓ) (hb : Measurable b) (hn : ∀ k ≤ VP.L, VP.n k ≠ 0) {δ : ℝ≥0∞}
    (hδ : ∀ N ∈ noiseN3, noiseOf N {z | ¬ VP.Good z} ≤ δ) {N : NoiseSeq} (hN : N ∈ noiseN3) (θ : Θ)
    (y : Euc d) :
    ((bbTest VP hlam hlead).freeze θ).ecostN N ℓ b y ≤
      (lead θ).indicator (fun y => ∑ k ∈ Finset.range (VP.L + 1),
        (VP.n k : ℝ≥0∞) * (if VP.Band k (ℓ y - lam θ) then b y else 0) + VP.N * b y * δ) y := by
  rw [freeze_bbTest]
  by_cases hy : y ∈ lead θ
  · rw [ecostN_condM_of_mem _ _ (PMachine.measurableSet_slice hlead θ) hℓ hb N hy, Set.indicator_of_mem hy,
      ← PMachine.ecostN_toMachine]
    unfold bbVTest
    rw [PMachine.ecostN_simulate _ _ _ _ _ _ hℓ hb N θ y, PMachine.freeze_const]
    have hℓ' : Measurable fun q : Euc d => (fun _ : Θ => (1 : ℝ)) θ * (ℓ q + -lam θ) :=
      measurable_const.mul (hℓ.add measurable_const)
    have h := vtest_ecostN_le VP measurable_id (g := fun y a => (a, y)) measurable_swapBool hℓ' hb hn
      (complSeq ((fun _ : Θ => (1 : ℝ)) θ) ((fun _ : Θ => (0 : ℝ)) θ) N) y
    have hd := hδ _ (complSeq_mem_noiseN3 (r := (fun _ : Θ => (1 : ℝ)) θ) (σ := (fun _ : Θ => (0 : ℝ)) θ) hN
      (by norm_num))
    simp only [one_mul, ← sub_eq_add_neg]
    simp only [id, one_mul, ← sub_eq_add_neg] at h
    refine h.trans ?_
    gcongr
  · rw [ecostN_condM_of_not_mem _ _ (PMachine.measurableSet_slice hlead θ) hℓ hb N hy, ecostN_pure]
    exact zero_le

end Test

/-! ### The leader -/

section Leader

variable {Θ : Type} [MeasurableSpace Θ] {d : ℕ} (B : Machine (Euc d) Unit (Euc d)) (T : ℕ)
  {Rinv : Θ → Euc d → Euc d} (hR : Measurable fun p : Θ × Euc d => Rinv p.1 p.2)
  {hk : Θ → Euc d → ℝ} (hhk : Measurable fun p : Θ × Euc d => hk p.1 p.2) (r σ : ℝ)
  (VP : VTestPar) {lam : Θ → ℝ} (hlam : Measurable lam)
  {lead : Θ → Set (Euc d)} (hlead : MeasurableSet {p : Θ × Euc d | p.2 ∈ lead p.1})

/-- **The black-box leader**, from the parameter `θ` to a flag and a point. -/
noncomputable def bbLeader (R : ℕ) : Machine (Euc d) Θ (Bool × Euc d) :=
  leaderMach (bbAtt B T hR hhk r σ) (bbTest VP hlam hlead) hlead 0 R

variable {ℓ : Euc d → ℝ} {b : Euc d → ℝ≥0∞}

/-- On every path a returned point is in `lead θ`. -/
theorem bbLeader_returned (R : ℕ) (θ : Θ) (ω : (bbLeader B T hR hhk r σ VP hlam hlead R).Ω) (z : ℕ → ℝ)
    (h : (runOut (bbLeader B T hR hhk r σ VP hlam hlead R) ℓ θ ω z).1 = true) :
    (runOut (bbLeader B T hR hhk r σ VP hlam hlead R) ℓ θ ω z).2 ∈ lead θ :=
  leaderMach_returned _ _ hlead θ 0 R ω z h

/-- The number of plays on every path. -/
theorem bbLeader_bound (R : ℕ) : (bbLeader B T hR hhk r σ VP hlam hlead R).bound = R * (T + VP.N) := by
  show 0 + (PMachine.iterM (pLrRound (bbAtt B T hR hhk r σ) (bbTest VP hlam hlead)) R).bound + 0 = _
  rw [pIterM_bound]
  show 0 + R * max 0 (T + max VP.N 0) + 0 = _
  simp

/-! #### Under the class N3 -/

/-- **The bad answers** under the class N3, for every bound `δ` of the probability of the bad event of `VP` under
the class. -/
theorem bbLeader_badInN (hℓ : Measurable ℓ) (hn : ∀ k ≤ VP.L, VP.n k ≠ 0) (hL : VP.lo ≤ VP.hi - 2 * VP.w VP.L)
    {δ : ℝ≥0∞} (hδ : ∀ N ∈ noiseN3, noiseOf N {z | ¬ VP.Good z} ≤ δ) (R : ℕ) (θ : Θ) {N : NoiseSeq}
    (hN : N ∈ noiseN3) :
    (bbLeader B T hR hhk r σ VP hlam hlead R).olawN N ℓ θ
        (accIn ({y : Euc d | VP.hi ≤ ℓ y - lam θ} ∪ (lead θ)ᶜ)) ≤ R * δ := by
  have hslice := PMachine.measurableSet_slice hlead θ
  have hB : MeasurableSet ({y : Euc d | VP.hi ≤ ℓ y - lam θ} ∪ (lead θ)ᶜ) :=
    (measurableSet_le measurable_const (hℓ.sub measurable_const)).union hslice.compl
  rw [bbLeader, leaderMach_olawN]
  refine leaderOut_olawN_bad _ _ hslice hℓ hB (fun N' hN' y => ?_) 0 R hN
  rw [freeze_bbTest]
  exact lrTest_olawN_bad hslice _ hℓ (hℓ.sub measurable_const) (testSpecN_bbVTest VP hlam hℓ hn hL hδ θ) hN' y

/-- **The stops** under the class N3: at a `θ` where `Φ θ ∈ LossB d`, `B` has mean regret at most `ε` over its first
`T` plays on `Φ θ` under every noise sequence of the class, `r² + σ² ≤ 1`, and every `q` with
`excess (Φ θ) q ≤ 4 ε` gives a candidate in `lead θ` with `ℓ - lam θ < lo`, the procedure stops with probability at
most `4^{-R} + 2 R δ`. -/
theorem bbLeader_stopN (hℓ : Measurable ℓ) (hn : ∀ k ≤ VP.L, VP.n k ≠ 0) (hL : VP.lo ≤ VP.hi - 2 * VP.w VP.L)
    (hmix : r ^ 2 + σ ^ 2 ≤ 1) (hT : 1 ≤ T) {ε : ℝ} (hε : 0 < ε) {δ : ℝ≥0∞}
    (hδ : ∀ N ∈ noiseN3, noiseOf N {z | ¬ VP.Good z} ≤ δ) (R : ℕ) (θ : Θ)
    (hΦ : bbLoss ℓ Rinv hk r θ ∈ LossB d)
    (hB : ∀ N ∈ noiseN3, B.elvalN N (physOracle (bbLoss ℓ Rinv hk r θ)) (physBill (bbLoss ℓ Rinv hk r θ)) T () ≤
      ENNReal.ofReal (ε * T))
    (hgood : ∀ q, excess (bbLoss ℓ Rinv hk r θ) q ≤ 4 * ε →
      Rinv θ (retr q) ∈ lead θ ∧ ℓ (Rinv θ (retr q)) - lam θ < VP.lo) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (bbLeader B T hR hhk r σ VP hlam hlead R).olawN N ℓ θ {o | o.1 = false} ≤ (1 / 4) ^ R + 2 * R * δ := by
  have hslice := PMachine.measurableSet_slice hlead θ
  have hB' : MeasurableSet ({y : Euc d | VP.hi ≤ ℓ y - lam θ} ∪ (lead θ)ᶜ) :=
    (measurableSet_le measurable_const (hℓ.sub measurable_const)).union hslice.compl
  have hGd : MeasurableSet {y : Euc d | y ∈ lead θ ∧ ℓ y - lam θ < VP.lo} :=
    hslice.inter (measurableSet_lt (hℓ.sub measurable_const) measurable_const)
  rw [bbLeader, leaderMach_olawN]
  refine leaderOut_olawN_stop _ _ hslice hℓ hB' hGd Set.subset_union_right
    (Gd := {y | y ∈ lead θ ∧ ℓ y - lam θ < VP.lo}) (fun N' hN' y => ?_) (fun N' hN' y hy => ?_)
    (fun N' hN' => ?_) 0 R hN
  · rw [freeze_bbTest]
    exact lrTest_olawN_bad hslice _ hℓ (hℓ.sub measurable_const) (testSpecN_bbVTest VP hlam hℓ hn hL hδ θ) hN' y
  · rw [freeze_bbTest]
    exact lrTest_olawN_reject hslice _ hℓ (testSpecN_bbVTest VP hlam hℓ hn hL hδ θ) hN' hy.1 hy.2
  · exact bbAtt_olawN_compl_le B T hR hhk r σ hℓ θ hmix hΦ hT hε hB hGd hgood hN'

/-- **The bill** under the class N3: at most `R (BA + Ct)`, for a bound `BA` of the bill of the first `T` plays of
`B` on `Φ θ` (billed at the played points) under every noise sequence of the class and a bound `Ct` of the bill of
one test on `lead θ`. -/
theorem bbLeader_ecostN (hℓ : Measurable ℓ) (hb : Measurable b) (hn : ∀ k ≤ VP.L, VP.n k ≠ 0)
    (hmix : r ^ 2 + σ ^ 2 ≤ 1) {δ : ℝ≥0∞} (hδ : ∀ N ∈ noiseN3, noiseOf N {z | ¬ VP.Good z} ≤ δ) (R : ℕ) (θ : Θ)
    {BA Ct : ℝ≥0∞}
    (hBA : ∀ N ∈ noiseN3, B.elvalN N (physOracle (bbLoss ℓ Rinv hk r θ)) (fun q => b (Rinv θ (retr q))) T () ≤ BA)
    (hCt : ∀ y ∈ lead θ, ∑ k ∈ Finset.range (VP.L + 1),
        (VP.n k : ℝ≥0∞) * (if VP.Band k (ℓ y - lam θ) then b y else 0) + VP.N * b y * δ ≤ Ct)
    {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (bbLeader B T hR hhk r σ VP hlam hlead R).ecostN N ℓ b θ ≤ R * (BA + Ct) := by
  rw [bbLeader, leaderMach_ecostN]
  refine leaderOut_ecostN _ _ _ hℓ hb (fun N' hN' => lrAttempt_ecostN_le _ _ hℓ hb (fun N'' hN'' => ?_)
    (fun N'' hN'' y => ?_) hN') 0 R hN
  · rw [bbAtt_ecostN B T hR hhk r σ hℓ hb N'' θ]
    exact hBA _ (complSeq_mem_noiseN3 hN'' hmix)
  · refine (bbTest_ecostN_le VP hlam hlead hℓ hb hn hδ hN'' θ y).trans ?_
    by_cases hy : y ∈ lead θ
    · rw [Set.indicator_of_mem hy]
      exact hCt y hy
    · rw [Set.indicator_of_notMem hy]
      exact zero_le

end Leader

end BcoDim.Oct30.Count
