/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Spec.Alone
public import BcoDim.Lib.Bandit.ValueTest
public import BcoDim.Learner.Ranges
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.TotallySplit

@[expose] public section

/-!
# The anchor alone: an octave bound at the exponent `3/2` (Theorem 1.1 of the paper)

The anchor's learner `A(1/2, d^{1/2})`, run as a stage of the octave task, gives
`Q_D(G) ≤ C D³ log⁸(2D/G)` (`octaveBound_anchorAloneN`), from the two statements of the interface:
one valid choice of the constants (`ExistsValid`) and Lemma 4.3 of the paper (`LemmaREGTN`). Lemma 2.2 of the paper
is `radialExtFacts` (BcoDim/Lib/Bandit/Extension.lean). This is the source `OctaveBound (3/2) C_A s_A` of
`octaveBound18_of_ranges` (BcoDim/Main/Ranges.lean) for `D < D₀` and for `G < exp(-D^{c₁})`.

The stage (`Alone.machine`) ignores the supplied centre. Its seed is the sequence of exploration vectors, i.i.d.
`N(0, I_D)`; at level `h = G/8` it runs the anchor for `T = anchorHorizon k D h` rounds, feeding it the read
`(2/5)(y + β(max(1, |x|)))` of a physical read `y = f(retr x) + z` at its play `x`, which is
`(2/5) ext f x + (2/5) z`: the anchor's loss `anchorLoss f` read with the noise `(2/5) z`. It outputs the mean of the
played points `retr X_t`.

* The probability space of the machine, `(ℕ → ℝ^D) × (ℕ → ℝ)` under `N(0, I)^ℕ ⊗ N(0, 1)^ℕ`, carries a
  filtration of the first `t` exploration vectors and noise values, the pair of
  round `t` independent of it (`indepFun_prod_pair`, two independent pairs on two factors) with law
  `N(0, I) ⊗ N(0, 1)`.
* Before it halts, the machine's state is the anchor's run (`traj_machine`), so its bill is the run's regret
  (`cost_machine`), and Lemma 4.3 of the paper bounds its expected bill by `(5/2) F_max/η + 12`.
* By convexity the output's excess is at most the mean regret (`excess_avg_le`); by Markov's inequality the output
  has excess at most `G/2` with probability at least `3/4` once `(5/2) F_max/η + 12 ≤ T G/8`
  which `HorizonOK` (`5 F_max/η ≤ h T`) and `C_hor log⁸ 2 > 1` give; so it meets the octave task
  (`OctaveSucceedsN.of_three_quarters`).
* The price `G ((5/2) F_max/η + 12) ≤ G² T/16 + 12 G` is at most `(4⁹ C_hor + 13/log⁸ 2) D³ log⁸(2D/G)`.

Hypotheses taken: `ExistsValid` and `LemmaREGTN`, the two statements of the interface above.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim

open Anchor

namespace Alone

variable {D : ℕ}

/-! ### Two independent pairs on a product space -/

section Pair

variable {A B C E : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace E]

/-- `((a, c), (b, e)) ↦ ((a, b), (c, e))` maps `(μa ⊗ μc) ⊗ (μb ⊗ μe)` to `(μa ⊗ μb) ⊗ (μc ⊗ μe)`. -/
lemma measurePreserving_swapMid (μa : Measure A) (μb : Measure B) (μc : Measure C) (μe : Measure E)
    [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μe] :
    MeasurePreserving (fun q : (A × C) × (B × E) => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
      ((μa.prod μc).prod (μb.prod μe)) ((μa.prod μb).prod (μc.prod μe)) := by
  have h1 := measurePreserving_prodAssoc μa μc (μb.prod μe)
  have h2 := (MeasurePreserving.id μa).prod
    (MeasurePreserving.symm _ (measurePreserving_prodAssoc μc μb μe))
  have h3 := (MeasurePreserving.id μa).prod
    ((Measure.measurePreserving_swap (μ := μc) (ν := μb)).prod (MeasurePreserving.id μe))
  have h4 := (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μb μc μe)
  have h5 := MeasurePreserving.symm _ (measurePreserving_prodAssoc μa μb (μc.prod μe))
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

/-- Two independent pairs, one on each factor, give an independent pair on the product space. -/
lemma indepFun_prod_pair {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ : Measure Ω₁}
    {ν : Measure Ω₂} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f₁ : Ω₁ → A} {g₁ : Ω₁ → C} {f₂ : Ω₂ → B} {g₂ : Ω₂ → E}
    (hf₁ : Measurable f₁) (hg₁ : Measurable g₁) (hf₂ : Measurable f₂) (hg₂ : Measurable g₂)
    (h₁ : f₁ ⟂ᵢ[μ] g₁) (h₂ : f₂ ⟂ᵢ[ν] g₂) :
    (fun ω : Ω₁ × Ω₂ => (f₁ ω.1, f₂ ω.2)) ⟂ᵢ[μ.prod ν] (fun ω => (g₁ ω.1, g₂ ω.2)) := by
  have hF : Measurable (Prod.map f₁ f₂) := hf₁.prodMap hf₂
  have hG : Measurable (Prod.map g₁ g₂) := hg₁.prodMap hg₂
  have hp₁ : Measurable fun ω => (f₁ ω, g₁ ω) := hf₁.prodMk hg₁
  have hp₂ : Measurable fun ω => (f₂ ω, g₂ ω) := hf₂.prodMk hg₂
  rw [indepFun_iff_map_prod_eq_prod_map_map hf₁.aemeasurable hg₁.aemeasurable] at h₁
  rw [indepFun_iff_map_prod_eq_prod_map_map hf₂.aemeasurable hg₂.aemeasurable] at h₂
  refine (indepFun_iff_map_prod_eq_prod_map_map hF.aemeasurable hG.aemeasurable).2 ?_
  have hR := measurePreserving_swapMid (μ.map f₁) (ν.map f₂) (μ.map g₁) (ν.map g₂)
  calc (μ.prod ν).map (fun ω => (Prod.map f₁ f₂ ω, Prod.map g₁ g₂ ω))
      = ((μ.prod ν).map (Prod.map (fun ω => (f₁ ω, g₁ ω)) (fun ω => (f₂ ω, g₂ ω)))).map
          (fun q : (A × C) × (B × E) => ((q.1.1, q.2.1), (q.1.2, q.2.2))) := by
        rw [Measure.map_map hR.measurable (hp₁.prodMap hp₂)]
        rfl
    _ = (((μ.map f₁).prod (μ.map g₁)).prod ((ν.map f₂).prod (ν.map g₂))).map
          (fun q : (A × C) × (B × E) => ((q.1.1, q.2.1), (q.1.2, q.2.2))) := by
        rw [← Measure.map_prod_map μ ν hp₁ hp₂, h₁, h₂]
    _ = ((μ.map f₁).prod (ν.map f₂)).prod ((μ.map g₁).prod (ν.map g₂)) := hR.map_eq
    _ = ((μ.prod ν).map (Prod.map f₁ f₂)).prod ((μ.prod ν).map (Prod.map g₁ g₂)) := by
        rw [← Measure.map_prod_map μ ν hf₁ hf₂, ← Measure.map_prod_map μ ν hg₁ hg₂]

/-- The first `t` values of a sequence. -/
def restr {V : Type*} (t : ℕ) (ω : ℕ → V) : range t → V := fun i => ω i

lemma measurable_restr {V : Type*} [MeasurableSpace V] (t : ℕ) : Measurable (restr (V := V) t) :=
  Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)

/-- Under independent coordinates, the value at `t` is independent of the first `t` values. -/
lemma indepFun_eval_restrict {V : Type*} [MeasurableSpace V] (ν : ℕ → Measure V) [∀ i, IsProbabilityMeasure (ν i)]
    (t : ℕ) : (fun ω : ℕ → V => ω t) ⟂ᵢ[Measure.infinitePi ν] restr t := by
  have hI := iIndepFun_infinitePi (P := ν) (X := fun _ (x : V) => x) (fun _ => measurable_id)
  have h := hI.indepFun_finset {t} (range t) (Finset.disjoint_singleton_left.2 Finset.notMem_range_self)
    (fun i => measurable_pi_apply i)
  exact h.comp (measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ : ({t} : Finset ℕ))) measurable_id

end Pair

/-! ### The probability setting of the anchor on the machine's space -/

/-- The first `t` exploration vectors and noise values. -/
def restrPair (D t : ℕ) (ω : (ℕ → Euc D) × (ℕ → ℝ)) : (range t → Euc D) × (range t → ℝ) :=
  (restr t ω.1, restr t ω.2)

lemma measurable_restrPair (D t : ℕ) : Measurable (restrPair D t) := by
  show Measurable fun ω : (ℕ → Euc D) × (ℕ → ℝ) => (restr t ω.1, restr t ω.2)
  exact ((measurable_restr t).comp measurable_fst).prodMk ((measurable_restr t).comp measurable_snd)

lemma restrPair_mono {s t : ℕ} (hst : s ≤ t) :
    ∃ g : (range t → Euc D) × (range t → ℝ) → (range s → Euc D) × (range s → ℝ), Measurable g ∧
      restrPair D s = g ∘ restrPair D t := by
  have hm : ∀ i : range s, (i : ℕ) ∈ range t := fun i =>
    Finset.mem_range.2 ((Finset.mem_range.1 i.2).trans_le hst)
  have h1 : Measurable fun q : (range t → Euc D) × (range t → ℝ) => fun i : range s => q.1 ⟨i, hm i⟩ :=
    Measurable.of_eval fun i => (measurable_pi_apply (⟨i, hm i⟩ : range t)).comp measurable_fst
  have h2 : Measurable fun q : (range t → Euc D) × (range t → ℝ) => fun i : range s => q.2 ⟨i, hm i⟩ :=
    Measurable.of_eval fun i => (measurable_pi_apply (⟨i, hm i⟩ : range t)).comp measurable_snd
  exact ⟨_, h1.prodMk h2, rfl⟩

/-- The filtration of the first `t` exploration vectors and noise values. -/
def filt (D : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace ((ℕ → Euc D) × (ℕ → ℝ))) where
  seq t := MeasurableSpace.comap (restrPair D t) inferInstance
  mono' s t hst := by
    obtain ⟨g, hg, e⟩ := restrPair_mono (D := D) hst
    show MeasurableSpace.comap (restrPair D s) _ ≤ MeasurableSpace.comap (restrPair D t) _
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hg.comap_le
  le' t := (measurable_restrPair D t).comap_le

/-- The anchor's probability setting on the machine's space under the noise laws `nz` of the class N3: exploration
vectors i.i.d. `N(0, I_D)` (the seed) and the noise of round `t` of law `nz t`, all independent, with the filtration
of their first values. -/
noncomputable def settingN (D : ℕ) (nz : NoiseSeq) (hnz : nz ∈ noiseN3) : LGSettingN D ((ℕ → Euc D) × (ℕ → ℝ)) where
  P := (Measure.infinitePi fun _ : ℕ => gam D).prod (noiseOf nz)
  F := filt D
  W t ω := ω.1 t
  Z t ω := ω.2 t
  N := nz
  hN := hnz
  measW t :=
    ((measurable_pi_apply (⟨t, Finset.self_mem_range_succ t⟩ : range (t + 1))).comp measurable_fst).comp
      (comap_measurable (restrPair D (t + 1)))
  measZ t :=
    ((measurable_pi_apply (⟨t, Finset.self_mem_range_succ t⟩ : range (t + 1))).comp measurable_snd).comp
      (comap_measurable (restrPair D (t + 1)))
  indep t := by
    have hn : (fun z : ℕ → ℝ => z t) ⟂ᵢ[noiseOf nz] restr t :=
      indepFun_eval_restrict (fun u => (nz u : Measure ℝ)) t
    have h := indepFun_prod_pair (f₁ := fun w : ℕ → Euc D => w t) (g₁ := restr t)
      (f₂ := fun z : ℕ → ℝ => z t) (g₂ := restr t) (measurable_pi_apply t) (measurable_restr t)
      (measurable_pi_apply t) (measurable_restr t) (indepFun_eval_restrict (fun _ => gam D) t) hn
    exact (IndepFun_iff_Indep _ _ _).1 h
  law t := by
    have hn : (noiseOf nz).map (fun z : ℕ → ℝ => z t) = (nz t : Measure ℝ) := by
      unfold noiseOf
      exact Measure.infinitePi_map_eval _ t
    show Measure.map (Prod.map (fun w : ℕ → Euc D => w t) (fun z : ℕ → ℝ => z t)) _ = _
    rw [← Measure.map_prod_map _ _ (measurable_pi_apply t) (measurable_pi_apply t), hn,
      Measure.infinitePi_map_eval]

lemma settingN_wseq {nz : NoiseSeq} (hnz : nz ∈ noiseN3) (ω : (ℕ → Euc D) × (ℕ → ℝ)) :
    (settingN D nz hnz).wseq ω = ω.1 := rfl

lemma settingN_zseq {nz : NoiseSeq} (hnz : nz ∈ noiseN3) (ω : (ℕ → Euc D) × (ℕ → ℝ)) :
    (settingN D nz hnz).zseq ω = ω.2 := rfl

/-! ### One round of the anchor, measurably -/

section Meas

variable {α : Type*} [MeasurableSpace α]

lemma measurable_rankCoef' {a q r : α → ℝ} (ha : Measurable a) (hq : Measurable q) (hr : Measurable r) :
    Measurable fun x => rankCoef (a x) (q x) (r x) := by
  unfold rankCoef
  exact Measurable.ite (measurableSet_eq_fun hr measurable_const) measurable_const ((hq.sub ha).div hr)

lemma continuous_rankOne_self' : Continuous fun v : Euc D => InnerProductSpace.rankOne ℝ v v := by
  rw [continuous_clm_apply]
  intro z
  simp only [InnerProductSpace.rankOne_apply]
  fun_prop

lemma measurable_sqrtFactor' {c : α → ℝ} {w : α → Euc D} (hc : Measurable c) (hw : Measurable w) :
    Measurable fun x => sqrtFactor (c x) (w x) := by
  unfold sqrtFactor
  have hn : Measurable fun x => ‖w x‖ ^ 2 := hw.norm.pow_const 2
  have h1 : Measurable fun x => √(1 - c x) := (measurable_const.sub hc).sqrt
  have h2 : Measurable fun x => √(1 - c x + c x * ‖w x‖ ^ 2) := ((measurable_const.sub hc).add (hc.mul hn)).sqrt
  exact (h1.smul measurable_const).add
    ((measurable_rankCoef' h1 h2 hn).smul (continuous_rankOne_self'.measurable.comp hw))

lemma measurable_sqrtInvFactor' {c : α → ℝ} {w : α → Euc D} (hc : Measurable c) (hw : Measurable w) :
    Measurable fun x => sqrtInvFactor (c x) (w x) := by
  unfold sqrtInvFactor
  have hn : Measurable fun x => ‖w x‖ ^ 2 := hw.norm.pow_const 2
  have h1 : Measurable fun x => 1 / √(1 - c x) := measurable_const.div (measurable_const.sub hc).sqrt
  have h2 : Measurable fun x => 1 / √(1 - c x + c x * ‖w x‖ ^ 2) :=
    measurable_const.div ((measurable_const.sub hc).add (hc.mul hn)).sqrt
  exact (h1.smul measurable_const).add
    ((measurable_rankCoef' h1 h2 hn).smul (continuous_rankOne_self'.measurable.comp hw))

lemma measurable_dtrunc' (p : LGPar D) (t : ℕ) {yp : α → ℝ} {w : α → Euc D} {y : α → ℝ}
    (hyp : Measurable yp) (hw : Measurable w) (hy : Measurable y) :
    Measurable fun x => p.dtrunc t (yp x) (w x) (y x) := by
  unfold LGPar.dtrunc
  by_cases ht : t = 0
  · simp only [ht, ↓reduceIte]
    exact measurable_const
  · simp only [ht, ↓reduceIte]
    refine Measurable.ite ?_ (hy.sub hyp) measurable_const
    rw [Set.ofPred_and]
    exact (measurableSet_le (continuous_abs.measurable.comp (hy.sub hyp)) measurable_const).inter
      (measurableSet_le hw.norm measurable_const)

end Meas

/-- The anchor's state as a tuple `(μ, A, S, Y_prev)`. -/
abbrev Tup (D : ℕ) := Euc D × L D × L D × ℝ

/-- The state of a tuple. -/
def ofTup (q : Tup D) : LGState D := ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩

/-- The tuple of a state. -/
def toTup (s : LGState D) : Tup D := (s.mu, s.A, s.S, s.yprev)

/-- Round `t` of the anchor on a tuple, from the exploration vector and the observation. -/
noncomputable def aStep (p : LGPar D) (t : ℕ) (q : (Tup D × Euc D) × ℝ) : Tup D :=
  toTup (p.step t (ofTup q.1.1) q.1.2 q.2)

lemma measurable_aStep (p : LGPar D) (t : ℕ) : Measurable (aStep p t) := by
  let Dt : (Tup D × Euc D) × ℝ → ℝ := fun q => p.dtrunc t q.1.1.2.2.2 q.1.2 q.2
  let c : (Tup D × Euc D) × ℝ → ℝ := fun q => p.precCoef (Dt q)
  have e : aStep p t = fun q => (q.1.1.1 - (p.eta * Dt q) • q.1.1.2.1 q.1.2,
      q.1.1.2.1.comp (sqrtInvFactor (c q) q.1.2), (sqrtFactor (c q) q.1.2).comp q.1.1.2.2.1, q.2) := rfl
  have hmu : Measurable fun q : (Tup D × Euc D) × ℝ => q.1.1.1 := measurable_fst.fst.fst
  have hA : Measurable fun q : (Tup D × Euc D) × ℝ => q.1.1.2.1 := measurable_fst.fst.snd.fst
  have hS : Measurable fun q : (Tup D × Euc D) × ℝ => q.1.1.2.2.1 := measurable_fst.fst.snd.snd.fst
  have hyp : Measurable fun q : (Tup D × Euc D) × ℝ => q.1.1.2.2.2 := measurable_fst.fst.snd.snd.snd
  have hw : Measurable fun q : (Tup D × Euc D) × ℝ => q.1.2 := measurable_fst.snd
  have hy : Measurable fun q : (Tup D × Euc D) × ℝ => q.2 := measurable_snd
  have hAw : Measurable fun q : (Tup D × Euc D) × ℝ => q.1.1.2.1 q.1.2 :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp (hA.prodMk hw)
  have hD : Measurable Dt := measurable_dtrunc' p t hyp hw hy
  have hc : Measurable c := by
    show Measurable fun q => p.theta0 * p.eta * p.lam * Dt q / 4
    exact (hD.const_mul _).div_const _
  have hcomp : Measurable fun r : L D × L D => r.1.comp r.2 :=
    (continuous_fst.clm_comp continuous_snd).measurable
  rw [e]
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_ hy))
  · exact hmu.sub ((hD.const_mul p.eta).smul hAw)
  · exact hcomp.comp (hA.prodMk (measurable_sqrtInvFactor' hc hw))
  · exact hcomp.comp ((measurable_sqrtFactor' hc hw).prodMk hS)

/-! ### The machine -/

/-- The states: the round, the exploration vectors (the seed), the anchor's tuple, the sum of the played points. -/
abbrev AState (D : ℕ) := ℕ × ((ℕ → Euc D) × (Tup D × Euc D))

/-- The play of a state: `μ + A w_t`. -/
def aAct (s : AState D) : Euc D := s.2.2.1.1 + s.2.2.1.2.1 (s.2.1 s.1)

/-- The read passed to the anchor: `(2/5)(y + β(max(1, |x|)))`. A physical read `f(retr x) + z` becomes
`(2/5) ext f x + (2/5) z`. -/
noncomputable def aRead (x : Euc D) (y : ℝ) : ℝ := 2 / 5 * (y + betaR (max 1 ‖x‖))

/-- One step: the anchor reads the corrected observation, the sum adds the played point. -/
noncomputable def aStepS (p : LGPar D) (s : AState D) (y : ℝ) : AState D :=
  (s.1 + 1, (s.2.1, (aStep p s.1 ((s.2.2.1, s.2.1 s.1), aRead (aAct s) y), s.2.2.2 + retr (aAct s))))

lemma measurable_aAct : Measurable (aAct (D := D)) := by
  refine measurable_from_prod_countable_right fun t => ?_
  show Measurable fun y : (ℕ → Euc D) × (Tup D × Euc D) => y.2.1.1 + y.2.1.2.1 (y.1 t)
  exact measurable_snd.fst.fst.add ((continuous_fst.clm_apply continuous_snd).measurable.comp
    (measurable_snd.fst.snd.fst.prodMk ((measurable_pi_apply t).comp measurable_fst)))

lemma measurable_aStepS (p : LGPar D) : Measurable fun q : AState D × ℝ => aStepS p q.1 q.2 := by
  have hF : Measurable fun q : ℕ × (((ℕ → Euc D) × (Tup D × Euc D)) × ℝ) => aStepS p (q.1, q.2.1) q.2.2 := by
    refine measurable_from_prod_countable_right fun t => ?_
    have hx : Measurable fun y : ((ℕ → Euc D) × (Tup D × Euc D)) × ℝ => aAct (t, y.1) :=
      measurable_aAct.comp (measurable_const.prodMk measurable_fst)
    have hm : Measurable fun y : ((ℕ → Euc D) × (Tup D × Euc D)) × ℝ => max (1 : ℝ) ‖aAct (t, y.1)‖ :=
      measurable_const.max hx.norm
    have hr : Measurable fun y : ((ℕ → Euc D) × (Tup D × Euc D)) × ℝ => aRead (aAct (t, y.1)) y.2 :=
      measurable_const.mul (measurable_snd.add (measurable_betaR.comp hm))
    have hs : Measurable fun y : ((ℕ → Euc D) × (Tup D × Euc D)) × ℝ =>
        aStep p t ((y.1.2.1, y.1.1 t), aRead (aAct (t, y.1)) y.2) :=
      (measurable_aStep p t).comp
        ((measurable_fst.snd.fst.prodMk ((measurable_pi_apply t).comp measurable_fst.fst)).prodMk hr)
    show Measurable fun y : ((ℕ → Euc D) × (Tup D × Euc D)) × ℝ =>
      ((t + 1, (y.1.1, (aStep p t ((y.1.2.1, y.1.1 t), aRead (aAct (t, y.1)) y.2),
        y.1.2.2 + retr (aAct (t, y.1))))) : AState D)
    exact measurable_const.prodMk (measurable_fst.fst.prodMk
      (hs.prodMk (measurable_fst.snd.snd.add (continuous_retr.measurable.comp hx))))
  exact hF.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))

/-- The anchor as a stage: it ignores the centre, runs `p` for `T` rounds on the physical reads corrected by `aRead`,
and outputs the mean of the played points. -/
@[reducible] noncomputable def machine (p : LGPar D) (T : ℕ) : Stage D where
  S := AState D
  Ω := ℕ → Euc D
  μ := Measure.infinitePi fun _ => gam D
  init _ w := (0, (w, (toTup p.init, 0)))
  act := aAct
  step := aStepS p
  halt := {s | T ≤ s.1}
  out s := (T : ℝ)⁻¹ • s.2.2.2
  bound := T
  measurable_init := measurable_const.prodMk (measurable_snd.prodMk measurable_const)
  measurable_act := measurable_aAct
  measurable_step := measurable_aStepS p
  measurableSet_halt := measurable_fst (MeasurableSet.of_discrete (s := {n : ℕ | T ≤ n}))
  measurable_out := (continuous_const_smul ((T : ℝ)⁻¹)).measurable.comp measurable_snd.snd.snd
  halts := fun _ w y => by
    rcases VTestPar.feed_halted_or (Y := (ℕ → Euc D) × (Tup D × Euc D)) (step := aStepS p)
      (H := {s : AState D | T ≤ s.1}) (fun _ _ => rfl) (w, (toTup p.init, 0)) y T with h | h
    · exact h
    · exact h.ge

/-! ### The run of the machine is the anchor's run -/

section Run

variable (p : LGPar D) (T : ℕ) (f : Euc D → ℝ)

/-- Before the halt, the machine's state is the round, the seed, the anchor's run on `anchorLoss f` with the noise
`(2/5) z`, and the sum of the played points. -/
lemma traj_machine (c : Euc D) (w : ℕ → Euc D) (z : ℕ → ℝ) :
    ∀ t ≤ T, (machine p T).traj (physOracle f) ((machine p T).init c w) z t =
      (t, (w, (toTup (p.run (anchorLoss f) (2 / 5) w z t),
        ∑ u ∈ range t, retr (p.runPlay (anchorLoss f) (2 / 5) w z u))))
  | 0, _ => by
    rw [Finset.sum_range_zero]
    rfl
  | t + 1, ht => by
    have ih := traj_machine c w z t (by omega)
    have hnm : (machine p T).traj (physOracle f) ((machine p T).init c w) z t ∉ (machine p T).halt := by
      rw [ih]
      show ¬ T ≤ t
      omega
    rw [Machine.traj_succ_of_not_mem hnm, ih]
    have hy : aRead (p.runPlay (anchorLoss f) (2 / 5) w z t)
        (physOracle f (p.runPlay (anchorLoss f) (2 / 5) w z t) + z t) =
        anchorLoss f (p.runPlay (anchorLoss f) (2 / 5) w z t) + 2 / 5 * z t := by
      unfold aRead physOracle anchorLoss Bandit.ext
      ring
    show ((t + 1, (w, (toTup (p.step t (p.run (anchorLoss f) (2 / 5) w z t) (w t)
        (aRead (p.runPlay (anchorLoss f) (2 / 5) w z t)
          (physOracle f (p.runPlay (anchorLoss f) (2 / 5) w z t) + z t))),
        ∑ u ∈ range t, retr (p.runPlay (anchorLoss f) (2 / 5) w z u) +
          retr (p.runPlay (anchorLoss f) (2 / 5) w z t)))) : AState D) = _
    rw [hy, Finset.sum_range_succ]
    rfl

/-- The bill of a run is the regret of the anchor's `T` plays. -/
lemma cost_machine (hf : f ∈ LossB D) (c : Euc D) (w : ℕ → Euc D) (z : ℕ → ℝ) :
    (machine p T).cost (physOracle f) (physBill f) ((machine p T).init c w) z =
      ENNReal.ofReal (∑ t ∈ range T, excess f (p.runPlay (anchorLoss f) (2 / 5) w z t)) := by
  unfold Machine.cost
  rw [ENNReal.ofReal_sum_of_nonneg fun t _ => LossB.excess_nonneg hf _]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htT : t < T := Finset.mem_range.1 ht
  rw [traj_machine p T f c w z t htT.le,
    Set.indicator_of_mem (show _ ∈ (machine p T).haltᶜ from fun h => (show ¬ T ≤ t by omega) h)]
  rfl

/-- The output of a run is the mean of the `T` played points. -/
lemma out_final_machine (c : Euc D) (w : ℕ → Euc D) (z : ℕ → ℝ) :
    (machine p T).out ((machine p T).final (physOracle f) ((machine p T).init c w) z) =
      (T : ℝ)⁻¹ • ∑ u ∈ range T, retr (p.runPlay (anchorLoss f) (2 / 5) w z u) := by
  unfold Machine.final
  rw [show (machine p T).bound = T from rfl, traj_machine p T f c w z T le_rfl]

end Run

/-- By convexity on the ball, the mean of the played points has excess at most the mean regret. -/
lemma excess_avg_le {f : Euc D → ℝ} (hf : f ∈ LossB D) {T : ℕ} (hT : 0 < T) (x : ℕ → Euc D) :
    excess f ((T : ℝ)⁻¹ • ∑ u ∈ range T, retr (x u)) ≤ (∑ u ∈ range T, excess f (x u)) / T := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hw : ∑ _u ∈ range T, (T : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hmem : ∀ u ∈ range T, retr (x u) ∈ Metric.closedBall (0 : Euc D) 1 := fun u _ => retr_mem _
  have havg : (T : ℝ)⁻¹ • ∑ u ∈ range T, retr (x u) = ∑ u ∈ range T, (T : ℝ)⁻¹ • retr (x u) :=
    Finset.smul_sum
  have hin : (T : ℝ)⁻¹ • ∑ u ∈ range T, retr (x u) ∈ Metric.closedBall (0 : Euc D) 1 := by
    rw [havg]
    exact (convex_closedBall 0 1).sum_mem (fun _ _ => by positivity) hw hmem
  have hJ := hf.1.map_sum_le (fun _ _ => by positivity) hw hmem
  have e : (∑ u ∈ range T, excess f (x u)) / T =
      (∑ u ∈ range T, (T : ℝ)⁻¹ • f (retr (x u))) - minB f := by
    unfold excess
    simp only [smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  rw [e]
  unfold excess
  rw [retr_of_norm_le (mem_closedBall_zero_iff.1 hin), havg]
  linarith

/-! ### The bill and the success of the stage -/

variable {k : LGConst} {T : ℕ}

/-- Lemma 4.3 of the paper read on a law `P` of the paths `(w, z)`: the expected regret of the anchor's `T`
plays on `anchorLoss f` with the noise `(2/5) z` is at most the bound `B` of that lemma. -/
lemma lintegral_regret_le_of {P : Measure ((ℕ → Euc D) × (ℕ → ℝ))} {f : Euc D → ℝ} (hf : f ∈ LossB D) {B : ℝ}
    (hreg : ∀ xo ∈ Metric.closedBall (0 : Euc D) 1, (∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x) →
      Integrable (fun ω => ∑ t ∈ range T,
        (f (retr ((anchorPar k D T).runPlay (anchorLoss f) (2 / 5) ω.1 ω.2 t)) - f xo)) P ∧
      ∫ ω, ∑ t ∈ range T, (f (retr ((anchorPar k D T).runPlay (anchorLoss f) (2 / 5) ω.1 ω.2 t)) - f xo) ∂P ≤ B) :
    ∫⁻ ω, ENNReal.ofReal (∑ t ∈ range T, excess f ((anchorPar k D T).runPlay (anchorLoss f) (2 / 5) ω.1 ω.2 t)) ∂P ≤
      ENNReal.ofReal B := by
  obtain ⟨xo, hxo, hxo'⟩ := LossB.exists_minimizer hf
  have hmin : ∀ x ∈ Metric.closedBall (0 : Euc D) 1, f xo ≤ f x := fun x hx => hxo' ▸ LossB.minB_le hf hx
  obtain ⟨hI, hB⟩ := hreg xo hxo hmin
  have hnn : 0 ≤ᵐ[P] fun ω => ∑ t ∈ range T,
      (f (retr ((anchorPar k D T).runPlay (anchorLoss f) (2 / 5) ω.1 ω.2 t)) - f xo) :=
    ae_of_all _ fun ω => Finset.sum_nonneg fun t _ => sub_nonneg.2 (hmin _ (retr_mem _))
  calc ∫⁻ ω, ENNReal.ofReal (∑ t ∈ range T,
        excess f ((anchorPar k D T).runPlay (anchorLoss f) (2 / 5) ω.1 ω.2 t)) ∂P
      = ∫⁻ ω, ENNReal.ofReal (∑ t ∈ range T,
          (f (retr ((anchorPar k D T).runPlay (anchorLoss f) (2 / 5) ω.1 ω.2 t)) - f xo)) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [hxo']
        rfl
    _ = ENNReal.ofReal (∫ ω, ∑ t ∈ range T,
          (f (retr ((anchorPar k D T).runPlay (anchorLoss f) (2 / 5) ω.1 ω.2 t)) - f xo) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hI hnn).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hB

/-- Lemma 4.3 of the paper on the setting `settingN D nz hnz` of the class N3. -/
lemma lintegral_regret_leN (hR : LemmaREGTN) (hk : k.Valid) (hD : 1 ≤ D) (hT : 2 ≤ T)
    (hS : (anchorPar k D T).SizeOK) {f : Euc D → ℝ} (hf : f ∈ LossB D) {nz : NoiseSeq} (hnz : nz ∈ noiseN3) :
    ∫⁻ ω, ENNReal.ofReal (∑ t ∈ range T, excess f ((anchorPar k D T).runPlay (anchorLoss f) (2 / 5) ω.1 ω.2 t))
      ∂(settingN D nz hnz).P ≤ ENNReal.ofReal ((5 / 2) * ((anchorPar k D T).Fmax / (anchorPar k D T).eta) + 12) :=
  lintegral_regret_le_of hf fun xo hxo hmin =>
    hR radialExtFacts k hk D T hD hT hS f hf xo hxo hmin _ (settingN D nz hnz)

/-- Lemma 4.3 of the paper bounds the expected bill of the stage under the noise laws `nz ∈ noiseN3` by
`(5/2) F_max/η + 12`. -/
lemma ecostN_machine_le (hR : LemmaREGTN) (hk : k.Valid) (hD : 1 ≤ D) (hT : 2 ≤ T)
    (hS : (anchorPar k D T).SizeOK) {f : Euc D → ℝ} (hf : f ∈ LossB D) {nz : NoiseSeq} (hnz : nz ∈ noiseN3)
    (c : Euc D) :
    (machine (anchorPar k D T) T).ecostN nz (physOracle f) (physBill f) c ≤
      ENNReal.ofReal ((5 / 2) * ((anchorPar k D T).Fmax / (anchorPar k D T).eta) + 12) := by
  refine le_trans (le_of_eq ?_) (lintegral_regret_leN hR hk hD hT hS hf hnz)
  unfold Machine.ecostN
  exact lintegral_congr fun ω => cost_machine (anchorPar k D T) T f hf c ω.1 ω.2

/-- The stage meets the octave task under the noise laws `nz` once its expected bill under them is at most
`(5/2) F_max/η + 12 ≤ T G/8`. -/
lemma olawN_machine {nz : NoiseSeq} (hT : 2 ≤ T) {G : ℝ} (hG : 0 < G)
    (hB : (5 / 2) * ((anchorPar k D T).Fmax / (anchorPar k D T).eta) + 12 ≤ T * G / 8)
    {f : Euc D → ℝ} (hf : f ∈ LossB D) (c : Euc D)
    (hE : (machine (anchorPar k D T) T).ecostN nz (physOracle f) (physBill f) c ≤
      ENNReal.ofReal ((5 / 2) * ((anchorPar k D T).Fmax / (anchorPar k D T).eta) + 12)) :
    3 / 4 ≤ (machine (anchorPar k D T) T).olawN nz (physOracle f) c {y | excess f y ≤ G / 2} := by
  have hℓ := LossB.measurable_physOracle hf
  have hb := LossB.measurable_physBill hf
  have hexc : Measurable (excess f) := hℓ.sub_const _
  have hA : MeasurableSet {y : Euc D | excess f y ≤ G / 2} := measurableSet_le hexc measurable_const
  have hT0 : 0 < T := by omega
  have hT0' : (0 : ℝ) < T := by exact_mod_cast hT0
  have hTG : 0 < (T : ℝ) * G / 2 := by positivity
  have hcm : Measurable fun q : (machine (anchorPar k D T) T).Ω × (ℕ → ℝ) =>
      (machine (anchorPar k D T) T).cost (physOracle f) (physBill f)
        ((machine (anchorPar k D T) T).init c q.1) q.2 :=
    (Machine.measurable_costN hℓ hb _).comp
      (((machine (anchorPar k D T) T).measurable_init_left c).prodMap measurable_id)
  have hsub : (fun q : (machine (anchorPar k D T) T).Ω × (ℕ → ℝ) => (machine (anchorPar k D T) T).out
      ((machine (anchorPar k D T) T).final (physOracle f) ((machine (anchorPar k D T) T).init c q.1) q.2)) ⁻¹'
        {y | excess f y ≤ G / 2}ᶜ ⊆
      {q | ENNReal.ofReal (T * G / 2) ≤ (machine (anchorPar k D T) T).cost (physOracle f) (physBill f)
        ((machine (anchorPar k D T) T).init c q.1) q.2} := by
    intro q hq
    rw [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, out_final_machine] at hq
    rw [Set.mem_ofPred_eq, cost_machine _ _ _ hf]
    have h1 := lt_of_lt_of_le hq (excess_avg_le hf hT0 _)
    rw [lt_div_iff₀ hT0'] at h1
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hmk := mul_meas_ge_le_lintegral₀ (μ := (machine (anchorPar k D T) T).PN nz) hcm.aemeasurable
    (ENNReal.ofReal (T * G / 2))
  have hq : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hbad : (machine (anchorPar k D T) T).olawN nz (physOracle f) c {y | excess f y ≤ G / 2}ᶜ ≤ 1 / 4 := by
    rw [Machine.olawN, Measure.map_apply ((machine (anchorPar k D T) T).measurable_out_final hℓ c) hA.compl]
    have h1 : ENNReal.ofReal (T * G / 2) * (machine (anchorPar k D T) T).PN nz
        ((fun q : (machine (anchorPar k D T) T).Ω × (ℕ → ℝ) => (machine (anchorPar k D T) T).out
          ((machine (anchorPar k D T) T).final (physOracle f) ((machine (anchorPar k D T) T).init c q.1) q.2))
            ⁻¹' {y | excess f y ≤ G / 2}ᶜ) ≤ ENNReal.ofReal (T * G / 2) * (1 / 4) := by
      calc _ ≤ ENNReal.ofReal (T * G / 2) * (machine (anchorPar k D T) T).PN nz
            {q | ENNReal.ofReal (T * G / 2) ≤ (machine (anchorPar k D T) T).cost (physOracle f) (physBill f)
              ((machine (anchorPar k D T) T).init c q.1) q.2} := mul_le_mul_right (measure_mono hsub) _
        _ ≤ _ := hmk
        _ = (machine (anchorPar k D T) T).ecostN nz (physOracle f) (physBill f) c := rfl
        _ ≤ _ := hE
        _ ≤ ENNReal.ofReal (T * G / 2 * (1 / 4)) := ENNReal.ofReal_le_ofReal (by linarith)
        _ = _ := by rw [ENNReal.ofReal_mul hTG.le, ← hq]
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hTG).ne' ENNReal.ofReal_ne_top).1 h1
  have hc := prob_compl_eq_one_sub (μ := (machine (anchorPar k D T) T).olawN nz (physOracle f) c) hA.compl
  rw [compl_compl] at hc
  rw [hc]
  refine ENNReal.le_sub_of_add_le_right (measure_ne_top _ _) ?_
  calc (3 / 4 : ℝ≥0∞) + _ ≤ 3 / 4 + 1 / 4 := add_le_add le_rfl hbad
    _ = 1 := by
      rw [ENNReal.div_add_div_same, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
        ENNReal.div_self (by norm_num) (by norm_num)]

/-- The arithmetic of the anchor alone at the level `h = G/8`, `T = anchorHorizon k D (G/8)`: `T ≥ 2`,
`(5/2) F_max/η + 12 ≤ T G/8`, and the price `G ((5/2) F_max/η + 12)` is at most
`(4⁹ C_hor + 13/log⁸ 2) D³ log⁸(2D/G)`. -/
lemma anchorAlone_arith {k : LGConst} (hH : k.HorizonOK) {D : ℕ} (hD : 1 ≤ D) {G : ℝ} (hG : 0 < G)
    (hG1 : G ≤ 1) :
    2 ≤ anchorHorizon k D (G / 8) ∧
    (5 / 2) * ((anchorPar k D (anchorHorizon k D (G / 8))).Fmax /
        (anchorPar k D (anchorHorizon k D (G / 8))).eta) + 12 ≤ anchorHorizon k D (G / 8) * G / 8 ∧
    G * ((5 / 2) * ((anchorPar k D (anchorHorizon k D (G / 8))).Fmax /
        (anchorPar k D (anchorHorizon k D (G / 8))).eta) + 12) ≤
      (4 ^ 9 * k.Chor + 13 / log 2 ^ 8) * (D : ℝ) ^ (2 * (3 / 2 : ℝ)) * log (2 * D / G) ^ 8 := by
  have hl2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hl8 : 0 < log 2 ^ 8 := pow_pos hl2 8
  have hC1 : 1 < k.Chor * log 2 ^ 8 := by
    have h := (hH 1 le_rfl 1 one_pos le_rfl).1
    unfold anchorHorizon at h
    have h' := Nat.lt_ceil.1 (lt_of_lt_of_le (by norm_num : 1 < 2) h)
    simpa using h'
  have hChor : 0 < k.Chor := by
    by_contra hneg
    push Not at hneg
    nlinarith
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD3 : (1 : ℝ) ≤ (D : ℝ) ^ 3 := one_le_pow₀ hD1
  have hh : 0 < G / 8 := by positivity
  obtain ⟨hT2, hF, -⟩ := hH D hD (G / 8) hh (by linarith)
  set T := anchorHorizon k D (G / 8) with hTdef
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hFT : 5 * ((anchorPar k D T).Fmax / (anchorPar k D T).eta) ≤ G / 8 * T := by
    rwa [div_le_iff₀ hT0] at hF
  set L := log (2 * D / G) with hL
  have hL2 : log 2 ≤ L := log_two_le_log_ratio hD hG hG1
  have hLp : 0 < L := lt_of_lt_of_le hl2 hL2
  have hlog8 : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have hlog : log (2 * D / (G / 8)) = log 8 + L := by
    rw [show 2 * (D : ℝ) / (G / 8) = 8 * (2 * D / G) by field_simp]
    exact Real.log_mul (by norm_num) (by positivity)
  have hx0 : 0 ≤ k.Chor * (D : ℝ) ^ 3 * log (2 * D / (G / 8)) ^ 8 / (G / 8) ^ 2 := by
    rw [hlog]
    have : 0 < log 8 + L := by rw [hlog8]; linarith
    positivity
  have hTx : k.Chor * (D : ℝ) ^ 3 * log (2 * D / (G / 8)) ^ 8 / (G / 8) ^ 2 ≤ T := Nat.le_ceil _
  have hTx' : (T : ℝ) < k.Chor * (D : ℝ) ^ 3 * log (2 * D / (G / 8)) ^ 8 / (G / 8) ^ 2 + 1 :=
    Nat.ceil_lt_add_one hx0
  rw [hlog] at hTx hTx'
  have hP8 : (4 * log 2) ^ 8 ≤ (log 8 + L) ^ 8 :=
    pow_le_pow_left₀ (by positivity) (by rw [hlog8]; linarith) 8
  have hQ8 : (log 8 + L) ^ 8 ≤ 4 ^ 8 * L ^ 8 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by rw [hlog8]; linarith) (by rw [hlog8]; linarith) 8
  set Y := k.Chor * (D : ℝ) ^ 3 * (log 8 + L) ^ 8 with hY
  have hY1 : 4 ^ 8 < Y := by
    have h2 : k.Chor * (4 * log 2) ^ 8 ≤ Y := by
      rw [hY]
      calc k.Chor * (4 * log 2) ^ 8 = k.Chor * 1 * (4 * log 2) ^ 8 := by ring
        _ ≤ k.Chor * (D : ℝ) ^ 3 * (log 8 + L) ^ 8 := by gcongr
    have h3 : k.Chor * (4 * log 2) ^ 8 = 4 ^ 8 * (k.Chor * log 2 ^ 8) := by ring
    nlinarith
  have hGT : 192 ≤ G * T := by
    have e1 : G * (Y / (G / 8) ^ 2) = 64 * Y / G := by field_simp; ring
    have h4 : 64 * Y ≤ 64 * Y / G := le_div_self (by positivity) hG hG1
    have h5 : G * (Y / (G / 8) ^ 2) ≤ G * T := mul_le_mul_of_nonneg_left hTx hG.le
    nlinarith
  have hB : (5 / 2) * ((anchorPar k D T).Fmax / (anchorPar k D T).eta) + 12 ≤ T * G / 8 := by
    nlinarith
  have hDL : log 2 ^ 8 ≤ (D : ℝ) ^ 3 * L ^ 8 := by
    calc log 2 ^ 8 = 1 * log 2 ^ 8 := by ring
      _ ≤ (D : ℝ) ^ 3 * L ^ 8 := by gcongr
  have h13 : 13 ≤ 13 / log 2 ^ 8 * ((D : ℝ) ^ 3 * L ^ 8) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl8]
    nlinarith
  have hprice : G * ((5 / 2) * ((anchorPar k D T).Fmax / (anchorPar k D T).eta) + 12) ≤
      (4 ^ 9 * k.Chor + 13 / log 2 ^ 8) * (D : ℝ) ^ (2 * (3 / 2 : ℝ)) * L ^ 8 := by
    rw [show (2 : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have e2 : G ^ 2 * (Y / (G / 8) ^ 2) / 16 = 4 * Y := by field_simp; ring
    have h6 : G * ((5 / 2) * ((anchorPar k D T).Fmax / (anchorPar k D T).eta) + 12) ≤
        G * (G * T / 16 + 12) := mul_le_mul_of_nonneg_left (by linarith) hG.le
    have h7 : G ^ 2 * T / 16 ≤ G ^ 2 * (Y / (G / 8) ^ 2 + 1) / 16 := by
      have := hTx'.le
      gcongr
    have h8 : 4 * Y ≤ 4 ^ 9 * k.Chor * ((D : ℝ) ^ 3 * L ^ 8) := by
      rw [hY]
      have : k.Chor * (D : ℝ) ^ 3 * (log 8 + L) ^ 8 ≤ k.Chor * (D : ℝ) ^ 3 * (4 ^ 8 * L ^ 8) := by gcongr
      nlinarith
    have h9 : G ^ 2 / 16 + 12 * G ≤ 13 := by nlinarith
    nlinarith
  exact ⟨hT2, hB, hprice⟩

end Alone

open Alone in
/-- **The anchor alone** (Theorem 1.1 of the paper, first two ranges) under the noise class N3: from one valid
choice of the anchor's constants and Lemma 4.3 of the paper on the settings of the class,
`Q_D(G) ≤ (4⁹ C_hor + 13/log⁸ 2) D³ log⁸(2D/G)` in
the class N3 for every `D ≥ 1` and `0 < G ≤ 1`, the stage being chosen before the noise. -/
theorem octaveBound_anchorAloneN (hA : AnchorAloneInputsN) : ∃ C : ℝ, OctaveBoundN (3 / 2) C 8 := by
  obtain ⟨⟨k, hk, hS, hH⟩, hR⟩ := hA
  refine ⟨4 ^ 9 * k.Chor + 13 / log 2 ^ 8, fun D hD G hG hG1 => ?_⟩
  obtain ⟨hT2, hB, hprice⟩ := anchorAlone_arith hH hD hG hG1
  set T := anchorHorizon k D (G / 8) with hTdef
  have hsucc : OctaveSucceedsN D G (machine (anchorPar k D T) T) :=
    OctaveSucceedsN.of_three_quarters fun f hf nz hnz c _ =>
      olawN_machine hT2 hG hB hf c (ecostN_machine_le hR hk hD hT2 (hS D T hD hT2) hf hnz c)
  unfold octavePriceN
  refine (iInf₂_le (machine (anchorPar k D T) T) hsucc).trans ?_
  unfold stagePriceN
  refine iSup₂_le fun f hf => iSup₂_le fun nz hnz => iSup₂_le fun c _ => ?_
  calc ENNReal.ofReal G * (machine (anchorPar k D T) T).ecostN nz (physOracle f) (physBill f) c
      ≤ ENNReal.ofReal G *
          ENNReal.ofReal ((5 / 2) * ((anchorPar k D T).Fmax / (anchorPar k D T).eta) + 12) :=
        mul_le_mul_right (ecostN_machine_le hR hk hD hT2 (hS D T hD hT2) hf hnz c) _
    _ = ENNReal.ofReal (G * ((5 / 2) * ((anchorPar k D T).Fmax / (anchorPar k D T).eta) + 12)) :=
        (ENNReal.ofReal_mul hG.le).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hprice

end BcoDim
