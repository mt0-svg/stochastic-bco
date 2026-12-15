/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Field.Model
public import Mathlib.Probability.ProductMeasure

@[expose] public section

/-!
# The semantics of a machine against a random oracle

A random oracle `O : ROracle X` is a law `O.P` on a measurable space `O.Θ` and a jointly measurable map
`O.ev : O.Θ → X → ℝ`: a play at `x` in a round whose parameter is `θ` observes `O.ev θ x`. The parameters of the
rounds are independent of law `O.P`, and independent of the machine's seed. A random loss gives one
(`RandLoss.oracle`: `ev = obs`, the loss of the round at the played point); a machine that plays through a map
`φ`, or reads a known shift of the observation, runs against another (`ROracle.comap`, `ROracle.addKnown`).

The machine semantics of Machine.lean and N3/Run.lean with the parameter sequence `θ : ℕ → O.Θ` in place of the
noise sequence:

* `trajF O s θ`: the state process; `costF O b k s θ`: the bill of the first `k` rounds;
* `PF O = μ ⊗ O.P^ℕ`: the probability space of a run; `ecostF O b`, `olawF O`: the expected bill and the law of the
  output;
* `valF O b F k s = 𝔼 [costF k + F (state after k rounds)]` with its one-step recursion
  `valF O b F (k + 1) s = b (act s) + 𝔼_{θ ~ P} valF O b F k (step s (ev θ (act s)))` for `s` not halted
  (`valF_succ`). The law of the parameters is the same at every round, so the rest of the run faces the same
  oracle: no shift of the law appears, unlike `valN_succ`.
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib.Bandit

/-- A random oracle on `X`: the observation of a play at `x` in a round of parameter `θ` is `ev θ x`, the parameters
of the rounds independent of law `P`. -/
structure ROracle (X : Type) [MeasurableSpace X] : Type 1 where
  /-- The parameters. -/
  Θ : Type
  [mΘ : MeasurableSpace Θ]
  /-- The law of the parameter of a round. -/
  P : Measure Θ
  [prob : IsProbabilityMeasure P]
  /-- The observation. -/
  ev : Θ → X → ℝ
  measurable_ev : Measurable fun p : Θ × X => ev p.1 p.2

attribute [instance] ROracle.mΘ ROracle.prob

namespace ROracle

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- The oracle seen by a machine that plays `φ y` when it plays `y`. -/
noncomputable def comap (O : ROracle X) {φ : Y → X} (hφ : Measurable φ) : ROracle Y where
  Θ := O.Θ
  P := O.P
  ev θ y := O.ev θ (φ y)
  measurable_ev := O.measurable_ev.comp (measurable_fst.prodMk (hφ.comp measurable_snd))

/-- The oracle whose observation is shifted by a known measurable function of the point. -/
noncomputable def addKnown (O : ROracle X) {β : X → ℝ} (hβ : Measurable β) : ROracle X where
  Θ := O.Θ
  P := O.P
  ev θ x := O.ev θ x + β x
  measurable_ev := O.measurable_ev.add (hβ.comp measurable_snd)

/-- The law of the parameter sequence. -/
noncomputable def seqLaw (O : ROracle X) : Measure (ℕ → O.Θ) := Measure.infinitePi fun _ : ℕ => O.P

instance (O : ROracle X) : IsProbabilityMeasure O.seqLaw := by unfold seqLaw; infer_instance

end ROracle

/-- The random oracle of a random loss: the loss of the round at the played point. -/
noncomputable def RandLoss.oracle {D : ℕ} (R : RandLoss D) : ROracle (Euc D) where
  Θ := R.Θ
  P := R.P
  ev := R.obs
  measurable_ev := R.measurable_obs

/-! ### Sequences of parameters -/

section Seq

variable {Θ : Type}

/-- Prepend a value to a sequence. -/
def consP (a : Θ) (w : ℕ → Θ) : ℕ → Θ
  | 0 => a
  | t + 1 => w t

/-- Drop the first value of a sequence. -/
def tailP (z : ℕ → Θ) : ℕ → Θ := fun t => z (t + 1)

@[simp] lemma consP_zero (a : Θ) (w : ℕ → Θ) : consP a w 0 = a := rfl

@[simp] lemma consP_succ (a : Θ) (w : ℕ → Θ) (t : ℕ) : consP a w (t + 1) = w t := rfl

@[simp] lemma tailP_apply (z : ℕ → Θ) (t : ℕ) : tailP z t = z (t + 1) := rfl

@[simp] lemma tailP_consP (a : Θ) (w : ℕ → Θ) : tailP (consP a w) = w := rfl

lemma measurable_consP [MeasurableSpace Θ] : Measurable fun p : Θ × (ℕ → Θ) => consP p.1 p.2 := by
  rw [measurable_pi_iff]
  intro t
  cases t with
  | zero => exact measurable_fst
  | succ t => exact (measurable_pi_apply t).comp measurable_snd

lemma measurable_tailP [MeasurableSpace Θ] : Measurable (tailP (Θ := Θ)) :=
  measurable_pi_iff.2 fun t => measurable_pi_apply (t + 1)

/-- Under `P ⊗ P^ℕ`, prepending the first value to the sequence gives `P^ℕ`. -/
theorem map_consP_infinitePi [MeasurableSpace Θ] (P : Measure Θ) [IsProbabilityMeasure P] :
    (P.prod (Measure.infinitePi fun _ : ℕ => P)).map (fun p => consP p.1 p.2) =
      Measure.infinitePi fun _ : ℕ => P := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hpi : MeasurableSet (Set.pi (↑s : Set ℕ) t) :=
    MeasurableSet.pi s.countable_toSet fun i _ => ht i
  rw [Measure.map_apply measurable_consP hpi]
  have hpre : (fun p : Θ × (ℕ → Θ) => consP p.1 p.2) ⁻¹' Set.pi (↑s : Set ℕ) t =
      (if 0 ∈ s then t 0 else Set.univ) ×ˢ
        Set.pi (↑(s.preimage Nat.succ (Nat.succ_injective.injOn)) : Set ℕ) (fun i => t (i + 1)) := by
    ext ⟨a, w⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_preimage]
    constructor
    · intro h
      refine ⟨?_, fun i hi => h (i + 1) hi⟩
      split_ifs with h0
      · exact h 0 h0
      · trivial
    · rintro ⟨h0, h1⟩ i hi
      cases i with
      | zero => simpa [hi] using h0
      | succ i => exact h1 i hi
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht (i + 1)),
    prod_split_zero s fun i => P (t i)]
  split_ifs <;> simp

/-- The integral form: `𝔼 F(θ) = 𝔼_a 𝔼_w F(a :: w)` with `a ~ P` and `w ~ P^ℕ` independent. -/
theorem lintegral_infinitePi_cons [MeasurableSpace Θ] (P : Measure Θ) [IsProbabilityMeasure P] {F : (ℕ → Θ) → ENNReal}
    (hF : Measurable F) :
    ∫⁻ θ, F θ ∂(Measure.infinitePi fun _ : ℕ => P) =
      ∫⁻ a, ∫⁻ w, F (consP a w) ∂(Measure.infinitePi fun _ : ℕ => P) ∂P := by
  conv_lhs => rw [← map_consP_infinitePi P]
  rw [lintegral_map hF measurable_consP]
  exact lintegral_prod (fun p : Θ × (ℕ → Θ) => F (consP p.1 p.2)) (hF.comp measurable_consP).aemeasurable

end Seq

namespace Machine

variable {X ι α : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace α] (M : Machine X ι α)
  (O : ROracle X)

/-- The trajectory from the state `s` against the oracle `O` and the parameters `θ`: in round `t` the state plays
`act`, observes `O.ev (θ t) (act)` and steps, unless it is halted. -/
noncomputable def trajF (s : M.S) (θ : ℕ → O.Θ) : ℕ → M.S
  | 0 => s
  | t + 1 => by
    classical
    exact if trajF s θ t ∈ M.halt then trajF s θ t
      else M.step (trajF s θ t) (O.ev (θ t) (M.act (trajF s θ t)))

/-- The bill of the first `k` rounds. -/
noncomputable def costF (b : X → ENNReal) (k : ℕ) (s : M.S) (θ : ℕ → O.Θ) : ENNReal :=
  ∑ t ∈ Finset.range k, M.haltᶜ.indicator (fun s' => b (M.act s')) (M.trajF O s θ t)

/-- The probability space of a run: the seed and the parameter sequence. -/
noncomputable def PF : Measure (M.Ω × (ℕ → O.Θ)) := M.μ.prod O.seqLaw

instance : IsProbabilityMeasure (M.PF O) := by unfold PF; infer_instance

/-- The expected bill of a run from the input `i`. -/
noncomputable def ecostF (b : X → ENNReal) (i : ι) : ENNReal :=
  ∫⁻ p, M.costF O b M.bound (M.init i p.1) p.2 ∂M.PF O

/-- The law of the output of a run from the input `i`. -/
noncomputable def olawF (i : ι) : Measure α :=
  (M.PF O).map fun p => M.out (M.trajF O (M.init i p.1) p.2 M.bound)

/-- The expected bill of the first `k` rounds from `s`, plus the reward `F` of the state after them. -/
noncomputable def valF (b : X → ENNReal) (F : M.S → ENNReal) (k : ℕ) (s : M.S) : ENNReal :=
  ∫⁻ θ, (M.costF O b k s θ + F (M.trajF O s θ k)) ∂O.seqLaw

variable {M O} {s : M.S} {θ : ℕ → O.Θ} {b : X → ENNReal} {F : M.S → ENNReal}

lemma trajF_zero : M.trajF O s θ 0 = s := rfl

lemma trajF_succ_of_mem {t : ℕ} (h : M.trajF O s θ t ∈ M.halt) : M.trajF O s θ (t + 1) = M.trajF O s θ t := by
  simp only [trajF, h, ↓reduceIte]

lemma trajF_succ_of_not_mem {t : ℕ} (h : M.trajF O s θ t ∉ M.halt) :
    M.trajF O s θ (t + 1) = M.step (M.trajF O s θ t) (O.ev (θ t) (M.act (M.trajF O s θ t))) := by
  simp only [trajF, h, ↓reduceIte]

lemma trajF_of_mem (hs : s ∈ M.halt) : ∀ t, M.trajF O s θ t = s
  | 0 => rfl
  | t + 1 => by rw [trajF_succ_of_mem (by rw [trajF_of_mem hs t]; exact hs), trajF_of_mem hs t]

lemma trajF_stays {t : ℕ} (h : M.trajF O s θ t ∈ M.halt) : ∀ u, t ≤ u → M.trajF O s θ u = M.trajF O s θ t := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => rfl
  | succ u _ ih => rw [trajF_succ_of_mem (by rw [ih]; exact h), ih]

/-- The trajectory is the feed of its own observations. -/
lemma trajF_eq_feed : ∀ t, M.trajF O s θ t =
    feed M.step M.halt s (fun u => O.ev (θ u) (M.act (M.trajF O s θ u))) t
  | 0 => rfl
  | t + 1 => by
    by_cases h : M.trajF O s θ t ∈ M.halt
    · rw [trajF_succ_of_mem h, feed_succ_of_mem (by rw [← trajF_eq_feed t]; exact h), trajF_eq_feed t]
    · rw [trajF_succ_of_not_mem h, feed_succ_of_not_mem (by rw [← trajF_eq_feed t]; exact h),
        ← trajF_eq_feed t]

lemma HaltsWithin.trajF_mem {k : ℕ} (h : M.HaltsWithin s k) : M.trajF O s θ k ∈ M.halt := by
  rw [trajF_eq_feed]; exact h _

lemma trajF_succ_shift (hs : s ∉ M.halt) :
    ∀ t, M.trajF O s θ (t + 1) = M.trajF O (M.step s (O.ev (θ 0) (M.act s))) (tailP θ) t
  | 0 => by rw [trajF_succ_of_not_mem (by exact hs)]; rfl
  | t + 1 => by
    have ih := trajF_succ_shift hs t
    by_cases h : M.trajF O s θ (t + 1) ∈ M.halt
    · rw [trajF_succ_of_mem h, ih, trajF_succ_of_mem (by rw [← ih]; exact h)]
    · rw [trajF_succ_of_not_mem h, ih, trajF_succ_of_not_mem (by rw [← ih]; exact h)]
      rfl

lemma measurable_trajF : ∀ t, Measurable fun p : M.S × (ℕ → O.Θ) => M.trajF O p.1 p.2 t
  | 0 => measurable_fst
  | t + 1 => by
    classical
    have ih : Measurable fun p : M.S × (ℕ → O.Θ) => M.trajF O p.1 p.2 t := measurable_trajF t
    have hobs : Measurable fun p : M.S × (ℕ → O.Θ) => O.ev (p.2 t) (M.act (M.trajF O p.1 p.2 t)) :=
      O.measurable_ev.comp (((measurable_pi_apply t).comp measurable_snd).prodMk (M.measurable_act.comp ih))
    have h2 : Measurable fun p : M.S × (ℕ → O.Θ) =>
        M.step (M.trajF O p.1 p.2 t) (O.ev (p.2 t) (M.act (M.trajF O p.1 p.2 t))) :=
      M.measurable_step.comp (ih.prodMk hobs)
    have heq : (fun p : M.S × (ℕ → O.Θ) => M.trajF O p.1 p.2 (t + 1)) = fun p =>
        if M.trajF O p.1 p.2 t ∈ M.halt then M.trajF O p.1 p.2 t
        else M.step (M.trajF O p.1 p.2 t) (O.ev (p.2 t) (M.act (M.trajF O p.1 p.2 t))) := by
      funext p
      by_cases h : M.trajF O p.1 p.2 t ∈ M.halt
      · simp only [h, ↓reduceIte, trajF_succ_of_mem h]
      · simp only [h, ↓reduceIte, trajF_succ_of_not_mem h]
    rw [heq]
    exact Measurable.ite (M.measurableSet_halt.preimage ih) ih h2

lemma costF_of_mem (hs : s ∈ M.halt) (k : ℕ) : M.costF O b k s θ = 0 := by
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [trajF_of_mem hs]
  exact Set.indicator_of_notMem (Set.notMem_compl_iff.2 hs) _

lemma costF_succ_shift (hs : s ∉ M.halt) (k : ℕ) :
    M.costF O b (k + 1) s θ = b (M.act s) + M.costF O b k (M.step s (O.ev (θ 0) (M.act s))) (tailP θ) := by
  unfold costF
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  · rw [trajF_zero]; exact Set.indicator_of_mem (show s ∈ M.haltᶜ from hs) _
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [trajF_succ_shift hs]

lemma costF_zero_bill (k : ℕ) : M.costF O (fun _ => 0) k s θ = 0 := by
  simp [costF]

lemma costF_stable {k k' : ℕ} (h : M.HaltsWithin s k) (hk : k ≤ k') :
    M.costF O b k' s θ = M.costF O b k s θ := by
  unfold costF
  rw [← Finset.sum_range_add_sum_Ico _ hk, Finset.sum_eq_zero (s := Finset.Ico k k') fun t ht => ?_, add_zero]
  rw [trajF_stays h.trajF_mem t (Finset.mem_Ico.1 ht).1]
  exact Set.indicator_of_notMem (Set.notMem_compl_iff.2 h.trajF_mem) _

lemma measurable_costF (hb : Measurable b) (k : ℕ) :
    Measurable fun p : M.S × (ℕ → O.Θ) => M.costF O b k p.1 p.2 :=
  Finset.measurable_sum _ fun t _ =>
    ((hb.comp M.measurable_act).indicator M.measurableSet_halt.compl).comp (measurable_trajF t)

/-! ### The value and its one-step recursion -/

lemma valF_of_mem (hs : s ∈ M.halt) (k : ℕ) : M.valF O b F k s = F s := by
  simp [valF, costF_of_mem hs, trajF_of_mem hs]

lemma valF_zero : M.valF O b F 0 s = F s := by
  simp [valF, costF, trajF_zero]

lemma measurable_valF (hb : Measurable b) (hF : Measurable F) (k : ℕ) : Measurable (M.valF O b F k) :=
  ((measurable_costF hb k).add (hF.comp (measurable_trajF k))).lintegral_prod_right'

/-- The one-step recursion: the first observation is `ev θ (act s)` with `θ ~ P`, and the rest of the run faces the
same oracle. -/
lemma valF_succ (hb : Measurable b) (hF : Measurable F) (hs : s ∉ M.halt) (k : ℕ) :
    M.valF O b F (k + 1) s = b (M.act s) + ∫⁻ a, M.valF O b F k (M.step s (O.ev a (M.act s))) ∂O.P := by
  have hm : Measurable fun θ => M.costF O b (k + 1) s θ + F (M.trajF O s θ (k + 1)) :=
    ((measurable_costF hb (k + 1)).add (hF.comp (measurable_trajF (k + 1)))).comp
      (measurable_const.prodMk measurable_id)
  rw [valF, ROracle.seqLaw, lintegral_infinitePi_cons O.P hm]
  have : ∀ a, ∫⁻ w, (M.costF O b (k + 1) s (consP a w) + F (M.trajF O s (consP a w) (k + 1)))
      ∂(Measure.infinitePi fun _ : ℕ => O.P) = b (M.act s) + M.valF O b F k (M.step s (O.ev a (M.act s))) := by
    intro a
    simp_rw [costF_succ_shift hs, trajF_succ_shift hs, consP_zero, tailP_consP, add_assoc]
    rw [lintegral_const_add_prob]
    rfl
  simp_rw [this]
  rw [lintegral_const_add_prob]

lemma valF_stable {k k' : ℕ} (h : M.HaltsWithin s k) (hk : k ≤ k') :
    M.valF O b F k' s = M.valF O b F k s := by
  unfold valF
  congr 1
  funext θ
  rw [costF_stable h hk, trajF_stays h.trajF_mem k' hk]

/-! ### The semantics through `valF` -/

lemma measurable_out_finalF (i : ι) :
    Measurable fun p : M.Ω × (ℕ → O.Θ) => M.out (M.trajF O (M.init i p.1) p.2 M.bound) :=
  M.measurable_out.comp ((measurable_trajF M.bound).comp ((M.measurable_init_left i).prodMap measurable_id))

lemma ecostF_eq_valF (hb : Measurable b) (i : ι) :
    M.ecostF O b i = ∫⁻ ω, M.valF O b (fun _ => 0) M.bound (M.init i ω) ∂M.μ := by
  have hm : Measurable fun p : M.Ω × (ℕ → O.Θ) => M.costF O b M.bound (M.init i p.1) p.2 :=
    (measurable_costF hb M.bound).comp ((M.measurable_init_left i).prodMap measurable_id)
  unfold ecostF PF
  rw [lintegral_prod _ hm.aemeasurable]
  simp [valF]

lemma lintegral_olawF (i : ι) {g : α → ENNReal} (hg : Measurable g) :
    ∫⁻ y, g y ∂(M.olawF O i) = ∫⁻ ω, M.valF O (fun _ => 0) (g ∘ M.out) M.bound (M.init i ω) ∂M.μ := by
  have hm : Measurable fun p : M.Ω × (ℕ → O.Θ) => g (M.out (M.trajF O (M.init i p.1) p.2 M.bound)) :=
    hg.comp (measurable_out_finalF i)
  unfold olawF PF
  rw [lintegral_map hg (measurable_out_finalF i), lintegral_prod _ hm.aemeasurable]
  simp [valF, costF_zero_bill]

lemma olawF_apply (i : ι) {A : Set α} (hA : MeasurableSet A) :
    M.olawF O i A = ∫⁻ ω, M.valF O (fun _ => 0) (A.indicator 1 ∘ M.out) M.bound (M.init i ω) ∂M.μ := by
  rw [← lintegral_olawF i (measurable_one.indicator hA), lintegral_indicator_one hA]

instance (i : ι) : IsProbabilityMeasure (M.olawF O i) := by
  unfold olawF; infer_instance

end Machine

end BcoDim.Lib.Bandit
