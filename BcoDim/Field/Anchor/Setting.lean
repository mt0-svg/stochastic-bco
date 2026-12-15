/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Learner.ModBase
public import BcoDim.Anchor.Learner.RunMeas
public import BcoDim.Width.Bern
public import BcoDim.Lib.Probability.FreezeIndep
public import BcoDim.Lib.Probability.NoiseMix

@[expose] public section

/-!
# The anchor's probability setting under a field noise

The setting `LGSettingN` of the anchor (BcoDim/Anchor/Defs.lean) has a noise sequence independent of the plays. Under a
random loss the noise of a round depends on the played point (Lemma "The noise of random losses" of the paper). `LGSettingF d Ω`
is the anchor's setting for such a noise:

* the round `t` draws `V_t = (W_t, θ_t)`, the exploration vector and a parameter of law `Q` on an arbitrary measurable
  space `Θ`, of law `N(0, I) ⊗ Q`, independent of `F t` and `F (t + 1)`-measurable;
* its noise is `Z_t = g_t(ω, W_t, θ_t)` (the field `nz`), with `g_t` measurable for `F t ⊗ B` and `θ ↦ g_t(ω, w, θ)`
  `1`-subgaussian under `Q` at every `ω` and `w`: the noise may depend on the past and on the exploration vector,
  hence on the played point `μ_t + A_t W_t`.

The run is still `p.run φ σ (G.wseq ω) (G.zseq ω)` with the realised noise `Z`, so every pathwise lemma of the anchor
is used as it stands. Given `F t`, the randomness `U_t = (W_t, Z_t)` of the round has the law
`nuF d (G.lawAt t ω)` (`BcoDim.Lib.Probability.NoiseLaw.mix`): `W_t ~ N(0, I)` and, given `W_t = w`, a `1`-subgaussian noise.
It replaces the law `nuN d (N t)` of the class N3 in every frozen statement:

* `frozen_leF`, `lintegral_freezeF`, `condExp_freezeF`: the freezing lemmas for events, lower integrals and
  conditional expectations at round `t`, sections measured by `nuF d (G.lawAt t ω)`;
* `bernstein_unionF`, `bernstein_union_absF`: Bernstein's inequality over a finite family (`Width.bernstein_unionN`)
  for increments `g(ω, U_t)` with a `ψ₁` bound under `nuF d (G.lawAt t ω)`;
* `measurable_runF`: the run is adapted.

Each is the statement for `V_t`, which is independent of `F t` with a fixed law, applied to the increment composed with
the realisation `(ω, w, θ) ↦ (ω, w, g_t(ω, w, θ))` (`rzF`).
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Probability

namespace BcoDim.Anchor

variable {d : ℕ}

/-- The anchor's setting under a field noise: `(W_t, θ_t)` of law `N(0, I) ⊗ Q`, independent of `F t`, and the noise
`Z_t = nz t (ω, W_t, θ_t)`, measurable for `F t ⊗ B` and `1`-subgaussian in `θ` at every `ω` and `w`. -/
structure LGSettingF (d : ℕ) (Ω : Type*) [mΩ : MeasurableSpace Ω] where
  P : Measure Ω
  [isProb : IsProbabilityMeasure P]
  F : Filtration ℕ mΩ
  /-- The parameters of a round. -/
  Θ : Type
  [mΘ : MeasurableSpace Θ]
  /-- The law of the parameter of a round. -/
  Q : Measure Θ
  [probQ : IsProbabilityMeasure Q]
  W : ℕ → Ω → Euc d
  θ : ℕ → Ω → Θ
  measW : ∀ t, Measurable[F (t + 1)] (W t)
  measθ : ∀ t, Measurable[F (t + 1)] (θ t)
  indep : ∀ t, Indep (F t) (MeasurableSpace.comap (fun ω => (W t ω, θ t ω)) inferInstance) P
  law : ∀ t, P.map (fun ω => (W t ω, θ t ω)) = (gam d).prod Q
  /-- The noise of round `t` from the past, the exploration vector and the parameter. -/
  nz : ℕ → Ω × (Euc d × Θ) → ℝ
  measNz : ∀ t, Measurable[(F t).prod inferInstance] (nz t)
  subG : ∀ t ω w, HasSubgaussianMGF (fun a => nz t (ω, (w, a))) 1 Q

attribute [instance] LGSettingF.isProb LGSettingF.mΘ LGSettingF.probQ

/-- The law of the randomness `(W, Z)` of one round under the noise law `L`: `W ~ N(0, I)` and, given `W = w`, the
noise `h (w, θ)`, `θ ~ L.Q`. -/
noncomputable abbrev _root_.BcoDim.Width.nuF (d : ℕ) (L : NoiseLaw (Euc d)) : Measure (Euc d × ℝ) := L.mix (gam d)

namespace LGSettingF

variable {Ω : Type*} [MeasurableSpace Ω] (G : LGSettingF d Ω)

/-- The noise of round `t`. -/
noncomputable def Z (t : ℕ) (ω : Ω) : ℝ := G.nz t (ω, (G.W t ω, G.θ t ω))

/-- The exploration sequence of a sample point. -/
def wseq (ω : Ω) : ℕ → Euc d := fun t => G.W t ω

/-- The noise sequence of a sample point. -/
noncomputable def zseq (ω : Ω) : ℕ → ℝ := fun t => G.Z t ω

/-- The draw of round `t`, `V_t = (W_t, θ_t)`. -/
def V (t : ℕ) (ω : Ω) : Euc d × G.Θ := (G.W t ω, G.θ t ω)

/-- The randomness of round `t` read by the anchor, `U_t = (W_t, Z_t)`. -/
noncomputable def U (t : ℕ) (ω : Ω) : Euc d × ℝ := (G.W t ω, G.Z t ω)

theorem measurable_V (t : ℕ) : Measurable[G.F (t + 1)] (G.V t) := (G.measW t).prodMk (G.measθ t)

theorem indep_V (t : ℕ) : Indep (G.F t) (MeasurableSpace.comap (G.V t) inferInstance) G.P := G.indep t

theorem map_V (t : ℕ) : G.P.map (G.V t) = (gam d).prod G.Q := G.law t

/-- The realisation of round `t`: `(ω, w, θ) ↦ (ω, w, g_t(ω, w, θ))`. -/
noncomputable def rzF (t : ℕ) (x : Ω × (Euc d × G.Θ)) : Ω × (Euc d × ℝ) := (x.1, (x.2.1, G.nz t x))

theorem measurable_rzF (t : ℕ) :
    @Measurable _ _ ((G.F t).prod inferInstance) ((G.F t).prod inferInstance) (G.rzF t) := by
  have h1 : @Measurable (Ω × (Euc d × G.Θ)) Ω ((G.F t).prod inferInstance) (G.F t) Prod.fst := @measurable_fst Ω _ (G.F t) _
  have h2 : @Measurable (Ω × (Euc d × G.Θ)) (Euc d) ((G.F t).prod inferInstance) _ (fun x : Ω × (Euc d × G.Θ) => x.2.1) :=
    (@measurable_snd Ω _ (G.F t) _).fst
  exact h1.prodMk (h2.prodMk (G.measNz t))

theorem measZ (t : ℕ) : Measurable[G.F (t + 1)] (G.Z t) := by
  have hid : @Measurable Ω Ω (G.F (t + 1)) (G.F t) id := measurable_id'' (G.F.mono (Nat.le_succ t))
  have hpair : @Measurable Ω (Ω × (Euc d × G.Θ)) (G.F (t + 1)) ((G.F t).prod inferInstance)
      (fun ω => (ω, G.V t ω)) := hid.prodMk (G.measurable_V t)
  exact (G.measNz t).comp hpair

theorem measurable_U (t : ℕ) : Measurable[G.F (t + 1)] (G.U t) := (G.measW t).prodMk (G.measZ t)

/-- The section of the noise at `ω` is measurable. -/
theorem measurable_nz_section (t : ℕ) (ω : Ω) : Measurable fun v : Euc d × G.Θ => G.nz t (ω, v) :=
  (G.measNz t).comp (@measurable_prodMk_left Ω (Euc d × G.Θ) (G.F t) _ ω)

/-- The noise law of round `t` at the sample point `ω`. -/
noncomputable def lawAt (t : ℕ) (ω : Ω) : NoiseLaw (Euc d) where
  Θ := G.Θ
  Q := G.Q
  h v := G.nz t (ω, v)
  measurable_h := G.measurable_nz_section t ω
  subG w := G.subG t ω w

/-- A section of a function measurable for `F t ⊗ B` is measurable. -/
theorem measurable_section {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] {t : ℕ} {H : Ω × β → γ}
    (hH : Measurable[(G.F t).prod inferInstance] H) (ω : Ω) : Measurable fun u => H (ω, u) :=
  hH.comp (@measurable_prodMk_left Ω β (G.F t) _ ω)

/-- The sections of a set measurable for `F t ⊗ B` are measurable. -/
theorem measurableSet_section {β : Type*} [MeasurableSpace β] {t : ℕ} {B : Set (Ω × β)}
    (hB : MeasurableSet[(G.F t).prod inferInstance] B) (ω : Ω) : MeasurableSet {u | (ω, u) ∈ B} :=
  (@measurable_prodMk_left Ω β (G.F t) _ ω) hB

/-! ### The freezing lemmas -/

/-- **The freezing lemma for an event** at round `r`: if every section of `B` has law at most `δ` under the noise law
of the round at its sample point, then `P((ω, U_r ω) ∈ B) ≤ δ`. -/
theorem frozen_leF (r : ℕ) {B : Set (Ω × (Euc d × ℝ))} (hB : MeasurableSet[(G.F r).prod inferInstance] B)
    {δ : ℝ≥0∞} (h : ∀ ω, Width.nuF d (G.lawAt r ω) {q | (ω, q) ∈ B} ≤ δ) :
    G.P {ω | (ω, G.U r ω) ∈ B} ≤ δ := by
  have hB' : MeasurableSet[(G.F r).prod inferInstance] (G.rzF r ⁻¹' B) := G.measurable_rzF r hB
  have hV : Measurable (G.V r) := (G.measurable_V r).mono (G.F.le (r + 1)) le_rfl
  refine measure_frozen_le (G.F.le r) hV (G.indep_V r) hB' fun ω => ?_
  rw [G.map_V r]
  have hs := G.measurableSet_section hB ω
  have e : {u : Euc d × G.Θ | (ω, u) ∈ G.rzF r ⁻¹' B} =
      (fun v : Euc d × G.Θ => (v.1, (G.lawAt r ω).h v)) ⁻¹' {q | (ω, q) ∈ B} := rfl
  rw [e]
  calc _ = Width.nuF d (G.lawAt r ω) {q | (ω, q) ∈ B} := (Measure.map_apply (G.lawAt r ω).measurable_pair hs).symm
    _ ≤ δ := h ω

/-- **The freezing lemma for lower integrals** at round `t`. -/
theorem lintegral_freezeF (t : ℕ) {H : Ω × (Euc d × ℝ) → ℝ≥0∞}
    (hH : Measurable[(G.F t).prod inferInstance] H) :
    ∫⁻ ω, H (ω, G.U t ω) ∂G.P = ∫⁻ ω, ∫⁻ q, H (ω, q) ∂(Width.nuF d (G.lawAt t ω)) ∂G.P := by
  have hV : Measurable (G.V t) := (G.measurable_V t).mono (G.F.le (t + 1)) le_rfl
  have hH' : Measurable[(G.F t).prod inferInstance] (H ∘ G.rzF t) := hH.comp (G.measurable_rzF t)
  have h := Conc.lintegral_freeze (G.F.le t) hV (G.indep_V t) hH'
  refine h.trans (lintegral_congr fun ω => ?_)
  rw [G.map_V t]
  exact (lintegral_map (G.measurable_section hH ω) (G.lawAt t ω).measurable_pair).symm

/-- **The freezing lemma for conditional expectations** at round `t`. -/
theorem condExp_freezeF (t : ℕ) {f : Ω × (Euc d × ℝ) → ℝ} (hf : StronglyMeasurable[(G.F t).prod inferInstance] f)
    (hint : Integrable (fun ω => f (ω, G.U t ω)) G.P) :
    G.P[fun ω => f (ω, G.U t ω) | G.F t] =ᵐ[G.P] fun ω => ∫ q, f (ω, q) ∂(Width.nuF d (G.lawAt t ω)) := by
  have hV : Measurable (G.V t) := (G.measurable_V t).mono (G.F.le (t + 1)) le_rfl
  have hf' : StronglyMeasurable[(G.F t).prod inferInstance] (f ∘ G.rzF t) :=
    (hf.measurable.comp (G.measurable_rzF t)).stronglyMeasurable
  have h := condExp_freeze_indep (G.F.le t) hV (G.indep_V t) hf' hint
  refine h.trans (Filter.Eventually.of_forall fun ω => ?_)
  show ∫ u, f (G.rzF t (ω, u)) ∂(G.P.map (G.V t)) = ∫ q, f (ω, q) ∂(Width.nuF d (G.lawAt t ω))
  rw [G.map_V t]
  have hs : StronglyMeasurable fun q => f (ω, q) := (G.measurable_section hf.measurable ω).stronglyMeasurable
  exact (integral_map (G.lawAt t ω).measurable_pair.aemeasurable hs.aestronglyMeasurable).symm

/-- The frozen mean of an increment, read on `V_t`, is its mean under the noise law of the round. -/
theorem integral_rzF {t : ℕ} {g : Ω × (Euc d × ℝ) → ℝ} (hg : Measurable[(G.F t).prod inferInstance] g) (ω : Ω) :
    ∫ u, (g ∘ G.rzF t) (ω, u) ∂((gam d).prod G.Q) = ∫ q, g (ω, q) ∂(Width.nuF d (G.lawAt t ω)) :=
  (integral_map (G.lawAt t ω).measurable_pair.aemeasurable
    (G.measurable_section hg ω).aestronglyMeasurable).symm

theorem lintegral_rzF {t : ℕ} {H : Ω × (Euc d × ℝ) → ℝ≥0∞} (hH : Measurable[(G.F t).prod inferInstance] H)
    (ω : Ω) :
    ∫⁻ u, (H ∘ G.rzF t) (ω, u) ∂((gam d).prod G.Q) = ∫⁻ q, H (ω, q) ∂(Width.nuF d (G.lawAt t ω)) :=
  (lintegral_map (G.measurable_section hH ω) (G.lawAt t ω).measurable_pair).symm

/-- The frozen mean under the noise law of round `t` of a function measurable for `F t ⊗ B` is `F t`-measurable. -/
theorem measurable_integral_lawAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {t : ℕ} {H : Ω × (Euc d × ℝ) → E}
    (hH : Measurable[(G.F t).prod inferInstance] H) :
    Measurable[G.F t] (fun ω => ∫ q, H (ω, q) ∂(Width.nuF d (G.lawAt t ω))) := by
  have hH' : Measurable[(G.F t).prod inferInstance] (H ∘ G.rzF t) := hH.comp (G.measurable_rzF t)
  have e : (fun ω => ∫ q, H (ω, q) ∂(Width.nuF d (G.lawAt t ω))) =
      fun ω => ∫ u, (H ∘ G.rzF t) (ω, u) ∂((gam d).prod G.Q) := by
    funext ω
    exact integral_map (G.lawAt t ω).measurable_pair.aemeasurable
      (G.measurable_section hH ω).aestronglyMeasurable
  rw [e]
  exact (@StronglyMeasurable.integral_prod_right' Ω (Euc d × G.Θ) E (G.F t) _ ((gam d).prod G.Q) _ _ _ _
    hH'.stronglyMeasurable).measurable

/-! ### Bernstein's inequality over a finite family -/

/-- **Bernstein over a finite family**, upper tail, for increments of `U_t` with a `ψ₁` bound under the noise law of
the round. -/
theorem bernstein_unionF {ι : Type*} (I : Finset ι) {g : ι → ℕ → Ω × (Euc d × ℝ) → ℝ}
    (hg : ∀ i t, Measurable[(G.F t).prod inferInstance] (g i t)) {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    (hpsi : ∀ i t ω, ∫⁻ u, ENNReal.ofReal (exp (|g i t (ω, u)| / α i)) ∂(Width.nuF d (G.lawAt t ω)) ≤ 2)
    (N : ℕ) {L : ℝ} (hL : 0 ≤ L) (hLN : L ≤ N) :
    G.P {ω | ∃ i ∈ I, 66 * α i * √(N * L) ≤
        ∑ t ∈ range N, (g i t (ω, G.U t ω) - ∫ u, g i t (ω, u) ∂(Width.nuF d (G.lawAt t ω)))} ≤
      ENNReal.ofReal (I.card * exp (-L)) := by
  have hg' : ∀ i t, Measurable[(G.F t).prod inferInstance] (g i t ∘ G.rzF t) := fun i t =>
    (hg i t).comp (G.measurable_rzF t)
  have hpsi' : ∀ i t ω, ∫⁻ u, ENNReal.ofReal (exp (|(g i t ∘ G.rzF t) (ω, u)| / α i)) ∂((gam d).prod G.Q) ≤ 2 := by
    intro i t ω
    have hm : Measurable[(G.F t).prod inferInstance] fun x => ENNReal.ofReal (exp (|g i t x| / α i)) :=
      (ENNReal.measurable_ofReal.comp (continuous_exp.measurable.comp (measurable_id.abs.div_const _))).comp (hg i t)
    rw [show (fun u => ENNReal.ofReal (exp (|(g i t ∘ G.rzF t) (ω, u)| / α i))) =
      fun u => ((fun x => ENNReal.ofReal (exp (|g i t x| / α i))) ∘ G.rzF t) (ω, u) from rfl,
      G.lintegral_rzF hm ω]
    exact hpsi i t ω
  have h := Width.bernstein_unionN (μ := G.P) (F := G.F) (U := G.V) (ν := fun _ => (gam d).prod G.Q) I
    G.measurable_V G.indep_V G.map_V hg' hα hpsi' N hL hLN
  refine le_trans (le_of_eq ?_) h
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  rw [show ∑ t ∈ range N, ((g i t ∘ G.rzF t) (ω, G.V t ω) - ∫ u, (g i t ∘ G.rzF t) (ω, u) ∂((gam d).prod G.Q)) =
    ∑ t ∈ range N, (g i t (ω, G.U t ω) - ∫ u, g i t (ω, u) ∂(Width.nuF d (G.lawAt t ω))) from
    sum_congr rfl fun t _ => by rw [G.integral_rzF (hg i t) ω]; rfl]

/-- **Bernstein over a finite family**, both tails. -/
theorem bernstein_union_absF {ι : Type*} (I : Finset ι) {g : ι → ℕ → Ω × (Euc d × ℝ) → ℝ}
    (hg : ∀ i t, Measurable[(G.F t).prod inferInstance] (g i t)) {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    (hpsi : ∀ i t ω, ∫⁻ u, ENNReal.ofReal (exp (|g i t (ω, u)| / α i)) ∂(Width.nuF d (G.lawAt t ω)) ≤ 2)
    (N : ℕ) {L : ℝ} (hL : 0 ≤ L) (hLN : L ≤ N) :
    G.P {ω | ∃ i ∈ I, 66 * α i * √(N * L) ≤
        |∑ t ∈ range N, (g i t (ω, G.U t ω) - ∫ u, g i t (ω, u) ∂(Width.nuF d (G.lawAt t ω)))|} ≤
      ENNReal.ofReal (2 * I.card * exp (-L)) := by
  set g' : ι → ℕ → Ω × (Euc d × ℝ) → ℝ := fun i t p => -g i t p
  have hg'm : ∀ i t, Measurable[(G.F t).prod inferInstance] (g' i t) := fun i t => (hg i t).neg
  have hpsi' : ∀ i t ω, ∫⁻ u, ENNReal.ofReal (exp (|g' i t (ω, u)| / α i)) ∂(Width.nuF d (G.lawAt t ω)) ≤ 2 := by
    intro i t ω
    simpa only [g', abs_neg] using hpsi i t ω
  have hneg : ∀ i ω, ∑ t ∈ range N, (g' i t (ω, G.U t ω) - ∫ u, g' i t (ω, u) ∂(Width.nuF d (G.lawAt t ω))) =
      -∑ t ∈ range N, (g i t (ω, G.U t ω) - ∫ u, g i t (ω, u) ∂(Width.nuF d (G.lawAt t ω))) := by
    intro i ω
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun t _ => ?_
    simp only [g', integral_neg]
    ring
  have hset : {ω | ∃ i ∈ I, 66 * α i * √(N * L) ≤
        |∑ t ∈ range N, (g i t (ω, G.U t ω) - ∫ u, g i t (ω, u) ∂(Width.nuF d (G.lawAt t ω)))|} ⊆
      {ω | ∃ i ∈ I, 66 * α i * √(N * L) ≤
        ∑ t ∈ range N, (g i t (ω, G.U t ω) - ∫ u, g i t (ω, u) ∂(Width.nuF d (G.lawAt t ω)))} ∪
      {ω | ∃ i ∈ I, 66 * α i * √(N * L) ≤
        ∑ t ∈ range N, (g' i t (ω, G.U t ω) - ∫ u, g' i t (ω, u) ∂(Width.nuF d (G.lawAt t ω)))} := by
    intro ω hω
    obtain ⟨i, hi, h⟩ := hω
    rcases le_abs'.1 h with h1 | h1
    · right
      refine ⟨i, hi, ?_⟩
      rw [hneg]
      linarith
    · left
      exact ⟨i, hi, h1⟩
  calc _ ≤ _ := measure_mono hset
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (I.card * exp (-L)) + ENNReal.ofReal (I.card * exp (-L)) :=
        add_le_add (G.bernstein_unionF I hg hα hpsi N hL hLN) (G.bernstein_unionF I hg'm hα hpsi' N hL hLN)
    _ = ENNReal.ofReal (2 * I.card * exp (-L)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

/-! ### The run is adapted -/

/-- The run of any parameters is adapted, for a continuous loss, on a setting under a field noise. -/
theorem measurable_runF (p : LGPar d) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (t : ℕ) :
    Measurable[G.F t] (fun ω => Width.LGState.tup (p.run φ σ (G.wseq ω) (G.zseq ω) t)) := by
  induction t with
  | zero =>
    show Measurable[G.F 0] fun _ => Width.LGState.tup p.init
    exact measurable_const
  | succ t ih =>
    have hpair : Measurable[G.F (t + 1)] fun ω =>
        (Width.LGState.tup (p.run φ σ (G.wseq ω) (G.zseq ω) t), (G.W t ω, G.Z t ω)) :=
      (ih.mono (G.F.mono (Nat.le_succ t)) le_rfl).prodMk ((G.measW t).prodMk (G.measZ t))
    have e : (fun ω => Width.LGState.tup (p.run φ σ (G.wseq ω) (G.zseq ω) (t + 1))) =
        stepTup p t φ σ ∘ fun ω => (Width.LGState.tup (p.run φ σ (G.wseq ω) (G.zseq ω) t), (G.W t ω, G.Z t ω)) := by
      funext ω
      exact tup_run_succ p φ σ (G.wseq ω) (G.zseq ω) t
    rw [e]
    exact (measurable_stepTup p t hφ σ).comp hpair

end LGSettingF

/-- The state of the run before round `r` on a setting under a field noise. -/
noncomputable def _root_.BcoDim.Width.stRF (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (G : LGSettingF d Ω) (r : ℕ) (ω : Ω) : LGState d :=
  p.run φ σ (G.wseq ω) (G.zseq ω) r

end BcoDim.Anchor
