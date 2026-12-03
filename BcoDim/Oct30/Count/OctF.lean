/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.RunProb
public import BcoDim.Oct30.Count.RunCost
public import BcoDim.Oct30.Count.FinalIter
public import BcoDim.Oct30.Interfaces.Stage.SmoothPhi
public import BcoDim.Oct30.Interfaces.Stage.BatchUla

@[expose] public section

/-!
# Theorem 6.3 of the paper, at general parameters

The octave `octM`: the `K` stages of the run (`runM`, RunM.lean), then, if the run is alive, the final stage
(`finalM`, FinalStage.lean) from its last iterate `c = rx r`, for `F_c = f̂ + (λ/2)‖· - c‖²` with `λ = G/(100R²)` on
`B(c, ρ)`, `ρ ≥ 55 D`; its output is the pair `(r, x)` of the state of the run and the point returned (a dead run
returns its last iterate, with no play). The hypotheses: the regime (R), the frame (F1) to (F4), the
conclusions of Lemma 5.2 of the paper for `f̂ = smoothed φ s`, a stage as in (H5), a threshold oracle (F5)
with `c_p = 2`, and the directions of the oracle; the parameters of the final stage obey `FinOK` (its regret at most
`0.04 G` at `‖c - w‖² ≤ 1.188 R²`).

With `H = {r | RunEnd r}` (alive at stage `K` with the invariant `NInv`, for `Φ = freeEnergy f̂ ν γ`, `f⋆ = ψ⋆` and the
comparator `v`):

* the bad event: `P(r ∉ H) ≤ K p_st + N_tot δ_L`;
* `octGood_dist`: on `H` the last iterate is within `4.75 D` of `v`;
* the value: `E[1_H (φ(x) - ψ⋆ + (λ/2)‖x - c‖²)] ≤ 0.34 G · P(H)`, the excess of the output in conditional mean on
  `H` and the distance of the output to the last iterate in the same mean;
* at most `N_tot` oracle calls on almost every path;
* the expected bill is at most `K c_g + K c_b m + N_tot c_o + c_fg + c_fb m`, `m = min(1, K p_st +
  N_tot δ_L)`, with explicit `c_g`, `c_b` (per play of a stage, times `stagePlays`), `c_fg`, `c_fb` (the final
  stage on `H` and off it).

The class N3: `OctHypN` asks the stage `StageSpecN` and the oracle `ThresholdOracleN`; `octFN` gives the five items
under each `N ∈ noiseN3`, with `stagePlaysN` plays per stage (`octM_bad_leN`, `octM_callsN`, `octM_valueN`,
`octM_costN`, through `runM_goodN`, `runM_pathBdN`, `runM_costN` and `octM_marginalN`). The hypotheses that do not
read the noise (`OctBase`: the regime, the frame, Lemma 5.2 of the paper) serve both forms.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Oct30.Count

open BcoDim.Oct30

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

attribute [local instance] inhabE

/-! ### The octave machine -/

section Mach

variable {m : ℕ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma measurableSet_alive : MeasurableSet {r : RunSt E m | rdead r = false} :=
  measurable_rdead (measurableSet_singleton false)

variable (P : OctParams) (F : FinPar)

/-- The final stage from the last iterate `rx r` of a run, its output carried with the state of the run. -/
noncomputable def carryFin : Machine E (RunSt E m) (RunSt E m × E) :=
  Machine.bind ((finalM F P).comap rx measurable_rx) (Machine.pure id measurable_id)

/-- A dead run returns its last iterate, with no play. -/
noncomputable def carryPure : Machine E (RunSt E m) (RunSt E m × E) :=
  Machine.pure (fun r => (r, rx r)) (measurable_id.prodMk measurable_rx)

variable (St : Machine E E E) (O : Machine E E (Bool × E)) (hτ : 0 < P.τ0)

/-- The octave: the `K` stages of the run, then the final stage from the last iterate if the run is alive. -/
noncomputable def octM : Machine E (RunSt E (P.K + 2)) (RunSt E (P.K + 2) × E) :=
  Machine.andThen (runM P St O hτ) (condM (carryFin P F) carryPure measurableSet_alive)

end Mach

/-! ### The hypotheses -/

/-- The free energy of the octave, `Φ = freeEnergy f̂ ν γ`. -/
noncomputable abbrev octΦ (P : OctParams) (φ : E → ℝ) : E → ℝ := freeEnergy (smoothed φ P.s) P.ν P.γ

/-- Its gradient `-m/γ`. -/
noncomputable abbrev octGrad (P : OctParams) (φ : E → ℝ) : E → E :=
  fun c => -(1 / P.γ) • gibbsMean (smoothed φ P.s) P.ν P.γ c

/-- The Lipschitz constant of the loss, `(5/2) C_L n^{-1/2}`. -/
noncomputable abbrev octL (P : OctParams) : ℝ := 5 / 2 * P.CL / Real.sqrt P.n

/-- The good event of a run: alive at stage `K` with the invariant `NInv`. -/
def octGood (P : OctParams) (φ : E → ℝ) (ψs : ℝ) (x0 v : E) : Set (RunSt E (P.K + 2)) :=
  {r | RunEnd P (octΦ P φ) ψs x0 v r}

/-- The hypotheses of Theorem 6.3 of the paper under every noise of the class N3: the regime, the frame, the
smoothing bound of Lemma 5.2 of the paper, the stage `StageSpecN`, the oracle `ThresholdOracleN` and the directions. -/
structure OctHypN (P : OctParams) (φ : E → ℝ) (ψs : ℝ) (v x0 w0 : E) (Kout Dir : Set E) (pst δL : ℝ)
    (St : Machine E E E) (O : Machine E E (Bool × E)) : Prop where
  regime : Regime P
  frame : OctFrame P φ ψs v x0 Kout
  smooth : SmoothPhiAt P (smoothed φ P.s) ψs
  stage : StageSpecN P pst φ ψs Kout St
  oracle : ThresholdOracleN P 2 δL φ v Kout Dir O
  dir : ∀ g : E, ⟪x0, g⟫ = 0 → ⟪w0, g⟫ = 0 → g ∈ Dir

/-- The hypotheses of Theorem 6.3 of the paper that do not read the noise: the regime (R), the frame (F1) to (F4)
and Lemma 5.2 of the paper at `f̂`. -/
structure OctBase (P : OctParams) (φ : E → ℝ) (ψs : ℝ) (v x0 : E) (Kout : Set E) : Prop where
  regime : Regime P
  frame : OctFrame P φ ψs v x0 Kout
  smooth : SmoothPhiAt P (smoothed φ P.s) ψs

/-- The parameters of the final stage: `λ = G/(100R²)`, `ρ ≥ 55 D`, `η > 0`, `T ≥ 1`, and the regret at
`‖c - w‖² ≤ 1.188 R²` at most `0.04 G`. -/
structure FinOK (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P : OctParams) (F : FinPar) : Prop where
  lam_eq : F.lam = P.G / (100 * P.R ^ 2)
  ρ_ge : 55 * P.D ≤ F.ρ
  η_pos : 0 < F.η
  T_pos : 1 ≤ F.T
  regret : 1.188 * P.R ^ 2 / (2 * F.η * F.T) + F.η / 2 * finV E P (octL P) ≤ 0.04 * P.G

/-! ### Glue -/

section Glue

variable {P : OctParams} {φ : E → ℝ} {ψs : ℝ} {v x0 w0 : E} {Kout Dir : Set E} {pst δL : ℝ}
  {St : Machine E E E} {O : Machine E E (Bool × E)}

omit [BorelSpace E] in
/-- The part of `OctHypN` that does not read the noise. -/
lemma OctHypN.base (H : OctHypN P φ ψs v x0 w0 Kout Dir pst δL St O) : OctBase P φ ψs v x0 Kout :=
  ⟨H.regime, H.frame, H.smooth⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A function with the two first-order inequalities is continuous. -/
lemma FirstOrder.continuous {Φ : E → ℝ} {g : E → E} {L : ℝ} (h : FirstOrder Φ g L) : Continuous Φ := by
  rw [continuous_iff_continuousAt]
  intro x
  have h1 : Tendsto (fun y => Φ x + ⟪g x, y - x⟫) (𝓝 x) (𝓝 (Φ x)) := by
    have hc : Continuous fun y => Φ x + ⟪g x, y - x⟫ := by fun_prop
    simpa using hc.tendsto x
  have h2 : Tendsto (fun y => Φ x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2) (𝓝 x) (𝓝 (Φ x)) := by
    have hc : Continuous fun y => Φ x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by fun_prop
    simpa using hc.tendsto x
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun y => h.convex x y) (fun y => h.descent x y)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A family that vanishes from the index `k` on spans at most `k` dimensions. -/
lemma finrank_fspan_le_of_zero {m k : ℕ} {e : Fin m → E} (hs : ∀ i : Fin m, k ≤ (i : ℕ) → e i = 0) :
    Module.finrank ℝ (fspan e) ≤ k := by
  classical
  set s : Finset (Fin m) := Finset.univ.filter fun i : Fin m => (i : ℕ) < k
  set t : Finset E := s.image e
  have hle : fspan e ≤ Submodule.span ℝ (t : Set E) := by
    rw [fspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : (i : ℕ) < k
    · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem e (by simp [s, hi])))
    · rw [hs i (not_lt.mp hi)]
      exact zero_mem _
  have h1 := Submodule.finrank_mono hle
  have h2 : Module.finrank ℝ (Submodule.span ℝ (t : Set E)) ≤ t.card := finrank_span_finset_le_card t
  have h3 : s.card ≤ k := by
    have hsub : s.map Fin.valEmbedding ⊆ Finset.range k := by
      intro a ha
      simp only [Finset.mem_map, s, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      exact Finset.mem_range.2 hi
    have := Finset.card_le_card hsub
    rwa [Finset.card_map, Finset.card_range] at this
  have h4 : t.card ≤ s.card := Finset.card_image_le
  omega

omit [BorelSpace E] in
/-- The path hypotheses of Theorem 6.2 of the paper from those of the octave. -/
lemma OctBase.pathHyp (H : OctBase P φ ψs v x0 Kout) :
    PathHyp (octΦ P φ) (octGrad P φ) ψs P.γa P.G P.D P.R 0.001 0.0085 P.K x0 v := by
  have hG := H.regime.pos_G
  have hRp := H.regime.pos_R
  have hRD := H.regime.R_le_D
  have hD : 0 < P.D := hRp.trans_le hRD
  have hγ : P.γ = P.R ^ 2 / P.G := rfl
  have hγa : P.γa = P.γ / 2 := rfl
  have hK1 : 8 * √2 * P.D / P.R ≤ P.K := Nat.le_ceil _
  have hK2 : (P.K : ℝ) < 8 * √2 * P.D / P.R + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨?_, H.smooth.lower, hG, hRp, hRD, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, H.frame.comp_norm,
    H.frame.start_dist, ?_, ?_⟩
  · have e : 1 / (2 * P.γa) = 1 / P.γ := by rw [hγa]; ring
    rw [e]
    exact H.smooth.firstOrder
  · rw [hγa, hγ]; ring
  · rw [div_le_iff₀ hRp] at hK1
    linarith
  · have h := mul_lt_mul_of_pos_right hK2 hRp
    rw [add_mul, div_mul_cancel₀ _ hRp.ne', one_mul] at h
    linarith
  · have h1 := H.smooth.le_add x0
    have h2 := H.frame.start_val
    linarith
  · have h1 := H.smooth.le_add v
    have h2 := H.frame.comp_val
    linarith

lemma OctBase.measurable_φ (H : OctBase P φ ψs v x0 Kout) : Measurable φ :=
  (Stage.continuous_of_lip H.frame.lip).measurable

lemma OctBase.measurable_Φ (H : OctBase P φ ψs v x0 Kout) : Measurable (octΦ P φ) :=
  (FirstOrder.continuous H.smooth.firstOrder).measurable

omit [FiniteDimensional ℝ E] in
/-- (F5) on every path, under any noise sequence: the answers that break the path bound form a null set of the
output law. -/
lemma ThresholdOracleN.olawN_bad (hO : ThresholdOracleN P 2 δL φ v Kout Dir O) (hφ : Measurable φ)
    (Nz : NoiseSeq) (g : E) :
    O.olawN Nz φ g {o | ¬ (o.1 = true → ‖o.2‖ ≤ 2 * P.D ∧ P.τ1 - P.τ0 / 8 < ⟪g, o.2⟫)} = 0 := by
  have h1 : MeasurableSet {o : Bool × E | o.1 = true} := measurable_fst (measurableSet_singleton true)
  have hin : Measurable fun o : Bool × E => ⟪g, o.2⟫ :=
    (continuous_const.inner continuous_snd : Continuous fun o : Bool × E => ⟪g, o.2⟫).measurable
  have h2 : MeasurableSet {o : Bool × E | ‖o.2‖ ≤ 2 * P.D ∧ P.τ1 - P.τ0 / 8 < ⟪g, o.2⟫} :=
    (measurableSet_le measurable_snd.norm measurable_const).inter (measurableSet_lt measurable_const hin)
  have e : {o : Bool × E | ¬ (o.1 = true → ‖o.2‖ ≤ 2 * P.D ∧ P.τ1 - P.τ0 / 8 < ⟪g, o.2⟫)} =
      {o | o.1 = true} ∩ {o | ‖o.2‖ ≤ 2 * P.D ∧ P.τ1 - P.τ0 / 8 < ⟪g, o.2⟫}ᶜ := by
    ext o
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_imp]
  have hA : MeasurableSet {o : Bool × E | ¬ (o.1 = true → ‖o.2‖ ≤ 2 * P.D ∧ P.τ1 - P.τ0 / 8 < ⟪g, o.2⟫)} := by
    rw [e]; exact h1.inter h2.compl
  unfold Machine.olawN
  rw [Measure.map_apply (Machine.measurable_out_final hφ g) hA]
  have hpre : (fun p : O.Ω × (ℕ → ℝ) => O.out (O.final φ (O.init g p.1) p.2)) ⁻¹'
      {o | ¬ (o.1 = true → ‖o.2‖ ≤ 2 * P.D ∧ P.τ1 - P.τ0 / 8 < ⟪g, o.2⟫)} = ∅ := by
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact hO.bound g p.1 p.2
  rw [hpre, measure_empty]

variable {m : ℕ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The centre of a stage at a good state: `Φ(y) - f⋆ ≤ 2.142 G`. -/
lemma rgood_center_le {Φ : E → ℝ} {grad : E → E} {fs : ℝ} {u : E}
    (hp : PathHyp Φ grad fs P.γa P.G P.D P.R 0.001 0.0085 P.K x0 u) {r : RunSt E m}
    (h : RGood P Φ fs x0 u w0 r) : Φ (center P r) - fs ≤ 2.142 * P.G :=
  hp.center_le (center_sub_x hp.pos_γa h.mom) (abs_wβ_le hp.pos_γa _) (hp.energy_le h.k_le h.ninv)

omit [BorelSpace E] in
/-- The stage bound under every noise of N3. -/
lemma OctHypN.stage_olawN (H : OctHypN P φ ψs v x0 w0 Kout Dir pst δL St O) {Nz : NoiseSeq} (hNz : Nz ∈ noiseN3)
    {r : RunSt E m} (h : RGood P (octΦ P φ) ψs x0 v w0 r) (hk : rk r < P.K) :
    St.olawN Nz φ (center P r) {xb | ¬ SGood P (octGrad P φ) Kout (center P r) (fspan (re r)) xb} ≤
      ENNReal.ofReal pst := by
  have hdim : Module.finrank ℝ (fspan (re r)) ≤ P.K + 1 :=
    finrank_fspan_le_of_zero fun i hi => h.slots i (by omega)
  have hval : octΦ P φ (center P r) - ψs ≤ 4 * P.G := by
    have := rgood_center_le H.base.pathHyp h
    linarith [H.regime.pos_G]
  have hset : {xb | ¬ SGood P (octGrad P φ) Kout (center P r) (fspan (re r)) xb} =
      {xb | ¬ StageGood P 0.0085 0.001 Kout (gibbsMean (smoothed φ P.s) P.ν P.γ (center P r)) (fspan (re r)) xb} := by
    ext xb
    have e : -(P.γ⁻¹ • xb) - octGrad P φ (center P r) =
        P.γ⁻¹ • (gibbsMean (smoothed φ P.s) P.ν P.γ (center P r) - xb) := by
      simp only [octGrad, one_div, smul_sub, neg_smul, sub_neg_eq_add]
      abel
    simp only [Set.mem_ofPred_eq, SGood, StageGood, e]
  rw [hset]
  exact H.stage.good Nz hNz _ _ hdim hval

omit [BorelSpace E] in
/-- The bill of a stage on the good event under every noise of N3, with `stagePlaysN` plays. -/
lemma OctHypN.stage_cost_goodN (H : OctHypN P φ ψs v x0 w0 Kout Dir pst δL St O) {Nz : NoiseSeq}
    (hNz : Nz ∈ noiseN3) {r : RunSt E m} (h : RGood P (octΦ P φ) ψs x0 v w0 r) :
    St.ecostN Nz φ (octBill φ ψs) (center P r) ≤ (stagePlaysN P : ℝ≥0∞) * ENNReal.ofReal (5 * P.G) := by
  set y := center P r
  set my := gibbsMean (smoothed φ P.s) P.ν P.γ y
  refine (H.stage.cost Nz hNz y my).trans ?_
  gcongr
  have hG := H.regime.pos_G
  have hRp := H.regime.pos_R
  have hC := H.regime.C0_ge.2
  have hγpos : 0 < P.γ := div_pos (pow_pos hRp 2) hG
  have h1 := H.smooth.mean_le y
  have h2 := H.smooth.mean_sq y
  have h3 := rgood_center_le H.base.pathHyp h
  have e1 : (P.R ^ 2 / (2 * P.C0) + 4 * P.γ * (octΦ P φ y - ψs)) / P.γ =
      P.G / (2 * P.C0) + 4 * (octΦ P φ y - ψs) := by
    have : P.γ = P.R ^ 2 / P.G := rfl
    rw [this]; field_simp
  have k1 : ‖my‖ ^ 2 / P.γ ≤ P.G / (2 * P.C0) + 4 * (octΦ P φ y - ψs) := by
    rw [← e1]; exact div_le_div_of_nonneg_right h2 hγpos.le
  have k2 : P.G / (2 * P.C0) ≤ P.G / 50 := div_le_div_of_nonneg_left hG.le (by norm_num) (by linarith)
  have k3 : P.G / (3 * P.C0) ≤ P.G / 75 := div_le_div_of_nonneg_left hG.le (by norm_num) (by linarith)
  have e2 : 3 / 10 * ‖my‖ ^ 2 / P.γ = 3 / 10 * (‖my‖ ^ 2 / P.γ) := by ring
  rw [e2]
  linarith

omit [BorelSpace E] in
/-- The bill of a stage far from the comparator under every noise of N3, with `stagePlaysN` plays. -/
lemma OctHypN.stage_cost_farN (H : OctHypN P φ ψs v x0 w0 Kout Dir pst δL St O) {Nz : NoiseSeq}
    (hNz : Nz ∈ noiseN3) {y : E} (hy : ‖v - y‖ ≤ 55 * P.D) :
    St.ecostN Nz φ (octBill φ ψs) y ≤
      (stagePlaysN P : ℝ≥0∞) * ENNReal.ofReal (P.G * (1 + 908 * (P.D / P.R) ^ 2)) := by
  refine (H.stage.cost Nz hNz y (v - y)).trans ?_
  gcongr
  have hG := H.regime.pos_G
  have hRp := H.regime.pos_R
  have hC := H.regime.C0_ge.2
  have hγpos : 0 < P.γ := div_pos (pow_pos hRp 2) hG
  have e : y + (v - y) = v := by abel
  rw [e]
  have h1 := H.frame.comp_val
  have h2 : ‖v - y‖ ^ 2 ≤ (55 * P.D) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have e3 : 3025 * P.G * (P.D / P.R) ^ 2 * P.γ = 3025 * P.D ^ 2 := by
    have : P.γ = P.R ^ 2 / P.G := rfl
    rw [this]; field_simp
  have k1 : ‖v - y‖ ^ 2 / P.γ ≤ 3025 * P.G * (P.D / P.R) ^ 2 := by
    rw [div_le_iff₀ hγpos, e3]; nlinarith [h2]
  have k3 : P.G / (3 * P.C0) ≤ P.G / 75 := div_le_div_of_nonneg_left hG.le (by norm_num) (by linarith)
  have e2 : 3 / 10 * ‖v - y‖ ^ 2 / P.γ = 3 / 10 * (‖v - y‖ ^ 2 / P.γ) := by ring
  rw [e2]
  have hr : 0 ≤ P.G * (P.D / P.R) ^ 2 := by positivity
  nlinarith

end Glue

/-! ### The run on almost every path -/

section Paths

variable {P : OctParams} {Φ : E → ℝ} {grad : E → E} {fs : ℝ} {x0 u w0 : E} {Kout : Set E} {pst δL : ℝ≥0∞}
  {ℓ : E → ℝ} {m : ℕ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma pathBd_iff (x0 : E) (r : RunSt E m) :
    (rk r ≤ P.K ∧ rcalls r ≤ P.Ntot ∧ (rdead r = false → ‖rx r - x0‖ ≤ rk r * (3 * √2 * P.R))) ↔
      (rk r ≤ P.K ∧ rcalls r ≤ P.Ntot ∧ (rdead r = true ∨ ‖rx r - x0‖ ≤ rk r * (3 * √2 * P.R))) := by
  by_cases hd : rdead r = true
  · simp [hd]
  · simp only [Bool.not_eq_true] at hd
    simp [hd]

lemma measurableSet_pathBd (x0 : E) :
    MeasurableSet {r : RunSt E m | rk r ≤ P.K ∧ rcalls r ≤ P.Ntot ∧
      (rdead r = false → ‖rx r - x0‖ ≤ rk r * (3 * √2 * P.R))} := by
  have h1 : MeasurableSet {r : RunSt E m | rk r ≤ P.K} := measurable_rk measurableSet_Iic
  have h2 : MeasurableSet {r : RunSt E m | rcalls r ≤ P.Ntot} := measurable_rcalls measurableSet_Iic
  have h3 : MeasurableSet {r : RunSt E m | rdead r = true} := measurable_rdead (measurableSet_singleton true)
  have h4 : MeasurableSet {r : RunSt E m | ‖rx r - x0‖ ≤ rk r * (3 * √2 * P.R)} :=
    measurableSet_le (measurable_rx.sub_const x0).norm ((measurable_from_nat.comp measurable_rk).mul_const _)
  have e : {r : RunSt E m | rk r ≤ P.K ∧ rcalls r ≤ P.Ntot ∧
      (rdead r = false → ‖rx r - x0‖ ≤ rk r * (3 * √2 * P.R))} =
      {r | rk r ≤ P.K} ∩ ({r | rcalls r ≤ P.Ntot} ∩
        ({r | rdead r = true} ∪ {r | ‖rx r - x0‖ ≤ rk r * (3 * √2 * P.R)})) := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union]
    exact pathBd_iff x0 r
  rw [e]
  exact h1.inter (h2.inter (h3.union h4))

/-- The path bound of the run under every noise of N3, the hypotheses on the stage and the oracle asked for every
`N ∈ noiseN3`. -/
theorem runM_pathBdN (hp : PathHyp Φ grad fs P.γa P.G P.D P.R 0.001 0.0085 P.K x0 u) (hℓ : Measurable ℓ)
    (St : Machine E E E) (O : Machine E E (Bool × E)) (hτ : 0 < P.τ0) {Dir : Set E} (hu : u ∈ Kout)
    (hSt : ∀ Nz ∈ noiseN3, ∀ r : RunSt E (P.K + 2), RGood P Φ fs x0 u w0 r → rk r < P.K →
      St.olawN Nz ℓ (center P r) {xb | ¬ SGood P grad Kout (center P r) (fspan (re r)) xb} ≤ pst)
    (hO : ∀ Nz ∈ noiseN3, ∀ g ∈ Dir, O.olawN Nz ℓ g {o | ¬ OracleGood P u Kout g o} ≤ δL)
    (hOb : ∀ Nz ∈ noiseN3, ∀ g,
      O.olawN Nz ℓ g {o | ¬ (o.1 = true → ‖o.2‖ ≤ 2 * P.D ∧ P.τ1 - P.τ0 / 8 < ⟪g, o.2⟫)} = 0)
    (hDir : ∀ g : E, ⟪x0, g⟫ = 0 → ⟪w0, g⟫ = 0 → g ∈ Dir) {Nz : NoiseSeq} (hNz : Nz ∈ noiseN3) :
    ∀ᵐ r ∂((runM P St O hτ).olawN Nz ℓ (initRun w0 x0)), rk r ≤ P.K ∧ rcalls r ≤ P.Ntot ∧
      (rdead r = false → ‖rx r - x0‖ ≤ rk r * (3 * √2 * P.R)) := by
  have hb : Measurable fun _ : E => (0 : ℝ≥0∞) := measurable_const
  have hpot := PotLeN.iterM_idx hℓ hb
    (Ψ := fun t => runCostPot (m := P.K + 2) P Φ fs x0 u w0 pst δL 0 0 0 t)
    (fun t => runCostPot_stageN (grad := grad) (Kout := Kout) hp hℓ hb O hτ le_rfl (Nat.le_succ _) hu St hSt hO
      hOb hDir (fun _ _ _ _ _ => (rp_ecostN_zero _ _ _).le) (fun _ _ _ _ => (rp_ecostN_zero _ _ _).le)
      (fun _ _ _ => (rp_ecostN_zero _ _ _).le) ENNReal.zero_ne_top t) P.K Nz hNz (initRun w0 x0)
  have hinit : runCostPot P Φ fs x0 u w0 pst δL 0 0 0 P.K (initRun (m := P.K + 2) w0 x0) = 0 := by
    rw [runCostPot_of (pathOK_init hp.pos_R w0)]
    simp
  rw [hinit, rp_ecostN_zero, zero_add] at hpot
  set Q := {r : RunSt E (P.K + 2) | rk r ≤ P.K ∧ rcalls r ≤ P.Ntot ∧
      (rdead r = false → ‖rx r - x0‖ ≤ rk r * (3 * √2 * P.R))} with hQdef
  have hQ : MeasurableSet Q := measurableSet_pathBd x0
  have hle : ∀ r, Qᶜ.indicator (fun _ => (⊤ : ℝ≥0∞)) r ≤ runCostPot P Φ fs x0 u w0 pst δL 0 0 0 0 r := by
    intro r
    by_cases hr : r ∈ Qᶜ
    · have hn : ¬ PathOK P x0 r := fun hP => hr ⟨hP.1, hP.2.1, fun hd => (hP.2.2 hd).2.1⟩
      rw [Set.indicator_of_mem hr, runCostPot_of_not hn]
    · rw [Set.indicator_of_notMem hr]
      exact zero_le
  have h0 := (lintegral_mono hle).trans hpot
  rw [lintegral_indicator_const hQ.compl, nonpos_iff_eq_zero, mul_eq_zero] at h0
  rw [ae_iff]
  rcases h0 with h | h
  · exact absurd h ENNReal.top_ne_zero
  · exact h

end Paths

/-! ### The laws of the octave -/

section OctLaw

variable {P : OctParams} {F : FinPar} {St : Machine E E E} {O : Machine E E (Bool × E)} {φ : E → ℝ} {m : ℕ}

lemma carryFin_olawN_fst (hφ : Measurable φ) (Nz : NoiseSeq) (r : RunSt E m) {B : Set (RunSt E m)}
    (hB : MeasurableSet B) : (carryFin (m := m) P F).olawN Nz φ r {o | o.1 ∈ B} = B.indicator 1 r := by
  have hB' : MeasurableSet {o : RunSt E m × E | o.1 ∈ B} := measurable_fst hB
  have h : ∀ N' : NoiseSeq, ∀ x : E,
      (Machine.pure (X := E) (id : RunSt E m × E → RunSt E m × E) measurable_id).olawN N' φ (r, x)
        {o | o.1 ∈ B} = B.indicator 1 r := fun N' x => by
    rw [Machine.olawN_pure, Measure.dirac_apply' _ hB']
    by_cases hr : r ∈ B <;> simp [Set.indicator, hr]
  have hc : Measurable fun _ : E => B.indicator (1 : RunSt E m → ℝ≥0∞) r := measurable_const
  have hconst : ∫⁻ _ : E, B.indicator (1 : RunSt E m → ℝ≥0∞) r
      ∂(((finalM F P).comap rx measurable_rx).olawN Nz φ r) = B.indicator 1 r := by
    rw [lintegral_const, measure_univ, mul_one]
  rw [carryFin]
  refine le_antisymm ?_ ?_
  · have := Machine.olawN_bind_apply_le ((finalM F P).comap rx measurable_rx)
      (Machine.pure (X := E) (id : RunSt E m × E → RunSt E m × E) measurable_id) shiftClosed_univ hφ r hB' hc
      (fun N' _ x => (h N' x).le) (Set.mem_univ Nz)
    rwa [hconst] at this
  · have := Machine.olawN_bind_apply_ge ((finalM F P).comap rx measurable_rx)
      (Machine.pure (X := E) (id : RunSt E m × E → RunSt E m × E) measurable_id) shiftClosed_univ hφ r hB' hc
      (fun N' _ x => (h N' x).ge) (Set.mem_univ Nz)
    rwa [hconst] at this

/-- The first component of the octave's output has the law of the run's end state, under any noise sequence. -/
lemma octM_marginalN (hτ : 0 < P.τ0) (hφ : Measurable φ) (Nz : NoiseSeq) (i : RunSt E (P.K + 2))
    {B : Set (RunSt E (P.K + 2))} (hB : MeasurableSet B) :
    (octM P F St O hτ).olawN Nz φ i {o | o.1 ∈ B} = (runM P St O hτ).olawN Nz φ i B := by
  have hB' : MeasurableSet {o : RunSt E (P.K + 2) × E | o.1 ∈ B} := measurable_fst hB
  have h : ∀ N' : NoiseSeq, ∀ r : RunSt E (P.K + 2),
      (condM (carryFin P F) carryPure measurableSet_alive).olawN N' φ r {o | o.1 ∈ B} = B.indicator 1 r := by
    intro N' r
    by_cases hr : r ∈ {r : RunSt E (P.K + 2) | rdead r = false}
    · rw [olawN_condM_of_mem _ _ _ hφ N' hr, carryFin_olawN_fst hφ N' r hB]
    · rw [olawN_condM_of_not_mem _ _ _ hφ N' hr, carryPure, Machine.olawN_pure, Measure.dirac_apply' _ hB']
      by_cases h : r ∈ B <;> simp [Set.indicator, h]
  have hg : Measurable (B.indicator (1 : RunSt E (P.K + 2) → ℝ≥0∞)) := measurable_one.indicator hB
  rw [octM, ← lintegral_indicator_one hB]
  refine le_antisymm ?_ ?_
  · exact Machine.olawN_andThen_apply_le _ _ shiftClosed_univ hφ i hB' hg (fun N' _ r => (h N' r).le)
      (Set.mem_univ Nz)
  · exact Machine.olawN_andThen_apply_ge _ _ shiftClosed_univ hφ i hB' hg (fun N' _ r => (h N' r).ge)
      (Set.mem_univ Nz)

end OctLaw

/-! ### Theorem 6.3 of the paper -/

section OctF

variable {P : OctParams} {φ : E → ℝ} {ψs : ℝ} {v x0 w0 : E} {Kout Dir : Set E} {pst δL : ℝ}
  {St : Machine E E E} {O : Machine E E (Bool × E)} {F : FinPar}

omit [BorelSpace E] in
/-- The hypotheses of the final stage, from those of the octave. -/
lemma OctBase.finHyp (H : OctBase P φ ψs v x0 Kout) (hF : FinOK E P F) :
    FinHyp P F φ ψs (octL P) where
  lip := H.frame.lip
  L_pos := by
    have := H.regime.CL_pos
    have : (0 : ℝ) < P.n := by exact_mod_cast H.regime.pos_n
    unfold octL
    positivity
  convex := H.frame.convex
  lower := H.frame.lower
  s_pos := H.regime.pos_s
  dim := by rw [H.frame.dim]; exact H.regime.pos_n
  η_pos := hF.η_pos
  lam_nonneg := by
    rw [hF.lam_eq]
    have := H.regime.pos_G
    positivity
  ρ_pos := by
    have := H.regime.pos_R.trans_le H.regime.R_le_D
    linarith [hF.ρ_ge]

omit [BorelSpace E] in
/-- On the good event the Gibbs mean at the last iterate is small: `‖m(c)‖² ≤ 1.188 R²`
(item 4 of Lemma 5.2 of the paper with `Φ(c) - f⋆ ≤ 0.2919 G` and `C₀ ≥ 25`). -/
lemma OctBase.mean_sq_good (H : OctBase P φ ψs v x0 Kout) {r : RunSt E (P.K + 2)}
    (hr : r ∈ octGood P φ ψs x0 v) :
    octΦ P φ (rx r) - ψs ≤ 0.2919 * P.G ∧
      ‖gibbsMean (smoothed φ P.s) P.ν P.γ (rx r)‖ ^ 2 ≤ 1.188 * P.R ^ 2 := by
  have hG := H.regime.pos_G
  have hRp := H.regime.pos_R
  have hC := H.regime.C0_ge.2
  have hΦc : octΦ P φ (rx r) - ψs ≤ 0.2919 * P.G := H.pathHyp.output_le hr.2.2
  have hγ : P.γ * P.G = P.R ^ 2 := by
    have : P.γ = P.R ^ 2 / P.G := rfl
    rw [this]; field_simp
  have hγpos : 0 < P.γ := div_pos (pow_pos hRp 2) hG
  refine ⟨hΦc, ?_⟩
  have h1 : ‖gibbsMean (smoothed φ P.s) P.ν P.γ (rx r)‖ ^ 2 ≤
      P.R ^ 2 / (2 * P.C0) + 4 * P.γ * (octΦ P φ (rx r) - ψs) := H.smooth.mean_sq (rx r)
  have h2 : P.R ^ 2 / (2 * P.C0) ≤ P.R ^ 2 / 50 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have h3 : 4 * P.γ * (octΦ P φ (rx r) - ψs) ≤ 4 * P.γ * (0.2919 * P.G) :=
    mul_le_mul_of_nonneg_left hΦc (by positivity)
  have h4 : 4 * P.γ * (0.2919 * P.G) = 1.1676 * P.R ^ 2 := by rw [← hγ]; ring
  have h5 : P.R ^ 2 / 50 = 0.02 * P.R ^ 2 := by ring
  have h6 : 0 ≤ P.R ^ 2 := by positivity
  linarith

/-- The value of the final stage on the good event under any noise of N3: `E[φ(x) - ψ⋆ + (λ/2)‖x - c‖²] ≤ 0.34 G`,
from `finalM_valueN` at `w = c + m(c)`. -/
lemma OctBase.final_valueN (H : OctBase P φ ψs v x0 Kout) (hF : FinOK E P F) {Nz : NoiseSeq} (hNz : Nz ∈ noiseN3)
    {r : RunSt E (P.K + 2)} (hr : r ∈ octGood P φ ψs x0 v) :
    ∫⁻ x, ENNReal.ofReal (φ x - ψs + F.lam / 2 * ‖x - rx r‖ ^ 2) ∂((finalM F P).olawN Nz φ (rx r)) ≤
      ENNReal.ofReal (0.34 * P.G) := by
  have hG := H.regime.pos_G
  have hRp := H.regime.pos_R
  have hRD := H.regime.R_le_D
  have hfin := H.finHyp hF
  obtain ⟨hΦc, hm2⟩ := H.mean_sq_good hr
  set c := rx r
  set mc := gibbsMean (smoothed φ P.s) P.ν P.γ c
  have hmR : ‖mc‖ ≤ 2 * P.R := by nlinarith [norm_nonneg mc]
  have hw : ‖(c + mc) - c‖ ≤ F.ρ := by
    rw [add_sub_cancel_left]
    linarith [hF.ρ_ge]
  have hv := finalM_valueN hfin hF.T_pos hw hNz
  refine le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_) (hv.trans (ENNReal.ofReal_le_ofReal ?_))
  · have := hfin.self_le_smoothed x
    unfold Fobj
    linarith
  · have e1 : Fobj P φ F.lam c (c + mc) = smoothed φ P.s (c + mc) + F.lam / 2 * ‖mc‖ ^ 2 := by
      unfold Fobj; rw [add_sub_cancel_left]
    have e2 : ‖c - (c + mc)‖ = ‖mc‖ := by rw [sub_add_cancel_left, norm_neg]
    rw [e1, e2]
    have h1 := H.smooth.mean_le c
    have h2 : F.lam / 2 * ‖mc‖ ^ 2 ≤ 0.00594 * P.G := by
      rw [hF.lam_eq]
      have e : P.G / (100 * P.R ^ 2) / 2 * ‖mc‖ ^ 2 = P.G * ‖mc‖ ^ 2 / (200 * P.R ^ 2) := by ring
      rw [e, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hm2 hG.le]
    have h3 : ‖mc‖ ^ 2 / (2 * F.η * F.T) ≤ 1.188 * P.R ^ 2 / (2 * F.η * F.T) :=
      div_le_div_of_nonneg_right hm2 (by have := hF.η_pos; positivity)
    have h4 := hF.regret
    linarith

/-- The bill of the final stage on the good event (at `w = c + m(c)`). -/
lemma OctBase.final_cost_goodN (H : OctBase P φ ψs v x0 Kout) (hF : FinOK E P F) {Nz : NoiseSeq}
    (hNz : Nz ∈ noiseN3) {r : RunSt E (P.K + 2)} (hr : r ∈ octGood P φ ψs x0 v) :
    (finalM F P).ecostN Nz φ (octBill φ ψs) (rx r) ≤
      ENNReal.ofReal (1.188 * P.R ^ 2 / F.η + F.T * (0.6 * P.G + F.η * finV E P (octL P))) := by
  have hG := H.regime.pos_G
  have hRp := H.regime.pos_R
  have hRD := H.regime.R_le_D
  have hη := hF.η_pos
  have hfin := H.finHyp hF
  obtain ⟨hΦc, hm2⟩ := H.mean_sq_good hr
  set c := rx r
  set mc := gibbsMean (smoothed φ P.s) P.ν P.γ c
  have hmR : ‖mc‖ ≤ 2 * P.R := by nlinarith [norm_nonneg mc]
  have hw : ‖(c + mc) - c‖ ≤ F.ρ := by
    rw [add_sub_cancel_left]
    linarith [hF.ρ_ge]
  refine (finalM_costN hfin hw hNz).trans (ENNReal.ofReal_le_ofReal ?_)
  have e1 : Fobj P φ F.lam c (c + mc) = smoothed φ P.s (c + mc) + F.lam / 2 * ‖mc‖ ^ 2 := by
    unfold Fobj; rw [add_sub_cancel_left]
  have e2 : ‖c - (c + mc)‖ = ‖mc‖ := by rw [sub_add_cancel_left, norm_neg]
  rw [e1, e2]
  have h1 := H.smooth.mean_le c
  have h2 : F.lam / 2 * ‖mc‖ ^ 2 ≤ 0.00594 * P.G := by
    rw [hF.lam_eq]
    have e : P.G / (100 * P.R ^ 2) / 2 * ‖mc‖ ^ 2 = P.G * ‖mc‖ ^ 2 / (200 * P.R ^ 2) := by ring
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hm2 hG.le]
  have k1 : ‖mc‖ ^ 2 / F.η ≤ 1.188 * P.R ^ 2 / F.η := div_le_div_of_nonneg_right hm2 hη.le
  have k2 : (F.T : ℝ) * (2 * (smoothed φ P.s (c + mc) + F.lam / 2 * ‖mc‖ ^ 2 - ψs) + F.η * finV E P (octL P)) ≤
      F.T * (0.6 * P.G + F.η * finV E P (octL P)) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  linarith

/-- The bill of the final stage from a centre within `55 D` of the comparator (at `w = v`). -/
lemma OctBase.final_cost_farN (H : OctBase P φ ψs v x0 Kout) (hF : FinOK E P F) {Nz : NoiseSeq}
    (hNz : Nz ∈ noiseN3) {c : E} (hc : ‖v - c‖ ≤ 55 * P.D) :
    (finalM F P).ecostN Nz φ (octBill φ ψs) c ≤
      ENNReal.ofReal (3025 * P.D ^ 2 / F.η +
        F.T * (P.G * (0.05 + 30.25 * (P.D / P.R) ^ 2) + F.η * finV E P (octL P))) := by
  have hG := H.regime.pos_G
  have hRp := H.regime.pos_R
  have hη := hF.η_pos
  have hfin := H.finHyp hF
  have hw : ‖v - c‖ ≤ F.ρ := hc.trans hF.ρ_ge
  refine (finalM_costN hfin hw hNz).trans (ENNReal.ofReal_le_ofReal ?_)
  have h2 : ‖v - c‖ ^ 2 ≤ 3025 * P.D ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hc 2
    nlinarith
  have e2 : ‖c - v‖ = ‖v - c‖ := norm_sub_rev _ _
  rw [e2]
  have h1 := H.frame.comp_val
  have h3 : F.lam / 2 * ‖v - c‖ ^ 2 ≤ 15.125 * (P.G * (P.D / P.R) ^ 2) := by
    rw [hF.lam_eq, div_pow,
      show P.G / (100 * P.R ^ 2) / 2 * ‖v - c‖ ^ 2 = P.G * ‖v - c‖ ^ 2 / (200 * P.R ^ 2) by ring,
      show 15.125 * (P.G * (P.D ^ 2 / P.R ^ 2)) = P.G * (3025 * P.D ^ 2) / (200 * P.R ^ 2) by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hG.le) (by positivity)
  have k1 : ‖v - c‖ ^ 2 / F.η ≤ 3025 * P.D ^ 2 / F.η := div_le_div_of_nonneg_right h2 hη.le
  have k2 : (F.T : ℝ) * (2 * (Fobj P φ F.lam c v - ψs) + F.η * finV E P (octL P)) ≤
      F.T * (P.G * (0.05 + 30.25 * (P.D / P.R) ^ 2) + F.η * finV E P (octL P)) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    unfold Fobj
    nlinarith
  linarith

omit [BorelSpace E] in
/-- A live run within the path bounds ends within `55 D` of the comparator: `(1 + √2) D + 3√2 K R ≤ (49 + 4√2) D`. -/
lemma OctBase.dist_last_le (H : OctBase P φ ψs v x0 Kout) {m : ℕ} {r : RunSt E m}
    (hk : rk r ≤ P.K) (hx : ‖rx r - x0‖ ≤ rk r * (3 * √2 * P.R)) : ‖v - rx r‖ ≤ 55 * P.D := by
  have hp := H.pathHyp
  have hRp := H.regime.pos_R
  have hD := hp.pos_D
  have h1 : ‖v - x0‖ ≤ (1 + √2) * P.D := by rw [norm_sub_rev]; exact H.frame.start_dist
  have hk' : (rk r : ℝ) ≤ P.K := by exact_mod_cast hk
  have h2 : ‖rx r - x0‖ ≤ P.K * (3 * √2 * P.R) := hx.trans (mul_le_mul_of_nonneg_right hk' (by positivity))
  have h3 := hp.K_le
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2 := sqrt_two_le
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 3 * √2)
  have h5 : √2 * √2 * P.D = 2 * P.D := by rw [hs]
  have h6 := mul_le_mul_of_nonneg_right hs2 hD.le
  have h7 : ‖v - rx r‖ ≤ ‖v - x0‖ + ‖rx r - x0‖ :=
    (norm_sub_le_norm_sub_add_norm_sub v x0 (rx r)).trans_eq (by rw [norm_sub_rev x0])
  nlinarith

omit [BorelSpace E] in
/-- Theorem 6.3 of the paper, the last iterate on the good event: within `4.75 D` of the comparator. -/
lemma octGood_dist {P : OctParams} {φ : E → ℝ} {ψs : ℝ} {x0 v : E} {r : RunSt E (P.K + 2)}
    (hr : r ∈ octGood P φ ψs x0 v) : ‖rx r - v‖ ≤ 4.75 * P.D :=
  hr.2.2.2.2.1

/-! ### Theorem 6.3 of the paper under every noise of the class N3 -/

/-- Theorem 6.3 of the paper under N3, the good event: `P(r ∉ H) ≤ K p_st + N_tot δ_L`. -/
theorem OctHypN.octM_bad_leN (H : OctHypN P φ ψs v x0 w0 Kout Dir pst δL St O) (hτ : 0 < P.τ0)
    {Nz : NoiseSeq} (hNz : Nz ∈ noiseN3) :
    (octM P F St O hτ).olawN Nz φ (initRun w0 x0) {o | o.1 ∉ octGood P φ ψs x0 v} ≤
      P.K * ENNReal.ofReal pst + P.Ntot * ENNReal.ofReal δL := by
  have hφ := H.base.measurable_φ
  have hgood : MeasurableSet (octGood P φ ψs x0 v) := measurableSet_runEnd H.base.measurable_Φ
  have e : {o : RunSt E (P.K + 2) × E | o.1 ∉ octGood P φ ψs x0 v} = {o | o.1 ∈ (octGood P φ ψs x0 v)ᶜ} := rfl
  rw [e, octM_marginalN hτ hφ _ _ hgood.compl]
  exact runM_goodN H.base.pathHyp H.base.measurable_Φ hφ St O hτ H.frame.kout_v
    (fun Nz' hNz' r h hk => H.stage_olawN hNz' h hk) H.oracle.good
    (fun Nz' _ g => H.oracle.olawN_bad hφ Nz' g) H.dir hNz

/-- Theorem 6.3 of the paper under N3, the calls: at most `N_tot` on almost every path. -/
theorem OctHypN.octM_callsN (H : OctHypN P φ ψs v x0 w0 Kout Dir pst δL St O) (hτ : 0 < P.τ0)
    {Nz : NoiseSeq} (hNz : Nz ∈ noiseN3) :
    (octM P F St O hτ).olawN Nz φ (initRun w0 x0) {o | P.Ntot < rcalls o.1} = 0 := by
  have hφ := H.base.measurable_φ
  have hB : MeasurableSet {r : RunSt E (P.K + 2) | P.Ntot < rcalls r} := measurable_rcalls measurableSet_Ioi
  have e : {o : RunSt E (P.K + 2) × E | P.Ntot < rcalls o.1} = {o | o.1 ∈ {r | P.Ntot < rcalls r}} := rfl
  rw [e, octM_marginalN hτ hφ _ _ hB]
  have hae := runM_pathBdN H.base.pathHyp hφ St O hτ H.frame.kout_v
    (fun Nz' hNz' r h hk => H.stage_olawN hNz' h hk) H.oracle.good
    (fun Nz' _ g => H.oracle.olawN_bad hφ Nz' g) H.dir hNz
  rw [ae_iff] at hae
  refine measure_mono_null (fun r hr => ?_) hae
  simp only [Set.mem_ofPred_eq] at hr ⊢
  exact fun hQ => absurd hQ.2.1 (not_le.mpr hr)

/-- Theorem 6.3 of the paper under N3, the value: the excess of the output and its distance to the last iterate,
in mean on the good event, at most `0.34 G` times its probability. -/
theorem OctHypN.octM_valueN (H : OctHypN P φ ψs v x0 w0 Kout Dir pst δL St O) (hF : FinOK E P F)
    (hτ : 0 < P.τ0) {Nz : NoiseSeq} (hNz : Nz ∈ noiseN3) :
    ∫⁻ o, {o : RunSt E (P.K + 2) × E | o.1 ∈ octGood P φ ψs x0 v}.indicator
        (fun o => ENNReal.ofReal (φ o.2 - ψs + F.lam / 2 * ‖o.2 - rx o.1‖ ^ 2)) o
        ∂((octM P F St O hτ).olawN Nz φ (initRun w0 x0)) ≤
      ENNReal.ofReal (0.34 * P.G) *
        (octM P F St O hτ).olawN Nz φ (initRun w0 x0) {o | o.1 ∈ octGood P φ ψs x0 v} := by
  have hφ := H.base.measurable_φ
  have hgood : MeasurableSet (octGood P φ ψs x0 v) := measurableSet_runEnd H.base.measurable_Φ
  set g : RunSt E (P.K + 2) × E → ℝ≥0∞ := {o : RunSt E (P.K + 2) × E | o.1 ∈ octGood P φ ψs x0 v}.indicator
    (fun o => ENNReal.ofReal (φ o.2 - ψs + F.lam / 2 * ‖o.2 - rx o.1‖ ^ 2)) with hgdef
  have hg : Measurable g :=
    (ENNReal.measurable_ofReal.comp (((hφ.comp measurable_snd).sub_const ψs).add
      (((measurable_snd.sub (measurable_rx.comp measurable_fst)).norm.pow_const 2).const_mul _))).indicator
      (measurable_fst hgood)
  have hc : Measurable ((octGood P φ ψs x0 v).indicator fun _ : RunSt E (P.K + 2) => ENNReal.ofReal (0.34 * P.G)) :=
    measurable_const.indicator hgood
  have hpt : ∀ N' ∈ noiseN3, ∀ r : RunSt E (P.K + 2),
      ∫⁻ o, g o ∂((condM (carryFin P F) carryPure measurableSet_alive).olawN N' φ r) ≤
        (octGood P φ ψs x0 v).indicator (fun _ => ENNReal.ofReal (0.34 * P.G)) r := by
    intro N' hN' r
    by_cases ha : r ∈ {r : RunSt E (P.K + 2) | rdead r = false}
    · rw [olawN_condM_of_mem _ _ _ hφ N' ha]
      have hb2 : ∫⁻ o, g o ∂((carryFin P F).olawN N' φ r) ≤
          ∫⁻ x, g (r, x) ∂((finalM F P).olawN N' φ (rx r)) := by
        rw [carryFin]
        have := Machine.lintegral_olawN_bind_le ((finalM F P).comap rx measurable_rx)
          (Machine.pure (X := E) (id : RunSt E (P.K + 2) × E → RunSt E (P.K + 2) × E) measurable_id)
          shiftClosed_univ hφ r hg (g := fun x => g (r, x)) (hg.comp measurable_prodMk_left)
          (fun N'' _ x => le_of_eq (by rw [Machine.olawN_pure, lintegral_dirac' _ hg]; rfl))
          (Set.mem_univ N')
        rwa [Machine.olawN_comap] at this
      refine hb2.trans ?_
      by_cases hr : r ∈ octGood P φ ψs x0 v
      · rw [Set.indicator_of_mem hr]
        refine le_trans (le_of_eq ?_) (H.base.final_valueN hF hN' hr)
        congr 1
        funext x
        rw [hgdef, Set.indicator_of_mem
          (show (r, x) ∈ {o : RunSt E (P.K + 2) × E | o.1 ∈ octGood P φ ψs x0 v} from hr)]
      · have h0 : ∀ x : E, g (r, x) = 0 := fun x =>
          Set.indicator_of_notMem (show (r, x) ∉ {o : RunSt E (P.K + 2) × E | o.1 ∈ octGood P φ ψs x0 v} from hr) _
        simp_rw [h0, lintegral_zero]
        exact zero_le
    · rw [olawN_condM_of_not_mem _ _ _ hφ N' ha, carryPure, Machine.olawN_pure, lintegral_dirac' _ hg]
      have hr : r ∉ octGood P φ ψs x0 v := fun h => ha h.1
      rw [hgdef, Set.indicator_of_notMem
        (show (r, rx r) ∉ {o : RunSt E (P.K + 2) × E | o.1 ∈ octGood P φ ψs x0 v} from hr)]
      exact zero_le
  rw [octM_marginalN hτ hφ _ _ hgood, ← lintegral_indicator_const hgood, octM]
  exact Machine.lintegral_olawN_andThen_le _ _ shiftClosed_noiseN3 hφ _ hg hc hpt hNz

/-- Theorem 6.3 of the paper under N3, the bill: the bound of the octave without noise,
with `stagePlaysN` plays per stage. -/
theorem OctHypN.octM_costN (H : OctHypN P φ ψs v x0 w0 Kout Dir pst δL St O) (hF : FinOK E P F)
    (hτ : 0 < P.τ0) {co : ℝ≥0∞} (hOc : ∀ Nz ∈ noiseN3, ∀ g, O.ecostN Nz φ (octBill φ ψs) g ≤ co)
    {Nz : NoiseSeq} (hNz : Nz ∈ noiseN3) :
    (octM P F St O hτ).ecostN Nz φ (octBill φ ψs) (initRun w0 x0) ≤
      P.K * ((stagePlaysN P : ℝ≥0∞) * ENNReal.ofReal (5 * P.G)) +
        P.K * ((stagePlaysN P : ℝ≥0∞) * ENNReal.ofReal (P.G * (1 + 908 * (P.D / P.R) ^ 2))) *
          min 1 (P.K * ENNReal.ofReal pst + P.Ntot * ENNReal.ofReal δL) +
        P.Ntot * co +
        ENNReal.ofReal (1.188 * P.R ^ 2 / F.η + F.T * (0.6 * P.G + F.η * finV E P (octL P))) +
        ENNReal.ofReal (3025 * P.D ^ 2 / F.η +
          F.T * (P.G * (0.05 + 30.25 * (P.D / P.R) ^ 2) + F.η * finV E P (octL P))) *
          min 1 (P.K * ENNReal.ofReal pst + P.Ntot * ENNReal.ofReal δL) := by
  have hφ := H.base.measurable_φ
  have hb : Measurable (octBill φ ψs) := ENNReal.measurable_ofReal.comp (hφ.sub_const _)
  have hp := H.base.pathHyp
  have hgood : MeasurableSet (octGood P φ ψs x0 v) := measurableSet_runEnd H.base.measurable_Φ
  set cfg := ENNReal.ofReal (1.188 * P.R ^ 2 / F.η + F.T * (0.6 * P.G + F.η * finV E P (octL P)))
  set cfb := ENNReal.ofReal (3025 * P.D ^ 2 / F.η +
    F.T * (P.G * (0.05 + 30.25 * (P.D / P.R) ^ 2) + F.η * finV E P (octL P)))
  set mm := min 1 (P.K * ENNReal.ofReal pst + P.Ntot * ENNReal.ofReal δL)
  set Q := {r : RunSt E (P.K + 2) | rk r ≤ P.K ∧ rcalls r ≤ P.Ntot ∧
      (rdead r = false → ‖rx r - x0‖ ≤ rk r * (3 * √2 * P.R))} with hQdef
  have hQ : MeasurableSet Q := measurableSet_pathBd x0
  have hcb : (stagePlaysN P : ℝ≥0∞) * ENNReal.ofReal (P.G * (1 + 908 * (P.D / P.R) ^ 2)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have hrun := runM_costN hp hφ hb St O hτ H.frame.kout_v (fun Nz' hNz' r h hk => H.stage_olawN hNz' h hk)
    H.oracle.good (fun Nz' _ g => H.oracle.olawN_bad hφ Nz' g) H.dir
    (fun Nz' hNz' r h _ => H.stage_cost_goodN hNz' h) (fun Nz' hNz' r hd => H.stage_cost_farN hNz' hd) hOc hcb hNz
  have hae := runM_pathBdN hp hφ St O hτ H.frame.kout_v (fun Nz' hNz' r h hk => H.stage_olawN hNz' h hk)
    H.oracle.good (fun Nz' _ g => H.oracle.olawN_bad hφ Nz' g) H.dir hNz
  have hbad := runM_goodN hp H.base.measurable_Φ hφ St O hτ H.frame.kout_v
    (fun Nz' hNz' r h hk => H.stage_olawN hNz' h hk) H.oracle.good
    (fun Nz' _ g => H.oracle.olawN_bad hφ Nz' g) H.dir hNz
  set μ := (runM P St O hτ).olawN Nz φ (initRun w0 x0) with hμ
  have hQc : μ Qᶜ = 0 := by
    rw [ae_iff] at hae
    exact hae
  have hgb : Measurable fun r : RunSt E (P.K + 2) => (octGood P φ ψs x0 v).indicator (fun _ => cfg) r +
      (octGood P φ ψs x0 v)ᶜ.indicator (fun _ => cfb) r + Qᶜ.indicator (fun _ => (⊤ : ℝ≥0∞)) r :=
    ((measurable_const.indicator hgood).add (measurable_const.indicator hgood.compl)).add
      (measurable_const.indicator hQ.compl)
  have hpt : ∀ N' ∈ noiseN3, ∀ r : RunSt E (P.K + 2),
      (condM (carryFin P F) carryPure measurableSet_alive).ecostN N' φ (octBill φ ψs) r ≤
        (octGood P φ ψs x0 v).indicator (fun _ => cfg) r + (octGood P φ ψs x0 v)ᶜ.indicator (fun _ => cfb) r +
          Qᶜ.indicator (fun _ => (⊤ : ℝ≥0∞)) r := by
    intro N' hN' r
    by_cases hrQ : r ∈ Q
    · refine le_trans ?_ le_self_add
      by_cases ha : r ∈ {r : RunSt E (P.K + 2) | rdead r = false}
      · rw [ecostN_condM_of_mem _ _ _ hφ hb N' ha]
        have hcf : (carryFin P F).ecostN N' φ (octBill φ ψs) r ≤ (finalM F P).ecostN N' φ (octBill φ ψs) (rx r) := by
          rw [carryFin]
          have := Machine.ecostN_bind_le ((finalM F P).comap rx measurable_rx)
            (Machine.pure (X := E) (id : RunSt E (P.K + 2) × E → RunSt E (P.K + 2) × E) measurable_id)
            shiftClosed_univ hφ hb r (g := fun _ => 0) measurable_const
            (fun N'' _ x => (Machine.ecostN_pure _ _).le) (Set.mem_univ N')
          rwa [lintegral_zero, add_zero, Machine.ecostN_comap] at this
        refine hcf.trans ?_
        by_cases hg : r ∈ octGood P φ ψs x0 v
        · rw [Set.indicator_of_mem hg,
            Set.indicator_of_notMem (fun h : r ∈ (octGood P φ ψs x0 v)ᶜ => h hg), add_zero]
          exact H.base.final_cost_goodN hF hN' hg
        · rw [Set.indicator_of_notMem hg, Set.indicator_of_mem hg, zero_add]
          exact H.base.final_cost_farN hF hN' (H.base.dist_last_le hrQ.1 (hrQ.2.2 ha))
      · rw [ecostN_condM_of_not_mem _ _ _ hφ hb N' ha, carryPure, Machine.ecostN_pure]
        exact zero_le
    · rw [Set.indicator_of_mem (show r ∈ Qᶜ from hrQ), add_top]
      exact le_top
  have hfin : ∫⁻ r, ((octGood P φ ψs x0 v).indicator (fun _ => cfg) r +
      (octGood P φ ψs x0 v)ᶜ.indicator (fun _ => cfb) r + Qᶜ.indicator (fun _ => (⊤ : ℝ≥0∞)) r) ∂μ ≤
        cfg + cfb * mm := by
    calc _ = cfg * μ (octGood P φ ψs x0 v) + cfb * μ (octGood P φ ψs x0 v)ᶜ + ⊤ * μ Qᶜ := by
          rw [lintegral_add_right _ (measurable_const.indicator hQ.compl),
            lintegral_add_left (measurable_const.indicator hgood), lintegral_indicator_const hgood,
            lintegral_indicator_const hgood.compl, lintegral_indicator_const hQ.compl]
      _ = cfg * μ (octGood P φ ψs x0 v) + cfb * μ (octGood P φ ψs x0 v)ᶜ := by
          rw [hQc, mul_zero, add_zero]
      _ ≤ cfg * 1 + cfb * mm := by
          gcongr
          · exact prob_le_one
          · exact le_min prob_le_one hbad
      _ = cfg + cfb * mm := by rw [mul_one]
  rw [octM]
  calc _ ≤ (runM P St O hτ).ecostN Nz φ (octBill φ ψs) (initRun w0 x0) +
        ∫⁻ r, ((octGood P φ ψs x0 v).indicator (fun _ => cfg) r +
          (octGood P φ ψs x0 v)ᶜ.indicator (fun _ => cfb) r + Qᶜ.indicator (fun _ => (⊤ : ℝ≥0∞)) r) ∂μ :=
        Machine.ecostN_andThen_le _ _ shiftClosed_noiseN3 hφ hb _ hgb hpt hNz
    _ ≤ (P.K * ((stagePlaysN P : ℝ≥0∞) * ENNReal.ofReal (5 * P.G)) +
          P.K * ((stagePlaysN P : ℝ≥0∞) * ENNReal.ofReal (P.G * (1 + 908 * (P.D / P.R) ^ 2))) * mm +
          P.Ntot * co) + (cfg + cfb * mm) := add_le_add hrun hfin
    _ = _ := by ring

end OctF

/-! ### The parameters of the final stage -/

section Params

/-- The pairs of the final stage, `T = ⌈100 C₀ κ² R² n/G²⌉`. -/
noncomputable def finT (P : OctParams) : ℕ := ⌈100 * P.C0 * P.κ ^ 2 * P.R ^ 2 * P.n / P.G ^ 2⌉₊

/-- The final stage of the octave: `η = R/(κ √(n T))`, `λ = G/(100 R²)`, `ρ = 60 D`, `T = finT P` pairs. -/
noncomputable def finParOct (P : OctParams) : FinPar where
  η := P.R / (P.κ * Real.sqrt (P.n * finT P))
  lam := P.G / (100 * P.R ^ 2)
  ρ := 60 * P.D
  T := finT P

variable {P : OctParams}

lemma one_le_κ (hR : Regime P) : 1 ≤ P.κ := one_le_one_div hR.pos_s hR.s_le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The second moment of a pair: `V ≤ 0.6375 κ² n` (`432 C_L² ≤ n` is `Regime.CL_n`). -/
lemma finV_le (hR : Regime P) (hdim : Module.finrank ℝ E = P.n) :
    finV E P (octL P) ≤ 0.6375 * P.κ ^ 2 * P.n := by
  have hCL := hR.CL_n
  unfold finV octL
  rw [hdim]
  have hn : (1 : ℝ) ≤ P.n := by exact_mod_cast hR.pos_n
  have hn0 : (0 : ℝ) < P.n := by linarith
  have hs : Real.sqrt P.n ^ 2 = P.n := Real.sq_sqrt hn0.le
  have hκ := one_le_κ hR
  have hL : (5 / 2 * P.CL / Real.sqrt P.n) ^ 2 = 6.25 * P.CL ^ 2 / P.n := by rw [div_pow, hs]; ring
  rw [hL]
  have e : (17 / 2 * (P.n : ℝ) + 1) * (6.25 * P.CL ^ 2 / P.n) = 53.125 * P.CL ^ 2 + 6.25 * P.CL ^ 2 / P.n := by
    field_simp
    ring
  rw [e]
  have h1 : 6.25 * P.CL ^ 2 / P.n ≤ 6.25 * P.CL ^ 2 := div_le_self (by positivity) hn
  have h3 : (P.n : ℝ) ≤ P.κ ^ 2 * P.n := le_mul_of_one_le_left hn0.le (by nlinarith)
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The two numbers of the final stage: `R²/η ≤ G T/50` and `η V ≤ 0.01275 G` (with `X = κ √(n T)`, `Y = R X/T`:
`Y² = R² κ² n/T ≤ G²/(100 C₀) ≤ (G/50)²`, `R²/η = Y T`, `η V ≤ 0.6375 Y`). -/
lemma finParOct_key (hR : Regime P) (hdim : Module.finrank ℝ E = P.n) :
    1 ≤ finT P ∧ 0 < (finParOct P).η ∧ P.R ^ 2 / (finParOct P).η ≤ P.G * finT P / 50 ∧
      (finParOct P).η * finV E P (octL P) ≤ 0.01275 * P.G := by
  have hG := hR.pos_G
  have hRp := hR.pos_R
  have hC := hR.C0_ge.2
  have hn : (1 : ℝ) ≤ P.n := by exact_mod_cast hR.pos_n
  have hn0 : (0 : ℝ) < P.n := by linarith
  have hκ := one_le_κ hR
  have hκ0 : 0 < P.κ := by linarith
  have hT0 : 100 * P.C0 * P.κ ^ 2 * P.R ^ 2 * P.n / P.G ^ 2 ≤ (finT P : ℝ) := Nat.le_ceil _
  have hTpos : 0 < 100 * P.C0 * P.κ ^ 2 * P.R ^ 2 * P.n / P.G ^ 2 := by
    have : 0 < P.C0 := by linarith
    positivity
  have hT1 : 1 ≤ finT P := Nat.one_le_ceil_iff.2 hTpos
  set Tr : ℝ := (finT P : ℝ) with hTr_def
  have hTr : 0 < Tr := by
    have : (1 : ℝ) ≤ Tr := by rw [hTr_def]; exact_mod_cast hT1
    linarith
  set X := P.κ * Real.sqrt (P.n * Tr) with hX_def
  have hX : X ^ 2 = P.κ ^ 2 * (P.n * Tr) := by
    rw [hX_def, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ P.n * Tr)]
  have hXpos : 0 < X := by rw [hX_def]; positivity
  set Y := P.R * X / Tr with hY_def
  have hY0 : 0 ≤ Y := by rw [hY_def]; positivity
  have hY2 : Y ^ 2 ≤ P.G ^ 2 / 2500 := by
    have e : Y ^ 2 = P.R ^ 2 * P.κ ^ 2 * P.n / Tr := by
      rw [hY_def, div_pow, mul_pow, hX]
      field_simp
    rw [e, div_le_iff₀ hTr]
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < P.G ^ 2)).1 hT0
    have hk : 0 ≤ P.κ ^ 2 * P.R ^ 2 * P.n := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hC hk]
  have hY : Y ≤ P.G / 50 := by nlinarith [hY2, hY0, hG]
  have hV := finV_le hR hdim
  have hk : 0.6375 * P.κ ^ 2 * P.n = 0.6375 * (X ^ 2 / Tr) := by
    have h : X ^ 2 / Tr = P.κ ^ 2 * P.n := by
      rw [hX, div_eq_iff hTr.ne']
      ring
    rw [h]
    ring
  refine ⟨hT1, ?_, ?_, ?_⟩
  · show 0 < P.R / X
    positivity
  · show P.R ^ 2 / (P.R / X) ≤ P.G * Tr / 50
    have e : P.R ^ 2 / (P.R / X) = Y * Tr := by
      rw [hY_def]
      field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_right hY hTr.le
    linarith
  · show P.R / X * finV E P (octL P) ≤ 0.01275 * P.G
    have k : P.R / X * finV E P (octL P) ≤ P.R / X * (0.6375 * P.κ ^ 2 * P.n) :=
      mul_le_mul_of_nonneg_left hV (by positivity)
    have e2 : P.R / X * (0.6375 * P.κ ^ 2 * P.n) = 0.6375 * Y := by
      rw [hk, hY_def]
      field_simp
    linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The final stage of the octave obeys `FinOK`: its regret is at most `0.0183 G ≤ 0.04 G`. -/
lemma finOK_finParOct (hR : Regime P) (hdim : Module.finrank ℝ E = P.n) :
    FinOK E P (finParOct P) := by
  obtain ⟨hT1, hη, ha, hb⟩ := finParOct_key hR hdim
  have hG := hR.pos_G
  have hD : 0 < P.D := hR.pos_R.trans_le hR.R_le_D
  have hTr : (0 : ℝ) < ((finParOct P).T : ℝ) := by
    have : (1 : ℝ) ≤ ((finParOct P).T : ℝ) := by exact_mod_cast hT1
    linarith
  refine ⟨rfl, ?_, hη, hT1, ?_⟩
  · show 55 * P.D ≤ 60 * P.D
    linarith
  · have e : 1.188 * P.R ^ 2 / (2 * (finParOct P).η * ((finParOct P).T : ℝ)) =
        0.594 * (P.R ^ 2 / (finParOct P).η / ((finParOct P).T : ℝ)) := by
      field_simp
      ring
    have k : P.R ^ 2 / (finParOct P).η / ((finParOct P).T : ℝ) ≤ P.G / 50 := by
      rw [div_le_iff₀ hTr]
      have : P.G * (finT P : ℝ) / 50 = P.G / 50 * ((finParOct P).T : ℝ) := by
        show P.G * (finT P : ℝ) / 50 = P.G / 50 * (finT P : ℝ)
        ring
      linarith
    have e4 : (finParOct P).η / 2 * finV E P (octL P) = (finParOct P).η * finV E P (octL P) / 2 := by ring
    rw [e, e4]
    linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The bills of the final stage of the octave: at most `0.64 G T` on the good event and
`G T (0.07 + 91 (D/R)²)` off it. -/
lemma finParOct_bills (hR : Regime P) (hdim : Module.finrank ℝ E = P.n) :
    1.188 * P.R ^ 2 / (finParOct P).η + (finParOct P).T * (0.6 * P.G + (finParOct P).η * finV E P (octL P)) ≤
        0.64 * P.G * finT P ∧
      3025 * P.D ^ 2 / (finParOct P).η + (finParOct P).T * (P.G * (0.05 + 30.25 * (P.D / P.R) ^ 2) +
          (finParOct P).η * finV E P (octL P)) ≤ P.G * finT P * (0.07 + 91 * (P.D / P.R) ^ 2) := by
  obtain ⟨hT1, hη, ha, hb⟩ := finParOct_key hR hdim
  have hG := hR.pos_G
  have hRp := hR.pos_R
  have hTr : (0 : ℝ) < (finT P : ℝ) := by
    have : (1 : ℝ) ≤ (finT P : ℝ) := by exact_mod_cast hT1
    linarith
  have hT' : ((finParOct P).T : ℝ) = finT P := rfl
  rw [hT']
  have k := mul_le_mul_of_nonneg_left hb hTr.le
  have hGT : 0 ≤ P.G * (finT P : ℝ) := by positivity
  constructor
  · have e : 1.188 * P.R ^ 2 / (finParOct P).η = 1.188 * (P.R ^ 2 / (finParOct P).η) := by ring
    rw [e]
    nlinarith
  · have e : 3025 * P.D ^ 2 / (finParOct P).η = 3025 * (P.D / P.R) ^ 2 * (P.R ^ 2 / (finParOct P).η) := by
      field_simp
    rw [e]
    have hr : 0 ≤ (P.D / P.R) ^ 2 := sq_nonneg _
    have k1 := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ 3025 * (P.D / P.R) ^ 2)
    have hGTr : 0 ≤ P.G * (finT P : ℝ) * (P.D / P.R) ^ 2 := by positivity
    nlinarith

end Params

/-! ### The theorem -/

section Main

variable {P : OctParams} {φ : E → ℝ} {ψs : ℝ} {v x0 w0 : E} {Kout Dir : Set E} {pst δL : ℝ}
  {St : Machine E E E} {O : Machine E E (Bool × E)}

/-- **Theorem 6.3 of the paper** under every noise of the class N3 (`OctHypN`: the stage `StageSpecN`, the oracle
`ThresholdOracleN`, the bill of an oracle call at most `c_o` under every `N ∈ noiseN3`): the five items of the
theorem without noise under each `N ∈ noiseN3`, with `stagePlaysN` plays per stage. -/
theorem octFN (H : OctHypN P φ ψs v x0 w0 Kout Dir pst δL St O) (hτ : 0 < P.τ0)
    {co : ℝ≥0∞} (hOc : ∀ Nz ∈ noiseN3, ∀ g, O.ecostN Nz φ (octBill φ ψs) g ≤ co) {Nz : NoiseSeq}
    (hNz : Nz ∈ noiseN3) :
    (octM P (finParOct P) St O hτ).olawN Nz φ (initRun w0 x0) {o | o.1 ∉ octGood P φ ψs x0 v} ≤
        P.K * ENNReal.ofReal pst + P.Ntot * ENNReal.ofReal δL ∧
      (∀ r ∈ octGood P φ ψs x0 v, ‖rx r - v‖ ≤ 4.75 * P.D) ∧
      ∫⁻ o, {o : RunSt E (P.K + 2) × E | o.1 ∈ octGood P φ ψs x0 v}.indicator
          (fun o => ENNReal.ofReal (φ o.2 - ψs + (finParOct P).lam / 2 * ‖o.2 - rx o.1‖ ^ 2)) o
          ∂((octM P (finParOct P) St O hτ).olawN Nz φ (initRun w0 x0)) ≤
        ENNReal.ofReal (0.34 * P.G) *
          (octM P (finParOct P) St O hτ).olawN Nz φ (initRun w0 x0) {o | o.1 ∈ octGood P φ ψs x0 v} ∧
      (octM P (finParOct P) St O hτ).olawN Nz φ (initRun w0 x0) {o | P.Ntot < rcalls o.1} = 0 ∧
      (octM P (finParOct P) St O hτ).ecostN Nz φ (octBill φ ψs) (initRun w0 x0) ≤
        P.K * ((stagePlaysN P : ℝ≥0∞) * ENNReal.ofReal (5 * P.G)) +
          P.K * ((stagePlaysN P : ℝ≥0∞) * ENNReal.ofReal (P.G * (1 + 908 * (P.D / P.R) ^ 2))) *
            min 1 (P.K * ENNReal.ofReal pst + P.Ntot * ENNReal.ofReal δL) +
          P.Ntot * co + ENNReal.ofReal (0.64 * P.G * finT P) +
          ENNReal.ofReal (P.G * finT P * (0.07 + 91 * (P.D / P.R) ^ 2)) *
            min 1 (P.K * ENNReal.ofReal pst + P.Ntot * ENNReal.ofReal δL) := by
  have hF := finOK_finParOct H.regime H.frame.dim
  have hB := finParOct_bills H.regime H.frame.dim
  refine ⟨H.octM_bad_leN hτ hNz, fun r hr => octGood_dist hr, H.octM_valueN hF hτ hNz, H.octM_callsN hτ hNz,
    (H.octM_costN hF hτ hOc hNz).trans ?_⟩
  gcongr
  · exact hB.1
  · exact hB.2

end Main

end BcoDim.Oct30.Count
