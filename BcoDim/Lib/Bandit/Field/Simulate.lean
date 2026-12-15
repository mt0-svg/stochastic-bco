/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Simulate
public import BcoDim.Lib.Bandit.PSimulate
public import BcoDim.Lib.Bandit.Field.Run

@[expose] public section

/-!
# Simulation of an oracle by another, against a random oracle

`simulate M hA hh r σ hg` (BcoDim/Lib/Bandit/Simulate.lean) plays `A q` for the play `q` of `M` and feeds `M` the read
`y` as `r (y + h q) + σ ξ`, with `ξ` a fresh standard Gaussian of its own seed. Without the Gaussian (`σ = 0`) and
against a random oracle `O`, the read of a round is `O.ev θ (A q)` and `M` observes `r (O.ev θ (A q) + h q)`: the
oracle `O.simOracle hA hh r` with the same parameters. So the run of the simulation is a run of `M` against that
oracle, path by path in the seed of the Gaussians:

* `simulate_valF`, `simulate_ecostF`, `simulate_olawF`: equalities with `M` against `O.simOracle hA hh r`, the bill
  read through `A` and the output through `g`;
* `PMachine.ecostF_simulate`, `PMachine.olawF_simulate`: the same for the simulations of a parametrised machine at
  a parameter (`PMachine.simulate`, BcoDim/Lib/Bandit/PSimulate.lean), with `σ = 0`.
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib.Bandit

variable {X Y ι α β : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace ι] [MeasurableSpace α]
  [MeasurableSpace β]

/-- The oracle a simulation feeds to the simulated machine: the read of `A q`, shifted by the known `h q` and scaled
by `r`, with the parameters of `O`. -/
noncomputable def ROracle.simOracle (O : ROracle X) {A : Y → X} (hA : Measurable A) {h : Y → ℝ}
    (hh : Measurable h) (r : ℝ) : ROracle Y where
  Θ := O.Θ
  P := O.P
  ev θ q := r * (O.ev θ (A q) + h q)
  measurable_ev := measurable_const.mul
    ((O.measurable_ev.comp (measurable_fst.prodMk (hA.comp measurable_snd))).add (hh.comp measurable_snd))

namespace Machine

/-- A larger bill gives a larger expected bill. -/
lemma ecostF_mono_bill {ι α : Type} [MeasurableSpace ι] [MeasurableSpace α] {M : Machine X ι α} {O : ROracle X}
    {b b' : X → ENNReal} (h : ∀ x, b x ≤ b' x) (i : ι) : M.ecostF O b i ≤ M.ecostF O b' i :=
  lintegral_mono fun _ => Finset.sum_le_sum fun _ _ => Set.indicator_le_indicator (h _)

section Simulate

variable (M : Machine Y ι α) {A : Y → X} (hA : Measurable A) {h : Y → ℝ} (hh : Measurable h) (r : ℝ)
  {g : α → β} (hg : Measurable g) {O : ROracle X} {b : X → ENNReal}

/-- Without the Gaussian, the value of the simulation from `(s, ξ)` against `O` is that of `M` against
`O.simOracle hA hh r` with the bill `b ∘ A`, whatever the seed `ξ` of the Gaussians. -/
theorem simulate_valF (hb : Measurable b) {F : M.S → ENNReal} (hF : Measurable F) :
    ∀ k (s : M.S) (ξ : ℕ → ℝ),
      (simulate M hA hh r 0 hg).valF O b (fun p => F p.1) k (s, ξ) =
        M.valF (O.simOracle hA hh r) (fun q => b (A q)) F k s := by
  have hb' : Measurable fun q => b (A q) := hb.comp hA
  have hF' : Measurable fun p : M.S × (ℕ → ℝ) => F p.1 := hF.comp measurable_fst
  intro k
  induction k with
  | zero => intro s ξ; simp only [valF_zero]
  | succ k ih =>
    intro s ξ
    by_cases hs : s ∈ M.halt
    · rw [valF_of_mem (M := simulate M hA hh r 0 hg) (s := (s, ξ)) hs (k + 1), valF_of_mem hs (k + 1)]
    · rw [valF_succ (M := simulate M hA hh r 0 hg) hb hF'
        (show (s, ξ) ∉ {p : M.S × (ℕ → ℝ) | p.1 ∈ M.halt} from hs) k, valF_succ hb' hF hs k]
      congr 1
      refine lintegral_congr fun a => ?_
      show (simulate M hA hh r 0 hg).valF O b (fun p => F p.1) k
          (M.step s (r * (O.ev a (A (M.act s)) + h (M.act s)) + 0 * ξ 0), tailSeq ξ) = _
      rw [zero_mul, add_zero, ih]
      rfl

/-- The expected bill of the simulation without the Gaussian against `O` is that of `M` against
`O.simOracle hA hh r` with the bill `b ∘ A`. -/
theorem simulate_ecostF (hb : Measurable b) (i : ι) :
    (simulate M hA hh r 0 hg).ecostF O b i = M.ecostF (O.simOracle hA hh r) (fun q => b (A q)) i := by
  rw [ecostF_eq_valF (M := simulate M hA hh r 0 hg) hb, ecostF_eq_valF (M := M) (b := fun q => b (A q)) (hb.comp hA)]
  have hm : Measurable fun ω : M.Ω × (ℕ → ℝ) => (simulate M hA hh r 0 hg).valF O b (fun _ => 0)
      (simulate M hA hh r 0 hg).bound ((simulate M hA hh r 0 hg).init i ω) :=
    (measurable_valF (M := simulate M hA hh r 0 hg) hb measurable_const _).comp
      (measurable_init_left (M := simulate M hA hh r 0 hg) i)
  rw [show (simulate M hA hh r 0 hg).μ = M.μ.prod noise from rfl, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun ω => ?_
  have h1 : ∀ ξ : ℕ → ℝ, (simulate M hA hh r 0 hg).valF O b (fun _ => 0) (simulate M hA hh r 0 hg).bound
      ((simulate M hA hh r 0 hg).init i (ω, ξ)) =
        M.valF (O.simOracle hA hh r) (fun q => b (A q)) (fun _ => 0) M.bound (M.init i ω) := fun ξ =>
    simulate_valF M hA hh r hg (O := O) hb (F := fun _ => 0) measurable_const M.bound (M.init i ω) ξ
  rw [lintegral_congr h1, lintegral_const, measure_univ, mul_one]

/-- The output law of the simulation without the Gaussian against `O` is the image by `g` of that of `M` against
`O.simOracle hA hh r`. -/
theorem simulate_olawF (i : ι) :
    (simulate M hA hh r 0 hg).olawF O i = (M.olawF (O.simOracle hA hh r) i).map g := by
  ext S hS
  rw [Measure.map_apply hg hS, olawF_apply (M := simulate M hA hh r 0 hg) i hS, olawF_apply i (hg hS)]
  have hF : Measurable ((g ⁻¹' S).indicator (1 : α → ENNReal) ∘ M.out) :=
    (measurable_one.indicator (hg hS)).comp M.measurable_out
  have hm : Measurable fun ω : M.Ω × (ℕ → ℝ) => (simulate M hA hh r 0 hg).valF O (fun _ => 0)
      (S.indicator (1 : β → ENNReal) ∘ (simulate M hA hh r 0 hg).out) (simulate M hA hh r 0 hg).bound
        ((simulate M hA hh r 0 hg).init i ω) :=
    (measurable_valF (M := simulate M hA hh r 0 hg) measurable_const ((measurable_one.indicator hS).comp
      (simulate M hA hh r 0 hg).measurable_out) _).comp (measurable_init_left (M := simulate M hA hh r 0 hg) i)
  rw [show (simulate M hA hh r 0 hg).μ = M.μ.prod noise from rfl, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun ω => ?_
  have h1 : ∀ ξ : ℕ → ℝ, (simulate M hA hh r 0 hg).valF O (fun _ => 0)
      (S.indicator (1 : β → ENNReal) ∘ (simulate M hA hh r 0 hg).out) (simulate M hA hh r 0 hg).bound
      ((simulate M hA hh r 0 hg).init i (ω, ξ)) =
        M.valF (O.simOracle hA hh r) (fun _ => 0) ((g ⁻¹' S).indicator (1 : α → ENNReal) ∘ M.out) M.bound
          (M.init i ω) := fun ξ =>
    simulate_valF M hA hh r hg (O := O) (b := fun _ => 0) measurable_const hF M.bound (M.init i ω) ξ
  rw [lintegral_congr h1, lintegral_const, measure_univ, mul_one]

end Simulate

end Machine

namespace PMachine

variable {Θ : Type} [MeasurableSpace Θ]

section Transfer

variable (M : PMachine Θ X ι α) {O : ROracle X} {b : X → ENNReal}

/-- The run of `toMachine` from `(θ, s)` against `O` carries `θ` and follows the machine at `θ`. -/
lemma trajF_toMachine (θ : Θ) (s : M.S) (w : ℕ → O.Θ) :
    ∀ t, M.toMachine.trajF O (θ, s) w t = (θ, (M.freeze θ).trajF O s w t)
  | 0 => rfl
  | t + 1 => by
    have ih := trajF_toMachine θ s w t
    by_cases h : (M.freeze θ).trajF O s w t ∈ (M.freeze θ).halt
    · rw [Machine.trajF_succ_of_mem (by rw [ih]; exact h), ih, Machine.trajF_succ_of_mem h]
    · rw [Machine.trajF_succ_of_not_mem (by rw [ih]; exact h), ih, Machine.trajF_succ_of_not_mem h]

lemma costF_toMachine (θ : Θ) (s : M.S) (w : ℕ → O.Θ) (k : ℕ) :
    M.toMachine.costF O b k (θ, s) w = (M.freeze θ).costF O b k s w := by
  unfold Machine.costF
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [trajF_toMachine]
  rfl

/-- The bill of `toMachine` from `(θ, i)` against `O` is that of the machine at `θ` from `i`. -/
theorem ecostF_toMachine (θ : Θ) (i : ι) : M.toMachine.ecostF O b (θ, i) = (M.freeze θ).ecostF O b i := by
  unfold Machine.ecostF Machine.PF
  refine lintegral_congr fun p => ?_
  exact costF_toMachine M θ _ p.2 _

/-- The output law of `toMachine` from `(θ, i)` against `O` is that of the machine at `θ` from `i`. -/
theorem olawF_toMachine (θ : Θ) (i : ι) : M.toMachine.olawF O (θ, i) = (M.freeze θ).olawF O i := by
  unfold Machine.olawF
  congr 1
  funext p
  show M.out _ (M.toMachine.trajF O (θ, M.init θ i p.1) p.2 M.bound).2 = _
  rw [trajF_toMachine]

end Transfer

section Simulate

variable (M : PMachine Θ Y ι α) {A : Θ → Y → X} (hA : Measurable fun p : Θ × Y => A p.1 p.2)
  {h : Θ → Y → ℝ} (hh : Measurable fun p : Θ × Y => h p.1 p.2) {r : Θ → ℝ} (hr : Measurable r)
  {g : Θ → α → β} (hg : Measurable fun p : Θ × α => g p.1 p.2) {O : ROracle X} {b : X → ENNReal}

/-- The bill of the parametric simulation without the Gaussian from `(θ, i)` against `O` is that of `M` at `θ`
against `O.simOracle (A θ) (h θ) (r θ)` with the bill `b ∘ A θ`. -/
theorem ecostF_simulate (hb : Measurable b) (θ : Θ) (i : ι) :
    (simulate M hA hh hr (measurable_const (a := (0 : ℝ))) hg).toMachine.ecostF O b (θ, i) =
      (M.freeze θ).ecostF (O.simOracle (measurable_slice hA θ) (measurable_slice hh θ) (r θ))
        (fun q => b (A θ q)) i := by
  rw [ecostF_toMachine, freeze_simulate]
  exact Machine.simulate_ecostF (M.freeze θ) (measurable_slice hA θ) (measurable_slice hh θ) (r θ)
    (measurable_slice hg θ) hb i

/-- The output law of the parametric simulation without the Gaussian from `(θ, i)` against `O` is the image by
`g θ` of that of `M` at `θ` against `O.simOracle (A θ) (h θ) (r θ)`. -/
theorem olawF_simulate (θ : Θ) (i : ι) :
    (simulate M hA hh hr (measurable_const (a := (0 : ℝ))) hg).toMachine.olawF O (θ, i) =
      ((M.freeze θ).olawF (O.simOracle (measurable_slice hA θ) (measurable_slice hh θ) (r θ)) i).map (g θ) := by
  rw [olawF_toMachine, freeze_simulate]
  exact Machine.simulate_olawF (M.freeze θ) (measurable_slice hA θ) (measurable_slice hh θ) (r θ)
    (measurable_slice hg θ) i

end Simulate

end PMachine

end BcoDim.Lib.Bandit
