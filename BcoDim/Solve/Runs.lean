/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Solve.Couple
public import BcoDim.Solve.Spec
public import BcoDim.Lib.StochApprox.Sgd
public import BcoDim.Lib.StochApprox.SgdPi
public import BcoDim.Lib.Convex.Subgrad
public import BcoDim.Lib.Probability.Moments.Second
public import BcoDim.Lib.Bandit.FixedReadLaw

/-!
# The runs of the solve under the product of the laws of the calls

Under the noise laws `N` of the class (N3), the law of call `k` is `runLaw ν₀ 2 N k`, the seed and the noise shifted
by `2k`, and the oracle's estimate at the point `z` is `orcOf … z` of it: by `OracleSpecN` at `shiftN^[2k] N` it is
square integrable, of mean `g i z` and second moment at most `ν₂²`. So `SgdPiSpec` applies to every run on the
product of the laws of the calls, and with the convexity of `ψ i` (`a i - Y i` a subgradient at `Y i`) the rate and
the regret of `SgdSpec` hold for every run.
-/

public section

open MeasureTheory BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Bandit.Machine BcoDim.Stage BcoDim.Stage.N3
open scoped ENNReal RealInnerProductSpace

namespace BcoDim.Solve

theorem shiftN_iterate_mem {N : NoiseSeq} (hN : N ∈ noiseN3) : ∀ n, shiftN^[n] N ∈ noiseN3
  | 0 => hN
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact shiftClosed_noiseN3 _ (shiftN_iterate_mem hN n)

section Runs

variable (V : SolveParams) {X ι E : Type} [MeasurableSpace X] [MeasurableSpace ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω₀ : Type} [MeasurableSpace Ω₀] {ν₀ : Measure Ω₀} [IsProbabilityMeasure ν₀]
  {pt : ℕ → (ι × E) × Ω₀ → X} (hpt : ∀ t, Measurable (pt t))
  {o : (ι × E) × Ω₀ → (ℕ → ℝ) → E} (ho : Measurable fun p : ((ι × E) × Ω₀) × (ℕ → ℝ) => o p.1 p.2)
  {φ : X → ℝ} (hφ : Measurable φ) {b : X → ℝ≥0∞} {adm : Set ι} {g : ι → E → E} {β : ι → E → ℝ} {ν₂ : ℝ}
  (hOr : OracleSpecN ν₂ φ b (fixedRead ν₀ 2 hpt ho) adm g β) {N : NoiseSeq} (hN : N ∈ noiseN3)
  {i : ι} (hi : i ∈ adm) {a : ι → E}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
include hpt ho hφ in
theorem measurable_orcOf (i : ι) : Measurable fun q : E × (Ω₀ × (ℕ → ℝ)) => orcOf pt o φ i q.1 q.2 := by
  have hk : Measurable fun q : E × (Ω₀ × (ℕ → ℝ)) => (((i, q.1), q.2.1) : (ι × E) × Ω₀) :=
    (measurable_const.prodMk measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  exact ho.comp (hk.prodMk ((measurable_fixedHist hφ hpt 2).comp (hk.prodMk (measurable_snd.comp measurable_snd))))

include hφ hOr hN hi in
/-- The oracle's estimate under the law of call `k`. -/
theorem orcOf_facts (k : ℕ) (z : E) :
    MemLp (orcOf pt o φ i z) 2 (runLaw ν₀ 2 N k) ∧ ∫ p, orcOf pt o φ i z p ∂(runLaw ν₀ 2 N k) = g i z ∧
      ∫ p, ‖orcOf pt o φ i z p‖ ^ 2 ∂(runLaw ν₀ 2 N k) ≤ ν₂ ^ 2 := by
  have hN' := shiftN_iterate_mem hN (2 * k)
  have hmap : (fixedRead ν₀ 2 hpt ho).olawN (shiftN^[2 * k] N) φ (i, z) =
      (runLaw ν₀ 2 N k).map (orcOf pt o φ i z) :=
    olawN_fixedRead ν₀ 2 hpt ho (shiftN^[2 * k] N) φ (i, z)
  have hm : Measurable (orcOf pt o φ i z) :=
    (measurable_orcOf hpt ho hφ i).comp (measurable_const.prodMk measurable_id)
  have h1 := hOr.memLp _ hN' i hi z
  have h2 := hOr.mean _ hN' i hi z
  have h3 := hOr.sq _ hN' i hi z
  rw [hmap] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · rw [memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable] at h1
    exact h1
  · rwa [integral_map (f := fun y => y) hm.aemeasurable aestronglyMeasurable_id] at h2
  · rwa [integral_map (f := fun y => ‖y‖ ^ 2) hm.aemeasurable
      (continuous_norm.pow 2).aestronglyMeasurable] at h3

include hpt ho hφ hOr hN hi in
/-- The mean field is measurable: it is the integral of the estimate against the law of the first call. -/
theorem measurable_meanField : Measurable (g i) := by
  have e : g i = fun z => ∫ p, orcOf pt o φ i z p ∂(runLaw ν₀ 2 N 0) :=
    funext fun z => ((orcOf_facts hpt ho hφ hOr hN hi 0 z).2.1).symm
  rw [e]
  exact ((measurable_orcOf hpt ho hφ i).stronglyMeasurable.integral_prod_right').measurable

include hpt ho hφ hOr hN hi in
/-- The mean field is bounded by the root of the second moment. -/
theorem norm_meanField_le (hν : 0 ≤ ν₂) (z : E) : ‖g i z‖ ≤ ν₂ := by
  obtain ⟨h1, h2, h3⟩ := orcOf_facts hpt ho hφ hOr hN hi 0 z
  have hJ := norm_integral_sq_le_integral_norm_sq _ (runLaw ν₀ 2 N 0) E _ h1
  rw [h2] at hJ
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hν two_ne_zero).1 (hJ.trans h3)


include hpt ho hφ hOr hN hi in
/-- The iterates of a run are measurable. -/
theorem measurable_runX (T r t : ℕ) :
    Measurable fun ω : Fin T → Ω₀ × (ℕ → ℝ) => runX V pt o φ (g i) a i ω r t :=
  measurable_piRun (measurable_orcOf hpt ho hφ i) (measurable_meanField hpt ho hφ hOr hN hi) t

omit [MeasurableSpace X] [MeasurableSpace ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace Ω₀] in
/-- The iterate `t` of run `r` reads only the coordinates `r N₀, ..., r N₀ + t - 2`. -/
theorem runX_congr (G : E → E) (T r t : ℕ) (ω ω' : Fin T → Ω₀ × (ℕ → ℝ))
    (h : ∀ j : Fin T, r * V.N0 ≤ (j : ℕ) → (j : ℕ) + 1 < r * V.N0 + t → ω j = ω' j) :
    runX V pt o φ G a i ω r t = runX V pt o φ G a i ω' r t :=
  piRun_congr t ω ω' h

include hpt ho hφ hOr hN hi in
/-- The rate and the regret of every run (Lemma G.1 of the paper), with its iterates square integrable. -/
theorem run_sgd (hν : 0 ≤ ν₂) {ψ : ι → E → ℝ} {Y : ι → E}
    (hψ : ∀ y z, ψ i y + ⟪g i y, z - y⟫ ≤ ψ i z) (hY : ∀ z, ψ i (Y i) + ⟪a i - Y i, z - Y i⟫ ≤ ψ i z)
    (T r : ℕ) :
    (∀ t, 1 ≤ t → MemLp (fun ω => runX V pt o φ (g i) a i ω r t) 2
      (Measure.pi fun k : Fin T => runLaw ν₀ 2 N k)) ∧
    (∀ t, 1 ≤ t → ∫ ω, ‖runX V pt o φ (g i) a i ω r (t + 1) - Y i‖ ^ 2
        ∂(Measure.pi fun k : Fin T => runLaw ν₀ 2 N k) ≤
      max ((2 * max ‖a i‖ ν₂) ^ 2) ((V.ts : ℝ) * ‖Y i‖ ^ 2) / ((t + V.ts : ℕ) : ℝ)) ∧
    (∀ t, 1 ≤ t → Integrable (fun ω => ψ i (runX V pt o φ (g i) a i ω r t))
      (Measure.pi fun k : Fin T => runLaw ν₀ 2 N k)) ∧
    ∀ (n : ℕ) (x : E), ∑ t ∈ Finset.Icc 1 n,
        (∫ ω, ((1 / 2) * ‖runX V pt o φ (g i) a i ω r t - a i‖ ^ 2 + ψ i (runX V pt o φ (g i) a i ω r t))
          ∂(Measure.pi fun k : Fin T => runLaw ν₀ 2 N k) - ((1 / 2) * ‖x - a i‖ ^ 2 + ψ i x)) ≤
      (V.ts : ℝ) / 2 * ‖x‖ ^ 2 + (2 * max ‖a i‖ ν₂) ^ 2 / 2 * (1 + Real.log n) := by
  have hP := sgdPi_hyps (Ω₀ × (ℕ → ℝ)) T (fun k : Fin T => runLaw ν₀ 2 N k) E (orcOf pt o φ i) (g i) (a i) ν₂
    V.ts (r * V.N0) (runLen V T r) (measurable_orcOf hpt ho hφ i) (measurable_meanField hpt ho hφ hOr hN hi)
    (norm_meanField_le hpt ho hφ hOr hN hi hν) (fun k z => (orcOf_facts hpt ho hφ hOr hN hi k z).1)
    (fun k z => (orcOf_facts hpt ho hφ hOr hN hi k z).2.1) (fun k z => (orcOf_facts hpt ho hφ hOr hN hi k z).2.2)
  obtain ⟨hXm, -, hγ, hγ2, hGX, horth⟩ := hP
  have hψc : Continuous (ψ i) := continuous_of_subgradient E (ψ i) (g i) hψ
  have hmom := memLp_and_integral_sq_le_of_dualAverage (Fin T → Ω₀ × (ℕ → ℝ))
    (Measure.pi fun k : Fin T => runLaw ν₀ 2 N k) E (a i) ν₂ V.ts
    (fun t ω => piRun (orcOf pt o φ i) (g i) (a i) V.ts (r * V.N0) (runLen V T r) ω t)
    (fun t ω => piGrad (orcOf pt o φ i) (g i) (r * V.N0) (runLen V T r) ω t
      (piRun (orcOf pt o φ i) (g i) (a i) V.ts (r * V.N0) (runLen V T r) ω t)) hν
    (fun _ => piRun_one) (fun _ ht _ => piRun_succ ht) hγ hγ2
  have hS := sgd_rate_and_regret (Fin T → Ω₀ × (ℕ → ℝ)) (Measure.pi fun k : Fin T => runLaw ν₀ 2 N k) E (ψ i)
    (g i) (a i) (Y i) ν₂ V.ts
    (fun t ω => piRun (orcOf pt o φ i) (g i) (a i) V.ts (r * V.N0) (runLen V T r) ω t)
    (fun t ω => piGrad (orcOf pt o φ i) (g i) (r * V.N0) (runLen V T r) ω t
      (piRun (orcOf pt o φ i) (g i) (a i) V.ts (r * V.N0) (runLen V T r) ω t)) hν hψ hY
    (fun _ => piRun_one) (fun _ ht _ => piRun_succ ht) hγ hγ2 (fun t _ => hGX t)
    (fun t _ => (hψc.measurable.comp (hXm t)).aestronglyMeasurable) horth
  exact ⟨fun t ht => (hmom t ht).1, hS.1, hS.2.1, hS.2.2⟩

end Runs

end BcoDim.Solve
