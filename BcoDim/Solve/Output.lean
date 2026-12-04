/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Solve.Law
public import BcoDim.Solve.Couple
public import BcoDim.Solve.Index
public import BcoDim.Solve.Runs
public import BcoDim.Lib.StochApprox.SgdPi
public import BcoDim.Lib.StochApprox.RtProd
public import BcoDim.Lib.Probability.Pi.Prefix

/-!
# The output of the solve on one product space

The calls of every level are the first calls of the top level `L`: the law of the calls of level `λ` is the image of
the product `μ_L` of the laws of the `T_L = m N₀ + N₀ 2^L` calls by the restriction to the first `T_λ` coordinates
(`pi_map_castLE`), the state after them holds the iterates of the runs (`pathMap_prefix`), and the output of level
`λ` reads the iterates up to `T_λ` only (`finalOut_congr`). So the output law of level `λ` is the image of `μ_L` by
`ω ↦ finalOut λ (z ω)`, `z` the iterates of the runs on `ω`, and the output law of the solve is the image of
`rtMeasure L ⊗ μ_L` by `(λ, ω) ↦ finalOut λ (z ω)` (`RtProdSpec`).
-/

public section

open MeasureTheory BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Bandit.Machine BcoDim.Stage BcoDim.Stage.N3
open scoped ENNReal

namespace BcoDim.Solve

section Output

variable (V : SolveParams) {X ι E : Type} [MeasurableSpace X] [Inhabited X] [MeasurableSpace ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω₀ : Type} [MeasurableSpace Ω₀] (ν₀ : Measure Ω₀) [IsProbabilityMeasure ν₀]
  {pt : ℕ → (ι × E) × Ω₀ → X} (hpt : ∀ t, Measurable (pt t))
  {o : (ι × E) × Ω₀ → (ℕ → ℝ) → E} (ho : Measurable fun p : ((ι × E) × Ω₀) × (ℕ → ℝ) => o p.1 p.2)
  {a : ι → E} (ha : Measurable a) {φ : X → ℝ} (hφ : Measurable φ) {G : E → E} (hG : Measurable G)

omit [Inhabited X] [IsProbabilityMeasure ν₀] in
include hpt ho hφ hG in
/-- The iterates of the runs are measurable in the calls. -/
theorem measurable_zAt (i : ι) (T : ℕ) :
    Measurable fun ω : Fin T → Ω₀ × (ℕ → ℝ) => zAt V pt o φ G a i ω := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h1 : j = 0
  · simp only [zAt, h1, ↓reduceIte]
    exact measurable_const
  · by_cases h2 : j - 1 < V.msv * V.N0
    · simp only [zAt, h1, h2, ↓reduceIte]
      exact measurable_piRun (measurable_orcOf hpt ho hφ i) hG _
    · simp only [zAt, h1, h2, ↓reduceIte]
      exact measurable_piRun (measurable_orcOf hpt ho hφ i) hG _

omit [Inhabited X] [IsProbabilityMeasure ν₀] in
include hpt ho hφ hG in
/-- The output of level `lv` on the calls is measurable. -/
theorem measurable_outAt (i : ι) (lv T : ℕ) :
    Measurable fun ω : Fin T → Ω₀ × (ℕ → ℝ) => finalOut V lv (zAt V pt o φ G a i ω) :=
  (measurable_finalOut V lv).comp (measurable_zAt V hpt ho hφ hG i T)

include hφ in
/-- The output law of level `lv` is the image of the product of the laws of any `T ≥ T_lv` calls. -/
theorem olawN_solveAt_eq (N : NoiseSeq) (i : ι) {lv T : ℕ} (hT : callsAt V lv ≤ T) :
    (solveAt V ν₀ hpt ho ha lv).olawN N φ i =
      (Measure.pi fun k : Fin T => runLaw ν₀ 2 N k).map fun ω => finalOut V lv (zAt V pt o φ G a i ω) := by
  rw [olawN_solveAt V ν₀ hpt ho ha hφ N lv i]
  have hpre := pi_map_castLE (Ω₀ × (ℕ → ℝ)) (callsAt V lv) T hT fun k : Fin T => runLaw ν₀ 2 N k
  simp only [Fin.val_castLE] at hpre
  have hS : Measurable fun q : SState ι E × (Ω₀ × (ℕ → ℝ)) =>
      fixedStep 2 (stepPt V pt) (stepOut V a o) φ q.1 q.2 :=
    measurable_fixedStep 2 (measurable_stepPt V hpt) (measurable_stepOut V ho ha) hφ
  have hf : Measurable fun ω : Fin (callsAt V lv) → Ω₀ × (ℕ → ℝ) =>
      finalOut V lv (pathMap (fixedStep 2 (stepPt V pt) (stepOut V a o) φ) (callsAt V lv) (initS i) ω).2.2 :=
    ((measurable_finalOut V lv).comp (measurable_snd.comp measurable_snd)).comp
      ((measurable_pathMap (fixedStep 2 (stepPt V pt) (stepOut V a o) φ) hS (callsAt V lv)).comp
        (measurable_const.prodMk measurable_id))
  have hr : Measurable fun ω : Fin T → Ω₀ × (ℕ → ℝ) => fun k : Fin (callsAt V lv) => ω (Fin.castLE hT k) :=
    measurable_pi_iff.2 fun k => measurable_pi_apply _
  rw [← hpre, Measure.map_map hf hr]
  congr 1
  funext ω
  simp only [Function.comp_apply]
  rw [pathMap_prefix V φ G i ω (callsAt V lv) hT]
  exact finalOut_congr V lv _ _ fun j hj => by simp only [hj, ↓reduceIte]

/-- The levels' calls are among the top level's. -/
theorem callsAt_mono {lv L : ℕ} (h : lv ≤ L) : callsAt V lv ≤ callsAt V L := by
  unfold callsAt
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h
  gcongr

include hφ hG in
/-- The output law of the solve is the image of `rtMeasure L ⊗ μ_L` by `(λ, ω) ↦ finalOut λ (z ω)`. -/
theorem olawN_solveM_eq (N : NoiseSeq) (i : ι) :
    (solveM V ν₀ hpt ho ha).olawN N φ i =
      ((rtMeasure V.Lsv).prod (Measure.pi fun k : Fin (callsAt V V.Lsv) => runLaw ν₀ 2 N k)).map
        fun p => finalOut V p.1 (zAt V pt o φ G a i p.2) := by
  have hF : Measurable fun p : ℕ × (Fin (callsAt V V.Lsv) → Ω₀ × (ℕ → ℝ)) =>
      finalOut V p.1 (zAt V pt o φ G a i p.2) :=
    measurable_from_prod_countable_right fun lv => measurable_outAt V hpt ho hφ hG i lv _
  rw [olawN_solveM V ν₀ hpt ho ha hφ N i, (rtMeasure_prod V.Lsv _ _).2.2 E _ hF]
  refine Finset.sum_congr rfl fun lv hlv => ?_
  rw [olawN_solveAt_eq V ν₀ hpt ho ha hφ N i (callsAt_mono V (Nat.lt_succ_iff.1 (Finset.mem_range.1 hlv)))]

end Output

end BcoDim.Solve
