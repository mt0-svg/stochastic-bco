/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Solve.Couple
public import BcoDim.Solve.Index
public import BcoDim.Solve.Runs
public import BcoDim.Lib.StochApprox.SgdPi
public import BcoDim.Lib.Probability.Pi.Blocks

/-!
# The ends of the vote's runs are independent

Run `j < m` of the vote reads only the coordinates `j N₀, ..., j N₀ + N₀ - 1` of the calls (`runX_congr`), the
block `j` of the map `k ↦ k / N₀`; functions of disjoint blocks of the coordinates of a product of probability
measures are independent (`IndepBlocksSpec`). So the ends `z_{(j+1) N₀}` of the `m` runs of the vote are
independent under the product of the laws of the calls.
-/

public section

open MeasureTheory ProbabilityTheory BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Stage BcoDim.Stage.N3

namespace BcoDim.Solve

variable (V : SolveParams) {X ι E : Type} [MeasurableSpace X] [MeasurableSpace ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω₀ : Type} [MeasurableSpace Ω₀] (ν₀ : Measure Ω₀) [IsProbabilityMeasure ν₀]
  {pt : ℕ → (ι × E) × Ω₀ → X} (hpt : ∀ t, Measurable (pt t))
  {o : (ι × E) × Ω₀ → (ℕ → ℝ) → E} (ho : Measurable fun p : ((ι × E) × Ω₀) × (ℕ → ℝ) => o p.1 p.2)
  {a : ι → E} {φ : X → ℝ} (hφ : Measurable φ) {G : E → E} (hG : Measurable G)

include hpt ho hφ hG in
/-- The ends of the vote's runs are independent under the product of the laws of the calls. -/
theorem iIndepFun_ends (hN0 : 1 ≤ V.N0) (i : ι) (N : NoiseSeq) (T : ℕ) :
    iIndepFun (fun (j : Fin V.msv) (ω : Fin T → Ω₀ × (ℕ → ℝ)) => zAt V pt o φ G a i ω ((j + 1) * V.N0))
      (Measure.pi fun k : Fin T => runLaw ν₀ 2 N k) := by
  have hmeas : ∀ r : ℕ, Measurable fun ω : Fin T → Ω₀ × (ℕ → ℝ) => runX V pt o φ G a i ω r (V.N0 + 1) :=
    fun r => measurable_piRun (measurable_orcOf hpt ho hφ i) hG (V.N0 + 1)
  have hblock : ∀ (r : ℕ) (ω ω' : Fin T → Ω₀ × (ℕ → ℝ)),
      (∀ k : Fin T, (k : ℕ) / V.N0 = r → ω k = ω' k) →
      runX V pt o φ G a i ω r (V.N0 + 1) = runX V pt o φ G a i ω' r (V.N0 + 1) := by
    intro r ω ω' hω
    refine runX_congr V G T r (V.N0 + 1) ω ω' ?_
    intro k hk1 hk2
    have hk : (k : ℕ) / V.N0 = r := by
      apply Nat.div_eq_of_lt_le hk1
      rw [add_mul, one_mul]
      omega
    exact hω k hk
  have hI := iIndepFun_of_blocks (Fin T) (Ω₀ × (ℕ → ℝ)) (fun k : Fin T => runLaw ν₀ 2 N k) ℕ
    (fun k : Fin T => (k : ℕ) / V.N0) E (fun r ω => runX V pt o φ G a i ω r (V.N0 + 1)) hmeas hblock
  have hfam : (fun (j : Fin V.msv) (ω : Fin T → Ω₀ × (ℕ → ℝ)) => zAt V pt o φ G a i ω ((j + 1) * V.N0)) =
      fun (j : Fin V.msv) (ω : Fin T → Ω₀ × (ℕ → ℝ)) => runX V pt o φ G a i ω (j : ℕ) (V.N0 + 1) := by
    funext j ω
    exact zAt_end V φ G hN0 i ω (j : ℕ) j.isLt
  rw [hfam]
  exact hI.precomp Fin.val_injective

end BcoDim.Solve
