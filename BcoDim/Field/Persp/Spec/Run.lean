/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Spec.Run
public import BcoDim.Field.Persp.Spec.Read

/-!
# Interface: one run of the perspective solve against a random oracle (Lemma "Moments of the estimate", RUN, Lemma "Levels of a run", field form)

The field form of BcoDim/Persp/Spec/Run.lean. The run is the abstract run of `BcoDim.Lib.StochApprox.Saddle.SpecRun`
with the cut, the projection `psProj`, the penalty and the step of the N3 run; its read is the field read
`psReadF` at `w = p/z` (`psEstF`), and its step inputs `(W, θ₊, θ₋)` are independent of the one law
`N(0, I) ⊗ O.P ⊗ O.P` (`psLawsF`): the parameters of every round have the law `O.P`, whatever came before.

* `PSRunHypSpecF`: `PSRunHypSpec` against every oracle of `PSOracleF` at the input.
* `PSRunSpecF`: `PSRunSpec` (Lemma "A run at level j") against every oracle of `PSOracleF`.
* `PSRunLevelSpecF`: `PSRunLevelSpec` (Lemma "Levels of a run") against every oracle of `PSOracleF`.

`PSLevelsSpec` and the penalty's facts do not involve the reads and are used as they are.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp

section Defs

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The read of the run at the state `x` against the oracle `O`: the screened read at `w = p/z`. -/
noncomputable def psEstF (P : PSParams) (O : ROracle E) (i : PSIn E F) (x : E × ℝ × ℝ) (ξ : E × O.Θ × O.Θ) :
    ℝ × E :=
  psReadF P O i.2.2.1 i.2.2.2.2 (x.2.1⁻¹ • x.1) ξ

/-- One transition of the run at level `j` against the oracle `O`. -/
noncomputable def psNextF (P : PSParams) (O : ROracle E) (i : PSIn E F) (j : ℕ) (x : E × ℝ × ℝ)
    (ξ : E × O.Θ × O.Θ) : E × ℝ × ℝ :=
  sadNext (Submodule.span ℝ {i.2.2.2.2}) (psProj P i) (psEstF P O i) P.pen (psDP P) P.B P.b P.ρ P.ω P.lam P.σ
    (P.η j) P.Δ0 i.2.2.2.1 x ξ

/-- The state of the run at level `j` after `n` steps, on the inputs `ξ`. -/
noncomputable def psStateF (P : PSParams) (O : ROracle E) (i : PSIn E F) (j : ℕ) (ξ : ℕ → E × O.Θ × O.Θ)
    (n : ℕ) : E × ℝ × ℝ :=
  iChain (psNextF P O i j) (sadStart P.lam) ξ n

/-- The output of the run at level `j` on the inputs `ξ`, after `N_j` steps. -/
noncomputable def psRunOutF (P : PSParams) (O : ROracle E) (i : PSIn E F) (j : ℕ) (ξ : ℕ → E × O.Θ × O.Θ) : E :=
  sadOut (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.lam P.σ P.Δ0 i.2.2.2.1 (psStateF P O i j ξ (P.Nst j))

/-- The indicator that the run at level `j` is alive after `n` steps. -/
noncomputable def psLiveF (P : PSParams) (O : ROracle E) (i : PSIn E F) (j : ℕ) (ξ : ℕ → E × O.Θ × O.Θ)
    (n : ℕ) : ℝ :=
  sadLive (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.lam P.σ P.Δ0 (psStateF P O i j ξ n)

/-- The step laws of a run against the oracle `O`: the one law `N(0, I) ⊗ O.P ⊗ O.P` at every step. -/
noncomputable def psLawsF (O : ROracle E) : ℕ → ProbabilityMeasure (E × O.Θ × O.Θ) :=
  fun _ => ⟨psStepLawF O, inferInstance⟩

end Defs

/-- Lemma "Moments of the estimate", SAD, CAP and PROJ at the solve's parameters against a random oracle: the run at a level
satisfying (C_j) meets `SadRunHyp`, at a saddle point whose `(p, z)` part is the minimiser of problem (1). -/
def PSRunHypSpecF : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (P : PSParams) (O : ROracle E) (φ : E → ℝ) (b : E → ℝ≥0∞) (fs : ℝ) (i : PSIn E F) (j : ℕ),
    P.Valid → Module.finrank ℝ E = P.d → PSHyp P φ b fs i → PSOracleF O φ i →
    P.η j * P.Z * (1 + (P.ell : ℝ) ^ 2 * P.H1) ≤ P.cσ * P.lam ^ 3 →
    ∃ xs : E × ℝ × ℝ,
      (xs.1, xs.2.1) = perspMin (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) (psM P φ i.2.2.1) P.pen P.B P.b
        P.ρ P.ω P.lam i.2.2.2.1 ∧
      SadRunHyp (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) (psProj P i) (psEstF P O i) (psM P φ i.2.2.1)
        (psGM P φ) P.pen (psDP P) P.B P.b P.ρ P.ω P.lam P.σ (P.η j) P.Δ0 i.2.2.2.1 xs (psLawsF O) P.β P.V P.Γ
        P.βM (1 + (P.ell : ℝ) ^ 2 * P.H1)

/-- Lemma "A run at level j" at a level `j₀ ≤ j ≤ j₁` against a random oracle: the output's mean square error is at most `ε_j`, and
the run is not alive at `N_j` with probability at most `ε_j/(4Δ₀²)`. -/
def PSRunSpecF : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (P : PSParams) (O : ROracle E) (φ : E → ℝ) (b : E → ℝ≥0∞) (fs : ℝ) (i : PSIn E F) (j : ℕ),
    P.Valid → P.Regime → Module.finrank ℝ E = P.d → PSHyp P φ b fs i → PSOracleF O φ i → P.j0 ≤ j → j ≤ P.j1 →
    ∫⁻ ξ, ENNReal.ofReal (‖psRunOutF P O i j ξ - psV P φ i‖ ^ 2) ∂iLaw (psLawsF O) ≤ ENNReal.ofReal (P.ε j) ∧
      iLaw (psLawsF O) {ξ | psLiveF P O i j ξ (P.Nst j) = 0} ≤ ENNReal.ofReal (P.ε j / (4 * P.Δ0 ^ 2))

/-- Lemma "Levels of a run" at a level `j₀ ≤ j ≤ j₁` against a random oracle: the run is alive for at least `N_j/2` steps in
mean, and the levels of its reads exceed `B` by at most `4 + 3 ℓ Z₊` a step in mean. -/
def PSRunLevelSpecF : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (P : PSParams) (O : ROracle E) (φ : E → ℝ) (b : E → ℝ≥0∞) (fs : ℝ) (i : PSIn E F) (j : ℕ),
    P.Valid → P.Regime → Module.finrank ℝ E = P.d → PSHyp P φ b fs i → PSOracleF O φ i → P.j0 ≤ j → j ≤ P.j1 →
    (P.Nst j : ℝ) / 2 ≤ ∫ ξ, ∑ n ∈ Finset.range (P.Nst j), psLiveF P O i j ξ n ∂iLaw (psLawsF O) ∧
    ∫ ξ, ∑ n ∈ Finset.range (P.Nst j), psLiveF P O i j ξ n *
        (psM P φ i.2.2.1 ((psStateF P O i j ξ n).2.1⁻¹ • (psStateF P O i j ξ n).1) - P.B) ∂iLaw (psLawsF O) ≤
      (4 + 3 * P.ell * P.Zp) * ∫ ξ, ∑ n ∈ Finset.range (P.Nst j), psLiveF P O i j ξ n ∂iLaw (psLawsF O)

end BcoDim.Persp
