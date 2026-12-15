/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Spec.Tele
public import BcoDim.Field.Persp.Spec.Run

/-!
# Interface: the interleaved schedule Theorem "The solve" and Lemma "The telescoping sum" against a random oracle

The field form of BcoDim/Persp/Spec/Tele.lean. The seed `(J, u, W)`, its law `psSeedLaw`, the roles and levels
`psLev` are those of the N3 schedule; the noise sequence is replaced by the sequence `θ` of the rounds' parameters,
of law `O.seqLaw = O.P^ℕ`. The run of class `r` reads the inputs `ξ⁽ʳ⁾_n = (W (3n + r), θ (6n + 2r),
θ (6n + 2r + 1))` (`psClassInF`).

* `PSSlotLawSpecF`: under `N(0, I)^ℕ ⊗ O.P^ℕ` the inputs of the class `r` have the law `iLaw (psLawsF O)` of a run's
  inputs: the field has one law at every round, so the three classes see the same law.
* `PSRunBillSpecF`, `PSTeleSpecF`, `PSTeleBillSpecF`: `PSRunBillSpec`, `PSTeleSpec` (Lemma "The telescoping sum"),
  `PSTeleBillSpec` against every oracle of `PSOracleF`.
* `PSRunMeasSpecF`: a run is measurable in its inputs (no continuity of the oracle is needed: `O.ev` is jointly
  measurable).
* `PSMachineSpecF`: a machine, built before the loss, of at most `6 N_{j₁}` plays on every path, whose output law
  against every random oracle is the law of the decoded output and whose expected bill is the mean of the decoded
  bill.

`PSPlaysSpec` and `PSProjMeasSpec` do not involve the oracle and are used as they are.

Junk values: those of the N3 statements (`π_J` read at `j₀ < J ≤ j₁`, `J - 1` read at `J ≥ 1`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp

section Defs

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The inputs read by the run of class `r` from the directions `W` and the parameters `θ`: step `n` in slot
`3n + r`. -/
def psClassInF {Θ : Type} (r : Fin 3) (W : ℕ → E) (θ : ℕ → Θ) : ℕ → E × Θ × Θ :=
  fun n => (W (3 * n + r), θ (6 * n + 2 * r), θ (6 * n + 2 * r + 1))

/-- The decoded output `v̂ = v_base + (v_fine - v_coarse)/π_J` against the oracle `O`. -/
noncomputable def psHatF (P : PSParams) (O : ROracle E) (i : PSIn E F)
    (p : (ℕ × Fin 3 × (ℕ → E)) × (ℕ → O.Θ)) : E :=
  psRunOutF P O i P.j0 (psClassInF p.1.2.1 p.1.2.2 p.2) +
    (P.πJ p.1.1)⁻¹ • (psRunOutF P O i p.1.1 (psClassInF (p.1.2.1 + 1) p.1.2.2 p.2) -
      psRunOutF P O i (p.1.1 - 1) (psClassInF (p.1.2.1 + 2) p.1.2.2 p.2))

/-- The number of steps `T` of the run of class `r` against the oracle `O`. -/
noncomputable def psTurnsF (P : PSParams) (O : ROracle E) (i : PSIn E F) (J : ℕ) (u r : Fin 3) (W : ℕ → E)
    (θ : ℕ → O.Θ) : ℝ :=
  ∑ n ∈ Finset.range (P.Nst (psLev P J u r)), psLiveF P O i (psLev P J u r) (psClassInF r W θ) n

/-- The bill of the reads of a run at level `j` on the inputs `ξ`: the two plays `R w_n ± W_n/2` of each alive
step. -/
noncomputable def psRunBillF (P : PSParams) (O : ROracle E) (b : E → ℝ≥0∞) (i : PSIn E F) (j : ℕ)
    (ξ : ℕ → E × O.Θ × O.Θ) : ℝ≥0∞ :=
  ∑ n ∈ Finset.range (P.Nst j), ENNReal.ofReal (psLiveF P O i j ξ n) *
    (b (P.R • ((psStateF P O i j ξ n).2.1⁻¹ • (psStateF P O i j ξ n).1) + (1 / 2 : ℝ) • (ξ n).1) +
      b (P.R • ((psStateF P O i j ξ n).2.1⁻¹ • (psStateF P O i j ξ n).1) - (1 / 2 : ℝ) • (ξ n).1))

/-- The decoded bill against the oracle `O`: the reads of the three runs and `6 max_r T_r - 2 Σ_r T_r` fillers at
the frame point `0`. -/
noncomputable def psBillHatF (P : PSParams) (O : ROracle E) (b : E → ℝ≥0∞) (i : PSIn E F)
    (p : (ℕ × Fin 3 × (ℕ → E)) × (ℕ → O.Θ)) : ℝ≥0∞ :=
  (∑ r : Fin 3, psRunBillF P O b i (psLev P p.1.1 p.1.2.1 r) (psClassInF r p.1.2.2 p.2)) +
    ENNReal.ofReal (6 * (Finset.univ.sup' Finset.univ_nonempty fun r : Fin 3 =>
      psTurnsF P O i p.1.1 p.1.2.1 r p.1.2.2 p.2) -
      2 * ∑ r : Fin 3, psTurnsF P O i p.1.1 p.1.2.1 r p.1.2.2 p.2) * b 0

end Defs

/-- The inputs of the class `r` under `N(0, I)^ℕ ⊗ O.P^ℕ` have the law of a run's step inputs against `O`. -/
def PSSlotLawSpecF : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (O : ROracle E) (r : Fin 3),
    ((Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw).map (fun p => psClassInF r p.1 p.2) =
      iLaw (psLawsF O)

/-- The bill of the reads of one run at a level `j₀ ≤ j ≤ j₁` against a random oracle: at most
`2 h (β_B + γ_max + 4 + 3ℓZ₊) E T_j`. -/
def PSRunBillSpecF : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (P : PSParams) (O : ROracle E) (φ : E → ℝ) (b : E → ℝ≥0∞) (fs : ℝ) (i : PSIn E F) (j : ℕ),
    P.Valid → P.Regime → Module.finrank ℝ E = P.d → Measurable b → PSHyp P φ b fs i → PSOracleF O φ i →
    P.j0 ≤ j → j ≤ P.j1 →
    ∫⁻ ξ, psRunBillF P O b i j ξ ∂iLaw (psLawsF O) ≤
      ENNReal.ofReal (2 * P.rate * ∫ ξ, ∑ n ∈ Finset.range (P.Nst j), psLiveF P O i j ξ n ∂iLaw (psLawsF O))

/-- **Lemma "The telescoping sum"** against a random oracle: the decoded output of Theorem "The solve" is square integrable, its mean is
within `c/K` of the exact operation and its second moment about it is at most `c/K`. -/
def PSTeleSpecF : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (P : PSParams) (O : ROracle E) (φ : E → ℝ) (b : E → ℝ≥0∞) (fs : ℝ) (i : PSIn E F),
    P.Valid → P.Regime → Module.finrank ℝ E = P.d → PSHyp P φ b fs i → PSOracleF O φ i →
    MemLp (psHatF P O i) 2 ((psSeedLaw P).prod O.seqLaw) ∧
      ‖(∫ p, psHatF P O i p ∂(psSeedLaw P).prod O.seqLaw) - psV P φ i‖ ≤ P.c / P.K ∧
      ∫ p, ‖psHatF P O i p - psV P φ i‖ ^ 2 ∂(psSeedLaw P).prod O.seqLaw ≤ P.c / P.K

/-- The decoded bill against a random oracle is at most the per-play rate times the bound on the expected plays. -/
def PSTeleBillSpecF : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (P : PSParams) (O : ROracle E) (φ : E → ℝ) (b : E → ℝ≥0∞) (fs : ℝ) (i : PSIn E F),
    P.Valid → P.Regime → Module.finrank ℝ E = P.d → Measurable b → PSHyp P φ b fs i → PSOracleF O φ i →
    ∫⁻ p, psBillHatF P O b i p ∂(psSeedLaw P).prod O.seqLaw ≤ ENNReal.ofReal (P.rate * P.playsBound)

/-- The machine of Theorem "The solve" against random oracles: at most `6 N_{j₁}` plays on every path; against every oracle
`O`, its output has the law of the decoded output and its expected bill is the mean of the decoded bill. -/
def PSMachineSpecF : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (P : PSParams), P.Valid → P.Regime →
    ∃ Sv : Machine E (PSIn E F) E, Sv.bound ≤ 6 * P.Nst P.j1 ∧
      ∀ (O : ROracle E) (b : E → ℝ≥0∞) (i : PSIn E F), Measurable b →
        Sv.olawF O i = ((psSeedLaw P).prod O.seqLaw).map (psHatF P O i) ∧
        Sv.ecostF O b i = ∫⁻ p, psBillHatF P O b i p ∂(psSeedLaw P).prod O.seqLaw

/-- The output, the states and the alive indicators of a run against a random oracle are measurable in its inputs,
at an input with `|m| < C_E`. -/
def PSRunMeasSpecF : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (P : PSParams) (O : ROracle E) (i : PSIn E F) (j : ℕ),
    P.Valid → ‖i.1‖ < P.CE →
    Measurable (psRunOutF P O i j) ∧ ∀ n, Measurable (fun ξ => psStateF P O i j ξ n) ∧
      Measurable (fun ξ => psLiveF P O i j ξ n)

end BcoDim.Persp
