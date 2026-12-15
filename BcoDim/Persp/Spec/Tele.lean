/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Spec.Run
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Interface: the interleaved schedule Theorem "The solve" and Lemma "The telescoping sum"

The schedule of Procedure 6.2 of the paper, decoded. The seed of the solve is `(J, u, W)`: the level `J` of law `π`
on `{j₀ + 1, ..., j₁}`, a uniform shift `u ∈ Fin 3` (the bijection from roles to classes is the cyclic shift
`role ↦ role + u`, base `0`, fine `1`, coarse `2`), and a sequence `W` of independent standard Gaussian directions
(slot `k` uses `W k`). Pair slot `k` is the two rounds `2k`, `2k + 1`; it belongs to the run of class `k mod 3`, which
makes its step `n` in slot `3n + r`. So the run of class `r` reads the inputs `ξ⁽ʳ⁾_n = (W (3n + r), z (6n + 2r),
z (6n + 2r + 1))` (`psClassIn`), and its level is `j₀`, `J` or `J - 1` as its role is base, fine or coarse
(`psLev`). The output is `v̂ = v_base + (v_fine - v_coarse)/π_J` (`psHat`); the solve makes `6 max_r T_r` plays,
`2 T_r` of them reads of the run of class `r` and the rest fillers at the frame point `0` (`psBillHat`).

* `PSSlotLawSpec`: under `N(0, I)^ℕ ⊗ noiseOf N`, the inputs of the class `r` have the law of the run's step inputs
  with the noise laws `N (6n + 2r)`, `N (6n + 2r + 1)` (`psLaws`).
* `PSPlaysSpec`: `N_j` is nondecreasing in `j`, and `6 Σ_j π_j N_j ≤ 30 + 2688 j₁² L_{j₁} V K/(c ω²)`.
* `PSRunBillSpec` (the bill of one run, Lemma "Levels of a run" with (S6)): at a level `j₀ ≤ j ≤ j₁` the reads of a run,
  billed by `b ≤ φ - f⋆`, cost at most `2 h (β_B + γ_max + 4 + 3ℓZ₊) E T_j` in mean.
* `PSTeleSpec` (Lemma "The telescoping sum"): under `P.Valid`, `P.Regime`, (S1) to (S7) and every noise sequence of N3, the decoded
  output is square integrable, its mean is within `c/K` of `psV` and its second moment about `psV` is at most `c/K`.
* `PSTeleBillSpec`: the decoded bill is at most `h (β_B + γ_max + 4 + 3ℓZ₊)` times `30 + 2688 j₁² L_{j₁} V K/(c ω²)`
  in mean.
* `PSRunMeasSpec`: a run is measurable in its inputs.
* `PSMachineSpec`: a machine, built before the loss and the noise, of at most `6 N_{j₁}` plays on every path, whose
  output law against the frame oracle `φ` under the noise laws `N` is the law of the decoded output and whose expected
  bill is the mean of the decoded bill. Its projection on the cone is measurable in the input of the solve and the point
  (`PSProjMeasSpec`), which its step needs.

Junk values: `π_J` is read at `j₀ < J ≤ j₁`, where it is positive under `Regime`; off that range the seed law gives
the level probability `0`; `J - 1` is a natural subtraction read at `J ≥ 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp

section Defs

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The law `π` of the telescoping level on `{j₀ + 1, ..., j₁}`. -/
noncomputable def psJLaw (P : PSParams) : Measure ℕ :=
  ∑ j ∈ Finset.Ioc P.j0 P.j1, ENNReal.ofReal (P.πJ j) • Measure.dirac j

/-- The law of the seed `(J, u, W)`: `π`, the uniform shift on `Fin 3`, and independent standard Gaussian directions. -/
noncomputable def psSeedLaw (P : PSParams) : Measure (ℕ × Fin 3 × (ℕ → E)) :=
  (psJLaw P).prod (((3 : ℝ≥0∞)⁻¹ • Measure.count).prod (Measure.infinitePi fun _ : ℕ => stdGaussian E))

/-- The level of the run of class `r` under the shift `u`: `j₀`, `J` or `J - 1` for the roles base, fine, coarse. -/
noncomputable def psLev (P : PSParams) (J : ℕ) (u r : Fin 3) : ℕ :=
  if r = u then P.j0 else if r = u + 1 then J else J - 1

/-- The inputs read by the run of class `r`: step `n` in slot `3n + r`. -/
def psClassIn (r : Fin 3) (W : ℕ → E) (z : ℕ → ℝ) : ℕ → E × ℝ × ℝ :=
  fun n => (W (3 * n + r), z (6 * n + 2 * r), z (6 * n + 2 * r + 1))

/-- The decoded output `v̂ = v_base + (v_fine - v_coarse)/π_J`. -/
noncomputable def psHat (P : PSParams) (φ : E → ℝ) (i : PSIn E F) (p : (ℕ × Fin 3 × (ℕ → E)) × (ℕ → ℝ)) : E :=
  psRunOut P φ i P.j0 (psClassIn p.1.2.1 p.1.2.2 p.2) +
    (P.πJ p.1.1)⁻¹ • (psRunOut P φ i p.1.1 (psClassIn (p.1.2.1 + 1) p.1.2.2 p.2) -
      psRunOut P φ i (p.1.1 - 1) (psClassIn (p.1.2.1 + 2) p.1.2.2 p.2))

/-- The number of steps `T` of the run of class `r`. -/
noncomputable def psTurns (P : PSParams) (φ : E → ℝ) (i : PSIn E F) (J : ℕ) (u r : Fin 3) (W : ℕ → E)
    (z : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.range (P.Nst (psLev P J u r)), psLive P φ i (psLev P J u r) (psClassIn r W z) n

/-- The bill of the reads of a run at level `j` on the inputs `ξ`: the two plays `R w_n ± W_n/2` of each alive step. -/
noncomputable def psRunBill (P : PSParams) (φ : E → ℝ) (b : E → ℝ≥0∞) (i : PSIn E F) (j : ℕ)
    (ξ : ℕ → E × ℝ × ℝ) : ℝ≥0∞ :=
  ∑ n ∈ Finset.range (P.Nst j), ENNReal.ofReal (psLive P φ i j ξ n) *
    (b (P.R • ((psState P φ i j ξ n).2.1⁻¹ • (psState P φ i j ξ n).1) + (1 / 2 : ℝ) • (ξ n).1) +
      b (P.R • ((psState P φ i j ξ n).2.1⁻¹ • (psState P φ i j ξ n).1) - (1 / 2 : ℝ) • (ξ n).1))

/-- The decoded bill: the reads of the three runs and `6 max_r T_r - 2 Σ_r T_r` fillers at the frame point `0`. -/
noncomputable def psBillHat (P : PSParams) (φ : E → ℝ) (b : E → ℝ≥0∞) (i : PSIn E F)
    (p : (ℕ × Fin 3 × (ℕ → E)) × (ℕ → ℝ)) : ℝ≥0∞ :=
  (∑ r : Fin 3, psRunBill P φ b i (psLev P p.1.1 p.1.2.1 r) (psClassIn r p.1.2.2 p.2)) +
    ENNReal.ofReal (6 * (Finset.univ.sup' Finset.univ_nonempty fun r : Fin 3 =>
      psTurns P φ i p.1.1 p.1.2.1 r p.1.2.2 p.2) -
      2 * ∑ r : Fin 3, psTurns P φ i p.1.1 p.1.2.1 r p.1.2.2 p.2) * b 0

end Defs

/-- The inputs of the class `r` under `N(0, I)^ℕ ⊗ noiseOf N` have the law of a run's step inputs with the noise laws
of its rounds. -/
def PSSlotLawSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (N : NoiseSeq) (r : Fin 3),
    ((Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N)).map (fun p => psClassIn r p.1 p.2) =
      iLaw (psLaws (E := E) (fun n => N (6 * n + 2 * r)) (fun n => N (6 * n + 2 * r + 1)))

/-- The run lengths grow with the level, and the expected plays `6 Σ_j π_j N_j` are at most the bound of
Theorem "The solve". -/
def PSPlaysSpec : Prop :=
  ∀ (P : PSParams), P.Valid → P.Regime →
    Monotone P.Nst ∧ 6 * ∑ j ∈ Finset.Ioc P.j0 P.j1, P.πJ j * P.Nst j ≤ P.playsBound

/-- The bill of the reads of one run at a level `j₀ ≤ j ≤ j₁`: at most `2 h (β_B + γ_max + 4 + 3ℓZ₊) E T_j`. -/
def PSRunBillSpec : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (P : PSParams) (φ : E → ℝ) (b : E → ℝ≥0∞) (fs : ℝ) (i : PSIn E F) (j : ℕ)
    (νA νB : ℕ → ProbabilityMeasure ℝ),
    P.Valid → P.Regime → Module.finrank ℝ E = P.d → Measurable b → PSHyp P φ b fs i →
    (∀ n, νA n ∈ subG1Laws) → (∀ n, νB n ∈ subG1Laws) → P.j0 ≤ j → j ≤ P.j1 →
    ∫⁻ ξ, psRunBill P φ b i j ξ ∂iLaw (psLaws νA νB) ≤
      ENNReal.ofReal (2 * P.rate * ∫ ξ, ∑ n ∈ Finset.range (P.Nst j), psLive P φ i j ξ n ∂iLaw (psLaws νA νB))

/-- **Lemma "The telescoping sum"**: the decoded output of Theorem "The solve" is square integrable, its mean is within `c/K` of the exact
operation and its second moment about it is at most `c/K`, under every noise sequence of N3. -/
def PSTeleSpec : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (P : PSParams) (φ : E → ℝ) (b : E → ℝ≥0∞) (fs : ℝ) (i : PSIn E F) (N : NoiseSeq),
    P.Valid → P.Regime → Module.finrank ℝ E = P.d → PSHyp P φ b fs i → N ∈ noiseN3 →
    MemLp (psHat P φ i) 2 ((psSeedLaw P).prod (noiseOf N)) ∧
      ‖(∫ p, psHat P φ i p ∂(psSeedLaw P).prod (noiseOf N)) - psV P φ i‖ ≤ P.c / P.K ∧
      ∫ p, ‖psHat P φ i p - psV P φ i‖ ^ 2 ∂(psSeedLaw P).prod (noiseOf N) ≤ P.c / P.K

/-- The decoded bill is at most the per-play rate times the bound on the expected plays. -/
def PSTeleBillSpec : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (P : PSParams) (φ : E → ℝ) (b : E → ℝ≥0∞) (fs : ℝ) (i : PSIn E F) (N : NoiseSeq),
    P.Valid → P.Regime → Module.finrank ℝ E = P.d → Measurable b → PSHyp P φ b fs i → N ∈ noiseN3 →
    ∫⁻ p, psBillHat P φ b i p ∂(psSeedLaw P).prod (noiseOf N) ≤ ENNReal.ofReal (P.rate * P.playsBound)

/-- The projection of the run is measurable in the input of the solve and the point. -/
def PSProjMeasSpec : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (P : PSParams), P.Valid →
    Measurable fun p : PSIn E F × (E × ℝ) => psProj P p.1 p.2

/-- The machine of Theorem "The solve": at most `6 N_{j₁}` plays on every path; against the frame oracle `φ` under the noise
laws `N`, its output has the law of the decoded output and its expected bill is the mean of the decoded bill. -/
def PSMachineSpec : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (P : PSParams), P.Valid → P.Regime →
    ∃ Sv : Machine E (PSIn E F) E, Sv.bound ≤ 6 * P.Nst P.j1 ∧
      ∀ (φ : E → ℝ) (b : E → ℝ≥0∞) (i : PSIn E F) (N : NoiseSeq), Continuous φ → Measurable b →
        Sv.olawN N φ i = ((psSeedLaw P).prod (noiseOf N)).map (psHat P φ i) ∧
        Sv.ecostN N φ b i = ∫⁻ p, psBillHat P φ b i p ∂(psSeedLaw P).prod (noiseOf N)

/-- The output, the states and the alive indicators of a run are measurable in its inputs, for a continuous oracle at
an input with `|m| < C_E`. -/
def PSRunMeasSpec : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (P : PSParams) (φ : E → ℝ) (i : PSIn E F) (j : ℕ),
    P.Valid → Continuous φ → ‖i.1‖ < P.CE →
    Measurable (psRunOut P φ i j) ∧ ∀ n, Measurable (fun ξ => psState P φ i j ξ n) ∧
      Measurable (fun ξ => psLive P φ i j ξ n)

end BcoDim.Persp
