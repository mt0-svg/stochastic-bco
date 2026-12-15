/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Spec.Read
public import BcoDim.Lib.StochApprox.Saddle.SpecRun

/-!
# Interface: one run of the perspective solve (Lemma "Moments of the estimate", RUN and Lemma "Levels of a run" at the solve's parameters)

The run of Procedure 6.1 of the paper at level `j` for the input `i = (m, L, f_ref, a, s)`: the abstract run of
`BcoDim.Lib.StochApprox.Saddle.SpecRun` with `U = span s`, the cut `psCut`, the projection `psProj` (the exact projection
on the cone when `|m| < C_E`, the identity otherwise, which no admissible input meets), the read `psEst` (the screened
read `psRead` at `w = p/z`), the penalty `q²/2 + q^ℓ` with its derivative `psDP`, and the step `η_j`. The inputs of
its steps have laws `psStepLaw (νA n) (νB n)` with `νA n`, `νB n` `1`-subgaussian (the two rounds of each step).

* `PSLevelsSpec` (the monotonicity part of Lemma "The telescoping sum"): under `Regime`, every level `j₀ ≤ j ≤ j₁` satisfies
  (C_j), (G_j), (X_j), (D_j) and (B_j): `η_j Z (1 + ℓ² H₁) ≤ c_σ λ³`, `η_j Γ ≤ Δ₀`,
  `L_j (17 ε_j L_j + 16 η_j Γ Δ₀ + η_j² Γ²) ≤ Δ₀²`, `ε_j L_j/4 + 9 β Δ₀ L_j/ω ≤ Δ₀²`, `β² ≤ ω² ε_j/4`; and
  `ε_j ≤ 1/K`.
* `PSRunHypSpec` (Lemma "Moments of the estimate", SAD, CAP and PROJ at the solve's parameters): under (S1) to (S7) and (C_j), the
  run at level `j` meets `SadRunHyp` with the constants `β`, `V`, `Γ`, `β_M` of `PSParams` and `L_P = 1 + ℓ² H₁`,
  at a saddle point `x⋆` whose `(p, z)` part is the minimiser `perspMin` of problem (1).
* `PSRunSpec` (Lemma "A run at level j"): at a level `j₀ ≤ j ≤ j₁`, under `Regime`, after `N_j` steps,
  `E |v_j - v|² ≤ ε_j` with `v = psV` and the output `v_j = sadOut` of the run, and the run is not alive at `N_j`
  with probability at most `ε_j/(4Δ₀²)`.
* `PSRunLevelSpec` (Lemma "Levels of a run" at the solve's parameters): at a level `j₀ ≤ j ≤ j₁`, under `Regime`, with
  `T_j = Σ_{i < N_j} 1{alive at i}`, `E T_j ≥ N_j/2` and `E Σ_{i < N_j} 1{alive at i} (M(w_i) - B) ≤ (4 + 3ℓZ₊) E T_j`.

Junk values: `‖m‖ < C_E` selects the projection, and every admissible input has `‖m‖ ≤ C_m < C_E`; the natural
exponent `ℓ - 1` of `psDP` is read at `ℓ ≥ 2`.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp

section Defs

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The derivative of the penalty, `P'(q) = q + ℓ q^{ℓ - 1}`. -/
noncomputable def psDP (P : PSParams) (q : ℝ) : ℝ := q + P.ell * q ^ (P.ell - 1)

/-- The projection of the run: the exact projection on the cone of the input's cut when `|m| < C_E`, the identity
otherwise. -/
noncomputable def psProj (P : PSParams) (i : PSIn E F) (y : E × ℝ) : E × ℝ := by
  classical
  exact if ‖i.1‖ < P.CE then sadProj (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) P.ρ P.lam y else y

/-- The read of the run at the state `x`: the screened read at `w = p/z`. -/
noncomputable def psEst (P : PSParams) (φ : E → ℝ) (i : PSIn E F) (x : E × ℝ × ℝ) (ξ : E × ℝ × ℝ) : ℝ × E :=
  psRead P φ i.2.2.1 i.2.2.2.2 (x.2.1⁻¹ • x.1) ξ

/-- One transition of the run at level `j`. -/
noncomputable def psNext (P : PSParams) (φ : E → ℝ) (i : PSIn E F) (j : ℕ) (x : E × ℝ × ℝ) (ξ : E × ℝ × ℝ) :
    E × ℝ × ℝ :=
  sadNext (Submodule.span ℝ {i.2.2.2.2}) (psProj P i) (psEst P φ i) P.pen (psDP P) P.B P.b P.ρ P.ω P.lam P.σ
    (P.η j) P.Δ0 i.2.2.2.1 x ξ

/-- The state of the run at level `j` after `n` steps, on the inputs `ξ`. -/
noncomputable def psState (P : PSParams) (φ : E → ℝ) (i : PSIn E F) (j : ℕ) (ξ : ℕ → E × ℝ × ℝ) (n : ℕ) :
    E × ℝ × ℝ :=
  iChain (psNext P φ i j) (sadStart P.lam) ξ n

/-- The output of the run at level `j` on the inputs `ξ`, after `N_j` steps. -/
noncomputable def psRunOut (P : PSParams) (φ : E → ℝ) (i : PSIn E F) (j : ℕ) (ξ : ℕ → E × ℝ × ℝ) : E :=
  sadOut (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.lam P.σ P.Δ0 i.2.2.2.1 (psState P φ i j ξ (P.Nst j))

/-- The indicator that the run at level `j` is alive after `n` steps. -/
noncomputable def psLive (P : PSParams) (φ : E → ℝ) (i : PSIn E F) (j : ℕ) (ξ : ℕ → E × ℝ × ℝ) (n : ℕ) : ℝ :=
  sadLive (Submodule.span ℝ {i.2.2.2.2}) P.ρ P.lam P.σ P.Δ0 (psState P φ i j ξ n)

/-- The step laws of a run: a Gaussian direction and the noises of the two rounds of each step. -/
noncomputable def psLaws (νA νB : ℕ → ProbabilityMeasure ℝ) : ℕ → ProbabilityMeasure (E × ℝ × ℝ) :=
  fun n => ⟨psStepLaw (νA n) (νB n), by unfold psStepLaw; infer_instance⟩

end Defs

/-- The conditions of the levels `j₀ ≤ j ≤ j₁` under the regime, and `ε_j ≤ 1/K` there. -/
def PSLevelsSpec : Prop :=
  ∀ (P : PSParams), P.Valid → P.Regime → ∀ j : ℕ, P.j0 ≤ j → j ≤ P.j1 →
    P.η j * P.Z * (1 + (P.ell : ℝ) ^ 2 * P.H1) ≤ P.cσ * P.lam ^ 3 ∧ P.η j * P.Γ ≤ P.Δ0 ∧
    P.Lg j * (17 * P.ε j * P.Lg j + 16 * P.η j * P.Γ * P.Δ0 + P.η j ^ 2 * P.Γ ^ 2) ≤ P.Δ0 ^ 2 ∧
    P.ε j * P.Lg j / 4 + 9 * P.β * P.Δ0 * P.Lg j / P.ω ≤ P.Δ0 ^ 2 ∧ P.β ^ 2 ≤ P.ω ^ 2 * P.ε j / 4 ∧
    P.ε j ≤ 1 / (P.K : ℝ)

/-- Lemma "Moments of the estimate", SAD, CAP and PROJ at the solve's parameters: the run at a level satisfying (C_j) meets
`SadRunHyp`, at a saddle point whose `(p, z)` part is the minimiser of problem (1). -/
def PSRunHypSpec : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (P : PSParams) (φ : E → ℝ) (b : E → ℝ≥0∞) (fs : ℝ) (i : PSIn E F) (j : ℕ)
    (νA νB : ℕ → ProbabilityMeasure ℝ),
    P.Valid → Module.finrank ℝ E = P.d → PSHyp P φ b fs i → (∀ n, νA n ∈ subG1Laws) → (∀ n, νB n ∈ subG1Laws) →
    P.η j * P.Z * (1 + (P.ell : ℝ) ^ 2 * P.H1) ≤ P.cσ * P.lam ^ 3 →
    ∃ xs : E × ℝ × ℝ,
      (xs.1, xs.2.1) = perspMin (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) (psM P φ i.2.2.1) P.pen P.B P.b
        P.ρ P.ω P.lam i.2.2.2.1 ∧
      SadRunHyp (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) (psProj P i) (psEst P φ i) (psM P φ i.2.2.1)
        (psGM P φ) P.pen (psDP P) P.B P.b P.ρ P.ω P.lam P.σ (P.η j) P.Δ0 i.2.2.2.1 xs (psLaws νA νB) P.β P.V P.Γ
        P.βM (1 + (P.ell : ℝ) ^ 2 * P.H1)

/-- Lemma "A run at level j" at a level `j₀ ≤ j ≤ j₁`: the output's mean square error is at most `ε_j`, and the run is not alive at
`N_j` with probability at most `ε_j/(4Δ₀²)`. -/
def PSRunSpec : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (P : PSParams) (φ : E → ℝ) (b : E → ℝ≥0∞) (fs : ℝ) (i : PSIn E F) (j : ℕ)
    (νA νB : ℕ → ProbabilityMeasure ℝ),
    P.Valid → P.Regime → Module.finrank ℝ E = P.d → PSHyp P φ b fs i → (∀ n, νA n ∈ subG1Laws) →
    (∀ n, νB n ∈ subG1Laws) → P.j0 ≤ j → j ≤ P.j1 →
    ∫⁻ ξ, ENNReal.ofReal (‖psRunOut P φ i j ξ - psV P φ i‖ ^ 2) ∂iLaw (psLaws νA νB) ≤ ENNReal.ofReal (P.ε j) ∧
      iLaw (psLaws νA νB) {ξ | psLive P φ i j ξ (P.Nst j) = 0} ≤ ENNReal.ofReal (P.ε j / (4 * P.Δ0 ^ 2))

/-- Lemma "Levels of a run" at a level `j₀ ≤ j ≤ j₁`: the run is alive for at least `N_j/2` steps in mean, and the levels of
its reads exceed `B` by at most `4 + 3 ℓ Z₊` a step in mean. -/
def PSRunLevelSpec : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (P : PSParams) (φ : E → ℝ) (b : E → ℝ≥0∞) (fs : ℝ) (i : PSIn E F) (j : ℕ)
    (νA νB : ℕ → ProbabilityMeasure ℝ),
    P.Valid → P.Regime → Module.finrank ℝ E = P.d → PSHyp P φ b fs i → (∀ n, νA n ∈ subG1Laws) →
    (∀ n, νB n ∈ subG1Laws) → P.j0 ≤ j → j ≤ P.j1 →
    (P.Nst j : ℝ) / 2 ≤ ∫ ξ, ∑ n ∈ Finset.range (P.Nst j), psLive P φ i j ξ n ∂iLaw (psLaws νA νB) ∧
    ∫ ξ, ∑ n ∈ Finset.range (P.Nst j), psLive P φ i j ξ n *
        (psM P φ i.2.2.1 ((psState P φ i j ξ n).2.1⁻¹ • (psState P φ i j ξ n).1) - P.B) ∂iLaw (psLaws νA νB) ≤
      (4 + 3 * P.ell * P.Zp) * ∫ ξ, ∑ n ∈ Finset.range (P.Nst j), psLive P φ i j ξ n ∂iLaw (psLaws νA νB)

end BcoDim.Persp
