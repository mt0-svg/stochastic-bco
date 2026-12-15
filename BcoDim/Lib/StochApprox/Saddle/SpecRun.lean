/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.Saddle.SpecStep
public import BcoDim.Lib.StochApprox.SpecIChain

/-!
# One stopped run of the saddle-point iteration: statements

One run of the perspective solve (Procedure 6.1 of the paper) on abstract reads: from `x₀ = (0, λ, 0)`, while the
state is alive (`‖x - x₀‖_𝓜 ≤ 3Δ₀`), one read `r = est x ξ` with the step's input `ξ`, and the projected step
`sadStep` of the estimated operator `sadG`; a state that is not alive is frozen (the stop `τ`). The inputs of the steps
are independent, of laws `Q n` that may differ from step to step (`iChain`, `iLaw`). The output after `N` steps is
`Π_V p_N + Π_U a` if the run is alive at `N`, and `Π_U a` otherwise (`sadOut`).

`SadRunHyp` collects what the three lemmas below use, each a property of the projection, of the saddle point or of
one read at one state, so that the read lemmas (Lemma "One read", Lemma "Moments of the estimate") supply them:

* the projection: into the cone, Fejér in the block metric, not lowering `z`, measurable;
* the saddle point `x⋆ ∈ C × [0, 2]` with `ω ‖x - x⋆‖²_𝓜 ≤ ⟪F(x), x - x⋆⟫` on `C × [0, 2]` (`SadSpec`) and
  `‖x₀ - x⋆‖²_𝓜 ≤ Δ₀²` (`SadDistSpec`);
* at every alive state of `C × [0, 2]` and every step `n`, under `Q n`: the bias of the estimated operator in every
  direction `y`, `|E⟪g̃, y⟫ - ⟪F(x), y⟫| ≤ β ‖y‖_𝓜`; its second moment `E ‖g̃‖²_{𝓜⁻¹} ≤ V`; its almost sure bound
  `‖g̃‖²_{𝓜⁻¹} ≤ Γ²`; and the bias of the value read, `|E M̃ - M(w)| ≤ β_M`;
* Lemma CAP's conditions: `M̃ - B ≤ P'(2)` on every read, `P'(2) - P'(q) ≤ L_P (2 - q)` on `[0, 2]` and
  `η Z L_P ≤ σ` with `Z = λ + 3Δ₀`;
* the scalars: `ρ, σ, ω, λ, η, Δ₀ > 0`, `ω ≤ 1`, `η ω ≤ 1`.

The statements:

* `SadPathSpec`: every state of the run lies in `C × [0, 2]`.
* `SadMSSpec` (Lemma "Mean square of a run"): `E[‖x_n - x⋆‖²_𝓜 ; alive at n] ≤ e^{-ωηn} Δ₀² + ηV/ω + β²/ω²`.
* `SadExitSpec` (Lemma "Exit of a run", in Bernstein's form): with `a = η²V + 8ηβΔ₀`, `v = 128 η² V Δ₀² + 2 η⁴ Γ² V`,
  `c = 8 ηΓΔ₀ + η²Γ²`, `ηΓ ≤ Δ₀` and `Γ, V > 0`, the run is not alive at `N` with probability at most
  `e^{-λ'}` whenever `Δ₀² + N a + (2 N v λ')^{1/2} + c λ'/3 ≤ 4Δ₀²`. Proof: `exp(t ‖x - x⋆‖²_𝓜)` is a potential of rate
  `exp(t a + ψ_c(t) v)` by Bennett's one-step bound, and Chernoff's bound at Bernstein's level; at the parameters of
  Lemma "A run at level j", (X_j) gives the condition with `λ' = log(4Δ₀²/ε_j)`.
* `SadLevelSpec` (Lemma "Levels of a run", the per-step level): with `T = Σ_{i < N} 1{alive at i}`, `P ≥ 0` and
  `P'(q) ≤ ℓ₁ + ℓ₂ P(q)` on `[0, 2]`, `E T ≥ N/2`, `1/η ≤ N`, `0 ≤ ηΓ ≤ Δ₀`, `M` convex with gradient `gM` and
  `M(0) ≤ B`: `E Σ_{i < N} 1{alive at i} (M(w_i) - B) ≤ Λ E T`, with
  `Λ = β_M + ℓ₁ + ℓ₂ (ωZ + b + β) + 2ℓ₂Z₊ + 2σ(ω/λ + (b + β)/λ²) + 4σ/λ + 2ηVσ/λ³ + ηVσ^{1/2}/λ²`, by the
  summation by parts of (10') with `r_i = 2 - q_i`, the reciprocal step (12), and (11') with `z_T ≤ Z₊`.

Each `...Spec` is a closed statement, every variable bound; a proof file proves `theorem foo : FooSpec`.

Junk values: the reads are bounded on alive states (`‖g̃‖²_{𝓜⁻¹} ≤ Γ²`), so every integral of the hypotheses and
conclusions is of a bounded measurable function; `z⁻¹ • p` is read at `z ≥ λ > 0` on the cone.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Lib

section Defs

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The start `x₀ = (0, λ, 0)` of a run. -/
def sadStart (lam : ℝ) : E × ℝ × ℝ := (0, lam, 0)

/-- One transition of a run: the projected step from the read at an alive state, the state itself otherwise. -/
noncomputable def sadNext (U : Submodule ℝ E) [U.HasOrthogonalProjection] (proj : E × ℝ → E × ℝ)
    (est : E × ℝ × ℝ → Ξ → ℝ × E) (P dP : ℝ → ℝ) (B b ρ ω lam σ η Δ0 : ℝ) (a : E) (x : E × ℝ × ℝ) (ξ : Ξ) :
    E × ℝ × ℝ := by
  classical
  exact if sadNormSq U ρ σ (x - sadStart lam) ≤ (3 * Δ0) ^ 2 then
    sadStep U proj ρ σ η x (sadG U P dP B b ρ ω a x (est x ξ)) else x

/-- The output of a run at the state `x`: `Π_V p + Π_U a` if alive, `Π_U a` otherwise. -/
noncomputable def sadOut (U : Submodule ℝ E) [U.HasOrthogonalProjection] (ρ lam σ Δ0 : ℝ) (a : E)
    (x : E × ℝ × ℝ) : E := by
  classical
  exact if sadNormSq U ρ σ (x - sadStart lam) ≤ (3 * Δ0) ^ 2 then Uᗮ.starProjection x.1 + U.starProjection a
    else U.starProjection a

/-- The indicator of an alive state. -/
noncomputable def sadLive (U : Submodule ℝ E) [U.HasOrthogonalProjection] (ρ lam σ Δ0 : ℝ) (x : E × ℝ × ℝ) : ℝ := by
  classical
  exact if sadNormSq U ρ σ (x - sadStart lam) ≤ (3 * Δ0) ^ 2 then 1 else 0

end Defs

/-- The hypotheses of a run, at the saddle point `x⋆`, the reads `est`, the laws `Q`, and the constants
`β, V, Γ, β_M, L_P`. -/
structure SadRunHyp {E Ξ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]
    (U : Submodule ℝ E) (K : Set E) (proj : E × ℝ → E × ℝ) (est : E × ℝ × ℝ → Ξ → ℝ × E) (M : E → ℝ)
    (gM : E → E) (P dP : ℝ → ℝ) (B b ρ ω lam σ η Δ0 : ℝ) (a : E) (xs : E × ℝ × ℝ) (Q : ℕ → ProbabilityMeasure Ξ)
    (β V Γ βM LP : ℝ) : Prop where
  ρ_pos : 0 < ρ
  σ_pos : 0 < σ
  ω_pos : 0 < ω
  ω_le : ω ≤ 1
  lam_pos : 0 < lam
  η_pos : 0 < η
  ηω_le : η * ω ≤ 1
  Δ0_pos : 0 < Δ0
  β_nonneg : 0 ≤ β
  b_nonneg : 0 ≤ b
  proj_mem : ∀ y, proj y ∈ perspCone K lam
  proj_fejer : ∀ y, ∀ c ∈ perspCone K lam, sadBlockSq U ρ (proj y - c) ≤ sadBlockSq U ρ (y - c)
  proj_z : ∀ y, y.2 ≤ (proj y).2
  proj_meas : Measurable proj
  est_meas : Measurable fun p : (E × ℝ × ℝ) × Ξ => est p.1 p.2
  P_meas : Measurable P
  dP_meas : Measurable dP
  xs_mem : (xs.1, xs.2.1) ∈ perspCone K lam
  xs_q : xs.2.2 ∈ Set.Icc (0 : ℝ) 2
  xs_mono : ∀ x : E × ℝ × ℝ, (x.1, x.2.1) ∈ perspCone K lam → x.2.2 ∈ Set.Icc (0 : ℝ) 2 →
    ω * sadNormSq U ρ σ (x - xs) ≤ sadPair (sadF U M gM P dP B b ρ ω a x) (x - xs)
  xs_start : sadNormSq U ρ σ (sadStart lam - xs) ≤ Δ0 ^ 2
  bias : ∀ (n : ℕ) (x : E × ℝ × ℝ), (x.1, x.2.1) ∈ perspCone K lam → x.2.2 ∈ Set.Icc (0 : ℝ) 2 →
    sadNormSq U ρ σ (x - sadStart lam) ≤ (3 * Δ0) ^ 2 → ∀ y : E × ℝ × ℝ,
    |∫ ξ, sadPair (sadG U P dP B b ρ ω a x (est x ξ)) y ∂(Q n : Measure Ξ) -
      sadPair (sadF U M gM P dP B b ρ ω a x) y| ≤ β * √(sadNormSq U ρ σ y)
  second : ∀ (n : ℕ) (x : E × ℝ × ℝ), (x.1, x.2.1) ∈ perspCone K lam → x.2.2 ∈ Set.Icc (0 : ℝ) 2 →
    sadNormSq U ρ σ (x - sadStart lam) ≤ (3 * Δ0) ^ 2 →
    ∫ ξ, sadDualSq U ρ σ (sadG U P dP B b ρ ω a x (est x ξ)) ∂(Q n : Measure Ξ) ≤ V
  bound : ∀ x : E × ℝ × ℝ, (x.1, x.2.1) ∈ perspCone K lam → x.2.2 ∈ Set.Icc (0 : ℝ) 2 →
    sadNormSq U ρ σ (x - sadStart lam) ≤ (3 * Δ0) ^ 2 → ∀ ξ,
    sadDualSq U ρ σ (sadG U P dP B b ρ ω a x (est x ξ)) ≤ Γ ^ 2
  value_bias : ∀ (n : ℕ) (x : E × ℝ × ℝ), (x.1, x.2.1) ∈ perspCone K lam → x.2.2 ∈ Set.Icc (0 : ℝ) 2 →
    sadNormSq U ρ σ (x - sadStart lam) ≤ (3 * Δ0) ^ 2 →
    |∫ ξ, (est x ξ).1 ∂(Q n : Measure Ξ) - M (x.2.1⁻¹ • x.1)| ≤ βM
  read_cap : ∀ x ξ, (est x ξ).1 - B ≤ dP 2
  read_bdd : ∃ H : ℝ, ∀ x ξ, |(est x ξ).1 - B| ≤ H
  LP_nonneg : 0 ≤ LP
  cap_P : ∀ q ∈ Set.Icc (0 : ℝ) 2, dP 2 - dP q ≤ LP * (2 - q)
  cap_step : η * (lam + 3 * Δ0) * LP ≤ σ

/-- Every state of a run lies in `C × [0, 2]`. -/
def SadPathSpec : Prop :=
  ∀ (E Ξ : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace Ξ] (U : Submodule ℝ E) (K : Set E) (proj : E × ℝ → E × ℝ)
    (est : E × ℝ × ℝ → Ξ → ℝ × E) (M : E → ℝ) (gM : E → E) (P dP : ℝ → ℝ) (B b ρ ω lam σ η Δ0 : ℝ) (a : E)
    (xs : E × ℝ × ℝ) (Q : ℕ → ProbabilityMeasure Ξ) (β V Γ βM LP : ℝ),
    (0 : E) ∈ K → SadRunHyp U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP →
    ∀ (ξ : ℕ → Ξ) (n : ℕ),
      ((iChain (sadNext U proj est P dP B b ρ ω lam σ η Δ0 a) (sadStart lam) ξ n).1,
        (iChain (sadNext U proj est P dP B b ρ ω lam σ η Δ0 a) (sadStart lam) ξ n).2.1) ∈ perspCone K lam ∧
      (iChain (sadNext U proj est P dP B b ρ ω lam σ η Δ0 a) (sadStart lam) ξ n).2.2 ∈ Set.Icc (0 : ℝ) 2

/-- Lemma "Mean square of a run": the mean square distance to the saddle point on the alive event after `n` steps. -/
def SadMSSpec : Prop :=
  ∀ (E Ξ : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace Ξ] (U : Submodule ℝ E) (K : Set E) (proj : E × ℝ → E × ℝ)
    (est : E × ℝ × ℝ → Ξ → ℝ × E) (M : E → ℝ) (gM : E → E) (P dP : ℝ → ℝ) (B b ρ ω lam σ η Δ0 : ℝ) (a : E)
    (xs : E × ℝ × ℝ) (Q : ℕ → ProbabilityMeasure Ξ) (β V Γ βM LP : ℝ),
    (0 : E) ∈ K → SadRunHyp U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP → ∀ n : ℕ,
    ∫⁻ ξ, ENNReal.ofReal
        (sadLive U ρ lam σ Δ0 (iChain (sadNext U proj est P dP B b ρ ω lam σ η Δ0 a) (sadStart lam) ξ n) *
          sadNormSq U ρ σ (iChain (sadNext U proj est P dP B b ρ ω lam σ η Δ0 a) (sadStart lam) ξ n - xs))
        ∂iLaw Q ≤
      ENNReal.ofReal (Real.exp (-(ω * η * n)) * Δ0 ^ 2 + η * V / ω + β ^ 2 / ω ^ 2)

/-- Lemma "Exit of a run" in Bernstein's form: the run is not alive after `N` steps with probability at most `e^{-λ'}`. -/
def SadExitSpec : Prop :=
  ∀ (E Ξ : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace Ξ] (U : Submodule ℝ E) (K : Set E) (proj : E × ℝ → E × ℝ)
    (est : E × ℝ × ℝ → Ξ → ℝ × E) (M : E → ℝ) (gM : E → E) (P dP : ℝ → ℝ) (B b ρ ω lam σ η Δ0 : ℝ) (a : E)
    (xs : E × ℝ × ℝ) (Q : ℕ → ProbabilityMeasure Ξ) (β V Γ βM LP : ℝ) (N : ℕ) (lp : ℝ),
    (0 : E) ∈ K → SadRunHyp U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP →
    η * Γ ≤ Δ0 → 0 < Γ → 0 < V → 0 < lp →
    Δ0 ^ 2 + N * (η ^ 2 * V + 8 * η * β * Δ0) + √(2 * (N * (128 * η ^ 2 * V * Δ0 ^ 2 + 2 * η ^ 4 * Γ ^ 2 * V)) * lp) +
        (8 * η * Γ * Δ0 + η ^ 2 * Γ ^ 2) * lp / 3 ≤ 4 * Δ0 ^ 2 →
    iLaw Q {ξ | sadLive U ρ lam σ Δ0 (iChain (sadNext U proj est P dP B b ρ ω lam σ η Δ0 a) (sadStart lam) ξ N) = 0} ≤
      ENNReal.ofReal (Real.exp (-lp))

/-- Lemma "Levels of a run", the per-step level of a run: `E Σ_{i < N} 1{alive at i} (M(w_i) - B) ≤ Λ E T` with
`Λ = β_M + ℓ₁ + ℓ₂ (ωZ + b + β) + 2ℓ₂Z₊ + 2σ(ω/λ + (b + β)/λ²) + 4σ/λ + 2ηVσ/λ³ + ηVσ^{1/2}/λ²`, `Z = λ + 3Δ₀`,
`Z₊ = Z + Δ₀`, `T = Σ_{i < N} 1{alive at i}`. -/
def SadLevelSpec : Prop :=
  ∀ (E Ξ : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace Ξ] (U : Submodule ℝ E) (K : Set E) (proj : E × ℝ → E × ℝ)
    (est : E × ℝ × ℝ → Ξ → ℝ × E) (M : E → ℝ) (gM : E → E) (P dP : ℝ → ℝ) (B b ρ ω lam σ η Δ0 : ℝ) (a : E)
    (xs : E × ℝ × ℝ) (Q : ℕ → ProbabilityMeasure Ξ) (β V Γ βM LP : ℝ) (N : ℕ) (l1 l2 : ℝ),
    (0 : E) ∈ K → SadRunHyp U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP →
    Continuous M → (∀ w w', M w + ⟪gM w, w' - w⟫ ≤ M w') → M 0 ≤ B → η * Γ ≤ Δ0 → 0 ≤ Γ →
    (∀ q ∈ Set.Icc (0 : ℝ) 2, 0 ≤ P q) → 0 ≤ l2 → (∀ q ∈ Set.Icc (0 : ℝ) 2, dP q ≤ l1 + l2 * P q) →
    1 / η ≤ N →
    (N : ℝ) / 2 ≤ ∫ ξ, ∑ i ∈ Finset.range N,
      sadLive U ρ lam σ Δ0 (iChain (sadNext U proj est P dP B b ρ ω lam σ η Δ0 a) (sadStart lam) ξ i) ∂iLaw Q →
    ∫ ξ, ∑ i ∈ Finset.range N,
        sadLive U ρ lam σ Δ0 (iChain (sadNext U proj est P dP B b ρ ω lam σ η Δ0 a) (sadStart lam) ξ i) *
          (M ((iChain (sadNext U proj est P dP B b ρ ω lam σ η Δ0 a) (sadStart lam) ξ i).2.1⁻¹ •
            (iChain (sadNext U proj est P dP B b ρ ω lam σ η Δ0 a) (sadStart lam) ξ i).1) - B) ∂iLaw Q ≤
      (βM + l1 + l2 * (ω * (lam + 3 * Δ0) + b + β) + 2 * l2 * (lam + 4 * Δ0) +
          2 * σ * (ω / lam + (b + β) / lam ^ 2) + 4 * σ / lam + 2 * η * V * σ / lam ^ 3 +
          η * V * √σ / lam ^ 2) *
        ∫ ξ, ∑ i ∈ Finset.range N,
          sadLive U ρ lam σ Δ0 (iChain (sadNext U proj est P dP B b ρ ω lam σ η Δ0 a) (sadStart lam) ξ i) ∂iLaw Q

end BcoDim.Lib
