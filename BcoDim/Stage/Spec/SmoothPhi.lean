/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Defs
public import BcoDim.Count.Smooth

@[expose] public section

/-!
# Interface: Lemma 4.2 of the paper

Lemma 4.2 of the paper, as the hypothesis of the accelerated method of Section "The accelerated method" of version 1.2 of the paper uses it.
For `f̂` convex, `(5/2) C_L n^{-1/2}`-Lipschitz and at
least `f⋆`, with `ν = G/(4 C₀ n)` and `γ = R²/G`, the free energy `Φ = freeEnergy f̂ ν γ` and the Gibbs mean
`m = gibbsMean f̂ ν γ` of Count/Defs.lean satisfy:

* convexity and smoothness: `Φ` is convex and `1/γ`-smooth with gradient `-m/γ` (`FirstOrder Φ (-(1/γ) m) (1/γ)`, the two
  first-order inequalities of Count/Smooth.lean), and `Φ ≥ f⋆`; the bound `(γ/2)‖∇Φ‖² ≤ Φ - f⋆` follows from the smoothness
  (`FirstOrder.sq_norm_le`);
* the bounds on `Φ`: `f̂(c + m(c)) ≤ Φ(c) ≤ f̂(c) + G/50` when `C₀ ≥ 25 log₊(250 C_L R/(G √n))`;
* the mean bound: `‖m(c)‖² ≤ R²/(2C₀) + 4γ(Φ(c) - f⋆)`.

The accelerated method of Section "The accelerated method" of version 1.2 of the paper reads the lemma at `f̂ = smoothed φ s` for the loss `φ` of the octave.

Junk values: under the hypotheses `ν > 0`, `γ > 0`, and the integrand `e^{-f̂(c+x)/ν}` lies in `(0, e^{-f⋆/ν}]`, so the
partition function is a positive finite integral and the logarithm and the inverse read true values; the Gibbs mean
integrates `x` times a bounded function against a Gaussian law, which is integrable. The condition on `C₀` is stated
with `log`, together with `C₀ ≥ 25`, which is the `log₊` form.
-/

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Count

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The conclusions of Lemma 4.2 of the paper for one function `fh` (`f̂`) and one lower bound `ψs` (`f⋆`). -/
structure SmoothPhiAt (P : OctParams) (fh : E → ℝ) (ψs : ℝ) : Prop where
  /-- Convexity and smoothness: convex, `1/γ`-smooth, gradient `-m/γ`. -/
  firstOrder : FirstOrder (freeEnergy fh P.ν P.γ) (fun c => -(1 / P.γ) • gibbsMean fh P.ν P.γ c) (1 / P.γ)
  /-- `Φ ≥ f⋆`. -/
  lower : ∀ c, ψs ≤ freeEnergy fh P.ν P.γ c
  /-- `f̂(c + m(c)) ≤ Φ(c)`. -/
  mean_le : ∀ c, fh (c + gibbsMean fh P.ν P.γ c) ≤ freeEnergy fh P.ν P.γ c
  /-- `Φ(c) ≤ f̂(c) + G/50`. -/
  le_add : ∀ c, freeEnergy fh P.ν P.γ c ≤ fh c + P.G / 50
  /-- The mean bound: `‖m(c)‖² ≤ R²/(2C₀) + 4γ(Φ(c) - f⋆)`. -/
  mean_sq : ∀ c, ‖gibbsMean fh P.ν P.γ c‖ ^ 2 ≤ P.R ^ 2 / (2 * P.C0) + 4 * P.γ * (freeEnergy fh P.ν P.γ c - ψs)

end

/-- Lemma 4.2 of the paper. -/
def LemmaSmoothPhi : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (P : OctParams) (fh : E → ℝ) (ψs : ℝ),
    Module.finrank ℝ E = P.n → 1 ≤ P.n → 0 < P.G → 0 < P.R → 0 < P.CL → 25 ≤ P.C0 →
    25 * Real.log (250 * P.CL * P.R / (P.G * Real.sqrt P.n)) ≤ P.C0 →
    ConvexOn ℝ Set.univ fh → (∀ x y, |fh x - fh y| ≤ 5 / 2 * P.CL / Real.sqrt P.n * ‖x - y‖) →
    (∀ x, ψs ≤ fh x) → SmoothPhiAt P fh ψs

end BcoDim.Count
