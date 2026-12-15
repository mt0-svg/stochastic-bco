/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.AntiConc.Lemma
public import BcoDim.Stage.N3.Couple
public import BcoDim.Lib.Probability.Moments.SpecMoment
public import BcoDim.Const.Mom

@[expose] public section

/-!
# Interface: item 3 of the stage at the moment `2q`

Item 3 of the calibrated stage at the moment `p = 2q` (the moment bound of the stage), in the Lean frame of the
stage under the class (N3): at fixed coins and noise, the stage and the chain with the exact gradient differ at a step
by `Φ - h' ξ`, where `Φ` is the difference of the exact drifts (`‖Φ‖ ≤ (1 - a) ‖d‖`, `a = 1/(2 T_B)`), `h' = h/(2B₀)` and
`ξ = Σ_{i<B₀} Y(W_i)` is a sum of `B₀` independent centred pair errors `Y = pairEst - ∇f`.

The moment bound of the stage goes through Lyapunov's inequality and the least constants of the Lp bound of the
finite-difference coupling and of the batch moment bound. The Lean proof uses a weighted Young inequality instead,
pathwise (`x^{2q-k} y^k ≤ θ x^{2q} + θ^{1-q} y^{2q}` for `2 ≤ k ≤ 2q`, `0 < θ ≤ 1`), so that every recursion is linear
and no moment of order below `2q` is needed; the constants are explicit functions of `q` (larger than those least
constants, which only moves the threshold in `n`):

* `cLip r = 2 e^{1/2} (2r)!`: a centred `K`-Lipschitz function `F` of a standard Gaussian has `E F^{2r} ≤ cLip r K^{2r}`
  (`GaussLipMomSpec`, from the sub-Gaussian bound of the moment generating function);
* `cNorm r = 4^r (1 + cLip r)`: `E ‖W‖^{2r} ≤ cNorm r n^r` (`GaussNormMomSpec`, `‖W‖ ≤ n^{1/2} + |‖W‖ - E ‖W‖|`);
* `cPair q = 4^q (cLip (2q) + cNorm (2q) + 1)`: the pair error of an `L`-Lipschitz loss has
  `E ‖Y‖^{2q} ≤ cPair q (L² n)^q` (`PairMomSpec`);
* `cBatch q = (2·4^q/q)^q`: a sum of `B` independent centred copies has `E ‖Σ Y_i‖^{2q} ≤ cBatch q B^q E ‖Y‖^{2q}`
  bound (`BatchMomSpec`, the induction of the batch moment bound with Young's weight `θ_j = q/(2·4^q j)`);
* `momK q = 2 (4^q)^q cBatch q cPair q / 24^q`: the second-half means differ with `E ‖Δ‖^{2q} ≤ momK q m₃^{2q}`,
  `m₃ = (75 C_L² η γ)^{1/2}` (Young's weight `θ = a/4^q` in the chain, then the coupling at the exponent `2q`).

`CStepHypR r` and `CoupleRSpec`: the coupling of `N3.Couple` at the exponent `r ≥ 1` (one step brings
`E ‖x' - x̃'‖^r` to at most `ρ ‖x - x̃‖^r + c_k`; the second-half means over `m ≤ 2b` steps are then within
`Σ_{j<m} c_j/((1 - ρ) b)` in `r`-th mean).

Junk values: `2q - k`, `q - 1` are read at `2 ≤ k ≤ 2q`, `1 ≤ q`; `cBatch 0` divides by zero and is never read (`1 ≤ q`).
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage.Mom

open BcoDim BcoDim.Count BcoDim.Stage BcoDim.Stage.N3

/-- A centred `K`-Lipschitz function of a standard Gaussian has `E F^{2r} ≤ cLip r K^{2r}`. -/
def GaussLipMomSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (F : E → ℝ) (K : ℝ) (r : ℕ), 0 < K → (∀ x y, |F x - F y| ≤ K * ‖x - y‖) →
    ∫ x, F x ∂stdGaussian E = 0 →
    Integrable (fun x => F x ^ (2 * r)) (stdGaussian E) ∧
      ∫ x, F x ^ (2 * r) ∂stdGaussian E ≤ cLip r * K ^ (2 * r)

/-- The norm of a standard Gaussian of dimension `n ≥ 1` has `E ‖W‖^{2r} ≤ cNorm r n^r`. -/
def GaussNormMomSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (r : ℕ), 1 ≤ Module.finrank ℝ E →
    Integrable (fun x : E => ‖x‖ ^ (2 * r)) (stdGaussian E) ∧
      ∫ x, ‖x‖ ^ (2 * r) ∂stdGaussian E ≤ cNorm r * (Module.finrank ℝ E : ℝ) ^ r

/-- The error of one antithetic pair of an `L`-Lipschitz loss has `E ‖Y‖^{2q} ≤ cPair q (L² n)^q`. -/
def PairMomSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (P : OctParams) (φ : E → ℝ) (L : ℝ) (q : ℕ) (y : E), 0 < L →
    (∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) → 0 < P.s → 1 ≤ Module.finrank ℝ E →
    Integrable (fun W => ‖pairEst P φ y W - steinGrad φ P.s y‖ ^ (2 * q)) (stdGaussian E) ∧
      ∫ W, ‖pairEst P φ y W - steinGrad φ P.s y‖ ^ (2 * q) ∂stdGaussian E ≤
        cPair q * (L ^ 2 * Module.finrank ℝ E) ^ q

/-- A sum of `B` independent copies of a centred vector `Y` with `E ‖Y‖^{2q} ≤ M` has
`E ‖Σ Y_i‖^{2q} ≤ cBatch q B^q M`. -/
def BatchMomSpec : Prop :=
  ∀ (α : Type) [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (Y : α → E) (q B : ℕ)
    (M : ℝ), 1 ≤ q → Measurable Y → Integrable Y ν → ∫ a, Y a ∂ν = 0 →
    Integrable (fun a => ‖Y a‖ ^ (2 * q)) ν → ∫ a, ‖Y a‖ ^ (2 * q) ∂ν ≤ M →
    Integrable (fun w : Fin B → α => ‖∑ i, Y (w i)‖ ^ (2 * q)) (Measure.pi fun _ : Fin B => ν) ∧
      ∫ w, ‖∑ i, Y (w i)‖ ^ (2 * q) ∂(Measure.pi fun _ : Fin B => ν) ≤ cBatch q * (B : ℝ) ^ q * M

/-- The hypothesis on one step at the exponent `r`: from two states with the same centre, the `r`-th mean of the gap
of the new points is at most `ρ ‖x - x'‖^r + c_k` under the law `μ k` of step `k`. -/
def CStepHypR {E : Type} [NormedAddCommGroup E] {Ξ : Type} [MeasurableSpace Ξ] (r : ℕ)
    (X X' : StState E → Ξ → E) (μ : ℕ → Measure Ξ) (ρ : ℝ) (c : ℕ → ℝ) : Prop :=
  ∀ (k : ℕ) (q q' : StState E), q.1 = q'.1 →
    ∫⁻ ξ, ENNReal.ofReal (‖X q ξ - X' q' ξ‖ ^ r) ∂μ k ≤ ENNReal.ofReal (ρ * ‖q.2.1 - q'.2.1‖ ^ r + c k)

/-- The coupling at the exponent `r ≥ 1`: the second-half means of two coupled chains of `m ≤ 2b` steps from
`(y, 0, 0, 0)` have `E ‖S_m/b - S'_m/b‖^r ≤ Σ_{j<m} c_j/((1 - ρ) b)`. -/
def CoupleRSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (Ξ : Type) [MeasurableSpace Ξ] (r b : ℕ) (X X' : StState E → Ξ → E) (μ : ℕ → Measure Ξ)
    [∀ k, IsProbabilityMeasure (μ k)] (ρ : ℝ) (c : ℕ → ℝ), 1 ≤ r →
    Measurable (fun p : StState E × Ξ => X p.1 p.2) → Measurable (fun p : StState E × Ξ => X' p.1 p.2) →
    0 ≤ ρ → ρ < 1 → (∀ k, 0 ≤ c k) → CStepHypR r X X' μ ρ c → 0 < b → ∀ (y : E) (m : ℕ), m ≤ 2 * b →
    ∫⁻ ω, ENNReal.ofReal (‖(b : ℝ)⁻¹ • (pathMap (cStep b X) m (stageInit y) ω).2.2.1 -
        (b : ℝ)⁻¹ • (pathMap (cStep b X') m (stageInit y) ω).2.2.1‖ ^ r) ∂(Measure.pi fun k : Fin m => μ k) ≤
      ENNReal.ofReal ((∑ j ∈ Finset.range m, c j) / ((1 - ρ) * b))

end BcoDim.Stage.Mom
