/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Solve.Spec
public import BcoDim.Stage.AntiConc.Gradient

/-!
# Interface: the oracle (O) of the solve, an antithetic pair, and the solve that uses it

The oracle of the solve, the oracle lemma, and the solve in the run per input. At the query `z` of the solve's variables
`E`, the oracle draws one standard Gaussian direction `W` of the frame `F`, plays the frame points `q (i, z) + s W` and
`q (i, z) - s W`, and returns `c (H₀ - H₁) T_i W` from its two observations `H₀`, `H₁`: a fixed schedule of two reads
(`fixedRead`), the form `LemmaSolveN` takes. For the solve in the run: `s = 1/2`; `q (i, z) = q₀ + A z` with
`q₀ = o + λ' ĉ/ε`, `A = λ' B` and `B (x, ω) = x + ε^{-1/2} ω` for `z = (x, ω)`; `T_i = A^* = λ' B^*`,
`B^* u = (Π_{S^⊥} u, ε^{-1/2} Π_S u)`; and `c = κ_f/λ'²`, so that `c T_i = (τ₀/(C_B h)) B^*` is the record's read-out
(`κ_f/λ' = τ₀/(C_B h)`) and `ψ_i z = 2 s c F_{1/2}(q (i, z))` is the peel's `ψ̂_k` up to an additive constant.

* `OracleAntiSpec`: under every noise of the class N3 the estimate is square integrable, of mean
  `2 s c T_i ∇F_s(q (i, z))` (Stein's identity on both reads: `F_s = smoothed φ_i s`, `φ_i = φ ∘ fr i`), of second
  moment at most `c² (12 e s² Λ² + 2) E ‖T_i W‖²` for `φ_i` `Λ`-Lipschitz, and its two plays are billed
  `2 G_b (F_s(q (i, z)) - f⋆)` when a play at `x` is billed `G_b (φ_i x - f⋆)`. The read difference
  `φ_i(y + sW) - φ_i(y - sW)` is odd in `W`, hence centred, and `2 s Λ`-Lipschitz, so its fourth moment is at most
  `3 e² (2 s Λ)⁴` (`integral_pow_four_le_of_lip`), which with `E ⟪u, W⟫⁴ = 3 ‖u‖⁴` bounds every directional term
  `E (φ_i(y + sW) - φ_i(y - sW))² ⟪u, W⟫²` by `3 e (2 s Λ)² ‖u‖²`; the noise difference adds `E (ζ₀ - ζ₁)² ≤ 2`. The
  record's `4 Λ² (n + 1)` uses `E g⁴ ≤ 16 Λ⁴` from the sharp Gaussian tail; here `12 e s² Λ² = 3 e Λ²` at `s = 1/2`,
  and `E ‖T_i W‖²` is the squared Hilbert-Schmidt norm of `T_i`, `λ'² (n - r + r/ε)` for the solve in the run
  (`r = dim S`).
* `OracleAntiGradSpec`: when `T` is the adjoint of `A`, the mean is the gradient of the convex
  `z ↦ 2 s c F_s(q₀ + A z)` (`c ≥ 0`, `φ` convex): the subgradient inequality that `LemmaSolveN` asks of `(ψ, g)`.
* `SolveBSpec`: `LemmaSolveN` run with this oracle, per input; its bill is `solveBill` at the level
  `2 G_b (F_s(q₀ i + A_i (Y i)) - f⋆)` of the exact solution and the slope `G_b/(s c)`.

Junk values: `steinGrad` divides by `s > 0` and `SolveBSpec` by `s c > 0`; `smoothed` and `steinGrad` integrate
functions of linear growth, and `E ‖T_i W‖²` a quadratic form, all integrable under the standard Gaussian; the noises'
moments come from the class N3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib.Bandit BcoDim.Count BcoDim.Stage

namespace BcoDim.Solve

section Machine

variable {X ι E F : Type} [MeasurableSpace X] [MeasurableSpace ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
  [BorelSpace F]

/-- The plays of the antithetic pair at the query `(i, z)` from the direction `W`: `fr i (q (i, z) + s W)`, then
`fr i (q (i, z) - s W)`. -/
noncomputable def antiPt (fr : ι → F → X) (q : ι × E → F) (s : ℝ) (t : ℕ) (p : (ι × E) × F) : X :=
  fr p.1.1 (q p.1 + (if t = 0 then s else -s) • p.2)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
theorem measurable_antiPt [SecondCountableTopology F] {fr : ι → F → X}
    (hfr : Measurable fun p : ι × F => fr p.1 p.2) {q : ι × E → F} (hq : Measurable q) (s : ℝ) (t : ℕ) :
    Measurable (antiPt fr q s t) := by
  unfold antiPt
  exact hfr.comp ((measurable_fst.comp measurable_fst).prodMk
    ((hq.comp measurable_fst).add (measurable_snd.const_smul _)))

/-- The estimate from the two observations: `c (H 0 - H 1) T_i W`. -/
noncomputable def antiOut (T : ι → F →L[ℝ] E) (c : ℝ) (p : (ι × E) × F) (H : ℕ → ℝ) : E :=
  (c * (H 0 - H 1)) • T p.1.1 p.2

omit [BorelSpace F] in
theorem measurable_antiOut {T : ι → F →L[ℝ] E} (hT : Measurable fun p : ι × F => T p.1 p.2) (c : ℝ) :
    Measurable fun p : ((ι × E) × F) × (ℕ → ℝ) => antiOut T c p.1 p.2 := by
  unfold antiOut
  exact (measurable_const.mul (((measurable_pi_apply 0).comp measurable_snd).sub
    ((measurable_pi_apply 1).comp measurable_snd))).smul
    (hT.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)))

variable [FiniteDimensional ℝ F]

/-- The oracle (O) of the solve: the antithetic pair at the scale `s` in the frame `fr`, read out by `c T_i`. -/
noncomputable def antiRead [SecondCountableTopology F] (fr : ι → F → X)
    (hfr : Measurable fun p : ι × F => fr p.1 p.2) (q : ι × E → F) (hq : Measurable q) (s : ℝ)
    (T : ι → F →L[ℝ] E) (hT : Measurable fun p : ι × F => T p.1 p.2) (c : ℝ) : Machine X (ι × E) E :=
  fixedRead (stdGaussian F) 2 (measurable_antiPt hfr hq s) (measurable_antiOut hT c)

end Machine

/-- The estimate as a function of the direction `W` and the two noises `(ζ₀, ζ₁)`:
`c (φ(y + sW) + ζ₀ - (φ(y - sW) + ζ₁)) T W`. -/
noncomputable def antiVal {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (φ : F → ℝ) (s : ℝ) (y : F) (c : ℝ) (T : F →L[ℝ] E) (p : F × (ℝ × ℝ)) : E :=
  (c * (φ (y + s • p.1) + p.2.1 - (φ (y - s • p.1) + p.2.2))) • T p.1

/-- The oracle lemma (O): under every noise of the class N3, at the admissible inputs, the
antithetic pair is square integrable, of mean `2 s c T_i ∇F_s(q (i, z))`, of second moment at most
`c² (12 e s² Λ² + 2) E ‖T_i W‖² ≤ ν₂²`, and of bill at most `β i z ≥ 2 G_b (F_s(q (i, z)) - f⋆)`. -/
def OracleAntiSpec : Prop :=
  ∀ (X ι E F : Type) [MeasurableSpace X] [MeasurableSpace ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (fr : ι → F → X) (hfr : Measurable fun p : ι × F => fr p.1 p.2) (q : ι × E → F) (hq : Measurable q)
    (T : ι → F →L[ℝ] E) (hT : Measurable fun p : ι × F => T p.1 p.2) (s c Λ Gb fstar ν₂ : ℝ) (φ : X → ℝ)
    (b : X → ℝ≥0∞) (adm : Set ι) (β : ι → E → ℝ),
    0 < s → 0 ≤ Λ → 0 ≤ Gb → Measurable φ → Measurable b →
    (∀ i ∈ adm, ∀ x y, |φ (fr i x) - φ (fr i y)| ≤ Λ * ‖x - y‖) →
    (∀ i ∈ adm, ∀ x, fstar ≤ φ (fr i x)) →
    (∀ i ∈ adm, ∀ x, b (fr i x) ≤ ENNReal.ofReal (Gb * (φ (fr i x) - fstar))) →
    (∀ i ∈ adm, c ^ 2 * (12 * Real.exp 1 * s ^ 2 * Λ ^ 2 + 2) * ∫ w, ‖T i w‖ ^ 2 ∂stdGaussian F ≤ ν₂ ^ 2) →
    (∀ i ∈ adm, ∀ z, 2 * Gb * (smoothed (fun x => φ (fr i x)) s (q (i, z)) - fstar) ≤ β i z) →
    OracleSpecN ν₂ φ b (antiRead fr hfr q hq s T hT c) adm
      (fun i z => (2 * s * c) • T i (steinGrad (fun x => φ (fr i x)) s (q (i, z)))) β

/-- The mean of the oracle at a query of the affine `q₀ + A z`, read out by the adjoint `T` of `A`, is the gradient of
the convex `z ↦ 2 s c F_s(q₀ + A z)` (`φ` convex and `Λ`-Lipschitz, `c ≥ 0`). -/
def OracleAntiGradSpec : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (φ : F → ℝ) (q₀ : F) (A : E →L[ℝ] F) (T : F →L[ℝ] E) (s c Λ : ℝ),
    0 < s → 0 ≤ c → 0 ≤ Λ → (∀ x y, |φ x - φ y| ≤ Λ * ‖x - y‖) → ConvexOn ℝ Set.univ φ →
    (∀ u v, ⟪T u, v⟫ = ⟪u, A v⟫) →
    ∀ y z, 2 * s * c * smoothed φ s (q₀ + A y) + ⟪(2 * s * c) • T (steinGrad φ s (q₀ + A y)), z - y⟫ ≤
      2 * s * c * smoothed φ s (q₀ + A z)


/-- The solve in the run per input, as a machine: the solve proposition (`LemmaSolveN`) with the antithetic
oracle `antiRead` on `ψ_i z = 2 s c F_s(q₀ i + A_i z)`. The machine is fixed before the loss. At the admissible
inputs where `φ ∘ fr i` is convex, `Λ`-Lipschitz and at least `f⋆`, a play at `fr i x` is billed at most
`G_b (φ (fr i x) - f⋆)`, `T_i` is the adjoint of `A_i`, the oracle's second moment bound
`c² (12 e s² Λ² + 2) E ‖T_i W‖²` is at most `2 ν²`, `Y i` is the proximal point of `a i` for `ψ_i`, `‖a i‖ ≤ a_max`
and `‖Y i‖ ≤ ρ_v`, the output satisfies `SolveOut` about `Y i` and the bill is `solveBill` at the level
`2 G_b (F_s(q₀ i + A_i (Y i)) - f⋆)` and the slope `G_b/(s c)`. -/
def SolveBSpec : Prop :=
  ∀ (X ι E F : Type) [MeasurableSpace X] [Inhabited X] [MeasurableSpace ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (V : SolveParams),
    V.Valid → 37 ≤ V.svA ^ 2 → 1 + V.svA ≤ V.svB →
    ∀ (fr : ι → F → X) (q₀ : ι → F) (A : ι → E →L[ℝ] F) (T : ι → F →L[ℝ] E) (s c : ℝ) (a : ι → E),
      (Measurable fun p : ι × F => fr p.1 p.2) → (Measurable fun p : ι × E => q₀ p.1 + A p.1 p.2) →
      (Measurable fun p : ι × F => T p.1 p.2) → Measurable a → 0 < s → 0 < c →
    ∃ Sv : Machine X ι E, ∀ (φ : X → ℝ) (b : X → ℝ≥0∞) (adm : Set ι) (Y : ι → E) (Λ Gb fstar : ℝ),
      Measurable φ → Measurable b → 0 ≤ Λ → 0 ≤ Gb →
      (∀ i ∈ adm, ∀ x y, |φ (fr i x) - φ (fr i y)| ≤ Λ * ‖x - y‖) →
      (∀ i ∈ adm, ConvexOn ℝ Set.univ fun x => φ (fr i x)) →
      (∀ i ∈ adm, ∀ x, fstar ≤ φ (fr i x)) →
      (∀ i ∈ adm, ∀ x, b (fr i x) ≤ ENNReal.ofReal (Gb * (φ (fr i x) - fstar))) →
      (∀ i ∈ adm, ∀ u v, ⟪T i u, v⟫ = ⟪u, A i v⟫) →
      (∀ i ∈ adm, c ^ 2 * (12 * Real.exp 1 * s ^ 2 * Λ ^ 2 + 2) * ∫ w, ‖T i w‖ ^ 2 ∂stdGaussian F ≤
        (√2 * V.ν) ^ 2) →
      (∀ i ∈ adm, ∀ z, 2 * s * c * smoothed (fun x => φ (fr i x)) s (q₀ i + A i (Y i)) + ⟪a i - Y i, z - Y i⟫ ≤
        2 * s * c * smoothed (fun x => φ (fr i x)) s (q₀ i + A i z)) →
      (∀ i ∈ adm, ‖a i‖ ≤ V.amax) → (∀ i ∈ adm, ‖Y i‖ ≤ V.ρv) →
      SolveSpecN V φ b Sv adm Y fun i =>
        solveBill V (2 * Gb * (smoothed (fun x => φ (fr i x)) s (q₀ i + A i (Y i)) - fstar)) (Gb / (s * c))
          ‖a i - Y i‖
end BcoDim.Solve
