/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Const.Origin
public import BcoDim.Stage.AntiConc.Gradient

@[expose] public section

/-!
# Interface: the tilt of a stage (the tilt lemma and the clip lemma)

The tilt, in the frame. The input `i` fixes the frame `fr i : E → X`, the origin `oo i` and a family
`v i : Fin m → E` of pairwise orthogonal directions of norm at most one (a basis of the held span padded with zeros),
all known before the tilt's plays. From `J_t N_t` estimates of the two-point estimate at `oo i` at the scale `1/2`
(two plays each), the tilt forms for each direction the median of the `J_t` group means of `⟪γ, v i j⟫` and returns
`ĉ_raw = ∑_j med_j v i j`. The clip of the tilt on the ball of radius `clip η` is the run's
(BcoDim/Count/RunDefs.lean), which projects the tilt on the span and clips it.

`TiltSpecN`, under every noise of the class N3, at every admissible input, with the target
`tiltTarget = ∑_j ⟪v i j, ∇M(oo i)⟫ v i j` (the projection of `∇M(oo i)` on the span for a family of norms one or
zero, the run's `fproj v (gradM o)`), for every family length `m ≤ r`:
* (b) `‖ĉ_raw - tiltTarget‖ ≤ δ_t` off probability `r e^{-J_t/8}` (at most `δ_T/K` by `TiltParams.Valid.Jt_ok`);
* (c) the mean bill is at most `2 J_t N_t G (M(oo i) - f⋆)`.
The machine is fixed before the loss and makes `2 J_t N_t` plays.

Hypotheses beyond the hubs: `T.c0 = O.c0` (the duplicated field) and `m ≤ T.r` (the run reads a family of `5`
vectors).

Junk values: none of the statement's quantities divides; `exp (-J_t/8) ≤ 1`; the event of (b) is stated for the
outer measure.
-/

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib.Bandit BcoDim.Count BcoDim.Stage

namespace BcoDim.Origin

/-- The target of the tilt: `∑_j ⟪v j, ∇M(o)⟫ v j`, `M` the smoothing of `ψ` at the scale `1/2`. -/
noncomputable def tiltTarget {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {m : ℕ} (ψ : E → ℝ) (o : E) (v : Fin m → E) : E :=
  ∑ j, ⟪v j, steinGrad ψ (1 / 2) o⟫ • v j

/-- The tilt lemma as a machine, without the clip, which the run makes: a machine fixed before the loss, of
`2 J_t N_t` plays, whose output is within `δ_t` of the target off probability `r e^{-J_t/8}`, and whose mean bill is
`2 J_t N_t G (M(o) - f⋆)` at most. -/
def TiltSpecN : Prop :=
  ∀ (X ι E : Type) [MeasurableSpace X] [Inhabited X] [MeasurableSpace ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (T : TiltParams) (O : OriginParams) (m : ℕ) (fr : ι → E → X) (oo : ι → E) (v : ι → Fin m → E),
    Measurable (fun p : ι × E => fr p.1 p.2) → Measurable oo → Measurable v →
    T.Valid → O.Valid → T.c0 = O.c0 → m ≤ T.r →
    ∃ Tm : Machine X ι E, Tm.bound ≤ 2 * T.Jt * T.Nt ∧
      ∀ (φ : X → ℝ) (b : X → ℝ≥0∞) (adm : Set ι) (fstar : ι → ℝ), Measurable φ → Measurable b →
        (∀ i ∈ adm, ∀ x y, |φ (fr i x) - φ (fr i y)| ≤ O.Λ * ‖x - y‖) →
        (∀ i ∈ adm, ∀ x, fstar i ≤ φ (fr i x)) →
        (∀ i ∈ adm, ∀ x, b (fr i x) ≤ ENNReal.ofReal (O.G * (φ (fr i x) - fstar i))) →
        (∀ i ∈ adm, Pairwise fun j k => ⟪v i j, v i k⟫ = 0) →
        (∀ i ∈ adm, ∀ j, ‖v i j‖ ≤ 1) →
        ∀ N ∈ noiseN3, ∀ i ∈ adm,
          Tm.olawN N φ i {c | T.δt < ‖c - tiltTarget (fun x => φ (fr i x)) (oo i) (v i)‖} ≤
              ENNReal.ofReal (T.r * Real.exp (-(T.Jt : ℝ) / 8)) ∧
          Tm.ecostN N φ b i ≤
            ENNReal.ofReal (2 * T.Jt * T.Nt * (O.G * (smoothed (fun x => φ (fr i x)) (1 / 2) (oo i) - fstar i)))

end BcoDim.Origin
