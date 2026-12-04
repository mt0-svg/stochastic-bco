/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Origin.Spec.Tilt
public import BcoDim.Count.Spec.Run

@[expose] public section

/-!
# The tilt's hypothesis of the run from the tilt lemma

The tilt lemma gives a machine, fixed before the loss, of `2 J_t N_t` plays, whose output is within `δ_t` of
`Σ_j ⟪v_j, ∇M(o)⟫ v_j` off probability `r e^{-J_t/8}` for every family `v` of pairwise orthogonal vectors of norm at
most one, `M = F_{1/2}` the smoothed loss with its Stein gradient, and whose mean bill is at most `2 J_t N_t` plays at
the level `M(o) - f⋆`. Read in the frame's coordinates (the frame map is the identity, the input is the pair
`(o, v)`), it meets the run's `TiltHyp` with `∇M = steinGrad φ (1/2)` when `r ≤` the tilt's dimension and
`r e^{-J_t/8} ≤ δ_T/K` (`tiltHyp_of_spec`); the target is `fproj v ∇M(o)`, and a family of norm one or zero vectors,
pairwise orthogonal, is admissible.
-/

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Main

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count BcoDim.Origin BcoDim.Stage

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

attribute [local instance] Run.inhab

/-- The tilt's target is the projection of the Stein gradient on the family's span. -/
theorem tiltTarget_eq (ψ : E → ℝ) (o : E) (v : Run.Fam E) : tiltTarget ψ o v = fproj v (steinGrad ψ (1 / 2) o) :=
  rfl

/-- A family of norm one or zero vectors, pairwise orthogonal, meets the tilt lemma's conditions. -/
theorem onFam_tilt {v : Run.Fam E} (hv : OnFam v) :
    (Pairwise fun j k => ⟪v j, v k⟫ = 0) ∧ ∀ j, ‖v j‖ ≤ 1 := by
  refine ⟨fun j k hjk => hv.1 j k hjk, fun j => ?_⟩
  rcases hv.2 j with h | h
  · rw [h, norm_zero]; exact zero_le_one
  · exact h.le

/-- **The tilt's hypothesis of the run**, with its bill: one machine, fixed before the loss, serves every loss that is
`Λ`-Lipschitz and at least `f⋆`. -/
theorem tiltHyp_of_spec (hT : TiltSpecN) {T : TiltParams} {O : OriginParams} {C : CountParams}
    (hTv : T.Valid) (hOv : O.Valid) (hc0 : T.c0 = O.c0) (hm : 5 ≤ T.r) (hδt : T.δt = C.δt)
    (hfail : (T.r : ℝ) * Real.exp (-(T.Jt : ℝ) / 8) ≤ C.δT / C.K) :
    ∃ Tm : Machine E (E × Run.Fam E) E, Tm.bound ≤ 2 * T.Jt * T.Nt ∧
      ∀ (φ : E → ℝ) (b : E → ℝ≥0∞) (fs : ℝ) (o : E), Measurable φ → Measurable b →
        (∀ x y, |φ x - φ y| ≤ O.Λ * ‖x - y‖) → (∀ x, fs ≤ φ x) →
        (∀ x, b x ≤ ENNReal.ofReal (O.G * (φ x - fs))) →
        TiltHyp C φ (steinGrad φ (1 / 2)) o Tm ∧
        ∀ N ∈ noiseN3, ∀ v : Run.Fam E, OnFam v →
          Tm.ecostN N φ b (o, v) ≤ ENNReal.ofReal (2 * T.Jt * T.Nt * (O.G * (smoothed φ (1 / 2) o - fs))) := by
  obtain ⟨Tm, hbound, hTm⟩ := hT E (E × Run.Fam E) E T O 5 (fun _ x => x) Prod.fst Prod.snd measurable_snd
    measurable_fst measurable_snd hTv hOv hc0 hm
  refine ⟨Tm, hbound, fun φ b fs o hφ hb hlip hlow hbill => ?_⟩
  have H := hTm φ b {i | OnFam i.2} (fun _ => fs) hφ hb (fun _ _ => hlip) (fun _ _ => hlow) (fun _ _ => hbill)
    (fun i hi => (onFam_tilt hi).1) (fun i hi => (onFam_tilt hi).2)
  refine ⟨fun N hN v hv => ?_, fun N hN v hv => (H N hN (o, v) hv).2⟩
  refine le_trans (le_of_eq ?_) (((H N hN (o, v) hv).1).trans (ENNReal.ofReal_le_ofReal hfail))
  rw [hδt]
  rfl

end BcoDim.Main
