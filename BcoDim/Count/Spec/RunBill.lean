/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.Run

@[expose] public section

/-!
# Interface: the bill of the run (the count theorem's bill on the run)

The expected bill of `Run.runM` (RunDefs.lean) under every noise of the class N3, from the bills of its three machines,
at a good origin (the frame `RunFrame`). The items of the bill that the run carries:

* the tilts: at most `c_T` a call at every family;
* the stages: at most `c_G` a call at a good centre (`Φ(y) - f⋆ ≤ 2E_max G`, the centre of a stage on the good event),
  and at most `c_B` at every centre within `ρ` of `x₀`; a centre of the run lies within
  `2K R₀ E_max^{1/2}` of `x₀` on every path, since the step's abort keeps `‖x_{k+1} - x_k‖ ≤ R₀ E_max^{1/2}` and the
  mirror point is `z_k = x_k + ((a_k - γ_a)/γ_a)(x_k - x_{k-1})`;
* the solves: at an input from a good stage (the centre good, `StageOK`, the tilt's event), at most
  `c_Vg + c_Vz (Z_k)₊` a call, with the sign term `Z_k = ⟪θ* - x*, x*⟫` of the stage (`x*` the kept point at
  `θ' = -Π_{S^⊥} ĝ`, `θ* = -Π_{S^⊥} ∇Φ(y)`): the levels lemma bounds the level of a stage by local terms and
  `(Z_k)₊`, whose sum over a good path is at most `(c_Z^B + c_sign) G/γ_a` (`PathInductionSpec`); and at most `c_Vb`
  at every admissible input (the bound on the level of the exact resolvent's query).

`RunBillSpec`: the expected bill of the run is at most
`K (c_T + c_G + c_Vg) + c_Vz (c_Z^B + c_sign) G/γ_a + K (c_B + c_Vb) p_A`, with `p_A = K p_st + 2δ + K p_v + δ_T` the
failure probability of `RunSpec`: a stage pays the good items while no event has failed before it, and the bad items
with the probability that one has. The proof reuses the invariants of the run (Count/RunTrace.lean) and its failure
potential.

Junk values: `G/γ_a` with `γ_a = R₀²/(2G) > 0` under `PeelParams.Valid`. The constants are nonnegative: with a negative
one the conclusion can fall below the bill of a run that never fails.
-/

open MeasureTheory
open scoped RealInnerProductSpace ENNReal
open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Count

/-- The run's bill (the bill of a run at a good origin): under the frame and the three machines'
hypotheses of `RunSpec`, with nonnegative constants, the tilt's bill at most `c_T`, the stage's at most `c_G` at a good
centre and `c_B` within `ρ ≥ 2K R₀ E_max^{1/2}` of `x₀`, the solve's at most `c_Vg + c_Vz max(Z, 0)` at an input from a
good stage with sign term `Z = ⟪θ* - x*, x*⟫` and `c_Vb` at every admissible input, the expected bill of the run is at
most `K (c_T + c_G + c_Vg) + c_Vz (c_Z^B + c_sign) G/γ_a + K (c_B + c_Vb) p_A` under every noise of the class N3. -/
def RunBillSpec : Prop :=
  ∀ (C : CountParams) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E],
    C.toPeelParams.Valid → C.Valid →
    ∀ (St : Machine E E E) (Tm : Machine E (E × Run.Fam E) E) (Sv : Machine E (E × Run.Fam E × E × E) E)
      (φ Φ M : E → ℝ) (grad gradM : E → E) (fs : ℝ) (o u x0 : E) (b : E → ℝ≥0∞) (cT cG cB cVg cVz cVb ρ : ℝ),
      Measurable φ → Measurable b → RunFrame C Φ grad M gradM fs o u x0 → StageHyp C φ Φ fs grad M o u St →
      TiltHyp C φ gradM o Tm → SolveHyp C φ M o Sv → 2 * C.K * (C.R0 * √C.Emax) ≤ ρ →
      0 ≤ cT → 0 ≤ cG → 0 ≤ cB → 0 ≤ cVg → 0 ≤ cVz → 0 ≤ cVb →
      (∀ N ∈ noiseN3, ∀ v : Run.Fam E, OnFam v → Tm.ecostN N φ b (o, v) ≤ ENNReal.ofReal cT) →
      (∀ N ∈ noiseN3, ∀ y, Φ y - fs ≤ 2 * C.Emax * C.G → St.ecostN N φ b y ≤ ENNReal.ofReal cG) →
      (∀ N ∈ noiseN3, ∀ y, ‖y - x0‖ ≤ ρ → St.ecostN N φ b y ≤ ENNReal.ofReal cB) →
      (∀ N ∈ noiseN3, ∀ (v : Run.Fam E) (c y gh : E), OnFam v → c ∈ fspan v → ‖c‖ ≤ C.cmax →
        Φ y - fs ≤ 2 * C.Emax * C.G → StageOK C grad M o u (fspan v) y gh →
        ‖(C.lam / C.κf) • c - (fspan v).starProjection (gradM o)‖ ≤ C.δt →
        Sv.ecostN N φ b (o, v, -(fspan v)ᗮ.starProjection gh, c) ≤
          ENNReal.ofReal (cVg + cVz * max ⟪-(fspan v)ᗮ.starProjection (grad y) -
            keptPoint C M o (fspan v) (-(fspan v)ᗮ.starProjection gh) c,
            keptPoint C M o (fspan v) (-(fspan v)ᗮ.starProjection gh) c⟫ 0)) →
      (∀ N ∈ noiseN3, ∀ (v : Run.Fam E) (a c : E), OnFam v → a ∈ (fspan v)ᗮ → ‖a‖ ≤ C.amax → c ∈ fspan v →
        ‖c‖ ≤ C.cmax → Sv.ecostN N φ b (o, v, a, c) ≤ ENNReal.ofReal cVb) →
      ∀ N ∈ noiseN3, (Run.runM C St Tm Sv).ecostN N φ b (x0, o) ≤
        ENNReal.ofReal (C.K * (cT + cG + cVg) + cVz * ((C.cZB + C.csign) * C.G / C.γa) +
          C.K * (cB + cVb) * (C.K * C.pst + 2 * C.δc + C.K * C.pv + C.δT))

end BcoDim.Count
