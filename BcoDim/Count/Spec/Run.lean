/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Smooth
public import BcoDim.Count.RunDefs
public import BcoDim.Count.Spec.Sign
public import BcoDim.Solve.Spec

@[expose] public section

/-!
# Interface: the run of the count (the events lemma and the induction on the run)

The run `Run.runM` (RunDefs.lean) of the tilt `Tm`, the stage `St` and the solve `Sv`, from the start `x₀` and the
origin `o`, read in the frame's coordinates (the anchor's mean is `0`). Its guarantee holds for every loss and every
noise of the class N3 under four hypotheses, each a property of the loss and of the inputs or of one machine at one
input, so that the assembly supplies them from the components' lemmas:

* `RunFrame`: the frame. `Φ` is `1/(2γ_a)`-smooth with gradient `grad` and at least `f⋆`; the kernel `M` is convex,
  at least `f⋆`, with gradient `gradM`; the origin's event (`‖∇M(o)‖ ≤ clip η`, `M(o) - f⋆ ≤ lo C₁ h`,
  `‖o‖ ≤ ρ_o D₁`); the comparator `u` (`‖u‖ ≤ D₁`, `Φ(u) - f⋆ ≤ uLev G`); the start (`Φ(x₀) - f⋆ ≤ E₀ G`,
  `‖x₀ - u‖ ≤ (1 + √2) D₁`); the lead of a smoothed gradient at `m₀ = 0` at every point:
  `⟪∇M(v), u⟫ ≤ 2⟪∇M(v), v⟫ + L_c - 2(M(v) - f⋆)`.
* `StageHyp`: at every centre `y` with `Φ(y) - f⋆ ≤ 2E_max G` and every span `V` of dimension at most `5`, the
  stage's estimate `ĝ` fails `StageOK` (the span's accuracy (S3), the far body on the cut set at `o` and at `u`, the
  error's norm, `‖ĝ‖ ≤ a_max`) with probability at most `p_st`.
* `TiltHyp`: for every family `v` of pairwise orthogonal vectors of norm one or zero, the tilt's output is farther
  than `δ_t` from `Σ_j ⟪v_j, ∇M(o)⟫ v_j = Π_{span v} ∇M(o)` with probability at most `δ_T/K`.
* `SolveHyp`: at every admissible input (`θ' ∈ S^⊥`, `‖θ'‖ ≤ a_max`, `ĉ ∈ S`, `‖ĉ‖ ≤ c_max`), the law of the solve's
  output projected on `S^⊥` meets `SolveOutC` about the kept point `x*` of the peel (`keptPoint`): the bias
  `D‖ς̄‖ ≤ b_sv G`, the variance `∫ ‖ς^c‖² ≤ t_ς`, the tail `‖ς^c‖ > ℓ_B σ̂ G/R₀` off probability `p_v` (the
  conditions (P1a) to (P1c), with `devR ≤ ℓ_B σ̂ G/R₀`).

`RunSpec`: then `Φ(x_K) - f⋆ ≤ c_out G` off probability `K p_st + 2δ + K p_v + δ_T` (the events lemma without the
origin's `δ_o`, which the origin's event carries, and the output lemma).

`keptPoint C M o S a c` is the `S^⊥` part of a minimiser over `S^⊥ × S` of the joint objective
`‖x - a‖²/2 + ψ(x + w) + (ε/2)‖w - ĉ/ε‖²`, `ψ = peelLevel M o λ' κ_f` (the held span lemma), chosen by
`Classical.epsilon`; it is that minimiser's part whenever one exists (`BcoDim.Lib.JointProxSpec` for a differentiable `M`).

Junk values: `ε⁻¹ • c` is the partial minimum's centre `ĉ/ε` with `ε > 0` under `PeelParams.Valid`; `δ_T/K` with
`K ≥ 1`; the events of the hypotheses are read with the outer measure (no measurability is asked of them).
-/

open MeasureTheory
open scoped RealInnerProductSpace ENNReal
open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Count

section Defs

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The peel's kept point: the `S^⊥` part of a minimiser over `S^⊥ × S` of the joint objective at `a` with the kernel
`peelLevel M o λ' κ_f` and the centre `ĉ/ε` (the held span lemma), chosen. -/
noncomputable def keptPoint (C : CountParams) (M : E → ℝ) (o : E) (S : Submodule ℝ E) (a c : E) : E :=
  Classical.epsilon fun x : E => x ∈ Sᗮ ∧ ∃ w ∈ S, ∀ x' ∈ Sᗮ, ∀ w' ∈ S,
    jointObj (peelLevel M o C.lam C.κf) C.ε (C.ε⁻¹ • c) a x w ≤
      jointObj (peelLevel M o C.lam C.κf) C.ε (C.ε⁻¹ • c) a x' w'

/-- The stage's facts at the centre `y` for the span `V`, for the estimate `ĝ` with error `e = ĝ - ∇Φ(y)`:
`D ‖Π_V e‖ ≤ b_S G` (S3), `|⟪e, v - o⟫| ≤ 2 b_F G` on the cut set `{M ≤ M(o) + b₀} ∩ B(o, R)`, `⟪e, u⟫ ≤ b_F G`,
`‖e‖ ≤ e_N` and `‖ĝ‖ ≤ a_max`. -/
def StageOK (C : CountParams) (grad : E → E) (M : E → ℝ) (o u : E) (V : Submodule ℝ E) (y gh : E) : Prop :=
  C.D * ‖V.starProjection (gh - grad y)‖ ≤ C.bS * C.G ∧
    (∀ v, M v ≤ M o + C.b0 → ‖v - o‖ ≤ C.R → |⟪gh - grad y, v - o⟫| ≤ 2 * C.bF * C.G) ∧
    ⟪gh - grad y, u⟫ ≤ C.bF * C.G ∧ ‖gh - grad y‖ ≤ C.eN ∧ ‖gh‖ ≤ C.amax

/-- The frame of the run: the smoothed loss `Φ`, the kernel `M`, the origin's event at `o`, the comparator `u`, the
start `x₀` and the lead of a smoothed gradient at every point. -/
structure RunFrame (C : CountParams) (Φ : E → ℝ) (grad : E → E) (M : E → ℝ) (gradM : E → E) (fs : ℝ)
    (o u x0 : E) : Prop where
  smooth : FirstOrder Φ grad (1 / (2 * C.γa))
  Φ_ge : ∀ v, fs ≤ Φ v
  M_convex : ConvexOn ℝ Set.univ M
  M_ge : ∀ v, fs ≤ M v
  M_grad : ∀ v, HasGradientAt M (gradM v) v
  q₀_le : ‖gradM o‖ ≤ C.clip * C.η
  Mo_le : M o - fs ≤ C.lo * (C.C1 * C.h)
  o_le : ‖o‖ ≤ C.ρo * C.D1
  u_le : ‖u‖ ≤ C.D1
  Φu_le : Φ u - fs ≤ C.uLev * C.G
  start : Φ x0 - fs ≤ C.E0 * C.G
  start_u : ‖x0 - u‖ ≤ (1 + √2) * C.D1
  lead : ∀ v, ⟪gradM v, u⟫ ≤ 2 * ⟪gradM v, v⟫ + C.leadAdd - 2 * (M v - fs)

/-- The solve's outputs that the run reads, for the law `ν` of the kept part about the kept point `xs`: (P1a) to
(P1c) in the count's parameters. -/
structure SolveOutC (C : CountParams) (xs : E) [MeasurableSpace E] (ν : Measure E) : Prop where
  prob : IsProbabilityMeasure ν
  memLp : MemLp id 2 ν
  bias : C.D * ‖Solve.sbar ν xs‖ ≤ C.bsv * C.G
  var : ∫ x, ‖Solve.scent ν x‖ ^ 2 ∂ν ≤ C.tς
  tail : ν {x | C.ℓB * C.σh * C.G / C.R0 < ‖Solve.scent ν x‖} ≤ ENNReal.ofReal C.pv

variable [MeasurableSpace E] {m : ℕ}

/-- The stage's hypothesis: at every centre with `Φ(y) - f⋆ ≤ 2E_max G` and every span of dimension at most `5`,
`StageOK` fails with probability at most `p_st`, under every noise of the class N3. -/
def StageHyp (C : CountParams) (φ Φ : E → ℝ) (fs : ℝ) (grad : E → E) (M : E → ℝ) (o u : E)
    (St : Machine E E E) : Prop :=
  ∀ N ∈ noiseN3, ∀ (y : E) (V : Submodule ℝ E), Module.finrank ℝ V ≤ 5 → Φ y - fs ≤ 2 * C.Emax * C.G →
    St.olawN N φ y {gh | ¬ StageOK C grad M o u V y gh} ≤ ENNReal.ofReal C.pst

/-- The tilt's hypothesis: for every family of pairwise orthogonal vectors of norm one or zero, the output is farther
than `δ_t` from the projection of `∇M(o)` on its span with probability at most `δ_T/K`. -/
def TiltHyp (C : CountParams) (φ : E → ℝ) (gradM : E → E) (o : E) (Tm : Machine E (E × (Fin m → E)) E) : Prop :=
  ∀ N ∈ noiseN3, ∀ v : Fin m → E, OnFam v →
    Tm.olawN N φ (o, v) {c | C.δt < ‖c - fproj v (gradM o)‖} ≤ ENNReal.ofReal (C.δT / C.K)

/-- The solve's hypothesis: at every admissible input, the law of the output's part off the span meets `SolveOutC`
about the peel's kept point. -/
def SolveHyp (C : CountParams) (φ M : E → ℝ) (o : E) (Sv : Machine E (E × (Fin m → E) × E × E) E) : Prop :=
  ∀ N ∈ noiseN3, ∀ (v : Fin m → E) (a c : E), OnFam v → a ∈ (fspan v)ᗮ → ‖a‖ ≤ C.amax → c ∈ fspan v →
    ‖c‖ ≤ C.cmax →
    SolveOutC C (keptPoint C M o (fspan v) a c) ((Sv.olawN N φ (o, v, a, c)).map (fspan v)ᗮ.starProjection)

end Defs

/-- The run's guarantee (the events lemma and the output lemma on the run): under the frame and the three
machines' hypotheses, `Φ(x_K) - f⋆ ≤ c_out G` off probability `K p_st + 2δ + K p_v + δ_T`, under every noise of the
class N3. -/
def RunSpec : Prop :=
  ∀ (C : CountParams) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E],
    C.toPeelParams.Valid → C.Valid →
    ∀ (St : Machine E E E) (Tm : Machine E (E × Run.Fam E) E) (Sv : Machine E (E × Run.Fam E × E × E) E)
      (φ Φ M : E → ℝ) (grad gradM : E → E) (fs : ℝ) (o u x0 : E),
      Measurable φ → RunFrame C Φ grad M gradM fs o u x0 → StageHyp C φ Φ fs grad M o u St →
      TiltHyp C φ gradM o Tm → SolveHyp C φ M o Sv →
      ∀ N ∈ noiseN3, (Run.runM C St Tm Sv).olawN N φ (x0, o) {x | C.cout * C.G < Φ x - fs} ≤
        ENNReal.ofReal (C.K * C.pst + 2 * C.δc + C.K * C.pv + C.δT)

end BcoDim.Count
