/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.Params
public import BcoDim.Count.Spec.Step
public import BcoDim.Count.Spec.Sign
public import BcoDim.Count.Weights

@[expose] public section

/-!
# Interface: the induction on a path

The induction of the count on a path of the run given as sequences, in the frame's
coordinates (the anchor's mean `m₀` is the origin, so `o - m₀ = o`, `u - m₀ = u`). Stage `j` takes the state `j`
(the iterate `x j`, the iterate before it `xm j`, the mirror point `z j`) to the state `j + 1` through the centre
`y j`, the span `S j`, the stage's estimate `ĝ = gh j`, the tilt `ĉ = c j` and the solve's kept part `T j ∈ S^⊥`:
`g = Π_S ĝ - T`, `x (j + 1) = y - γ_a g`, `z (j + 1) = z - a_{j+1} g`. The proof's objects at stage `j` are the error
`e = ĝ - ∇Φ(y)`, the peel `Ψ j` on `S^⊥` with its proximal points `x* = xs j` at `θ' = -Π_{S^⊥} ĝ`, `pq j` at
`-Π_{S^⊥} e` and `p₀ j` at `0`, the minimiser `w* = ws j ∈ S` and the kernel's subgradient `q j` at the query
`y* = o + λ'(x* + w*)` (the held span lemma), and the solve's error `ς = T - x*`.

`PathFacts` lists what the stages `0, ..., k - 1` give: the frame (the smoothness of `Φ`, the kernel `M` with its
subgradient `q₀` at the origin `o`, the comparator `u`, the start), the run's identities, the peel's facts, the events
of a stage (the span's and the far body's accuracies, the error's norm, the tilt, `‖ς‖ ≤ r`), and the four ledgers
below their levels. The ledgers are read with their truncations (`truncDot`, `truncSqNorm`, `clipWeight`), which are
inactive on the path once the energy is bounded; so a ledger's fact does not presuppose the induction it serves.

`PathInductionSpec`: under `PeelParams.Valid` and `CountParams.Valid`, for `k ≤ K`, at every state `j ≤ k` the energy
is at most `E_max G` and the potential at most `P̄ D²`; no step exceeds `R₀ E_max^{1/2}` (the step's abort); the centre
of the next stage has `Φ(y) - f⋆ ≤ 2 E_max G`; the upper sums of the sign terms are at most `(c_Z^B + c_sign) G/γ_a`
(the levels lemma); and at `k = K`, `Φ(x_K) - f⋆ ≤ c_out G` (the output lemma).

Junk values: every division in the facts is by `λ'`, `κ_f`, `ε`, `R₀`, `D` or `G`, positive under the `Valid`
predicates; `ε⁻¹ • c` is the partial minimum's centre `ĉ/ε`.
-/

open Finset
open scoped RealInnerProductSpace

namespace BcoDim.Count

section Defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The weight `w`, set to `0` when `‖w‖ > Γ`. -/
noncomputable def clipWeight (Γ : ℝ) (w : E) : E := if ‖w‖ ≤ Γ then w else 0

/-- `⟪w, s⟫` on `‖s‖ ≤ r`, `0` off it. -/
noncomputable def truncDot (r : ℝ) (w s : E) : ℝ := if ‖s‖ ≤ r then ⟪w, s⟫ else 0

/-- `‖s‖²` on `‖s‖ ≤ r`, `0` off it. -/
noncomputable def truncSqNorm (r : ℝ) (s : E) : ℝ := if ‖s‖ ≤ r then ‖s‖ ^ 2 else 0

end Defs

/-- The facts of the stages `0, ..., k - 1` of a run that the induction reads. -/
structure PathFacts (C : CountParams) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Φ : E → ℝ) (grad : E → E) (M : E → ℝ) (Ψ : ℕ → E → ℝ) (fs : ℝ) (o q₀ u : E)
    (S : ℕ → Submodule ℝ E) (x xm z y gh T xs ws c q pq p₀ : ℕ → E) (k : ℕ) : Prop where
  /-- `Φ` is `1/(2γ_a)`-smooth with gradient `grad`. -/
  smooth : FirstOrder Φ grad (1 / (2 * C.γa))
  Φ_ge : ∀ v, fs ≤ Φ v
  M_convex : ConvexOn ℝ Set.univ M
  M_ge : ∀ v, fs ≤ M v
  /-- `q₀` is a subgradient of the kernel at the origin `o`. -/
  q₀_sub : ∀ v, M o + ⟪q₀, v - o⟫ ≤ M v
  /-- The origin's event: `‖∇M(o)‖ ≤ clip η`, `M(o) - f⋆ ≤ lo C₁ h` and `‖o‖ ≤ ρ_o D₁`. -/
  q₀_le : ‖q₀‖ ≤ C.clip * C.η
  Mo_le : M o - fs ≤ C.lo * (C.C1 * C.h)
  o_le : ‖o‖ ≤ C.ρo * C.D1
  /-- The comparator and the start. -/
  u_le : ‖u‖ ≤ C.D1
  Φu_le : Φ u - fs ≤ C.uLev * C.G
  start : Φ (x 0) - fs ≤ C.E0 * C.G
  start_u : ‖x 0 - u‖ ≤ (1 + √2) * C.D1
  xm_zero : xm 0 = x 0
  z_zero : z 0 = x 0
  /-- The run's identities at stage `j`. -/
  xm_succ : ∀ j < k, xm (j + 1) = x j
  center : ∀ j < k, wA C.γa (j + 1) • y j = wA C.γa j • x j + wa C.γa (j + 1) • z j
  x_succ : ∀ j < k, x (j + 1) = y j - C.γa • ((S j).starProjection (gh j) - T j)
  z_succ : ∀ j < k, z (j + 1) = z j - wa C.γa (j + 1) • ((S j).starProjection (gh j) - T j)
  step_mem : ∀ j < k, x j - xm j ∈ S j
  z_mem : ∀ j < k, z j ∈ S j
  o_mem : ∀ j < k, o ∈ S j
  T_mem : ∀ j < k, T j ∈ (S j)ᗮ
  /-- The stage's abort: `‖x̄‖ ≤ abortS R₀`, so `‖ĝ‖ ≤ a_max`. -/
  gh_le : ∀ j < k, ‖gh j‖ ≤ C.amax
  /-- The peel at stage `j` (the held span lemma). -/
  xs_mem : ∀ j < k, xs j ∈ (S j)ᗮ
  ws_mem : ∀ j < k, ws j ∈ S j
  c_mem : ∀ j < k, c j ∈ S j
  Ψ_xs : ∀ j < k,
    Ψ j (xs j) = peelLevel M o C.lam C.κf (xs j + ws j) + C.ε / 2 * ‖ws j - C.ε⁻¹ • c j‖ ^ 2
  Ψ_zero : ∀ j < k, Ψ j 0 ≤ C.ε / 2 * ‖C.ε⁻¹ • c j‖ ^ 2
  Ψ_range : ∀ j < k, ∀ v ∈ (S j)ᗮ, Ψ j 0 ≤ Ψ j v + C.t0star ^ 2 / 2
  prox_xs : ∀ j < k, ∀ v ∈ (S j)ᗮ,
    Ψ j (xs j) + ⟪-(S j)ᗮ.starProjection (gh j) - xs j, v - xs j⟫ ≤ Ψ j v
  pq_mem : ∀ j < k, pq j ∈ (S j)ᗮ
  prox_pq : ∀ j < k, ∀ v ∈ (S j)ᗮ,
    Ψ j (pq j) + ⟪-(S j)ᗮ.starProjection (gh j - grad (y j)) - pq j, v - pq j⟫ ≤ Ψ j v
  p₀_mem : ∀ j < k, p₀ j ∈ (S j)ᗮ
  prox_p₀ : ∀ j < k, ∀ v ∈ (S j)ᗮ, Ψ j (p₀ j) + ⟪-p₀ j, v - p₀ j⟫ ≤ Ψ j v
  q_sub : ∀ j < k, ∀ v,
    M (o + C.lam • (xs j + ws j)) + ⟪q j, v - (o + C.lam • (xs j + ws j))⟫ ≤ M v
  q_split : ∀ j < k,
    (C.κf / C.lam) • q j = (-(S j)ᗮ.starProjection (gh j) - xs j) + (c j - C.ε • ws j)
  /-- The lead of a smoothed gradient at the query, with the additive term `C₁ h + cmpLev G`. -/
  lead : ∀ j < k, ⟪q j, u⟫ ≤ 2 * ⟪q j, o + C.lam • (xs j + ws j)⟫ + C.leadAdd
    - 2 * (M (o + C.lam • (xs j + ws j)) - fs)
  /-- The stage's event: the span's accuracy (S3), the far body's accuracy on the cut set and at the comparator, the
  error's norm. -/
  span : ∀ j < k, C.D * ‖(S j).starProjection (gh j - grad (y j))‖ ≤ C.bS * C.G
  far : ∀ j < k, ∀ v, M v ≤ M o + C.b0 → ‖v - o‖ ≤ C.R → |⟪gh j - grad (y j), v - o⟫| ≤ 2 * C.bF * C.G
  far_u : ∀ j < k, ⟪gh j - grad (y j), u⟫ ≤ C.bF * C.G
  err : ∀ j < k, ‖gh j - grad (y j)‖ ≤ C.eN
  /-- The tilt's event (`ĉ = (κ_f/λ') ĉ_cl`, its target `Π_S ∇M(o)`) and its clip. -/
  tilt : ∀ j < k, ‖(C.lam / C.κf) • c j - (S j).starProjection q₀‖ ≤ C.δt
  tilt_le : ∀ j < k, ‖c j‖ ≤ C.cmax
  /-- The solve's event `‖ς‖ ≤ r`. -/
  solve : ∀ j < k, ‖T j - xs j‖ ≤ C.rς
  /-- The ledger of (M-ς) below its level. -/
  ledger_sign : ∀ j < k, -(C.γa * ∑ i ∈ range (j + 1),
      truncDot C.rς (clipWeight C.wB (-(S i)ᗮ.starProjection (grad (y i)) - (2 : ℝ) • xs i)) (T i - xs i)) ≤
    C.mς * C.G
  /-- The weighted ledger of (M-ς) below its level. -/
  ledger_pot : ∀ j < k, -(C.γa * ∑ i ∈ range (j + 1), wA C.γa (i + 1) *
      truncDot C.rς (clipWeight C.wB (-(S i)ᗮ.starProjection (grad (y i)) - (2 : ℝ) • xs i)) (T i - xs i)) ≤
    wA C.γa C.K * C.mς * C.G
  /-- The ledger of (B-ς) below its level. -/
  ledger_sq : ∀ j < k, C.γa * ∑ i ∈ range (j + 1), truncSqNorm C.rς (T i - xs i) ≤ C.bς * C.G
  /-- The ledger of (M-u) below its level. -/
  ledger_u : ∀ j < k, -∑ i ∈ range (j + 1), wa C.γa (i + 1) * truncDot C.rς u (T i - xs i) ≤
    (∑ i ∈ range (j + 1), wa C.γa (i + 1)) * C.bu * C.G + C.mu * C.D ^ 2

/-- The induction on a path: from the facts of the stages `0, ..., k - 1`, `k ≤ K`, the energy and the potential
stay bounded at the states `0, ..., k`, no step aborts, the next centre is good, the upper sums of the sign terms obey
the levels lemma, and at `k = K` the output obeys the output lemma. -/
def PathInductionSpec : Prop :=
  ∀ (C : CountParams) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Φ : E → ℝ) (grad : E → E) (M : E → ℝ) (Ψ : ℕ → E → ℝ) (fs : ℝ) (o q₀ u : E) (S : ℕ → Submodule ℝ E)
    (x xm z y gh T xs ws c q pq p₀ : ℕ → E) (k : ℕ),
    C.toPeelParams.Valid → C.Valid → k ≤ C.K →
    PathFacts C Φ grad M Ψ fs o q₀ u S x xm z y gh T xs ws c q pq p₀ k →
    (∀ j ≤ k, energyAt Φ fs C.γa (x j) (xm j) ≤ C.Emax * C.G) ∧
    (∀ j ≤ k, potentialAt Φ (wA C.γa j) u (x j) (z j) ≤ C.Pbar * C.D ^ 2) ∧
    (∀ j < k, ‖x (j + 1) - x j‖ ≤ C.R0 * √C.Emax) ∧
    (∀ j ≤ k, ∀ y' : E, wA C.γa (j + 1) • y' = wA C.γa j • x j + wa C.γa (j + 1) • z j →
      Φ y' - fs ≤ 2 * C.Emax * C.G) ∧
    C.γa * ∑ j ∈ range k, max ⟪-(S j)ᗮ.starProjection (grad (y j)) - xs j, xs j⟫ 0 ≤ (C.cZB + C.csign) * C.G ∧
    (k = C.K → Φ (x k) - fs ≤ C.cout * C.G)

end BcoDim.Count
