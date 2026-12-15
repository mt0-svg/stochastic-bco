/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Spec.Params
public import BcoDim.Count.Defs
public import BcoDim.Lib.Convex.Persp.OpDef
public import BcoDim.Lib.Bandit.N3.Run

/-!
# Interface: the perspective solve Theorem "The solve" as a machine

Theorem "The solve" (Theorem 6.3 of the paper, on Section 6 and Appendix F of the paper and the paper F12): the
perspective solve on the interleaved schedule, as a machine of the frame. It plays frame points `x ∈ E` against the
frame oracle `φ` (a read at `x` returns `φ x` plus the round's noise; the physical point is `m + L x`), and its plays
are billed by `b`, at most `φ - f⋆` (as the frame machines of the count are billed).

* `PSIn E F`: the input of the solve, `(m, L, f_ref, a, s)`: the frame's centre `m` and factor `L : E → F` (they fix
  the cut), the reference value `f_ref`, the input `a` and the held vector `s` (`U = span s`).
* `psCut P m L`: the cut `E = {w : |w| ≤ C_K K, |m + L (R w)| ≤ C_E}` of (S4).
* `psM P φ f_ref`: the kernel `M(w) = (F_{1/2}(R w) - f_ref)/h` of (S3), `F_{1/2} = smoothed φ (1/2)` (the constant
  the table of parameters of the paper).
* `psV P φ i`: the exact operation `v = p_V + a_U` at the minimiser `(p, z)` of problem (1) over the cone
  `{z ≥ λ, p ∈ z E}` with the penalty `P(q) = q²/2 + q^ℓ` (`BcoDim.Lib.perspV`).
* `PSHyp P φ b f⋆ i`: (S1) to (S7) of the setting of Section 6 of the paper for the frame oracle at the input, in the frame's coordinates:
  `|m| ≤ C_m` and `‖L‖ ≤ (2/d)^{1/2}` (S1); `φ` convex, `|φ x - φ y| ≤ (5/2) |L (x - y)|`, `φ ≥ f⋆`,
  `φ x - f⋆ ≤ (5/2)(|m + L x| + 1)` and the bill at most `φ - f⋆` (S2: `φ = e(m + L ·)` for the radial extension `e`,
  convex, `5/2`-Lipschitz, of minimum `f⋆` in the unit ball); `|f_ref - f⋆| ≤ 1` (S3); `M(0) ≤ B ≤ M(0) + β_B`
  (S5); `F_{1/2}(0) - f⋆ ≤ γ_max h` (S6); `|a| ≤ C_a` (S7). The held vector needs no bound: only `U = span s` enters.
* `PSSolveSpec`: under `P.Valid` and `P.Regime` (the hypotheses of Theorem "The solve", stated in `PSParams`), with
  `d = dim E`, there is a machine `Sv`, built before the loss and the noise, which plays at most `6 N_{j₁}` times on
  every path and, at every input meeting `PSHyp` and under every noise sequence of the class N3, has an output law
  that is square integrable, of mean within `c/K` of `psV` and of second moment about `psV` at most `c/K`, and an
  expected bill at most the per-play rate `h (β_B + γ_max + 4 + 3 ℓ Z₊)` times the bound
  `30 + 2688 j₁² L_{j₁} V K/(c ω²)` on the expected plays.

The regime conditions are hypotheses (`PSParams.Regime`), in the form Theorem "The solve" uses them; nothing in this
statement fixes `K`, `R` or `h` as functions of `d`.

Junk values: `psM` divides by `h > 0` under `Valid`; `smoothed` integrates a function of linear growth under the
standard Gaussian; the laws `olawN` are probability measures and `MemLp id 2` makes the two integrals true ones.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp

/-- The input of the solve: the frame's centre `m` and factor `L`, the reference value `f_ref`, the input `a` and
the held vector `s`. -/
abbrev PSIn (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] : Type :=
  F × (E →L[ℝ] F) × ℝ × E × E

section Defs

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The cut `{w : |w| ≤ C_K K, |m + L (R w)| ≤ C_E}` of the frame `(m, L)`. -/
def psCut (P : PSParams) (m : F) (L : E →L[ℝ] F) : Set E :=
  {w | ‖w‖ ≤ P.CK * P.K ∧ ‖m + L (P.R • w)‖ ≤ P.CE}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The kernel `M(w) = (F_{1/2}(R w) - f_ref)/h` of the solve. -/
noncomputable def psM (P : PSParams) (φ : E → ℝ) (fref : ℝ) (w : E) : ℝ :=
  (Count.smoothed φ (1 / 2) (P.R • w) - fref) / P.h

/-- The exact perspective operation at the input `(m, L, f_ref, a, s)`: `v = p_V + a_U` at the minimiser of
problem (1) with `U = span s`, the cut of the frame, the kernel `M` and the penalty `q²/2 + q^ℓ`. -/
noncomputable def psV (P : PSParams) (φ : E → ℝ) (i : PSIn E F) : E :=
  perspV (Submodule.span ℝ {i.2.2.2.2}) (psCut P i.1 i.2.1) (psM P φ i.2.2.1) P.pen P.B P.b P.ρ P.ω P.lam
    i.2.2.2.1

/-- (S1) to (S7) of the setting of Section 6 of the paper for the frame oracle `φ`, its bill `b` and the minimum `f⋆`, at the input
`i = (m, L, f_ref, a, s)`. -/
structure PSHyp (P : PSParams) (φ : E → ℝ) (b : E → ℝ≥0∞) (fs : ℝ) (i : PSIn E F) : Prop where
  /-- (S1): the frame's centre. -/
  m_le : ‖i.1‖ ≤ P.Cm
  /-- (S1): the frame's factor. -/
  L_le : ‖i.2.1‖ ≤ √(2 / (P.d : ℝ))
  /-- (S2): the loss in the frame is convex. -/
  convex : ConvexOn ℝ Set.univ φ
  /-- (S2): the loss is `5/2`-Lipschitz in the physical coordinates. -/
  lip : ∀ x y, |φ x - φ y| ≤ 5 / 2 * ‖i.2.1 (x - y)‖
  /-- (S2): the minimum. -/
  ge : ∀ x, fs ≤ φ x
  /-- (S2): the minimum is attained in the unit ball. -/
  le : ∀ x, φ x - fs ≤ 5 / 2 * (‖i.1 + i.2.1 x‖ + 1)
  /-- (S2): a play is billed at most its excess. -/
  bill : ∀ x, b x ≤ ENNReal.ofReal (φ x - fs)
  /-- (S3): the reference value. -/
  fref : |i.2.2.1 - fs| ≤ 1
  /-- (S5): `M(0) ≤ B`. -/
  level_le : psM P φ i.2.2.1 0 ≤ P.B
  /-- (S5): `B ≤ M(0) + β_B`. -/
  level_ge : P.B ≤ psM P φ i.2.2.1 0 + P.βB
  /-- (S6): the anchor's level, `γ₀ h = F_{1/2}(0) - f⋆ ≤ γ_max h`. -/
  anchor : Count.smoothed φ (1 / 2) 0 - fs ≤ P.γmax * P.h
  /-- (S7): the input. -/
  a_le : ‖i.2.2.2.1‖ ≤ P.Ca

end Defs

/-- **Theorem "The solve"** as a machine of the frame: under the parameters' hypotheses and the regime, a machine built
before the loss and the noise, of at most `6 N_{j₁}` plays on every path, whose output at every input meeting (S1) to
(S7), under every noise sequence of the class N3, has mean within `c/K` of the exact operation and second moment about
it at most `c/K`, and whose expected bill is at most `h (β_B + γ_max + 4 + 3 ℓ Z₊)` times
`30 + 2688 j₁² L_{j₁} V K/(c ω²)`. -/
def PSSolveSpec : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (P : PSParams), P.Valid → P.Regime → Module.finrank ℝ E = P.d →
    ∃ Sv : Machine E (PSIn E F) E, Sv.bound ≤ 6 * P.Nst P.j1 ∧
      ∀ (φ : E → ℝ) (b : E → ℝ≥0∞) (fs : ℝ) (i : PSIn E F), Measurable b → PSHyp P φ b fs i →
      ∀ N ∈ noiseN3,
        MemLp id 2 (Sv.olawN N φ i) ∧
        ‖(∫ x, x ∂(Sv.olawN N φ i)) - psV P φ i‖ ≤ P.c / P.K ∧
        ∫ x, ‖x - psV P φ i‖ ^ 2 ∂(Sv.olawN N φ i) ≤ P.c / P.K ∧
        Sv.ecostN N φ b i ≤ ENNReal.ofReal (P.rate * P.playsBound)

end BcoDim.Persp
