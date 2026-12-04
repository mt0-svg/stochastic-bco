/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.BatchUla.Machine

@[expose] public section

/-!
# Lemma D.4 of the paper: the burn-in

On the states of centre `y`, the Gaussian ULA chain moves its point by the kernel `F = kstep` of the
potential at `y`. For a direction `v`, `g = ⟨v, ·⟩` and `Q` the averaging operator of `F`, the family
`V_r(c, x, S, k) = b⁻¹(⟨v, S⟩ + Σ_{i<r} 1[b ≤ k + i] Q^{i+1} g(x))` (`0` off the centre `y`) is
space-time harmonic along the chain, under the Lyapunov function `1 + ‖x‖ + ‖S‖`. Hence `⟨v, E x̄⟩ = b⁻¹ Σ_{j<b} Q^{b+j+1} g(0)`, and the contraction of `Q` against an invariant
law `μ` gives `‖ulaMean - m_μ‖ ≤ (1 - hm)^b E_μ ‖x‖`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage

open BcoDim.Count

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

variable (P : OctParams) (φ : E → ℝ)

/-- The Lyapunov function `1 + ‖x‖ + ‖S‖` of the chain. -/
noncomputable def burnΨ (q : StState E) : ℝ≥0∞ := ENNReal.ofReal (1 + ‖q.2.1‖ + ‖q.2.2.1‖)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measurable_burnΨ : Measurable (burnΨ (E := E)) :=
  ((measurable_const.add (measurable_fst.comp measurable_snd).norm).add
    (measurable_fst.comp (measurable_snd.comp measurable_snd)).norm).ennreal_ofReal

end BcoDim.Stage
