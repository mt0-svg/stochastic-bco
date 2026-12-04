/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.RunParts
public import BcoDim.Lib.Convex.PartialMin

/-!
# The kept point of the peel is the proximal point of the partial minimum

Proof of `KeptPointSpec` (Spec/RunParts.lean). The kept point `keptPoint C M o S a c` is chosen by `Classical.epsilon`
among the `S^⊥` parts of the joint minimisers over `S^⊥ × S` of the joint objective with `ψ = peelLevel M o λ' κ_f`,
centre `ε⁻¹ • c` and weight `ε`. For a convex differentiable `ψ` such a minimiser exists
(`BcoDim.Lib.existsUnique_jointObj_min`), so the chosen point is one and has a partner `ws ∈ S` attaining the joint minimum.
Then `BcoDim.Lib.partialMin_attained_and_prox` at that minimiser gives the value identity, the proximal inequality on `S^⊥`
and the subgradient inequality of `ψ`; the last one is rewritten with `ε (ε⁻¹ • c) = c`.
-/

public section

open scoped RealInnerProductSpace

open BcoDim.Lib

namespace BcoDim.Count

/-- The kept point of the peel satisfies `KeptPointSpec`. -/
theorem keptPoint_spec : KeptPointSpec := by
  intro C E _ _ _ M o m S a c hε hcv hd hm ha hc
  have hw₀ : C.ε⁻¹ • c ∈ S := S.smul_mem _ hc
  obtain ⟨x', hx', w', hw', hmin, -⟩ :=
    existsUnique_jointObj_min E S (peelLevel M o C.lam C.κf) C.ε (C.ε⁻¹ • c) a hcv hd hε hw₀ ha
  have hex : ∃ x₀ : E, x₀ ∈ Sᗮ ∧ ∃ w ∈ S, ∀ x₁ ∈ Sᗮ, ∀ w₁ ∈ S,
      jointObj (peelLevel M o C.lam C.κf) C.ε (C.ε⁻¹ • c) a x₀ w ≤
        jointObj (peelLevel M o C.lam C.κf) C.ε (C.ε⁻¹ • c) a x₁ w₁ :=
    ⟨x', hx', w', hw', hmin⟩
  obtain ⟨hxs, ws, hws, hwsmin⟩ : keptPoint C M o S a c ∈ Sᗮ ∧ ∃ w ∈ S, ∀ x₁ ∈ Sᗮ, ∀ w₁ ∈ S,
      jointObj (peelLevel M o C.lam C.κf) C.ε (C.ε⁻¹ • c) a (keptPoint C M o S a c) w ≤
        jointObj (peelLevel M o C.lam C.κf) C.ε (C.ε⁻¹ • c) a x₁ w₁ :=
    Classical.epsilon_spec hex
  obtain ⟨h1, -, h3, h4, -⟩ :=
    partialMin_attained_and_prox E S (peelLevel M o C.lam C.κf) C.ε m (C.ε⁻¹ • c) a
      (keptPoint C M o S a c) ws hcv hε hm hw₀ ha hxs hws hwsmin
  refine ⟨hxs, h3, ws, hws, h1, fun y => ?_⟩
  have e : (a - keptPoint C M o S a c) - C.ε • (ws - C.ε⁻¹ • c) =
      (a - keptPoint C M o S a c) + (c - C.ε • ws) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
    abel
  have hy := h4 y
  rw [e] at hy
  exact hy

end BcoDim.Count
