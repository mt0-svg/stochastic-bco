/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PRun.Spec.Run

/-!
# Interface: the induction of Theorem "The count" (d) on the good event, as real arithmetic

At stage `t ≤ N` of the loop, on the event that every record before `t` is good and the two running sums stay below
`a_Y = x K²/3`, the telescoped step bounds give

`Ψ̂_t ≤ Ψ̂_0 + Σ_{i<t} (D_i + k J_ū + (3 A_{i+1}/4) ‖ε_i‖² - (A_{i+1}/8) ‖v_i‖²) + Y + t m`

with `D_i ≤ K D` (the pathwise terms), `Y` the centred sum of the solve terms (`m = K c̄ c_s` its centring) and
`Σ_{i<t} (3 A_{i+1}/4) ‖ε_i‖²` the sum of the squares, both below `a_Y`. With `Ψ̂_t ≥ A_t J(ξ_t)` and the proviso
`(C_run + 1)(D + c̄ c_s) ≤ x/3`:

* `J(ξ_t) ≤ J_good` (the potential, `J_ū ≤ J_good`);
* `Σ_{i<t} ‖v̂_i‖ ≤ N^{1/2} (V_sq^{1/2} + (4x/(9 c_A))^{1/2})` when `‖v̂_i‖ ≤ ‖v_i‖ + ‖ε_i‖`
  (`Σ ‖v_i‖² ≤ V_sq` from the term `-(A_{i+1}/8) ‖v_i‖²`, `Σ ‖ε_i‖² ≤ 4x/(9 c_A)` from the squares, Cauchy and Schwarz);
* at `t = N`, `J(ξ_N) ≤ c_out` (Theorem "The count" (e); `C_run K ≤ N`).

`GoodIndSpec` states it on reals: `vsq i`, `esq i`, `vh i` stand for `‖v_i‖²`, `‖ε_i‖²`, `‖v̂_i‖`, and `Jξ` for
`J(ξ_t)`.

Junk values: `Real.sqrt` of nonnegative reals; `P.wA`, `P.aY` positive under `Valid`.
-/

@[expose] public section

namespace BcoDim.PRun

/-- The induction of Theorem "The count" (d) at stage `t`, on reals. -/
def GoodIndSpec : Prop :=
  ∀ (P : PSParams) (t : ℕ) (psi Ψ0 Y Jξ : ℝ) (vsq esq vh D : ℕ → ℝ),
    P.Valid → t ≤ P.N → (∀ i, 0 ≤ vsq i) → (∀ i, 0 ≤ esq i) → (∀ i, 0 ≤ vh i) →
    (∀ i, vh i ≤ Real.sqrt (vsq i) + Real.sqrt (esq i)) → (∀ i < t, D i ≤ P.K * P.Dc) →
    Ψ0 ≤ (P.cA * P.Jxi0 + 1 / 2) * P.K ^ 2 → Y < P.aY →
    ∑ i ∈ Finset.range t, 3 * P.wA (i + 1) / 4 * esq i < P.aY →
    psi ≤ Ψ0 + ∑ i ∈ Finset.range t,
        (D i + P.kk * P.Jub + 3 * P.wA (i + 1) / 4 * esq i - P.wA (i + 1) / 8 * vsq i) +
      Y + t * (P.K * (P.cbar * P.cs)) →
    0 ≤ Jξ → P.wA t * Jξ ≤ psi →
    Jξ ≤ P.Jgood ∧
      ∑ i ∈ Finset.range t, vh i ≤ Real.sqrt P.N * (Real.sqrt P.Vsq + Real.sqrt (4 * P.x / (9 * P.cA))) ∧
      (t = P.N → Jξ ≤ P.cout)

end BcoDim.PRun
