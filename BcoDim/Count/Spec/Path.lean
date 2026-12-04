/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

@[expose] public section

/-!
# Interface: the induction of the count on a path, on reals

The energy lemma, the potential lemma and the induction, with the stages numbered `0, 1, ...`: stage `j` takes the
state `j` to the state `j + 1`. Each stage's inequality is a hypothesis that holds when the bounds hold at the state
before it (the energy step reads the energy before the stage through the span's bounds, the potential step reads the
potential before the stage through `‖z - u‖`); the sign sums and the ledgers of the martingales are hypotheses at every
stage (on the good event they are the ledgers' levels, which the solve and the levels of a run establish).

* `EnergyPathSpec` (the energy lemma): with the energy step
  `E_{j+1} + (γ_a/4)‖g_j‖² ≤ E_j - γ_a Z_j + s G` when `E_j ≤ E_max G`, the split `Z_j = Z^ex_j + X_j - Q_j`
  (`X_j = ⟪θ* - 2x*, ς⟫`, `Q_j = ‖ς‖²`), the sign sums `γ_a Σ (Z^ex)₋ ≤ c_s G` (the sign sums lemma, which reads
  the energy before the stage), the ledgers `-γ_a Σ X ≤ m G` and `γ_a Σ Q ≤ q G`, and the budget
  `E₀ + k s + c_s + m + q ≤ E_max`: at every state `j ≤ k`, `E_j + (γ_a/4) Σ_{i<j} ‖g_i‖² ≤ E_max G` and
  `γ_a Σ_{i<j} Z^ex_i ≤ (E₀ + k s + m + q) G`.
* `PotPathSpec` (the potential lemma): with the potential step
  `P_{j+1} ≤ P_j + A'_j (s G - γ_a Z_j) + a_j (λ' ℓ_j - Y_j + d G)` when `P_j ≤ P̄ D²` (`A'_j`, `a_j` the weights of
  stage `j`, at most `A_K` and `a_K`, `Σ a ≤ A_K`; `ℓ_j ≥ 0` the lead, `Y_j = ⟪ς_j, u⟫`), the sign sums, the weighted
  ledger `-γ_a Σ A'_j X_j ≤ A_K m G`, the ledger `γ_a Σ Q ≤ q G`, the ledger of (M-u)
  `-Σ a_j Y_j ≤ (Σ a_j) b G + μ D²`, the lead's sum `λ' Σ ℓ ≤ L`, and the closing inequality: at every state `j ≤ k`,
  `P_j ≤ P_0 + A_K (k s + c_s + m + q + d + b) G + a_K L + μ D²`.
-/

open Finset

namespace BcoDim.Count

/-- The energy lemma on reals: the energy and the upper sums of the sign terms along the stages `0, ..., k - 1`. -/
def EnergyPathSpec : Prop :=
  ∀ (k : ℕ) (en gn Z Zex Xs Q : ℕ → ℝ) (γa G Emax E0 spn cs mς bq : ℝ),
    0 < γa → 0 < G → 0 ≤ spn → 0 ≤ cs → 0 ≤ mς → 0 ≤ bq →
    en 0 ≤ E0 * G → (∀ j, 0 ≤ en j) → (∀ j, 0 ≤ gn j) →
    (∀ j < k, en j ≤ Emax * G → en (j + 1) + γa / 4 * gn j ≤ en j - γa * Z j + spn * G) →
    (∀ j < k, Z j = Zex j + Xs j - Q j) →
    (∀ j < k, (∀ i ≤ j, en i + γa / 4 * ∑ l ∈ range i, gn l ≤ Emax * G) →
      γa * ∑ i ∈ range (j + 1), max (-Zex i) 0 ≤ cs * G) →
    (∀ j < k, -(γa * ∑ i ∈ range (j + 1), Xs i) ≤ mς * G) →
    (∀ j < k, γa * ∑ i ∈ range (j + 1), Q i ≤ bq * G) →
    E0 + k * spn + cs + mς + bq ≤ Emax →
    ∀ j ≤ k, en j + γa / 4 * ∑ i ∈ range j, gn i ≤ Emax * G ∧
      γa * ∑ i ∈ range j, Zex i ≤ (E0 + k * spn + mς + bq) * G

/-- The potential lemma on reals: the potential along the stages `0, ..., k - 1`. -/
def PotPathSpec : Prop :=
  ∀ (k : ℕ) (po Aw aw ℓ Zex Xs Q Xu : ℕ → ℝ) (γa G D Pbar sps dr cs mς bq bu μ Lt AK aK lam : ℝ),
    0 < γa → 0 < G → 0 < lam → 0 ≤ AK → 0 ≤ aK →
    0 ≤ sps → 0 ≤ dr → 0 ≤ cs → 0 ≤ mς → 0 ≤ bq → 0 ≤ bu → 0 ≤ μ → 0 ≤ Lt →
    (∀ j < k, 0 ≤ Aw j ∧ Aw j ≤ AK) → (∀ j < k, 0 ≤ aw j ∧ aw j ≤ aK) →
    (∀ j < k, ∑ i ∈ range (j + 1), aw i ≤ AK) →
    (∀ j < k, 0 ≤ ℓ j) → (∀ j < k, 0 ≤ Q j) →
    (∀ j < k, po j ≤ Pbar * D ^ 2 →
      po (j + 1) ≤ po j + Aw j * (sps * G - γa * (Zex j + Xs j - Q j)) + aw j * (lam * ℓ j - Xu j + dr * G)) →
    (∀ j < k, γa * ∑ i ∈ range (j + 1), max (-Zex i) 0 ≤ cs * G) →
    (∀ j < k, -(γa * ∑ i ∈ range (j + 1), Aw i * Xs i) ≤ AK * mς * G) →
    (∀ j < k, γa * ∑ i ∈ range (j + 1), Q i ≤ bq * G) →
    (∀ j < k, -∑ i ∈ range (j + 1), aw i * Xu i ≤ (∑ i ∈ range (j + 1), aw i) * bu * G + μ * D ^ 2) →
    (∀ j < k, lam * ∑ i ∈ range (j + 1), ℓ i ≤ Lt) →
    po 0 + AK * (k * sps + cs + mς + bq + dr + bu) * G + aK * Lt + μ * D ^ 2 ≤ Pbar * D ^ 2 →
    ∀ j ≤ k, po j ≤ po 0 + AK * (k * sps + cs + mς + bq + dr + bu) * G + aK * Lt + μ * D ^ 2

end BcoDim.Count
