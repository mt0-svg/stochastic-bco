/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Anchor.Learner.Factor
public import BcoDim.Oct30.Interfaces.Anchor.P1

@[expose] public section

/-!
# The decomposition at a point

Exact algebra of one round of the anchor's learner, at a point `v` (deterministic or not):

* the reads in whitened coordinates (`inner_rdG`, `inner_rdH`, `sigma_rdG`): with `u = S (μ - v)`,
  `⟨g, μ - v⟩ = D ⟨w, u⟩`, `|μ - v|²_H = λ D (⟨w, u⟩² - |u|²)`, `Σ g = D A w`;
* the one-step identity `Ψ' (v) - Ψ(v) = A_t(v) + B_t(v)` (`pot_step_eq`), with `Ψ(v) = ½ |μ - v|²_P = pot s v`,
  `A_t = linA`, `B_t = quadB` of the interface (P1);
* the split at a reference point `x⋆` with `b = x⋆ - v` (`linA_split`, `quadB_split`):
  `A_t(v) = A_t(x⋆) + ⟨-η g + κ H (μ - x⋆), b⟩ + (κ/2) |b|²_H` and `B_t(v) = B_t(x⋆) + ⟨u_t, b⟩`,
  `u_t = -κ η H Σ g`; every term that depends on `v` is linear or quadratic in `b` with a coefficient that does not.

Indexing as in `Anchor/Defs.lean`: the state `s` is the state before round `t`, the step reads
`D = dtrunc t Y_prev w Y` with `Y = φ(s.play w) + σ z`, and `Ψ'` is `pot` of `p.step t s w Y`.
-/

open MeasureTheory ProbabilityTheory Real ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace BcoDim.Oct30.Width

open BcoDim.Oct30.Anchor

variable {d : ℕ} (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ) (s : LGState d) (w : Euc d) (z : ℝ)

/-! ## The reads in whitened coordinates -/

theorem inner_rdG (v : Euc d) : ⟪rdG p φ σ t s w z, v⟫ = rdD p φ σ t s w z * ⟪w, s.S v⟫ := by
  rw [rdG, inner_smul_left, adjoint_inner_left]
  simp

theorem inner_rdH (a b : Euc d) :
    ⟪a, rdH p φ σ t s w z b⟫ = p.lam * rdD p φ σ t s w z * (⟪w, s.S a⟫ * ⟪w, s.S b⟫ - ⟪s.S a, s.S b⟫) := by
  simp only [rdH, smul_apply, ContinuousLinearMap.comp_apply,
    sub_apply, rankOne_apply, ContinuousLinearMap.id_apply, inner_smul_right,
    adjoint_inner_right, inner_sub_right]
  rw [real_inner_comm (s.S a) w]
  ring

/-- The read `H` is symmetric. -/
theorem rdH_symm (a b : Euc d) : ⟪a, rdH p φ σ t s w z b⟫ = ⟪b, rdH p φ σ t s w z a⟫ := by
  rw [inner_rdH, inner_rdH, real_inner_comm (s.S a) (s.S b)]
  ring

variable {s} in
/-- `Aᵀ Sᵀ = I` when `S A = I`. -/
theorem adjoint_A_adjoint_S (hSA : ∀ x, s.S (s.A x) = x) (x : Euc d) :
    adjoint s.A (adjoint s.S x) = x := by
  have h : s.S.comp s.A = ContinuousLinearMap.id ℝ (Euc d) := by ext1 y; exact hSA y
  rw [← ContinuousLinearMap.comp_apply, ← adjoint_comp, h, adjoint_id, ContinuousLinearMap.id_apply]

variable {s} in
/-- `Σ g = A Aᵀ g = D A w`. -/
theorem sigma_rdG (hSA : ∀ x, s.S (s.A x) = x) :
    s.A (adjoint s.A (rdG p φ σ t s w z)) = rdD p φ σ t s w z • s.A w := by
  rw [rdG, map_smul, adjoint_A_adjoint_S hSA, map_smul]

variable {s} in
/-- `B_t(v)` in whitened coordinates, `u = S(μ - v)`:
`(η²/2) D² |w|² - κηλ D² (|w|² - 1) ⟨w, u⟩ + (κη²/2) λ D³ (|w|² - 1) |w|²`. -/
theorem quadB_eq (hSA : ∀ x, s.S (s.A x) = x) (v : Euc d) :
    quadB p φ σ t s v w z =
      p.eta ^ 2 / 2 * rdD p φ σ t s w z ^ 2 * ‖w‖ ^ 2 -
        kap p * p.eta * p.lam * rdD p φ σ t s w z ^ 2 * (‖w‖ ^ 2 - 1) * ⟪w, s.S (s.mu - v)⟫ +
        kap p * p.eta ^ 2 / 2 * p.lam * rdD p φ σ t s w z ^ 3 * (‖w‖ ^ 2 - 1) * ‖w‖ ^ 2 := by
  simp only [quadB]
  rw [sigma_rdG p φ σ t w z hSA, inner_rdG, inner_rdH, inner_rdH]
  simp only [map_smul, inner_smul_left, inner_smul_right, hSA, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
  rw [real_inner_comm w (s.S (s.mu - v))]
  ring

/-- `A_t(v)` in whitened coordinates: `-η D ⟨w, u⟩ + (κ/2) λ D (⟨w, u⟩² - |u|²)`. -/
theorem linA_eq (v : Euc d) :
    linA p φ σ t s v w z =
      -p.eta * rdD p φ σ t s w z * ⟪w, s.S (s.mu - v)⟫ +
        kap p / 2 * (p.lam * rdD p φ σ t s w z) * (⟪w, s.S (s.mu - v)⟫ ^ 2 - ‖s.S (s.mu - v)‖ ^ 2) := by
  rw [linA, inner_rdG, inner_rdH, real_inner_self_eq_norm_sq]
  ring

/-! ## The one-step identity -/

/-- The coefficient of the precision step is `κ λ D`. -/
theorem precCoef_eq (D : ℝ) : p.precCoef D = kap p * p.lam * D := by
  simp only [LGPar.precCoef, kap]
  ring

variable {s} in
/-- **The one-step identity** (checked in exact arithmetic):
`Ψ_{t+1}(v) - Ψ_t(v) = A_t(v) + B_t(v)`, for a state with `S A = I` and a step whose square roots are what they
say. -/
theorem pot_step_eq (hSA : ∀ x, s.S (s.A x) = x)
    (h : StepOK (p.precCoef (rdD p φ σ t s w z)) w) (v : Euc d) :
    pot (p.step t s w (φ (s.play w) + σ * z)) v - pot s v =
      linA p φ σ t s v w z + quadB p φ σ t s v w z := by
  have h' : StepOK (p.precCoef (p.dtrunc t s.yprev w (φ (s.play w) + σ * z))) w := h
  rw [p.pot_step hSA h' v, linA_eq, quadB_eq p φ σ t w z hSA, pot]
  change (‖s.S (s.mu - v) - (p.eta * rdD p φ σ t s w z) • w‖ ^ 2 +
      p.precCoef (rdD p φ σ t s w z) * (⟪w, s.S (s.mu - v) - (p.eta * rdD p φ σ t s w z) • w⟫ ^ 2 -
        ‖s.S (s.mu - v) - (p.eta * rdD p φ σ t s w z) • w‖ ^ 2)) / 2 - ‖s.S (s.mu - v)‖ ^ 2 / 2 = _
  rw [precCoef_eq]
  have hn : ‖s.S (s.mu - v) - (p.eta * rdD p φ σ t s w z) • w‖ ^ 2 =
      ‖s.S (s.mu - v)‖ ^ 2 - 2 * (p.eta * rdD p φ σ t s w z) * ⟪w, s.S (s.mu - v)⟫ +
        (p.eta * rdD p φ σ t s w z) ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_comm]
    ring
  have hi : ⟪w, s.S (s.mu - v) - (p.eta * rdD p φ σ t s w z) • w⟫ =
      ⟪w, s.S (s.mu - v)⟫ - p.eta * rdD p φ σ t s w z * ‖w‖ ^ 2 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hn, hi]
  ring

/-! ## The split at a reference point -/

/-- The coefficient of the part of `A_t` linear in `b = x⋆ - v`: `X_lin = -η g + κ H (μ - x⋆)`. -/
noncomputable def linCoef (xs : Euc d) : Euc d :=
  -p.eta • rdG p φ σ t s w z + kap p • rdH p φ σ t s w z (s.mu - xs)

/-- The vector `u_t = -κ η H Σ g` of the part of `B_t` linear in `b`. -/
noncomputable def uVec : Euc d :=
  -(kap p * p.eta) • rdH p φ σ t s w z (s.A (adjoint s.A (rdG p φ σ t s w z)))

/-- **(D2) for `A_t`**: `A_t(v) = A_t(x⋆) + ⟨X_lin, b⟩ + (κ/2) |b|²_H`, `b = x⋆ - v`. -/
theorem linA_split (xs v : Euc d) :
    linA p φ σ t s v w z = linA p φ σ t s xs w z + ⟪linCoef p φ σ t s w z xs, xs - v⟫ +
      kap p / 2 * ⟪xs - v, rdH p φ σ t s w z (xs - v)⟫ := by
  have hv : s.mu - v = (s.mu - xs) + (xs - v) := by abel
  simp only [linA, linCoef]
  rw [hv, inner_add_right, map_add, inner_add_left, inner_add_right, inner_add_right,
    inner_add_left, inner_smul_left, inner_smul_left, rdH_symm p φ σ t s w z (s.mu - xs) (xs - v)]
  simp only [RCLike.conj_to_real]
  rw [real_inner_comm (xs - v) (rdG p φ σ t s w z),
    real_inner_comm (xs - v) (rdH p φ σ t s w z (s.mu - xs))]
  ring

/-- **(D2) for `B_t`**: `B_t(v) = B_t(x⋆) + ⟨u_t, b⟩`, `b = x⋆ - v`. -/
theorem quadB_split (xs v : Euc d) :
    quadB p φ σ t s v w z = quadB p φ σ t s xs w z + ⟪uVec p φ σ t s w z, xs - v⟫ := by
  have hv : s.mu - v = (s.mu - xs) + (xs - v) := by abel
  simp only [quadB, uVec]
  rw [hv, inner_add_left, inner_smul_left]
  simp only [RCLike.conj_to_real]
  rw [real_inner_comm (xs - v)]
  ring

end BcoDim.Oct30.Width
