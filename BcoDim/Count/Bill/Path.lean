/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.RunTrace

/-!
# The path ball of the run's centres

The run's trace (RunTrace.lean) satisfies the momentum identity `γ_a (z_k - x_k) = (a_k - γ_a)(x_k - x_{k-1})` at
every index whose records before it have their centres (`gamma_smul_zOf_sub_xOf`); each record step alone gives the
identity at the next index, from `a_{k+1}² = γ_a A_{k+1}`. Hence the centre `y_k = x_k + (a_{k+1}/A_{k+1})(z_k - x_k)`
moves `x_k` by `wβ(k+1)(x_k - x_{k-1})`, at most `‖x_k - x_{k-1}‖` (`norm_cenAt_sub_le`), and with every step of
the trace at most `r` the centre of stage `k` lies within `(k + 1) r` of `x₀` (`norm_cenAt_sub_x0_le`).
-/

public section

open scoped RealInnerProductSpace

namespace BcoDim.Count.Run

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : CountParams)

/-- The centre as `x + (γ_a / a_{k+1})(z - x)`. -/
private lemma cenAt_eq (hγ : 0 < C.γa) (k : ℕ) (x z : E) :
    cenAt C k x z = x + (C.γa / wa C.γa (k + 1)) • (z - x) := by
  have hA : 0 < wA C.γa (k + 1) := wA_pos hγ k
  have ha : 0 < wa C.γa (k + 1) := wa_succ_pos hγ k
  have hsq : wa C.γa (k + 1) ^ 2 = C.γa * wA C.γa (k + 1) := wa_sq hγ k
  have hs : wa C.γa (k + 1) / wA C.γa (k + 1) = C.γa / wa C.γa (k + 1) := by
    rw [div_eq_div_iff hA.ne' ha.ne', ← pow_two]
    exact hsq
  have hAk : wA C.γa k = wA C.γa (k + 1) - wa C.γa (k + 1) := by
    rw [wA_succ]; ring
  have c1 : (wA C.γa (k + 1))⁻¹ * wA C.γa k = 1 - C.γa / wa C.γa (k + 1) := by
    rw [hAk, ← hs, mul_sub, inv_mul_cancel₀ hA.ne', div_eq_inv_mul]
  have c2 : (wA C.γa (k + 1))⁻¹ * wa C.γa (k + 1) = C.γa / wa C.γa (k + 1) := by
    rw [← hs, div_eq_inv_mul]
  unfold cenAt
  rw [smul_add, smul_smul, smul_smul, c1, c2]
  module

/-- The steps of the trace telescope: `‖x_k - x₀‖ ≤ k r`. -/
private lemma norm_xOf_sub_le (x0 : E) (h : ℕ → Rec E) {r : ℝ} :
    ∀ k : ℕ, (∀ j < k, ‖xOf C x0 h (j + 1) - xOf C x0 h j‖ ≤ r) →
      ‖xOf C x0 h k - x0‖ ≤ (k : ℝ) * r
  | 0, _ => by simp [xOf]
  | k + 1, hs => by
    have ih := norm_xOf_sub_le x0 h k (fun j hj => hs j (Nat.lt_succ_of_lt hj))
    have h1 := hs k (Nat.lt_succ_self k)
    have e : xOf C x0 h (k + 1) - x0 = (xOf C x0 h (k + 1) - xOf C x0 h k) + (xOf C x0 h k - x0) := by
      abel
    have e2 : ((k + 1 : ℕ) : ℝ) * r = (k : ℝ) * r + r := by
      push_cast; ring
    rw [e, e2]
    calc ‖(xOf C x0 h (k + 1) - xOf C x0 h k) + (xOf C x0 h k - x0)‖
        ≤ ‖xOf C x0 h (k + 1) - xOf C x0 h k‖ + ‖xOf C x0 h k - x0‖ := norm_add_le _ _
      _ ≤ r + (k : ℝ) * r := add_le_add h1 ih
      _ = (k : ℝ) * r + r := by ring

/-- The one-step identity in a module, with the scalar relation `a s = γ` substituted away. -/
private lemma momentum_step {V : Type} [AddCommGroup V] [Module ℝ V] (γ a s : ℝ) (hs : a * s = γ)
    (X Z g : V) :
    γ • (Z - a • g - (X + s • (Z - X) - γ • g)) = (a - γ) • (X + s • (Z - X) - γ • g - X) := by
  subst hs
  module

/-- The momentum identity of the run's trace. -/
theorem gamma_smul_zOf_sub_xOf (hγ : 0 < C.γa) (x0 : E) (h : ℕ → Rec E) :
    ∀ k, (∀ j < k, ry (h j) = cenAt C j (xOf C x0 h j) (zOf C x0 h j)) →
      C.γa • (zOf C x0 h k - xOf C x0 h k) = (wa C.γa k - C.γa) • (xOf C x0 h k - xmOf C x0 h k) := by
  intro k
  cases k with
  | zero => simp [zOf, xOf, xmOf]
  | succ j =>
    intro hy
    have hc := hy j (Nat.lt_succ_self j)
    have ha : wa C.γa (j + 1) ≠ 0 := (wa_succ_pos hγ j).ne'
    have hs : wa C.γa (j + 1) * (C.γa / wa C.γa (j + 1)) = C.γa := by
      field_simp
    simp only [zOf, xOf, xmOf]
    rw [hc, cenAt_eq C hγ j]
    exact momentum_step C.γa (wa C.γa (j + 1)) (C.γa / wa C.γa (j + 1)) hs
      (xOf C x0 h j) (zOf C x0 h j) (rStep (h j))

/-- The centre moves `x` by at most `‖x - x₋‖` under the momentum identity. -/
theorem norm_cenAt_sub_le (hγ : 0 < C.γa) (k : ℕ) (x xm z : E)
    (hmom : C.γa • (z - x) = (wa C.γa k - C.γa) • (x - xm)) :
    ‖cenAt C k x z - x‖ ≤ ‖x - xm‖ := by
  have ha : 0 < wa C.γa (k + 1) := wa_succ_pos hγ k
  have hd : cenAt C k x z - x = wβ C.γa (k + 1) • (x - xm) := by
    have e1 : (C.γa / wa C.γa (k + 1)) • (z - x) = (wa C.γa (k + 1))⁻¹ • (C.γa • (z - x)) := by
      rw [smul_smul, div_eq_inv_mul]
    rw [cenAt_eq C hγ k, add_sub_cancel_left, e1, hmom, wβ_succ, smul_smul]
    module
  rw [hd, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_wβ_le hγ _)

/-- The centre of stage `k` lies within `(k + 1) r` of `x₀` when every step of the trace before `k` is at most `r`. -/
theorem norm_cenAt_sub_x0_le (hγ : 0 < C.γa) (x0 : E) (h : ℕ → Rec E) (k : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hy : ∀ j < k, ry (h j) = cenAt C j (xOf C x0 h j) (zOf C x0 h j))
    (hstep : ∀ j < k, ‖xOf C x0 h (j + 1) - xOf C x0 h j‖ ≤ r) :
    ‖cenAt C k (xOf C x0 h k) (zOf C x0 h k) - x0‖ ≤ (k + 1) * r := by
  have hmom := gamma_smul_zOf_sub_xOf C hγ x0 h k hy
  have hc := norm_cenAt_sub_le C hγ k (xOf C x0 h k) (xmOf C x0 h k) (zOf C x0 h k) hmom
  have hxm : ‖xOf C x0 h k - xmOf C x0 h k‖ ≤ r := by
    cases k with
    | zero => simp [xOf, xmOf, hr]
    | succ m =>
      simp only [xmOf]
      exact hstep m (Nat.lt_succ_self m)
  have hA := norm_xOf_sub_le C x0 h k hstep
  have htri := norm_sub_le_norm_sub_add_norm_sub (cenAt C k (xOf C x0 h k) (zOf C x0 h k))
    (xOf C x0 h k) x0
  have e : ((k : ℝ) + 1) * r = (k : ℝ) * r + r := by ring
  rw [e]
  linarith

end BcoDim.Count.Run
