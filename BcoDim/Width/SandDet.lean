/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.SandStep
public import TauCeti.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Lemma C.2 of the paper, the deterministic steps on real sequences and quadratic forms

The parts of the proof of Lemma C.2 of the paper that are statements about real sequences
and quadratic forms, free of the learner:

* `mul_exp_sum_le_of_rec`, `le_exp_mul_of_rec`: Step 2 at one direction. If `ρ_{r+1} = ρ_r (1 + y_r)` with
  `|y_r| ≤ ȳ ≤ 1/4`, the centred sums over `[t, T)` are at least `-ε_B`, the means at least `-a` and
  `Σ_{r<n} |y_r| ≤ b`, then `ρ_t ≤ exp(ε_B + n a + ȳ b) ρ_T` (through `log(1 + y) ≥ y - y²` and `y² ≤ ȳ |y|`);
* `abs_sub_sum_le_of_peel`: the peeling of Step 4 at one direction. With levels `ℓ_j = ρ_0 2^j`, the bound
  `|Σ_{r<n} 1{r < T, ρ_r ≤ ℓ_j} ρ_r (y_r - e_r)| ≤ ℓ_j ε_B` at every `j ≤ K` and `ρ_r ≤ E ρ_T` for `r ≤ T` give
  `|ρ_T - ρ_0 - Σ_{r<T} ρ_r e_r| ≤ 2 E ρ_T ε_B` (the least level above the past weights is at most twice the
  largest of them);
* `abs_inner_sub_inner_le`, `abs_norm_sq_sub_norm_sq_le`: the net steps for a positive semidefinite symmetric form
  and for `‖S ·‖²`;
* `norm_sq_le_precTrace`: `‖S x‖² ≤ tr(Sᵀ S) ‖x‖²`;
* `three_mul_pow_mul_le`: the count of the union bound.
-/

open MeasureTheory Real Finset
open scoped RealInnerProductSpace
open BcoDim.Anchor

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Width

variable {d : ℕ}

/-! ## Step 2 at one direction -/

section Chain

variable (ρ y : ℕ → ℝ)

/-- `ρ_t exp(Σ_{t ≤ r < T} (y_r - y_r²)) ≤ ρ_T` when `ρ_{r+1} = ρ_r (1 + y_r)` and `|y_r| ≤ 1/4`. -/
theorem mul_exp_sum_le_of_rec (hρ : ∀ r, 0 ≤ ρ r) (hrec : ∀ r, ρ (r + 1) = ρ r * (1 + y r))
    (hy : ∀ r, |y r| ≤ 1 / 4) {t T : ℕ} (htT : t ≤ T) :
    ρ t * exp (∑ r ∈ Ico t T, (y r - y r ^ 2)) ≤ ρ T := by
  induction T, htT using Nat.le_induction with
  | base => simp
  | succ T htT ih =>
    rw [sum_Ico_succ_top htT, exp_add, hrec, ← mul_assoc]
    exact mul_le_mul ih (exp_sub_sq_le_one_add (hy T)) (exp_pos _).le (hρ T)

/-- **Step 2 at one direction**: `ρ_t ≤ exp(ε_B + n a + ȳ b) ρ_T`. -/
theorem le_exp_mul_of_rec (hρ : ∀ r, 0 ≤ ρ r) (hrec : ∀ r, ρ (r + 1) = ρ r * (1 + y r))
    {ybar : ℝ} (hy : ∀ r, |y r| ≤ ybar) (hybar : ybar ≤ 1 / 4) (e : ℕ → ℝ) {a εB b : ℝ} (ha : 0 ≤ a)
    {n t T : ℕ} (htT : t ≤ T) (hTn : T ≤ n)
    (he : ∀ r ∈ Ico t T, -a ≤ e r) (h1 : -εB ≤ ∑ r ∈ Ico t T, (y r - e r))
    (h2 : ∑ r ∈ range n, |y r| ≤ b) :
    ρ t ≤ exp (εB + n * a + ybar * b) * ρ T := by
  have hy4 : ∀ r, |y r| ≤ 1 / 4 := fun r => (hy r).trans hybar
  have hy0 : 0 ≤ ybar := (abs_nonneg _).trans (hy 0)
  have hmain := mul_exp_sum_le_of_rec ρ y hρ hrec hy4 htT
  have hsq : ∑ r ∈ Ico t T, y r ^ 2 ≤ ybar * b := by
    calc ∑ r ∈ Ico t T, y r ^ 2 ≤ ∑ r ∈ Ico t T, ybar * |y r| :=
          sum_le_sum fun r _ => by
            rw [← sq_abs, sq]
            exact mul_le_mul_of_nonneg_right (hy r) (abs_nonneg _)
      _ = ybar * ∑ r ∈ Ico t T, |y r| := by rw [mul_sum]
      _ ≤ ybar * ∑ r ∈ range n, |y r| := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ fun r _ _ => abs_nonneg _) hy0
          intro r hr
          simp only [mem_Ico, mem_range] at hr ⊢
          omega
      _ ≤ ybar * b := mul_le_mul_of_nonneg_left h2 hy0
  have he' : -(n * a) ≤ ∑ r ∈ Ico t T, e r := by
    have h : ∑ _r ∈ Ico t T, (-a) ≤ ∑ r ∈ Ico t T, e r := sum_le_sum he
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul] at h
    have hc : ((T - t : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.sub_le T t).trans hTn
    have : ((T - t : ℕ) : ℝ) * a ≤ n * a := mul_le_mul_of_nonneg_right hc ha
    linarith
  have hsum : -(εB + n * a + ybar * b) ≤ ∑ r ∈ Ico t T, (y r - y r ^ 2) := by
    rw [sum_sub_distrib]
    rw [sum_sub_distrib] at h1
    linarith
  calc ρ t = ρ t * exp (∑ r ∈ Ico t T, (y r - y r ^ 2)) * exp (-(∑ r ∈ Ico t T, (y r - y r ^ 2))) := by
        rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    _ ≤ ρ T * exp (εB + n * a + ybar * b) :=
        mul_le_mul hmain (exp_le_exp.2 (by linarith)) (exp_pos _).le (hρ T)
    _ = exp (εB + n * a + ybar * b) * ρ T := mul_comm _ _

end Chain

/-! ## The peeling of Step 4 at one direction -/

section Peel

variable (ρ y e : ℕ → ℝ)

/-- `Σ_{r<n} 1{t ≤ r < T} (-1) f_r = -Σ_{t ≤ r < T} f_r` for `T ≤ n`. -/
theorem sum_range_ind_neg_mul {t T n : ℕ} (hTn : T ≤ n) (f : ℕ → ℝ) :
    ∑ r ∈ range n, (if t ≤ r ∧ r < T then (-1 : ℝ) else 0) * f r = -∑ r ∈ Ico t T, f r := by
  simp only [ite_mul, neg_one_mul, zero_mul]
  rw [← sum_filter, ← sum_neg_distrib]
  congr 1
  ext r
  simp only [mem_filter, mem_range, mem_Ico]
  omega

/-- **The peeling at one direction**: `|ρ_T - ρ_0 - Σ_{r<T} ρ_r e_r| ≤ 2 E ρ_T ε_B`. -/
theorem abs_sub_sum_le_of_peel (hρ : ∀ r, 0 ≤ ρ r) (hrec : ∀ r, ρ (r + 1) = ρ r * (1 + y r))
    {n T K : ℕ} (hTn : T ≤ n) {εB E0 : ℝ} (hεB : 0 ≤ εB) (hE0 : 0 ≤ E0)
    (hK : ∀ r < T, ρ r ≤ ρ 0 * 2 ^ K)
    (hB : ∀ j ≤ K, |∑ r ∈ range n, ((if r < T ∧ ρ r ≤ ρ 0 * 2 ^ j then ρ r else 0) * y r -
        (if r < T ∧ ρ r ≤ ρ 0 * 2 ^ j then ρ r else 0) * e r)| ≤ ρ 0 * 2 ^ j * εB)
    (hS2 : ∀ r ≤ T, ρ r ≤ E0 * ρ T) :
    |ρ T - ρ 0 - ∑ r ∈ range T, ρ r * e r| ≤ 2 * E0 * ρ T * εB := by
  classical
  have hex : ∃ j, ∀ r < T, ρ r ≤ ρ 0 * 2 ^ j := ⟨K, hK⟩
  obtain ⟨j, hjK, hjT, hlev⟩ : ∃ j ≤ K, (∀ r < T, ρ r ≤ ρ 0 * 2 ^ j) ∧ ρ 0 * 2 ^ j ≤ 2 * E0 * ρ T := by
    refine ⟨Nat.find hex, Nat.find_min' hex hK, Nat.find_spec hex, ?_⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, pow_zero, mul_one]
      have h1 := hS2 0 (Nat.zero_le _)
      have h2 : 0 ≤ E0 * ρ T := mul_nonneg hE0 (hρ T)
      linarith
    · have hnot := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      obtain ⟨r, hr⟩ := not_forall.1 hnot
      obtain ⟨hrT, hrl⟩ := not_imp.1 hr
      have h1 := hS2 r hrT.le
      have hpow : (2 : ℝ) ^ Nat.find hex = 2 * 2 ^ (Nat.find hex - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [hpow]
      have := not_le.1 hrl
      nlinarith
  have htel : ∑ r ∈ range T, ρ r * y r = ρ T - ρ 0 := by
    rw [← sum_range_sub ρ T]
    refine sum_congr rfl fun r _ => ?_
    rw [hrec]
    ring
  have hzero : ∀ r ∈ range n, r ∉ range T →
      (if r < T ∧ ρ r ≤ ρ 0 * 2 ^ j then ρ r else 0) * y r -
        (if r < T ∧ ρ r ≤ ρ 0 * 2 ^ j then ρ r else 0) * e r = 0 := by
    intro r _ hr
    have h : ¬ (r < T ∧ ρ r ≤ ρ 0 * 2 ^ j) := fun h => hr (mem_range.2 h.1)
    rw [ite_eq_right h]
    ring
  have hsum : ∑ r ∈ range n, ((if r < T ∧ ρ r ≤ ρ 0 * 2 ^ j then ρ r else 0) * y r -
        (if r < T ∧ ρ r ≤ ρ 0 * 2 ^ j then ρ r else 0) * e r) =
      ∑ r ∈ range T, (ρ r * y r - ρ r * e r) := by
    rw [← sum_subset (range_subset_range.2 hTn) hzero]
    refine sum_congr rfl fun r hr => ?_
    have hrT := mem_range.1 hr
    rw [ite_eq_left ⟨hrT, hjT r hrT⟩]
  have hBj := hB j hjK
  rw [hsum, sum_sub_distrib, htel] at hBj
  calc |ρ T - ρ 0 - ∑ r ∈ range T, ρ r * e r| ≤ ρ 0 * 2 ^ j * εB := hBj
    _ ≤ 2 * E0 * ρ T * εB := mul_le_mul_of_nonneg_right hlev hεB

end Peel

/-! ## Quadratic forms on a net -/

/-- `|‖a‖² - ‖b‖²| ≤ ‖a - b‖ ‖a + b‖`. -/
theorem abs_norm_sq_sub_norm_sq_le' (a b : Euc d) : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ ‖a - b‖ * ‖a + b‖ := by
  have h : ‖a‖ ^ 2 - ‖b‖ ^ 2 = ⟪a - b, a + b⟫ := by
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm a b]
    ring
  rw [h]
  exact abs_real_inner_le_norm _ _

/-- The net step for `‖S ·‖²`: with `‖S v‖² ≤ c ‖v‖²`, `|‖S z‖² - ‖S x‖²| ≤ 2 c ε` for `‖z - x‖ ≤ ε`,
`‖z‖, ‖x‖ ≤ 1`. -/
theorem abs_norm_sq_sub_norm_sq_le {S : Euc d →L[ℝ] Euc d} {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ v, ‖S v‖ ^ 2 ≤ c * ‖v‖ ^ 2) {z x : Euc d} {ε : ℝ} (hzx : ‖z - x‖ ≤ ε) (hz : ‖z‖ ≤ 1)
    (hx : ‖x‖ ≤ 1) : |‖S z‖ ^ 2 - ‖S x‖ ^ 2| ≤ 2 * c * ε := by
  have hn : ∀ v, ‖S v‖ ≤ √c * ‖v‖ := fun v => Real.le_sqrt_mul_of_sq_le_mul (norm_nonneg _) (hc v)
  have h1 : ‖S z - S x‖ ≤ √c * ε := by
    rw [← map_sub]
    exact (hn _).trans (mul_le_mul_of_nonneg_left hzx (sqrt_nonneg _))
  have h2 : ‖S z + S x‖ ≤ √c * 2 := by
    rw [← map_add]
    refine (hn _).trans (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _))
    exact (norm_add_le _ _).trans (by linarith)
  have hε : 0 ≤ ε := (norm_nonneg _).trans hzx
  calc |‖S z‖ ^ 2 - ‖S x‖ ^ 2| ≤ ‖S z - S x‖ * ‖S z + S x‖ := abs_norm_sq_sub_norm_sq_le' _ _
    _ ≤ (√c * ε) * (√c * 2) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = 2 * c * ε := by rw [show √c * ε * (√c * 2) = 2 * (√c * √c) * ε by ring, mul_self_sqrt hc0]

/-- The net step for a positive semidefinite symmetric form `Q(u) = ⟨u, H u⟩ ≤ c ‖u‖²`:
`|Q(z) - Q(x)| ≤ 2 c ε` for `‖z - x‖ ≤ ε`, `‖z‖, ‖x‖ ≤ 1` (from `Q(2 (z - x) ± ε (z + x)) ≥ 0`). -/
theorem abs_inner_sub_inner_le {H : Euc d →L[ℝ] Euc d} (hsym : ∀ u v, ⟪u, H v⟫ = ⟪v, H u⟫)
    (hpos : ∀ u, 0 ≤ ⟪u, H u⟫) {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ u, ⟪u, H u⟫ ≤ c * ‖u‖ ^ 2) {z x : Euc d}
    {ε : ℝ} (hε : 0 < ε) (hzx : ‖z - x‖ ≤ ε) (hz : ‖z‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    |⟪z, H z⟫ - ⟪x, H x⟫| ≤ 2 * c * ε := by
  set u := z - x
  set v := z + x
  have hB : ⟪z, H z⟫ - ⟪x, H x⟫ = ⟪u, H v⟫ := by
    simp only [u, v, map_add, inner_add_right, inner_sub_left]
    rw [hsym x z]
    ring
  have hexp : ∀ a b : ℝ, ⟪a • u + b • v, H (a • u + b • v)⟫ =
      a ^ 2 * ⟪u, H u⟫ + 2 * a * b * ⟪u, H v⟫ + b ^ 2 * ⟪v, H v⟫ := by
    intro a b
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [hsym v u]
    ring
  have hQu : ⟪u, H u⟫ ≤ c * ε ^ 2 :=
    (hc u).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzx 2) hc0)
  have hv : ‖v‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
  have hQv : ⟪v, H v⟫ ≤ c * 4 := by
    refine (hc v).trans (mul_le_mul_of_nonneg_left ?_ hc0)
    nlinarith [norm_nonneg v]
  have h1 := hpos ((2 : ℝ) • u + ε • v)
  have h2 := hpos ((2 : ℝ) • u + (-ε) • v)
  rw [hexp] at h1 h2
  have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
  have hv2 : ε ^ 2 * ⟪v, H v⟫ ≤ ε ^ 2 * (c * 4) := mul_le_mul_of_nonneg_left hQv hε2
  rw [hB, abs_le]
  constructor
  · have key : 4 * ε * (-⟪u, H v⟫) ≤ 4 * ε * (2 * c * ε) := by nlinarith
    have := le_of_mul_le_mul_left key (by positivity)
    linarith
  · have key : 4 * ε * ⟪u, H v⟫ ≤ 4 * ε * (2 * c * ε) := by nlinarith
    exact le_of_mul_le_mul_left key (by positivity)

/-- `‖S x‖² ≤ tr(Sᵀ S) ‖x‖²`, with `tr(Sᵀ S) = Σ_i ‖S e_i‖²` (`precTrace`). -/
theorem norm_sq_le_precTrace (S : Euc d →L[ℝ] Euc d) (x : Euc d) : ‖S x‖ ^ 2 ≤ precTrace S * ‖x‖ ^ 2 := by
  have hx : x = ∑ i, x i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  have h1 : ‖S x‖ ≤ ∑ i, |x i| * ‖S (EuclideanSpace.single i (1 : ℝ))‖ := by
    conv_lhs => rw [hx]
    rw [map_sum]
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
    rw [map_smul, norm_smul, Real.norm_eq_abs]
  have h2 := sum_mul_sq_le_sq_mul_sq univ (fun i => |x i|) (fun i => ‖S (EuclideanSpace.single i (1 : ℝ))‖)
  have hxn : ‖x‖ ^ 2 = ∑ i, |x i| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  calc ‖S x‖ ^ 2 ≤ (∑ i, |x i| * ‖S (EuclideanSpace.single i (1 : ℝ))‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ i, |x i| ^ 2) * ∑ i, ‖S (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 := h2
    _ = precTrace S * ‖x‖ ^ 2 := by rw [hxn, precTrace, mul_comm]

/-! ## The count of the union bound -/

/-- `(3 A)^d X ≤ A^{3 d}` when `3 X ≤ A²`, `A ≥ 2`, `d ≥ 1`. -/
theorem three_mul_pow_mul_le {A X : ℝ} (hA : 2 ≤ A) (hX : 0 ≤ X) (h : 3 * X ≤ A ^ 2) {d : ℕ} (hd : 1 ≤ d) :
    (3 * A) ^ d * X ≤ A ^ (3 * d) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have h3 : (3 : ℝ) ≤ A ^ 2 := by nlinarith
  have h1 : (3 : ℝ) ^ e ≤ (A ^ 2) ^ e := pow_le_pow_left₀ (by norm_num) h3 e
  have hA0 : 0 ≤ A := by linarith
  calc (3 * A) ^ (e + 1) * X = (3 ^ e * (3 * X)) * A ^ (e + 1) := by ring
    _ ≤ ((A ^ 2) ^ e * A ^ 2) * A ^ (e + 1) := by gcongr
    _ = A ^ (3 * (e + 1)) := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        congr 1
        ring

end BcoDim.Width
