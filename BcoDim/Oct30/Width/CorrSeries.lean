/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Width.MarkovPoly
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Markov's inequality for a multi-indexed power series

For `c : (ι → ℕ) → ℝ` absolutely summable, `ser c r = Σ_α r^{|α|} c_α`. If `ser c` is nondecreasing
on `[0, 1/2]` and `N ≥ 1`, then `Σ_m c_{e_m} ≤ 2 N² (ser c (1/2) - c_0 + 2^{-N} Σ_α |c_α|)`
(`markov_series`): Markov's inequality (`deriv_zero_le_of_bounds`) for the cut of the series at degree
`N`, whose distance to the series on `[0, 1/2]` is at most `2^{-N-1} Σ_α |c_α|`.
-/

open Polynomial

namespace BcoDim.Oct30.Width.Markov

variable {ι : Type*} [Fintype ι]

/-- The total degree `|α| = Σ_i α_i`. -/
def deg (α : ι → ℕ) : ℕ := ∑ i, α i

/-- The series `Σ_α r^{|α|} c_α`. -/
noncomputable def ser (c : (ι → ℕ) → ℝ) (r : ℝ) : ℝ := ∑' α, r ^ deg α * c α

theorem deg_eq_zero {α : ι → ℕ} : deg α = 0 ↔ α = 0 := by
  simp only [deg, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, funext_iff, Pi.zero_apply]

theorem deg_eq_one [DecidableEq ι] {α : ι → ℕ} : deg α = 1 ↔ ∃ m, α = Pi.single m 1 := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ : ∃ m, α m ≠ 0 := by
      by_contra! h0
      have : deg α = 0 := deg_eq_zero.2 (funext h0)
      omega
    have hsplit := Finset.add_sum_erase Finset.univ α (Finset.mem_univ m)
    have hm1 : α m = 1 := by unfold deg at h; omega
    have hrest : ∑ i ∈ Finset.univ.erase m, α i = 0 := by unfold deg at h; omega
    rw [Finset.sum_eq_zero_iff] at hrest
    refine ⟨m, funext fun i => ?_⟩
    by_cases hi : i = m
    · subst hi; simp [hm1]
    · rw [Pi.single_eq_of_ne hi]; exact hrest i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
  · rintro ⟨m, rfl⟩
    simp [deg]

theorem summable_ser {c : (ι → ℕ) → ℝ} (hc : Summable fun α => |c α|) {r : ℝ} (hr : |r| ≤ 1) :
    Summable fun α => r ^ deg α * c α :=
  Summable.of_norm_bounded hc fun α => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hr)

theorem ser_zero (c : (ι → ℕ) → ℝ) : ser c 0 = c 0 := by
  unfold ser
  rw [tsum_eq_single 0 fun α hα => by rw [zero_pow (mt deg_eq_zero.1 hα), zero_mul]]
  simp [deg]

variable [DecidableEq ι]

omit [Fintype ι] in
theorem single_one_injective : Function.Injective fun m : ι => (Pi.single m 1 : ι → ℕ) := by
  intro m m' h
  by_contra hne
  have := congrFun h m
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
  exact one_ne_zero this

/-- The multi-indices of total degree at most `N`. -/
noncomputable def lowDeg (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ : ι => Finset.range (N + 1)).filter fun α => deg α ≤ N

theorem mem_lowDeg {N : ℕ} {α : ι → ℕ} : α ∈ lowDeg ι N ↔ deg α ≤ N := by
  simp only [lowDeg, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun i => ?_, h⟩
    have : α i ≤ deg α := Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)
    omega

/-- The cut of the series at degree `N`, a polynomial in `r`. -/
noncomputable def trunc (c : (ι → ℕ) → ℝ) (N : ℕ) : ℝ[X] := ∑ α ∈ lowDeg ι N, C (c α) * X ^ deg α

theorem natDegree_trunc (c : (ι → ℕ) → ℝ) (N : ℕ) : (trunc c N).natDegree ≤ N :=
  natDegree_sum_le_of_forall_le _ _ fun α hα =>
    (natDegree_C_mul_X_pow_le (c α) (deg α)).trans (mem_lowDeg.1 hα)

theorem eval_trunc (c : (ι → ℕ) → ℝ) (N : ℕ) (r : ℝ) :
    (trunc c N).eval r = ∑ α ∈ lowDeg ι N, r ^ deg α * c α := by
  rw [trunc, eval_finsetSum]
  exact Finset.sum_congr rfl fun α _ => by rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm]

theorem deriv_trunc_zero (c : (ι → ℕ) → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (derivative (trunc c N)).eval 0 = ∑ m, c (Pi.single m 1) := by
  rw [trunc, derivative_sum, eval_finsetSum]
  have h1 : ∀ α ∈ lowDeg ι N, (derivative (C (c α) * X ^ deg α)).eval 0 =
      if deg α = 1 then c α else 0 := fun α _ => by
    rw [derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X]
    rcases Nat.lt_trichotomy (deg α) 1 with h | h | h
    · have h0 : deg α = 0 := by omega
      simp [h0]
    · simp [h]
    · rw [ite_eq_right (by omega), zero_pow (by omega), mul_zero]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  have hset : (lowDeg ι N).filter (fun α => deg α = 1) =
      Finset.univ.image fun m : ι => (Pi.single m 1 : ι → ℕ) := by
    ext α
    simp only [Finset.mem_filter, mem_lowDeg, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, h⟩
      obtain ⟨m, hm⟩ := deg_eq_one.1 h
      exact ⟨m, hm.symm⟩
    · rintro ⟨m, rfl⟩
      have h := deg_eq_one.2 ⟨m, rfl⟩
      exact ⟨by omega, h⟩
  rw [hset, Finset.sum_image fun m _ m' _ h => single_one_injective h]

/-- The cut is within `2^{-N-1} Σ_α |c_α|` of the series on `[0, 1/2]`. -/
theorem abs_ser_sub_trunc_le {c : (ι → ℕ) → ℝ} (hc : Summable fun α => |c α|) (N : ℕ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    |ser c r - (trunc c N).eval r| ≤ (1 / 2) ^ (N + 1) * ∑' α, |c α| := by
  set T := lowDeg ι N
  set f : (ι → ℕ) → ℝ := fun α => r ^ deg α * c α with hf
  have hs : Summable f := summable_ser hc (by rw [abs_of_nonneg hr0]; linarith)
  have hsT : Summable fun α => if α ∈ T then f α else 0 :=
    summable_of_ne_finset_zero (s := T) fun α hα => ite_eq_right hα
  have e1 : ∑' α, (if α ∈ T then f α else 0) = ∑ α ∈ T, f α := by
    rw [tsum_eq_sum (s := T) fun α hα => ite_eq_right hα]
    exact Finset.sum_congr rfl fun α hα => ite_eq_left hα
  have e2 : ser c r - (trunc c N).eval r = ∑' α, (if α ∈ T then 0 else f α) := by
    rw [eval_trunc, ← e1, ser, ← hs.tsum_sub hsT]
    congr 1
    funext α
    split_ifs <;> simp
  rw [e2, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (hc.hasSum.mul_left ((1 / 2) ^ (N + 1))) fun α => ?_
  split_ifs with hα
  · simp only [norm_zero]; positivity
  · have hdeg : N + 1 ≤ deg α := by
      by_contra h
      exact hα (mem_lowDeg.2 (by omega))
    rw [hf, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr0]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc r ^ deg α ≤ (1 / 2) ^ deg α := pow_le_pow_left₀ hr0 hr _
      _ ≤ (1 / 2) ^ (N + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hdeg

/-- **Markov for the series.** If `ser c` is nondecreasing on `[0, 1/2]` and `N ≥ 1`, then
`Σ_m c_{e_m} ≤ 2 N² (ser c (1/2) - c_0 + 2^{-N} Σ_α |c_α|)`. -/
theorem markov_series {c : (ι → ℕ) → ℝ} (hc : Summable fun α => |c α|) {N : ℕ} (hN : 1 ≤ N)
    (hmono : MonotoneOn (ser c) (Set.Icc 0 (1 / 2))) :
    ∑ m, c (Pi.single m 1) ≤
      2 * (N : ℝ) ^ 2 * (ser c (1 / 2) - c 0 + (1 / 2) ^ N * ∑' α, |c α|) := by
  set t := (1 / 2 : ℝ) ^ (N + 1) * ∑' α, |c α| with ht
  have hb : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      c 0 - t ≤ (trunc c N).eval x ∧ (trunc c N).eval x ≤ ser c (1 / 2) + t := by
    intro x hx
    have h1 := abs_ser_sub_trunc_le hc N hx.1 hx.2
    have h2 : ser c 0 ≤ ser c x := hmono ⟨le_rfl, by norm_num⟩ hx hx.1
    have h3 : ser c x ≤ ser c (1 / 2) := hmono hx ⟨by norm_num, le_rfl⟩ hx.2
    rw [ser_zero] at h2
    rw [abs_le] at h1
    constructor <;> linarith [h1.1, h1.2]
  have hM := deriv_zero_le_of_bounds (natDegree_trunc c N) hb
  rw [deriv_trunc_zero c hN] at hM
  have e : ser c (1 / 2) + t - (c 0 - t) = ser c (1 / 2) - c 0 + (1 / 2) ^ N * ∑' α, |c α| := by
    rw [ht, pow_succ]; ring
  rwa [e] at hM

/-! ## The derivative of the series on `(-3/4, 3/4)` -/

section Deriv


theorem nat_mul_pow_le (k : ℕ) : (k : ℝ) * (3 / 4) ^ (k - 1) ≤ 4 := by
  have h1 : (k : ℝ) * (3 / 4) ^ (k - 1) ≤ ∑ j ∈ Finset.range k, (3 / 4 : ℝ) ^ j := by
    calc (k : ℝ) * (3 / 4) ^ (k - 1) = ∑ j ∈ Finset.range k, (3 / 4 : ℝ) ^ (k - 1) := by simp
      _ ≤ ∑ j ∈ Finset.range k, (3 / 4 : ℝ) ^ j := Finset.sum_le_sum fun j hj =>
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by rw [Finset.mem_range] at hj; omega)
  have h2 : ∑ j ∈ Finset.range k, (3 / 4 : ℝ) ^ j ≤ 4 := by
    rw [geom_sum_eq (by norm_num)]
    have : 0 ≤ (3 / 4 : ℝ) ^ k := by positivity
    rw [div_le_iff_of_neg (by norm_num)]
    linarith
  linarith

omit [DecidableEq ι] in
theorem abs_deriv_term_le (c : (ι → ℕ) → ℝ) {r : ℝ} (hr : |r| < 3 / 4) (α : ι → ℕ) :
    ‖(deg α : ℝ) * r ^ (deg α - 1) * c α‖ ≤ 4 * |c α| := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
  have h1 : |r| ^ (deg α - 1) ≤ (3 / 4) ^ (deg α - 1) := pow_le_pow_left₀ (abs_nonneg r) hr.le _
  have h2 := nat_mul_pow_le (deg α)
  calc (deg α : ℝ) * |r| ^ (deg α - 1) * |c α| ≤ (deg α : ℝ) * (3 / 4) ^ (deg α - 1) * |c α| := by
        gcongr
    _ ≤ 4 * |c α| := by gcongr

omit [DecidableEq ι] in
/-- The series is differentiable on `(-3/4, 3/4)`, termwise. -/
theorem hasDerivAt_ser {c : (ι → ℕ) → ℝ} (hc : Summable fun α => |c α|) {r : ℝ} (hr : |r| < 3 / 4) :
    HasDerivAt (ser c) (∑' α, (deg α : ℝ) * r ^ (deg α - 1) * c α) r := by
  unfold ser
  exact hasDerivAt_tsum_of_isPreconnected (hc.mul_left 4) isOpen_Ioo isPreconnected_Ioo
    (g := fun α s => s ^ deg α * c α) (g' := fun α s => (deg α : ℝ) * s ^ (deg α - 1) * c α)
    (fun α s _ => (hasDerivAt_pow (deg α) s).mul_const (c α))
    (fun α s hs => abs_deriv_term_le c (abs_lt.2 hs) α)
    (y₀ := 0) ⟨by norm_num, by norm_num⟩ (summable_ser hc (by simp)) (abs_lt.1 hr)

/-- The termwise derivative, reindexed by `α = β + e_m`. -/
theorem dser_eq {c : (ι → ℕ) → ℝ} (hc : Summable fun α => |c α|) {r : ℝ} (hr : |r| < 3 / 4) :
    ∑' α, (deg α : ℝ) * r ^ (deg α - 1) * c α =
      ∑ m, ∑' β, ((β m : ℝ) + 1) * r ^ deg β * c (β + Pi.single m 1) := by
  have hsplit : ∀ α : ι → ℕ, (deg α : ℝ) * r ^ (deg α - 1) * c α =
      ∑ m, (α m : ℝ) * r ^ (deg α - 1) * c α := fun α => by
    rw [← Finset.sum_mul, ← Finset.sum_mul, deg, Nat.cast_sum]
  have hsum : ∀ m, Summable fun α : ι → ℕ => (α m : ℝ) * r ^ (deg α - 1) * c α := fun m =>
    Summable.of_norm_bounded (hc.mul_left 4) fun α => by
      refine le_trans ?_ (abs_deriv_term_le c hr α)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, Nat.abs_cast,
        Nat.abs_cast]
      gcongr
      exact_mod_cast Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ m)
  simp_rw [hsplit]
  rw [Summable.tsum_finsetSum fun m _ => hsum m]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hsupp : Function.support (fun α : ι → ℕ => (α m : ℝ) * r ^ (deg α - 1) * c α) ⊆
      Set.range fun β : ι → ℕ => β + (Pi.single m 1 : ι → ℕ) := by
    intro α hα
    have hm : α m ≠ 0 := fun h => (Function.mem_support.1 hα) (by simp [h])
    refine ⟨α - Pi.single m 1, funext fun i => ?_⟩
    by_cases hi : i = m
    · subst hi
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
      omega
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hi]
      omega
  rw [← (add_left_injective (Pi.single m 1 : ι → ℕ)).tsum_eq hsupp]
  refine tsum_congr fun β => ?_
  have h1 : (β + Pi.single m 1 : ι → ℕ) m = β m + 1 := by simp
  have h2 : deg (β + Pi.single m 1) = deg β + 1 := by simp [deg, Finset.sum_add_distrib]
  rw [h1, h2, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]

end Deriv

end BcoDim.Oct30.Width.Markov
