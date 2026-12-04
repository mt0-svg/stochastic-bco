/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Spec.Valid

@[expose] public section

/-!
# The tilts' inequalities at the parameters of the run

`TiltParams.Valid` (BcoDim/Const/Origin.lean) at `P.tilt` holds at every large `n`, uniformly in `G` in the range:
the failure `δ_T = n^{-5}` and the accuracy `δ_t` are positive, `c₀ = 8 + 125/n` is nonnegative, the sample size
`N_t = ⌈tiltN/δ_t²⌉` is at least one and gives `2 (r c₀/N_t)^{1/2} ≤ δ_t` once `n` is large (`4 d_S c₀ ≤ tiltN`), and the
union bound `r K e^{-J_t/8} ≤ δ_T` holds for `J_t = ⌈8 log(d_S K/δ_T)⌉`.

`tilt_valid_of` is the pointwise statement; `tiltValid` quantifies it over the range.
-/

open Real

namespace BcoDim.Main

/-- The variance constant at the run's parameters, `c₀ = 8 + 125/n`. -/
theorem tilt_c0_eq (P : Point) : P.c0 = 8 + 125 / (P.n : ℝ) := by
  have h0 : (0 : ℝ) ≤ 2 / (P.n : ℝ) := by positivity
  have hsq : P.Λ ^ 2 = 25 / (2 * (P.n : ℝ)) := by
    rw [Point.Λ, mul_pow, Real.sq_sqrt h0]
    ring
  rw [Point.c0, Point.v2, hsq]
  ring

theorem tilt_c0_nonneg (P : Point) : 0 ≤ P.c0 := by
  rw [tilt_c0_eq]
  positivity

/-- `4 d_S c₀ ≤ tiltN` once `n` is past the threshold `500 d_S/(tiltN - 32 d_S)`. -/
theorem tilt_four_dS_c0_le (P : Point) (hA : P.A.Valid) (hpos : Point.Pos P)
    (hn : 500 * (P.A.dS : ℝ) / (P.A.tiltN - 32 * (P.A.dS : ℝ)) ≤ (P.n : ℝ)) :
    4 * (P.A.dS : ℝ) * P.c0 ≤ P.A.tiltN := by
  have hT : 0 < P.A.tiltN - 32 * (P.A.dS : ℝ) := by linarith [hA.tiltN_gt]
  have hn0 : (0 : ℝ) < P.n := by
    have : (1000 : ℝ) ≤ P.n := by exact_mod_cast hpos.n_ge
    linarith
  have h1 : 500 * (P.A.dS : ℝ) ≤ (P.n : ℝ) * (P.A.tiltN - 32 * (P.A.dS : ℝ)) := (div_le_iff₀ hT).1 hn
  have h2 : 500 * (P.A.dS : ℝ) / (P.n : ℝ) ≤ P.A.tiltN - 32 * (P.A.dS : ℝ) :=
    (div_le_iff₀ hn0).2 (by linarith)
  have e : 4 * (P.A.dS : ℝ) * (8 + 125 / (P.n : ℝ)) = 32 * (P.A.dS : ℝ) + 500 * (P.A.dS : ℝ) / (P.n : ℝ) := by
    ring
  rw [tilt_c0_eq, e]
  linarith

/-- The radius of the median of means: `2 (a c/N)^{1/2} ≤ d` once `4 a c ≤ T ≤ N d²`. -/
theorem tilt_nt_real {a c T d N : ℝ} (hd : 0 < d) (hN : T / d ^ 2 ≤ N) (hN0 : 0 < N)
    (hc4 : 4 * a * c ≤ T) : 2 * √(a * c / N) ≤ d := by
  have hd2 : 0 < d ^ 2 := pow_pos hd 2
  have hTN : T ≤ N * d ^ 2 := (div_le_iff₀ hd2).1 hN
  have hkey : a * c / N ≤ (d / 2) ^ 2 := by
    rw [div_le_iff₀ hN0]
    have e : (d / 2) ^ 2 = d ^ 2 / 4 := by ring
    rw [e]
    linarith
  have hsq : √(a * c / N) ≤ d / 2 :=
    (Real.sqrt_le_sqrt hkey).trans (le_of_eq (Real.sqrt_sq (by linarith)))
  linarith

/-- `r K e^{-J/8} ≤ δ` for `J ≥ 8 log(a K/δ)`. -/
theorem tilt_jt_real {a K δ J : ℝ} (ha : 0 < a) (hK : 0 < K) (hδ : 0 < δ)
    (hJ : 8 * log (a * K / δ) ≤ J) : a * K * exp (-J / 8) ≤ δ := by
  have ha' : a ≠ 0 := ha.ne'
  have hK' : K ≠ 0 := hK.ne'
  have hX : 0 < a * K / δ := div_pos (mul_pos ha hK) hδ
  have h1 : exp (-J / 8) ≤ exp (-log (a * K / δ)) := Real.exp_le_exp.2 (by linarith)
  rw [Real.exp_neg, Real.exp_log hX] at h1
  calc a * K * exp (-J / 8) ≤ a * K * (a * K / δ)⁻¹ :=
        mul_le_mul_of_nonneg_left h1 (mul_pos ha hK).le
    _ = δ := by field_simp

/-- The tilts' inequalities at a point, given the absolute constants, the positivity and the dimension threshold. -/
theorem tilt_valid_of (P : Point) (hA : P.A.Valid) (hpos : Point.Pos P)
    (hn : 500 * (P.A.dS : ℝ) / (P.A.tiltN - 32 * (P.A.dS : ℝ)) ≤ (P.n : ℝ)) : P.tilt.Valid := by
  have hn0 : (0 : ℝ) < P.n := by
    have : (1000 : ℝ) ≤ P.n := by exact_mod_cast hpos.n_ge
    linarith
  have hdS : (1 : ℝ) ≤ P.A.dS := by exact_mod_cast hA.dS_pos
  have hdS0 : (0 : ℝ) < P.A.dS := by linarith
  have hr : (0 : ℝ) < P.r := by linarith [hpos.r_ge]
  have hK0 : (0 : ℝ) < P.K := by
    have : (0 : ℝ) < 8 * √2 * P.r := mul_pos (by positivity) hr
    linarith [hpos.K_ge]
  have hδT : 0 < P.δT := by
    rw [Point.δT]
    exact inv_pos.2 (pow_pos hn0 5)
  have hd : 0 < P.δt := hpos.δt_pos
  have hNpos : 0 < ⌈P.A.tiltN / P.δt ^ 2⌉₊ := Nat.ceil_pos.2 (div_pos hA.tiltN_pos (pow_pos hd 2))
  have hNt : (0 : ℝ) < ((⌈P.A.tiltN / P.δt ^ 2⌉₊ : ℕ) : ℝ) := by exact_mod_cast hNpos
  refine ⟨hδT, hd, tilt_c0_nonneg P, ?_, ?_, ?_⟩
  · exact Nat.one_le_iff_ne_zero.2 hNpos.ne'
  · show 2 * √((P.A.dS : ℝ) * P.c0 / ((⌈P.A.tiltN / P.δt ^ 2⌉₊ : ℕ) : ℝ)) ≤ P.δt
    exact tilt_nt_real hd (Nat.le_ceil _) hNt (tilt_four_dS_c0_le P hA hpos hn)
  · show (P.A.dS : ℝ) * (P.K : ℝ) * exp (-((⌈8 * log ((P.A.dS : ℝ) * (P.K : ℝ) / P.δT)⌉₊ : ℕ) : ℝ) / 8) ≤ P.δT
    exact tilt_jt_real hdS0 hK0 hδT (Nat.le_ceil _)

/-- The tilts' inequalities hold at every large `n`, uniformly in `G` in the range, for valid inputs. -/
theorem tiltValid (hP : PosSpec) : TiltValidSpec := by
  intro I hI
  obtain ⟨n0, h0⟩ := hP I hI
  refine ⟨max n0 (⌈500 * (I.A.dS : ℝ) / (I.A.tiltN - 32 * (I.A.dS : ℝ))⌉₊ + 1), fun n hn G hG => ?_⟩
  have hn0 : n0 ≤ n := le_trans (le_max_left _ _) hn
  have hN : ⌈500 * (I.A.dS : ℝ) / (I.A.tiltN - 32 * (I.A.dS : ℝ))⌉₊ + 1 ≤ n :=
    le_trans (le_max_right _ _) hn
  have hpos : Point.Pos ⟨I, n, G⟩ := h0 n hn0 G hG
  have hx : 500 * (I.A.dS : ℝ) / (I.A.tiltN - 32 * (I.A.dS : ℝ)) ≤
      ((⌈500 * (I.A.dS : ℝ) / (I.A.tiltN - 32 * (I.A.dS : ℝ))⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hN' : ((⌈500 * (I.A.dS : ℝ) / (I.A.tiltN - 32 * (I.A.dS : ℝ))⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hN
  push_cast at hN'
  exact tilt_valid_of ⟨I, n, G⟩ hI.abs hpos (by linarith)

end BcoDim.Main
