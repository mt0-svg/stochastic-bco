/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Params
public import BcoDim.Asymp.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# Eventually in the dimension, uniformly in the accuracy

`Inputs.Eventually I Q` says that `Q` holds at the point `(n, G)` for every `n ≥ n₀` and every `G` in the range
`[exp(-n^{c₁}), n^{-g}]`. This file gives its closure rules and the facts on the range that every order bound uses:
`0 < G ≤ 1`, `G ≤ n^{-g}`, and the logarithm `ℓ = log(n/G)` between `(1 + g) log n` and `log n + n^{c₁}`, so that a
power `ℓ^j` costs at most `n^{j c₁}` up to a constant (`eventually_polylog_le`).
-/

open Real

namespace BcoDim.Main

namespace Inputs

variable {I : Inputs}

theorem Eventually.mono {Q R : Point → Prop} (h : I.Eventually Q) (hQR : ∀ P : Point, Q P → R P) :
    I.Eventually R := by
  obtain ⟨n0, hn0⟩ := h
  exact ⟨n0, fun n hn G hG => hQR _ (hn0 n hn G hG)⟩

theorem Eventually.and {Q R : Point → Prop} (hQ : I.Eventually Q) (hR : I.Eventually R) :
    I.Eventually fun P => Q P ∧ R P := by
  obtain ⟨n0, h0⟩ := hQ
  obtain ⟨n1, h1⟩ := hR
  exact ⟨max n0 n1, fun n hn G hG =>
    ⟨h0 n (le_trans (le_max_left _ _) hn) G hG, h1 n (le_trans (le_max_right _ _) hn) G hG⟩⟩

/-- A property of every point of the range at a large dimension. -/
theorem eventually_of_forall {Q : Point → Prop} (N : ℕ)
    (h : ∀ n : ℕ, N ≤ n → ∀ G : ℝ, I.InRange n G → Q ⟨I, n, G⟩) : I.Eventually Q := ⟨N, h⟩

/-- The dimension is eventually at least `N`. -/
theorem eventually_n_ge (N : ℕ) : I.Eventually fun P => N ≤ P.n := ⟨N, fun _ hn _ _ => hn⟩

/-- On the range, `0 < G`. -/
theorem InRange.G_pos {n : ℕ} {G : ℝ} (h : I.InRange n G) : 0 < G :=
  lt_of_lt_of_le (exp_pos _) h.1

/-- On the range, `G ≤ 1` once `g ≥ 0` and `n ≥ 1`. -/
theorem InRange.G_le_one {n : ℕ} {G : ℝ} (h : I.InRange n G) (hg : 0 ≤ (I.E.g : ℝ)) (hn : 1 ≤ n) : G ≤ 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact h.2.trans (rpow_le_one_of_one_le_of_nonpos hn' (by linarith))

/-- On the range, `ℓ = log(n/G) ≤ log n + n^{c₁}`. -/
theorem InRange.ell_le {n : ℕ} {G : ℝ} (h : I.InRange n G) (hn : 1 ≤ n) :
    log (n / G) ≤ log n + (n : ℝ) ^ I.c1 := by
  have hG := h.G_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [log_div hn'.ne' hG.ne']
  have : -((n : ℝ) ^ I.c1) ≤ log G := (le_log_iff_exp_le hG).2 h.1
  linarith

/-- On the range, `(1 + g) log n ≤ ℓ`. -/
theorem InRange.le_ell {n : ℕ} {G : ℝ} (h : I.InRange n G) (hn : 1 ≤ n) :
    (1 + (I.E.g : ℝ)) * log n ≤ log (n / G) := by
  have hG := h.G_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [log_div hn'.ne' hG.ne']
  have h2 : log G ≤ log ((n : ℝ) ^ (-(I.E.g : ℝ))) := log_le_log hG h.2
  rw [log_rpow hn'] at h2
  linarith

/-- On the range with `g ≥ 0` and `n ≥ 3`, `1 ≤ ℓ`. -/
theorem InRange.one_le_ell {n : ℕ} {G : ℝ} (h : I.InRange n G) (hg : 0 ≤ (I.E.g : ℝ)) (hn : 3 ≤ n) :
    1 ≤ log (n / G) := by
  have h1 := h.le_ell (by omega)
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 1 ≤ log (n : ℝ) := by
    rw [le_log_iff_exp_le (by linarith)]
    have := exp_one_lt_d9
    linarith
  nlinarith [log_nonneg (show (1 : ℝ) ≤ n by linarith)]

/-- On the range with `c₁ > 0` and `n ≥ 1`, `ℓ ≤ (1 + 1/c₁) n^{c₁}`. -/
theorem InRange.ell_le_rpow {n : ℕ} {G : ℝ} (h : I.InRange n G) (hc1 : 0 < I.c1) (hn : 1 ≤ n) :
    log (n / G) ≤ (1 + 1 / I.c1) * (n : ℝ) ^ I.c1 := by
  have h1 := h.ell_le hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : log (n : ℝ) ≤ (n : ℝ) ^ I.c1 / I.c1 := log_le_rpow_div hn'.le hc1
  have e : (1 + 1 / I.c1) * (n : ℝ) ^ I.c1 = (n : ℝ) ^ I.c1 + (n : ℝ) ^ I.c1 / I.c1 := by ring
  linarith

/-- Polylogarithmic absorption on the range: `C n^α ℓ^j ≤ n^β` at every large `n`, uniformly in `G`, when
`α + j c₁ < β`. -/
theorem eventually_polylog_le (hc1 : 0 < I.c1) (hg : 0 ≤ (I.E.g : ℝ)) (C α β : ℝ) (j : ℕ) (hlt : α + j * I.c1 < β) :
    I.Eventually fun P => C * (P.n : ℝ) ^ α * log (P.n / P.G) ^ j ≤ (P.n : ℝ) ^ β := by
  obtain ⟨n0, hn0⟩ := BcoDim.Asymp.eventually_polylog_le C (1 + 1 / I.c1) α β I.c1 j hlt
  refine ⟨max n0 3, fun n hn G hG => ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hℓ0 : 0 ≤ log (n / G) := by
    have hGp := hG.G_pos
    have hG1 := hG.G_le_one hg (by omega)
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact log_nonneg (by rw [le_div_iff₀ hGp]; nlinarith)
  exact hn0 n (le_trans (le_max_left _ _) hn) _ hℓ0 (hG.ell_le_rpow hc1 (by omega))

/-- Valid inputs have `0 < g`. -/
theorem Valid.g_pos (hI : I.Valid) : 0 < (I.E.g : ℝ) := hI.k_pos.trans hI.k_lt_g

/-- `log n` is eventually at least any constant. -/
theorem eventually_log_ge (L : ℝ) : I.Eventually fun P => L ≤ log (P.n : ℝ) := by
  refine ⟨⌈exp L⌉₊, fun n hn G _ => ?_⟩
  have h1 : exp L ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  exact (le_log_iff_exp_le (lt_of_lt_of_le (exp_pos L) h1)).2 h1

/-- `ℓ = log(n/G)` is eventually at least any constant. -/
theorem eventually_ell_ge (hg : 0 ≤ (I.E.g : ℝ)) (L : ℝ) : I.Eventually fun P => L ≤ P.ell := by
  obtain ⟨n0, h0⟩ := eventually_log_ge (I := I) (max L 0)
  refine ⟨max n0 1, fun n hn G hG => ?_⟩
  have h1 := h0 n (le_trans (le_max_left _ _) hn) G hG
  have h2 := hG.le_ell (le_trans (le_max_right _ _) hn)
  have hl : 0 ≤ log (n : ℝ) := le_trans (le_max_right _ _) h1
  show L ≤ log (n / G)
  nlinarith [le_max_left L 0, mul_nonneg hg hl]

end Inputs

end BcoDim.Main
