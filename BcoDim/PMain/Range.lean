/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Asymp.Basic

/-!
# The middle range at the exponent `17/12` and its eventual facts

The middle range is `exp(-D^{c₁}) ≤ G < D^{-5/12}` with `c₁ = 1/30` (the table of parameters of the paper). `Eventually12 Q`: `Q D G`
holds at every large `D`, uniformly in `G` in the range; it is closed under `mono` and `and`, and it gives the
hypothesis of `theoremOct12_of_run` (BcoDim/PMain/Run.lean). The facts of the range that the parameters use:

* `0 < G ≤ 1` and `G ≤ D^{-5/12}`;
* `ℓ = log(2D/G) ≤ 32 D^{1/30}` (`BcoDim.Asymp.ell_le_rpow` at `c₁ = 1/30`) and `ℓ ≥ 1`;
* the level `h = D^{1/6} G/40`: `h ≤ D^{-1/4}/40 ≤ 1/40` and `exp(-D^{1/20}) ≤ h` at every large `D`.

Junk values: `D ≥ 1` wherever `D^{…}` with a negative exponent or `log(2D/G)` is read; `G > 0` on the range.
-/

@[expose] public section

open Real

namespace BcoDim.PMain

/-- The bottom exponent of the middle range, `c₁ = 1/30`. -/
noncomputable def c1R : ℝ := 1 / 30

/-- `G` lies in the middle range `[exp(-D^{c₁}), D^{-5/12})`. -/
def InRange12 (D : ℕ) (G : ℝ) : Prop :=
  exp (-(D : ℝ) ^ c1R) ≤ G ∧ G < (D : ℝ) ^ (-(5 / 12 : ℝ))

/-- `Q D G` at every large `D`, uniformly in `G` in the middle range. -/
def Eventually12 (Q : ℕ → ℝ → Prop) : Prop :=
  ∃ D0 : ℕ, ∀ D : ℕ, D0 ≤ D → ∀ G : ℝ, InRange12 D G → Q D G

theorem Eventually12.mono {Q R : ℕ → ℝ → Prop} (h : Eventually12 Q) (hQR : ∀ D G, Q D G → R D G) :
    Eventually12 R := by
  obtain ⟨D0, h0⟩ := h
  exact ⟨D0, fun D hD G hG => hQR D G (h0 D hD G hG)⟩

theorem Eventually12.and {Q R : ℕ → ℝ → Prop} (hQ : Eventually12 Q) (hR : Eventually12 R) :
    Eventually12 fun D G => Q D G ∧ R D G := by
  obtain ⟨D0, h0⟩ := hQ
  obtain ⟨D1, h1⟩ := hR
  exact ⟨max D0 D1, fun D hD G hG =>
    ⟨h0 D (le_trans (le_max_left _ _) hD) G hG, h1 D (le_trans (le_max_right _ _) hD) G hG⟩⟩

/-- A property of the dimension alone, at every large `D`. -/
theorem Eventually12.of_dim {Q : ℕ → Prop} (h : ∃ D0 : ℕ, ∀ D, D0 ≤ D → Q D) : Eventually12 fun D _ => Q D := by
  obtain ⟨D0, h0⟩ := h
  exact ⟨D0, fun D hD _ _ => h0 D hD⟩

theorem eventually12_D_ge (N : ℕ) : Eventually12 fun D _ => N ≤ D := ⟨N, fun _ hD _ _ => hD⟩

theorem InRange12.G_pos {D : ℕ} {G : ℝ} (h : InRange12 D G) : 0 < G := (exp_pos _).trans_le h.1

theorem InRange12.G_le_pow {D : ℕ} {G : ℝ} (h : InRange12 D G) : G ≤ (D : ℝ) ^ (-(5 / 12 : ℝ)) := h.2.le

theorem InRange12.G_le_one {D : ℕ} {G : ℝ} (h : InRange12 D G) (hD : 1 ≤ D) : G ≤ 1 := by
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  exact h.G_le_pow.trans (rpow_le_one_of_one_le_of_nonpos hDr (by norm_num))

/-- `ℓ = log(2D/G) ≤ 32 D^{1/30}` on the range. -/
theorem InRange12.ell_le {D : ℕ} {G : ℝ} (h : InRange12 D G) (hD : 1 ≤ D) :
    log (2 * D / G) ≤ 32 * (D : ℝ) ^ c1R := by
  have := Asymp.ell_le_rpow (c1 := c1R) (by norm_num [c1R]) hD h.G_pos h.1
  have e : (2 + 1 / c1R) = 32 := by norm_num [c1R]
  rwa [e] at this

/-- `1 ≤ log(2D/G)` on the range, for `D ≥ 2`. -/
theorem InRange12.one_le_ell {D : ℕ} {G : ℝ} (h : InRange12 D G) (hD : 2 ≤ D) : 1 ≤ log (2 * D / G) :=
  Asymp.one_le_ell hD h.G_pos (h.G_le_one (one_le_two.trans hD))

/-- The level `h = D^{1/6} G/40` is at most `D^{-1/4}/40` on the range. -/
theorem InRange12.level_le {D : ℕ} {G : ℝ} (h : InRange12 D G) (hD : 1 ≤ D) :
    (D : ℝ) ^ (1 / 6 : ℝ) * G / 40 ≤ (D : ℝ) ^ (-(1 / 4 : ℝ)) / 40 := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have h1 : (D : ℝ) ^ (1 / 6 : ℝ) * G ≤ (D : ℝ) ^ (1 / 6 : ℝ) * (D : ℝ) ^ (-(5 / 12 : ℝ)) :=
    mul_le_mul_of_nonneg_left h.G_le_pow (rpow_nonneg hDpos.le _)
  have h2 : (D : ℝ) ^ (1 / 6 : ℝ) * (D : ℝ) ^ (-(5 / 12 : ℝ)) = (D : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [← rpow_add hDpos]
    norm_num
  rw [h2] at h1
  linarith

/-- The level `h = D^{1/6} G/40` is at most `1/40` on the range. -/
theorem InRange12.level_le_one {D : ℕ} {G : ℝ} (h : InRange12 D G) (hD : 1 ≤ D) :
    (D : ℝ) ^ (1 / 6 : ℝ) * G / 40 ≤ 1 / 40 := by
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have := h.level_le hD
  have h1 : (D : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hDr (by norm_num)
  linarith

/-- At every large `D`, `exp(-D^{1/20}) ≤ D^{1/6} G/40` on the range. -/
theorem eventually12_level_ge : Eventually12 fun D G => exp (-(D : ℝ) ^ (1 / 20 : ℝ)) ≤ (D : ℝ) ^ (1 / 6 : ℝ) * G / 40 := by
  -- `D^{1/20} - D^{1/30} ≥ log 40` at every large `D`, and `D^{1/6} ≥ 1`.
  obtain ⟨D1, hD1⟩ := Asymp.eventually_le_rpow (log 40 + 1) (ε := 1 / 60) (by norm_num)
  refine ⟨max 1 D1, fun D hD G hG => ?_⟩
  have hD1' : 1 ≤ D := le_trans (le_max_left _ _) hD
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD1'
  have hDpos : (0 : ℝ) < D := by linarith
  have hk : (1 : ℝ) ≤ (D : ℝ) ^ (1 / 6 : ℝ) := one_le_rpow hDr (by norm_num)
  have hc : (1 : ℝ) ≤ (D : ℝ) ^ c1R := one_le_rpow hDr (by norm_num [c1R])
  have hsplit : (D : ℝ) ^ (1 / 20 : ℝ) = (D : ℝ) ^ c1R * (D : ℝ) ^ (1 / 60 : ℝ) := by
    rw [← rpow_add hDpos]
    norm_num [c1R]
  have hbig : log 40 + 1 ≤ (D : ℝ) ^ (1 / 60 : ℝ) := hD1 D (le_trans (le_max_right _ _) hD)
  have hgap : (D : ℝ) ^ c1R + log 40 ≤ (D : ℝ) ^ (1 / 20 : ℝ) := by
    rw [hsplit]
    have hl : 0 ≤ log 40 := log_nonneg (by norm_num)
    nlinarith
  have hG := hG.1
  have h40 : exp (log 40) = 40 := exp_log (by norm_num)
  have hexp : exp (-(D : ℝ) ^ (1 / 20 : ℝ)) * 40 ≤ exp (-(D : ℝ) ^ c1R) := by
    rw [← h40, ← exp_add]
    exact exp_le_exp.2 (by linarith)
  have hGpos : 0 < G := (exp_pos _).trans_le hG
  calc exp (-(D : ℝ) ^ (1 / 20 : ℝ)) = exp (-(D : ℝ) ^ (1 / 20 : ℝ)) * 40 / 40 := by ring
    _ ≤ G / 40 := by gcongr; exact hexp.trans hG
    _ ≤ (D : ℝ) ^ (1 / 6 : ℝ) * G / 40 := by gcongr; nlinarith

end BcoDim.PMain
