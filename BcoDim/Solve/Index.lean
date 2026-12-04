/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Solve.Couple

/-!
# The indices the output and the bill read

The end of the vote's run `j < m` is the iterate written by call `(j + 1) N₀ - 1`, the iterate `N₀ + 1` of run `j`; the
level `l` is the iterate written by call `m N₀ + N₀ 2^l - 1`, the iterate `N₀ 2^l + 1` of the last run. The output of
level `λ` reads the iterates up to `T_λ = m N₀ + N₀ 2^λ` only. The calls `k < m N₀ + n` group by runs: the call `k` of
run `k / N₀` at its step `k % N₀ + 1` for `k < m N₀`, of the last run at its step `k - m N₀ + 1` after.
-/

public section

open BcoDim.Lib

namespace BcoDim.Solve

private lemma divmod_affine (N r s : ℕ) (hN : 0 < N) (hs : s < N) :
    (r * N + s) / N = r ∧ (r * N + s) % N = s :=
  (Nat.div_mod_unique hN).2 ⟨by ring, hs⟩

private lemma div_mod_succ_mul (N j : ℕ) (hN : 0 < N) :
    ((j + 1) * N - 1) / N = j ∧ ((j + 1) * N - 1) % N = N - 1 := by
  have e : (j + 1) * N - 1 = (N - 1) + N * j := by
    have : (j + 1) * N = N * j + N := by ring
    omega
  rw [e]
  exact (Nat.div_mod_unique hN).2 ⟨rfl, by omega⟩

private lemma sum_range_mul_eq (N : ℕ) (G : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (m * N), G k = ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range N, G (r * N + s) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : (m + 1) * N = m * N + N := by ring
    rw [e, Finset.sum_range_add G (m * N) N, ih, Finset.sum_range_succ]

private lemma sum_range_succ_eq_Icc (N : ℕ) (g : ℕ → ℝ) :
    ∑ s ∈ Finset.range N, g (s + 1) = ∑ t ∈ Finset.Icc 1 N, g t := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]

section Index

variable (V : SolveParams) {X ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω₀ : Type}
  {pt : ℕ → (ι × E) × Ω₀ → X} {o : (ι × E) × Ω₀ → (ℕ → ℝ) → E} {a : ι → E} (φ : X → ℝ) (G : E → E)

/-- The end of the vote's run `j`. -/
theorem zAt_end (hN : 1 ≤ V.N0) (i : ι) {T : ℕ} (ω : Fin T → Ω₀ × (ℕ → ℝ)) (j : ℕ) (hj : j < V.msv) :
    zAt V pt o φ G a i ω ((j + 1) * V.N0) = runX V pt o φ G a i ω j (V.N0 + 1) := by
  have hpos : 0 < V.N0 := by omega
  obtain ⟨hd, hm⟩ := div_mod_succ_mul V.N0 j hpos
  have hprod : 0 < (j + 1) * V.N0 := Nat.mul_pos (Nat.succ_pos j) hpos
  have hJ : (j + 1) * V.N0 ≠ 0 := by omega
  have hle : (j + 1) * V.N0 ≤ V.msv * V.N0 := Nat.mul_le_mul_right V.N0 (by omega : j + 1 ≤ V.msv)
  have hlt : (j + 1) * V.N0 - 1 < V.msv * V.N0 := by omega
  unfold zAt
  simp only [hJ, hlt, ↓reduceIte, hd, hm]
  congr 1
  omega

/-- The level `l` of the last run. -/
theorem zAt_level (hN : 1 ≤ V.N0) (i : ι) {T : ℕ} (ω : Fin T → Ω₀ × (ℕ → ℝ)) (l : ℕ) :
    zAt V pt o φ G a i ω (V.msv * V.N0 + V.N0 * 2 ^ l) = runX V pt o φ G a i ω V.msv (V.N0 * 2 ^ l + 1) := by
  have hK : 0 < V.N0 * 2 ^ l := Nat.mul_pos (by omega) (pow_pos (by norm_num) l)
  have hJ : V.msv * V.N0 + V.N0 * 2 ^ l ≠ 0 := by omega
  have hlt : ¬ (V.msv * V.N0 + V.N0 * 2 ^ l - 1 < V.msv * V.N0) := by omega
  unfold zAt
  simp only [hJ, hlt, ↓reduceIte]
  congr 1
  omega

/-- The output of level `lv` reads the iterates up to `T_lv` only. -/
theorem finalOut_congr (lv : ℕ) (h h' : ℕ → E) (hh : ∀ j, j ≤ callsAt V lv → h j = h' j) :
    finalOut V lv h = finalOut V lv h' := by
  have hlev : ∀ l, l ≤ lv → level V h l = level V h' l := by
    intro l hl
    have h1 : 2 ^ l ≤ 2 ^ lv := Nat.pow_le_pow_right (by norm_num) hl
    have h2 : V.N0 * 2 ^ l ≤ V.N0 * 2 ^ lv := Nat.mul_le_mul_left V.N0 h1
    unfold level
    apply hh
    unfold callsAt
    omega
  have hf : (fun j : Fin V.msv => h (((j : ℕ) + 1) * V.N0)) =
      fun j : Fin V.msv => h' (((j : ℕ) + 1) * V.N0) := by
    funext j
    apply hh
    have hjm : (j : ℕ) < V.msv := j.2
    have h1 : ((j : ℕ) + 1) * V.N0 ≤ V.msv * V.N0 := Nat.mul_le_mul_right V.N0 (by omega)
    unfold callsAt
    omega
  have hvote : voteOut V h = voteOut V h' := by
    unfold voteOut
    rw [hf]
  have hsum : ∑ l ∈ Finset.Icc 1 V.Lsv, (if l ≤ lv then (2 : ℝ) ^ l • (level V h l - level V h (l - 1)) else 0) =
      ∑ l ∈ Finset.Icc 1 V.Lsv, (if l ≤ lv then (2 : ℝ) ^ l • (level V h' l - level V h' (l - 1)) else 0) := by
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l ≤ lv
    · simp only [hl, ↓reduceIte, hlev l hl, hlev (l - 1) (by omega)]
    · simp only [hl, ↓reduceIte]
  have hbr : bracket V lv h = bracket V lv h' := by
    unfold bracket
    rw [hvote, hlev 0 (Nat.zero_le _), hsum]
  unfold finalOut
  rw [hvote, hbr]

end Index

/-- The calls grouped by runs. -/
theorem sum_range_runs (m N₀ n : ℕ) (hN : 1 ≤ N₀) (F : ℕ → ℕ → ℝ) :
    ∑ k ∈ Finset.range (m * N₀ + n), (if k < m * N₀ then F (k / N₀) (k % N₀ + 1) else F m (k - m * N₀ + 1)) =
      ∑ r ∈ Finset.range m, ∑ t ∈ Finset.Icc 1 N₀, F r t + ∑ t ∈ Finset.Icc 1 n, F m t := by
  rw [Finset.sum_range_add]
  congr 1
  · have hcongr : ∑ k ∈ Finset.range (m * N₀),
        (if k < m * N₀ then F (k / N₀) (k % N₀ + 1) else F m (k - m * N₀ + 1)) =
        ∑ k ∈ Finset.range (m * N₀), F (k / N₀) (k % N₀ + 1) := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_range.1 hk, ↓reduceIte]
    rw [hcongr, sum_range_mul_eq N₀ (fun k => F (k / N₀) (k % N₀ + 1)) m]
    apply Finset.sum_congr rfl
    intro r _
    rw [← sum_range_succ_eq_Icc N₀ (F r)]
    apply Finset.sum_congr rfl
    intro s hs
    obtain ⟨h1, h2⟩ := divmod_affine N₀ r s (by omega) (Finset.mem_range.1 hs)
    simp only [h1, h2]
  · rw [← sum_range_succ_eq_Icc n (F m)]
    apply Finset.sum_congr rfl
    intro x _
    have h1 : ¬ (m * N₀ + x < m * N₀) := by omega
    have h2 : m * N₀ + x - m * N₀ + 1 = x + 1 := by omega
    simp only [h1, h2, ↓reduceIte]

end BcoDim.Solve
