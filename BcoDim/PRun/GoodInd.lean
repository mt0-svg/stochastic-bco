/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PRun.Spec.GoodInd
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Sqrt

/-!
# The induction of Theorem "The count" (d) on the good event (proof of `GoodIndSpec`)

The proof is real arithmetic. The centred sums of the pathwise terms and the solve term stay below `a_Y`
(`goodInd_centre`), so that the potential inequality reads `A_t J(ξ_t) ≤ a K² + t k J_ū` (`goodInd_level` gives the
level bound), the squares of `v` and `ε` are summed (`goodInd_vsq_sum`, `goodInd_esq_sum`), Cauchy and Schwarz bound
`Σ ‖v̂‖` (`goodInd_sqrt_sum`), and the mediant at `t = N` gives the output level (`goodInd_cout`).
-/

@[expose] public section

namespace BcoDim.PRun

/-- `K ≥ 1` gives `K > 0`. -/
lemma goodInd_K_pos (P : PSParams) (hv : P.Valid) : 0 < P.K :=
  lt_of_lt_of_le one_pos hv.K_ge

/-- The weight `A_t = c_A K² + t k` is at least `c_A K²`. -/
lemma goodInd_wA_ge (P : PSParams) (hv : P.Valid) (t : ℕ) : P.cA * P.K ^ 2 ≤ P.wA t := by
  have hkk : 0 ≤ P.kk := mul_nonneg hv.ck_pos.le (goodInd_K_pos P hv).le
  have h1 : 0 ≤ (t : ℝ) * P.kk := mul_nonneg (Nat.cast_nonneg t) hkk
  unfold PSParams.wA
  linarith

/-- The weight `A_t` is positive. -/
lemma goodInd_wA_pos (P : PSParams) (hv : P.Valid) (t : ℕ) : 0 < P.wA t := by
  have h1 : 0 < P.cA * P.K ^ 2 := mul_pos hv.cA_pos (pow_pos (goodInd_K_pos P hv) 2)
  exact lt_of_lt_of_le h1 (goodInd_wA_ge P hv t)

/-- `a_max = c_A + c_k (C_run + 1)` is nonnegative. -/
lemma goodInd_amax_nonneg (P : PSParams) (hv : P.Valid) : 0 ≤ P.amax := by
  unfold PSParams.amax
  have h1 : 0 ≤ P.ck * (P.Crun + 1) := mul_nonneg hv.ck_pos.le (by linarith [hv.Crun_nonneg])
  linarith [hv.cA_pos]

/-- `c̄ = 2 c_k + a_max (a_ab + 1)/2` is nonnegative. -/
lemma goodInd_cbar_nonneg (P : PSParams) (hv : P.Valid) : 0 ≤ P.cbar := by
  unfold PSParams.cbar
  have h1 : 0 ≤ P.amax * (P.aAb + 1) / 2 :=
    div_nonneg (mul_nonneg (goodInd_amax_nonneg P hv) (by linarith [hv.aAb_ge])) (by norm_num)
  linarith [hv.ck_pos]

/-- The pathwise constant `D_c` is nonnegative. -/
lemma goodInd_Dc_nonneg (P : PSParams) (hv : P.Valid) : 0 ≤ P.Dc := by
  have ha : 0 ≤ P.amax := goodInd_amax_nonneg P hv
  have hck : 0 ≤ P.ck := hv.ck_pos.le
  have hAb : 0 ≤ P.aAb := by linarith [hv.aAb_ge]
  have t1 : 0 ≤ 2 * P.ck * P.blead := mul_nonneg (mul_nonneg zero_le_two hck) hv.blead_nonneg
  have t2 : 0 ≤ 2 * P.ck * (P.bSF + P.bU) :=
    mul_nonneg (mul_nonneg zero_le_two hck) (add_nonneg hv.bSF_nonneg hv.bU_nonneg)
  have t3 : 0 ≤ P.amax * P.Csg * (P.bSF + 2 * P.bU) / 2 :=
    div_nonneg (mul_nonneg (mul_nonneg ha hv.Csg_nonneg)
      (by linarith [hv.bSF_nonneg, hv.bU_nonneg])) (by norm_num)
  have t4 : 0 ≤ P.amax * P.aAb * P.bU := mul_nonneg (mul_nonneg ha hAb) hv.bU_nonneg
  unfold PSParams.Dc
  linarith

/-- A sum of at most `t` terms each at most `c` is at most `t c`. -/
lemma goodInd_sum_le_card_mul (f : ℕ → ℝ) (c : ℝ) (t : ℕ) (h : ∀ i ∈ Finset.range t, f i ≤ c) :
    ∑ i ∈ Finset.range t, f i ≤ (t : ℝ) * c := by
  have := Finset.sum_le_card_nsmul (Finset.range t) f c h
  simpa [nsmul_eq_mul] using this

/-- The level bound: from `A_t Jξ ≤ a K² + t k J_ū` with `c_A J_ū ≤ a`, one gets `Jξ ≤ a/c_A`
(the mediant of `a K²/(c_A K²)` and `t k J_ū/(t k)`). -/
lemma goodInd_level (a cA K kk t Jub Jξ : ℝ) (hK : 0 < K) (hcA : 0 < cA) (hkk : 0 ≤ kk) (ht : 0 ≤ t)
    (hab : cA * Jub ≤ a) (hmain : Jξ * (cA * K ^ 2 + t * kk) ≤ a * K ^ 2 + t * kk * Jub) :
    Jξ ≤ a / cA := by
  have hW : 0 < cA * K ^ 2 + t * kk := by
    have h1 : 0 < cA * K ^ 2 := mul_pos hcA (pow_pos hK 2)
    have h2 : 0 ≤ t * kk := mul_nonneg ht hkk
    linarith
  have e1 : cA * (Jξ * (cA * K ^ 2 + t * kk)) ≤ cA * (a * K ^ 2 + t * kk * Jub) :=
    mul_le_mul_of_nonneg_left hmain hcA.le
  have e2 : t * kk * (cA * Jub) ≤ t * kk * a := mul_le_mul_of_nonneg_left hab (mul_nonneg ht hkk)
  have h3 : (Jξ * cA) * (cA * K ^ 2 + t * kk) ≤ a * (cA * K ^ 2 + t * kk) := by
    nlinarith [e1, e2]
  rw [le_div_iff₀ hcA]
  exact le_of_mul_le_mul_right h3 hW

/-- The output level at `t = N`: from `A_N Jξ ≤ a K² + N k J_ū`, with `N ≥ C_run K`, `c_A J_ū ≤ a`, one gets
`Jξ ≤ (a + C_run c_k J_ū)/(c_A + C_run c_k)`. The difference of the two sides after clearing the denominators is
`c_k K (N - C_run K)(a - c_A J_ū)`. -/
lemma goodInd_cout (a cA ck K kk N Crun Jub Jξ : ℝ) (hK : 0 < K) (hcA : 0 < cA) (hck : 0 < ck)
    (hC : 0 ≤ Crun) (hN : Crun * K ≤ N) (hkk : kk = ck * K) (hab : cA * Jub ≤ a)
    (hmain : Jξ * (cA * K ^ 2 + N * kk) ≤ a * K ^ 2 + N * kk * Jub) :
    Jξ ≤ (a + Crun * ck * Jub) / (cA + Crun * ck) := by
  subst hkk
  have hD0 : 0 < cA + Crun * ck := by
    have : 0 ≤ Crun * ck := mul_nonneg hC hck.le
    linarith
  have hN0 : 0 ≤ N := le_trans (mul_nonneg hC hK.le) hN
  have hW : 0 < cA * K ^ 2 + N * (ck * K) := by
    have h1 : 0 < cA * K ^ 2 := mul_pos hcA (pow_pos hK 2)
    have h2 : 0 ≤ N * (ck * K) := mul_nonneg hN0 (mul_nonneg hck.le hK.le)
    linarith
  have e1 : Jξ * (cA * K ^ 2 + N * (ck * K)) * (cA + Crun * ck) ≤
      (a * K ^ 2 + N * (ck * K) * Jub) * (cA + Crun * ck) :=
    mul_le_mul_of_nonneg_right hmain hD0.le
  have hprod : 0 ≤ ck * K * (N - Crun * K) * (a - cA * Jub) :=
    mul_nonneg (mul_nonneg (mul_nonneg hck.le hK.le) (sub_nonneg.2 hN)) (sub_nonneg.2 hab)
  have e2 : (a * K ^ 2 + N * (ck * K) * Jub) * (cA + Crun * ck) ≤
      (a + Crun * ck * Jub) * (cA * K ^ 2 + N * (ck * K)) := by
    nlinarith [hprod]
  have h3 : Jξ * (cA + Crun * ck) * (cA * K ^ 2 + N * (ck * K)) ≤
      (a + Crun * ck * Jub) * (cA * K ^ 2 + N * (ck * K)) := by
    nlinarith [e1, e2]
  rw [le_div_iff₀ hD0]
  exact le_of_mul_le_mul_right h3 hW

/-- Cauchy and Schwarz: `Σ_{i<t} √(f i) ≤ √N √V` when `Σ_{i<t} f i ≤ V`, `t ≤ N` and `f ≥ 0`. -/
lemma goodInd_sqrt_sum (f : ℕ → ℝ) (t N : ℕ) (V : ℝ) (hf : ∀ i, 0 ≤ f i) (htN : t ≤ N)
    (hV : ∑ i ∈ Finset.range t, f i ≤ V) :
    ∑ i ∈ Finset.range t, Real.sqrt (f i) ≤ Real.sqrt (N : ℝ) * Real.sqrt V := by
  have hS : 0 ≤ ∑ i ∈ Finset.range t, f i := Finset.sum_nonneg (fun i _ => hf i)
  have h2 : ∑ i ∈ Finset.range t, Real.sqrt (f i) ^ 2 = ∑ i ∈ Finset.range t, f i :=
    Finset.sum_congr rfl (fun i _ => Real.sq_sqrt (hf i))
  have hC := sq_sum_le_card_mul_sum_sq (s := Finset.range t) (f := fun i => Real.sqrt (f i))
  simp only [Finset.card_range] at hC
  rw [h2] at hC
  have htN' : (t : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 htN
  have hNV : (∑ i ∈ Finset.range t, Real.sqrt (f i)) ^ 2 ≤ (N : ℝ) * V :=
    le_trans hC (mul_le_mul htN' hV hS (Nat.cast_nonneg N))
  have hA : ∑ i ∈ Finset.range t, Real.sqrt (f i) ≤ Real.sqrt ((N : ℝ) * V) :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt hNV)
  rwa [Real.sqrt_mul (Nat.cast_nonneg N)] at hA

/-- The induction of Theorem "The count" (d) at stage `t`, on reals. -/
theorem goodInd : GoodIndSpec := by
  intro P t psi Ψ0 Y Jξ vsq esq vh D hv htN hvsq hesq _ hvhb hD hΨ0 hY hesS hpsi hJ hpsiJ
  have hK : 0 < P.K := goodInd_K_pos P hv
  have hcA : 0 < P.cA := hv.cA_pos
  have hck : 0 < P.ck := hv.ck_pos
  have hkk : P.kk = P.ck * P.K := rfl
  have hkk0 : 0 ≤ P.kk := by rw [hkk]; exact mul_nonneg hck.le hK.le
  have hwt : P.wA t = P.cA * P.K ^ 2 + (t : ℝ) * P.kk := rfl
  have haY : P.aY = P.x * P.K ^ 2 / 3 := rfl
  have hM : 0 ≤ P.Dc + P.cbar * P.cs :=
    add_nonneg (goodInd_Dc_nonneg P hv) (mul_nonneg (goodInd_cbar_nonneg P hv) hv.cs_nonneg)
  have htN' : (t : ℝ) ≤ (P.Crun + 1) * P.K := by
    have h1 : (t : ℝ) ≤ P.N := Nat.cast_le.2 htN
    have h2 : (P.Crun + 1) * P.K = P.Crun * P.K + P.K := by ring
    linarith [hv.N_le, hv.K_ge]
  -- the centred pathwise and solve terms stay below a_Y
  have hcent : (t : ℝ) * (P.K * P.Dc) + (t : ℝ) * (P.K * (P.cbar * P.cs)) ≤ P.aY := by
    have h1 : (t : ℝ) * (P.K * (P.Dc + P.cbar * P.cs)) ≤
        (P.Crun + 1) * P.K * (P.K * (P.Dc + P.cbar * P.cs)) :=
      mul_le_mul_of_nonneg_right htN' (mul_nonneg hK.le hM)
    have h2 : P.K ^ 2 * ((P.Crun + 1) * (P.Dc + P.cbar * P.cs)) ≤ P.K ^ 2 * (P.x / 3) :=
      mul_le_mul_of_nonneg_left hv.proviso (sq_nonneg _)
    nlinarith [h1, h2, haY]
  have hsplit : ∑ i ∈ Finset.range t,
        (D i + P.kk * P.Jub + 3 * P.wA (i + 1) / 4 * esq i - P.wA (i + 1) / 8 * vsq i)
      = (∑ i ∈ Finset.range t, D i) + (t : ℝ) * (P.kk * P.Jub)
        + (∑ i ∈ Finset.range t, 3 * P.wA (i + 1) / 4 * esq i)
        - ∑ i ∈ Finset.range t, P.wA (i + 1) / 8 * vsq i := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  rw [hsplit] at hpsi
  have hSD : ∑ i ∈ Finset.range t, D i ≤ (t : ℝ) * (P.K * P.Dc) :=
    goodInd_sum_le_card_mul D (P.K * P.Dc) t (fun i hi => hD i (Finset.mem_range.1 hi))
  have hSV0 : 0 ≤ ∑ i ∈ Finset.range t, P.wA (i + 1) / 8 * vsq i :=
    Finset.sum_nonneg (fun i _ =>
      mul_nonneg (div_nonneg (goodInd_wA_pos P hv (i + 1)).le (by norm_num)) (hvsq i))
  -- the potential: ψ ≤ a K² + t k J_ū - Σ (A_{i+1}/8) ‖v_i‖²
  have hkey : psi ≤ (P.cA * P.Jxi0 + 1 / 2 + P.x) * P.K ^ 2 + (t : ℝ) * (P.kk * P.Jub)
      - ∑ i ∈ Finset.range t, P.wA (i + 1) / 8 * vsq i := by
    nlinarith [hpsi, hΨ0, hcent, hY, hesS, hSD, haY]
  have hJub : P.cA * P.Jub ≤ P.cA * P.Jxi0 + 1 / 2 + P.x := by
    have h1 : P.cA * P.Jub ≤ P.cA * P.Jxi0 := mul_le_mul_of_nonneg_left hv.Jub_le hcA.le
    linarith [hv.x_pos]
  -- the level: A_t Jξ ≤ a K² + t k J_ū, hence Jξ ≤ J_good
  have hmainJ : Jξ * (P.cA * P.K ^ 2 + (t : ℝ) * P.kk)
      ≤ (P.cA * P.Jxi0 + 1 / 2 + P.x) * P.K ^ 2 + (t : ℝ) * P.kk * P.Jub := by
    have hWJ : Jξ * (P.cA * P.K ^ 2 + (t : ℝ) * P.kk) = P.wA t * Jξ := by
      rw [hwt]; ring
    rw [hWJ]
    linarith [hpsiJ, hkey, hSV0]
  have hJg : Jξ ≤ P.Jgood :=
    goodInd_level (P.cA * P.Jxi0 + 1 / 2 + P.x) P.cA P.K P.kk (t : ℝ) P.Jub Jξ hK hcA hkk0
      (Nat.cast_nonneg t) hJub hmainJ
  -- the squares of v
  have hV1 : P.cA * P.K ^ 2 * ∑ i ∈ Finset.range t, vsq i
      ≤ 8 * ∑ i ∈ Finset.range t, P.wA (i + 1) / 8 * vsq i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h1 := mul_le_mul_of_nonneg_right (goodInd_wA_ge P hv (i + 1)) (hvsq i)
    linarith
  have hwJ0 : 0 ≤ P.wA t * Jξ := mul_nonneg (goodInd_wA_pos P hv t).le hJ
  have hSV_le : ∑ i ∈ Finset.range t, P.wA (i + 1) / 8 * vsq i
      ≤ (P.cA * P.Jxi0 + 1 / 2 + P.x) * P.K ^ 2 + (t : ℝ) * (P.kk * P.Jub) := by
    linarith [hkey, hpsiJ, hwJ0]
  have hJubck : 0 ≤ P.ck * P.K * P.Jub := mul_nonneg (mul_nonneg hck.le hK.le) hv.Jub_nonneg
  have htkk : (t : ℝ) * (P.kk * P.Jub) ≤ (P.Crun + 1) * (P.ck * P.K ^ 2 * P.Jub) := by
    have h1 := mul_le_mul_of_nonneg_right htN' hJubck
    rw [hkk]
    nlinarith [h1]
  have hSv : P.K ^ 2 * (P.cA * ∑ i ∈ Finset.range t, vsq i)
      ≤ P.K ^ 2 * (8 * ((P.cA * P.Jxi0 + 1 / 2 + P.x) + (P.Crun + 1) * P.ck * P.Jub)) := by
    nlinarith [hV1, hSV_le, htkk]
  have hSvc : P.cA * ∑ i ∈ Finset.range t, vsq i
      ≤ 8 * ((P.cA * P.Jxi0 + 1 / 2 + P.x) + (P.Crun + 1) * P.ck * P.Jub) :=
    le_of_mul_le_mul_left hSv (pow_pos hK 2)
  have hvsq_sum : ∑ i ∈ Finset.range t, vsq i ≤ P.Vsq := by
    unfold PSParams.Vsq
    rw [le_div_iff₀ hcA]
    linarith [hSvc]
  -- the squares of ε
  have hSE : 3 / 4 * P.cA * P.K ^ 2 * ∑ i ∈ Finset.range t, esq i
      ≤ ∑ i ∈ Finset.range t, 3 * P.wA (i + 1) / 4 * esq i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h1 := mul_le_mul_of_nonneg_right (goodInd_wA_ge P hv (i + 1)) (hesq i)
    linarith
  have hEle : ∑ i ∈ Finset.range t, esq i ≤ 4 * P.x / (9 * P.cA) := by
    rw [le_div_iff₀ (by linarith [hcA] : (0 : ℝ) < 9 * P.cA)]
    have h1 : P.K ^ 2 * ((∑ i ∈ Finset.range t, esq i) * (9 * P.cA)) ≤ P.K ^ 2 * (4 * P.x) := by
      nlinarith [hSE, hesS, haY]
    exact le_of_mul_le_mul_left h1 (pow_pos hK 2)
  -- Cauchy and Schwarz on ‖v̂_i‖ ≤ ‖v_i‖ + ‖ε_i‖
  have hvh_split : ∑ i ∈ Finset.range t, vh i
      ≤ ∑ i ∈ Finset.range t, (Real.sqrt (vsq i) + Real.sqrt (esq i)) :=
    Finset.sum_le_sum (fun i _ => hvhb i)
  rw [Finset.sum_add_distrib] at hvh_split
  have hA := goodInd_sqrt_sum vsq t P.N P.Vsq hvsq htN hvsq_sum
  have hB := goodInd_sqrt_sum esq t P.N (4 * P.x / (9 * P.cA)) hesq htN hEle
  refine ⟨hJg, ?_, ?_⟩
  · rw [mul_add]
    linarith
  · intro htEq
    have hcast : (t : ℝ) = (P.N : ℝ) := by rw [htEq]
    have hmainN : Jξ * (P.cA * P.K ^ 2 + (P.N : ℝ) * P.kk)
        ≤ (P.cA * P.Jxi0 + 1 / 2 + P.x) * P.K ^ 2 + (P.N : ℝ) * P.kk * P.Jub := by
      rw [← hcast]
      exact hmainJ
    unfold PSParams.cout
    exact goodInd_cout (P.cA * P.Jxi0 + 1 / 2 + P.x) P.cA P.ck P.K P.kk (P.N : ℝ) P.Crun P.Jub Jξ hK
      hcA hck hv.Crun_nonneg hv.N_ge hkk hJub hmainN

end BcoDim.PRun
