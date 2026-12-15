/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.Saddle.MS

/-!
# Lemma "Levels of a run": the pathwise part

Along one path of a run (states `x_i` with `x_{i+1} = sadNext x_i ξ_i`, every state in `C × [0, 2]`), with
`r_i = 2 - q_i`, the rows `Ã_i = g̃_{i,z}`, `H̃_i = g̃_{i,q}` of the estimated operator and `D_i = ‖g̃_i‖²_{𝓜⁻¹}`:

* `sadLevel_dist`: every state of the run has `‖x_i - x₀‖_𝓜 ≤ 3Δ₀ + ηΓ` (a step moves by at most `ηΓ`, Lemma PROJ
  (iii), and a state that is not alive does not move); so `z_i ≤ λ + 4Δ₀` when `ηΓ ≤ Δ₀` (`sadLevel_z_le`).
* `sadLevel_read_sum`, the chain (9), summation by parts and the reciprocal step (12):
  `Σ_{i<N} 1_i (M̃_i - B) ≤ Σ_{i<N} 1_i P'(q_i) + 2σ/(ηλ) + Σ_{i<N} 1_i (σ r_i Ã_i/z_i² + c₁ D_i)` with
  `c₁ = η σ^{1/2}/(2λ²) + 2ησ/λ³`, from `|H̃ Ã| ≤ σ^{1/2} (Ã² + H̃²/σ)/2`.
* `sadLevel_z_sum`, the telescoping of (11'): `-Σ_{i<N} 1_i Ã_i ≤ (z_N - λ)/η`, since the projection does not lower
  `z` (Lemma PROJ (i)).

A state that is not alive does not move, so its terms vanish on both sides of each inequality.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Lib

/-- Summation by parts. -/
theorem sadLevel_sum_parts (r z : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, (r i - r (i + 1)) / z i =
      r 0 / z 0 - r N / z N + ∑ i ∈ Finset.range N, r (i + 1) * (1 / z (i + 1) - 1 / z i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- The positive part moves `q ≥ 0` by at most the step. -/
theorem sadLevel_max_sub (q c : ℝ) (hq : 0 ≤ q) : |max 0 (q - c) - q| ≤ |c| := by
  rcases le_total 0 (q - c) with h | h
  · rw [max_eq_right h]
    have e : q - c - q = -c := by ring
    rw [e, abs_neg]
  · rw [max_eq_left h, zero_sub, abs_neg, abs_of_nonneg hq]
    exact le_trans (by linarith) (le_abs_self c)

/-- `|H A| ≤ σ^{1/2} (A² + H²/σ)/2`. -/
theorem sadLevel_amgm {σ : ℝ} (hσ : 0 < σ) (H A : ℝ) : |H * A| ≤ √σ * (A ^ 2 + H ^ 2 / σ) / 2 := by
  set s := √σ with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 hσ
  have hss : s ^ 2 = σ := Real.sq_sqrt hσ.le
  have key : 2 * (|H| * |A|) * s ≤ s ^ 2 * A ^ 2 + H ^ 2 := by
    nlinarith [sq_nonneg (s * |A| - |H|), sq_abs A, sq_abs H]
  have e : s * (A ^ 2 + H ^ 2 / σ) / 2 = (s ^ 2 * A ^ 2 + H ^ 2) / (2 * s) := by
    rw [← hss]
    field_simp
  rw [abs_mul, e, le_div_iff₀ (by positivity)]
  linarith

section Run

variable {E Ξ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace Ξ] {U : Submodule ℝ E} {K : Set E} {proj : E × ℝ → E × ℝ}
  {est : E × ℝ × ℝ → Ξ → ℝ × E} {M : E → ℝ} {gM : E → E} {P dP : ℝ → ℝ} {B b ρ ω lam σ η Δ0 : ℝ} {a : E}
  {xs : E × ℝ × ℝ} {Q : ℕ → ProbabilityMeasure Ξ} {β V Γ βM LP : ℝ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ] in
theorem sadLevel_next_dead {x : E × ℝ × ℝ} (hd : ¬ sadNormSq U ρ σ (x - sadStart lam) ≤ (3 * Δ0) ^ 2) (ξ : Ξ) :
    sadNext U proj est P dP B b ρ ω lam σ η Δ0 a x ξ = x := by
  unfold sadNext
  simp only [hd, ↓reduceIte]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ] in
theorem sadLevel_next_alive {x : E × ℝ × ℝ} (hal : sadNormSq U ρ σ (x - sadStart lam) ≤ (3 * Δ0) ^ 2) (ξ : Ξ) :
    sadNext U proj est P dP B b ρ ω lam σ η Δ0 a x ξ =
      sadStep U proj ρ σ η x (sadG U P dP B b ρ ω a x (est x ξ)) := by
  unfold sadNext
  simp only [hal, ↓reduceIte]

/-- Every state of the run is within `3Δ₀ + ηΓ` of the start. -/
theorem sadLevel_dist (h0 : (0 : E) ∈ K)
    (hH : SadRunHyp U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP) (hΓ : 0 ≤ Γ) (ξ : ℕ → Ξ)
    (n : ℕ) :
    √(sadNormSq U ρ σ (iChain (sadNext U proj est P dP B b ρ ω lam σ η Δ0 a) (sadStart lam) ξ n - sadStart lam)) ≤
      3 * Δ0 + η * Γ := by
  have hρ := hH.ρ_pos
  have hσ := hH.σ_pos
  have hη := hH.η_pos
  have hΔ := hH.Δ0_pos
  induction n with
  | zero =>
    simp only [iChain, sub_self]
    simp only [sadNormSq, Prod.fst_zero, Prod.snd_zero, map_zero, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, Real.sqrt_zero]
    positivity
  | succ n ih =>
    have hpath := sadPath E Ξ U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP h0 hH ξ n
    set x := iChain (sadNext U proj est P dP B b ρ ω lam σ η Δ0 a) (sadStart lam) ξ n with hx
    show √(sadNormSq U ρ σ (sadNext U proj est P dP B b ρ ω lam σ η Δ0 a x (ξ n) - sadStart lam)) ≤ _
    by_cases hal : sadNormSq U ρ σ (x - sadStart lam) ≤ (3 * Δ0) ^ 2
    · rw [sadLevel_next_alive hal]
      have hmem := sadStep_alive_mem hH hpath.1 hpath.2 hal (ξ n)
      have hs := (sadStep_spec E U K proj ρ σ η lam x (sadG U P dP B b ρ ω a x (est x (ξ n))) xs hρ hσ hη.le
        hH.proj_mem hH.proj_fejer hmem.2.2).2.2 hpath.1 hpath.2
      have hb := hH.bound x hpath.1 hpath.2 hal (ξ n)
      have h1 : √(sadNormSq U ρ σ (sadStep U proj ρ σ η x (sadG U P dP B b ρ ω a x (est x (ξ n))) - x)) ≤
          η * Γ := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ η * Γ)]
        apply Real.sqrt_le_sqrt
        rw [mul_pow]
        exact hs.trans (mul_le_mul_of_nonneg_left hb (by positivity))
      have h2 : √(sadNormSq U ρ σ (x - sadStart lam)) ≤ 3 * Δ0 := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 * Δ0)]
        exact Real.sqrt_le_sqrt hal
      have ht := sadNorm_tri E U ρ σ (sadStep U proj ρ σ η x (sadG U P dP B b ρ ω a x (est x (ξ n))) - x)
        (x - sadStart lam) hρ.le hσ.le
      have e : sadStep U proj ρ σ η x (sadG U P dP B b ρ ω a x (est x (ξ n))) - x + (x - sadStart lam) =
          sadStep U proj ρ σ η x (sadG U P dP B b ρ ω a x (est x (ξ n))) - sadStart lam := by abel
      rw [e] at ht
      linarith
    · rw [sadLevel_next_dead hal]
      exact ih

/-- Every state of the run has `z ≤ λ + 4Δ₀` when `ηΓ ≤ Δ₀`. -/
theorem sadLevel_z_le (h0 : (0 : E) ∈ K)
    (hH : SadRunHyp U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP) (hΓ : 0 ≤ Γ)
    (hηΓ : η * Γ ≤ Δ0) (ξ : ℕ → Ξ) (n : ℕ) :
    (iChain (sadNext U proj est P dP B b ρ ω lam σ η Δ0 a) (sadStart lam) ξ n).2.1 ≤ lam + 4 * Δ0 := by
  have hd := sadLevel_dist h0 hH hΓ ξ n
  set x := iChain (sadNext U proj est P dP B b ρ ω lam σ η Δ0 a) (sadStart lam) ξ n with hx
  have hz : |x.2.1 - lam| ≤ √(sadNormSq U ρ σ (x - sadStart lam)) := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have e : sadNormSq U ρ σ (x - sadStart lam) = ‖Uᗮ.starProjection x.1‖ ^ 2 + ρ * ‖U.starProjection x.1‖ ^ 2 +
        (x.2.1 - lam) ^ 2 + σ * x.2.2 ^ 2 := by
      simp [sadNormSq, sadStart]
    rw [e]
    nlinarith [sq_nonneg ‖Uᗮ.starProjection x.1‖, mul_nonneg hH.ρ_pos.le (sq_nonneg ‖U.starProjection x.1‖),
      mul_nonneg hH.σ_pos.le (sq_nonneg x.2.2)]
  have := (abs_le.1 hz).2
  linarith

/-- The chain (9), the summation by parts and the reciprocal step (12), along one path. -/
theorem sadLevel_read_sum (hH : SadRunHyp U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP)
    (x : ℕ → E × ℝ × ℝ) (ξ : ℕ → Ξ) (hx0 : x 0 = sadStart lam)
    (hxs : ∀ i, x (i + 1) = sadNext U proj est P dP B b ρ ω lam σ η Δ0 a (x i) (ξ i))
    (hxC : ∀ i, ((x i).1, (x i).2.1) ∈ perspCone K lam) (hxq : ∀ i, (x i).2.2 ∈ Set.Icc (0 : ℝ) 2) (N : ℕ) :
    ∑ i ∈ Finset.range N, sadLive U ρ lam σ Δ0 (x i) * ((est (x i) (ξ i)).1 - B) ≤
      ∑ i ∈ Finset.range N, sadLive U ρ lam σ Δ0 (x i) * dP (x i).2.2 + 2 * σ / (η * lam) +
      ∑ i ∈ Finset.range N, sadLive U ρ lam σ Δ0 (x i) *
        (σ * (2 - (x i).2.2) * (sadG U P dP B b ρ ω a (x i) (est (x i) (ξ i))).2.1 / (x i).2.1 ^ 2 +
          (η * √σ / (2 * lam ^ 2) + 2 * η * σ / lam ^ 3) *
            sadDualSq U ρ σ (sadG U P dP B b ρ ω a (x i) (est (x i) (ξ i)))) := by
  have hρ := hH.ρ_pos
  have hσ := hH.σ_pos
  have hη := hH.η_pos
  have hlam := hH.lam_pos
  set r : ℕ → ℝ := fun i => 2 - (x i).2.2 with hr
  set z : ℕ → ℝ := fun i => (x i).2.1 with hz
  have hzpos : ∀ i, lam ≤ z i := fun i => (hxC i).1
  -- (9) at each step
  have term1 : ∀ i, sadLive U ρ lam σ Δ0 (x i) * ((est (x i) (ξ i)).1 - B) ≤
      sadLive U ρ lam σ Δ0 (x i) * dP (x i).2.2 + σ / η * ((r i - r (i + 1)) / z i) := by
    intro i
    by_cases hal : sadNormSq U ρ σ (x i - sadStart lam) ≤ (3 * Δ0) ^ 2
    · rw [sadLive_of_alive U hal, one_mul, one_mul]
      have hnext := hxs i
      rw [sadLevel_next_alive hal] at hnext
      have hq' : (x (i + 1)).2.2 = max 0 ((x i).2.2 + η * (x i).2.1 / σ * ((est (x i) (ξ i)).1 - B - dP (x i).2.2)) := by
        rw [hnext]
        simp only [sadStep, sadPre, sadG]
        congr 1
        ring
      have hz0 : 0 < z i := lt_of_lt_of_le hlam (hzpos i)
      set Y := (est (x i) (ξ i)).1 - B - dP (x i).2.2 with hY
      have h1 : η * z i / σ * Y ≤ r i - r (i + 1) := by
        simp only [hr]
        rw [hq']
        have := le_max_right 0 ((x i).2.2 + η * (x i).2.1 / σ * Y)
        simp only [hz] at *
        linarith
      have e : σ / η * ((η * z i / σ * Y) / z i) = Y := by
        field_simp
      have h2 : Y ≤ σ / η * ((r i - r (i + 1)) / z i) := by
        calc Y = σ / η * ((η * z i / σ * Y) / z i) := e.symm
          _ ≤ σ / η * ((r i - r (i + 1)) / z i) := by gcongr
      linarith
    · rw [sadLive_of_dead U hal, zero_mul, zero_mul, zero_add]
      have hnext := hxs i
      rw [sadLevel_next_dead hal] at hnext
      have : r i - r (i + 1) = 0 := by simp only [hr, hnext]; ring
      rw [this, zero_div, mul_zero]
  -- (12) at each step
  have term2 : ∀ i, σ / η * (r (i + 1) * (1 / z (i + 1) - 1 / z i)) ≤ sadLive U ρ lam σ Δ0 (x i) *
      (σ * (2 - (x i).2.2) * (sadG U P dP B b ρ ω a (x i) (est (x i) (ξ i))).2.1 / (x i).2.1 ^ 2 +
        (η * √σ / (2 * lam ^ 2) + 2 * η * σ / lam ^ 3) *
          sadDualSq U ρ σ (sadG U P dP B b ρ ω a (x i) (est (x i) (ξ i)))) := by
    intro i
    by_cases hal : sadNormSq U ρ σ (x i - sadStart lam) ≤ (3 * Δ0) ^ 2
    · rw [sadLive_of_alive U hal, one_mul]
      have hnext := hxs i
      rw [sadLevel_next_alive hal] at hnext
      set g := sadG U P dP B b ρ ω a (x i) (est (x i) (ξ i)) with hg
      set A := g.2.1 with hA
      set Hq := g.2.2 with hHq
      set D := sadDualSq U ρ σ g with hD
      have hstep := sadStep_spec E U K proj ρ σ η lam (x i) g xs hρ hσ hη.le hH.proj_mem hH.proj_fejer
        (by rw [← hnext]; exact (hxq (i + 1)).2)
      have hzz : z i - η * A ≤ z (i + 1) := by
        simp only [hz, hnext]
        exact hstep.1 hH.proj_z
      have hrec := recip_step lam (z i) (z (i + 1)) (η * A) hlam (hzpos i) (hzpos (i + 1)) hzz
      have hq' : (x (i + 1)).2.2 = max 0 ((x i).2.2 - η / σ * Hq) := by
        rw [hnext]
        rfl
      have hrr : |r (i + 1) - r i| ≤ η / σ * |Hq| := by
        have h := sadLevel_max_sub (x i).2.2 (η / σ * Hq) (hxq i).1
        rw [← hq'] at h
        have e : r (i + 1) - r i = -((x (i + 1)).2.2 - (x i).2.2) := by simp only [hr]; ring
        rw [e, abs_neg]
        rw [abs_mul, abs_of_pos (div_pos hη hσ)] at h
        exact h
      have hr1 : 0 ≤ r (i + 1) := by simp only [hr]; linarith [(hxq (i + 1)).2]
      have hr1' : r (i + 1) ≤ 2 := by simp only [hr]; linarith [(hxq (i + 1)).1]
      have hz0 : 0 < z i := lt_of_lt_of_le hlam (hzpos i)
      have hzsq : lam ^ 2 ≤ z i ^ 2 := pow_le_pow_left₀ hlam.le (hzpos i) 2
      have hDA : A ^ 2 + Hq ^ 2 / σ ≤ D := by
        simp only [hD, sadDualSq]
        have := div_nonneg (sq_nonneg ‖U.starProjection g.1‖) hρ.le
        nlinarith [sq_nonneg ‖Uᗮ.starProjection g.1‖]
      have hAD : A ^ 2 ≤ D := le_trans (by have := div_nonneg (sq_nonneg Hq) hσ.le; linarith) hDA
      have ham := sadLevel_amgm hσ Hq A
      -- the three pieces
      have p1 : σ / η * (r (i + 1) * (1 / z (i + 1) - 1 / z i)) ≤
          σ * r (i + 1) * A / z i ^ 2 + σ * η * r (i + 1) * A ^ 2 / lam ^ 3 := by
        have := mul_le_mul_of_nonneg_left hrec hr1
        have e : σ / η * (r (i + 1) * ((η * A) / z i ^ 2 + (η * A) ^ 2 / lam ^ 3)) =
            σ * r (i + 1) * A / z i ^ 2 + σ * η * r (i + 1) * A ^ 2 / lam ^ 3 := by
          field_simp
        rw [← e]
        exact mul_le_mul_of_nonneg_left this (div_nonneg hσ.le hη.le)
      have p2 : σ * r (i + 1) * A / z i ^ 2 ≤ σ * r i * A / z i ^ 2 + η * |Hq * A| / lam ^ 2 := by
        have h1 : σ * (r (i + 1) - r i) * A ≤ η * |Hq * A| := by
          have h3 : (r (i + 1) - r i) * A ≤ |r (i + 1) - r i| * |A| := by
            rw [← abs_mul]; exact le_abs_self _
          have h4 : |r (i + 1) - r i| * |A| ≤ η / σ * |Hq| * |A| :=
            mul_le_mul_of_nonneg_right hrr (abs_nonneg _)
          have h5 : σ * (η / σ * |Hq| * |A|) = η * |Hq * A| := by
            rw [abs_mul]; field_simp
          calc σ * (r (i + 1) - r i) * A = σ * ((r (i + 1) - r i) * A) := by ring
            _ ≤ σ * (η / σ * |Hq| * |A|) := mul_le_mul_of_nonneg_left (h3.trans h4) hσ.le
            _ = η * |Hq * A| := h5
        have h6 : σ * r (i + 1) * A / z i ^ 2 = σ * r i * A / z i ^ 2 + σ * (r (i + 1) - r i) * A / z i ^ 2 := by
          ring
        have h7 : σ * (r (i + 1) - r i) * A / z i ^ 2 ≤ η * |Hq * A| / lam ^ 2 := by
          have h8 : 0 ≤ η * |Hq * A| := by positivity
          calc σ * (r (i + 1) - r i) * A / z i ^ 2 ≤ η * |Hq * A| / z i ^ 2 := by gcongr
            _ ≤ η * |Hq * A| / lam ^ 2 := by gcongr
        linarith
      have p3 : σ * η * r (i + 1) * A ^ 2 / lam ^ 3 ≤ 2 * η * σ / lam ^ 3 * D := by
        have h1 : σ * η * r (i + 1) * A ^ 2 ≤ σ * η * 2 * D := by
          have := mul_le_mul hr1' hAD (sq_nonneg A) (by norm_num : (0 : ℝ) ≤ 2)
          have hση : 0 ≤ σ * η := by positivity
          nlinarith
        calc σ * η * r (i + 1) * A ^ 2 / lam ^ 3 ≤ σ * η * 2 * D / lam ^ 3 := by gcongr
          _ = 2 * η * σ / lam ^ 3 * D := by ring
      have p4 : η * |Hq * A| / lam ^ 2 ≤ η * √σ / (2 * lam ^ 2) * D := by
        have h1 : η * |Hq * A| ≤ η * (√σ * D / 2) := by
          apply mul_le_mul_of_nonneg_left _ hη.le
          refine ham.trans ?_
          have := Real.sqrt_nonneg σ
          gcongr
        calc η * |Hq * A| / lam ^ 2 ≤ η * (√σ * D / 2) / lam ^ 2 := by gcongr
          _ = η * √σ / (2 * lam ^ 2) * D := by field_simp
      have e1 : σ * r i * A / z i ^ 2 = σ * (2 - (x i).2.2) * A / (x i).2.1 ^ 2 := by simp only [hr, hz]
      calc σ / η * (r (i + 1) * (1 / z (i + 1) - 1 / z i))
          ≤ σ * r i * A / z i ^ 2 + η * |Hq * A| / lam ^ 2 + σ * η * r (i + 1) * A ^ 2 / lam ^ 3 := by linarith
        _ ≤ σ * (2 - (x i).2.2) * A / (x i).2.1 ^ 2 +
            (η * √σ / (2 * lam ^ 2) + 2 * η * σ / lam ^ 3) * D := by rw [e1]; nlinarith
    · rw [sadLive_of_dead U hal, zero_mul]
      have hnext := hxs i
      rw [sadLevel_next_dead hal] at hnext
      have : z (i + 1) = z i := by simp only [hz, hnext]
      rw [this, sub_self, mul_zero, mul_zero]
  -- the sum
  have hsum1 : ∑ i ∈ Finset.range N, sadLive U ρ lam σ Δ0 (x i) * ((est (x i) (ξ i)).1 - B) ≤
      ∑ i ∈ Finset.range N, sadLive U ρ lam σ Δ0 (x i) * dP (x i).2.2 +
        σ / η * ∑ i ∈ Finset.range N, (r i - r (i + 1)) / z i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => term1 i
  have hparts := sadLevel_sum_parts r z N
  have hr0 : r 0 / z 0 = 2 / lam := by simp only [hr, hz, hx0, sadStart]; norm_num
  have hrN : 0 ≤ r N / z N := by
    apply div_nonneg
    · simp only [hr]; linarith [(hxq N).2]
    · exact hlam.le.trans (hzpos N)
  have hsum2 : σ / η * ∑ i ∈ Finset.range N, r (i + 1) * (1 / z (i + 1) - 1 / z i) ≤
      ∑ i ∈ Finset.range N, sadLive U ρ lam σ Δ0 (x i) *
        (σ * (2 - (x i).2.2) * (sadG U P dP B b ρ ω a (x i) (est (x i) (ξ i))).2.1 / (x i).2.1 ^ 2 +
          (η * √σ / (2 * lam ^ 2) + 2 * η * σ / lam ^ 3) *
            sadDualSq U ρ σ (sadG U P dP B b ρ ω a (x i) (est (x i) (ξ i)))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => term2 i
  have hc : σ / η * (2 / lam) = 2 * σ / (η * lam) := by field_simp
  have hση : 0 ≤ σ / η := div_nonneg hσ.le hη.le
  rw [hparts, hr0] at hsum1
  have h3 : σ / η * (2 / lam - r N / z N + ∑ i ∈ Finset.range N, r (i + 1) * (1 / z (i + 1) - 1 / z i)) ≤
      2 * σ / (η * lam) + σ / η * ∑ i ∈ Finset.range N, r (i + 1) * (1 / z (i + 1) - 1 / z i) := by
    rw [← hc]
    have := mul_nonneg hση hrN
    nlinarith
  linarith

/-- The telescoping of (11'): the projection does not lower `z`. -/
theorem sadLevel_z_sum (hH : SadRunHyp U K proj est M gM P dP B b ρ ω lam σ η Δ0 a xs Q β V Γ βM LP)
    (x : ℕ → E × ℝ × ℝ) (ξ : ℕ → Ξ) (hx0 : x 0 = sadStart lam)
    (hxs : ∀ i, x (i + 1) = sadNext U proj est P dP B b ρ ω lam σ η Δ0 a (x i) (ξ i))
    (hxq : ∀ i, (x i).2.2 ∈ Set.Icc (0 : ℝ) 2) (N : ℕ) :
    -∑ i ∈ Finset.range N, sadLive U ρ lam σ Δ0 (x i) * (sadG U P dP B b ρ ω a (x i) (est (x i) (ξ i))).2.1 ≤
      ((x N).2.1 - lam) / η := by
  have hρ := hH.ρ_pos
  have hσ := hH.σ_pos
  have hη := hH.η_pos
  have term : ∀ i, -(sadLive U ρ lam σ Δ0 (x i) * (sadG U P dP B b ρ ω a (x i) (est (x i) (ξ i))).2.1) ≤
      ((x (i + 1)).2.1 - (x i).2.1) / η := by
    intro i
    by_cases hal : sadNormSq U ρ σ (x i - sadStart lam) ≤ (3 * Δ0) ^ 2
    · rw [sadLive_of_alive U hal, one_mul]
      have hnext := hxs i
      rw [sadLevel_next_alive hal] at hnext
      have hstep := sadStep_spec E U K proj ρ σ η lam (x i) (sadG U P dP B b ρ ω a (x i) (est (x i) (ξ i))) xs
        hρ hσ hη.le hH.proj_mem hH.proj_fejer (by rw [← hnext]; exact (hxq (i + 1)).2)
      have h1 := hstep.1 hH.proj_z
      rw [← hnext] at h1
      rw [le_div_iff₀ hη]
      linarith
    · rw [sadLive_of_dead U hal, zero_mul, neg_zero]
      have hnext := hxs i
      rw [sadLevel_next_dead hal] at hnext
      rw [hnext, sub_self, zero_div]
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.range N) => term i
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, Finset.sum_range_sub (fun i => (x i).2.1), hx0] at hs
  exact hs

end Run

end BcoDim.Lib
