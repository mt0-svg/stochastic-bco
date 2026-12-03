/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Anchor.Conc.Freeze
public import BcoDim.Oct30.Anchor.Conc.Psi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Process.Filtration

@[expose] public section

/-!
# Bernstein's inequality for increments with a conditional `ψ₁` bound

The paper's Lemma bernstein (arXiv 2302.05371, cvx.tex l. 1533 to 1545): if `‖X_t‖_{t-1, ψ₁} ≤ α` then
`P(Σ_t (X_t - E_{t-1} X_t) ≥ 66 max(α (n log(1/δ))^{1/2}, α log(1/δ))) ≤ δ`. The paper proves it by "the proof of the
standard Bernstein inequality" (Vershynin, *High-Dimensional Probability*, Theorem 2.8.1), whose constants are not
explicit; here the constant `66` is proved.

The increments are in frozen form: `X_t = g_t(ω, U_t ω)` with `U_t` independent of `F t` and `g_t` measurable for
`F t ⊗ B`, and `E_{t-1} X_t` is the frozen mean `∫ g_t(ω, u) dν(u)` (equal to the conditional expectation almost
everywhere, `condExp_freeze`). The paper's stopping time enters through `g_t`: an increment multiplied by the indicator
of `{t < τ}`, which is measurable for `F t`, satisfies the `ψ₁` condition everywhere. The moment generating function
is bounded by a freezing step on lower Lebesgue integrals (`lintegral_freeze`), so no integrability of a product is
needed.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal

namespace BcoDim.Oct30.Anchor.Conc

section Freeze

variable {Ω β : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] [MeasurableSpace β]

/-- **The freezing lemma for lower integrals.** For `U` independent of `m ≤ m0` and `F ≥ 0` measurable for `m ⊗ B`,
`∫⁻ F(ω, U ω) dμ = ∫⁻ ∫⁻ F(ω, u) d(law U)(u) dμ(ω)`. -/
theorem lintegral_freeze (hm : m ≤ m0) {U : Ω → β} (hU : Measurable U)
    (hind : Indep m (MeasurableSpace.comap U inferInstance) μ)
    {F : Ω × β → ℝ≥0∞} (hF : Measurable[m.prod inferInstance] F) :
    ∫⁻ ω, F (ω, U ω) ∂μ = ∫⁻ ω, ∫⁻ u, F (ω, u) ∂(μ.map U) ∂μ := by
  set X : Ω → Frz Ω m := toFrz m
  have hX : Measurable X := measurable_id'' hm
  have hcomap : MeasurableSpace.comap X (Frz.instMeasurableSpace m) = m := MeasurableSpace.comap_id
  let F' : Frz Ω m × β → ℝ≥0∞ := F
  have hF' : Measurable F' := hF
  have hI : IndepFun X U μ := by
    rw [IndepFun_iff_Indep, hcomap]
    exact hind
  have hjoint : μ.map (fun ω ↦ (X ω, U ω)) = (μ.map X).prod (μ.map U) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hU.aemeasurable).1 hI
  have h1 : ∫⁻ ω, F (ω, U ω) ∂μ = ∫⁻ p, F' p ∂(μ.map (fun ω ↦ (X ω, U ω))) :=
    (lintegral_map hF' (hX.prodMk hU)).symm
  have h2 : ∫⁻ x, ∫⁻ u, F' (x, u) ∂(μ.map U) ∂(μ.map X) = ∫⁻ ω, ∫⁻ u, F (ω, u) ∂(μ.map U) ∂μ :=
    lintegral_map hF'.lintegral_prod_right' hX
  rw [h1, hjoint, lintegral_prod _ hF'.aemeasurable, h2]

end Freeze

variable {Ω β : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace β] {F : Filtration ℕ m0}
  {U : ℕ → Ω → β}

/-- The function `ω ↦ h (ω, U ω)` is measurable for `F (t + 1)` when `h` is measurable for `F t ⊗ B` and `U` for
`F (t + 1)`. -/
theorem measurable_frozen {t : ℕ} (hU : Measurable[F (t + 1)] (U t)) {h : Ω × β → ℝ}
    (hh : Measurable[(F t).prod inferInstance] h) : Measurable[F (t + 1)] (fun ω ↦ h (ω, U t ω)) := by
  have hid : @Measurable Ω Ω (F (t + 1)) (F t) id := measurable_id'' (F.mono (Nat.le_succ t))
  have hpair : @Measurable Ω (Ω × β) (F (t + 1)) ((F t).prod inferInstance) (fun ω ↦ (ω, U t ω)) :=
    hid.prodMk hU
  exact hh.comp hpair

section Laws

variable {ν : ℕ → Measure β}

/-- **The moment generating function of a sum of frozen increments.** If for a fixed `s` every frozen increment has
`∫⁻ exp(s h_t(ω, u)) dν_t(u) ≤ exp(c)`, with `ν_t` the law of `U_t`, then
`∫⁻ exp(s Σ_{t<n} h_t(ω, U_t ω)) ≤ exp(n c)`. -/
theorem lintegral_exp_sum_frozen_leN (hU : ∀ t, Measurable[F (t + 1)] (U t))
    (hind : ∀ t, Indep (F t) (MeasurableSpace.comap (U t) inferInstance) μ)
    (hlaw : ∀ t, μ.map (U t) = ν t)
    {h : ℕ → Ω × β → ℝ} (hh : ∀ t, Measurable[(F t).prod inferInstance] (h t)) {s c : ℝ}
    (hmgf : ∀ t ω, ∫⁻ u, ENNReal.ofReal (exp (s * h t (ω, u))) ∂(ν t) ≤ ENNReal.ofReal (exp c)) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (exp (s * ∑ t ∈ range n, h t (ω, U t ω))) ∂μ ≤ ENNReal.ofReal (exp (n * c)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- The partial sum is measurable for `F n`.
    have hS : Measurable[F n] (fun ω ↦ ∑ t ∈ range n, h t (ω, U t ω)) := by
      refine Finset.measurable_sum _ fun t ht ↦ ?_
      have := measurable_frozen (F := F) (hU t) (hh t)
      exact this.mono (F.mono (Nat.succ_le_of_lt (mem_range.1 ht))) le_rfl
    set G : Ω × β → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (exp (s * ∑ t ∈ range n, h t (p.1, U t p.1))) *
      ENNReal.ofReal (exp (s * h n p))
    have hG : Measurable[(F n).prod inferInstance] G := by
      have h1 : Measurable[(F n).prod inferInstance]
          (fun p : Ω × β ↦ ENNReal.ofReal (exp (s * ∑ t ∈ range n, h t (p.1, U t p.1)))) := by
        have : Measurable[F n] (fun ω ↦ ENNReal.ofReal (exp (s * ∑ t ∈ range n, h t (ω, U t ω)))) :=
          ((hS.const_mul s).exp).ennreal_ofReal
        exact this.comp (@measurable_fst Ω β (F n) _)
      have h2 : Measurable[(F n).prod inferInstance] (fun p : Ω × β ↦ ENNReal.ofReal (exp (s * h n p))) :=
        ((hh n).const_mul s).exp.ennreal_ofReal
      exact h1.mul h2
    have hsum : ∀ ω, ENNReal.ofReal (exp (s * ∑ t ∈ range (n + 1), h t (ω, U t ω))) = G (ω, U n ω) := by
      intro ω
      simp only [G, sum_range_succ, mul_add, exp_add]
      rw [ENNReal.ofReal_mul (exp_pos _).le]
    calc ∫⁻ ω, ENNReal.ofReal (exp (s * ∑ t ∈ range (n + 1), h t (ω, U t ω))) ∂μ
        = ∫⁻ ω, G (ω, U n ω) ∂μ := lintegral_congr fun ω ↦ hsum ω
      _ = ∫⁻ ω, ∫⁻ u, G (ω, u) ∂(μ.map (U n)) ∂μ :=
          lintegral_freeze (F.le n) ((hU n).mono (F.le (n + 1)) le_rfl) (hind n) hG
      _ = ∫⁻ ω, ENNReal.ofReal (exp (s * ∑ t ∈ range n, h t (ω, U t ω))) *
            ∫⁻ u, ENNReal.ofReal (exp (s * h n (ω, u))) ∂(ν n) ∂μ := by
          rw [hlaw n]
          refine lintegral_congr fun ω ↦ ?_
          exact lintegral_const_mul' (ENNReal.ofReal (exp (s * ∑ t ∈ range n, h t (ω, U t ω))))
            (fun u ↦ ENNReal.ofReal (exp (s * h n (ω, u)))) ENNReal.ofReal_ne_top
      _ ≤ ∫⁻ ω, ENNReal.ofReal (exp (s * ∑ t ∈ range n, h t (ω, U t ω))) * ENNReal.ofReal (exp c) ∂μ :=
          lintegral_mono fun ω ↦ by gcongr; exact hmgf n ω
      _ = (∫⁻ ω, ENNReal.ofReal (exp (s * ∑ t ∈ range n, h t (ω, U t ω))) ∂μ) * ENNReal.ofReal (exp c) :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (exp (n * c)) * ENNReal.ofReal (exp c) := by gcongr
      _ = ENNReal.ofReal (exp ((n + 1 : ℕ) * c)) := by
          rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
          push_cast
          ring_nf

/-- **Markov's step.** Under the hypotheses of `lintegral_exp_sum_frozen_leN` with `s ≥ 0`,
`μ {x ≤ Σ_{t<n} h_t(ω, U_t ω)} ≤ exp(-s x + n c)`. -/
theorem measure_sum_frozen_ge_leN (hU : ∀ t, Measurable[F (t + 1)] (U t))
    (hind : ∀ t, Indep (F t) (MeasurableSpace.comap (U t) inferInstance) μ)
    (hlaw : ∀ t, μ.map (U t) = ν t)
    {h : ℕ → Ω × β → ℝ} (hh : ∀ t, Measurable[(F t).prod inferInstance] (h t)) {s c : ℝ} (hs : 0 ≤ s)
    (hmgf : ∀ t ω, ∫⁻ u, ENNReal.ofReal (exp (s * h t (ω, u))) ∂(ν t) ≤ ENNReal.ofReal (exp c)) (n : ℕ) (x : ℝ) :
    μ {ω | x ≤ ∑ t ∈ range n, h t (ω, U t ω)} ≤ ENNReal.ofReal (exp (-s * x + n * c)) := by
  have hS : Measurable (fun ω ↦ ∑ t ∈ range n, h t (ω, U t ω)) := by
    refine Finset.measurable_sum _ fun t _ ↦ ?_
    exact (measurable_frozen (F := F) (hU t) (hh t)).mono (F.le (t + 1)) le_rfl
  have hE : Measurable (fun ω ↦ ENNReal.ofReal (exp (s * ∑ t ∈ range n, h t (ω, U t ω)))) :=
    ((hS.const_mul s).exp).ennreal_ofReal
  have hsub : {ω | x ≤ ∑ t ∈ range n, h t (ω, U t ω)} ⊆
      {ω | ENNReal.ofReal (exp (s * x)) ≤ ENNReal.ofReal (exp (s * ∑ t ∈ range n, h t (ω, U t ω)))} := by
    intro ω hω
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (mul_le_mul_of_nonneg_left hω hs))
  have hmk := mul_meas_ge_le_lintegral₀ (μ := μ) hE.aemeasurable (ENNReal.ofReal (exp (s * x)))
  have hmgf' := lintegral_exp_sum_frozen_leN hU hind hlaw hh hmgf n
  have hpos : ENNReal.ofReal (exp (s * x)) ≠ 0 := (ENNReal.ofReal_pos.2 (exp_pos _)).ne'
  calc μ {ω | x ≤ ∑ t ∈ range n, h t (ω, U t ω)}
      ≤ μ {ω | ENNReal.ofReal (exp (s * x)) ≤ ENNReal.ofReal (exp (s * ∑ t ∈ range n, h t (ω, U t ω)))} :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal (exp (n * c)) / ENNReal.ofReal (exp (s * x)) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
        exact hmk.trans hmgf'
    _ = ENNReal.ofReal (exp (-s * x + n * c)) := by
        rw [← ENNReal.ofReal_div_of_pos (exp_pos _), ← exp_sub]
        ring_nf

end Laws

/-- The exponent of Bernstein's inequality: for `α > 0`, `L ≥ 0` and `x = 66 max(α (n L)^{1/2}, α L)`, some
`s ∈ [0, 1/(4α)]` has `-s x + 6 n s² α² ≤ -L`. -/
theorem bernstein_exponent {α L : ℝ} (hα : 0 < α) (hL : 0 ≤ L) (n : ℕ) :
    ∃ s, 0 ≤ s ∧ |s| ≤ 1 / (4 * α) ∧
      -s * (66 * max (α * √(n * L)) (α * L)) + n * (6 * s ^ 2 * α ^ 2) ≤ -L := by
  set r := √(n * L) with hr
  have hr0 : 0 ≤ r := sqrt_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr2 : r ^ 2 = n * L := sq_sqrt (mul_nonneg hn0 hL)
  have hM1 : α * r ≤ max (α * r) (α * L) := le_max_left _ _
  have hM2 : α * L ≤ max (α * r) (α * L) := le_max_right _ _
  rcases le_or_gt (n : ℝ) (484 * L) with hsmall | hlarge
  · -- `s = 1/(4α)`.
    refine ⟨1 / (4 * α), by positivity, by rw [abs_of_pos (by positivity)], ?_⟩
    have hnr : (n : ℝ) ≤ 22 * r := by
      have h1 : (n : ℝ) ^ 2 ≤ (22 * r) ^ 2 := by nlinarith
      exact (pow_le_pow_iff_left₀ hn0 (by positivity) (by norm_num)).1 h1
    have hx : 1 / (4 * α) * (66 * max (α * r) (α * L)) = 33 / 2 * (max (α * r) (α * L) / α) := by
      field_simp
      ring
    have hq : (n : ℝ) * (6 * (1 / (4 * α)) ^ 2 * α ^ 2) = 3 / 8 * n := by
      field_simp
      ring
    have hMr : r ≤ max (α * r) (α * L) / α := by rw [le_div_iff₀ hα]; linarith
    have hML : L ≤ max (α * r) (α * L) / α := by rw [le_div_iff₀ hα]; linarith
    rw [neg_mul, hx, hq]
    nlinarith
  · -- `s = 11 r / (2 n α)`.
    have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hlarge
    have h22 : 22 * r ≤ n := by
      have h1 : (22 * r) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
      exact (pow_le_pow_iff_left₀ (by positivity) hn0 (by norm_num)).1 h1
    refine ⟨11 * r / (2 * n * α), by positivity, ?_, ?_⟩
    · rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · have hx : -(11 * r / (2 * n * α)) * (66 * max (α * r) (α * L)) ≤ -(11 * r / (2 * n * α)) * (66 * (α * r)) := by
        have : 0 ≤ 11 * r / (2 * n * α) := by positivity
        nlinarith
      have he : -(11 * r / (2 * n * α)) * (66 * (α * r)) + n * (6 * (11 * r / (2 * n * α)) ^ 2 * α ^ 2) =
          -(363 / 2) * (r ^ 2 / n) := by
        field_simp
        ring
      have hrL : r ^ 2 / n = L := by rw [hr2]; field_simp
      calc -(11 * r / (2 * n * α)) * (66 * max (α * r) (α * L)) + n * (6 * (11 * r / (2 * n * α)) ^ 2 * α ^ 2)
          ≤ -(11 * r / (2 * n * α)) * (66 * (α * r)) + n * (6 * (11 * r / (2 * n * α)) ^ 2 * α ^ 2) := by
            linarith
        _ = -(363 / 2) * L := by rw [he, hrL]
        _ ≤ -L := by linarith

/-- **Bernstein's inequality** (the paper's Lemma bernstein, constant `66`). For frozen increments `g_t(ω, U_t ω)`
with `E exp(|g_t(ω, ·)|/α) ≤ 2` at every `ω` (`ψ₁` norm at most `α` given the past) under the law `ν_t` of `U_t`, and
`0 < δ ≤ 1`, `P(Σ_{t<n} (g_t(ω, U_t ω) - ∫ g_t(ω, ·) dν_t) ≥ 66 max(α (n log(1/δ))^{1/2}, α log(1/δ))) ≤ δ`. -/
theorem bernstein_psi1N {ν : ℕ → Measure β} [hν : ∀ t, IsProbabilityMeasure (ν t)]
    (hU : ∀ t, Measurable[F (t + 1)] (U t))
    (hind : ∀ t, Indep (F t) (MeasurableSpace.comap (U t) inferInstance) μ)
    (hlaw : ∀ t, μ.map (U t) = ν t)
    {g : ℕ → Ω × β → ℝ} (hg : ∀ t, Measurable[(F t).prod inferInstance] (g t))
    {α : ℝ} (hα : 0 < α) (hpsi : ∀ t ω, ∫⁻ u, ENNReal.ofReal (exp (|g t (ω, u)| / α)) ∂(ν t) ≤ 2)
    (n : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    μ {ω | 66 * max (α * √(n * log (1 / δ))) (α * log (1 / δ)) ≤
        ∑ t ∈ range n, (g t (ω, U t ω) - ∫ u, g t (ω, u) ∂(ν t))} ≤ ENNReal.ofReal δ := by
  set L := log (1 / δ)
  have hL : 0 ≤ L := log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  -- The centred frozen increments.
  set h : ℕ → Ω × β → ℝ := fun t p ↦ g t p - ∫ u, g t (p.1, u) ∂(ν t)
  have hmean : ∀ t, Measurable[F t] (fun ω ↦ ∫ u, g t (ω, u) ∂(ν t)) := by
    intro t
    let g' : Frz Ω (F t) × β → ℝ := g t
    have hg' : Measurable g' := hg t
    exact (hg'.stronglyMeasurable.integral_prod_right' (ν := ν t)).measurable
  have hh : ∀ t, Measurable[(F t).prod inferInstance] (h t) := by
    intro t
    exact (hg t).sub ((hmean t).comp (@measurable_fst Ω β (F t) _))
  have hsec : ∀ t ω, Measurable (fun u ↦ g t (ω, u)) := fun t ω ↦
    (hg t).comp (@measurable_prodMk_left Ω β (F t) _ ω)
  obtain ⟨s, hs0, hs, hexp⟩ := bernstein_exponent hα hL n
  have hmgf : ∀ t ω, ∫⁻ u, ENNReal.ofReal (exp (s * h t (ω, u))) ∂(ν t) ≤
      ENNReal.ofReal (exp (6 * s ^ 2 * α ^ 2)) := by
    intro t ω
    obtain ⟨hint, hle⟩ := mgf_centred_le_of_psi1 (hsec t ω) hα (hpsi t ω) hs
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hle
  have hset : {ω | 66 * max (α * √(n * L)) (α * L) ≤ ∑ t ∈ range n, (g t (ω, U t ω) - ∫ u, g t (ω, u) ∂(ν t))} =
      {ω | 66 * max (α * √(n * L)) (α * L) ≤ ∑ t ∈ range n, h t (ω, U t ω)} := rfl
  rw [hset]
  calc μ {ω | 66 * max (α * √(n * L)) (α * L) ≤ ∑ t ∈ range n, h t (ω, U t ω)}
      ≤ ENNReal.ofReal (exp (-s * (66 * max (α * √(n * L)) (α * L)) + n * (6 * s ^ 2 * α ^ 2))) :=
        measure_sum_frozen_ge_leN hU hind hlaw hh hs0 hmgf n _
    _ ≤ ENNReal.ofReal (exp (-L)) := ENNReal.ofReal_le_ofReal (exp_le_exp.2 hexp)
    _ = ENNReal.ofReal δ := by
        congr 1
        rw [show -L = log δ by simp [L], exp_log hδ0]

end BcoDim.Oct30.Anchor.Conc
