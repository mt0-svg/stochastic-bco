/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.SpecLevel
public import BcoDim.Lib.StochApprox.Level
public import BcoDim.Lib.StochApprox.RandomTelescope
public import BcoDim.Lib.StochApprox.Sgd
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Integration

/-!
# The level sum, the random index, the average over the level and the randomised telescoping moment

Four closed statements of `SpecLevel.lean`: the summed levels of the plays under a rate and a
regret bound (in expectation, as in the proof of Lemma G.1 of the paper), the mean at an independent random index, the
average of a bound over the level law `rtLaw` (Lemma G.2 (4) of the paper), and the second moment of the truncated
randomised telescoping sum (Lemma G.2 (2) of the paper).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace BcoDim.Lib

/-- The square root of the mean of `f²` bounds the mean of `f` on a probability space. -/
private lemma integral_le_sqrt_integral_sq {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : MemLp f 2 μ) :
    ∫ ω, f ω ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) := by
  have hvar : 0 ≤ variance f μ := variance_nonneg f μ
  rw [variance_eq_sub hf] at hvar
  have h2 : (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
    simp only [Pi.pow_apply] at hvar
    linarith
  exact (le_abs_self _).trans (Real.abs_le_sqrt h2)

/-- One level term: the regret of the step from `Y` to `Z` bounds the mean of `ψ ∘ Z` above the
regret of `Ψ` plus `‖a - Y‖` times the mean distance to `Y`. -/
private lemma level_term_le {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E → ℝ) (a Y : E) (Z : Ω → E) (hZ : MemLp Z 2 μ)
    (hψ : Integrable (fun ω => ψ (Z ω)) μ) :
    ∫ ω, ψ (Z ω) ∂μ - ψ Y ≤
      (∫ ω, ((1 / 2) * ‖Z ω - a‖ ^ 2 + ψ (Z ω)) ∂μ - ((1 / 2) * ‖Y - a‖ ^ 2 + ψ Y)) +
        ‖a - Y‖ * ∫ ω, ‖Z ω - Y‖ ∂μ := by
  have hZa : MemLp (fun ω => ‖Z ω - a‖) 2 μ := (hZ.sub (memLp_const a)).norm
  have hsq : Integrable (fun ω => ‖Z ω - a‖ ^ 2) μ := hZa.integrable_sq
  have hZY : Integrable (fun ω => Z ω - Y) μ := (hZ.sub (memLp_const Y)).integrable one_le_two
  have hg : Integrable (fun ω => (1 / 2) * ‖Z ω - a‖ ^ 2 + ψ (Z ω)) μ :=
    (hsq.const_mul _).add hψ
  have hin : Integrable (fun ω => ⟪a - Y, Z ω - Y⟫) μ := hZY.const_inner (a - Y)
  have hpt : ∀ ω, ψ (Z ω) - ψ Y ≤
      ((1 / 2) * ‖Z ω - a‖ ^ 2 + ψ (Z ω)) - ((1 / 2) * ‖Y - a‖ ^ 2 + ψ Y)
        + ⟪a - Y, Z ω - Y⟫ := by
    intro ω
    have h := prox_level_identity E ψ a (Z ω) Y
    have h2 : 0 ≤ (1 / 2) * ‖Z ω - Y‖ ^ 2 := by positivity
    linarith
  have hc1 : Integrable (fun ω => ψ (Z ω) - ψ Y) μ := hψ.sub (integrable_const (ψ Y))
  have hc2 : Integrable (fun ω => (1 / 2) * ‖Z ω - a‖ ^ 2 + ψ (Z ω)
      - ((1 / 2) * ‖Y - a‖ ^ 2 + ψ Y)) μ := hg.sub (integrable_const _)
  have hc3 : Integrable (fun ω => (1 / 2) * ‖Z ω - a‖ ^ 2 + ψ (Z ω)
      - ((1 / 2) * ‖Y - a‖ ^ 2 + ψ Y) + ⟪a - Y, Z ω - Y⟫) μ := hc2.add hin
  have hmono : ∫ ω, (ψ (Z ω) - ψ Y) ∂μ ≤ ∫ ω, ((1 / 2) * ‖Z ω - a‖ ^ 2 + ψ (Z ω)
      - ((1 / 2) * ‖Y - a‖ ^ 2 + ψ Y) + ⟪a - Y, Z ω - Y⟫) ∂μ :=
    integral_mono hc1 hc3 (fun ω => hpt ω)
  rw [integral_add hc2 hin, integral_sub hg (integrable_const _),
    integral_sub hψ (integrable_const _)] at hmono
  have hI : ∫ ω, ⟪a - Y, Z ω - Y⟫ ∂μ ≤ ‖a - Y‖ * ∫ ω, ‖Z ω - Y‖ ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono hin (hZY.norm.const_mul _) (fun ω => real_inner_le_norm _ _)
  simp only [integral_const, probReal_univ, one_smul] at hmono
  linarith

/-- The levels in expectation (the proof of Lemma G.1 of the paper): the levels of the plays exceed the level of the
minimiser by at most the regret bound plus `‖a - Y‖ (‖Y‖ + 2 (Q N)^{1/2})`. -/
theorem sum_integral_sub_le_of_rate : LevelSumSpec := by
  intro Ω _ μ _ E _ _ ψ a Y X ts N Q C hQ hX1 hmem hψ hrate hreg
  have hstep : ∀ t ∈ Finset.Icc 1 N,
      ∫ ω, ψ (X t ω) ∂μ - ψ Y ≤
        (∫ ω, ((1 / 2) * ‖X t ω - a‖ ^ 2 + ψ (X t ω)) ∂μ - ((1 / 2) * ‖Y - a‖ ^ 2 + ψ Y)) +
          ‖a - Y‖ * ∫ ω, ‖X t ω - Y‖ ∂μ := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    exact level_term_le μ ψ a Y (X t) (hmem t ht1) (hψ t ht1)
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hS : ∑ t ∈ Finset.Icc 1 N, ∫ ω, ‖X t ω - Y‖ ∂μ ≤ ‖Y‖ + 2 * Real.sqrt (Q * N) := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simp
    · have hI : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
        ext t
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have h1 : ∫ ω, ‖X 1 ω - Y‖ ∂μ = ‖Y‖ := by
        simp [hX1]
      have hterm : ∀ t ∈ Finset.Icc 2 N,
          ∫ ω, ‖X t ω - Y‖ ∂μ ≤ Real.sqrt (Q / ((t - 1 + ts : ℕ) : ℝ)) := by
        intro t ht
        have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
        have hr := hrate (t - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at hr
        have hf : MemLp (fun ω => ‖X t ω - Y‖) 2 μ :=
          ((hmem t (by omega)).sub (memLp_const Y)).norm
        exact (integral_le_sqrt_integral_sq μ (fun ω => ‖X t ω - Y‖) hf).trans
          (Real.sqrt_le_sqrt hr)
      have h2 := Finset.sum_le_sum hterm
      have h3 := sum_sqrt_div_le_two_sqrt Q ts N hQ
      rw [hI, Finset.sum_insert (by simp), h1]
      linarith
  have hn : 0 ≤ ‖a - Y‖ := norm_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hS hn
  linarith

/-- The indicator `1{Λ = k}` of a level has mean `P(Λ = k)`. -/
private lemma integral_level_indicator {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Λ : Ω → ℕ} (hΛ : Measurable Λ) (k : ℕ) :
    ∫ ω, (if Λ ω = k then (1 : ℝ) else 0) ∂μ = μ.real {ω | Λ ω = k} := by
  have hset : MeasurableSet {ω | Λ ω = k} := hΛ (measurableSet_singleton k)
  have hfun : (fun ω => if Λ ω = k then (1 : ℝ) else 0) = {ω | Λ ω = k}.indicator 1 := by
    funext ω
    simp [Set.indicator_apply]
  rw [hfun, integral_indicator_one hset]

/-- The level indicator is measurable. -/
private lemma measurable_level_indicator {Ω : Type} [MeasurableSpace Ω] {Λ : Ω → ℕ}
    (hΛ : Measurable Λ) (k : ℕ) :
    Measurable (fun ω => if Λ ω = k then (1 : ℝ) else 0) :=
  (measurable_from_nat (f := fun n : ℕ => if n = k then (1 : ℝ) else 0)).comp hΛ

/-- For a function `φ` on the levels and an integrable `G` independent of the level `Λ`,
`E (φ(Λ) G) = E φ(Λ) E G`. -/
private lemma integral_comp_mul_indep {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Λ : Ω → ℕ} (hΛ : Measurable Λ) (φ : ℕ → ℝ) {G : Ω → ℝ}
    (hG : Integrable G μ) (hind : IndepFun Λ G μ) :
    ∫ ω, φ (Λ ω) * G ω ∂μ = (∫ ω, φ (Λ ω) ∂μ) * ∫ ω, G ω ∂μ := by
  have hφ : Measurable φ := measurable_from_nat
  have hind' : IndepFun (φ ∘ Λ) (id ∘ G) μ := hind.comp hφ measurable_id
  exact hind'.integral_mul_eq_mul_integral (hφ.comp hΛ).aestronglyMeasurable
    hG.aestronglyMeasurable

/-- For a level `Λ` independent of an integrable `F`, `E (1{Λ = k} F) = P(Λ = k) E F`. -/
private lemma integral_level_indicator_mul {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Λ : Ω → ℕ} (hΛ : Measurable Λ) {F : Ω → ℝ} (hF : Integrable F μ)
    (hind : IndepFun Λ F μ) (k : ℕ) :
    ∫ ω, (if Λ ω = k then (1 : ℝ) else 0) * F ω ∂μ = μ.real {ω | Λ ω = k} * ∫ ω, F ω ∂μ := by
  have h := integral_comp_mul_indep μ hΛ (fun n : ℕ => if n = k then (1 : ℝ) else 0) hF hind
  rw [integral_level_indicator μ hΛ k] at h
  exact h

/-- Lemma G.2 of the paper, the mean at an independent random index: `E F Λ = ∑_{k ≤ L} P(Λ = k) E F k`. -/
theorem integral_comp_randomIndex : RandomIndexSpec := by
  intro Ω _ μ _ L Λ F hΛ hΛL hF hind
  have hpt : ∀ ω, F (Λ ω) ω = ∑ k ∈ Finset.range (L + 1),
      (if Λ ω = k then (1 : ℝ) else 0) * F k ω := by
    intro ω
    have hlt : Λ ω ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by have := hΛL ω; omega)
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp [hlt]
  have hterm : ∀ k ∈ Finset.range (L + 1),
      Integrable (fun ω => (if Λ ω = k then (1 : ℝ) else 0) * F k ω) μ := by
    intro k hk
    have hkL : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (hF k hkL).bdd_mul (c := 1) (measurable_level_indicator hΛ k).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        show ‖(if Λ ω = k then (1 : ℝ) else 0)‖ ≤ 1
        split_ifs <;> norm_num)
  have hsum_int : Integrable (fun ω => ∑ k ∈ Finset.range (L + 1),
      (if Λ ω = k then (1 : ℝ) else 0) * F k ω) μ := integrable_finsetSum _ hterm
  have hfun : (fun ω => F (Λ ω) ω) = fun ω => ∑ k ∈ Finset.range (L + 1),
      (if Λ ω = k then (1 : ℝ) else 0) * F k ω := funext hpt
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact hsum_int
  · rw [hfun, integral_finsetSum _ hterm]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hkL : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact integral_level_indicator_mul μ hΛ (hF k hkL) (hind k hkL) k

/-- `∑_{k < L} 2^{-(k+1)} = 1 - 2^{-L}`. -/
private lemma sum_half_pow_range (L : ℕ) :
    ∑ k ∈ Finset.range L, (2 : ℝ)⁻¹ ^ (k + 1) = 1 - (2 : ℝ)⁻¹ ^ L := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- `∑_{k < L} k 2^{-(k+1)} = 1 - (L + 1) 2^{-L}`. -/
private lemma sum_mul_half_pow_range (L : ℕ) :
    ∑ k ∈ Finset.range L, (k : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1)
      = 1 - ((L : ℝ) + 1) * (2 : ℝ)⁻¹ ^ L := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The level law has nonnegative weights. -/
private lemma rtLaw_nonneg' (L k : ℕ) : 0 ≤ rtLaw L k := by
  unfold rtLaw
  split_ifs <;> positivity

/-- The level law sums to one. -/
private lemma rtLaw_sum_eq_one (L : ℕ) : ∑ k ∈ Finset.range (L + 1), rtLaw L k = 1 := by
  rw [Finset.sum_range_succ]
  have h1 : ∑ k ∈ Finset.range L, rtLaw L k = ∑ k ∈ Finset.range L, (2 : ℝ)⁻¹ ^ (k + 1) :=
    Finset.sum_congr rfl fun k hk => by
      simp [rtLaw, Finset.mem_range.mp hk]
  have h2 : rtLaw L L = (2 : ℝ)⁻¹ ^ L := by
    simp [rtLaw]
  rw [h1, h2, sum_half_pow_range]
  ring

/-- The mean level of the law is at most one: `∑ k P(Λ = k) k ≤ 1`. -/
private lemma rtLaw_mean_le_one (L : ℕ) :
    ∑ k ∈ Finset.range (L + 1), rtLaw L k * (k : ℝ) ≤ 1 := by
  rw [Finset.sum_range_succ]
  have h1 : ∑ k ∈ Finset.range L, rtLaw L k * (k : ℝ)
      = ∑ k ∈ Finset.range L, (k : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) :=
    Finset.sum_congr rfl fun k hk => by
      rw [show rtLaw L k = (2 : ℝ)⁻¹ ^ (k + 1) by simp [rtLaw, Finset.mem_range.mp hk]]
      ring
  have h2 : rtLaw L L * (L : ℝ) = (L : ℝ) * (2 : ℝ)⁻¹ ^ L := by
    rw [show rtLaw L L = (2 : ℝ)⁻¹ ^ L by simp [rtLaw]]
    ring
  rw [h1, h2, sum_mul_half_pow_range]
  have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ L := by positivity
  linarith

/-- Lemma G.2 (4) of the paper: the average over the level of a bound `A + B (1 + log N) + C N^{1/2}` at
`N = N₀ 2^k` is at most `A + B (1 + log (2 N₀)) + 2.71 C N₀^{1/2}`. -/
theorem sum_rtLaw_mul_le : RtAverageSpec := by
  intro L N₀ f A B C hN₀ hB hC hf
  have hN0 : (0 : ℝ) < N₀ := by
    have : (1 : ℝ) ≤ N₀ := by exact_mod_cast hN₀
    linarith
  have hlog : ∀ k : ℕ, Real.log ((N₀ * 2 ^ k : ℕ) : ℝ) = Real.log N₀ + k * Real.log 2 := by
    intro k
    push_cast
    rw [Real.log_mul hN0.ne' (by positivity), Real.log_pow]
  have hsqrt : ∀ k : ℕ,
      Real.sqrt ((N₀ * 2 ^ k : ℕ) : ℝ) = Real.sqrt N₀ * Real.sqrt ((2 : ℝ) ^ k) := by
    intro k
    push_cast
    rw [Real.sqrt_mul hN0.le]
  have hterm : ∀ k ∈ Finset.range (L + 1), rtLaw L k * f (N₀ * 2 ^ k) ≤
      A * rtLaw L k + B * (1 + Real.log N₀) * rtLaw L k
        + B * Real.log 2 * (rtLaw L k * (k : ℝ))
        + C * Real.sqrt N₀ * (rtLaw L k * Real.sqrt ((2 : ℝ) ^ k)) := by
    intro k hk
    have hkL : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h := hf k hkL
    rw [hlog k, hsqrt k] at h
    have h' := mul_le_mul_of_nonneg_left h (rtLaw_nonneg' L k)
    calc rtLaw L k * f (N₀ * 2 ^ k)
        ≤ rtLaw L k * (A + B * (1 + (Real.log N₀ + k * Real.log 2))
            + C * (Real.sqrt N₀ * Real.sqrt ((2 : ℝ) ^ k))) := h'
      _ = A * rtLaw L k + B * (1 + Real.log N₀) * rtLaw L k
          + B * Real.log 2 * (rtLaw L k * (k : ℝ))
          + C * Real.sqrt N₀ * (rtLaw L k * Real.sqrt ((2 : ℝ) ^ k)) := by ring
  have hsplit : ∑ k ∈ Finset.range (L + 1), (A * rtLaw L k + B * (1 + Real.log N₀) * rtLaw L k
        + B * Real.log 2 * (rtLaw L k * (k : ℝ))
        + C * Real.sqrt N₀ * (rtLaw L k * Real.sqrt ((2 : ℝ) ^ k)))
      = A * ∑ k ∈ Finset.range (L + 1), rtLaw L k
        + B * (1 + Real.log N₀) * ∑ k ∈ Finset.range (L + 1), rtLaw L k
        + B * Real.log 2 * ∑ k ∈ Finset.range (L + 1), rtLaw L k * (k : ℝ)
        + C * Real.sqrt N₀ * ∑ k ∈ Finset.range (L + 1), rtLaw L k * Real.sqrt ((2 : ℝ) ^ k) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hsum := Finset.sum_le_sum hterm
  have hS0 := rtLaw_sum_eq_one L
  have hS1 := rtLaw_mean_le_one L
  have hS2 := (rtLaw_moments L).2
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have ha := mul_le_mul_of_nonneg_left hS1 (mul_nonneg hB hlog2)
  have hb := mul_le_mul_of_nonneg_left hS2 (mul_nonneg hC (Real.sqrt_nonneg (N₀ : ℝ)))
  have hl2 : Real.log (2 * (N₀ : ℝ)) = Real.log 2 + Real.log N₀ := by
    rw [Real.log_mul two_ne_zero hN0.ne']
  rw [hsplit, hS0] at hsum
  rw [hl2]
  linarith

/-- Minkowski's inequality for two terms in `L²`. -/
private lemma minkowski_two {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {E : Type}
    [NormedAddCommGroup E] (A B : Ω → E) (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) :
    Real.sqrt (∫ ω, ‖A ω + B ω‖ ^ 2 ∂μ)
      ≤ Real.sqrt (∫ ω, ‖A ω‖ ^ 2 ∂μ) + Real.sqrt (∫ ω, ‖B ω‖ ^ 2 ∂μ) := by
  have hmem : ∀ i ∈ ({0, 1} : Finset ℕ), MemLp (fun ω => if i = 0 then A ω else B ω) 2 μ := by
    intro i _
    by_cases hi : i = 0
    · simpa [hi] using hA
    · simpa [hi] using hB
  have h := sqrt_integral_norm_sum_sq_le Ω μ E ℕ {0, 1}
    (fun i ω => if i = 0 then A ω else B ω) hmem
  simpa [Finset.sum_pair] using h

/-- A level truncation `1{i ≤ Λ} V` of an `L²` function is in `L²`. -/
private lemma memLp_ite_le {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {E : Type}
    [NormedAddCommGroup E] {Λ : Ω → ℕ} (hΛ : Measurable Λ) (i : ℕ) {V : Ω → E}
    (hV : MemLp V 2 μ) : MemLp (fun ω => if i ≤ Λ ω then V ω else 0) 2 μ := by
  have hset : MeasurableSet {ω | i ≤ Λ ω} := measurableSet_le measurable_const hΛ
  have hfun : (fun ω => if i ≤ Λ ω then V ω else 0) = {ω | i ≤ Λ ω}.indicator V := by
    funext ω
    simp [Set.indicator_apply]
  rw [hfun]
  exact hV.indicator hset.nullMeasurableSet

/-- The mean of the indicator `1{l ≤ Λ}` is `P(l ≤ Λ)`. -/
private lemma integral_le_level_indicator {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Λ : Ω → ℕ} (hΛ : Measurable Λ) (l : ℕ) :
    ∫ ω, (if l ≤ Λ ω then (1 : ℝ) else 0) ∂μ = μ.real {ω | l ≤ Λ ω} := by
  have hset : MeasurableSet {ω | l ≤ Λ ω} := measurableSet_le measurable_const hΛ
  have hfun : (fun ω => if l ≤ Λ ω then (1 : ℝ) else 0) = {ω | l ≤ Λ ω}.indicator 1 := by
    funext ω
    simp [Set.indicator_apply]
  rw [hfun, integral_indicator_one hset]

/-- The second moment of the level-truncated increment: `E ‖1{l ≤ Λ} 2^l Δ‖² ≤ 2^l E ‖Δ‖²`,
since `P(l ≤ Λ) ≤ 2^{-l}` and `Λ` is independent of `Δ`. -/
private lemma integral_sq_level_term_le {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Λ : Ω → ℕ} (hΛ : Measurable Λ) (l : ℕ) {Δ : Ω → E}
    (hΔ : MemLp Δ 2 μ) (hind : IndepFun Λ Δ μ) (hp : μ.real {ω | l ≤ Λ ω} ≤ (2 : ℝ)⁻¹ ^ l) :
    ∫ ω, ‖(if l ≤ Λ ω then (2 : ℝ) ^ l • Δ ω else 0)‖ ^ 2 ∂μ ≤
      (2 : ℝ) ^ l * ∫ ω, ‖Δ ω‖ ^ 2 ∂μ := by
  have hG : Integrable (fun ω => ‖Δ ω‖ ^ 2) μ := hΔ.norm.integrable_sq
  have hGind : IndepFun Λ (fun ω => ‖Δ ω‖ ^ 2) μ :=
    hind.comp measurable_id (measurable_norm.pow_const 2)
  have hD : 0 ≤ ∫ ω, ‖Δ ω‖ ^ 2 ∂μ := integral_nonneg fun ω => by positivity
  have hn : ‖(2 : ℝ) ^ l‖ = (2 : ℝ) ^ l := by
    rw [norm_pow]
    norm_num
  have hpt : ∀ ω, ‖(if l ≤ Λ ω then (2 : ℝ) ^ l • Δ ω else 0)‖ ^ 2
      = (2 : ℝ) ^ l * (2 : ℝ) ^ l * ((if l ≤ Λ ω then (1 : ℝ) else 0) * ‖Δ ω‖ ^ 2) := by
    intro ω
    by_cases h : l ≤ Λ ω
    · simp only [h, ↓reduceIte, norm_smul, hn]
      ring
    · simp [h]
  have hfun : (fun ω => ‖(if l ≤ Λ ω then (2 : ℝ) ^ l • Δ ω else 0)‖ ^ 2)
      = fun ω => (2 : ℝ) ^ l * (2 : ℝ) ^ l * ((if l ≤ Λ ω then (1 : ℝ) else 0) * ‖Δ ω‖ ^ 2) :=
    funext hpt
  have hmain : ∫ ω, (if l ≤ Λ ω then (1 : ℝ) else 0) * ‖Δ ω‖ ^ 2 ∂μ
      = (∫ ω, (if l ≤ Λ ω then (1 : ℝ) else 0) ∂μ) * ∫ ω, ‖Δ ω‖ ^ 2 ∂μ :=
    integral_comp_mul_indep μ hΛ (fun n : ℕ => if l ≤ n then (1 : ℝ) else 0) hG hGind
  rw [hfun, integral_const_mul, hmain, integral_le_level_indicator μ hΛ l]
  have hk : (2 : ℝ) ^ l * (2 : ℝ) ^ l * (2 : ℝ)⁻¹ ^ l = (2 : ℝ) ^ l := by
    have h1 : (2 : ℝ) ^ l * (2 : ℝ)⁻¹ ^ l = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
    calc (2 : ℝ) ^ l * (2 : ℝ) ^ l * (2 : ℝ)⁻¹ ^ l
        = (2 : ℝ) ^ l * ((2 : ℝ) ^ l * (2 : ℝ)⁻¹ ^ l) := by ring
      _ = (2 : ℝ) ^ l := by rw [h1, mul_one]
  have h2 : (2 : ℝ) ^ l * (2 : ℝ) ^ l * (μ.real {ω | l ≤ Λ ω} * ∫ ω, ‖Δ ω‖ ^ 2 ∂μ)
      ≤ (2 : ℝ) ^ l * (2 : ℝ) ^ l * ((2 : ℝ)⁻¹ ^ l * ∫ ω, ‖Δ ω‖ ^ 2 ∂μ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hD) (by positivity)
  have h3 : (2 : ℝ) ^ l * (2 : ℝ) ^ l * ((2 : ℝ)⁻¹ ^ l * ∫ ω, ‖Δ ω‖ ^ 2 ∂μ)
      = (2 : ℝ) ^ l * ∫ ω, ‖Δ ω‖ ^ 2 ∂μ := by
    rw [← mul_assoc, hk]
  linarith

/-- The term of the telescoping sum at level `l`: its `L²` norm is at most `(1 + √2) √t₀`. -/
private lemma rt_level_term {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (L : ℕ) (ξ : ℕ → Ω → E) (Λ : Ω → ℕ) (Y : E) (t₀ : ℝ)
    (ht₀ : 0 ≤ t₀) (hΛ : Measurable Λ) (hξ : ∀ l, MemLp (ξ l) 2 μ)
    (hind : ∀ l, 1 ≤ l → l ≤ L → IndepFun Λ (fun ω => ξ l ω - ξ (l - 1) ω) μ)
    (hΛp : ∀ l, 1 ≤ l → l ≤ L → μ.real {ω | l ≤ Λ ω} ≤ (2 : ℝ)⁻¹ ^ l)
    (hξY : ∀ l, l ≤ L → ∫ ω, ‖ξ l ω - Y‖ ^ 2 ∂μ ≤ t₀ * (2 : ℝ)⁻¹ ^ l)
    (l : ℕ) (hl1 : 1 ≤ l) (hlL : l ≤ L) :
    Real.sqrt (∫ ω, ‖(if l ≤ Λ ω then (2 : ℝ) ^ l • (ξ l ω - ξ (l - 1) ω) else 0)‖ ^ 2 ∂μ)
      ≤ (1 + Real.sqrt 2) * Real.sqrt t₀ := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hΔ : MemLp (fun ω => ξ (m + 1) ω - ξ m ω) 2 μ := (hξ (m + 1)).sub (hξ m)
  have hΔind : IndepFun Λ (fun ω => ξ (m + 1) ω - ξ m ω) μ := by
    have h := hind (m + 1) (by omega) hlL
    rwa [Nat.add_sub_cancel] at h
  have hA : ∫ ω, ‖(if m + 1 ≤ Λ ω then (2 : ℝ) ^ (m + 1) • (ξ (m + 1) ω - ξ m ω) else 0)‖ ^ 2 ∂μ
      ≤ (2 : ℝ) ^ (m + 1) * ∫ ω, ‖ξ (m + 1) ω - ξ m ω‖ ^ 2 ∂μ :=
    integral_sq_level_term_le μ hΛ (m + 1) hΔ hΔind (hΛp (m + 1) hl1 hlL)
  have hD : Real.sqrt (∫ ω, ‖ξ (m + 1) ω - ξ m ω‖ ^ 2 ∂μ)
      ≤ Real.sqrt (t₀ * (2 : ℝ)⁻¹ ^ (m + 1)) + Real.sqrt (t₀ * (2 : ℝ)⁻¹ ^ m) := by
    have hA' : MemLp (fun ω => ξ (m + 1) ω - Y) 2 μ := (hξ (m + 1)).sub (memLp_const Y)
    have hB' : MemLp (fun ω => Y - ξ m ω) 2 μ := (memLp_const Y).sub (hξ m)
    have hmk : Real.sqrt (∫ ω, ‖(ξ (m + 1) ω - Y) + (Y - ξ m ω)‖ ^ 2 ∂μ)
        ≤ Real.sqrt (∫ ω, ‖ξ (m + 1) ω - Y‖ ^ 2 ∂μ)
          + Real.sqrt (∫ ω, ‖Y - ξ m ω‖ ^ 2 ∂μ) :=
      minkowski_two μ _ _ hA' hB'
    have e1 : ∫ ω, ‖(ξ (m + 1) ω - Y) + (Y - ξ m ω)‖ ^ 2 ∂μ
        = ∫ ω, ‖ξ (m + 1) ω - ξ m ω‖ ^ 2 ∂μ := by
      congr 1
      funext ω
      rw [show (ξ (m + 1) ω - Y) + (Y - ξ m ω) = ξ (m + 1) ω - ξ m ω by abel]
    have e2 : ∫ ω, ‖Y - ξ m ω‖ ^ 2 ∂μ = ∫ ω, ‖ξ m ω - Y‖ ^ 2 ∂μ := by
      congr 1
      funext ω
      rw [norm_sub_rev]
    rw [e1, e2] at hmk
    have hb1 : Real.sqrt (∫ ω, ‖ξ (m + 1) ω - Y‖ ^ 2 ∂μ)
        ≤ Real.sqrt (t₀ * (2 : ℝ)⁻¹ ^ (m + 1)) :=
      Real.sqrt_le_sqrt (hξY (m + 1) hlL)
    have hb2 : Real.sqrt (∫ ω, ‖ξ m ω - Y‖ ^ 2 ∂μ) ≤ Real.sqrt (t₀ * (2 : ℝ)⁻¹ ^ m) :=
      Real.sqrt_le_sqrt (hξY m (by omega))
    linarith
  have hB : Real.sqrt (∫ ω, ‖(if m + 1 ≤ Λ ω then (2 : ℝ) ^ (m + 1) • (ξ (m + 1) ω - ξ m ω)
      else 0)‖ ^ 2 ∂μ)
      ≤ Real.sqrt ((2 : ℝ) ^ (m + 1)) * Real.sqrt (∫ ω, ‖ξ (m + 1) ω - ξ m ω‖ ^ 2 ∂μ) := by
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1))]
    exact Real.sqrt_le_sqrt hA
  have hinv : (2 : ℝ)⁻¹ ^ m * (2 : ℝ) ^ m = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
  have hsq1 : Real.sqrt ((2 : ℝ) ^ (m + 1)) * Real.sqrt ((2 : ℝ)⁻¹ ^ (m + 1)) = 1 := by
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1)), ← mul_pow,
      mul_inv_cancel₀ two_ne_zero, one_pow, Real.sqrt_one]
  have hsq2 : Real.sqrt ((2 : ℝ) ^ (m + 1)) * Real.sqrt ((2 : ℝ)⁻¹ ^ m) = Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1))]
    congr 1
    calc (2 : ℝ) ^ (m + 1) * (2 : ℝ)⁻¹ ^ m = 2 * ((2 : ℝ)⁻¹ ^ m * (2 : ℝ) ^ m) := by ring
      _ = 2 := by rw [hinv, mul_one]
  have hE : Real.sqrt ((2 : ℝ) ^ (m + 1))
      * (Real.sqrt (t₀ * (2 : ℝ)⁻¹ ^ (m + 1)) + Real.sqrt (t₀ * (2 : ℝ)⁻¹ ^ m))
      = (1 + Real.sqrt 2) * Real.sqrt t₀ := by
    rw [Real.sqrt_mul ht₀, Real.sqrt_mul ht₀]
    linear_combination Real.sqrt t₀ * hsq1 + Real.sqrt t₀ * hsq2
  calc Real.sqrt (∫ ω, ‖(if m + 1 ≤ Λ ω then (2 : ℝ) ^ (m + 1) • (ξ (m + 1) ω - ξ m ω)
        else 0)‖ ^ 2 ∂μ)
      ≤ Real.sqrt ((2 : ℝ) ^ (m + 1)) * Real.sqrt (∫ ω, ‖ξ (m + 1) ω - ξ m ω‖ ^ 2 ∂μ) := hB
    _ ≤ Real.sqrt ((2 : ℝ) ^ (m + 1))
        * (Real.sqrt (t₀ * (2 : ℝ)⁻¹ ^ (m + 1)) + Real.sqrt (t₀ * (2 : ℝ)⁻¹ ^ m)) :=
      mul_le_mul_of_nonneg_left hD (Real.sqrt_nonneg _)
    _ = (1 + Real.sqrt 2) * Real.sqrt t₀ := hE

/-- Lemma G.2 (2) of the paper: the truncated randomised telescoping sum is within
`(1 + (1 + 2^{1/2}) L) t₀^{1/2}` of `Y` in `L²`. -/
theorem sqrt_integral_rt_sub_sq_le : RtSecondMomentSpec := by
  intro Ω _ μ _ E _ _ _ _ L ξ Λ Y t₀ ht₀ hΛ hξ hind hΛp hξY
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 L := by simp
  have hpt : ∀ ω, ξ 0 ω + ∑ l ∈ Finset.Icc 1 L,
      (if l ≤ Λ ω then (2 : ℝ) ^ l • (ξ l ω - ξ (l - 1) ω) else 0) - Y
      = ∑ l ∈ insert 0 (Finset.Icc 1 L), (if l = 0 then ξ 0 ω - Y
          else if l ≤ Λ ω then (2 : ℝ) ^ l • (ξ l ω - ξ (l - 1) ω) else 0) := by
    intro ω
    have hc : ∑ l ∈ Finset.Icc 1 L, (if l = 0 then ξ 0 ω - Y
          else if l ≤ Λ ω then (2 : ℝ) ^ l • (ξ l ω - ξ (l - 1) ω) else 0)
        = ∑ l ∈ Finset.Icc 1 L, (if l ≤ Λ ω then (2 : ℝ) ^ l • (ξ l ω - ξ (l - 1) ω) else 0) := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl0 : l ≠ 0 := by
        have := (Finset.mem_Icc.mp hl).1
        omega
      simp only [hl0, ↓reduceIte]
    rw [Finset.sum_insert h0]
    simp only [↓reduceIte, hc]
    abel
  have hmem : ∀ i ∈ insert 0 (Finset.Icc 1 L), MemLp (fun ω => if i = 0 then ξ 0 ω - Y
      else if i ≤ Λ ω then (2 : ℝ) ^ i • (ξ i ω - ξ (i - 1) ω) else 0) 2 μ := by
    intro i _
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte]
      exact (hξ 0).sub (memLp_const Y)
    · simp only [hi0, ↓reduceIte]
      have hV : MemLp (fun ω => (2 : ℝ) ^ i • (ξ i ω - ξ (i - 1) ω)) 2 μ :=
        ((hξ i).sub (hξ (i - 1))).const_smul _
      exact memLp_ite_le μ hΛ i hV
  have hminkowski : Real.sqrt (∫ ω, ‖∑ l ∈ insert 0 (Finset.Icc 1 L), (if l = 0 then ξ 0 ω - Y
        else if l ≤ Λ ω then (2 : ℝ) ^ l • (ξ l ω - ξ (l - 1) ω) else 0)‖ ^ 2 ∂μ)
      ≤ Real.sqrt (∫ ω, ‖ξ 0 ω - Y‖ ^ 2 ∂μ)
        + ∑ l ∈ Finset.Icc 1 L, Real.sqrt (∫ ω, ‖(if l = 0 then ξ 0 ω - Y
          else if l ≤ Λ ω then (2 : ℝ) ^ l • (ξ l ω - ξ (l - 1) ω) else 0)‖ ^ 2 ∂μ) := by
    have h := sqrt_integral_norm_sum_sq_le Ω μ E ℕ (insert 0 (Finset.Icc 1 L))
      (fun l ω => if l = 0 then ξ 0 ω - Y
        else if l ≤ Λ ω then (2 : ℝ) ^ l • (ξ l ω - ξ (l - 1) ω) else 0) hmem
    rw [Finset.sum_insert h0] at h
    simpa using h
  have hzero : Real.sqrt (∫ ω, ‖ξ 0 ω - Y‖ ^ 2 ∂μ) ≤ Real.sqrt t₀ :=
    Real.sqrt_le_sqrt (by simpa using hξY 0 (Nat.zero_le L))
  have hrest : ∑ l ∈ Finset.Icc 1 L, Real.sqrt (∫ ω, ‖(if l = 0 then ξ 0 ω - Y
        else if l ≤ Λ ω then (2 : ℝ) ^ l • (ξ l ω - ξ (l - 1) ω) else 0)‖ ^ 2 ∂μ)
      ≤ ∑ l ∈ Finset.Icc 1 L, (1 + Real.sqrt 2) * Real.sqrt t₀ := by
    refine Finset.sum_le_sum fun l hl => ?_
    obtain ⟨hl1, hlL⟩ := Finset.mem_Icc.mp hl
    have hl0 : l ≠ 0 := by omega
    simp only [hl0, ↓reduceIte]
    exact rt_level_term μ L ξ Λ Y t₀ ht₀ hΛ hξ hind hΛp hξY l hl1 hlL
  have hcard : ∑ l ∈ Finset.Icc 1 L, (1 + Real.sqrt 2) * Real.sqrt t₀
      = (L : ℝ) * ((1 + Real.sqrt 2) * Real.sqrt t₀) := by
    simp [Finset.sum_const, Nat.card_Icc]
  simp only [hpt]
  linarith [hminkowski, hzero, hrest, hcard]

end BcoDim.Lib
