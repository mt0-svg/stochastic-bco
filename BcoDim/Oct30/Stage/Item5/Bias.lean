/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Stage.Item5.Ident
public import BcoDim.Oct30.Stage.Item5.Dyadic

@[expose] public section

/-!
# Item 5 of Lemma 5.6 of the paper: the bias of the invariant law

The steps `h_j = h/2^j` have invariant laws `μ_j` (`μ_0` is the given one by uniqueness). The dyadic bound gives
`‖m_j - m_{j+1}‖ ≤ h_j √S(h)` (`S` is nondecreasing in the step, `dyS_mono`), and the mean bound for invariant laws
gives `‖m_J - m_π‖ ≤ √(h_J m) C`. Summed, `‖m_h - m_π‖ ≤ 2h√S(h) + √(h_J m) C` for every `J`, so
`‖m_h - m_π‖ ≤ 2h√S(h)` (`Pot.mean_bias`).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BcoDim.Oct30.Stage

open BcoDim.Oct30.Count

/-- `S` of the dyadic bound is nondecreasing in the step. -/
theorem dyS_mono {L m ν Λ Λθ K h h' : ℝ} (hm : 0 < m) (hν : 0 ≤ ν) (hΛ : 0 ≤ Λ) (h0 : 0 ≤ h')
    (hh : h' ≤ h) (hL0 : 0 ≤ L) (hL : h * L < 4) : dyS L m ν Λ Λθ K h' ≤ dyS L m ν Λ Λθ K h := by
  unfold dyS
  have hp : 0 < 1 - h * L / 4 := by linarith
  have hle : 1 - h * L / 4 ≤ 1 - h' * L / 4 := by nlinarith
  have hq : ν * Λ / (1 - h' * L / 4) ≤ ν * Λ / (1 - h * L / 4) :=
    div_le_div₀ (mul_nonneg hν hΛ) le_rfl hp hle
  have hX : L ^ 2 * (ν * Λ / (1 - h' * L / 4)) + ν ^ 2 * K ^ 2 ≤ L ^ 2 * (ν * Λ / (1 - h * L / 4)) + ν ^ 2 * K ^ 2 :=
    add_le_add (mul_le_mul_of_nonneg_left hq (sq_nonneg L)) le_rfl
  have hX0 : 0 ≤ L ^ 2 * (ν * Λ / (1 - h' * L / 4)) + ν ^ 2 * K ^ 2 :=
    add_nonneg (mul_nonneg (sq_nonneg L) (div_nonneg (mul_nonneg hν hΛ) (hp.trans_le hle).le))
      (mul_nonneg (sq_nonneg ν) (sq_nonneg K))
  have hY : (1 + h' * m) * (L ^ 2 * (ν * Λ / (1 - h' * L / 4)) + ν ^ 2 * K ^ 2) ≤
      (1 + h * m) * (L ^ 2 * (ν * Λ / (1 - h * L / 4)) + ν ^ 2 * K ^ 2) :=
    mul_le_mul (by nlinarith) hX hX0 (by nlinarith)
  exact add_le_add le_rfl ((div_le_div_iff_of_pos_right (by positivity)).2 hY)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

namespace Pot

variable {f : E → ℝ} {gf : E → E} {ℓ Lf m Λf Λθf K : ℝ} (P : Pot f gf ℓ Lf m Λf Λθf K)
include P

/-- The bias of the invariant law at step `h`: `‖m_h - m_π‖ ≤ 2h √S(h)`. -/
theorem mean_bias {h ν σ : ℝ} (h0 : 0 < h) (hν : 0 < ν) (hσ : 0 < σ) (hσm : σ ^ 2 * m = ν)
    (hL : h * (Lf + m) ≤ 1) (hm1 : h * m < 1) (hΛ : 0 ≤ Λf) {flo : ℝ} (hlo : ∀ x, flo ≤ f x) (lZ : ℝ)
    {π : Measure E} [IsProbabilityMeasure π]
    (hπ : ∀ Φ : E → ℝ, ∫ x, Φ x ∂π = ∫ u, Real.exp (-(f (σ • u) / ν) - lZ) * Φ (σ • u) ∂stdGaussian E)
    (hmπ : Integrable (fun a => ‖a‖) π) {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Invariant (kstep gf m h ν) (stdGaussian E) μ) (hμ2 : Integrable (fun a => ‖a‖ ^ 2) μ) :
    ‖∫ x, x ∂μ - ∫ x, x ∂π‖ ≤
      2 * h * √(dyS (Lf + m) m ν (Λf + m * Module.finrank ℝ E) (Λθf + m * Module.finrank ℝ E) K h) := by
  have hm := P.m_pos
  have hLf := P.Lf_pos
  -- the dyadic steps and their invariant laws
  have hj : ∀ j : ℕ, 0 < h / 2 ^ j ∧ h / 2 ^ j * (Lf + m) ≤ 1 ∧ h / 2 ^ j * m < 1 := fun j => by
    have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hle : h / 2 ^ j ≤ h := div_le_self h0.le h2
    refine ⟨by positivity, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right hle (by linarith)).trans hL
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle hm.le) hm1
  have hex : ∀ j : ℕ, ∃ μ' : Measure E, IsProbabilityMeasure μ' ∧
      Invariant (kstep gf m (h / 2 ^ j) ν) (stdGaussian E) μ' ∧ Integrable (fun a => ‖a‖ ^ 2) μ' :=
    fun j => P.exists_inv ν (hj j).1 (hj j).2.1 (hj j).2.2
  choose μs hμp hμi hμ2s using hex
  have hμ0 : μ = μs 0 := by
    have h00 := hμi 0
    rw [pow_zero, div_one] at h00
    have := hμp 0
    exact (P.rcontr ν h0 hL hm1).invariant_unique (stdGaussian E) hμ h00 (integrable_norm_of_sq hμ2)
      (integrable_norm_of_sq (hμ2s 0))
  -- one dyadic step
  obtain ⟨S, hS⟩ : ∃ S, S =
      dyS (Lf + m) m ν (Λf + m * Module.finrank ℝ E) (Λθf + m * Module.finrank ℝ E) K h := ⟨_, rfl⟩
  rw [← hS]
  have hΛ' : 0 ≤ Λf + m * Module.finrank ℝ E := add_nonneg hΛ (mul_nonneg hm.le (Nat.cast_nonneg _))
  have hL4 : h * (Lf + m) < 4 := by linarith
  have hd : ∀ j : ℕ, ‖∫ x, x ∂μs j - ∫ x, x ∂μs (j + 1)‖ ^ 2 ≤ (h / 2 ^ j) ^ 2 * S := fun j => by
    have := hμp j
    have := hμp (j + 1)
    have hi2 := hμi (j + 1)
    rw [show h / 2 ^ (j + 1) = h / 2 ^ j / 2 by rw [pow_succ, div_div]] at hi2
    have hdy := P.dyadic (hj j).1 hν.le (hj j).2.1 (hj j).2.2 (hμi j) (hμ2s j) hi2 (hμ2s (j + 1))
    have hmono : dyS (Lf + m) m ν (Λf + m * Module.finrank ℝ E) (Λθf + m * Module.finrank ℝ E) K (h / 2 ^ j) ≤ S :=
      hS ▸ dyS_mono hm hν.le hΛ' (hj j).1.le (div_le_self h0.le (one_le_pow₀ (by norm_num))) (by linarith) hL4
    exact hdy.trans (mul_le_mul_of_nonneg_left hmono (sq_nonneg _))
  have hS0 : 0 ≤ S :=
    (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < (h / 2 ^ 0) ^ 2)).1 ((sq_nonneg _).trans (hd 0))
  have hstep : ∀ j : ℕ, ‖∫ x, x ∂μs j - ∫ x, x ∂μs (j + 1)‖ ≤ h / 2 ^ j * √S := fun j => by
    have key : ‖∫ x, x ∂μs j - ∫ x, x ∂μs (j + 1)‖ ^ 2 ≤ (h / 2 ^ j * √S) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hS0]; exact hd j
    have hy0 : 0 ≤ h / 2 ^ j * √S := mul_nonneg (hj j).1.le (Real.sqrt_nonneg _)
    nlinarith [norm_nonneg (∫ x, x ∂μs j - ∫ x, x ∂μs (j + 1))]
  -- the telescoping sum and the mean bound at `h_J`
  obtain ⟨Cid, hCid⟩ : ∃ c, c = σ * (Real.exp (-(flo / ν) - lZ) *
      (malaK (σ ^ 2 * Lf / ν) (σ * ℓ / ν) * malaM3 (E := E) + ∫ ξ, ‖ξ‖ ∂stdGaussian E)) := ⟨_, rfl⟩
  have htel : ∀ J : ℕ, ‖∫ x, x ∂μ - ∫ x, x ∂π‖ ≤ 2 * h * √S + √(h / 2 ^ J * m) * Cid := fun J => by
    have h1 : ‖∫ x, x ∂μs 0 - ∫ x, x ∂μs J‖ ≤ ∑ j ∈ Finset.range J, h / 2 ^ j * √S := by
      have := dist_le_range_sum_dist (fun j => ∫ x, x ∂μs j) J
      simp only [dist_eq_norm] at this
      exact this.trans (Finset.sum_le_sum fun j _ => hstep j)
    have h2 : ∑ j ∈ Finset.range J, h / 2 ^ j * √S ≤ 2 * h * √S := by
      have e : ∑ j ∈ Finset.range J, h / 2 ^ j * √S = h * √S * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [one_div_pow]; ring
      rw [e]
      nlinarith [sum_geometric_two_le J, mul_nonneg h0.le (Real.sqrt_nonneg S)]
    have := hμp J
    have h3 := P.id_mean (hj J).1 hν hσ hσm (hj J).2.1 (hj J).2.2 hlo lZ hπ hmπ (hμi J) (hμ2s J)
    rw [← hCid] at h3
    rw [hμ0]
    calc ‖∫ x, x ∂μs 0 - ∫ x, x ∂π‖ ≤ ‖∫ x, x ∂μs 0 - ∫ x, x ∂μs J‖ + ‖∫ x, x ∂μs J - ∫ x, x ∂π‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * h * √S + √(h / 2 ^ J * m) * Cid := add_le_add (h1.trans h2) h3
  have hlim : Tendsto (fun J : ℕ => 2 * h * √S + √(h / 2 ^ J * m) * Cid) atTop (𝓝 (2 * h * √S)) := by
    have h1 : Tendsto (fun J : ℕ => h / 2 ^ J * m) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul
        (h * m)
      rw [mul_zero] at this
      refine this.congr fun J => ?_
      rw [one_div_pow]; ring
    have h2 := ((Real.continuous_sqrt.tendsto 0).comp h1).mul_const Cid
    rw [Real.sqrt_zero, zero_mul] at h2
    have h3 := (tendsto_const_nhds (x := 2 * h * √S)).add h2
    rw [add_zero] at h3
    exact h3
  exact ge_of_tendsto hlim (Eventually.of_forall htel)

end Pot

end BcoDim.Oct30.Stage
