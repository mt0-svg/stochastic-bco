/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Vendor.AdversarialBco.Poly.GaussConcProof
public import BcoDim.Anchor.Learner.Gauss
public import BcoDim.Anchor.Spec.P1

@[expose] public section

/-!
# The read of one round: concentration and moments

The tedious part of the bias lemma of Lattimore and György (arXiv 2302.05371) and the moments the ψ₁ bounds of the reads
need. Under the law `ν = N(0, I) ⊗ ν₀` of `(W, Z)`, with `ν₀` a law of the noise class N3, the observation
`Y = f(W) + σ Z` of an `L`-Lipschitz `f` is sub-Gaussian about `E f(W)` with proxy `L² + σ²` (`subG_readN`, from the
sharp Gaussian concentration of `BcoDim.Vendor.AdversarialBco.Poly.GConc` and `E e^{λZ} ≤ e^{λ²/2}`); the forms without `N` are
the instances at `ν₀ = N(0, 1)`. A sub-Gaussian variable with proxy `c` has two-sided tails `2 exp(-r²/(2c))`
(`subG_abs_tail`) and `E X⁴ ≤ 48 e^{c/2}` (`subG_fourth_le`); `E‖W‖ ≤ d^{1/2}` and
`P(‖W‖ ≥ r) ≤ exp(-(r - d^{1/2})²/2)` (`gam_norm_tail`); `E⟪W, u⟫⁴ = 3‖u‖⁴` (`integral_inner_pow_four_gam`). The
truncation step, by Cauchy and Schwarz twice in the form of two weighted AM-GM inequalities: if `|G| ≤ 1_B |D|` and
`P(B) E D⁴ ≤ K⁴`, then `|E[G u]| ≤ K (E u²)^{1/2}` (`abs_integral_tail_le`).
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace NNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Anchor

/-! ## Sub-Gaussian variables -/

section SubG

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}

theorem subG_abs_tail (h : HasSubgaussianMGF X c μ) {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | r ≤ |X ω|} ≤ 2 * exp (-r ^ 2 / (2 * c)) := by
  have h1 := h.measure_ge_le hr
  have h2 := h.neg.measure_ge_le hr
  have hsub : {ω | r ≤ |X ω|} ⊆ {ω | r ≤ X ω} ∪ {ω | r ≤ (-X) ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.neg_apply] at hω ⊢
    rcases abs_choice (X ω) with he | he <;> rw [he] at hω
    · exact Or.inl hω
    · exact Or.inr hω
  calc _ ≤ μ.real ({ω | r ≤ X ω} ∪ {ω | r ≤ (-X) ω}) := measureReal_mono hsub
    _ ≤ μ.real {ω | r ≤ X ω} + μ.real {ω | r ≤ (-X) ω} := measureReal_union_le _ _
    _ ≤ _ := by linarith

theorem fourth_le_exp (x : ℝ) : x ^ 4 ≤ 24 * (exp x + exp (-x)) := by
  have h1 := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) 4
  have h3 : |x| ^ 4 = x ^ 4 := Even.pow_abs ⟨2, rfl⟩ x
  have h2 : exp |x| ≤ exp x + exp (-x) := by
    rcases abs_choice x with h | h <;> rw [h] <;> linarith [exp_pos x, exp_pos (-x)]
  rw [h3] at h1
  norm_num [Nat.factorial] at h1
  linarith

omit [IsProbabilityMeasure μ] in
theorem subG_fourth_le (h : HasSubgaussianMGF X c μ) :
    Integrable (fun ω => X ω ^ 4) μ ∧ ∫ ω, X ω ^ 4 ∂μ ≤ 48 * exp (c / 2) := by
  have hi1 : Integrable (fun ω => exp (1 * X ω)) μ := h.integrable_exp_mul 1
  have hi2 : Integrable (fun ω => exp (1 * (-X) ω)) μ := h.neg.integrable_exp_mul 1
  have hi : Integrable (fun ω => 24 * (exp (1 * X ω) + exp (1 * (-X) ω))) μ := (hi1.add hi2).const_mul 24
  have hb : ∀ ω, X ω ^ 4 ≤ 24 * (exp (1 * X ω) + exp (1 * (-X) ω)) := fun ω => by
    simp only [one_mul, Pi.neg_apply]
    exact fourth_le_exp (X ω)
  have hint : Integrable (fun ω => X ω ^ 4) μ := by
    refine hi.mono' (h.aemeasurable.pow_const 4).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hb ω
  refine ⟨hint, ?_⟩
  have m1 : ∫ ω, exp (1 * X ω) ∂μ ≤ exp (c * 1 ^ 2 / 2) := h.mgf_le 1
  have m2 : ∫ ω, exp (1 * (-X) ω) ∂μ ≤ exp (c * 1 ^ 2 / 2) := h.neg.mgf_le 1
  calc ∫ ω, X ω ^ 4 ∂μ ≤ ∫ ω, 24 * (exp (1 * X ω) + exp (1 * (-X) ω)) ∂μ :=
        integral_mono hint hi hb
    _ = 24 * (∫ ω, exp (1 * X ω) ∂μ + ∫ ω, exp (1 * (-X) ω) ∂μ) := by
        rw [integral_const_mul, integral_add hi1 hi2]
    _ ≤ 24 * (exp (c * 1 ^ 2 / 2) + exp (c * 1 ^ 2 / 2)) := by gcongr
    _ = 48 * exp (c / 2) := by ring_nf

end SubG

variable {d : ℕ}

/-! ## The read `f(W) + σ Z` -/

/-- `Y - E f(W)` with `Y = f(W) + σ Z` is sub-Gaussian with proxy `L² + σ²` under `ν = N(0, I) ⊗ ν₀`, for a law `ν₀`
of the noise class N3. -/
theorem subG_readN {f : Euc d → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (σ : ℝ) {ν₀ : ProbabilityMeasure ℝ}
    (hν : ν₀ ∈ subG1Laws) :
    HasSubgaussianMGF (fun q : Euc d × ℝ => f q.1 + σ * q.2 - ∫ w, f w ∂(gam d))
      (L ^ 2 + (σ ^ 2).toNNReal) (Width.nuN d ν₀) := by
  have hX := BcoDim.Vendor.AdversarialBco.Poly.GConc.hasSubgaussianMGF_sub_integral_of_lipschitz_sharp (k := d) hf
  have hZ : HasSubgaussianMGF id 1 (ν₀ : Measure ℝ) := hν
  set m := ∫ w, f w ∂(gam d) with hm
  have hexp : ∀ t : ℝ, (fun q : Euc d × ℝ => exp (t * (f q.1 + σ * q.2 - m))) =
      fun q => exp (t * (f q.1 - m)) * exp ((t * σ) * q.2) := by
    intro t
    funext q
    rw [← exp_add]
    ring_nf
  refine ⟨fun t => ?_, fun t => ?_⟩
  · rw [hexp t]
    exact (hX.integrable_exp_mul t).mul_prod (hZ.integrable_exp_mul (t * σ))
  · have h1 : ∫ w, exp (t * (f w - m)) ∂(gam d) ≤ exp (↑(L ^ 2) * t ^ 2 / 2) := hX.mgf_le t
    have h2 : ∫ z, exp ((t * σ) * z) ∂(ν₀ : Measure ℝ) ≤ exp (σ ^ 2 * t ^ 2 / 2) := by
      have := hZ.mgf_le (t * σ)
      rw [mgf] at this
      simp only [id_eq, NNReal.coe_one, one_mul] at this
      refine this.trans_eq ?_
      congr 1
      ring
    rw [mgf, hexp t, Width.nuN]
    refine (integral_prod_mul (L := ℝ) (fun w : Euc d => exp (t * (f w - m))) (fun z : ℝ => exp ((t * σ) * z))).trans_le ?_
    calc (∫ w, exp (t * (f w - m)) ∂(gam d)) * ∫ z, exp ((t * σ) * z) ∂(ν₀ : Measure ℝ)
        ≤ exp (↑(L ^ 2) * t ^ 2 / 2) * exp (σ ^ 2 * t ^ 2 / 2) :=
          mul_le_mul h1 h2 (integral_nonneg fun _ => (exp_pos _).le) (exp_pos _).le
      _ = _ := by
          rw [← exp_add]
          congr 1
          push_cast
          rw [Real.coe_toNNReal _ (sq_nonneg σ)]
          ring

/-! ## The norm of the exploration vector -/

theorem integral_norm_le_sqrt : ∫ w, ‖w‖ ∂(gam d) ≤ √(d : ℝ) := by
  have hi1 : Integrable (fun w : Euc d => ‖w‖) (gam d) := by
    simpa using integrable_norm_pow_gam (d := d) 1
  have hi2 := integrable_norm_pow_gam (d := d) 2
  set m := ∫ w, ‖w‖ ∂(gam d) with hm
  have h0 : 0 ≤ ∫ w, (‖w‖ - m) ^ 2 ∂(gam d) := integral_nonneg fun w => sq_nonneg _
  have hexp : ∫ w, (‖w‖ - m) ^ 2 ∂(gam d) = d - m ^ 2 := by
    have : (fun w : Euc d => (‖w‖ - m) ^ 2) = fun w => ‖w‖ ^ 2 - 2 * m * ‖w‖ + m ^ 2 := by
      funext w; ring
    have I1 : Integrable (fun w : Euc d => ‖w‖ ^ 2 - 2 * m * ‖w‖) (gam d) := hi2.sub (hi1.const_mul _)
    have I2 : Integrable (fun w : Euc d => 2 * m * ‖w‖) (gam d) := hi1.const_mul _
    rw [this, integral_add I1 (integrable_const _), integral_sub hi2 I2,
      integral_const_mul, integral_norm_sq_gam, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    rw [← hm]
    ring
  have hm0 : 0 ≤ m := integral_nonneg fun w => norm_nonneg w
  rw [← Real.sqrt_sq hm0]
  exact Real.sqrt_le_sqrt (by linarith)

theorem gam_norm_tail {r : ℝ} (hr : √(d : ℝ) ≤ r) :
    (gam d).real {w | r ≤ ‖w‖} ≤ exp (-(r - √(d : ℝ)) ^ 2 / 2) := by
  set m := ∫ w, ‖w‖ ∂(gam d) with hm
  have hmd := integral_norm_le_sqrt (d := d)
  have h := BcoDim.Vendor.AdversarialBco.Poly.GConc.tail_stdGaussian_of_lipschitz_sharp (k := d) (F := fun w => ‖w‖)
    (L := 1) lipschitzWith_one_norm (r := r - m) (by linarith)
  have hset : {w : Euc d | r ≤ ‖w‖} = {x | (∫ y, ‖y‖ ∂stdGaussian (EuclideanSpace ℝ (Fin d))) + (r - m) ≤ ‖x‖} := by
    ext w
    simp only [Set.mem_ofPred_eq]
    rw [show (∫ y, ‖y‖ ∂stdGaussian (EuclideanSpace ℝ (Fin d))) = m from rfl]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine h.trans ?_
  rw [NNReal.coe_one, one_pow, div_one]
  apply exp_le_exp.mpr
  have h1 : 0 ≤ r - √(d : ℝ) := by linarith
  have h2 : (r - √(d : ℝ)) ^ 2 ≤ (r - m) ^ 2 := pow_le_pow_left₀ h1 (by linarith) 2
  linarith

/-! ## The fourth moment of a direction -/

theorem integral_inner_pow_four_gam (u : Euc d) : ∫ w, ⟪w, u⟫ ^ 4 ∂(gam d) = 3 * ‖u‖ ^ 4 := by
  set Lu : StrongDual ℝ (Euc d) := innerSL ℝ u
  have hmap : (gam d).map Lu = gaussianReal 0 (‖u‖₊ ^ 2) := by
    rw [IsGaussian.map_eq_gaussianReal Lu, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
      innerSL_apply_norm]
    congr 1
    ext
    simp [Real.coe_toNNReal _ (sq_nonneg _)]
  have hmap2 : (gaussianReal 0 1).map (‖u‖ * ·) = gaussianReal 0 (‖u‖₊ ^ 2) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext; simp
  have e1 : ∫ w, ⟪w, u⟫ ^ 4 ∂(gam d) = ∫ w, (Lu w) ^ 4 ∂(gam d) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [Lu, innerSL_apply_apply, real_inner_comm w u]
  have e2 : ∫ w, (Lu w) ^ 4 ∂(gam d) = ∫ x, x ^ 4 ∂((gam d).map Lu) :=
    (integral_map Lu.continuous.aemeasurable (continuous_pow 4).aestronglyMeasurable).symm
  have e3 : ∫ x, x ^ 4 ∂((gaussianReal 0 1).map (‖u‖ * ·)) = ∫ y, (‖u‖ * y) ^ 4 ∂(gaussianReal 0 1) :=
    integral_map (by fun_prop) (continuous_pow 4).aestronglyMeasurable
  have e4 : ∫ y, (‖u‖ * y) ^ 4 ∂(gaussianReal 0 1) = ‖u‖ ^ 4 * 3 := by
    have hm := BcoDim.Vendor.AdversarialBco.Poly.gauss_moment_even 2
    norm_num [Nat.doubleFactorial] at hm
    rw [← hm, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    ring
  rw [e1, e2, hmap, ← hmap2, e3, e4]
  ring

/-! ## The truncation step -/

section Tail

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Cauchy and Schwarz twice, as two weighted AM-GM inequalities: if `|G| ≤ 1_B |D|` and `P(B) E D⁴ ≤ K⁴`, then
`|E[G u]| ≤ K b` whenever `E u² ≤ b²`. -/
theorem abs_integral_tail_le {G D u : Ω → ℝ} {B : Set Ω} (hB : MeasurableSet B)
    (hG : AEStronglyMeasurable G μ) (hD : Integrable (fun ω => D ω ^ 4) μ) (hu : Integrable (fun ω => u ω ^ 2) μ)
    (hGD : ∀ ω, |G ω| ≤ B.indicator 1 ω * |D ω|) {K b : ℝ} (hK : 0 < K) (hb : 0 ≤ b)
    (hKB : μ.real B * ∫ ω, D ω ^ 4 ∂μ ≤ K ^ 4) (hub : ∫ ω, u ω ^ 2 ∂μ ≤ b ^ 2) :
    |∫ ω, G ω * u ω ∂μ| ≤ K * b := by
  have hD0 : 0 ≤ ∫ ω, D ω ^ 4 ∂μ := integral_nonneg fun ω => by positivity
  have hI : Integrable (B.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hB
  have hIint : ∫ ω, B.indicator (1 : Ω → ℝ) ω ∂μ = μ.real B := integral_indicator_one hB
  -- `G² ≤ 1_B D² ≤ (β 1_B + D⁴/β)/2` with `β = K²/P(B)`, so `E G² ≤ K²`
  have hG2 : ∀ ω, G ω ^ 2 ≤ B.indicator 1 ω * D ω ^ 2 := fun ω => by
    have h1 := hGD ω
    have hi : B.indicator (1 : Ω → ℝ) ω = 0 ∨ B.indicator (1 : Ω → ℝ) ω = 1 := by
      by_cases h : ω ∈ B <;> simp [h]
    rcases hi with hi | hi <;> rw [hi] at h1 ⊢
    · have : |G ω| = 0 := le_antisymm (by simpa using h1) (abs_nonneg _)
      rw [abs_eq_zero] at this
      simp [this]
    · rw [one_mul] at h1 ⊢
      have := mul_le_mul h1 h1 (abs_nonneg _) (abs_nonneg _)
      rw [← sq, ← sq, sq_abs, sq_abs] at this
      exact this
  have hGint : Integrable (fun ω => G ω ^ 2) μ := by
    refine ((hI.add hD).const_mul 1).mono' (hG.pow 2) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), one_mul]
    refine (hG2 ω).trans ?_
    have hi : B.indicator (1 : Ω → ℝ) ω = 0 ∨ B.indicator (1 : Ω → ℝ) ω = 1 := by
      by_cases h : ω ∈ B <;> simp [h]
    simp only [Pi.add_apply]
    rcases hi with hi | hi <;> rw [hi]
    · simp; positivity
    · nlinarith [sq_nonneg (D ω ^ 2 - 1)]
  have hEG2 : ∫ ω, G ω ^ 2 ∂μ ≤ K ^ 2 := by
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := B)) with hP | hP
    · -- `P(B) = 0`: then `G = 0` almost everywhere
      have hB0 : μ B = 0 := by
        rw [measureReal_def] at hP
        exact (ENNReal.toReal_eq_zero_iff _).mp hP.symm |>.resolve_right (measure_ne_top μ B)
      have hae : ∀ᵐ ω ∂μ, G ω ^ 2 = 0 := by
        have : ∀ᵐ ω ∂μ, ω ∉ B := measure_eq_zero_iff_ae_notMem.mp hB0
        filter_upwards [this] with ω hω
        have := hG2 ω
        rw [Set.indicator_of_notMem hω, zero_mul] at this
        exact le_antisymm this (sq_nonneg _)
      rw [integral_congr_ae hae, integral_zero]
      positivity
    · set β := K ^ 2 / μ.real B with hβ
      have hβ0 : 0 < β := div_pos (by positivity) hP
      have hpt : ∀ ω, G ω ^ 2 ≤ (β * B.indicator 1 ω + D ω ^ 4 / β) / 2 := fun ω => by
        refine (hG2 ω).trans ?_
        have hi : B.indicator (1 : Ω → ℝ) ω = 0 ∨ B.indicator (1 : Ω → ℝ) ω = 1 := by
          by_cases h : ω ∈ B <;> simp [h]
        rcases hi with hi | hi <;> rw [hi]
        · simp; positivity
        · rw [one_mul, mul_one]
          have : (β - D ω ^ 2) ^ 2 / β ≥ 0 := by positivity
          have e : (β + D ω ^ 4 / β) / 2 - D ω ^ 2 = (β - D ω ^ 2) ^ 2 / β / 2 := by
            field_simp; ring
          linarith
      have hR : Integrable (fun ω => (β * B.indicator 1 ω + D ω ^ 4 / β) / 2) μ :=
        ((hI.const_mul β).add (hD.div_const β)).div_const 2
      calc ∫ ω, G ω ^ 2 ∂μ ≤ ∫ ω, (β * B.indicator 1 ω + D ω ^ 4 / β) / 2 ∂μ := integral_mono hGint hR hpt
        _ = (β * μ.real B + (∫ ω, D ω ^ 4 ∂μ) / β) / 2 := by
            rw [integral_div, integral_add (hI.const_mul β) (hD.div_const β), integral_const_mul, integral_div,
              hIint]
        _ ≤ (K ^ 2 + K ^ 2) / 2 := by
            have e1 : β * μ.real B = K ^ 2 := by rw [hβ]; field_simp
            have e2 : (∫ ω, D ω ^ 4 ∂μ) / β ≤ K ^ 2 := by
              rw [div_le_iff₀ hβ0, hβ, mul_div_assoc', le_div_iff₀ hP]
              nlinarith
            linarith
        _ = K ^ 2 := by ring
  -- `|G u| ≤ (α G² + u²/α)/2` with `α = b/K`
  rcases eq_or_lt_of_le hb with hb0 | hb0
  · subst hb0
    have hae : ∀ᵐ ω ∂μ, u ω ^ 2 = 0 := by
      have h0 : ∫ ω, u ω ^ 2 ∂μ = 0 :=
        le_antisymm (by simpa using hub) (integral_nonneg fun ω => sq_nonneg _)
      exact (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hu).mp h0
    have : ∫ ω, G ω * u ω ∂μ = 0 := by
      rw [← integral_zero Ω ℝ]
      refine integral_congr_ae ?_
      filter_upwards [hae] with ω hω
      rw [pow_eq_zero_iff two_ne_zero] at hω
      simp [hω]
    rw [this, abs_zero, mul_zero]
  · set α := b / K with hα
    have hα0 : 0 < α := div_pos hb0 hK
    have hpt : ∀ ω, |G ω * u ω| ≤ (α * G ω ^ 2 + u ω ^ 2 / α) / 2 := fun ω => by
      rw [abs_mul]
      have : (α * |G ω| - |u ω|) ^ 2 / α ≥ 0 := by positivity
      have e : (α * G ω ^ 2 + u ω ^ 2 / α) / 2 - |G ω| * |u ω| = (α * |G ω| - |u ω|) ^ 2 / α / 2 := by
        rw [← sq_abs (G ω), ← sq_abs (u ω)]
        field_simp
        ring
      linarith
    have hR : Integrable (fun ω => (α * G ω ^ 2 + u ω ^ 2 / α) / 2) μ :=
      ((hGint.const_mul α).add (hu.div_const α)).div_const 2
    calc |∫ ω, G ω * u ω ∂μ| ≤ ∫ ω, |G ω * u ω| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (α * G ω ^ 2 + u ω ^ 2 / α) / 2 ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => abs_nonneg _) hR
            (Filter.Eventually.of_forall hpt)
      _ = (α * ∫ ω, G ω ^ 2 ∂μ + (∫ ω, u ω ^ 2 ∂μ) / α) / 2 := by
          rw [integral_div, integral_add (hGint.const_mul α) (hu.div_const α), integral_const_mul, integral_div]
      _ ≤ (α * K ^ 2 + b ^ 2 / α) / 2 := by
          gcongr
      _ = K * b := by
          rw [hα]
          field_simp
          ring

end Tail

/-! ## The cut of the truncation and the fourth moment of the difference -/

/-- `P(|Y - y₀| > D_m ∨ ‖W‖ > W_m) ≤ 2 exp(-(D_m/2)²/(2(L² + σ²))) + exp(-(W_m - d^{1/2})²/2)` when
`|E Y - y₀| ≤ D_m/2`. -/
theorem cut_probN {f : Euc d → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (σ y₀ Dm Wm : ℝ) (hDm : 0 ≤ Dm)
    (hWm : √(d : ℝ) ≤ Wm) (hy : |∫ w, f w ∂(gam d) - y₀| ≤ Dm / 2)
    {ν₀ : ProbabilityMeasure ℝ} (hν : ν₀ ∈ subG1Laws) :
    (Width.nuN d ν₀).real {q | ¬ (|f q.1 + σ * q.2 - y₀| ≤ Dm ∧ ‖q.1‖ ≤ Wm)} ≤
      2 * exp (-(Dm / 2) ^ 2 / (2 * ((L : ℝ) ^ 2 + σ ^ 2))) + exp (-(Wm - √(d : ℝ)) ^ 2 / 2) := by
  set m := ∫ w, f w ∂(gam d) with hm
  have hX := subG_readN hf σ hν
  have hsub : {q : Euc d × ℝ | ¬ (|f q.1 + σ * q.2 - y₀| ≤ Dm ∧ ‖q.1‖ ≤ Wm)} ⊆
      {q | Dm / 2 ≤ |f q.1 + σ * q.2 - m|} ∪ {q | Wm ≤ ‖q.1‖} := by
    intro q hq
    simp only [Set.mem_ofPred_eq, Set.mem_union, not_and_or, not_le] at hq ⊢
    rcases hq with h | h
    · left
      have : |f q.1 + σ * q.2 - y₀| ≤ |f q.1 + σ * q.2 - m| + |m - y₀| := by
        rw [show f q.1 + σ * q.2 - y₀ = (f q.1 + σ * q.2 - m) + (m - y₀) by ring]
        exact abs_add_le _ _
      linarith
    · exact Or.inr h.le
  have h1 := subG_abs_tail hX (r := Dm / 2) (by linarith)
  have h1' : (Width.nuN d ν₀).real {q : Euc d × ℝ | Dm / 2 ≤ |f q.1 + σ * q.2 - m|} ≤
      2 * exp (-(Dm / 2) ^ 2 / (2 * ((L : ℝ) ^ 2 + σ ^ 2))) := by
    refine h1.trans_eq ?_
    congr 4
    push_cast
    rw [Real.coe_toNNReal _ (sq_nonneg σ)]
  have h2 : (Width.nuN d ν₀).real {q : Euc d × ℝ | Wm ≤ ‖q.1‖} = (gam d).real {w | Wm ≤ ‖w‖} := by
    have : {q : Euc d × ℝ | Wm ≤ ‖q.1‖} = {w : Euc d | Wm ≤ ‖w‖} ×ˢ (Set.univ : Set ℝ) := by
      ext q
      simp
    rw [this, Width.nuN, measureReal_prod_prod, probReal_univ, mul_one]
  calc _ ≤ (Width.nuN d ν₀).real ({q : Euc d × ℝ | Dm / 2 ≤ |f q.1 + σ * q.2 - m|} ∪ {q | Wm ≤ ‖q.1‖}) :=
        measureReal_mono hsub
    _ ≤ (Width.nuN d ν₀).real {q : Euc d × ℝ | Dm / 2 ≤ |f q.1 + σ * q.2 - m|} +
          (Width.nuN d ν₀).real {q : Euc d × ℝ | Wm ≤ ‖q.1‖} := measureReal_union_le _ _
    _ ≤ _ := by
        rw [h2]
        exact add_le_add h1' (gam_norm_tail hWm)

theorem add_pow_four_le (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h2 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  have h3 : ((a + b) ^ 2) ^ 2 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  calc (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
    _ ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := h3
    _ = 4 * (a ^ 2 + b ^ 2) ^ 2 := by ring
    _ ≤ 8 * (a ^ 4 + b ^ 4) := by linarith

/-- `E(Y - y₀)⁴ ≤ 8(48 e^{(L² + σ²)/2} + (E Y - y₀)⁴)`. -/
theorem read_fourth_leN {f : Euc d → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (σ y₀ : ℝ)
    {ν₀ : ProbabilityMeasure ℝ} (hν : ν₀ ∈ subG1Laws) :
    Integrable (fun q : Euc d × ℝ => (f q.1 + σ * q.2 - y₀) ^ 4) (Width.nuN d ν₀) ∧
      ∫ q, (f q.1 + σ * q.2 - y₀) ^ 4 ∂(Width.nuN d ν₀) ≤
        8 * (48 * exp (((L : ℝ) ^ 2 + σ ^ 2) / 2) + (∫ w, f w ∂(gam d) - y₀) ^ 4) := by
  set m := ∫ w, f w ∂(gam d) with hm
  obtain ⟨hi, hle⟩ := subG_fourth_le (subG_readN hf σ hν)
  have hi' : Integrable (fun q : Euc d × ℝ => (f q.1 + σ * q.2 - m) ^ 4) (Width.nuN d ν₀) := hi
  have hc : ((L ^ 2 + (σ ^ 2).toNNReal : ℝ≥0) : ℝ) = (L : ℝ) ^ 2 + σ ^ 2 := by
    push_cast
    rw [Real.coe_toNNReal _ (sq_nonneg σ)]
  rw [hc] at hle
  have hle' : ∫ q, (f q.1 + σ * q.2 - m) ^ 4 ∂(Width.nuN d ν₀) ≤ 48 * exp (((L : ℝ) ^ 2 + σ ^ 2) / 2) := hle
  have hpt : ∀ q : Euc d × ℝ, (f q.1 + σ * q.2 - y₀) ^ 4 ≤ 8 * ((f q.1 + σ * q.2 - m) ^ 4 + (m - y₀) ^ 4) :=
    fun q => by
      have := add_pow_four_le (f q.1 + σ * q.2 - m) (m - y₀)
      rwa [show f q.1 + σ * q.2 - m + (m - y₀) = f q.1 + σ * q.2 - y₀ by ring] at this
  have hR : Integrable (fun q : Euc d × ℝ => 8 * ((f q.1 + σ * q.2 - m) ^ 4 + (m - y₀) ^ 4)) (Width.nuN d ν₀) :=
    (hi'.add (integrable_const _)).const_mul 8
  have hcont : Continuous (fun q : Euc d × ℝ => (f q.1 + σ * q.2 - y₀) ^ 4) := by
    have := hf.continuous
    fun_prop
  have hint : Integrable (fun q : Euc d × ℝ => (f q.1 + σ * q.2 - y₀) ^ 4) (Width.nuN d ν₀) := by
    refine hR.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt q
  refine ⟨hint, ?_⟩
  calc ∫ q, (f q.1 + σ * q.2 - y₀) ^ 4 ∂(Width.nuN d ν₀)
      ≤ ∫ q, 8 * ((f q.1 + σ * q.2 - m) ^ 4 + (m - y₀) ^ 4) ∂(Width.nuN d ν₀) := integral_mono hint hR hpt
    _ = 8 * (∫ q, (f q.1 + σ * q.2 - m) ^ 4 ∂(Width.nuN d ν₀) + (m - y₀) ^ 4) := by
        rw [integral_const_mul, integral_add hi' (integrable_const _), integral_const, probReal_univ, one_smul]
    _ ≤ _ := by gcongr

end BcoDim.Anchor
