/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.RunM
public import BcoDim.Lib.Bandit.FixedRead
public import BcoDim.Stage.BatchUla.Moments

@[expose] public section

/-!
# The final stage of Lemma 4.6 of the paper

From the last iterate `c = x_K`, a stochastic descent on the ball
`B(c, ρ)` (`ρ = 60 D`, as in Section "The accelerated learner" of version 1.2 of the paper) for `F_c(z) = f̂(z) + (λ/2)‖z - c‖²` (`λ = 1/(100 γ)`), with the
antithetic pairs. Pair `t` draws `W ∼ N(0, I)`, plays `z + sW` and `z - sW`, and with the two observations `H₀`, `H₁`
forms `ĝ = (κ/2)(H₀ - H₁) W`. The damping is taken by its exact proximal step, `y = c + (z - η ĝ - c)/(1 + η λ)`,
then the radial projection on the ball (`ballProj`): `z' = Π(y)`. The state `(c, z, m, j)` carries the mean `m` of the
`j` points `z` played; the output after `T` pairs is `m` (`finalM`).

* `prox_step`: for `w ∈ B(c, ρ)`, on every path,
  `‖z' - w‖²/(2η) + (λ/2)‖z' - c‖² ≤ ‖z - w‖²/(2η) + (λ/2)‖w - c‖² - ⟪ĝ, z - w⟫ + (η/2)‖ĝ‖²`
  (the proximal step is exact on the damping, and the projection moves towards every point of the ball).
* in mean over a pair, with `ĝ = pairEst + (κ/2)(ζ₀ - ζ₁) W` (`est_hist`), Stein's identity
  (`integral_pairEst`), the second moment `(17/2) n L²` about the mean (`integral_norm_sub_pairEst_le`, the bound
  behind Lemma 4.3 of the paper), `‖∇f̂‖ ≤ L`, the noise part `κ² n/2` and the first-order convexity of `f̂`:
  `F_c(z) - ψ⋆ + E A(z') ≤ A(z) + F_c(w) - ψ⋆ + ηV/2`, with `A(x) = ‖x - w‖²/(2η) + (λ/2)‖x - c‖²` and
  `V = (17 n/2 + 1) L² + κ² n/2` (`finV`).
* the expected bill of a pair is `2(f̂(z) - ψ⋆)`.
* the value bound `E F_c(m_T) - ψ⋆ ≤ F_c(w) - ψ⋆ + ‖c - w‖²/(2ηT) + ηV/2`, by the convexity of `F_c` along the means;
  the expected bill of the stage is at most `‖c - w‖²/η + T (2(F_c(w) - ψ⋆) + ηV)`.

Under the class N3 the two moments of the antithetic noise give an inequality (`integral_noiseOf_quad_le`, for a
nonnegative quadratic coefficient), the Gaussian equality being `integral_noise_quad`.

The note's step is a gradient step on `F_c`; the step here is proximal on the damping, so that no bound on the
gradient `(z - c)/(100γ)` of the damping enters `V` (it would ask a lower bound on the scale `R`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Count

open BcoDim BcoDim.Stage

/-! ### The ball and one proximal step -/

section Ball

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial projection on the closed ball `B(c, ρ)`. -/
noncomputable def ballProj (c : E) (ρ : ℝ) (y : E) : E := c + (max 1 (‖y - c‖ / ρ))⁻¹ • (y - c)

lemma ballProj_sub (c : E) (ρ : ℝ) (y : E) :
    ballProj c ρ y - c = (max 1 (‖y - c‖ / ρ))⁻¹ • (y - c) := by
  rw [ballProj, add_sub_cancel_left]

lemma norm_ballProj_sub_le (c : E) (ρ : ℝ) (y : E) : ‖ballProj c ρ y - c‖ ≤ ‖y - c‖ := by
  rw [ballProj_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (zero_le_one.trans (le_max_left _ _)))]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (le_max_left _ _))

/-- The projection does not move away from a point of the ball. -/
lemma ballProj_dist_sq_le {ρ : ℝ} (hρ : 0 < ρ) {c w : E} (hw : ‖w - c‖ ≤ ρ) (y : E) :
    ‖ballProj c ρ y - w‖ ^ 2 ≤ ‖y - w‖ ^ 2 := by
  have e1 : ballProj c ρ y - w = (max 1 (‖y - c‖ / ρ))⁻¹ • (y - c) - (w - c) := by
    rw [← ballProj_sub]; abel
  have e2 : y - w = (y - c) - (w - c) := by abel
  rw [e1, e2]
  have hxu : ⟪y - c, w - c⟫ ≤ ‖y - c‖ * ρ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  rcases le_total (‖y - c‖ / ρ) 1 with h | h
  · rw [max_eq_left h, inv_one, one_smul]
  · have hx0 : 0 < ‖y - c‖ := hρ.trans_le ((one_le_div hρ).1 h)
    have htx : (max 1 (‖y - c‖ / ρ))⁻¹ * ‖y - c‖ = ρ := by
      rw [max_eq_right h, inv_div, div_mul_cancel₀ _ hx0.ne']
    have ht0 : 0 ≤ (max 1 (‖y - c‖ / ρ))⁻¹ := inv_nonneg.2 (zero_le_one.trans (le_max_left _ _))
    have ht1 : (max 1 (‖y - c‖ / ρ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
    generalize (max 1 (‖y - c‖ / ρ))⁻¹ = t at htx ht0 ht1 ⊢
    rw [norm_sub_sq_real (t • (y - c)) (w - c), norm_sub_sq_real (y - c) (w - c), norm_smul,
      real_inner_smul_left, Real.norm_of_nonneg ht0]
    have h3 : (1 - t) * ⟪y - c, w - c⟫ ≤ (1 - t) * (t * ‖y - c‖ ^ 2) := by
      have : ‖y - c‖ * ρ = t * ‖y - c‖ ^ 2 := by rw [← htx]; ring
      exact mul_le_mul_of_nonneg_left (hxu.trans this.le) (by linarith)
    nlinarith [mul_nonneg (sq_nonneg (1 - t)) (sq_nonneg ‖y - c‖)]

lemma continuous_ballProj (ρ : ℝ) : Continuous fun p : E × E => ballProj p.1 ρ p.2 := by
  unfold ballProj
  have hm : Continuous fun p : E × E => max 1 (‖p.2 - p.1‖ / ρ) :=
    continuous_const.max ((continuous_snd.sub continuous_fst).norm.div_const _)
  exact continuous_fst.add ((hm.inv₀ fun p => (zero_lt_one.trans_le (le_max_left _ _)).ne').smul
    (continuous_snd.sub continuous_fst))

/-- The identity behind the proximal step: with `η g = a - (1 + μ) e`,
`‖a - b‖² + μ‖b‖² - 2⟪ηg, a - b⟫ + ‖ηg‖² - (‖e - b‖² + μ‖e‖²) = μ‖e - b‖² + μ²‖e‖²`. -/
lemma prox_core {a b e g : E} {η μ : ℝ} (hμ : 0 ≤ μ) (hg : η • g = a - (1 + μ) • e) :
    ‖e - b‖ ^ 2 + μ * ‖e‖ ^ 2 ≤ ‖a - b‖ ^ 2 + μ * ‖b‖ ^ 2 - 2 * η * ⟪g, a - b⟫ + η ^ 2 * ‖g‖ ^ 2 := by
  have h1 : 2 * η * ⟪g, a - b⟫ = 2 * ⟪η • g, a - b⟫ := by rw [real_inner_smul_left]; ring
  have h2 : η ^ 2 * ‖g‖ ^ 2 = ‖η • g‖ ^ 2 := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [h1, h2, hg]
  have key : ‖a - b‖ ^ 2 + μ * ‖b‖ ^ 2 - 2 * ⟪a - (1 + μ) • e, a - b⟫ + ‖a - (1 + μ) • e‖ ^ 2 -
      (‖e - b‖ ^ 2 + μ * ‖e‖ ^ 2) = μ * ‖e - b‖ ^ 2 + μ ^ 2 * ‖e‖ ^ 2 := by
    rw [norm_sub_sq_real a b, norm_sub_sq_real a ((1 + μ) • e), norm_sub_sq_real e b, norm_smul,
      inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm a e, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  nlinarith [mul_nonneg hμ (sq_nonneg ‖e - b‖), mul_nonneg (sq_nonneg μ) (sq_nonneg ‖e‖)]

/-- One step on every path: `y = c + (z - ηg - c)/(1 + ηλ)`, `z' = Π(y)`; for `w ∈ B(c, ρ)`,
`‖z' - w‖²/(2η) + (λ/2)‖z' - c‖² ≤ ‖z - w‖²/(2η) + (λ/2)‖w - c‖² - ⟪g, z - w⟫ + (η/2)‖g‖²`. -/
lemma prox_step {η lam ρ : ℝ} (hη : 0 < η) (hlam : 0 ≤ lam) (hρ : 0 < ρ) {c w : E} (hw : ‖w - c‖ ≤ ρ)
    (z g : E) :
    ‖ballProj c ρ (c + (1 + η * lam)⁻¹ • (z - η • g - c)) - w‖ ^ 2 / (2 * η) +
        lam / 2 * ‖ballProj c ρ (c + (1 + η * lam)⁻¹ • (z - η • g - c)) - c‖ ^ 2 ≤
      ‖z - w‖ ^ 2 / (2 * η) + lam / 2 * ‖w - c‖ ^ 2 - ⟪g, z - w⟫ + η / 2 * ‖g‖ ^ 2 := by
  set y := c + (1 + η * lam)⁻¹ • (z - η • g - c) with hy
  have hμ : 0 ≤ η * lam := mul_nonneg hη.le hlam
  have hne : (1 + η * lam) ≠ 0 := by linarith
  have he : y - c = (1 + η * lam)⁻¹ • (z - η • g - c) := by rw [hy, add_sub_cancel_left]
  have hg : η • g = (z - c) - (1 + η * lam) • (y - c) := by
    rw [he, smul_smul, mul_inv_cancel₀ hne, one_smul]; abel
  have core := prox_core (b := w - c) hμ hg
  have e1 : y - c - (w - c) = y - w := by abel
  have e2 : z - c - (w - c) = z - w := by abel
  rw [e1, e2] at core
  have p1 := ballProj_dist_sq_le hρ hw y
  have p2 : ‖ballProj c ρ y - c‖ ^ 2 ≤ ‖y - c‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_ballProj_sub_le c ρ y) 2
  have hsum : ‖ballProj c ρ y - w‖ ^ 2 + η * lam * ‖ballProj c ρ y - c‖ ^ 2 ≤
      ‖z - w‖ ^ 2 + η * lam * ‖w - c‖ ^ 2 - 2 * η * ⟪g, z - w⟫ + η ^ 2 * ‖g‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left p2 hμ]
  have h2η : 0 < 2 * η := by positivity
  have hX : ‖ballProj c ρ y - w‖ ^ 2 / (2 * η) + lam / 2 * ‖ballProj c ρ y - c‖ ^ 2 =
      (‖ballProj c ρ y - w‖ ^ 2 + η * lam * ‖ballProj c ρ y - c‖ ^ 2) / (2 * η) := by
    field_simp
  have hY : ‖z - w‖ ^ 2 / (2 * η) + lam / 2 * ‖w - c‖ ^ 2 - ⟪g, z - w⟫ + η / 2 * ‖g‖ ^ 2 =
      (‖z - w‖ ^ 2 + η * lam * ‖w - c‖ ^ 2 - 2 * η * ⟪g, z - w⟫ + η ^ 2 * ‖g‖ ^ 2) / (2 * η) := by
    field_simp
  rw [hX, hY]
  exact div_le_div_of_nonneg_right hsum h2η.le

/-- Convexity of `‖· - c‖²`. -/
lemma norm_sq_combo_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x y c : E) :
    ‖a • x + b • y - c‖ ^ 2 ≤ a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 := by
  have e : a • x + b • y - c = a • (x - c) + b • (y - c) := by
    have : c = (a + b) • c := by rw [hab, one_smul]
    conv_lhs => rw [this]
    rw [add_smul, smul_sub, smul_sub]; abel
  obtain rfl : b = 1 - a := by linarith
  have hq := norm_sub_sq_real (x - c) (y - c)
  have hp := mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖(x - c) - (y - c)‖)
  rw [hq] at hp
  rw [e, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  nlinarith [hp]

end Ball

/-! ### Two moments of the antithetic noise -/

lemma integrable_noise_quad (α β γ : ℝ) :
    Integrable (fun z : ℕ → ℝ => α + β * (z 0 - z 1) + γ * (z 0 - z 1) ^ 2) noise := by
  have h1 := integrable_noise_pair 0
  have h2 := integrable_noise_pair_mul 0 0
  simp only [mul_zero, zero_add] at h1 h2
  simp_rw [sq]
  exact ((integrable_const α).add (h1.const_mul β)).add (h2.const_mul γ)

lemma integral_noise_quad (α β γ : ℝ) :
    ∫ z : ℕ → ℝ, (α + β * (z 0 - z 1) + γ * (z 0 - z 1) ^ 2) ∂noise = α + 2 * γ := by
  have h1 := integrable_noise_pair 0
  have h2 := integrable_noise_pair_mul 0 0
  have i1 := integral_noise_pair 0
  have i2 := integral_noise_pair_mul 0 0
  simp only [mul_zero, zero_add] at h1 h2 i1 i2
  rw [ite_eq_left trivial] at i2
  simp_rw [sq]
  have hA : Integrable (fun z : ℕ → ℝ => α + β * (z 0 - z 1)) noise := (integrable_const α).add (h1.const_mul β)
  rw [integral_add hA (h2.const_mul γ),
    integral_add (integrable_const α) (h1.const_mul β), integral_const, integral_const_mul, integral_const_mul, i1,
    i2, probReal_univ, one_smul]
  ring

lemma integrable_noiseOf_quad {N : NoiseSeq} (hN : N ∈ noiseN3) (α β γ : ℝ) :
    Integrable (fun z : ℕ → ℝ => α + β * (z 0 - z 1) + γ * (z 0 - z 1) ^ 2) (noiseOf N) := by
  have h1 : MemLp (fun z : ℕ → ℝ => z 0 - z 1) 2 (noiseOf N) :=
    (memLp_noiseOf_coord hN 0 ENNReal.ofNat_ne_top).sub (memLp_noiseOf_coord hN 1 ENNReal.ofNat_ne_top)
  exact ((integrable_const α).add ((h1.integrable one_le_two).const_mul β)).add (h1.integrable_sq.const_mul γ)

/-- `integral_noise_quad` under the class N3: the two coordinates are centred, independent and of variance at most
`1`, so the mean is at most `α + 2γ` when `γ ≥ 0`. -/
lemma integral_noiseOf_quad_le {N : NoiseSeq} (hN : N ∈ noiseN3) (α β : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∫ z : ℕ → ℝ, (α + β * (z 0 - z 1) + γ * (z 0 - z 1) ^ 2) ∂noiseOf N ≤ α + 2 * γ := by
  have h1 : MemLp (fun z : ℕ → ℝ => z 0 - z 1) 2 (noiseOf N) :=
    (memLp_noiseOf_coord hN 0 ENNReal.ofNat_ne_top).sub (memLp_noiseOf_coord hN 1 ENNReal.ofNat_ne_top)
  have hi1 : Integrable (fun z : ℕ → ℝ => z 0 - z 1) (noiseOf N) := h1.integrable one_le_two
  have hi2 : Integrable (fun z : ℕ → ℝ => (z 0 - z 1) ^ 2) (noiseOf N) := h1.integrable_sq
  have e1 : ∫ z : ℕ → ℝ, (z 0 - z 1) ∂noiseOf N = 0 := by
    rw [integral_sub (integrable_noiseOf_coord hN 0) (integrable_noiseOf_coord hN 1), integral_noiseOf_coord hN,
      integral_noiseOf_coord hN, sub_zero]
  have e2 := integral_noiseOf_pair_sq_le hN (show (0 : ℕ) ≠ 1 by norm_num)
  have hA : Integrable (fun z : ℕ → ℝ => α + β * (z 0 - z 1)) (noiseOf N) := (integrable_const α).add (hi1.const_mul β)
  rw [integral_add hA (hi2.const_mul γ),
    integral_add (integrable_const α) (hi1.const_mul β), integral_const, integral_const_mul, integral_const_mul, e1,
    probReal_univ, one_smul, mul_zero, add_zero]
  nlinarith [mul_le_mul_of_nonneg_left e2 hγ]

/-! ### The final stage as a machine -/

/-- A state of the final stage: the centre `c`, the point `z`, the mean `m` of the points played, their number. -/
abbrev FinSt (E : Type) := E × E × E × ℕ

/-- The parameters of the final stage: the step `η`, the curvature `λ` of the damping, the radius `ρ`, the pairs. -/
structure FinPar where
  η : ℝ
  lam : ℝ
  ρ : ℝ
  T : ℕ

section Machine

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

namespace FinPar

variable (F : FinPar) (P : OctParams)

/-- The point read in round `t` of a pair: `z + sW`, then `z - sW`. -/
noncomputable def pt (t : ℕ) (q : FinSt E × E) : E := if t = 0 then q.1.2.1 + P.s • q.2 else q.1.2.1 - P.s • q.2

/-- The estimate of a pair, `(κ/2)(H₀ - H₁) W`. -/
noncomputable def est (q : FinSt E × E) (H : ℕ → ℝ) : E := (P.κ / 2 * (H 0 - H 1)) • q.2

/-- The step: `y = c + (z - ηg - c)/(1 + ηλ)`, projected on `B(c, ρ)`. -/
noncomputable def next (c z g : E) : E := ballProj c F.ρ (c + (1 + F.η * F.lam)⁻¹ • (z - F.η • g - c))

/-- The state after a pair: the new point, the mean with `z` added, the count. -/
noncomputable def upd (q : FinSt E × E) (H : ℕ → ℝ) : FinSt E :=
  (q.1.1, F.next q.1.1 q.1.2.1 (est P q H),
    ((q.1.2.2.2 : ℝ) / (q.1.2.2.2 + 1)) • q.1.2.2.1 + (1 / ((q.1.2.2.2 : ℝ) + 1)) • q.1.2.1, q.1.2.2.2 + 1)

lemma measurable_pt (t : ℕ) : Measurable (pt (E := E) P t) := by
  unfold pt
  by_cases ht : t = 0
  · simp only [ht, ↓reduceIte]; fun_prop
  · simp only [ht, ↓reduceIte]; fun_prop

lemma measurable_upd : Measurable fun p : (FinSt E × E) × (ℕ → ℝ) => F.upd P p.1 p.2 := by
  have hc : Measurable fun p : (FinSt E × E) × (ℕ → ℝ) => p.1.1.1 := by fun_prop
  have hz : Measurable fun p : (FinSt E × E) × (ℕ → ℝ) => p.1.1.2.1 := by fun_prop
  have hm : Measurable fun p : (FinSt E × E) × (ℕ → ℝ) => p.1.1.2.2.1 := by fun_prop
  have hj : Measurable fun p : (FinSt E × E) × (ℕ → ℝ) => p.1.1.2.2.2 := by fun_prop
  have hjr : Measurable fun p : (FinSt E × E) × (ℕ → ℝ) => (p.1.1.2.2.2 : ℝ) := measurable_from_nat.comp hj
  have hg : Measurable fun p : (FinSt E × E) × (ℕ → ℝ) => est P p.1 p.2 := by
    unfold est
    have h0 : Measurable fun p : (FinSt E × E) × (ℕ → ℝ) => p.2 0 := (measurable_pi_apply 0).comp measurable_snd
    have h1 : Measurable fun p : (FinSt E × E) × (ℕ → ℝ) => p.2 1 := (measurable_pi_apply 1).comp measurable_snd
    exact (measurable_const.mul (h0.sub h1)).smul (measurable_snd.comp measurable_fst)
  have hn : Measurable fun p : (FinSt E × E) × (ℕ → ℝ) => F.next p.1.1.1 p.1.1.2.1 (est P p.1 p.2) := by
    unfold next
    exact (continuous_ballProj F.ρ).measurable.comp
      (hc.prodMk (hc.add ((((hz.sub (hg.const_smul F.η)).sub hc)).const_smul _)))
  unfold upd
  exact hc.prodMk (hn.prodMk ((((hjr.div (hjr.add_const 1)).smul hm).add
    ((measurable_const.div (hjr.add_const 1)).smul hz)).prodMk (hj.add_const 1)))

end FinPar

/-- One pair of the final stage. -/
noncomputable def pairM (F : FinPar) (P : OctParams) : Machine E (FinSt E) (FinSt E) :=
  fixedRead (stdGaussian E) 2 (pt := fun t => FinPar.pt P t) (fun t => FinPar.measurable_pt P t)
    (F.measurable_upd P)

/-- The start of the final stage at `c`. -/
def finInit (c : E) : FinSt E := (c, c, c, 0)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma measurable_finInit : Measurable (finInit (E := E)) :=
  measurable_id.prodMk (measurable_id.prodMk (measurable_id.prodMk measurable_const))

/-- The output of the final stage: the mean of the points played. -/
def finOut (q : FinSt E) : E := q.2.2.1

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma measurable_finOut : Measurable (finOut (E := E)) := measurable_fst.comp (measurable_snd.comp measurable_snd)

attribute [local instance] inhabE

/-- The final stage: `T` pairs from `(c, c, c, 0)`, then the mean of the points played. -/
noncomputable def finalM (F : FinPar) (P : OctParams) : Machine E E E :=
  Machine.andThen ((iterM (pairM F P) F.T).comap finInit measurable_finInit)
    (Machine.pure finOut measurable_finOut)

end Machine

end BcoDim.Count
