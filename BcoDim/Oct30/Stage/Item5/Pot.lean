/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Stage.Item5.Smooth
public import BcoDim.Oct30.Stage.BatchUla.Ula

@[expose] public section

/-!
# Item 5 of Lemma 5.6 of the paper: the potential of a stage and its constants

The route of item 5 runs on `U(x) = f(x) + (m/2)‖x‖²` with `f` convex, `L_f`-smooth, `ℓ`-Lipschitz
with `‖∇f‖ ≤ ℓ`, and three Gaussian bounds on `f` (`Pot`): the heat bound `E f(z + σξ) - f(z) ≤ (σ²/2) Λ_f`, the Stein
bound `E⟨∇f(z + σξ), ξ⟩ ≤ σ Λθ_f` and the bias bound `‖E ∇f(z + σξ) - ∇f(z)‖ ≤ (σ²/2) K`. The stage's potential
`f = f̂(c + ·)`, `m = 1/γ`, satisfies them with `Λ_f = ℓ√n/s`, `Λθ_f = √2 ℓ√n/s`, `K = 2√(2/π) ℓ√n/s²` (`pot_smoothed`,
from Smooth.lean at the split `t = u = s/√2`).

For `U` and `g = ∇U = ∇f + m·id`, with `L = L_f + m`: first-order convexity and the descent lemma, `g` is
`L`-Lipschitz and co-coercive, the drift `T_h(x) = x - h g(x)` is a `(1 - hm)`-contraction for `hL ≤ 1`, and the
three Gaussian bounds hold with `Λ = Λ_f + mn`, `Λθ = Λθ_f + mn` and the same `K` (`Pot.heatU`, `Pot.steinU`,
`Pot.biasU`).
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace BcoDim.Oct30.Stage

open BcoDim.Oct30.Count

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The hypotheses of the route of item 5 on the smooth part `f` of the potential. -/
structure Pot (f : E → ℝ) (gf : E → E) (ℓ Lf m Λf Λθf K : ℝ) : Prop where
  first : FirstOrder f gf Lf
  Lf_pos : 0 < Lf
  m_pos : 0 < m
  hℓ : 0 ≤ ℓ
  lip : ∀ x y, |f x - f y| ≤ ℓ * ‖x - y‖
  bdd : ∀ x, ‖gf x‖ ≤ ℓ
  heat : ∀ z σ, ∫ ξ, f (z + σ • ξ) ∂stdGaussian E - f z ≤ σ ^ 2 / 2 * Λf
  stein : ∀ z σ, 0 ≤ σ → ∫ ξ, ⟪gf (z + σ • ξ), ξ⟫ ∂stdGaussian E ≤ σ * Λθf
  bias : ∀ z σ, ‖∫ ξ, gf (z + σ • ξ) ∂stdGaussian E - gf z‖ ≤ σ ^ 2 / 2 * K

/-- The potential `U = f + (m/2)‖·‖²`. -/
noncomputable def potU (f : E → ℝ) (m : ℝ) (x : E) : ℝ := f x + m / 2 * ‖x‖ ^ 2

/-- Its gradient `g = ∇f + m·id`. -/
def potG (gf : E → E) (m : ℝ) (x : E) : E := gf x + m • x

/-- The drift `T_h(x) = x - h g(x) = (1 - hm) x - h ∇f(x)`. -/
def drift (gf : E → E) (m h : ℝ) (x : E) : E := (1 - h * m) • x - h • gf x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem drift_eq (gf : E → E) (m h : ℝ) (x : E) : drift gf m h x = x - h • potG gf m x := by
  unfold drift potG
  rw [smul_add, smul_smul, sub_smul, one_smul]
  abel

/-- One step of the Gaussian ULA chain, `T_h(x) + √(2hν) ξ`. -/
noncomputable def kstep (gf : E → E) (m h ν : ℝ) (x ξ : E) : E := drift gf m h x + √(2 * h * ν) • ξ

/-- `FirstOrder` is invariant under a shift of the variable. -/
theorem firstOrder_shift {Φ : E → ℝ} {g : E → E} {L : ℝ} (h : FirstOrder Φ g L) (c : E) :
    FirstOrder (fun x => Φ (c + x)) (fun x => g (c + x)) L := by
  constructor
  · intro x y
    have := h.convex (c + x) (c + y)
    rwa [add_sub_add_left_eq_sub] at this
  · intro x y
    have := h.descent (c + x) (c + y)
    rwa [add_sub_add_left_eq_sub] at this

/-- `s/√2` squared twice is `s²`. -/
theorem sqrt_half_sq {s : ℝ} (hs : 0 < s) : √((s / √2) ^ 2 + (s / √2) ^ 2) = s ∧ s / √2 * (s / √2) = s ^ 2 / 2 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e : (s / √2) ^ 2 = s ^ 2 / 2 := by rw [div_pow, h2]
  refine ⟨?_, by rw [← sq, e]⟩
  rw [e, add_halves, Real.sqrt_sq hs.le]

/-- The stage's potential satisfies the hypotheses of the route. -/
theorem pot_smoothed {φ : E → ℝ} {ℓ : ℝ} (hℓ : 0 < ℓ) (hφ : ∀ x y, |φ x - φ y| ≤ ℓ * ‖x - y‖)
    (hc : ConvexOn ℝ Set.univ φ) {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ) (c : E) :
    Pot (fun x => smoothed φ s (c + x)) (fun x => steinGrad φ s (c + x)) ℓ (√(2 / Real.pi) * ℓ / s) (1 / γ)
      (ℓ * √(Module.finrank ℝ E) / s) (√2 * ℓ * √(Module.finrank ℝ E) / s)
      (2 * √(2 / Real.pi) * ℓ * √(Module.finrank ℝ E) / s ^ 2) := by
  have ht : 0 < s / √2 := by positivity
  obtain ⟨hsq, htu⟩ := sqrt_half_sq hs
  refine ⟨firstOrder_shift (firstOrder_smoothed hℓ.le hφ hc hs) c, by positivity, by positivity, hℓ.le,
    fun x y => ?_, fun x => norm_steinGrad_le hℓ.le hφ hs _, fun z σ => ?_, fun z σ hσ => ?_, fun z σ => ?_⟩
  · have := lip_smoothed hℓ.le hφ s (c + x) (c + y)
    rwa [add_sub_add_left_eq_sub] at this
  · have := integral_smoothed_shift_sub_le hℓ.le hφ hs σ (c + z)
    simp only [← add_assoc]
    refine this.trans (le_of_eq ?_)
    field_simp
  · have := integral_inner_steinGrad_le hℓ.le hφ ht ht hσ (c + z)
    rw [hsq] at this
    simp only [← add_assoc]
    refine this.trans (le_of_eq ?_)
    have h2 : (0 : ℝ) < √2 := by positivity
    field_simp
  · have := norm_integral_steinGrad_sub_le hℓ.le hφ ht ht σ (c + z)
    rw [hsq] at this
    simp only [← add_assoc]
    refine this.trans (le_of_eq ?_)
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2' : (0 : ℝ) < √2 := by positivity
    field_simp
    rw [h2]

namespace Pot

variable {f : E → ℝ} {gf : E → E} {ℓ Lf m Λf Λθf K : ℝ} (P : Pot f gf ℓ Lf m Λf Λθf K)
include P

theorem continuous_f : Continuous f := continuous_of_lip P.lip

theorem gf_lip (x y : E) : ‖gf x - gf y‖ ≤ Lf * ‖x - y‖ := P.first.norm_sub_le P.Lf_pos x y

theorem continuous_gf : Continuous gf :=
  (LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm]
    exact (P.gf_lip x y).trans (le_of_eq (by rw [Real.coe_toNNReal _ P.Lf_pos.le])) :
    LipschitzWith Lf.toNNReal gf).continuous

theorem continuous_potG : Continuous (potG gf m) := by
  have := P.continuous_gf
  unfold potG
  fun_prop

theorem continuous_potU : Continuous (potU f m) := by
  have := P.continuous_f
  unfold potU
  fun_prop

theorem continuous_drift (h : ℝ) : Continuous (drift gf m h) := by
  have := P.continuous_gf
  unfold drift
  fun_prop

theorem norm_potG_le (x : E) : ‖potG gf m x‖ ≤ ℓ + m * ‖x‖ := by
  unfold potG
  calc ‖gf x + m • x‖ ≤ ‖gf x‖ + ‖m • x‖ := norm_add_le _ _
    _ ≤ ℓ + m * ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos P.m_pos]
        linarith [P.bdd x]

theorem abs_potU_le (x : E) : |potU f m x| ≤ |f 0| + ℓ * ‖x‖ + m / 2 * ‖x‖ ^ 2 := by
  unfold potU
  have h1 := P.lip x 0
  rw [sub_zero] at h1
  have h2 : |f x| ≤ |f 0| + ℓ * ‖x‖ := by
    have := abs_sub_abs_le_abs_sub (f x) (f 0)
    linarith
  have hm := P.m_pos
  calc |f x + m / 2 * ‖x‖ ^ 2| ≤ |f x| + |m / 2 * ‖x‖ ^ 2| := abs_add_le _ _
    _ = |f x| + m / 2 * ‖x‖ ^ 2 := by rw [abs_of_nonneg (mul_nonneg (div_nonneg hm.le two_pos.le) (sq_nonneg ‖x‖))]
    _ ≤ _ := by linarith

/-- The descent lemma for `U`, with `L = L_f + m`. -/
theorem descentU (x y : E) :
    potU f m y ≤ potU f m x + ⟪potG gf m x, y - x⟫ + (Lf + m) / 2 * ‖y - x‖ ^ 2 := by
  unfold potU potG
  have h1 := P.first.descent x y
  have e : m / 2 * ‖y‖ ^ 2 = m / 2 * ‖x‖ ^ 2 + ⟪m • x, y - x⟫ + m / 2 * ‖y - x‖ ^ 2 := by
    rw [real_inner_smul_left, @norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
    ring
  rw [inner_add_left]
  linarith

theorem potG_lip (x y : E) : ‖potG gf m x - potG gf m y‖ ≤ (Lf + m) * ‖x - y‖ := by
  unfold potG
  have e : gf x + m • x - (gf y + m • y) = (gf x - gf y) + m • (x - y) := by rw [smul_sub]; abel
  rw [e]
  calc ‖(gf x - gf y) + m • (x - y)‖ ≤ ‖gf x - gf y‖ + ‖m • (x - y)‖ := norm_add_le _ _
    _ ≤ Lf * ‖x - y‖ + m * ‖x - y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos P.m_pos]
        linarith [P.gf_lip x y]
    _ = _ := by ring

/-- Co-coercivity of `g`: `‖g x - g y‖² ≤ L ⟪g x - g y, x - y⟫`. -/
theorem cocoerciveU (x y : E) :
    ‖potG gf m x - potG gf m y‖ ^ 2 ≤ (Lf + m) * ⟪potG gf m x - potG gf m y, x - y⟫ := by
  unfold potG
  set u := gf x - gf y
  set d := x - y
  have hco := P.first.cocoercive P.Lf_pos x y
  rw [div_le_iff₀ P.Lf_pos] at hco
  have hud : ⟪u, d⟫ ≤ Lf * ‖d‖ ^ 2 := by
    calc ⟪u, d⟫ ≤ ‖u‖ * ‖d‖ := real_inner_le_norm _ _
      _ ≤ Lf * ‖d‖ * ‖d‖ := mul_le_mul_of_nonneg_right (P.gf_lip x y) (norm_nonneg _)
      _ = _ := by ring
  have e : gf x + m • x - (gf y + m • y) = u + m • d := by simp only [u, d, smul_sub]; abel
  rw [e, norm_add_sq_real, inner_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos P.m_pos, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hm := P.m_pos
  have hLf := P.Lf_pos
  nlinarith [mul_le_mul_of_nonneg_left hud hm.le]

/-- The drift is a `(1 - hm)`-contraction for `0 ≤ h` and `h (L_f + m) ≤ 1`. -/
theorem drift_contract {h : ℝ} (h0 : 0 ≤ h) (hL : h * (Lf + m) ≤ 1) (x y : E) :
    ‖drift gf m h x - drift gf m h y‖ ≤ (1 - h * m) * ‖x - y‖ := by
  have hm := P.m_pos
  have hLf := P.Lf_pos
  have h1 : h * m ≤ 1 := by nlinarith
  have h2 : h * Lf ≤ 2 * (1 - h * m) := by nlinarith
  have := norm_driftMap_sub_le (c := 0) (firstOrder_shift P.first 0) hLf h1 h0 h2 x y
  simpa [drift, zero_add] using this

/-- `E ‖z + σξ‖² = ‖z‖² + σ² n` and its integrability. -/
theorem integral_quad (z : E) (σ : ℝ) :
    ∫ ξ, potU f m (z + σ • ξ) ∂stdGaussian E =
      ∫ ξ, f (z + σ • ξ) ∂stdGaussian E + m / 2 * (‖z‖ ^ 2 + σ ^ 2 * Module.finrank ℝ E) := by
  obtain ⟨hi, he⟩ := integral_norm_add_smul_std (E := E) z σ
  have hf : Integrable (fun ξ => f (z + σ • ξ)) (stdGaussian E) := integrable_comp_affine P.hℓ P.lip z σ
  unfold potU
  rw [integral_add hf (hi.const_mul _), integral_const_mul, he]

/-- The heat bound for `U`: `E U(z + σξ) - U(z) ≤ (σ²/2)(Λ_f + mn)`. -/
theorem heatU (z : E) (σ : ℝ) :
    ∫ ξ, potU f m (z + σ • ξ) ∂stdGaussian E - potU f m z ≤
      σ ^ 2 / 2 * (Λf + m * Module.finrank ℝ E) := by
  rw [P.integral_quad]
  have := P.heat z σ
  unfold potU
  nlinarith

theorem integrable_potG_comp (z : E) (σ : ℝ) : Integrable (fun ξ => potG gf m (z + σ • ξ)) (stdGaussian E) := by
  refine Integrable.mono' ((integrable_const (ℓ + m * ‖z‖)).add
    ((integrable_norm_pow_std (E := E) 1).const_mul (m * |σ|))) ?_ (Filter.Eventually.of_forall fun ξ => ?_)
  · exact (P.continuous_potG.comp (by fun_prop)).aestronglyMeasurable
  · have hm := P.m_pos
    refine (P.norm_potG_le _).trans ?_
    have : ‖z + σ • ξ‖ ≤ ‖z‖ + |σ| * ‖ξ‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
    simp only [Pi.add_apply, pow_one]
    nlinarith [mul_le_mul_of_nonneg_left this hm.le]

/-- The Stein bound for `U`: `E⟨g(z + σξ), ξ⟩ ≤ σ(Λθ_f + mn)`. -/
theorem steinU (z : E) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∫ ξ, ⟪potG gf m (z + σ • ξ), ξ⟫ ∂stdGaussian E ≤ σ * (Λθf + m * Module.finrank ℝ E) := by
  have h1 := P.stein z σ hσ
  have hg : Integrable (fun ξ => ⟪gf (z + σ • ξ), ξ⟫) (stdGaussian E) := by
    refine Integrable.mono' ((integrable_norm_pow_std (E := E) 1).const_mul ℓ) ?_
      (Filter.Eventually.of_forall fun ξ => ?_)
    · exact ((P.continuous_gf.comp (by fun_prop)).inner continuous_id).aestronglyMeasurable
    · rw [Real.norm_eq_abs, pow_one]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (P.bdd _) (norm_nonneg _))
  have hq : ∫ ξ, ⟪m • (z + σ • ξ), ξ⟫ ∂stdGaussian E = m * (σ * Module.finrank ℝ E) := by
    simp only [real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq]
    rw [integral_const_mul, integral_add, integral_const_mul, integral_inner_std]
    · rw [integral_norm_sq_std]; ring
    · exact integrable_inner_std z
    · exact (integrable_norm_pow_std 2).const_mul σ
  have hqi : Integrable (fun ξ => ⟪m • (z + σ • ξ), ξ⟫) (stdGaussian E) := by
    simp only [real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq]
    refine Integrable.const_mul ?_ m
    refine Integrable.add ?_ ((integrable_norm_pow_std 2).const_mul σ)
    exact integrable_inner_std z
  unfold potG
  simp only [inner_add_left]
  rw [integral_add hg hqi, hq]
  nlinarith [P.m_pos]

/-- The bias bound for `U`: `‖E g(z + σξ) - g(z)‖ ≤ (σ²/2) K`. -/
theorem biasU (z : E) (σ : ℝ) :
    ‖∫ ξ, potG gf m (z + σ • ξ) ∂stdGaussian E - potG gf m z‖ ≤ σ ^ 2 / 2 * K := by
  have hg : Integrable (fun ξ => gf (z + σ • ξ)) (stdGaussian E) :=
    Integrable.of_bound (C := ℓ) (P.continuous_gf.comp (by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => P.bdd _)
  have hs : Integrable (fun ξ : E => σ • ξ) (stdGaussian E) := IsGaussian.integrable_id.smul σ
  have hl : Integrable (fun ξ : E => m • (z + σ • ξ)) (stdGaussian E) :=
    ((integrable_const z).add hs).smul m
  have e : ∫ ξ, potG gf m (z + σ • ξ) ∂stdGaussian E = ∫ ξ, gf (z + σ • ξ) ∂stdGaussian E + m • z := by
    unfold potG
    rw [integral_add hg hl, integral_smul, integral_add (integrable_const z) hs,
      integral_smul, integral_id_stdGaussian, smul_zero, add_zero, integral_const]
    simp
  rw [e]
  unfold potG
  have e2 : ∫ ξ, gf (z + σ • ξ) ∂stdGaussian E + m • z - (gf z + m • z) =
      ∫ ξ, gf (z + σ • ξ) ∂stdGaussian E - gf z := by abel
  rw [e2]
  exact P.bias z σ

end Pot

end BcoDim.Oct30.Stage
