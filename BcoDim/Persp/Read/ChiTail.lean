/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Read.Spec
public import BcoDim.Stage.Gauss.Transfer
public import BcoDim.Width.MGF

/-!
# Laurent and Massart's chi-square tail

`chiTail_spec : ChiTailSpec` (Laurent and Massart, Ann. Statist. 28 (2000), Lemma 1): one Chernoff step from the
chi-square moment generating function `E exp(λ |W|²) = (1 - 2λ)^{-n/2}` at `λ = t^{1/2}/(n^{1/2} + 2 t^{1/2})`,
with `-log(1 - u) ≤ u + u²/(2(1 - u))` on `[0, 1)` (the logarithm's series against a geometric series).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace BcoDim.Persp.ReadAux

theorem chiTail_neg_log_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    -Real.log (1 - u) ≤ u + u ^ 2 / (2 * (1 - u)) := by
  have hu : |u| < 1 := by rw [abs_of_nonneg h0]; exact h1
  have hS := Real.hasSum_pow_div_log_of_abs_lt_one hu
  have hG : HasSum (fun n : ℕ => u / 2 * u ^ n) (u / 2 * (1 - u)⁻¹) :=
    (hasSum_geometric_of_lt_one h0 h1).mul_left (u / 2)
  have hI : HasSum (fun n : ℕ => if n = 0 then u / 2 else 0) (u / 2) := hasSum_ite_eq 0 (u / 2)
  have hT := hG.add hI
  have hne : (1 - u) ≠ 0 := by linarith
  have key : u / 2 * (1 - u)⁻¹ + u / 2 = u + u ^ 2 / (2 * (1 - u)) := by
    field_simp
    ring
  rw [key] at hT
  have hterm : ∀ n : ℕ, u ^ (n + 1) / ((n : ℝ) + 1) ≤ u / 2 * u ^ n + (if n = 0 then u / 2 else 0) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [↓reduceIte, pow_zero, Nat.cast_zero, zero_add, pow_one, div_one, mul_one]
      linarith
    · have hn1 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hpow : 0 ≤ u ^ (n + 1) := pow_nonneg h0 _
      simp only [hn.ne', ↓reduceIte, add_zero]
      calc u ^ (n + 1) / ((n : ℝ) + 1) ≤ u ^ (n + 1) / 2 := div_le_div_of_nonneg_left hpow (by norm_num) hn1
        _ = u / 2 * u ^ n := by ring
  exact hasSum_le hterm hS hT

/-- The chi-square moment generating function on `EuclideanSpace ℝ (Fin d)`: `E exp(c ‖W‖²) = (1 - 2c)^{-d/2}`. -/
theorem chiTail_mgf_euc (d : ℕ) {c : ℝ} (hc : c < 1 / 2) :
    ∫ w, Real.exp (c * ‖w‖ ^ 2) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ((1 - 2 * c) ^ (-(1 / 2 : ℝ))) ^ d := by
  have hP : (Measure.pi fun _ : Fin d => gaussianReal 0 1).map (WithLp.toLp 2) =
      stdGaussian (EuclideanSpace ℝ (Fin d)) := map_pi_eq_stdGaussian
  have hmeas : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) := by fun_prop
  have hcont : Continuous fun w : EuclideanSpace ℝ (Fin d) => Real.exp (c * ‖w‖ ^ 2) := by fun_prop
  rw [← hP, integral_map hmeas.aemeasurable hcont.aestronglyMeasurable]
  have e : ∀ x : Fin d → ℝ, Real.exp (c * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ ^ 2) =
      ∏ i, Real.exp (c * x i ^ 2) := by
    intro x
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Real.exp_sum]
  simp_rw [e]
  rw [integral_fintype_prod_eq_pow (fun g : ℝ => Real.exp (c * g ^ 2)),
    BcoDim.Width.integral_exp_mul_sq_gaussianReal hc, Fintype.card_fin]

theorem chiTail_integrable_euc (d : ℕ) {c : ℝ} (hc : c < 1 / 2) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) => Real.exp (c * ‖w‖ ^ 2))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  apply Integrable.of_integral_ne_zero
  rw [chiTail_mgf_euc d hc]
  exact (pow_pos (rpow_pos_of_pos (by linarith) _) _).ne'

/-- The chi-square moment generating function on a finite-dimensional space, through its coordinates. -/
theorem chiTail_mgf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {c : ℝ} (hc : c < 1 / 2) :
    ∫ w, Real.exp (c * ‖w‖ ^ 2) ∂(stdGaussian E) = ((1 - 2 * c) ^ (-(1 / 2 : ℝ))) ^ Module.finrank ℝ E := by
  have h := BcoDim.Stage.integral_isom (BcoDim.Stage.coordIso E)
    (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) => Real.exp (c * ‖y‖ ^ 2))
  simp only [LinearIsometryEquiv.norm_map] at h
  rw [h, chiTail_mgf_euc _ hc]

theorem chiTail_integrable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {c : ℝ} (hc : c < 1 / 2) :
    Integrable (fun w : E => Real.exp (c * ‖w‖ ^ 2)) (stdGaussian E) := by
  have h := (BcoDim.Stage.integrable_isom_iff (BcoDim.Stage.coordIso E)).2
    (chiTail_integrable_euc (Module.finrank ℝ E) hc)
  simpa only [LinearIsometryEquiv.norm_map] using h

/-- One Chernoff step at the parameter `c ∈ [0, 1/2)`. -/
theorem chiTail_chernoff (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ε : ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1 / 2) :
    (stdGaussian E).real {W : E | ε ≤ ‖W‖ ^ 2} ≤
      Real.exp (-c * ε) * ((1 - 2 * c) ^ (-(1 / 2 : ℝ))) ^ Module.finrank ℝ E := by
  have hm : mgf (fun W : E => ‖W‖ ^ 2) (stdGaussian E) c =
      ((1 - 2 * c) ^ (-(1 / 2 : ℝ))) ^ Module.finrank ℝ E := by
    rw [← chiTail_mgf E hc]
    rfl
  calc (stdGaussian E).real {W : E | ε ≤ ‖W‖ ^ 2}
      ≤ Real.exp (-c * ε) * mgf (fun W : E => ‖W‖ ^ 2) (stdGaussian E) c :=
        measure_ge_le_exp_mul_mgf ε hc0 (chiTail_integrable E hc)
    _ = Real.exp (-c * ε) * ((1 - 2 * c) ^ (-(1 / 2 : ℝ))) ^ Module.finrank ℝ E := by rw [hm]

/-- The exponent at `c = a / (b + 2a)` with `n = b²` and `t = a²`: `-c (b² + 2ab + 2a²) + b² (c + c²/(1 - 2c)) = -a²`. -/
theorem chiTail_exponent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    -(a / (b + 2 * a)) * (b ^ 2 + 2 * (b * a) + 2 * a ^ 2) +
      b ^ 2 * (a / (b + 2 * a) + (a / (b + 2 * a)) ^ 2 / (1 - 2 * (a / (b + 2 * a)))) = -a ^ 2 := by
  have hd : b + 2 * a ≠ 0 := by linarith
  have hb0 : b ≠ 0 := hb.ne'
  have hq : 1 - 2 * (a / (b + 2 * a)) = b / (b + 2 * a) := by
    field_simp
    ring
  rw [hq]
  field_simp
  ring

/-- Laurent and Massart's chi-square tail: `P(|W|² ≥ n + 2(nt)^{1/2} + 2t) ≤ e^{-t}`. -/
theorem chiTail_spec : ChiTailSpec := by
  intro E _ _ _ _ _ t ht hn
  have hnR : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  obtain ⟨b, hb_def⟩ : ∃ b : ℝ, b = √(Module.finrank ℝ E : ℝ) := ⟨_, rfl⟩
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = √t := ⟨_, rfl⟩
  have hb : 0 < b := by rw [hb_def]; exact Real.sqrt_pos.2 hnR
  have ha : 0 ≤ a := by rw [ha_def]; exact Real.sqrt_nonneg t
  have hn_eq : (Module.finrank ℝ E : ℝ) = b ^ 2 := by rw [hb_def, Real.sq_sqrt hnR.le]
  have ht_eq : t = a ^ 2 := by rw [ha_def, Real.sq_sqrt ht]
  have hsq : √((Module.finrank ℝ E : ℝ) * t) = b * a := by
    rw [hb_def, ha_def, Real.sqrt_mul hnR.le]
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = a / (b + 2 * a) := ⟨_, rfl⟩
  have hbd : 0 < b + 2 * a := by linarith
  have hc0 : 0 ≤ c := by rw [hc_def]; exact div_nonneg ha hbd.le
  have hc1 : c < 1 / 2 := by
    rw [hc_def, div_lt_iff₀ hbd]
    linarith
  have hq : 0 < 1 - 2 * c := by linarith
  have hlog := chiTail_neg_log_le (u := 2 * c) (by linarith) (by linarith)
  have hN : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
  have hpow : ((1 - 2 * c) ^ (-(1 / 2 : ℝ))) ^ Module.finrank ℝ E =
      Real.exp ((Module.finrank ℝ E : ℝ) * (Real.log (1 - 2 * c) * (-(1 / 2 : ℝ)))) := by
    rw [Real.rpow_def_of_pos hq, ← Real.exp_natCast_mul]
  have h2 : (Module.finrank ℝ E : ℝ) * (Real.log (1 - 2 * c) * (-(1 / 2 : ℝ))) ≤
      (Module.finrank ℝ E : ℝ) * (c + c ^ 2 / (1 - 2 * c)) := by
    have e1 : (Module.finrank ℝ E : ℝ) * (Real.log (1 - 2 * c) * (-(1 / 2 : ℝ))) =
        ((Module.finrank ℝ E : ℝ) * (-Real.log (1 - 2 * c))) / 2 := by ring
    have e2 : (Module.finrank ℝ E : ℝ) * (c + c ^ 2 / (1 - 2 * c)) =
        ((Module.finrank ℝ E : ℝ) * (2 * c + (2 * c) ^ 2 / (2 * (1 - 2 * c)))) / 2 := by
      field_simp
    rw [e1, e2]
    linarith [mul_le_mul_of_nonneg_left hlog hN]
  have hid : -c * ((Module.finrank ℝ E : ℝ) + 2 * √((Module.finrank ℝ E : ℝ) * t) + 2 * t) +
      (Module.finrank ℝ E : ℝ) * (c + c ^ 2 / (1 - 2 * c)) = -t := by
    rw [hsq, hn_eq, ht_eq, hc_def]
    exact chiTail_exponent ha hb
  refine le_trans (chiTail_chernoff E _ hc0 hc1) ?_
  rw [hpow, ← Real.exp_add]
  apply Real.exp_le_exp.2
  calc _ ≤ -c * ((Module.finrank ℝ E : ℝ) + 2 * √((Module.finrank ℝ E : ℝ) * t) + 2 * t) +
        (Module.finrank ℝ E : ℝ) * (c + c ^ 2 / (1 - 2 * c)) := by linarith [h2]
    _ = -t := hid

end BcoDim.Persp.ReadAux
