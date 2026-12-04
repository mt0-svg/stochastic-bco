/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.Item5.Mala

@[expose] public section

/-!
# Lemma D.4 of the paper: the defect and mean bounds

On the coordinates `x = σu` with `σ² m = ν`, the target `e^{-U/ν}` of the kernel `kstep` reads `e^{-F(u)} N(0, I)(du)`
with `F(u) = f(σu)/ν`, convex and `σ² L_f/ν`-smooth with `‖∇F‖ ≤ σℓ/ν` (`firstOrder_scale`), and one step of the
kernel is `σ` times the unadjusted step `ulaU` at `τ = hm` (`kstep_scale`). The defect of `ulaU` (`ula_defect`) is
then the defect of `kstep` against `π` on Lipschitz test functions, `C σ W (hm)^{3/2} (K M₃ + M₁)`
(`Pot.id_defect`), and the comparison of Markov.lean gives `‖m_h - m_π‖ ≤ √(hm) σ W (K M₃ + M₁)` for an invariant
law of the kernel at step `h` (`Pot.id_mean`).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage

open BcoDim.Count

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- First-order bounds on standard coordinates: `F(u) = f(σu)/ν`, `∇F(u) = (σ/ν) ∇f(σu)`. -/
theorem firstOrder_scale {f : E → ℝ} {gf : E → E} {Lf : ℝ} (hf : FirstOrder f gf Lf) {σ ν : ℝ} (hν : 0 < ν) :
    FirstOrder (fun u => f (σ • u) / ν) (fun u => (σ / ν) • gf (σ • u)) (σ ^ 2 * Lf / ν) where
  convex u v := by
    show f (σ • u) / ν + ⟪(σ / ν) • gf (σ • u), v - u⟫ ≤ f (σ • v) / ν
    have e : f (σ • u) / ν + ⟪(σ / ν) • gf (σ • u), v - u⟫ =
        (f (σ • u) + ⟪gf (σ • u), σ • v - σ • u⟫) / ν := by
      rw [real_inner_smul_left, ← smul_sub, real_inner_smul_right]; ring
    rw [e]
    exact (div_le_div_iff_of_pos_right hν).2 (hf.convex _ _)
  descent u v := by
    show f (σ • v) / ν ≤ f (σ • u) / ν + ⟪(σ / ν) • gf (σ • u), v - u⟫ + σ ^ 2 * Lf / ν / 2 * ‖v - u‖ ^ 2
    have e : f (σ • u) / ν + ⟪(σ / ν) • gf (σ • u), v - u⟫ + σ ^ 2 * Lf / ν / 2 * ‖v - u‖ ^ 2 =
        (f (σ • u) + ⟪gf (σ • u), σ • v - σ • u⟫ + Lf / 2 * ‖σ • v - σ • u‖ ^ 2) / ν := by
      rw [real_inner_smul_left, ← smul_sub, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    rw [e]
    exact (div_le_div_iff_of_pos_right hν).2 (hf.descent _ _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- One step of the kernel on standard coordinates: `kstep(σu, ξ) = σ ulaU(u, ξ)` at `τ = hm`. -/
theorem kstep_scale (gf : E → E) {m h ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) (hσm : σ ^ 2 * m = ν) (u ξ : E) :
    kstep gf m h ν (σ • u) ξ = σ • ulaU (fun w => (σ / ν) • gf (σ • w)) (h * m) u ξ := by
  have e1 : σ * (h * m * (σ / ν)) = h := by
    rw [show σ * (h * m * (σ / ν)) = h * (σ ^ 2 * m) / ν by ring, hσm, mul_div_assoc, div_self hν.ne', mul_one]
  have e2 : σ * (√2 * √(h * m)) = √(2 * h * ν) := by
    rw [← hσm, show 2 * h * (σ ^ 2 * m) = σ ^ 2 * (2 * (h * m)) by ring, Real.sqrt_mul (sq_nonneg σ),
      Real.sqrt_sq hσ.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [kstep, drift, ulaU, smul_add, smul_sub, smul_smul, e1, e2]
  rw [mul_comm σ (1 - h * m)]

namespace Pot

variable {f : E → ℝ} {gf : E → E} {ℓ Lf m Λf Λθf K : ℝ} (P : Pot f gf ℓ Lf m Λf Λθf K)
include P

/-- The defect bound:one step of the kernel moves the integral of a `C`-Lipschitz function under
`π = (σ·)_* (e^{-f(σ·)/ν - lZ} N(0, I))` by at most `C σ W (hm)^{3/2} (K M₃ + M₁)`, `W = e^{-f_lo/ν - lZ}`. -/
theorem id_defect {h ν σ : ℝ} (h0 : 0 < h) (hν : 0 < ν) (hσ : 0 < σ) (hσm : σ ^ 2 * m = ν) (hm1 : h * m ≤ 1)
    {flo : ℝ} (hlo : ∀ x, flo ≤ f x) (lZ : ℝ) {π : Measure E}
    (hπ : ∀ Φ : E → ℝ, ∫ x, Φ x ∂π = ∫ u, Real.exp (-(f (σ • u) / ν) - lZ) * Φ (σ • u) ∂stdGaussian E)
    {C : ℝ} (hC : 0 ≤ C) {H : E → ℝ} (hH : LipR C H) :
    |∫ x, qopR (kstep gf m h ν) (stdGaussian E) H x ∂π - ∫ x, H x ∂π| ≤
      C * (σ * (Real.exp (-(flo / ν) - lZ) * (h * m * √(h * m) *
        (malaK (σ ^ 2 * Lf / ν) (σ * ℓ / ν) * malaM3 (E := E) + ∫ ξ, ‖ξ‖ ∂stdGaussian E)))) := by
  have hτ0 : 0 < h * m := mul_pos h0 P.m_pos
  have hF := firstOrder_scale P.first (σ := σ) hν
  have hLF : 0 < σ ^ 2 * Lf / ν := by have := P.Lf_pos; positivity
  have hσν : 0 < σ / ν := div_pos hσ hν
  have hG : ∀ u, ‖(σ / ν) • gf (σ • u)‖ ≤ σ * ℓ / ν := fun u => by
    rw [norm_smul, Real.norm_of_nonneg hσν.le]
    calc σ / ν * ‖gf (σ • u)‖ ≤ σ / ν * ℓ := mul_le_mul_of_nonneg_left (P.bdd _) hσν.le
      _ = σ * ℓ / ν := by ring
  have hFm : Measurable fun u => f (σ • u) / ν :=
    ((P.continuous_f.comp (continuous_const_smul σ)).div_const ν).measurable
  have hGm : Measurable fun u => (σ / ν) • gf (σ • u) :=
    ((P.continuous_gf.comp (continuous_const_smul σ)).const_smul (σ / ν)).measurable
  have hlo' : ∀ u, flo / ν ≤ f (σ • u) / ν := fun u => (div_le_div_iff_of_pos_right hν).2 (hlo _)
  have hH' : LipR (C * σ) fun w => H (σ • w) := fun a b => by
    calc |H (σ • a) - H (σ • b)| ≤ C * ‖σ • a - σ • b‖ := hH _ _
      _ = C * σ * ‖a - b‖ := by rw [← smul_sub, norm_smul, Real.norm_of_nonneg hσ.le]; ring
  have hd := ula_defect hF hLF hG hFm hGm hlo' lZ hτ0 hm1 (mul_nonneg hC hσ.le) hH'
  have hq : ∀ u, qopR (kstep gf m h ν) (stdGaussian E) H (σ • u) =
      ∫ ξ, H (σ • ulaU (fun w => (σ / ν) • gf (σ • w)) (h * m) u ξ) ∂stdGaussian E := fun u => by
    unfold qopR
    simp_rw [kstep_scale gf hν hσ hσm]
  rw [hπ, hπ]
  simp_rw [hq]
  calc _ ≤ C * σ * (Real.exp (-(flo / ν) - lZ) * (h * m * √(h * m) *
        (malaK (σ ^ 2 * Lf / ν) (σ * ℓ / ν) * malaM3 (E := E) + ∫ ξ, ‖ξ‖ ∂stdGaussian E))) := hd
    _ = _ := by ring

/-- The mean bound:an invariant law `μ` of the kernel at step `h` with a second moment has its mean within
`√(hm) σ W (K M₃ + M₁)` of the mean of `π`. -/
theorem id_mean {h ν σ : ℝ} (h0 : 0 < h) (hν : 0 < ν) (hσ : 0 < σ) (hσm : σ ^ 2 * m = ν)
    (hL : h * (Lf + m) ≤ 1) (hm1 : h * m < 1) {flo : ℝ} (hlo : ∀ x, flo ≤ f x) (lZ : ℝ)
    {π : Measure E} [IsProbabilityMeasure π]
    (hπ : ∀ Φ : E → ℝ, ∫ x, Φ x ∂π = ∫ u, Real.exp (-(f (σ • u) / ν) - lZ) * Φ (σ • u) ∂stdGaussian E)
    (hmπ : Integrable (fun a => ‖a‖) π) {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Invariant (kstep gf m h ν) (stdGaussian E) μ) (hμ2 : Integrable (fun a => ‖a‖ ^ 2) μ) :
    ‖∫ x, x ∂μ - ∫ x, x ∂π‖ ≤ √(h * m) * (σ * (Real.exp (-(flo / ν) - lZ) *
      (malaK (σ ^ 2 * Lf / ν) (σ * ℓ / ν) * malaM3 (E := E) + ∫ ξ, ‖ξ‖ ∂stdGaussian E))) := by
  have hτ0 : 0 < h * m := mul_pos h0 P.m_pos
  obtain ⟨X, hX⟩ : ∃ X, X = malaK (σ ^ 2 * Lf / ν) (σ * ℓ / ν) * malaM3 (E := E) + ∫ ξ, ‖ξ‖ ∂stdGaussian E :=
    ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = Real.exp (-(flo / ν) - lZ) := ⟨_, rfl⟩
  rw [← hX, ← hW]
  have hX0 : 0 ≤ X := by
    rw [hX]
    have := P.Lf_pos
    have := P.hℓ
    exact add_nonneg (mul_nonneg (malaK_nonneg (by positivity) (by positivity)) malaM3_nonneg)
      (integral_nonneg fun ξ => norm_nonneg ξ)
  have hW0 : 0 ≤ W := by rw [hW]; exact (Real.exp_pos _).le
  obtain ⟨d, hd⟩ : ∃ d, d = ∫ x, x ∂μ - ∫ x, x ∂π := ⟨_, rfl⟩
  rw [← hd]
  have hε0 : 0 ≤ σ * (W * (h * m * √(h * m) * X)) :=
    mul_nonneg hσ.le (mul_nonneg hW0 (mul_nonneg (mul_nonneg hτ0.le (Real.sqrt_nonneg _)) hX0))
  have hGd : LipR ‖d‖ fun x : E => ⟪d, x⟫ := fun a b => by
    rw [← inner_sub_right]; exact abs_real_inner_le_norm _ _
  have hdef := (P.rcontr ν h0 hL hm1).abs_integral_sub_le_of_defect (stdGaussian E) (P.integrable_kstep0 h ν) hμ
    (integrable_norm_of_sq hμ2) hmπ hε0
    (fun C H hC hH => by
      have := P.id_defect h0 hν hσ hσm hm1.le hlo lZ hπ hC hH
      rwa [← hX, ← hW] at this)
    (norm_nonneg d) hGd
  have hiπ : Integrable (fun x : E => x) π := (integrable_norm_iff aestronglyMeasurable_id).1 hmπ
  rw [integral_inner (integrable_id_of_sq hμ2) d, integral_inner hiπ d, ← inner_sub_right, ← hd,
    real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), show (1 : ℝ) - (1 - h * m) = h * m by ring,
    mul_div_assoc, show σ * (W * (h * m * √(h * m) * X)) / (h * m) = √(h * m) * (σ * (W * X)) by
      rw [div_eq_iff hτ0.ne']; ring] at hdef
  have hZ : 0 ≤ √(h * m) * (σ * (W * X)) := mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hσ.le (mul_nonneg hW0 hX0))
  by_contra hc
  replace hc := not_le.1 hc
  nlinarith [mul_lt_mul_of_pos_left hc (lt_of_le_of_lt hZ hc)]

end Pot

end BcoDim.Stage
