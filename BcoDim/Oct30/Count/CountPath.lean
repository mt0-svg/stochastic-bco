/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.CountNum
public import BcoDim.Oct30.Count.Weights

@[expose] public section

/-!
# Theorem 6.2 of the paper on a path: the induction and its consequences

In the threshold oracle form (`c⋆ = 1`, `K_out ⊆ 3D B₂`) with `b_F ≤ 0.0085`. Everything here is deterministic.

The invariant is stated on the data a run carries between two stages, the tuple `(k, x_k, x_{k-1}, z_k, Σ_{j ≤ k}|g_j|²)`,
so that it serves both a run given as sequences and the state of the machine of the run.

* `PathHyp`: (H1) as `FirstOrder` and `f⋆ ≤ Φ`, the comparator `u` (`|u| ≤ D`, `Φ(u) ≤ f⋆ + 0.045 G`), the start
  (`|x₀ - u| ≤ (1 + √2) D`, `Φ(x₀) ≤ f⋆ + 1.045 G`), `γa = R²/(2G)`, `8√2 D ≤ K R ≤ (8√2 + 1) D`.
* `StepOK`: a good stage (the sign lemma at the peel point, the span accuracy, the accuracy at the comparator, the
  residual at the comparator).
* `NInv k x x₋ z s`: `E + (γa/4) s ≤ E_0 + k · 0.0020703 (R/D) G`, `P ≤ P_0 + A_k (k · 0.0010354 (R/D) G + 0.05196 G)`,
  `|x - u| ≤ 4.75 D` (the iterates are convex combinations of the start and the mirror points), `s ≥ 0`;
  `ninv_zero`, `ninv_succ` (the step of the induction).
* Consequences for `k ≤ K` (items 2 and 4 of the theorem): `energy_le` (`E_k ≤ 1.071 G`), the potential bound (`P_k ≤ 7.83 D²`),
  `z_dist_le` (`|z_k - u| ≤ 4.75 D`), `z_norm_le` (`|z_k| ≤ 5.75 D`), `center_le` (`Φ(y_{k+1}) - f⋆ ≤ 2.142 G`),
  `step_norm_le` (`|x_k - x_{k-1}| ≤ 1.035 R`), the sum of squared gradients (`Σ |g_j|² ≤ 8.568 G²/R²`), `mid_le` (the same in the middle
  of a peel); `output_le`: `Φ(x_K) - f⋆ ≤ 0.2919 G` (item 3, first half).
* On sequences: `Inv`, and the induction through stage `K` when every stage whose centre has free energy at most
  `4G` above `f⋆` is good; item 5: the distance bounds (`|u - y_{k+1}|, |u - x_k| ≤ 55 D` on every path as
  long as the steps are at most `3√2 R`).
-/

namespace BcoDim.Oct30.Count

open RealInnerProductSpace Submodule Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The hypotheses of Theorem 6.2 of the paper that concern one path. -/
structure PathHyp (Φ : E → ℝ) (grad : E → E) (fs γa G D R bS bF : ℝ) (K : ℕ) (x0 u : E) : Prop where
  first : FirstOrder Φ grad (1 / (2 * γa))
  lower : ∀ x, fs ≤ Φ x
  pos_G : 0 < G
  pos_R : 0 < R
  R_le_D : R ≤ D
  γa_eq : γa = R ^ 2 / (2 * G)
  K_ge : 8 * √2 * D ≤ K * R
  K_le : (K : ℝ) * R ≤ (8 * √2 + 1) * D
  bS_nonneg : 0 ≤ bS
  bS_le : bS ≤ 0.001
  bF_le : bF ≤ 0.0085
  u_norm : ‖u‖ ≤ D
  start_dist : ‖x0 - u‖ ≤ (1 + √2) * D
  start_val : Φ x0 - fs ≤ 1.045 * G
  comp_val : Φ u - fs ≤ 0.045 * G

variable [FiniteDimensional ℝ E] in
/-- A good stage at the centre `y` with the span `S`, the estimate `ĝ` and the peel point `ξ ∈ S^⊥`: the sign lemma
(Step 2 (c)), the span accuracy and the accuracy at the comparator (H5), the residual at the comparator
(Step 2 (b)). -/
structure StepOK (grad : E → E) (G D bS bF : ℝ) (u : E) (S : Submodule ℝ E) (y gh ξ : E) : Prop where
  sign : ⟪Sᗮ.starProjection (gh - grad y) + ξ, Sᗮ.starProjection gh + ξ⟫ ≤ 0
  span : D * ‖S.starProjection (gh - grad y)‖ ≤ bS * G
  comp : ⟪gh - grad y, u⟫ ≤ bF * G
  res : ⟪ξ, u⟫ ≤ 3 * G / 80

/-- The energy `Φ(x) - f⋆ + |x - x₋|²/(2γa)`. -/
noncomputable def en (Φ : E → ℝ) (fs γa : ℝ) (x xm : E) : ℝ :=
  Φ x - fs + ‖x - xm‖ ^ 2 / (2 * γa)

/-- The potential `A_k (Φ(x) - Φ(u)) + |z - u|²/2`. -/
noncomputable def po (Φ : E → ℝ) (γa : ℝ) (u : E) (k : ℕ) (x z : E) : ℝ :=
  wA γa k * (Φ x - Φ u) + ‖z - u‖ ^ 2 / 2

/-- The invariant of the induction, on the data `(k, x_k, x_{k-1}, z_k, Σ_{j ≤ k} |g_j|²)`. -/
def NInv (Φ : E → ℝ) (fs γa G D R : ℝ) (x0 u : E) (k : ℕ) (x xm z : E) (s : ℝ) : Prop :=
  en Φ fs γa x xm + γa / 4 * s ≤ (Φ x0 - fs) + k * (0.0020703 * (R / D) * G) ∧
    po Φ γa u k x z ≤ ‖x0 - u‖ ^ 2 / 2 + wA γa k * (k * (0.0010354 * (R / D) * G) + 0.05196 * G) ∧
    ‖x - u‖ ≤ 4.75 * D ∧ 0 ≤ s

lemma sqrt_two_le : √2 ≤ 1.41422 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

section Path

variable {Φ : E → ℝ} {grad : E → E} {fs γa G D R bS bF : ℝ} {K : ℕ} {x0 u : E}

namespace PathHyp

variable (hp : PathHyp Φ grad fs γa G D R bS bF K x0 u)
include hp

lemma pos_D : 0 < D := hp.pos_R.trans_le hp.R_le_D

lemma pos_γa : 0 < γa := γa_pos hp.pos_G hp.γa_eq hp.pos_R

/-- `k R/D ≤ 8√2 + 1 ≤ 12.31376` for `k ≤ K`. -/
lemma kRD_le {k : ℕ} (hk : k ≤ K) : (k : ℝ) * (R / D) ≤ 12.31376 := by
  have hD := hp.pos_D
  have hkK : (k : ℝ) ≤ K := by exact_mod_cast hk
  rw [← mul_div_assoc, div_le_iff₀ hD]
  have := sqrt_two_le
  calc (k : ℝ) * R ≤ K * R := mul_le_mul_of_nonneg_right hkK hp.pos_R.le
    _ ≤ (8 * √2 + 1) * D := hp.K_le
    _ ≤ 12.31376 * D := by nlinarith

/-- `A_k G ≤ 75.82 D²` for `k ≤ K`. -/
lemma wA_G_le {k : ℕ} (hk : k ≤ K) : wA γa k * G ≤ 75.82 * D ^ 2 := by
  have hD := hp.pos_D
  have hG := hp.pos_G
  have hkR : (k : ℝ) * R ≤ 12.31376 * D := by
    have := hp.kRD_le hk
    rwa [← mul_div_assoc, div_le_iff₀ hD] at this
  have hA := wA_le hp.pos_γa k
  calc wA γa k * G ≤ γa * k ^ 2 * G := mul_le_mul_of_nonneg_right hA hG.le
    _ = (k * R) ^ 2 / 2 := by rw [hp.γa_eq]; field_simp
    _ ≤ (12.31376 * D) ^ 2 / 2 := by
        have : 0 ≤ (k : ℝ) * R := mul_nonneg (Nat.cast_nonneg k) hp.pos_R.le
        gcongr
    _ ≤ 75.82 * D ^ 2 := by nlinarith [sq_nonneg D]

/-- `A_K G ≥ 16 D²`. -/
lemma wA_K_ge : 16 * D ^ 2 ≤ wA γa K * G := by
  have hD := hp.pos_D
  have hG := hp.pos_G
  have hA := wA_ge hp.pos_γa K
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hKR : (8 * √2 * D) ^ 2 ≤ (K * R) ^ 2 := by
    have : 0 ≤ 8 * √2 * D := by positivity
    exact pow_le_pow_left₀ this hp.K_ge 2
  calc 16 * D ^ 2 = (8 * √2 * D) ^ 2 / 8 := by rw [mul_pow, mul_pow, h2]; ring
    _ ≤ (K * R) ^ 2 / 8 := by gcongr
    _ = γa * K ^ 2 / 4 * G := by rw [hp.γa_eq]; field_simp; ring
    _ ≤ wA γa K * G := mul_le_mul_of_nonneg_right hA hG.le

/-- `P_0 = |x₀ - u|²/2 ≤ 2.91422 D²`. -/
lemma pot_zero_le : ‖x0 - u‖ ^ 2 / 2 ≤ 2.91422 * D ^ 2 := by
  have hD := hp.pos_D
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs := sqrt_two_le
  have h0 : 0 ≤ ‖x0 - u‖ := norm_nonneg _
  have h1 : ‖x0 - u‖ ^ 2 ≤ ((1 + √2) * D) ^ 2 := pow_le_pow_left₀ h0 hp.start_dist 2
  have h3 : ((1 + √2) * D) ^ 2 = (3 + 2 * √2) * D ^ 2 := by ring_nf; rw [h2]; ring
  rw [h3] at h1
  nlinarith [sq_nonneg D]

/-- `E + (γa/4) Σ |g_j|² ≤ 1.071 G` under the invariant. -/
lemma energy_add_le {k : ℕ} {x xm z : E} {s : ℝ} (hk : k ≤ K) (hI : NInv Φ fs γa G D R x0 u k x xm z s) :
    en Φ fs γa x xm + γa / 4 * s ≤ 1.071 * G := by
  have hG := hp.pos_G
  have h1 := hp.kRD_le hk
  have h2 : (k : ℝ) * (0.0020703 * (R / D) * G) ≤ 0.0020703 * 12.31376 * G := by
    have : (k : ℝ) * (0.0020703 * (R / D) * G) = 0.0020703 * ((k : ℝ) * (R / D)) * G := by ring
    rw [this]; gcongr
  have := hp.start_val
  linarith [hI.1]

lemma energy_le {k : ℕ} {x xm z : E} {s : ℝ} (hk : k ≤ K) (hI : NInv Φ fs γa G D R x0 u k x xm z s) :
    en Φ fs γa x xm ≤ 1.071 * G := by
  have := hp.energy_add_le hk hI
  have : 0 ≤ γa / 4 * s := mul_nonneg (by linarith [hp.pos_γa]) hI.2.2.2
  linarith

lemma en_nonneg (x xm : E) : 0 ≤ en Φ fs γa x xm := by
  have := hp.lower x
  have : 0 ≤ ‖x - xm‖ ^ 2 / (2 * γa) := by have := hp.pos_γa; positivity
  simp only [en]; linarith

/-- `P ≤ 7.83 D²` from the potential bound of the invariant. -/
lemma pot_le_of {k : ℕ} {x z : E} (hk : k ≤ K)
    (hP : po Φ γa u k x z ≤ ‖x0 - u‖ ^ 2 / 2 + wA γa k * (k * (0.0010354 * (R / D) * G) + 0.05196 * G)) :
    po Φ γa u k x z ≤ 7.83 * D ^ 2 := by
  have hG := hp.pos_G
  have hA0 := wA_nonneg hp.pos_γa k
  have h1 := hp.kRD_le hk
  have hc : (k : ℝ) * (0.0010354 * (R / D) * G) + 0.05196 * G ≤ 0.0647097 * G := by
    have : (k : ℝ) * (0.0010354 * (R / D) * G) = 0.0010354 * ((k : ℝ) * (R / D)) * G := by ring
    rw [this]; nlinarith
  have hAG := hp.wA_G_le hk
  have h0 := hp.pot_zero_le
  have : wA γa k * ((k : ℝ) * (0.0010354 * (R / D) * G) + 0.05196 * G) ≤ wA γa k * (0.0647097 * G) :=
    mul_le_mul_of_nonneg_left hc hA0
  nlinarith

/-- `|z - u| ≤ 4.75 D` from the potential bound of the invariant. -/
lemma z_dist_le_of {k : ℕ} {x z : E} (hk : k ≤ K)
    (hP : po Φ γa u k x z ≤ ‖x0 - u‖ ^ 2 / 2 + wA γa k * (k * (0.0010354 * (R / D) * G) + 0.05196 * G)) :
    ‖z - u‖ ≤ 4.75 * D := by
  have hD := hp.pos_D
  have hA0 := wA_nonneg hp.pos_γa k
  have hP' := hp.pot_le_of hk hP
  have hAG := hp.wA_G_le hk
  have hx := hp.lower x
  have hu := hp.comp_val
  -- `|z - u|²/2 = P - A (Φ(x) - Φ(u)) ≤ P + 0.045 A G`
  have h1 : wA γa k * (Φ u - Φ x) ≤ wA γa k * (0.045 * G) :=
    mul_le_mul_of_nonneg_left (by linarith) hA0
  have h2 : ‖z - u‖ ^ 2 ≤ (4.75 * D) ^ 2 := by
    simp only [po] at hP'
    nlinarith
  nlinarith [norm_nonneg (z - u)]

lemma z_dist_le {k : ℕ} {x xm z : E} {s : ℝ} (hk : k ≤ K) (hI : NInv Φ fs γa G D R x0 u k x xm z s) :
    ‖z - u‖ ≤ 4.75 * D := hp.z_dist_le_of hk hI.2.1

/-- `|z| ≤ 5.75 D` under the invariant. -/
lemma z_norm_le {k : ℕ} {x xm z : E} {s : ℝ} (hk : k ≤ K) (hI : NInv Φ fs γa G D R x0 u k x xm z s) :
    ‖z‖ ≤ 5.75 * D :=
  calc ‖z‖ = ‖(z - u) + u‖ := by rw [sub_add_cancel]
    _ ≤ ‖z - u‖ + ‖u‖ := norm_add_le _ _
    _ ≤ 4.75 * D + D := add_le_add (hp.z_dist_le hk hI) hp.u_norm
    _ = 5.75 * D := by ring

/-- `|x - x₋| ≤ 1.035 R` when `E ≤ 1.071 G`. -/
lemma step_norm_le {x xm : E} (hE : en Φ fs γa x xm ≤ 1.071 * G) : ‖x - xm‖ ≤ 1.035 * R := by
  have hγ := hp.pos_γa
  have hG := hp.pos_G
  have hx := hp.lower x
  simp only [en] at hE
  have h1 : ‖x - xm‖ ^ 2 / (2 * γa) ≤ 1.071 * G := by linarith
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : 1.071 * G * (2 * γa) = 1.071 * R ^ 2 := by rw [hp.γa_eq]; field_simp
  rw [h2] at h1
  nlinarith [norm_nonneg (x - xm), hp.pos_R]

/-- `Φ(y) - f⋆ ≤ 2 E` (item (4)), so `≤ 2.142 G` when `E ≤ 1.071 G`, for `y - x = β (x - x₋)` with `|β| ≤ 1`. -/
lemma center_le {x xm y : E} {β : ℝ} (hy : y - x = β • (x - xm)) (hβ : |β| ≤ 1)
    (hE : en Φ fs γa x xm ≤ 1.071 * G) : Φ y - fs ≤ 2.142 * G := by
  have hγ := hp.pos_γa
  have hv := value_mirror_le hp.first hγ hp.lower x y
  have hyx : ‖y - x‖ ^ 2 ≤ ‖x - xm‖ ^ 2 := by
    rw [hy, norm_smul, Real.norm_eq_abs, mul_pow]
    have : |β| ^ 2 ≤ 1 := by nlinarith [abs_nonneg β]
    nlinarith [sq_nonneg ‖x - xm‖]
  have h1 : ‖y - x‖ ^ 2 / (2 * γa) ≤ ‖x - xm‖ ^ 2 / (2 * γa) := by gcongr
  have h2 : 0 ≤ ‖x - xm‖ ^ 2 / (2 * γa) := by positivity
  simp only [en] at hE
  linarith

/-- Item 3, first half: `Φ(x_K) - f⋆ ≤ 0.2919 G`. -/
lemma output_le {x xm z : E} {s : ℝ} (hI : NInv Φ fs γa G D R x0 u K x xm z s) : Φ x - fs ≤ 0.2919 * G := by
  have hG := hp.pos_G
  have hD := hp.pos_D
  have hK := hp.wA_K_ge
  have hA : 0 < wA γa K := by
    by_contra h
    have h' := mul_le_mul_of_nonneg_right (not_lt.mp h) hG.le
    nlinarith [sq_pos_of_pos hD]
  have h0 := hp.pot_zero_le
  have h1 := hp.kRD_le (le_refl K)
  have hc : (K : ℝ) * (0.0010354 * (R / D) * G) + 0.05196 * G ≤ 0.0647097 * G := by
    have : (K : ℝ) * (0.0010354 * (R / D) * G) = 0.0010354 * ((K : ℝ) * (R / D)) * G := by ring
    rw [this]; nlinarith
  have h2 := hI.2.1
  simp only [po] at h2
  -- `A_K (Φ(x_K) - Φ(u)) ≤ P_0 + A_K · 0.0647097 G`
  have h3 : wA γa K * (Φ x - Φ u) ≤ 2.91422 * D ^ 2 + wA γa K * (0.0647097 * G) := by
    have := mul_le_mul_of_nonneg_left hc hA.le
    nlinarith [sq_nonneg ‖z - u‖]
  -- `P_0 ≤ 2.91422 D² ≤ 0.1821388 A_K G`
  have h4 : wA γa K * (Φ x - Φ u) ≤ wA γa K * (0.2468486 * G) := by nlinarith
  have h5 : Φ x - Φ u ≤ 0.2468486 * G := le_of_mul_le_mul_left h4 hA
  linarith [hp.comp_val]

lemma ninv_zero : NInv Φ fs γa G D R x0 u 0 x0 x0 x0 0 := by
  have hD := hp.pos_D
  have hs := Real.sqrt_nonneg 2
  have hd : ‖x0 - u‖ ≤ 4.75 * D := hp.start_dist.trans (by nlinarith [sqrt_two_le])
  simp only [NInv, en, po, sub_self, norm_zero, wA_zero, CharP.cast_eq_zero, zero_mul, add_zero, mul_zero]
  refine ⟨by norm_num, ?_, hd, le_rfl⟩
  have : ‖x0 - u‖ ^ 2 / 2 = 0 + ‖x0 - u‖ ^ 2 / 2 := (zero_add _).symm
  norm_num

variable [FiniteDimensional ℝ E]

/-- The step of the induction (Step 3): from the invariant at stage `k < K` and a good stage `k + 1` at the centre
`y` (`y - x_k = β_{k+1} (x_k - x_{k-1})`, `A_{k+1} y = A_k x_k + a_{k+1} z_k`), with `x_k - x_{k-1}`, `z_k` in the span
`S` and the peel point `ξ` in `S^⊥`, the invariant at stage `k + 1`. -/
lemma ninv_succ {k : ℕ} (hk : k < K) {x xm z y gh ξ : E} {s : ℝ} (S : Submodule ℝ E)
    (hI : NInv Φ fs γa G D R x0 u k x xm z s) (hy : y - x = wβ γa (k + 1) • (x - xm))
    (hyeq : wA γa (k + 1) • y = wA γa k • x + wa γa (k + 1) • z)
    (hΔ : x - xm ∈ S) (hz : z ∈ S) (hξ : ξ ∈ Sᗮ) (hg : StepOK grad G D bS bF u S y gh ξ) :
    NInv Φ fs γa G D R x0 u (k + 1) (y - γa • (gh + ξ)) x (z - wa γa (k + 1) • (gh + ξ))
      (s + ‖gh + ξ‖ ^ 2) := by
  have hγ := hp.pos_γa
  have hG := hp.pos_G
  have hD := hp.pos_D
  have hR := hp.pos_R
  have hkK : k ≤ K := hk.le
  have hE := hp.energy_le hkK hI
  have hzu := hp.z_dist_le hkK hI
  have hzn : ‖z‖ ≤ 5.96 * D := (hp.z_norm_le hkK hI).trans (by linarith)
  have hyv := hp.center_le hy (abs_wβ_le hγ (k + 1)) hE
  -- the energy
  have hst := step_energy_le hp.first hp.lower hp.pos_G hp.pos_R hp.R_le_D hp.γa_eq hp.bS_le S hy
    (abs_wβ_le hγ (k + 1)) hΔ hξ hg.sign hg.span hE
  -- the potential
  have hpt := step_pot_le hp.first hp.lower hp.pos_G hp.pos_R hp.R_le_D hp.γa_eq hp.bS_nonneg hp.bS_le hp.bF_le
    S (wA_nonneg hγ k) (wa_nonneg hγ (k + 1)) (wA_succ k) (wa_sq hγ k) hyeq hz hξ hg.sign hg.span hyv hg.comp
    hg.res hzn
  obtain ⟨hI1, hI2, hI3, hI4⟩ := hI
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  set g := gh + ξ with hgdef
  set x' := y - γa • g with hx'def
  set z' := z - wa γa (k + 1) • g with hz'def
  clear_value x' z'
  have hP' : po Φ γa u (k + 1) x' z' ≤
      ‖x0 - u‖ ^ 2 / 2 + wA γa (k + 1) * ((k + 1 : ℕ) * (0.0010354 * (R / D) * G) + 0.05196 * G) := by
    simp only [po] at hI2 ⊢
    rw [hcast, wA_succ]
    rw [wA_succ] at hpt
    have ha := wa_nonneg hγ (k + 1)
    have hc1 : 0 ≤ 0.0010354 * (R / D) * G := by positivity
    have : 0 ≤ wa γa (k + 1) * k * (0.0010354 * (R / D) * G) := by positivity
    nlinarith
  refine ⟨?_, hP', ?_, by positivity⟩
  · simp only [en] at hI1 hst ⊢
    rw [hcast]
    nlinarith
  · -- `A_{k+1} x' = A_k x + a_{k+1} z'`, a convex combination
    have hz' := hp.z_dist_le_of hk hP'
    have hA0 := wA_nonneg hγ k
    have ha0 := wa_nonneg hγ (k + 1)
    have hA' := wA_pos hγ k
    have esq : wA γa (k + 1) * γa = wa γa (k + 1) * wa γa (k + 1) := by
      rw [← sq, wa_sq hγ k]; ring
    have ecomb : wA γa (k + 1) • (x' - u) = wA γa k • (x - u) + wa γa (k + 1) • (z' - u) := by
      have e1 : wA γa (k + 1) • x' = wA γa k • x + wa γa (k + 1) • z' := by
        rw [hx'def, hz'def]
        simp only [smul_sub, smul_smul, esq, hyeq]
        abel
      rw [smul_sub, e1, smul_sub, smul_sub, wA_succ, add_smul]
      abel
    have hn : wA γa (k + 1) * ‖x' - u‖ ≤ wA γa (k + 1) * (4.75 * D) := by
      calc wA γa (k + 1) * ‖x' - u‖ = ‖wA γa (k + 1) • (x' - u)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hA']
        _ = ‖wA γa k • (x - u) + wa γa (k + 1) • (z' - u)‖ := by rw [ecomb]
        _ ≤ wA γa k * ‖x - u‖ + wa γa (k + 1) * ‖z' - u‖ := by
            refine (norm_add_le _ _).trans (le_of_eq ?_)
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hA0, abs_of_nonneg ha0]
        _ ≤ wA γa k * (4.75 * D) + wa γa (k + 1) * (4.75 * D) := by gcongr
        _ = wA γa (k + 1) * (4.75 * D) := by rw [wA_succ]; ring
    exact le_of_mul_le_mul_left hn hA'

/-- In the middle of the peel of stage `k + 1`, at a point `ξ'` of `S^⊥` for which the sign lemma
holds, the tentative step `ĝ + ξ'` keeps `(γa/4)(Σ_{j ≤ k} |g_j|² + |ĝ + ξ'|²) ≤ 1.071 G`. -/
lemma mid_le {k : ℕ} (hk : k < K) {x xm z y gh ξ' : E} {s : ℝ} (S : Submodule ℝ E)
    (hI : NInv Φ fs γa G D R x0 u k x xm z s) (hy : y - x = wβ γa (k + 1) • (x - xm)) (hΔ : x - xm ∈ S)
    (hξ' : ξ' ∈ Sᗮ) (hsign : ⟪Sᗮ.starProjection (gh - grad y) + ξ', Sᗮ.starProjection gh + ξ'⟫ ≤ 0)
    (hspan : D * ‖S.starProjection (gh - grad y)‖ ≤ bS * G) :
    γa / 4 * (s + ‖gh + ξ'‖ ^ 2) ≤ 1.071 * G := by
  have hγ := hp.pos_γa
  have hG := hp.pos_G
  have hD := hp.pos_D
  have hE := hp.energy_le hk.le hI
  have hst := step_energy_le hp.first hp.lower hp.pos_G hp.pos_R hp.R_le_D hp.γa_eq hp.bS_le S hy
    (abs_wβ_le hγ (k + 1)) hΔ hξ' hsign hspan hE
  have hnew := hp.en_nonneg (y - γa • (gh + ξ')) x
  have h1 := hI.1
  simp only [en] at h1 hst hnew
  have h2 := hp.kRD_le (show k + 1 ≤ K from hk)
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast] at h2
  have h3 : ((k : ℝ) + 1) * (0.0020703 * (R / D) * G) ≤ 0.0020703 * 12.31376 * G := by
    have : ((k : ℝ) + 1) * (0.0020703 * (R / D) * G) = 0.0020703 * (((k : ℝ) + 1) * (R / D)) * G := by ring
    rw [this]; gcongr
  have := hp.start_val
  nlinarith

end PathHyp

/-! ### On sequences -/

variable [FiniteDimensional ℝ E]

end Path

end BcoDim.Oct30.Count
