/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.RunProb

@[expose] public section

/-!
# The run of Theorem 6.2 of the paper whether or not a comparator exists: the energy alone

The energy inequality of Step 3 of Theorem 6.2 of the paper uses the start, the stages and the
oracle, not the comparator (by the sign lemma the peeled part does not enter the energy); the comparator enters only
the potential and the final value. This file runs the induction of the energy alone, from a start of free energy at
most `1.22 G` above `f⋆` (a start of smoothed value at most `ψ⋆ + 1.2 G`, the check of item (a) of Lemma 7.7 of the
paper, with item 3 of Lemma 5.2 of the paper).

* The numbers of one step at the energy `1.3 G`, with `√1.3 ≤ 1.1402` in place of `√1.071`: `prod_err_le13`,
  `half_step_err_le13`, `step_energy_le13` (one step raises the energy by at most
  `-(γa/4)‖g‖² + 0.0022809 (R/D) G`).
* `FreeHyp` (a smooth convex `Φ ≥ f⋆`, `γa = R²/(2G)`, `K R ≤ (8√2 + 1) D`, the start) and `EInv` (the energy and
  `Σ|g|²` of `NInv`): `FreeHyp.energy_le` (at most `1.3 G` through stage `K`: the `K` steps add at most
  `0.0281 G`), `FreeHyp.center_le` (`Φ(y) - f⋆ ≤ 2.6 G`), `FreeHyp.step_norm_le` (`‖x - x₋‖ ≤ 1.1402 R`),
  `FreeHyp.einv_succ` (the step uses only the sign and the span accuracy).
* The machine of RunM.lean: `RCore0` (`RCore` with `EInv` in place of `NInv`), `PGood0` (`PGood` without the
  comparator, the count of the listed points and the residual); the transitions `pgood0_init`, `pgood0_callUpd`,
  `rgood0_finish` (a good peel, stopped or not, gives a good state at stage `k + 1`, with no abort), `rgood0_init`.
* The potential of the failures `fPot`: `min 1 (t p_st + (N_tot - c) δ_L)` at a good state, `0` at a dead state (a
  dead run plays no more), `1` otherwise; so the aborts and the cap of `N_tot` calls need no argument.
  The run is dead, or alive at stage `K` with `EInv`, off an event of probability
  at most `K p_st + N_tot δ_L`.
* The class N3: `fPeelPot_slotN`, `fPot_stageN` (through `PotLeN`), `runM_fPot_leN`, `runM_free_badN`, the stage
  and the oracle asked their bounds under every noise of N3; one transition is stated under one noise sequence
  (`fPeelPot_callN`, `fPot_stage_liveN`), and its Gaussian case keeps the former name.
-/

open MeasureTheory RealInnerProductSpace Submodule
open scoped ENNReal

namespace BcoDim.Oct30.Count

open BcoDim.Oct30

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {m N : ℕ}

attribute [local instance] inhabE

/-! ### The numbers of one step at the energy `1.3 G` -/

section Num

/-- `prod_err_le` at the free energy `2.6 G`: `γa p a ≤ 1.1402 q R` when `γa a² ≤ 2.6 G` (`√1.3 ≤ 1.1402`). -/
lemma prod_err_le13 {γa G R p q a b : ℝ} (hG : 0 < G) (hγa : γa = R ^ 2 / (2 * G)) (hp0 : 0 ≤ p) (hpq : p ≤ q)
    (ha : γa * a ^ 2 ≤ 2.6 * G) (hb : b = γa * p * a) (hR : 0 ≤ R) : b ≤ 1.1402 * q * R := by
  have hγ0 : 0 ≤ γa := by rw [hγa]; positivity
  have hq0 : 0 ≤ q := hp0.trans hpq
  have hsq : b ^ 2 ≤ (1.1402 * q * R) ^ 2 := by
    have e1 : b ^ 2 = γa * p ^ 2 * (γa * a ^ 2) := by rw [hb]; ring
    have e2 : γa * p ^ 2 * (γa * a ^ 2) ≤ γa * q ^ 2 * (2.6 * G) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 hpq 2) hγ0) ha (by positivity)
        (by positivity)
    have e3 : γa * q ^ 2 * (2.6 * G) = 1.3 * q ^ 2 * R ^ 2 := by rw [hγa]; field_simp; ring
    rw [e1]
    nlinarith [sq_nonneg (q * R)]
  have h1 : 0 ≤ 1.1402 * q * R := by positivity
  nlinarith [sq_nonneg (b - 1.1402 * q * R), sq_nonneg (b + 1.1402 * q * R)]

omit [MeasurableSpace E] [BorelSpace E] in
/-- `half_step_err_le` at the centre `Φ(y) - f⋆ ≤ 2.6 G`: `γa ⟪δ, g⟫ ≤ 0.0011407 (R/D) G`. -/
lemma half_step_err_le13 {Φ : E → ℝ} {grad : E → E} {fs γa G D R bS : ℝ}
    (hΦ : FirstOrder Φ grad (1 / (2 * γa))) (hlow : ∀ x, fs ≤ Φ x) (hG : 0 < G) (hR : 0 < R) (hRD : R ≤ D)
    (hγa : γa = R ^ 2 / (2 * G)) (hbS : bS ≤ 0.001) (S : Submodule ℝ E) {y gh ξ : E} (hξ : ξ ∈ Sᗮ)
    (hsign : ⟪Sᗮ.starProjection (gh - grad y) + ξ, Sᗮ.starProjection gh + ξ⟫ ≤ 0)
    (hspan : D * ‖S.starProjection (gh - grad y)‖ ≤ bS * G) (hy : Φ y - fs ≤ 2.6 * G) :
    γa * ⟪gh + ξ - grad y, gh + ξ⟫ ≤ 0.0011407 * (R / D) * G := by
  have hγ := γa_pos hG hγa hR
  have hD : 0 < D := hR.trans_le hRD
  set p := ‖S.starProjection (gh - grad y)‖
  set q := bS * G / D
  have hp0 : 0 ≤ p := norm_nonneg _
  have hpq : p ≤ q := by rw [le_div_iff₀ hD, mul_comm]; exact hspan
  have hqR : q * R ≤ 0.001 * G := by
    have : q * R = bS * G * (R / D) := by simp only [q]; ring
    rw [this]
    have hRD' : R / D ≤ 1 := (div_le_one hD).2 hRD
    calc bS * G * (R / D) ≤ 0.001 * G * 1 := by gcongr
      _ = 0.001 * G := by ring
  have hgy : γa * ‖grad y‖ ^ 2 ≤ 2.6 * G := by
    have := hΦ.sq_norm_le (by positivity) hlow y
    have e : ‖grad y‖ ^ 2 / (2 * (1 / (2 * γa))) = γa * ‖grad y‖ ^ 2 := by field_simp
    rw [e] at this
    linarith
  have h1 := inner_err_g_le S hξ hsign
  have h2 := prod_err_le13 hG hγa hp0 hpq hgy rfl hR.le
  have h3 := sq_err_le hG hγa hp0 hpq hR.le hqR
  have e4 : q * R = bS * (R / D) * G := by simp only [q]; field_simp
  have h5 : bS * (R / D) * G ≤ 0.001 * (R / D) * G := by gcongr
  calc γa * ⟪gh + ξ - grad y, gh + ξ⟫ ≤ γa * (p * (‖grad y‖ + p)) := mul_le_mul_of_nonneg_left h1 hγ.le
    _ = γa * p * ‖grad y‖ + γa * p ^ 2 := by ring
    _ ≤ 1.1402 * q * R + 0.0005 * (q * R) := add_le_add h2 h3
    _ ≤ 0.0011407 * (R / D) * G := by nlinarith

omit [MeasurableSpace E] [BorelSpace E] in
/-- `step_energy_le` at the energy `1.3 G`: one step raises the energy by at most
`-(γa/4)‖g‖² + 0.0022809 (R/D) G`. -/
lemma step_energy_le13 {Φ : E → ℝ} {grad : E → E} {fs γa G D R bS : ℝ}
    (hΦ : FirstOrder Φ grad (1 / (2 * γa))) (hlow : ∀ x, fs ≤ Φ x) (hG : 0 < G) (hR : 0 < R) (hRD : R ≤ D)
    (hγa : γa = R ^ 2 / (2 * G)) (hbS : bS ≤ 0.001) (S : Submodule ℝ E) {xmm xm y gh ξ : E} {β : ℝ}
    (hy : y - xm = β • (xm - xmm)) (hβ : |β| ≤ 1) (hΔ : xm - xmm ∈ S) (hξ : ξ ∈ Sᗮ)
    (hsign : ⟪Sᗮ.starProjection (gh - grad y) + ξ, Sᗮ.starProjection gh + ξ⟫ ≤ 0)
    (hspan : D * ‖S.starProjection (gh - grad y)‖ ≤ bS * G)
    (hE : Φ xm - fs + ‖xm - xmm‖ ^ 2 / (2 * γa) ≤ 1.3 * G) :
    (Φ (y - γa • (gh + ξ)) - fs + ‖y - γa • (gh + ξ) - xm‖ ^ 2 / (2 * γa)) -
      (Φ xm - fs + ‖xm - xmm‖ ^ 2 / (2 * γa)) ≤
      -(γa / 4) * ‖gh + ξ‖ ^ 2 + 0.0022809 * (R / D) * G := by
  have hγ := γa_pos hG hγa hR
  have hD : 0 < D := hR.trans_le hRD
  set Δ := xm - xmm
  set p := ‖S.starProjection (gh - grad y)‖
  set q := bS * G / D
  have hp0 : 0 ≤ p := norm_nonneg _
  have hpq : p ≤ q := by rw [le_div_iff₀ hD, mul_comm]; exact hspan
  have hst := energy_step (g := gh + ξ) hΦ hγ hy
  have hΔsq : ‖Δ‖ ^ 2 ≤ 2 * γa * (1.3 * G) := by
    have hxm : fs ≤ Φ xm := hlow xm
    have : ‖Δ‖ ^ 2 / (2 * γa) ≤ 1.3 * G := by linarith
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have hyx : ‖y - xm‖ ^ 2 ≤ ‖Δ‖ ^ 2 := by
    rw [hy, norm_smul, Real.norm_eq_abs, mul_pow]
    have : |β| ^ 2 ≤ 1 := by nlinarith [abs_nonneg β]
    nlinarith [sq_nonneg ‖Δ‖]
  have hvy := value_mirror_le hΦ hγ hlow xm y
  have hyv : Φ y - fs ≤ 2.6 * G := by
    have : ‖y - xm‖ ^ 2 / (2 * γa) ≤ ‖Δ‖ ^ 2 / (2 * γa) := by gcongr
    have : ‖Δ‖ ^ 2 / (2 * γa) ≥ 0 := by positivity
    linarith
  have he1 := half_step_err_le13 hΦ hlow hG hR hRD hγa hbS S hξ hsign hspan hyv
  have hspan_eq := inner_err_span_eq (gh := gh) (gy := grad y) S hξ hΔ
  have he2 : -β * ⟪gh + ξ - grad y, Δ⟫ ≤ 1.1402 * q * R := by
    rw [hspan_eq]
    have c1 : -β * ⟪S.starProjection (gh - grad y), Δ⟫ ≤ p * ‖Δ‖ := by
      have := abs_real_inner_le_norm (S.starProjection (gh - grad y)) Δ
      calc -β * ⟪S.starProjection (gh - grad y), Δ⟫ ≤ |β| * |⟪S.starProjection (gh - grad y), Δ⟫| := by
            rw [neg_mul, ← abs_mul]; exact neg_le_abs _
        _ ≤ 1 * (p * ‖Δ‖) := mul_le_mul hβ this (abs_nonneg _) zero_le_one
        _ = p * ‖Δ‖ := one_mul _
    have c2 : p * ‖Δ‖ ≤ 1.1402 * q * R := by
      have ha : γa * (‖Δ‖ / γa) ^ 2 ≤ 2.6 * G := by
        rw [div_pow, ← mul_div_assoc, show γa * ‖Δ‖ ^ 2 / γa ^ 2 = ‖Δ‖ ^ 2 / γa by field_simp,
          div_le_iff₀ hγ]
        nlinarith
      exact prod_err_le13 hG hγa hp0 hpq ha (by field_simp) hR.le
    linarith
  have hβ2 : 0 ≤ (1 - β ^ 2) / (2 * γa) * ‖Δ‖ ^ 2 := by
    have : β ^ 2 ≤ 1 := by nlinarith [abs_nonneg β, sq_abs β]
    have : 0 ≤ 1 - β ^ 2 := by linarith
    positivity
  have e4 : 1.1402 * q * R = 1.1402 * bS * (R / D) * G := by simp only [q]; field_simp
  have h5 : bS * (R / D) * G ≤ 0.001 * (R / D) * G := by gcongr
  have hrd : 0 ≤ R / D * G := by positivity
  nlinarith

end Num

/-! ### The energy along a path -/

section Defs

variable (P : OctParams) (Φ : E → ℝ) (grad : E → E) (fs : ℝ) (x0 w0 : E) (Kout : Set E)

/-- The hypotheses of the run whether or not a comparator exists: `Φ` smooth convex at least `f⋆`, `γa = R²/(2G)`,
`K R ≤ (8√2 + 1) D`, and the start at most `1.22 G` above `f⋆`. -/
structure FreeHyp : Prop where
  first : FirstOrder Φ grad (1 / (2 * P.γa))
  lower : ∀ x, fs ≤ Φ x
  pos_G : 0 < P.G
  pos_R : 0 < P.R
  R_le_D : P.R ≤ P.D
  γa_eq : P.γa = P.R ^ 2 / (2 * P.G)
  K_le : (P.K : ℝ) * P.R ≤ (8 * √2 + 1) * P.D
  start_val : Φ x0 - fs ≤ 1.22 * P.G

/-- The invariant of the energy on the data `(k, x_k, x_{k-1}, Σ_{j ≤ k} |g_j|²)`: the energy part of `NInv`, with
the step `0.0022809 (R/D) G`. -/
def EInv (k : ℕ) (x xm : E) (s : ℝ) : Prop :=
  en Φ fs P.γa x xm + P.γa / 4 * s ≤ (Φ x0 - fs) + k * (0.0022809 * (P.R / P.D) * P.G) ∧ 0 ≤ s

/-- The invariant of a state between two stages: `RCore` with `EInv` in place of `NInv`. -/
structure RCore0 (r : RunSt E m) : Prop where
  alive : rdead r = false
  k_le : rk r ≤ P.K
  onfam : OnFam (re r)
  slots : ∀ i : Fin m, rk r + 2 ≤ (i : ℕ) → re r i = 0
  x0_mem : x0 ∈ fspan (re r)
  w0_mem : w0 ∈ fspan (re r)
  dx_mem : rx r - rxm r ∈ fspan (re r)
  mom : P.γa • (rz r - rx r) = (wa P.γa (rk r) - P.γa) • (rx r - rxm r)
  einv : EInv P Φ fs x0 (rk r) (rx r) (rxm r) (rs r)

/-- The invariant inside a peel: `PGood` without the comparator, the count of the listed points and the residual. -/
structure PGood0 (p : PeelSt E m N) : Prop where
  core : RCore0 P Φ fs x0 w0 (pr p)
  k_lt : rk (pr p) < P.K
  y_eq : py p = center P (pr p)
  lead : ∀ q ∈ Kout, -⟪pgh p - grad (py p), q⟫ ≤ 0.0085 * P.G
  span : P.D * ‖(fspan (re (pr p))).starProjection (pgh p - grad (py p))‖ ≤ 0.001 * P.G
  q_mem : ∀ i, pq p i ∈ (fspan (re (pr p)))ᗮ
  q_cut : ∀ i, ⟪-(fspan (re (pr p)))ᗮ.starProjection (pgh p - grad (py p)), pq p i⟫ ≤ P.τ0
  q_zero : ∀ i : Fin N, pj p ≤ (i : ℕ) → pq p i = 0
  j_le : pj p ≤ rcalls (pr p)

end Defs

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma einv_zero {P : OctParams} {Φ : E → ℝ} {fs : ℝ} {x0 : E} : EInv P Φ fs x0 0 x0 x0 0 := by
  refine ⟨?_, le_rfl⟩
  simp [en]

namespace FreeHyp

variable {P : OctParams} {Φ : E → ℝ} {grad : E → E} {fs : ℝ} {x0 : E} (hp : FreeHyp P Φ grad fs x0)
include hp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma pos_D : 0 < P.D := hp.pos_R.trans_le hp.R_le_D

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma pos_γa : 0 < P.γa := γa_pos hp.pos_G hp.γa_eq hp.pos_R

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `k R/D ≤ 8√2 + 1 ≤ 12.31376` for `k ≤ K`. -/
lemma kRD_le {k : ℕ} (hk : k ≤ P.K) : (k : ℝ) * (P.R / P.D) ≤ 12.31376 := by
  have hD := hp.pos_D
  have hkK : (k : ℝ) ≤ P.K := by exact_mod_cast hk
  rw [← mul_div_assoc, div_le_iff₀ hD]
  have := sqrt_two_le
  calc (k : ℝ) * P.R ≤ P.K * P.R := mul_le_mul_of_nonneg_right hkK hp.pos_R.le
    _ ≤ (8 * √2 + 1) * P.D := hp.K_le
    _ ≤ 12.31376 * P.D := by nlinarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The energy and the sum of squares stay below `1.3 G` through stage `K`: `1.22 G + 0.0022809 · 12.31376 G`. -/
lemma energy_add_le {k : ℕ} {x xm : E} {s : ℝ} (hk : k ≤ P.K) (hI : EInv P Φ fs x0 k x xm s) :
    en Φ fs P.γa x xm + P.γa / 4 * s ≤ 1.3 * P.G := by
  have hG := hp.pos_G
  have h1 := hp.kRD_le hk
  have h2 : (k : ℝ) * (0.0022809 * (P.R / P.D) * P.G) ≤ 0.0022809 * 12.31376 * P.G := by
    have : (k : ℝ) * (0.0022809 * (P.R / P.D) * P.G) = 0.0022809 * ((k : ℝ) * (P.R / P.D)) * P.G := by ring
    rw [this]; gcongr
  have := hp.start_val
  linarith [hI.1]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma energy_le {k : ℕ} {x xm : E} {s : ℝ} (hk : k ≤ P.K) (hI : EInv P Φ fs x0 k x xm s) :
    en Φ fs P.γa x xm ≤ 1.3 * P.G := by
  have := hp.energy_add_le hk hI
  have : 0 ≤ P.γa / 4 * s := mul_nonneg (by linarith [hp.pos_γa]) hI.2
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `Φ(y) - f⋆ ≤ 2 E ≤ 2.6 G` for `y - x = β (x - x₋)` with `|β| ≤ 1` (item (4)). -/
lemma center_le {x xm y : E} {β : ℝ} (hy : y - x = β • (x - xm)) (hβ : |β| ≤ 1)
    (hE : en Φ fs P.γa x xm ≤ 1.3 * P.G) : Φ y - fs ≤ 2.6 * P.G := by
  have hγ := hp.pos_γa
  have hv := value_mirror_le hp.first hγ hp.lower x y
  have hyx : ‖y - x‖ ^ 2 ≤ ‖x - xm‖ ^ 2 := by
    rw [hy, norm_smul, Real.norm_eq_abs, mul_pow]
    have : |β| ^ 2 ≤ 1 := by nlinarith [abs_nonneg β]
    nlinarith [sq_nonneg ‖x - xm‖]
  have h1 : ‖y - x‖ ^ 2 / (2 * P.γa) ≤ ‖x - xm‖ ^ 2 / (2 * P.γa) := by gcongr
  have h2 : 0 ≤ ‖x - xm‖ ^ 2 / (2 * P.γa) := by positivity
  simp only [en] at hE
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `‖x - x₋‖ ≤ 1.1402 R` when the energy is at most `1.3 G`. -/
lemma step_norm_le {x xm : E} (hE : en Φ fs P.γa x xm ≤ 1.3 * P.G) : ‖x - xm‖ ≤ 1.1402 * P.R := by
  have hγ := hp.pos_γa
  have hG := hp.pos_G
  have hx := hp.lower x
  simp only [en] at hE
  have h1 : ‖x - xm‖ ^ 2 / (2 * P.γa) ≤ 1.3 * P.G := by linarith
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : 1.3 * P.G * (2 * P.γa) = 1.3 * P.R ^ 2 := by rw [hp.γa_eq]; field_simp
  rw [h2] at h1
  nlinarith [norm_nonneg (x - xm), hp.pos_R]

omit [MeasurableSpace E] [BorelSpace E] in
/-- One step of the energy alone (Step 3): from `EInv` at stage `k < K`, the sign lemma and the span accuracy at the
peel point `ξ ∈ S^⊥`, with `x_k - x_{k-1} ∈ S`, `EInv` at stage `k + 1`. -/
lemma einv_succ {k : ℕ} (hk : k < P.K) {x xm y gh ξ : E} {s : ℝ} (S : Submodule ℝ E)
    (hI : EInv P Φ fs x0 k x xm s) (hy : y - x = wβ P.γa (k + 1) • (x - xm)) (hΔ : x - xm ∈ S) (hξ : ξ ∈ Sᗮ)
    (hsign : ⟪Sᗮ.starProjection (gh - grad y) + ξ, Sᗮ.starProjection gh + ξ⟫ ≤ 0)
    (hspan : P.D * ‖S.starProjection (gh - grad y)‖ ≤ 0.001 * P.G) :
    EInv P Φ fs x0 (k + 1) (y - P.γa • (gh + ξ)) x (s + ‖gh + ξ‖ ^ 2) := by
  have hγ := hp.pos_γa
  have hE := hp.energy_le hk.le hI
  have hst := step_energy_le13 hp.first hp.lower hp.pos_G hp.pos_R hp.R_le_D hp.γa_eq le_rfl S hy
    (abs_wβ_le hγ (k + 1)) hΔ hξ hsign hspan hE
  obtain ⟨hI1, hI2⟩ := hI
  refine ⟨?_, by positivity⟩
  simp only [en] at hI1 ⊢
  push_cast
  linarith

end FreeHyp

/-! ### The transitions -/

section Path

variable {P : OctParams} {Φ : E → ℝ} {grad : E → E} {fs : ℝ} {x0 w0 : E} {Kout : Set E}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The sign lemma at the point of a good peel. -/
lemma sign_of_pgood0 (hG : 0 < P.G) {p : PeelSt E m N} (h : PGood0 P Φ grad fs x0 w0 Kout p) :
    ⟪(fspan (re (pr p)))ᗮ.starProjection (pgh p - grad (py p)) + peelPoint P p,
      (fspan (re (pr p)))ᗮ.starProjection (pgh p) + peelPoint P p⟫ ≤ 0 := by
  set S := fspan (re (pr p))
  have hc : -Sᗮ.starProjection (pgh p - grad (py p)) ∈ polyh (pq p) P.τ0 := fun i => h.q_cut i
  have hθ : theta p = -Sᗮ.starProjection (pgh p) := by rw [theta, perp_eq h.core.onfam]
  have hv := inner_sub_cproj_le (projOK_polyh (pq p) (τ0_pos hG).le) (theta p) hc
  rw [← peelPoint, hθ] at hv
  have e1 : Sᗮ.starProjection (pgh p - grad (py p)) + peelPoint P p =
      -(-Sᗮ.starProjection (pgh p - grad (py p)) - peelPoint P p) := by abel
  have e2 : Sᗮ.starProjection (pgh p) + peelPoint P p = -(-Sᗮ.starProjection (pgh p) - peelPoint P p) := by abel
  rw [e1, e2, inner_neg_neg]
  exact hv

omit [MeasurableSpace E] [BorelSpace E] in
lemma peelPoint_mem0 (hG : 0 < P.G) {p : PeelSt E m N} (h : PGood0 P Φ grad fs x0 w0 Kout p) :
    peelPoint P p ∈ (fspan (re (pr p)))ᗮ :=
  cproj_polyh_mem _ h.q_mem (τ0_pos hG).le (theta_mem h.core.onfam)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The calls do not enter `RCore0`. -/
lemma RCore0.setCalls {r : RunSt E m} (h : RCore0 P Φ fs x0 w0 r) (c : ℕ) :
    RCore0 P Φ fs x0 w0 (((r.1, (rk r, c, rdead r)) : RunSt E m)) :=
  ⟨h.alive, h.k_le, h.onfam, h.slots, h.x0_mem, h.w0_mem, h.dx_mem, h.mom, h.einv⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- A good stage starts a good peel. -/
lemma pgood0_init (hG : 0 < P.G) {r : RunSt E m} {xb : E} (hr : RCore0 P Φ fs x0 w0 r) (hk : rk r < P.K)
    (hs : SGood P grad Kout (center P r) (fspan (re r)) xb) :
    PGood0 P Φ grad fs x0 w0 Kout (peelInit (N := N) P (r, xb)) := by
  have hpr : pr (peelInit (N := N) P (r, xb)) = r := pr_peelInit hr.alive hs.2.2
  have hpy : py (peelInit (N := N) P (r, xb)) = center P r := rfl
  have hgh : pgh (peelInit (N := N) P (r, xb)) = -(P.γ⁻¹ • xb) := rfl
  have hq : pq (peelInit (N := N) P (r, xb)) = fun _ => 0 := rfl
  have hj : pj (peelInit (N := N) P (r, xb)) = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpr]; exact hr
  · rw [hpr]; exact hk
  · rw [hpy, hpr]
  · intro q hq'
    rw [hgh, hpy]
    exact (neg_le_abs _).trans (hs.1 q hq')
  · rw [hgh, hpy, hpr]; exact hs.2.1
  · intro i; rw [hq]; exact zero_mem _
  · intro i; rw [hq]; simp only [inner_zero_right]; exact (τ0_pos hG).le
  · intro i _; rw [hq]
  · rw [hj]; exact Nat.zero_le _

omit [MeasurableSpace E] [BorelSpace E] in
lemma pgood0_setDone {p : PeelSt E m N} (h : PGood0 P Φ grad fs x0 w0 Kout p) :
    PGood0 P Φ grad fs x0 w0 Kout (setDone p) :=
  ⟨h.core, h.k_lt, h.y_eq, h.lead, h.span, h.q_mem, h.q_cut, h.q_zero, h.j_le⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- An answer of the oracle in `K_out` (or a stop) keeps the peel good: the new normal is cut at `τ₀`
(`lead_err_le`, `0.0105 G ≤ τ₀`). -/
lemma pgood0_callUpd (hG : 0 < P.G) (hD : 0 < P.D) {p : PeelSt E m N} (h : PGood0 P Φ grad fs x0 w0 Kout p)
    {o : Bool × E} (ho : o.1 = true → o.2 ∈ Kout) (hb : o.1 = true → ‖o.2‖ ≤ 2 * P.D) :
    PGood0 P Φ grad fs x0 w0 Kout (callUpd (p, o)) := by
  obtain ⟨b, x⟩ := o
  cases b with
  | false =>
    exact ⟨h.core.setCalls _, h.k_lt, h.y_eq, h.lead, h.span, h.q_mem, h.q_cut, h.q_zero,
      h.j_le.trans (Nat.le_succ _)⟩
  | true =>
    have hxn : ‖x‖ ≤ 2 * P.D := hb rfl
    have hxK : x ∈ Kout := ho rfl
    set S := fspan (re (pr p)) with hSdef
    set e := pgh p - grad (py p) with hedef
    set n := perp (re (pr p)) x with hndef
    have hn : n = Sᗮ.starProjection x := perp_eq h.core.onfam x
    have hnS : n ∈ Sᗮ := perp_mem h.core.onfam x
    have hcut_new : ⟪-Sᗮ.starProjection e, n⟫ ≤ P.τ0 := by
      have hm : -Sᗮ.starProjection e ∈ Sᗮ := neg_mem (starProjection_apply_mem _ _)
      rw [hn, inner_starProjection_of_mem Sᗮ hm x]
      have := lead_err_le S (cp := 2) hD (h.lead x hxK) h.span hxn
      unfold OctParams.τ0
      linarith
    refine ⟨h.core.setCalls _, h.k_lt, h.y_eq, h.lead, h.span, ?_, ?_, ?_, ?_⟩
    · intro i
      show (if pj p = (i : ℕ) then n else pq p i) ∈ Sᗮ
      split_ifs
      · exact hnS
      · exact h.q_mem i
    · intro i
      show ⟪-Sᗮ.starProjection e, if pj p = (i : ℕ) then n else pq p i⟫ ≤ P.τ0
      split_ifs
      · exact hcut_new
      · exact h.q_cut i
    · intro i hi
      show (if pj p = (i : ℕ) then n else pq p i) = 0
      have hi' : pj p + 1 ≤ (i : ℕ) := hi
      rw [ite_eq_right (by omega)]
      exact h.q_zero i (by omega)
    · exact Nat.succ_le_succ h.j_le

omit [MeasurableSpace E] [BorelSpace E] in
/-- A good peel, stopped or not, gives a good state at stage `k + 1`, with no abort (`einv_succ`, `step_norm_le`:
the step is at most `1.1402 R ≤ 3√2 R`). -/
lemma rgood0_finish (hp : FreeHyp P Φ grad fs x0) (hm : P.K + 2 ≤ m) {p : PeelSt E m N}
    (h : PGood0 P Φ grad fs x0 w0 Kout p) :
    RCore0 P Φ fs x0 w0 (finish P p) ∧ rk (finish P p) = rk (pr p) + 1 := by
  have hG := hp.pos_G
  have hR := hp.pos_R
  have hγ := hp.pos_γa
  set r := pr p with hrdef
  set k := rk r with hkdef
  set S := fspan (re r) with hSdef
  set ξ := peelPoint P p with hξdef
  set g := pgh p + ξ with hgdef
  set v := perp (re r) (pgh p) + ξ with hvdef
  have hy : py p - rx r = wβ P.γa (k + 1) • (rx r - rxm r) := by
    rw [h.y_eq]; exact center_sub_x hγ h.core.mom
  have hyeq : wA P.γa (k + 1) • py p = wA P.γa k • rx r + wa P.γa (k + 1) • rz r := by
    rw [h.y_eq]; exact center_eq hγ r
  have hξmem : ξ ∈ Sᗮ := peelPoint_mem0 hG h
  have hI := hp.einv_succ h.k_lt S h.core.einv hy h.core.dx_mem hξmem (sign_of_pgood0 hG h) h.span
  have hE := hp.energy_le (Nat.succ_le_of_lt h.k_lt) hI
  have hstepn := hp.step_norm_le hE
  have hs2 : (1 : ℝ) ≤ √2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hfin : finish P p = stepNext P p := by
    rw [finish, ite_eq_right (by rw [h.core.alive]; exact Bool.false_ne_true), ite_eq_right]
    show ¬ 3 * √2 * P.R < ‖py p - P.γa • g - rx r‖
    exact not_lt.mpr (hstepn.trans (by nlinarith))
  rw [hfin]
  refine ⟨?_, rfl⟩
  have hkK : k < P.K := h.k_lt
  have hk2 : k + 2 < m := by omega
  have hslot : re r ⟨k + 2, hk2⟩ = 0 := h.core.slots ⟨k + 2, hk2⟩ le_rfl
  have hre : re (stepNext P p) = gsAdd (re r) ⟨k + 2, hk2⟩ v := gsAddN_eq (re r) hk2 v
  have hspan : fspan (re (stepNext P p)) = S ⊔ (ℝ ∙ v) := by rw [hre, fspan_gsAdd hslot]
  have hg : g ∈ S ⊔ (ℝ ∙ v) := by
    have e1 : g = fproj (re r) (pgh p) + v := by
      rw [hgdef, hvdef, ← add_assoc, fproj_add_perp]
    rw [e1]
    exact add_mem (mem_sup_left (fproj_mem _ _)) (mem_sup_right (mem_span_singleton_self v))
  have hSle : S ≤ S ⊔ (ℝ ∙ v) := le_sup_left
  refine ⟨rfl, Nat.succ_le_of_lt h.k_lt, ?_, ?_, ?_, ?_, ?_, ?_, hI⟩
  · rw [hre]; exact h.core.onfam.gsAdd _ v
  · intro i hi
    show gsAddN (re r) (k + 2) v i = 0
    have hi' : k + 1 + 2 ≤ (i : ℕ) := hi
    simp only [gsAddN]
    rw [ite_eq_right (by omega)]
    exact h.core.slots i (show k + 2 ≤ (i : ℕ) by omega)
  · rw [hspan]; exact hSle h.core.x0_mem
  · rw [hspan]; exact hSle h.core.w0_mem
  · rw [hspan]
    show py p - P.γa • g - rx r ∈ S ⊔ (ℝ ∙ v)
    have e1 : py p - P.γa • g - rx r = (py p - rx r) - P.γa • g := by abel
    rw [e1, hy]
    exact sub_mem (hSle (smul_mem _ _ h.core.dx_mem)) (smul_mem _ _ hg)
  · show P.γa • (rz r - wa P.γa (k + 1) • g - (py p - P.γa • g)) =
      (wa P.γa (k + 1) - P.γa) • (py p - P.γa • g - rx r)
    exact momentum (wa_succ_pos hγ k).ne' (wA_succ k) (by rw [wa_sq hγ k]) hyeq

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The state at the start is good: the span of `x₀` and `w₀` in the slots `0` and `1`. -/
lemma rgood0_init (hm : 2 ≤ m) : RCore0 P Φ fs x0 w0 (initRun (m := m) w0 x0) := by
  have h0 : (0 : ℕ) < m := by omega
  have h1 : (1 : ℕ) < m := by omega
  have hz : OnFam (fun _ : Fin m => (0 : E)) := ⟨fun _ _ _ => inner_zero_left _, fun _ => Or.inl rfl⟩
  set e1 : Fin m → E := gsAddN (fun _ => 0) 0 x0 with he1
  have he1' : e1 = gsAdd (fun _ => 0) ⟨0, h0⟩ x0 := gsAddN_eq _ h0 x0
  have hspan0 : span0 (m := m) x0 w0 = gsAdd e1 ⟨1, h1⟩ w0 := gsAddN_eq _ h1 w0
  have he1z : e1 ⟨1, h1⟩ = 0 := by rw [he1]; simp [gsAddN]
  have hS : fspan (span0 (m := m) x0 w0) = (fspan (fun _ : Fin m => (0 : E)) ⊔ (ℝ ∙ x0)) ⊔ (ℝ ∙ w0) := by
    rw [hspan0, fspan_gsAdd he1z, he1', fspan_gsAdd rfl]
  have hx0 : x0 ∈ fspan (span0 (m := m) x0 w0) := by
    rw [hS]; exact mem_sup_left (mem_sup_right (mem_span_singleton_self x0))
  refine ⟨rfl, Nat.zero_le _, ?_, ?_, hx0, ?_, ?_, ?_, einv_zero⟩
  · show OnFam (span0 x0 w0)
    rw [hspan0, he1']
    exact (hz.gsAdd _ x0).gsAdd _ w0
  · intro i hi
    have hi' : 2 ≤ (i : ℕ) := hi
    show span0 x0 w0 i = 0
    simp only [span0, gsAddN]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · show w0 ∈ fspan (span0 (m := m) x0 w0)
    rw [hS]; exact mem_sup_right (mem_span_singleton_self w0)
  · show x0 - x0 ∈ fspan (span0 (m := m) x0 w0)
    rw [sub_self]; exact zero_mem _
  · show P.γa • (x0 - x0) = (wa P.γa 0 - P.γa) • (x0 - x0)
    simp only [sub_self, smul_zero]

end Path

/-! ### The potential of the failures -/

section Pots

variable (P : OctParams) (Φ : E → ℝ) (grad : E → E) (fs : ℝ) (x0 w0 : E) (Kout : Set E) (pst δL : ℝ≥0∞)

/-- A good state with `t` stages left. -/
def RGood0T (t : ℕ) (r : RunSt E m) : Prop := RCore0 P Φ fs x0 w0 r ∧ P.K ≤ rk r + t

/-- A good peel of a stage with `t` stages left after it. -/
def PGood0T (t : ℕ) (p : PeelSt E m N) : Prop := PGood0 P Φ grad fs x0 w0 Kout p ∧ P.K ≤ rk (pr p) + 1 + t

open Classical in
/-- The potential of the failures with `t` stages left: `min 1 (t p_st + (N_tot - c) δ_L)` at a good state, `0` at a
dead state, `1` otherwise. -/
noncomputable def fPot (t : ℕ) (r : RunSt E m) : ℝ≥0∞ :=
  if RGood0T P Φ fs x0 w0 t r then min 1 (budget P pst δL t (rcalls r)) else if rdead r = true then 0 else 1

open Classical in
/-- The same inside a peel, with `t` stages left after the stage. -/
noncomputable def fPeelPot (t : ℕ) (p : PeelSt E m N) : ℝ≥0∞ :=
  if PGood0T P Φ grad fs x0 w0 Kout t p then min 1 (budget P pst δL t (rcalls (pr p)))
  else if rdead (pr p) = true then 0 else 1

/-- The end of a good run: stage `K` with `EInv`. -/
def EndFree (r : RunSt E m) : Prop := rk r = P.K ∧ EInv P Φ fs x0 P.K (rx r) (rxm r) (rs r)

end Pots

section PotPath

variable {P : OctParams} {Φ : E → ℝ} {grad : E → E} {fs : ℝ} {x0 w0 : E} {Kout : Set E} {pst δL : ℝ≥0∞}
  {ℓ : E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma fPot_le_one (t : ℕ) (r : RunSt E m) : fPot P Φ fs x0 w0 pst δL t r ≤ 1 := by
  unfold fPot; split_ifs
  · exact min_le_left _ _
  · exact zero_le
  · exact le_rfl

omit [MeasurableSpace E] [BorelSpace E] in
lemma fPeelPot_le_one (t : ℕ) (p : PeelSt E m N) : fPeelPot P Φ grad fs x0 w0 Kout pst δL t p ≤ 1 := by
  unfold fPeelPot; split_ifs
  · exact min_le_left _ _
  · exact zero_le
  · exact le_rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma fPot_of {t : ℕ} {r : RunSt E m} (h : RGood0T P Φ fs x0 w0 t r) :
    fPot P Φ fs x0 w0 pst δL t r = min 1 (budget P pst δL t (rcalls r)) := by
  unfold fPot; rw [ite_eq_left h]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma fPot_dead {t : ℕ} {r : RunSt E m} (hd : rdead r = true) : fPot P Φ fs x0 w0 pst δL t r = 0 := by
  have hg : ¬ RGood0T P Φ fs x0 w0 t r := fun h => by rw [h.1.alive] at hd; exact absurd hd Bool.false_ne_true
  unfold fPot; rw [ite_eq_right hg, ite_eq_left hd]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma fPot_bad {t : ℕ} {r : RunSt E m} (hg : ¬ RGood0T P Φ fs x0 w0 t r) (hal : rdead r = false) :
    fPot P Φ fs x0 w0 pst δL t r = 1 := by
  unfold fPot; rw [ite_eq_right hg, ite_eq_right (by rw [hal]; exact Bool.false_ne_true)]

omit [MeasurableSpace E] [BorelSpace E] in
lemma fPeelPot_of {t : ℕ} {p : PeelSt E m N} (h : PGood0T P Φ grad fs x0 w0 Kout t p) :
    fPeelPot P Φ grad fs x0 w0 Kout pst δL t p = min 1 (budget P pst δL t (rcalls (pr p))) := by
  unfold fPeelPot; rw [ite_eq_left h]

omit [MeasurableSpace E] [BorelSpace E] in
lemma fPeelPot_dead {t : ℕ} {p : PeelSt E m N} (hd : rdead (pr p) = true) :
    fPeelPot P Φ grad fs x0 w0 Kout pst δL t p = 0 := by
  have hg : ¬ PGood0T P Φ grad fs x0 w0 Kout t p := fun h => by
    rw [h.1.core.alive] at hd; exact absurd hd Bool.false_ne_true
  unfold fPeelPot; rw [ite_eq_right hg, ite_eq_left hd]

omit [MeasurableSpace E] [BorelSpace E] in
lemma fPeelPot_bad {t : ℕ} {p : PeelSt E m N} (hg : ¬ PGood0T P Φ grad fs x0 w0 Kout t p)
    (hal : rdead (pr p) = false) : fPeelPot P Φ grad fs x0 w0 Kout pst δL t p = 1 := by
  unfold fPeelPot; rw [ite_eq_right hg, ite_eq_right (by rw [hal]; exact Bool.false_ne_true)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A skipped stage: nothing happens. -/
lemma fPot_skip_le {r : RunSt E m} (hr : rdead r = true ∨ P.K ≤ rk r) (t : ℕ) :
    fPot P Φ fs x0 w0 pst δL t r ≤ fPot P Φ fs x0 w0 pst δL (t + 1) r := by
  by_cases hg : RGood0T P Φ fs x0 w0 (t + 1) r
  · obtain ⟨h, hK⟩ := hg
    have hkK : P.K ≤ rk r := by
      rcases hr with hd | hk
      · rw [h.alive] at hd; exact absurd hd Bool.false_ne_true
      · exact hk
    rw [fPot_of (t := t) ⟨h, by omega⟩, fPot_of ⟨h, hK⟩]
    exact min_le_min_left _ (budget_mono (Nat.le_succ t) _)
  · by_cases hd : rdead r = true
    · rw [fPot_dead hd]; exact zero_le
    · rw [fPot_bad hg (by simpa using hd)]; exact fPot_le_one t r

omit [MeasurableSpace E] [BorelSpace E] in
/-- The step after the peel: a good peel gives a good state, a dead peel a dead state. -/
lemma fPot_finish (hp : FreeHyp P Φ grad fs x0) (hm : P.K + 2 ≤ m) (t : ℕ) (p : PeelSt E m N) :
    fPot P Φ fs x0 w0 pst δL t (finish P p) ≤ fPeelPot P Φ grad fs x0 w0 Kout pst δL t p := by
  by_cases hg : PGood0T P Φ grad fs x0 w0 Kout t p
  · obtain ⟨h, hK⟩ := hg
    obtain ⟨hr, hk⟩ := rgood0_finish hp hm h
    rw [fPeelPot_of ⟨h, hK⟩, fPot_of (t := t) ⟨hr, by omega⟩, rcalls_finish]
  · by_cases hd : rdead (pr p) = true
    · have hf : finish P p = pr p := by unfold finish; rw [ite_eq_left hd]
      rw [fPeelPot_dead hd, hf, fPot_dead hd]
    · rw [fPeelPot_bad hg (by simpa using hd)]; exact fPot_le_one t _

omit [MeasurableSpace E] [BorelSpace E] in
/-- A small point: the peel stops. -/
lemma fPeelPot_setDone_le {p : PeelSt E m N} (hdd : ¬ (rdead (pr p) = true ∨ pdone p = true)) (t : ℕ) :
    fPeelPot P Φ grad fs x0 w0 Kout pst δL t (setDone p) ≤ fPeelPot P Φ grad fs x0 w0 Kout pst δL t p := by
  by_cases hg : PGood0T P Φ grad fs x0 w0 Kout t p
  · obtain ⟨h, hK⟩ := hg
    rw [fPeelPot_of ⟨h, hK⟩, fPeelPot_of (p := setDone p) ⟨pgood0_setDone h, hK⟩]
    rfl
  · rw [fPeelPot_bad hg (by simpa using (not_or.mp hdd).1)]; exact fPeelPot_le_one t _

omit [MeasurableSpace E] [BorelSpace E] in
/-- The cap: the run dies. -/
lemma fPeelPot_setDead_le {p : PeelSt E m N} (t : ℕ) :
    fPeelPot P Φ grad fs x0 w0 Kout pst δL t (setDead p) ≤ fPeelPot P Φ grad fs x0 w0 Kout pst δL t p := by
  rw [fPeelPot_dead (p := setDead p) rfl]; exact zero_le

omit [BorelSpace E] in
/-- A call of the oracle below the cap spends `δ_L` of the bound. -/
lemma fPeelPot_callN (hp : FreeHyp P Φ grad fs x0) (O : Machine E E (Bool × E)) {Dir : Set E} (Nz : NoiseSeq)
    (hO : ∀ g ∈ Dir, O.olawN Nz ℓ g {o | ¬ (o.1 = true → o.2 ∈ Kout)} ≤ δL)
    (hOb : ∀ g, O.olawN Nz ℓ g {o | ¬ (o.1 = true → ‖o.2‖ ≤ 2 * P.D ∧ P.τ1 - P.τ0 / 8 < ⟪g, o.2⟫)} = 0)
    (hDir : ∀ g : E, ⟪x0, g⟫ = 0 → ⟪w0, g⟫ = 0 → g ∈ Dir) {p : PeelSt E m N}
    (hdd : ¬ (rdead (pr p) = true ∨ pdone p = true)) (hc : rcalls (pr p) < P.Ntot) (t : ℕ) :
    ∫⁻ o, fPeelPot P Φ grad fs x0 w0 Kout pst δL t (callUpd (p, o)) ∂(O.olawN Nz ℓ (peelPoint P p)) ≤
      fPeelPot P Φ grad fs x0 w0 Kout pst δL t p := by
  have hG := hp.pos_G
  by_cases hg : PGood0T P Φ grad fs x0 w0 Kout t p
  · obtain ⟨h, hK⟩ := hg
    have hξ := peelPoint_mem0 hG h
    have hdir : peelPoint P p ∈ Dir :=
      hDir _ (inner_right_of_mem_orthogonal h.core.x0_mem hξ) (inner_right_of_mem_orthogonal h.core.w0_mem hξ)
    set A : Set (Bool × E) := {o | ¬ (o.1 = true → o.2 ∈ Kout)} ∪
      {o | ¬ (o.1 = true → ‖o.2‖ ≤ 2 * P.D ∧ P.τ1 - P.τ0 / 8 < ⟪peelPoint P p, o.2⟫)} with hA
    have hμA : O.olawN Nz ℓ (peelPoint P p) A ≤ δL := by
      refine (measure_union_le _ _).trans ?_
      rw [hOb (peelPoint P p), add_zero]
      exact hO _ hdir
    have hoff : ∀ o, o ∉ A → fPeelPot P Φ grad fs x0 w0 Kout pst δL t (callUpd (p, o)) ≤
        budget P pst δL t (rcalls (pr p) + 1) := by
      intro o ho
      simp only [hA, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at ho
      have h' := pgood0_callUpd hG hp.pos_D h ho.1 (fun h1 => (ho.2 h1).1)
      have hK' : P.K ≤ rk (pr (callUpd (p, o))) + 1 + t := by rw [rk_callUpd]; exact hK
      rw [fPeelPot_of ⟨h', hK'⟩, rcalls_callUpd]
      exact min_le_right _ _
    calc ∫⁻ o, fPeelPot P Φ grad fs x0 w0 Kout pst δL t (callUpd (p, o)) ∂(O.olawN Nz ℓ (peelPoint P p))
        ≤ min 1 (δL + budget P pst δL t (rcalls (pr p) + 1)) :=
          lintegral_le_min _ (fun o => fPeelPot_le_one t _) hoff hμA
      _ = fPeelPot P Φ grad fs x0 w0 Kout pst δL t p := by
          rw [budget_call hc, fPeelPot_of ⟨h, hK⟩]
  · rw [fPeelPot_bad hg (by simpa using (not_or.mp hdd).1)]
    exact lintegral_le_one _ fun o => fPeelPot_le_one t _

omit [BorelSpace E] in
/-- A live stage spends `p_st` of the bound, then its peel starts good. -/
lemma fPot_stage_liveN (hG : 0 < P.G) (St : Machine E E E) (Nz : NoiseSeq)
    (hSt : ∀ r : RunSt E m, RCore0 P Φ fs x0 w0 r → rk r < P.K →
      St.olawN Nz ℓ (center P r) {xb | ¬ SGood P grad Kout (center P r) (fspan (re r)) xb} ≤ pst)
    {r : RunSt E m} (hr : ¬ (rdead r = true ∨ P.K ≤ rk r)) (t : ℕ) :
    ∫⁻ xb, fPeelPot P Φ grad fs x0 w0 Kout pst δL t (peelInit (N := N) P (r, xb)) ∂(St.olawN Nz ℓ (center P r)) ≤
      fPot P Φ fs x0 w0 pst δL (t + 1) r := by
  by_cases hg : RGood0T P Φ fs x0 w0 (t + 1) r
  · obtain ⟨h, hK⟩ := hg
    have hkK : rk r < P.K := Nat.lt_of_not_le (not_or.mp hr).2
    have hoff : ∀ xb, xb ∉ {xb | ¬ SGood P grad Kout (center P r) (fspan (re r)) xb} →
        fPeelPot P Φ grad fs x0 w0 Kout pst δL t (peelInit (N := N) P (r, xb)) ≤
          budget P pst δL t (rcalls r) := by
      intro xb hxb
      simp only [Set.mem_ofPred_eq, not_not] at hxb
      have h' := pgood0_init (N := N) hG h hkK hxb
      have hpr := pr_peelInit (N := N) (P := P) h.alive hxb.2.2
      have hK' : P.K ≤ rk (pr (peelInit (N := N) P (r, xb))) + 1 + t := by rw [hpr]; omega
      rw [fPeelPot_of ⟨h', hK'⟩, hpr]
      exact min_le_right _ _
    calc ∫⁻ xb, fPeelPot P Φ grad fs x0 w0 Kout pst δL t (peelInit (N := N) P (r, xb)) ∂(St.olawN Nz ℓ (center P r))
        ≤ min 1 (pst + budget P pst δL t (rcalls r)) :=
          lintegral_le_min _ (fun xb => fPeelPot_le_one t _) hoff (hSt r h hkK)
      _ = fPot P Φ fs x0 w0 pst δL (t + 1) r := by rw [budget_succ, fPot_of ⟨h, hK⟩]
  · rw [fPot_bad hg (by simpa using (not_or.mp hr).1)]
    exact lintegral_le_one _ fun xb => fPeelPot_le_one t _

variable (hp : FreeHyp P Φ grad fs x0) (hℓ : Measurable ℓ) (O : Machine E E (Bool × E)) (hτ : 0 < P.τ0)
  {Dir : Set E}
include hp hℓ

/-- One slot of the peel under the class N3, as a potential of bill `0`. -/
lemma fPeelPot_slotN (hO : ∀ Nz ∈ noiseN3, ∀ g ∈ Dir, O.olawN Nz ℓ g {o | ¬ (o.1 = true → o.2 ∈ Kout)} ≤ δL)
    (hOb : ∀ Nz ∈ noiseN3, ∀ g,
      O.olawN Nz ℓ g {o | ¬ (o.1 = true → ‖o.2‖ ≤ 2 * P.D ∧ P.τ1 - P.τ0 / 8 < ⟪g, o.2⟫)} = 0)
    (hDir : ∀ g : E, ⟪x0, g⟫ = 0 → ⟪w0, g⟫ = 0 → g ∈ Dir) (t : ℕ) :
    PotLeN (slotM (m := m) (N := N) P O hτ) ℓ (fun _ => 0)
      (fPeelPot P Φ grad fs x0 w0 Kout pst δL t) (fPeelPot P Φ grad fs x0 w0 Kout pst δL t) := by
  have hb : Measurable fun _ : E => (0 : ℝ≥0∞) := measurable_const
  unfold slotM callM
  refine PotLeN.condM' hℓ hb measurableSet_deadOrDone
    (potLeN_pure _ fun p => le_potOn fun _ => le_rfl)
    (PotLeN.condM' hℓ hb (measurableSet_small P hτ) (potLeN_pure _ fun p => le_potOn fun _ => le_potOn fun hdd =>
        fPeelPot_setDone_le hdd t)
      (PotLeN.condM' hℓ hb (measurableSet_cap P)
        (potLeN_pure _ fun p => le_potOn fun _ => le_potOn fun _ => le_potOn fun _ => fPeelPot_setDead_le t)
        (PotLeN.bind hℓ hb (fun Nz hNz p => le_potOn fun hc' => le_potOn fun _ => le_potOn fun hdd => ?_)
          (potLeN_pure _ fun _ => le_rfl))))
  rw [rp_ecostN_zero, zero_add, Machine.olawN_comap]
  exact fPeelPot_callN hp O Nz (hO Nz hNz) (hOb Nz hNz) hDir hdd (Nat.lt_of_not_le hc') t

/-- One stage under the class N3, as a potential of bill `0`. -/
lemma fPot_stageN (hm : P.K + 2 ≤ m) (St : Machine E E E)
    (hSt : ∀ Nz ∈ noiseN3, ∀ r : RunSt E m, RCore0 P Φ fs x0 w0 r → rk r < P.K →
      St.olawN Nz ℓ (center P r) {xb | ¬ SGood P grad Kout (center P r) (fspan (re r)) xb} ≤ pst)
    (hO : ∀ Nz ∈ noiseN3, ∀ g ∈ Dir, O.olawN Nz ℓ g {o | ¬ (o.1 = true → o.2 ∈ Kout)} ≤ δL)
    (hOb : ∀ Nz ∈ noiseN3, ∀ g,
      O.olawN Nz ℓ g {o | ¬ (o.1 = true → ‖o.2‖ ≤ 2 * P.D ∧ P.τ1 - P.τ0 / 8 < ⟪g, o.2⟫)} = 0)
    (hDir : ∀ g : E, ⟪x0, g⟫ = 0 → ⟪w0, g⟫ = 0 → g ∈ Dir) (t : ℕ) :
    PotLeN (stageM (m := m) (N := N) P St O hτ) ℓ (fun _ => 0)
      (fPot P Φ fs x0 w0 pst δL (t + 1)) (fPot P Φ fs x0 w0 pst δL t) := by
  have hb : Measurable fun _ : E => (0 : ℝ≥0∞) := measurable_const
  have hpeel : PotLeN (iterM (slotM (m := m) (N := N) P O hτ) N) ℓ (fun _ => 0)
      (fPeelPot P Φ grad fs x0 w0 Kout pst δL t) (fPeelPot P Φ grad fs x0 w0 Kout pst δL t) :=
    PotLeN.iterM hℓ hb (fPeelPot_slotN hp hℓ O hτ hO hOb hDir t) N
  unfold stageM liveStage
  refine PotLeN.condM' hℓ hb (measurableSet_skip P)
    (potLeN_pure _ fun r => le_potOn fun hr => fPot_skip_le hr t)
    (PotLeN.bind hℓ hb (fun Nz hNz r => le_potOn fun hr => ?_)
      (PotLeN.andThen hℓ hb (PotLeN.comap _ hpeel) (potLeN_pure _ fun p => fPot_finish hp hm t p)))
  rw [rp_ecostN_zero, zero_add, Machine.olawN_comap]
  exact fPot_stage_liveN hp.pos_G St Nz (hSt Nz hNz) hr t

end PotPath

section Final

variable {P : OctParams} {Φ : E → ℝ} {grad : E → E} {fs : ℝ} {x0 w0 : E} {Kout : Set E} {pst δL : ℝ≥0∞}
  {ℓ : E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- At the end, a live run that is not at stage `K` with `EInv` has potential `1`. -/
lemma bad_le_fPot (r : RunSt E (P.K + 2)) :
    {r : RunSt E (P.K + 2) | rdead r = false ∧ ¬ EndFree P Φ fs x0 r}.indicator 1 r ≤
      fPot P Φ fs x0 w0 pst δL 0 r := by
  by_cases hg : RGood0T P Φ fs x0 w0 0 r
  · obtain ⟨h, hK⟩ := hg
    have hk : rk r = P.K := le_antisymm h.k_le (by omega)
    have hend : EndFree P Φ fs x0 r := ⟨hk, by have h' := h.einv; rwa [hk] at h'⟩
    have hn : r ∉ {r : RunSt E (P.K + 2) | rdead r = false ∧ ¬ EndFree P Φ fs x0 r} := fun hr => hr.2 hend
    rw [Set.indicator_of_notMem hn]
    exact zero_le
  · by_cases hd : rdead r = true
    · have hn : r ∉ {r : RunSt E (P.K + 2) | rdead r = false ∧ ¬ EndFree P Φ fs x0 r} := fun hr => by
        simp only [Set.mem_ofPred_eq] at hr
        rw [hr.1] at hd
        exact absurd hd Bool.false_ne_true
      rw [Set.indicator_of_notMem hn]
      exact zero_le
    · rw [fPot_bad hg (by simpa using hd)]
      by_cases hr : r ∈ {r : RunSt E (P.K + 2) | rdead r = false ∧ ¬ EndFree P Φ fs x0 r}
      · rw [Set.indicator_of_mem hr, Pi.one_apply]
      · rw [Set.indicator_of_notMem hr]; exact zero_le

lemma measurableSet_endFree (hΦ : Measurable Φ) :
    MeasurableSet {r : RunSt E m | rdead r = false ∧ ¬ EndFree P Φ fs x0 r} := by
  have h1 : Measurable fun r : RunSt E m =>
      Φ (rx r) - fs + ‖rx r - rxm r‖ ^ 2 / (2 * P.γa) + P.γa / 4 * rs r :=
    (((hΦ.comp measurable_rx).sub_const fs).add
      (((measurable_rx.sub measurable_rxm).norm.pow_const 2).div_const _)).add (measurable_rs.const_mul _)
  have hE : MeasurableSet {r : RunSt E m | EndFree P Φ fs x0 r} := by
    simp only [EndFree, EInv, en, Set.ofPred_and]
    exact (measurable_rk (measurableSet_singleton P.K)).inter
      ((measurableSet_le h1 measurable_const).inter (measurableSet_le measurable_const measurable_rs))
  exact (measurable_rdead (measurableSet_singleton false)).inter hE.compl

/-- The bound on the potential of the failures under every noise of the class N3, the hypotheses on the stage and
the oracle asked for every `N ∈ noiseN3`. -/
theorem runM_fPot_leN (hp : FreeHyp P Φ grad fs x0) (hℓ : Measurable ℓ) (St : Machine E E E)
    (O : Machine E E (Bool × E)) (hτ : 0 < P.τ0) {Dir : Set E}
    (hSt : ∀ Nz ∈ noiseN3, ∀ r : RunSt E (P.K + 2), RCore0 P Φ fs x0 w0 r → rk r < P.K →
      St.olawN Nz ℓ (center P r) {xb | ¬ SGood P grad Kout (center P r) (fspan (re r)) xb} ≤ pst)
    (hO : ∀ Nz ∈ noiseN3, ∀ g ∈ Dir, O.olawN Nz ℓ g {o | ¬ (o.1 = true → o.2 ∈ Kout)} ≤ δL)
    (hOb : ∀ Nz ∈ noiseN3, ∀ g,
      O.olawN Nz ℓ g {o | ¬ (o.1 = true → ‖o.2‖ ≤ 2 * P.D ∧ P.τ1 - P.τ0 / 8 < ⟪g, o.2⟫)} = 0)
    (hDir : ∀ g : E, ⟪x0, g⟫ = 0 → ⟪w0, g⟫ = 0 → g ∈ Dir) {Nz : NoiseSeq} (hNz : Nz ∈ noiseN3) :
    ∫⁻ r, fPot P Φ fs x0 w0 pst δL 0 r ∂((runM P St O hτ).olawN Nz ℓ (initRun w0 x0)) ≤
      min 1 (P.K * pst + P.Ntot * δL) := by
  have hb : Measurable fun _ : E => (0 : ℝ≥0∞) := measurable_const
  have hpot := PotLeN.iterM_idx hℓ hb (Ψ := fun t => fPot (m := P.K + 2) P Φ fs x0 w0 pst δL t)
    (fun t => fPot_stageN (N := P.Ntot + 1) (grad := grad) (Kout := Kout) hp hℓ O hτ le_rfl St hSt hO hOb hDir t)
    P.K Nz hNz (initRun w0 x0)
  have hinit : fPot P Φ fs x0 w0 pst δL P.K (initRun (m := P.K + 2) w0 x0) =
      min 1 (P.K * pst + P.Ntot * δL) := by
    have hK0 : P.K ≤ rk (initRun (m := P.K + 2) w0 x0) + P.K := Nat.le_add_left _ _
    rw [fPot_of ⟨rgood0_init (by omega), hK0⟩]
    simp [budget, initRun, rcalls]
  rw [← hinit]
  exact le_trans le_add_self hpot

/-- The bad event under every noise of the class N3. -/
theorem runM_free_badN (hp : FreeHyp P Φ grad fs x0) (hΦ : Measurable Φ) (hℓ : Measurable ℓ)
    (St : Machine E E E) (O : Machine E E (Bool × E)) (hτ : 0 < P.τ0) {Dir : Set E}
    (hSt : ∀ Nz ∈ noiseN3, ∀ r : RunSt E (P.K + 2), RCore0 P Φ fs x0 w0 r → rk r < P.K →
      St.olawN Nz ℓ (center P r) {xb | ¬ SGood P grad Kout (center P r) (fspan (re r)) xb} ≤ pst)
    (hO : ∀ Nz ∈ noiseN3, ∀ g ∈ Dir, O.olawN Nz ℓ g {o | ¬ (o.1 = true → o.2 ∈ Kout)} ≤ δL)
    (hOb : ∀ Nz ∈ noiseN3, ∀ g,
      O.olawN Nz ℓ g {o | ¬ (o.1 = true → ‖o.2‖ ≤ 2 * P.D ∧ P.τ1 - P.τ0 / 8 < ⟪g, o.2⟫)} = 0)
    (hDir : ∀ g : E, ⟪x0, g⟫ = 0 → ⟪w0, g⟫ = 0 → g ∈ Dir) {Nz : NoiseSeq} (hNz : Nz ∈ noiseN3) :
    (runM P St O hτ).olawN Nz ℓ (initRun w0 x0) {r | rdead r = false ∧ ¬ EndFree P Φ fs x0 r} ≤
      min 1 (P.K * pst + P.Ntot * δL) := by
  have hmeas := measurableSet_endFree (m := P.K + 2) (P := P) (fs := fs) (x0 := x0) hΦ
  rw [← lintegral_indicator_one hmeas]
  exact (lintegral_mono fun r => bad_le_fPot (w0 := w0) (pst := pst) (δL := δL) r).trans
    (runM_fPot_leN hp hℓ St O hτ hSt hO hOb hDir hNz)

end Final

end BcoDim.Oct30.Count
