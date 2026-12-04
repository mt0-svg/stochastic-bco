/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.LedgerParts

/-!
# The four ledgers' levels hold their means and Bernstein's deviations

`ledger_levels` proves the closed interface `LedgerLevelSpec`. Each level is an identity: the radicand of each
Bernstein deviation is a square times `ω λ_δ / 2` (with `K m = ω σ̂² G²/R₀²`, `m = ω t_ς`), so the square roots come
out by `√(c² X) = c √X` for `c ≥ 0`. The rest is `field_simp` and `ring` on the unfolded definitions, the square
roots kept as atoms.
-/

public section

namespace BcoDim.Count

/-- `√(c² X) = c √X` for `c ≥ 0`. -/
theorem ledgerLevel_sqrt_scale {c Y X : ℝ} (hc : 0 ≤ c) (h : Y = c ^ 2 * X) : √Y = c * √X := by
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- `c √X = √(c² X)` for `c ≥ 0`. -/
theorem ledgerLevel_mul_sqrt {c X : ℝ} (hc : 0 ≤ c) : c * √X = √(c ^ 2 * X) := by
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- `√(2 ω λ) = 2 √(ω λ / 2)`. -/
theorem ledgerLevel_sqrt_two (ω lam : ℝ) : √(2 * ω * lam) = 2 * √(ω * lam / 2) :=
  ledgerLevel_sqrt_scale (by norm_num) (by ring)

/-- The weight `w` of the weighted ledger comes out of the root of the variance. -/
theorem ledgerLevel_sqrt_weight (w γ wB m K lam : ℝ) (hw : 0 ≤ w) :
    √(2 * (K * ((γ * w) ^ 2 * wB ^ 2 * m)) * lam) = w * √(2 * (K * (γ ^ 2 * wB ^ 2 * m)) * lam) :=
  ledgerLevel_sqrt_scale hw (by ring)

theorem ledgerLevel_ΓB_nonneg (C : CountParams) (hR : 0 < C.R0) (hG : 0 < C.G) (he : 0 ≤ C.eN) :
    0 ≤ C.ΓB := by
  have h0 : 0 ≤ C.t0star := Real.sqrt_nonneg _
  unfold CountParams.ΓB
  exact add_nonneg (add_nonneg (by positivity)
    (div_nonneg (mul_nonneg (mul_nonneg zero_le_two he) hR.le) hG.le))
    (div_nonneg (mul_nonneg (mul_nonneg zero_le_two h0) hR.le) hG.le)

theorem ledgerLevel_ℓV_nonneg (C : CountParams) (hR : 0 < C.R0) (hD : 0 < C.D) (hs : 0 < C.σh)
    (hb : 0 < C.bsv) (hℓ : 0 ≤ C.ℓB) : 0 ≤ C.ℓV := by
  unfold CountParams.ℓV
  exact add_nonneg hℓ (div_nonneg (mul_nonneg hb.le hR.le) (mul_nonneg hs.le hD.le))

/-- The (M-ς) variance root: `√(2 K γ_a² w_B² m λ) = Γ_B σ̂ G √(ω λ/2)`. -/
theorem ledgerLevel_sqrt_var (C : CountParams) (hG : 0 < C.G) (hR : 0 < C.R0) (hD : 0 < C.D)
    (hK : 0 < (C.K : ℝ)) (hs : 0 < C.σh) (hΓ : 0 ≤ C.ΓB) :
    √(2 * (C.K * (C.γa ^ 2 * C.wB ^ 2 * ((C.bsv * C.G / C.D) ^ 2 + C.tς))) * C.lamδ) =
      C.ΓB * C.σh * C.G * √(C.omg * C.lamδ / 2) := by
  refine ledgerLevel_sqrt_scale (mul_nonneg (mul_nonneg hΓ hs.le) hG.le) ?_
  have hG' : C.G ≠ 0 := hG.ne'
  have hR' : C.R0 ≠ 0 := hR.ne'
  have hD' : C.D ≠ 0 := hD.ne'
  have hK' : (C.K : ℝ) ≠ 0 := hK.ne'
  have hs' : C.σh ≠ 0 := hs.ne'
  unfold CountParams.γa CountParams.wB CountParams.tς CountParams.omg
  field_simp
  ring

/-- The noise of the mean: `K √(m p_v) = (σ̂ G/R₀) √(K ω p_v)`. -/
theorem ledgerLevel_sqrt_noise (C : CountParams) (hG : 0 < C.G) (hR : 0 < C.R0) (hD : 0 < C.D)
    (hK : 0 < (C.K : ℝ)) (hs : 0 < C.σh) :
    √(((C.bsv * C.G / C.D) ^ 2 + C.tς) * C.pv) = C.σh * C.G / C.R0 * √(C.K * C.omg * C.pv) / C.K := by
  have hG' : C.G ≠ 0 := hG.ne'
  have hR' : C.R0 ≠ 0 := hR.ne'
  have hD' : C.D ≠ 0 := hD.ne'
  have hK' : (C.K : ℝ) ≠ 0 := hK.ne'
  have hs' : C.σh ≠ 0 := hs.ne'
  have key : (C.K : ℝ) * √(((C.bsv * C.G / C.D) ^ 2 + C.tς) * C.pv) =
      C.σh * C.G / C.R0 * √(C.K * C.omg * C.pv) := by
    rw [ledgerLevel_mul_sqrt hK.le]
    refine ledgerLevel_sqrt_scale (div_nonneg (mul_nonneg hs.le hG.le) hR.le) ?_
    unfold CountParams.tς CountParams.omg
    field_simp
    ring
  rw [eq_div_iff hK']
  linear_combination key

/-- The (B-ς) variance root: `√(2 K γ_a² r_ς² m λ) = ℓ_V σ̂² G √(ω λ/2)`. -/
theorem ledgerLevel_sqrt_ball (C : CountParams) (hG : 0 < C.G) (hR : 0 < C.R0) (hD : 0 < C.D)
    (hK : 0 < (C.K : ℝ)) (hs : 0 < C.σh) (hℓ : 0 ≤ C.ℓV) :
    √(2 * (C.K * (C.γa ^ 2 * C.rς ^ 2 * ((C.bsv * C.G / C.D) ^ 2 + C.tς))) * C.lamδ) =
      C.ℓV * C.σh ^ 2 * C.G * √(C.omg * C.lamδ / 2) := by
  refine ledgerLevel_sqrt_scale (mul_nonneg (mul_nonneg hℓ (sq_nonneg _)) hG.le) ?_
  have hG' : C.G ≠ 0 := hG.ne'
  have hR' : C.R0 ≠ 0 := hR.ne'
  have hD' : C.D ≠ 0 := hD.ne'
  have hK' : (C.K : ℝ) ≠ 0 := hK.ne'
  have hs' : C.σh ≠ 0 := hs.ne'
  unfold CountParams.γa CountParams.rς CountParams.tς CountParams.omg
  field_simp
  ring

/-- The (M-u) variance root: `√(2 K (γ_a K)² D₁² m λ) = K R₀ D₁ σ̂ √(ω λ/2)`. -/
theorem ledgerLevel_sqrt_mu (C : CountParams) (hG : 0 < C.G) (hR : 0 < C.R0) (hD : 0 < C.D)
    (hK : 0 < (C.K : ℝ)) (hs : 0 < C.σh) (hD1 : 0 < C.D1) :
    √(2 * (C.K * ((C.γa * C.K) ^ 2 * C.D1 ^ 2 * ((C.bsv * C.G / C.D) ^ 2 + C.tς))) * C.lamδ) =
      C.K * C.R0 * C.D1 * C.σh * √(C.omg * C.lamδ / 2) := by
  refine ledgerLevel_sqrt_scale (mul_nonneg (mul_nonneg (mul_nonneg hK.le hR.le) hD1.le) hs.le) ?_
  have hG' : C.G ≠ 0 := hG.ne'
  have hR' : C.R0 ≠ 0 := hR.ne'
  have hD' : C.D ≠ 0 := hD.ne'
  have hK' : (C.K : ℝ) ≠ 0 := hK.ne'
  have hs' : C.σh ≠ 0 := hs.ne'
  unfold CountParams.γa CountParams.tς CountParams.omg
  field_simp
  ring

theorem ledger_levels : LedgerLevelSpec := by
  unfold LedgerLevelSpec
  intro C hP hC
  have hG : 0 < C.G := hP.pos_G
  have hD : 0 < C.D := hP.D_pos
  have hR : 0 < C.R0 := hP.R0_pos
  have hK0 : 0 < C.K := by
    have := hP.K_pos
    omega
  have hK : (0 : ℝ) < C.K := Nat.cast_pos.mpr hK0
  have hs : 0 < C.σh := hC.σh_pos
  have hb : 0 < C.bsv := hC.bsv_pos
  have hD1 : 0 < C.D1 := hC.D1_pos
  have hΓ : 0 ≤ C.ΓB := ledgerLevel_ΓB_nonneg C hR hG hC.eN_nonneg
  have hℓV : 0 ≤ C.ℓV := ledgerLevel_ℓV_nonneg C hR hD hs hb hC.ℓB_nonneg
  have hγ : 0 < C.γa := by
    unfold CountParams.γa
    exact div_pos (pow_pos hR 2) (mul_pos two_pos hG)
  have hw : 0 ≤ wA C.γa C.K := wA_nonneg hγ C.K
  have hG' : C.G ≠ 0 := hG.ne'
  have hR' : C.R0 ≠ 0 := hR.ne'
  have hD' : C.D ≠ 0 := hD.ne'
  have hK' : (C.K : ℝ) ≠ 0 := hK.ne'
  have hs' : C.σh ≠ 0 := hs.ne'
  have E1 : C.K * (C.γa * C.wB * (C.bsv * C.G / C.D +
        √(((C.bsv * C.G / C.D) ^ 2 + C.tς) * C.pv))) +
      (√(2 * (C.K * (C.γa ^ 2 * C.wB ^ 2 * ((C.bsv * C.G / C.D) ^ 2 + C.tς))) * C.lamδ) +
        C.γa * C.wB * C.rς * C.lamδ / 3) = C.mς * C.G := by
    rw [ledgerLevel_sqrt_var C hG hR hD hK hs hΓ, ledgerLevel_sqrt_noise C hG hR hD hK hs]
    unfold CountParams.γa CountParams.wB CountParams.rς CountParams.mς CountParams.mE2 CountParams.mLev
      CountParams.kr
    field_simp
    ring
  have E2 : C.K * (C.γa * wA C.γa C.K * C.wB * (C.bsv * C.G / C.D +
        √(((C.bsv * C.G / C.D) ^ 2 + C.tς) * C.pv))) +
      (√(2 * (C.K * ((C.γa * wA C.γa C.K) ^ 2 * C.wB ^ 2 * ((C.bsv * C.G / C.D) ^ 2 + C.tς))) * C.lamδ) +
        C.γa * wA C.γa C.K * C.wB * C.rς * C.lamδ / 3) = wA C.γa C.K * C.mς * C.G := by
    rw [ledgerLevel_sqrt_weight (wA C.γa C.K) C.γa C.wB _ C.K C.lamδ hw]
    linear_combination (wA C.γa C.K) * E1
  have E3 : C.K * (C.γa * ((C.bsv * C.G / C.D) ^ 2 + C.tς)) +
      (√(2 * (C.K * (C.γa ^ 2 * C.rς ^ 2 * ((C.bsv * C.G / C.D) ^ 2 + C.tς))) * C.lamδ) +
        C.γa * C.rς ^ 2 * C.lamδ / 3) = C.bς * C.G := by
    rw [ledgerLevel_sqrt_ball C hG hR hD hK hs hℓV]
    unfold CountParams.bς CountParams.βB
    rw [ledgerLevel_sqrt_two C.omg C.lamδ]
    unfold CountParams.γa CountParams.rς CountParams.tς CountParams.kr
    field_simp
    ring
  have E4 : C.γa * C.K ^ 2 * C.D1 * √(((C.bsv * C.G / C.D) ^ 2 + C.tς) * C.pv) +
      (√(2 * (C.K * ((C.γa * C.K) ^ 2 * C.D1 ^ 2 * ((C.bsv * C.G / C.D) ^ 2 + C.tς))) * C.lamδ) +
        C.γa * C.K * C.D1 * C.rς * C.lamδ / 3) = C.mu * C.D ^ 2 := by
    rw [ledgerLevel_sqrt_mu C hG hR hD hK hs hD1, ledgerLevel_sqrt_noise C hG hR hD hK hs]
    unfold CountParams.γa CountParams.rς CountParams.mu CountParams.kr CountParams.mLev
    field_simp
    ring
  exact ⟨le_of_eq E1, le_of_eq E2, le_of_eq E3, le_of_eq E4⟩

end BcoDim.Count

end
