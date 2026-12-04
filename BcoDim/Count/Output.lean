/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.Lead
public import Mathlib.Tactic.Lemma

/-! # Lemma 7.16 of the paper: the output's excess from the potential at the last stage

The potential bound `A_K (Φ(x_K) - Φ(u)) ≤ P_K` with `P_K ≤ (P₀/D² + m_u) D² + a_K c τ₀ K + A_K c'_pot G` gives the
excess `Φ(x_K) - f⋆` at most `(uLev + (P₀/D² + m_u)/A_lo + 2 c τ₀/G + c'_pot) G`, the statement `OutputSpec`.
The one step that is not a division is `a_K K ≤ 2 A_K`, from `a_K² = γ_a A_K` and `γ_a K² ≤ 4 A_K`.
-/

public section

namespace BcoDim.Count

/-- From `aK² = γa AK` and `γa K² ≤ 4 AK`: `aK K ≤ 2 AK`, both sides being nonnegative. -/
private lemma output_aK_mul_le (K aK AK γa : ℝ) (hK : 0 ≤ K) (hAK : 0 < AK) (haK : 0 ≤ aK)
    (hsq : aK ^ 2 = γa * AK) (hγ : γa * K ^ 2 ≤ 4 * AK) : aK * K ≤ 2 * AK := by
  have hsq2 : (aK * K) ^ 2 ≤ (2 * AK) ^ 2 := by
    have e : (aK * K) ^ 2 = AK * (γa * K ^ 2) := by
      rw [mul_pow, hsq]
      ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hγ hAK.le]
  have h0 : 0 ≤ aK * K := mul_nonneg haK hK
  exact (sq_le_sq₀ h0 (by linarith)).mp hsq2

/-- Lemma 7.16 of the paper on reals: the potential `P_K ≥ A_K (Φ(x_K) - Φ(u))` at the last stage is at most
`(P₀/D² + m_u) D² + a_K c τ₀ K + A_K c'_pot G`, with `a_K² = γ_a A_K`, `A_K ≥ γ_a K²/4`, `A_K ≥ A_lo D²/G` and
`Φ(u) - f⋆ ≤ uLev G`. Then `Φ(x_K) - f⋆ ≤ (uLev + (P₀/D² + m_u)/A_lo + 2 c τ₀/G + c'_pot) G`. -/
theorem sub_le_of_potential : OutputSpec := by
  intro K Φx Φu fs PK AK aK γa cL τ0 G D P0D mu Alo cpot uLev hK hG hD hγa hAlo hcL hτ0 hPm haK hsq hAγ hAlo'
    hPK hPK' hu
  have hG' : G ≠ 0 := hG.ne'
  have hAlo0 : Alo ≠ 0 := hAlo.ne'
  -- 1. AK > 0
  have hMpos : 0 < Alo * D ^ 2 / G := div_pos (mul_pos hAlo (pow_pos hD 2)) hG
  have hAK : 0 < AK := lt_of_lt_of_le hMpos hAlo'
  have hAK' : AK ≠ 0 := hAK.ne'
  -- 2. Φx - Φu ≤ PK / AK
  have h2 : Φx - Φu ≤ PK / AK := by
    rw [le_div_iff₀ hAK]
    linarith [hPK]
  -- 3. PK / AK ≤ (P0D + mu) D² / AK + aK cL τ0 K / AK + cpot G
  have h3 : PK / AK ≤ ((P0D + mu) * D ^ 2 + aK * cL * τ0 * K + AK * cpot * G) / AK :=
    div_le_div_of_nonneg_right hPK' hAK.le
  have e3 : ((P0D + mu) * D ^ 2 + aK * cL * τ0 * K + AK * cpot * G) / AK
      = (P0D + mu) * D ^ 2 / AK + aK * cL * τ0 * K / AK + cpot * G := by
    field_simp
  -- 4. (P0D + mu) D² / AK ≤ (P0D + mu) G / Alo, from G AK ≥ Alo D²
  have h4 : (P0D + mu) * D ^ 2 / AK ≤ (P0D + mu) * G / Alo := by
    rw [div_le_div_iff₀ hAK hAlo]
    have hAG : Alo * D ^ 2 ≤ AK * G := (div_le_iff₀ hG).mp hAlo'
    have hm := mul_le_mul_of_nonneg_left hAG hPm
    linarith [hm]
  -- 5. aK cL τ0 K / AK ≤ 2 cL τ0
  have hγK : γa * K ^ 2 ≤ 4 * AK := by linarith [hAγ]
  have hkey : aK * K ≤ 2 * AK :=
    output_aK_mul_le K aK AK γa (Nat.cast_nonneg K) hAK haK hsq hγK
  have h5 : aK * cL * τ0 * K / AK ≤ 2 * cL * τ0 := by
    rw [div_le_iff₀ hAK]
    have hm := mul_le_mul_of_nonneg_left hkey (mul_nonneg hcL hτ0)
    linarith [hm]
  -- 6. the sum, with the output's form
  have hsplit : (uLev + (P0D + mu) / Alo + 2 * cL * τ0 / G + cpot) * G
      = uLev * G + (P0D + mu) * G / Alo + 2 * cL * τ0 + cpot * G := by
    field_simp
  linarith [hsplit, h2, h3, e3, h4, h5, hu]

end BcoDim.Count
