/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Stage.Item4Chain
public import BcoDim.Field.Stage.Item4Arith

@[expose] public section

/-!
# The pathwise part of item 4 (Lemma "Item 4 for random losses", steps (i), (vi) and the window)

On the ledger chain (Item4Chain.lean), with `ρ = 1 - a'`, `a' = (2T_B)⁻¹`, `κ = λ c̄² ρ²/2` and `n = dim E`, every
step keeps the invariant `LedInv`:

* the centres of `x̃` and `x̂` agree and the counts of the three chains agree;
* `n_bad` is `0` or at least `1`;
* `C ≤ 2h'ν (a_Y + 2μ k)` at the count `k` (`c̃² ≤ c² ≤ 2h'ν (X̄ - 1)²`, `cW_sq_le`);
* while `n_bad = 0` (no truncation has acted): `(1 - ρ²) U + ρ² u ≤ 2 (a_S + κ (U - u)) + a_Q + (3/2) n C`, `u` the
  current squared gap: the one-step identity `u' = ‖Φ' + c Z‖²` with `‖Φ'‖ ≤ ρ u^{1/2}` (`norm_driftExN_sub_le`);
* the window: `‖Σ x̃ - Σ x̂‖² ≤ (k - b) U` over the second half (Cauchy and Schwarz step by step).

At the last step, off the four events (`n_bad ≥ 1` and the three exponential accumulators at least `L`), the
collection `item4_arith` gives `‖x̄̃ - x̄̂‖² ≤ U/b ≤ (2h'ν/a')(12 n μ + (3/16) n L/b) + 8 c̄² L/(a'b) + 8 c̄² L/(a'² b)`
(`led_out_sq_le`), at `λ = (1 - ρ²)/(2 c̄² ρ²)` (`lamI`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage.N3

open BcoDim BcoDim.Count BcoDim.Stage

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The invariant of the ledger chain. -/
structure LedInv (P : OctParams) (cb lam mu : ℝ) (x : LState E) : Prop where
  cen : x.1.2.1.1 = x.1.2.2.1
  cnt1 : x.1.2.1.2.2.2 = x.1.1.2.2.2
  cnt2 : x.1.2.2.2.2.2 = x.1.1.2.2.2
  bad : x.2.1 = 0 ∨ 1 ≤ x.2.1
  U_nn : 0 ≤ x.2.2.2.2.2.1
  C_nn : 0 ≤ x.2.2.2.2.2.2
  CY : x.2.2.2.2.2.2 ≤ 2 * (P.h / 2) * P.ν * (x.2.2.2.2.1 + 2 * mu * x.1.1.2.2.2)
  main : x.2.1 = 0 → (1 - (1 - (2 * P.TB)⁻¹) ^ 2) * x.2.2.2.2.2.1 + (1 - (2 * P.TB)⁻¹) ^ 2 * gapSq x.1 ≤
    2 * (x.2.2.1 + lam * cb * (1 - (2 * P.TB)⁻¹) ^ 2 / 2 * (x.2.2.2.2.2.1 - gapSq x.1)) + x.2.2.2.1 +
      3 / 2 * Module.finrank ℝ E * x.2.2.2.2.2.2
  jen : ‖x.1.2.1.2.2.1 - x.1.2.2.2.2.1‖ ^ 2 ≤ ((x.1.1.2.2.2 - burnN P : ℕ) : ℝ) * x.2.2.2.2.2.1

variable {P : OctParams} {O : ROracle E} {φ : E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ledInv_init (cb lam mu : ℝ) (y : E) : LedInv P cb lam mu (ledInit y) where
  cen := rfl
  cnt1 := rfl
  cnt2 := rfl
  bad := Or.inl rfl
  U_nn := le_rfl
  C_nn := le_rfl
  CY := by simp [ledInit, stageInit]
  main := fun _ => by simp [ledInit, stageInit, gapSq]
  jen := by simp [ledInit, stageInit]

/-- The new points of `x̃` and `x̂` differ by `Φ' + c Z`. -/
theorem tX_sub_ulaXN {ℓ : ℝ} (hR : RegimeCore P) (hO : StageOracleF O φ ℓ) (p : TState E)
    (ζ : CInF E P.B0 O.Θ) :
    tX P O φ p.1 p.2.1 ζ - ulaXN P φ p.2.2 (Zf P O φ p.1 ζ) =
      phiG P φ p + cW P O φ p.1 ζ.1.2 ζ.2 • Zf P O φ p.1 ζ := by
  rw [tX_eq hR hO]
  have e : ulaXN P φ p.2.2 (Zf P O φ p.1 ζ) =
      driftExN P φ p.2.2 + √(2 * (P.h / 2) * P.ν) • Zf P O φ p.1 ζ := rfl
  have hX : calX P O φ p.1 ζ = calXW P O φ p.1 ζ.1.2 ζ.2 := rfl
  rw [e, hX]
  unfold phiG cW
  rw [sub_smul]
  abel

theorem ledInv_step {ℓ : ℝ} (hR : RegimeCore P) (hO : StageOracleF O φ ℓ) {L : ℝ} (hS : StepHyp P φ L)
    {cb lam mu : ℝ} (hcb : 0 ≤ cb) (hlam : 0 ≤ lam) (x : LState E) (ζ : CInF E P.B0 O.Θ)
    (hx : LedInv P cb lam mu x) : LedInv P cb lam mu (ledStep P O φ cb lam mu x ζ) := by
  have hB : 0 < P.B0 := hS.B0_pos
  have hh : 0 ≤ 2 * (P.h / 2) * P.ν := by
    have := hS.h_pos
    have : 0 < P.ν := by
      unfold OctParams.ν
      have := hR.pos_G
      have : (0 : ℝ) < P.n := by have := hR.pos_n; exact_mod_cast this
      have : 0 < P.C0 := by have := hR.C0_ge.2; linarith
      positivity
    positivity
  set ρ := 1 - (2 * P.TB)⁻¹ with hρ
  have hρ0 : 0 ≤ ρ := by
    have h2a : (2 * P.TB)⁻¹ = P.TB⁻¹ / 2 := by rw [mul_inv]; ring
    have := hS.a_le
    rw [hρ, h2a]
    linarith
  set c := cW P O φ x.1.1 ζ.1.2 ζ.2 with hc
  set Z := Zf P O φ x.1.1 ζ with hZ
  set Φ := phiG P φ x.1 with hΦ
  have hX : 0 ≤ calXW P O φ x.1.1 ζ.1.2 ζ.2 := by
    have := calX_ge hO hB x.1.1 ζ
    exact le_trans (by norm_num) this
  have hcX : cT P O φ cb x.1.1 ζ.1.2 ζ.2 ^ 2 ≤ 2 * (P.h / 2) * P.ν * (calX P O φ x.1.1 ζ - 1) ^ 2 :=
    (cT_sq_le_cW cb _ _ _).trans (cW_sq_le hh hX)
  have hct0 := sq_nonneg (cT P O φ cb x.1.1 ζ.1.2 ζ.2)
  have hdiff := tX_sub_ulaXN hR hO x.1 ζ
  have hgap' : gapSq (triStepF P O φ x.1 ζ) = ‖Φ + c • Z‖ ^ 2 := by
    rw [← hdiff]
    rfl
  constructor
  · exact hx.cen
  · show x.1.2.1.2.2.2 + 1 = x.1.1.2.2.2 + 1
    rw [hx.cnt1]
  · show x.1.2.2.2.2.2 + 1 = x.1.1.2.2.2 + 1
    rw [hx.cnt2]
  · show x.2.1 + (if cb < c ^ 2 then 1 else 0) = 0 ∨ 1 ≤ x.2.1 + (if cb < c ^ 2 then 1 else 0)
    rcases hx.bad with h | h <;> split_ifs <;> [right; left; right; right] <;> linarith
  · show 0 ≤ x.2.2.2.2.2.1 + gapSq (triStepF P O φ x.1 ζ)
    have := hx.U_nn
    have : 0 ≤ gapSq (triStepF P O φ x.1 ζ) := sq_nonneg _
    linarith
  · show 0 ≤ x.2.2.2.2.2.2 + cT P O φ cb x.1.1 ζ.1.2 ζ.2 ^ 2
    have := hx.C_nn
    linarith
  · show x.2.2.2.2.2.2 + cT P O φ cb x.1.1 ζ.1.2 ζ.2 ^ 2 ≤ 2 * (P.h / 2) * P.ν *
      (x.2.2.2.2.1 + ((calX P O φ x.1.1 ζ - 1) ^ 2 - 2 * mu) + 2 * mu * ((x.1.1.2.2.2 + 1 : ℕ) : ℝ))
    have := hx.CY
    push_cast
    nlinarith
  · intro h0
    change x.2.1 + (if cb < c ^ 2 then 1 else 0) = 0 at h0
    have hgood : ¬ cb < c ^ 2 := by
      intro hlt
      simp only [hlt, ↓reduceIte] at h0
      rcases hx.bad with h | h <;> linarith
    have hb0 : x.2.1 = 0 := by simp only [hgood, ↓reduceIte] at h0; linarith
    have hct : cT P O φ cb x.1.1 ζ.1.2 ζ.2 = c := cT_eq_of_le (not_lt.1 hgood)
    have hm := hx.main hb0
    have hcon : ‖Φ‖ ≤ ρ * ‖x.1.2.1.2.1 - x.1.2.2.2.1‖ :=
      norm_driftExN_sub_le P φ hS x.1.2.1 x.1.2.2 hx.cen
    have hΦ2 : ‖Φ‖ ^ 2 ≤ ρ ^ 2 * gapSq x.1 := by
      unfold gapSq
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hcon 2
    have hlc : 0 ≤ lam * cb := mul_nonneg hlam hcb
    have hΦ3 : lam * cb * ‖Φ‖ ^ 2 ≤ lam * cb * (ρ ^ 2 * gapSq x.1) := mul_le_mul_of_nonneg_left hΦ2 hlc
    have hexp : ‖Φ + c • Z‖ ^ 2 = ‖Φ‖ ^ 2 + 2 * (c * ⟪Φ, Z⟫) + c ^ 2 * ‖Z‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    show (1 - ρ ^ 2) * (x.2.2.2.2.2.1 + gapSq (triStepF P O φ x.1 ζ)) + ρ ^ 2 * gapSq (triStepF P O φ x.1 ζ) ≤
      2 * ((x.2.2.1 + incS P O φ cb lam x.1 ζ) + lam * cb * ρ ^ 2 / 2 *
        ((x.2.2.2.2.2.1 + gapSq (triStepF P O φ x.1 ζ)) - gapSq (triStepF P O φ x.1 ζ))) +
        (x.2.2.2.1 + incQ P O φ cb x.1.1 ζ) +
        3 / 2 * Module.finrank ℝ E * (x.2.2.2.2.2.2 + cT P O φ cb x.1.1 ζ.1.2 ζ.2 ^ 2)
    unfold incS incQ
    rw [hct, hgap', hexp]
    rw [← hΦ, ← hZ]
    nlinarith
  · have hb1 := hx.cnt1
    have hb2 := hx.cnt2
    show ‖(x.1.2.1.2.2.1 + if burnN P ≤ x.1.2.1.2.2.2 then tX P O φ x.1.1 x.1.2.1 ζ else 0) -
        (x.1.2.2.2.2.1 + if burnN P ≤ x.1.2.2.2.2.2 then ulaXN P φ x.1.2.2 Z else 0)‖ ^ 2 ≤
      ((x.1.1.2.2.2 + 1 - burnN P : ℕ) : ℝ) * (x.2.2.2.2.2.1 + gapSq (triStepF P O φ x.1 ζ))
    rw [hb1, hb2]
    by_cases hkb : burnN P ≤ x.1.1.2.2.2
    · simp only [hkb, ↓reduceIte]
      have e : (x.1.1.2.2.2 + 1 - burnN P : ℕ) = (x.1.1.2.2.2 - burnN P) + 1 := by omega
      have e2 : x.1.2.1.2.2.1 + tX P O φ x.1.1 x.1.2.1 ζ - (x.1.2.2.2.2.1 + ulaXN P φ x.1.2.2 Z) =
          (x.1.2.1.2.2.1 - x.1.2.2.2.2.1) + (tX P O φ x.1.1 x.1.2.1 ζ - ulaXN P φ x.1.2.2 Z) := by abel
      have hg : gapSq (triStepF P O φ x.1 ζ) = ‖tX P O φ x.1.1 x.1.2.1 ζ - ulaXN P φ x.1.2.2 Z‖ ^ 2 := rfl
      rw [e, e2, hg]
      exact norm_add_sq_le_succ hx.U_nn hx.jen
    · simp only [hkb, ↓reduceIte, add_zero]
      have e : (x.1.1.2.2.2 + 1 - burnN P : ℕ) = 0 := by omega
      have e' : (x.1.1.2.2.2 - burnN P : ℕ) = 0 := by omega
      have := hx.jen
      rw [e', Nat.cast_zero, zero_mul] at this
      rw [e, Nat.cast_zero, zero_mul]
      exact this

/-- The invariant holds along the ledger path. -/
theorem ledInv_path {ℓ : ℝ} (hR : RegimeCore P) (hO : StageOracleF O φ ℓ) {L : ℝ} (hS : StepHyp P φ L)
    {cb lam mu : ℝ} (hcb : 0 ≤ cb) (hlam : 0 ≤ lam) (y : E) (ω : Fin (nstepsN P) → CInF E P.B0 O.Θ) :
    LedInv P cb lam mu (ledPath P O φ cb lam mu y ω) :=
  pathMap_inv (ledStep P O φ cb lam mu) (fun x ζ hx => ledInv_step hR hO hS hcb hlam x ζ hx) (nstepsN P)
    (ledInit y) ω (ledInv_init cb lam mu y)

omit [BorelSpace E] in
/-- The count of the stage at the end of the ledger path is the number of steps. -/
theorem ledPath_count (cb lam mu : ℝ) (y : E) (ω : Fin (nstepsN P) → CInF E P.B0 O.Θ) :
    (ledPath P O φ cb lam mu y ω).1.1.2.2.2 = nstepsN P := by
  have h := pathMap_semiconj (ledStep P O φ cb lam mu) (fun k (_ : CInF E P.B0 O.Θ) => k + 1)
    (fun x : LState E => x.1.1.2.2.2) (fun _ _ => rfl) (nstepsN P) (ledInit y) ω
  unfold ledPath
  rw [h, pathMap_succ_count]
  exact Nat.zero_add _

/-- The cross term's parameter `λ = (1 - ρ²)/(2 c̄² ρ²)`, `ρ = 1 - (2T_B)⁻¹`. -/
def lamI (P : OctParams) (cb : ℝ) : ℝ :=
  (1 - (1 - (2 * P.TB)⁻¹) ^ 2) / (2 * cb * (1 - (2 * P.TB)⁻¹) ^ 2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Item 4 at the end of the ledger path off the four events: `‖x̄̃ - x̄̂‖² ≤ U/b` and the collection. -/
theorem led_out_sq_le {cb mu Lg : ℝ} (hcb : 0 < cb) (hL : 0 ≤ Lg) (ha0 : 0 < (2 * P.TB)⁻¹)
    (ha1 : (2 * P.TB)⁻¹ ≤ 1 / 2) (hh : 0 ≤ 2 * (P.h / 2) * P.ν) (hb : 0 < burnN P) {x : LState E}
    (hx : LedInv P cb (lamI P cb) mu x) (hk : x.1.1.2.2.2 = nstepsN P) (hnb : x.2.1 < 1)
    (hSe : lamI P cb * x.2.2.1 < Lg) (hQe : 1 / (4 * cb) * x.2.2.2.1 < Lg) (hYe : 16 * x.2.2.2.2.1 < Lg) :
    ‖stageOutN P x.1.2.1 - stageOutN P x.1.2.2‖ ^ 2 ≤
      2 * (P.h / 2) * P.ν / (2 * P.TB)⁻¹ * (12 * Module.finrank ℝ E * mu +
        3 / 16 * Module.finrank ℝ E * Lg / burnN P) +
        8 * cb * Lg / ((2 * P.TB)⁻¹ * burnN P) + 8 * cb * Lg / ((2 * P.TB)⁻¹ ^ 2 * burnN P) := by
  set a := (2 * P.TB)⁻¹ with ha
  set ρ := 1 - a with hρ
  set b : ℝ := (burnN P : ℝ) with hb_def
  have hbR : 0 < b := Nat.cast_pos.2 hb
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn_def
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hr : 0 < 1 - ρ ^ 2 := by
    have : ρ < 1 := by rw [hρ]; linarith
    nlinarith
  have hρ2 : 0 < ρ ^ 2 := by positivity
  set U := x.2.2.2.2.2.1
  set g := gapSq x.1
  have hg : 0 ≤ g := sq_nonneg _
  have hnb0 : x.2.1 = 0 := by rcases hx.bad with h | h; exact h; linarith
  -- the window
  have hwin : ‖stageOutN P x.1.2.1 - stageOutN P x.1.2.2‖ ^ 2 ≤ U / b := by
    have hj := hx.jen
    rw [hk] at hj
    have e : (nstepsN P - burnN P : ℕ) = burnN P := by unfold nstepsN; omega
    rw [e] at hj
    unfold stageOutN
    rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, abs_inv, abs_of_pos hbR]
    calc (b⁻¹) ^ 2 * ‖x.1.2.1.2.2.1 - x.1.2.2.2.2.1‖ ^ 2 ≤ (b⁻¹) ^ 2 * (b * U) :=
          mul_le_mul_of_nonneg_left hj (by positivity)
      _ = U / b := by field_simp
  -- the collection
  have hlam : 0 < lamI P cb := by
    unfold lamI
    rw [← ha, ← hρ]
    positivity
  have hκ : lamI P cb * cb * ρ ^ 2 / 2 = (1 - ρ ^ 2) / 4 := by
    unfold lamI
    rw [← ha, ← hρ]
    field_simp
    ring
  have h1 : (1 - (1 - a) ^ 2) * U ≤ 2 * (x.2.2.1 + lamI P cb * cb * ρ ^ 2 / 2 * (U - g)) +
      (x.2.2.2.1 + 3 / 2 * n * x.2.2.2.2.2.2) := by
    have hm := hx.main hnb0
    rw [← hρ]
    nlinarith
  have hS1 : x.2.2.1 < 2 * cb * ρ ^ 2 * Lg / (1 - ρ ^ 2) := by
    have e : 2 * cb * ρ ^ 2 * Lg / (1 - ρ ^ 2) = Lg / lamI P cb := by
      unfold lamI
      rw [← ha, ← hρ]
      field_simp
    rw [e, lt_div_iff₀ hlam]
    linarith
  have h2 : x.2.2.1 + lamI P cb * cb * ρ ^ 2 / 2 * (U - g) ≤ (1 - (1 - a) ^ 2) * U / 4 +
      2 * cb * (1 - a) ^ 2 * Lg / (1 - (1 - a) ^ 2) := by
    rw [hκ, ← hρ]
    have : (1 - ρ ^ 2) / 4 * (U - g) ≤ (1 - ρ ^ 2) / 4 * U := by nlinarith
    linarith
  have h3 : x.2.2.2.1 + 3 / 2 * n * x.2.2.2.2.2.2 ≤ 3 / 2 * n * x.2.2.2.2.2.2 + 4 * cb * Lg := by
    have : x.2.2.2.1 < 4 * cb * Lg := by
      have e : 1 / (4 * cb) * x.2.2.2.1 = x.2.2.2.1 / (4 * cb) := by ring
      rw [e, div_lt_iff₀ (by positivity)] at hQe
      linarith
    linarith
  have hcY := hx.CY
  rw [hk] at hcY
  have hns : ((nstepsN P : ℕ) : ℝ) = 2 * b := by unfold nstepsN; push_cast; ring
  rw [hns] at hcY
  have h4 : x.2.2.2.2.2.2 ≤ 2 * (P.h / 2) * P.ν * (x.2.2.2.2.1 + 2 * mu * (2 * b)) := hcY
  have h5 : x.2.2.2.2.1 + 2 * mu * (2 * b) ≤ 4 * b * mu + Lg / 16 := by linarith
  have hU := hx.U_nn
  have := item4_arith ha0 (by linarith) hcb hU hL hn hh hbR h1 h2 h3 h4 h5
  linarith

end

end BcoDim.Stage.N3
