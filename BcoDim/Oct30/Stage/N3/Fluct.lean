/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Stage.N3.Regroup

@[expose] public section

/-!
# Item 6 of Algorithm 5.4 of the paper: the fluctuation at fixed coins and noise

At fixed coins and noise `ζ`, the output of the chain with the exact gradient is a function of the directions of its
steps. A chain of the form `cStep` contracting at rate `1 - a` in its point moves its second-half mean by at most
`(a b)⁻¹ Σ_k e_k` when step `k` moves by `e_k` (`norm_cOut_sub_le`); the noise of a step moves by at most
`S(ζ_k)^{1/2}` times its directions (`norm_nzN_sub_le`), so `v ↦ x̄̃/γ` is `L(ζ)`-Lipschitz on `DirSp`
(`fluctN_lip`), with `L(ζ) = 2T_B (Σ_k S(ζ_k))^{1/2}/(γ b) ≤ L₀` on the noise event (`lipZN_le_L0`). The steps at
fixed `ζ` run on the image of `stdGaussian (DirSp)`, and Lemma C.4 of the paper gives the tail
(`fluctN_tail`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BcoDim.Oct30.Stage.N3

open BcoDim.Oct30 BcoDim.Oct30.Count BcoDim.Oct30.Machine BcoDim.Oct30.Stage

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

section Lip

variable {Ξ : Type}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Two paths of a contracting chain of the form `cStep` from the same state: the same centre and count, and a
bound `B` on the gap of the second-half sums with `a B + (1 - a) ‖x - x'‖ ≤ Σ_k e(ω_k, ω'_k)`. -/
theorem cPath_lip {b : ℕ} {X : StState E → Ξ → E} {a : ℝ} (e : Ξ → Ξ → ℝ)
    (hX : ∀ q q' : StState E, q.1 = q'.1 → ∀ ξ ξ', ‖X q ξ - X q' ξ'‖ ≤ (1 - a) * ‖q.2.1 - q'.2.1‖ + e ξ ξ')
    (q : StState E) :
    ∀ (m : ℕ) (ω ω' : Fin m → Ξ),
      (pathMap (cStep b X) m q ω).1 = (pathMap (cStep b X) m q ω').1 ∧
      (pathMap (cStep b X) m q ω).2.2.2 = (pathMap (cStep b X) m q ω').2.2.2 ∧
      ∃ B : ℝ, ‖(pathMap (cStep b X) m q ω).2.2.1 - (pathMap (cStep b X) m q ω').2.2.1‖ ≤ B ∧
        a * B + (1 - a) * ‖(pathMap (cStep b X) m q ω).2.1 - (pathMap (cStep b X) m q ω').2.1‖ ≤
          ∑ k, e (ω k) (ω' k)
  | 0, ω, ω' => ⟨rfl, rfl, 0, by simp [pathMap], by simp [pathMap]⟩
  | m + 1, ω, ω' => by
    obtain ⟨hc, hk, B, hB, hI⟩ := cPath_lip e hX q m (Fin.init ω) (Fin.init ω')
    set p := pathMap (cStep b X) m q (Fin.init ω) with hp
    set p' := pathMap (cStep b X) m q (Fin.init ω') with hp'
    have hx := hX p p' hc (ω (Fin.last m)) (ω' (Fin.last m))
    have e1 : pathMap (cStep b X) (m + 1) q ω = cStep b X p (ω (Fin.last m)) := rfl
    have e2 : pathMap (cStep b X) (m + 1) q ω' = cStep b X p' (ω' (Fin.last m)) := rfl
    rw [e1, e2]
    set d := ‖X p (ω (Fin.last m)) - X p' (ω' (Fin.last m))‖ with hd
    have hd0 : 0 ≤ d := norm_nonneg _
    refine ⟨hc, ?_, B + d, ?_, ?_⟩
    · show p.2.2.2 + 1 = p'.2.2.2 + 1
      rw [hk]
    · show ‖(p.2.2.1 + if b ≤ p.2.2.2 then X p (ω (Fin.last m)) else 0) -
        (p'.2.2.1 + if b ≤ p'.2.2.2 then X p' (ω' (Fin.last m)) else 0)‖ ≤ B + d
      rw [← hk]
      split_ifs
      · rw [add_sub_add_comm]
        exact (norm_add_le _ _).trans (add_le_add hB le_rfl)
      · rw [add_zero, add_zero]
        linarith
    · show a * (B + d) + (1 - a) * d ≤ _
      rw [Fin.sum_univ_castSucc]
      have hs : ∑ i : Fin m, e (ω i.castSucc) (ω' i.castSucc) = ∑ k, e (Fin.init ω k) (Fin.init ω' k) := rfl
      rw [hs]
      have e3 : a * (B + d) + (1 - a) * d = a * B + d := by ring
      rw [e3]
      linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The second-half means of two paths of a chain contracting at rate `1 - a`: `‖x̄ - x̄'‖ ≤ (a b)⁻¹ Σ_k e_k`. -/
theorem norm_cOut_sub_le {b : ℕ} {X : StState E → Ξ → E} {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (e : Ξ → Ξ → ℝ)
    (hX : ∀ q q' : StState E, q.1 = q'.1 → ∀ ξ ξ', ‖X q ξ - X q' ξ'‖ ≤ (1 - a) * ‖q.2.1 - q'.2.1‖ + e ξ ξ')
    (q : StState E) (m : ℕ) (ω ω' : Fin m → Ξ) :
    ‖(b : ℝ)⁻¹ • (pathMap (cStep b X) m q ω).2.2.1 - (b : ℝ)⁻¹ • (pathMap (cStep b X) m q ω').2.2.1‖ ≤
      (a * b)⁻¹ * ∑ k, e (ω k) (ω' k) := by
  obtain ⟨-, -, B, hB, hI⟩ := cPath_lip e hX q m ω ω'
  have h1 : a * B ≤ ∑ k, e (ω k) (ω' k) := by
    have := mul_nonneg (sub_nonneg.2 ha1)
      (norm_nonneg ((pathMap (cStep b X) m q ω).2.1 - (pathMap (cStep b X) m q ω').2.1))
    linarith
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg b))]
  calc (b : ℝ)⁻¹ * ‖(pathMap (cStep b X) m q ω).2.2.1 - (pathMap (cStep b X) m q ω').2.2.1‖
      ≤ (b : ℝ)⁻¹ * B := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = (a * b)⁻¹ * (a * B) := by rw [mul_inv, mul_comm a⁻¹, mul_assoc, inv_mul_cancel_left₀ ha.ne']
    _ ≤ (a * b)⁻¹ * ∑ k, e (ω k) (ω' k) := mul_le_mul_of_nonneg_left h1 (by positivity)

end Lip

section Noise

variable (P : OctParams) (φ : E → ℝ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `‖nzN ζ V - nzN ζ V'‖ ≤ S(ζ)^{1/2} (Σ_j ‖V_j - V'_j‖²)^{1/2}`. -/
theorem norm_nzN_sub_le (ζ : ZetaN P.B0) (V V' : Fin (P.B0 + 1) → E) :
    ‖nzN P ζ V - nzN P ζ V'‖ ≤ √(nzS P ζ) * √(∑ j, ‖V j - V' j‖ ^ 2) := by
  have e : nzN P ζ V - nzN P ζ V' = ∑ j, nzCoef P ζ j • (V j - V' j) := by
    unfold nzN
    rw [← Finset.sum_sub_distrib]
    simp_rw [smul_sub]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_smul, Real.norm_eq_abs]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_)
  simp only [sq_abs]
  rfl

/-- A step of the chain with the exact gradient from two states with the same centre:
`‖x̃' - x̃''‖ ≤ (1 - a') ‖x̃ - x̃''‖ + ‖nzN ξ - nzN ξ'‖`. -/
theorem norm_tildeXN_sub_le {L : ℝ} (hS : StepHyp P φ L) (q q' : StState E) (hc : q.1 = q'.1)
    (ξ ξ' : InN E P.B0) :
    ‖tildeXN P φ q ξ - tildeXN P φ q' ξ'‖ ≤
      (1 - (2 * P.TB)⁻¹) * ‖q.2.1 - q'.2.1‖ + ‖nzN P ξ.1 ξ.2 - nzN P ξ'.1 ξ'.2‖ := by
  have e : tildeXN P φ q ξ - tildeXN P φ q' ξ' =
      (driftExN P φ q - driftExN P φ q') + (nzN P ξ.1 ξ.2 - nzN P ξ'.1 ξ'.2) := by
    show (driftExN P φ q + nzN P ξ.1 ξ.2) - (driftExN P φ q' + nzN P ξ'.1 ξ'.2) = _
    abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (norm_driftExN_sub_le P φ hS q q' hc) le_rfl)

end Noise

section Paths

variable (P : OctParams)

/-- The inputs of the steps from their coins and noise `ζ` and their directions `v`. -/
def mkPathN {m : ℕ} (ζ : Fin m → ZetaN P.B0) (v : DirSp m (P.B0 + 1) E) : Fin m → InN E P.B0 :=
  fun k => (ζ k, unflat v k)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_mkPathN {m : ℕ} (ζ : Fin m → ZetaN P.B0) : Measurable (mkPathN (E := E) P ζ) :=
  measurable_pi_iff.2 fun k => measurable_prodMk_left.comp ((measurable_pi_apply k).comp measurable_unflat)

/-- At fixed coins and noise, the steps run on the image of the standard Gaussian of `DirSp`. -/
theorem map_mkPathN {m : ℕ} (ζ : Fin m → ZetaN P.B0) :
    (stdGaussian (DirSp m (P.B0 + 1) E)).map (mkPathN P ζ) =
      Measure.pi fun k : Fin m => inLaw (E := E) P (zext P ζ) k := by
  have hV : Measurable fun V : Fin m → Fin (P.B0 + 1) → E => fun k => (ζ k, V k) :=
    measurable_pi_iff.2 fun k => measurable_prodMk_left.comp (measurable_pi_apply k)
  rw [pi_inLaw_eq, ← map_unflat_std, Measure.map_map hV measurable_unflat]
  rfl

end Paths

section Fluct

variable (P : OctParams) (φ : E → ℝ)

/-- The Lipschitz constant of `v ↦ x̄̃/γ` at the coins and noise `ζ`, `2 T_B (Σ_k S(ζ_k))^{1/2}/(γ b)`. -/
def lipZN (ζ : Fin (nstepsN P) → ZetaN P.B0) : ℝ :=
  2 * P.TB / (P.γ * burnN P) * √(∑ k, nzS P (ζ k))

/-- `x̄̃/γ` as a function of the directions at the coins and noise `ζ`. -/
def fluctMapN (y : E) (ζ : Fin (nstepsN P) → ZetaN P.B0) (v : DirSp (nstepsN P) (P.B0 + 1) E) : E :=
  P.γ⁻¹ • outN P (tildeXN P φ) y (mkPathN P ζ v)

theorem lipZN_nonneg (hTB : 0 ≤ P.TB) (hγ : 0 ≤ P.γ) (ζ : Fin (nstepsN P) → ZetaN P.B0) : 0 ≤ lipZN P ζ := by
  unfold lipZN
  positivity

/-- `v ↦ x̄̃/γ` is `L(ζ)`-Lipschitz on `DirSp`. -/
theorem fluctN_lip {L : ℝ} (hS : StepHyp P φ L) (hγ : 0 < P.γ) (y : E) (ζ : Fin (nstepsN P) → ZetaN P.B0)
    (v v' : DirSp (nstepsN P) (P.B0 + 1) E) :
    ‖fluctMapN P φ y ζ v - fluctMapN P φ y ζ v'‖ ≤ lipZN P ζ * ‖v - v'‖ := by
  have hTB : 0 < P.TB := inv_pos.1 hS.a_pos
  have ha : 0 < (2 * P.TB)⁻¹ := by positivity
  have ha1 : (2 * P.TB)⁻¹ ≤ 1 := by
    rw [mul_inv]
    have := hS.a_le
    linarith
  have h1 := norm_cOut_sub_le (b := burnN P) (X := tildeXN P φ) ha ha1
    (fun ξ ξ' => ‖nzN P ξ.1 ξ.2 - nzN P ξ'.1 ξ'.2‖) (fun q q' hc ξ ξ' => norm_tildeXN_sub_le P φ hS q q' hc ξ ξ')
    (stageInit y) (nstepsN P) (mkPathN P ζ v) (mkPathN P ζ v')
  have h2 : ∑ k, ‖nzN P (mkPathN P ζ v k).1 (mkPathN P ζ v k).2 - nzN P (mkPathN P ζ v' k).1 (mkPathN P ζ v' k).2‖ ≤
      √(∑ k, nzS P (ζ k)) * ‖v - v'‖ := by
    have h3 : ∀ k, ‖nzN P (mkPathN P ζ v k).1 (mkPathN P ζ v k).2 -
        nzN P (mkPathN P ζ v' k).1 (mkPathN P ζ v' k).2‖ ≤
        √(nzS P (ζ k)) * √(∑ j, ‖unflat v k j - unflat v' k j‖ ^ 2) := fun k =>
      norm_nzN_sub_le P (ζ k) (unflat v k) (unflat v' k)
    refine (Finset.sum_le_sum fun k _ => h3 k).trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_))
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun k _ => Real.sq_sqrt (nzS_nonneg P _)
    · rw [← Real.sqrt_sq (norm_nonneg (v - v')), norm_sq_dirSp]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      rfl
  unfold fluctMapN outN stageOutN
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ.le)]
  calc P.γ⁻¹ * ‖(burnN P : ℝ)⁻¹ • (pathMap (cStep (burnN P) (tildeXN P φ)) (nstepsN P) (stageInit y)
          (mkPathN P ζ v)).2.2.1 - (burnN P : ℝ)⁻¹ • (pathMap (cStep (burnN P) (tildeXN P φ)) (nstepsN P)
          (stageInit y) (mkPathN P ζ v')).2.2.1‖
      ≤ P.γ⁻¹ * (((2 * P.TB)⁻¹ * burnN P)⁻¹ * (√(∑ k, nzS P (ζ k)) * ‖v - v'‖)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (by positivity)
    _ = lipZN P ζ * ‖v - v'‖ := by
        unfold lipZN
        rw [mul_inv, inv_inv]
        ring

/-- On the noise event, `L(ζ) ≤ L₀`: `L(ζ)² = κ² Σ_k X(ζ_k)/(B₀ b²) ≤ 5κ²/(2 B₀ b) ≤ 5κ²/(4MT) = L₀²`, with
`B₀ b ≥ 2MT` and `G² T = R² C₀ κ² n`. -/
theorem lipZN_le_L0 (hR : Regime P) (ζ : Fin (nstepsN P) → ZetaN P.B0)
    (h : ∑ k, statX P.B0 (ζ k).1 (ζ k).2 ≤ 5 / 2 * burnN P) : lipZN P ζ ≤ P.L0 := by
  have hB0 := stage_B0_pos hR
  have hB : (0 : ℝ) < P.B0 := Nat.cast_pos.2 hB0
  have hη := stage_η_pos hR
  have hγ := stage_γ_pos hR
  have hC0 := stage_C0_pos hR
  have hG := hR.pos_G
  have hRR := hR.pos_R
  have hκ : 0 < P.κ := lt_of_lt_of_le one_pos (stage_κ_ge hR)
  have hn : (0 : ℝ) < P.n := stage_n_pos P hR
  have hM : (0 : ℝ) < P.M := Nat.cast_pos.2 (by have := stage_M_ge hR; omega)
  have hT : 0 < P.T := div_pos hγ hη
  have hTB : 0 < P.TB := by unfold OctParams.TB; positivity
  -- `B₀ b ≥ 2MT`
  have hnb : 2 * P.T ≤ P.B0 * (nbN P : ℝ) := by
    have := Nat.le_ceil (2 * P.T / P.B0)
    rw [← div_le_iff₀' hB]
    exact this
  have hburn : ((burnN P : ℕ) : ℝ) = P.M * nbN P := by unfold burnN; push_cast; ring
  have hBb : 2 * (P.M * P.T) ≤ P.B0 * burnN P := by
    rw [hburn]
    nlinarith
  have hb : (0 : ℝ) < burnN P := by nlinarith
  -- `G² T = R² C₀ κ² n`
  have hGT : P.G ^ 2 * P.T = P.R ^ 2 * P.C0 * P.κ ^ 2 * P.n := by
    unfold OctParams.T OctParams.γ OctParams.η
    field_simp
  -- `Σ S = h ν Σ X`
  set SX := ∑ k, statX P.B0 (ζ k).1 (ζ k).2 with hSX
  have hSX0 : 0 ≤ SX := Finset.sum_nonneg fun k _ => statX_nonneg P.B0 _ _
  have hS : ∑ k, nzS P (ζ k) = P.h * P.ν * SX := by
    rw [Finset.sum_congr rfl fun k _ => nzS_eq P hB0 hκ.ne' hC0.ne' hn.ne' (ζ k), hSX, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hS0 : 0 ≤ ∑ k, nzS P (ζ k) := Finset.sum_nonneg fun k _ => nzS_nonneg P _
  have hL0 : 0 ≤ P.L0 := by unfold OctParams.L0; positivity
  have hlip : 0 ≤ lipZN P ζ := lipZN_nonneg P hTB.le hγ.le ζ
  rw [← pow_le_pow_iff_left₀ hlip hL0 (by norm_num : (2 : ℕ) ≠ 0)]
  have e1 : lipZN P ζ ^ 2 = P.κ ^ 2 * SX / (P.B0 * burnN P ^ 2) := by
    unfold lipZN
    rw [mul_pow, Real.sq_sqrt hS0, hS]
    unfold OctParams.TB OctParams.h OctParams.ν
    have e : P.T = P.γ / P.η := rfl
    rw [e]
    unfold OctParams.η
    field_simp
    ring
  have e2 : P.L0 ^ 2 = 5 * P.G ^ 2 / (4 * (P.M * P.C0 * P.n) * P.R ^ 2) := by
    unfold OctParams.L0
    rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    ring
  rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  -- `κ² Σ X · 4 M C₀ n R² ≤ 5 G² · B₀ b²`
  have h1 : P.κ ^ 2 * SX * (4 * (P.M * P.C0 * P.n) * P.R ^ 2) ≤
      P.κ ^ 2 * (5 / 2 * burnN P) * (4 * (P.M * P.C0 * P.n) * P.R ^ 2) := by gcongr
  have h2 : P.κ ^ 2 * (P.M * P.C0 * P.n) * P.R ^ 2 = P.M * (P.G ^ 2 * P.T) := by rw [hGT]; ring
  have h3 : 2 * (P.M * (P.G ^ 2 * P.T)) ≤ P.G ^ 2 * (P.B0 * burnN P) := by nlinarith
  nlinarith [mul_pos hB hb]

/-- Item 6 at fixed coins and noise with `L(ζ) ≤ L₀`: the tail of `q_T(x̄̃/γ - E_v x̄̃/γ)` beyond
`(π/2) L₀ E q_T(G) + t` is at most `exp(-t²/(2 ρ² L₀²))`. -/
theorem fluctN_tail {L : ℝ} (hS : StepHyp P φ L) (hγ : 0 < P.γ) (y : E) (ζ : Fin (nstepsN P) → ZetaN P.B0)
    {L0 : ℝ} (hL0 : lipZN P ζ ≤ L0) {T : Set E} (hT : T.Nonempty) {ρ : ℝ} (hM : ∀ p ∈ T, ‖p‖ ≤ ρ) {t : ℝ}
    (ht : 0 ≤ t) :
    (stdGaussian (DirSp (nstepsN P) (P.B0 + 1) E)).real
      {v | Real.pi / 2 * (L0 * ∫ x, supportFn T x ∂stdGaussian E) + t ≤
        supportFn T (fluctMapN P φ y ζ v - ∫ v', fluctMapN P φ y ζ v' ∂stdGaussian (DirSp (nstepsN P) (P.B0 + 1) E))} ≤
      Real.exp (-t ^ 2 / (2 * (ρ * L0) ^ 2)) :=
  measureReal_supportFn_ge_le ((lipZN_nonneg P (inv_pos.1 hS.a_pos).le hγ.le ζ).trans hL0)
    (fun v v' => (fluctN_lip P φ hS hγ y ζ v v').trans (mul_le_mul_of_nonneg_right hL0 (norm_nonneg _))) hT hM ht

end Fluct

end

end BcoDim.Oct30.Stage.N3
