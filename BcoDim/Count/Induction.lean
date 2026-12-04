/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.Induction
public import BcoDim.Count.Spec.Lead
public import BcoDim.Count.EnergyPath
public import BcoDim.Count.PotPath
public import BcoDim.Count.StepEnergy
public import BcoDim.Count.StepPot
public import BcoDim.Count.SignSums
public import BcoDim.Count.LeadSum
public import BcoDim.Count.Output
public import BcoDim.Count.StageKept
public import BcoDim.Count.StageSign
public import BcoDim.Count.InductionAlg

@[expose] public section

/-!
# The induction on a path

`path_induction : PathInductionSpec`. The energy lemma by `energy_path_le` with the stage's energy step
(`energy_stage_le` after `grad_bound_of_energy`), the sign sums (`sum_negPart_sign_le` after `sign_lower_of_stage`) and
the ledgers of (M-ς) and (B-ς); the lead sums (`mul_sum_lead_le` after `lead_bounds_of_stage`); the potential
lemma by `pot_path_le` with the stage's potential step (`pot_stage_le`), the weighted ledger and the ledger of
(M-u); the output lemma by `sub_le_of_potential`. The truncations of the ledgers are inactive on the path: the
solve's event gives `‖ς‖ ≤ r` and the energy at the stage gives `‖θ* - 2x*‖ ≤ Γ_B G/R₀` (`norm_weight_le`).
-/

open Finset
open scoped RealInnerProductSpace

namespace BcoDim.Count

section Reals

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The sign term split at the exact kept part: `⟪θ - T, T⟫ = ⟪θ - x, x⟫ + ⟪θ - 2x, T - x⟫ - ‖T - x‖²`. -/
lemma inner_sub_self_split (θ T x : E) :
    ⟪θ - T, T⟫ = ⟪θ - x, x⟫ + ⟪θ - (2 : ℝ) • x, T - x⟫ - ‖T - x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left]
  rw [real_inner_comm x T]
  ring

/-- `max a 0 = a + max (-a) 0`. -/
lemma max_zero_eq_add_max_neg (a : ℝ) : max a 0 = a + max (-a) 0 := by
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

omit [InnerProductSpace ℝ E] in
/-- `‖a‖² ≤ 2‖b‖² + 2‖a - b‖²`. -/
lemma norm_sq_le_two_mul_add (a b : E) : ‖a‖ ^ 2 ≤ 2 * ‖b‖ ^ 2 + 2 * ‖a - b‖ ^ 2 := by
  have h : ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by
    calc ‖a‖ = ‖b + (a - b)‖ := by rw [add_sub_cancel]
      _ ≤ ‖b‖ + ‖a - b‖ := norm_add_le _ _
  nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg (a - b), sq_nonneg (‖b‖ - ‖a - b‖)]

end Reals

section Weights

variable {γa : ℝ}

lemma wA_mono (hγ : 0 < γa) {i j : ℕ} (hij : i ≤ j) : wA γa i ≤ wA γa j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [wA_succ]; linarith [wa_nonneg hγ (n + 1)]

lemma wa_succ_mono (hγ : 0 < γa) {i j : ℕ} (hij : i ≤ j) : wa γa (i + 1) ≤ wa γa (j + 1) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (wa_mono hγ n)

lemma sum_wa_eq_wA (n : ℕ) : ∑ i ∈ range n, wa γa (i + 1) = wA γa n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, wA_succ]

end Weights


section Path

variable {C : CountParams} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Φ : E → ℝ} {grad : E → E} {M : E → ℝ} {Ψ : ℕ → E → ℝ} {fs : ℝ} {o q₀ u : E} {S : ℕ → Submodule ℝ E}
  {x xm z y gh T xs ws c q pq p₀ : ℕ → E} {k : ℕ}

lemma γa_pos_of_valid (hP : C.toPeelParams.Valid) : 0 < C.γa := by
  unfold CountParams.γa; have := hP.R0_pos; have := hP.pos_G; positivity

/-- The momentum at every state of the path: the centre `y'` of the stage after the state `j` moves from `x j` along
the last step. -/
lemma PathFacts.momentum (hP : C.toPeelParams.Valid)
    (F : PathFacts C Φ grad M Ψ fs o q₀ u S x xm z y gh T xs ws c q pq p₀ k) {j : ℕ} (hj : j ≤ k) {y' : E}
    (hy' : wA C.γa (j + 1) • y' = wA C.γa j • x j + wa C.γa (j + 1) • z j) :
    ∃ β : ℝ, |β| ≤ 1 ∧ y' - x j = β • (x j - xm j) := by
  have hγ := γa_pos_of_valid hP
  cases j with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    have h1 : wA C.γa 1 = wa C.γa 1 := by rw [wA_succ 0, wA_zero, zero_add]
    have ha : 0 < wa C.γa 1 := wa_succ_pos hγ 0
    rw [wA_zero, zero_smul, F.z_zero] at hy'
    simp only [zero_add] at hy'
    rw [h1] at hy'
    have h2 : y' = x 0 := smul_right_injective E ha.ne' hy'
    rw [h2, F.xm_zero]
    simp
  | succ i =>
    have hi : i < k := by omega
    refine ⟨wβ C.γa (i + 2), abs_wβ_le hγ _, ?_⟩
    rw [F.xm_succ i hi]
    exact center_sub_eq_smul hγ i (F.center i hi) (F.x_succ i hi) (F.z_succ i hi) hy'

/-- The bounds that the energy at the state `j` gives at the next centre. -/
lemma PathFacts.grad_bound (hP : C.toPeelParams.Valid) (hC : C.Valid)
    (F : PathFacts C Φ grad M Ψ fs o q₀ u S x xm z y gh T xs ws c q pq p₀ k) {j : ℕ} (hj : j ≤ k)
    (hen : energyAt Φ fs C.γa (x j) (xm j) ≤ C.Emax * C.G) {y' : E}
    (hy' : wA C.γa (j + 1) • y' = wA C.γa j • x j + wa C.γa (j + 1) • z j) :
    C.R0 * ‖grad y'‖ ≤ 2 * √C.Emax * C.G ∧ ‖x j - xm j‖ ≤ C.R0 * √C.Emax ∧ Φ y' - fs ≤ 2 * C.Emax * C.G := by
  obtain ⟨β, hβ, hyβ⟩ := F.momentum hP hj hy'
  exact grad_bound_of_energy E Φ grad (xm j) (x j) y' fs C.γa C.G C.R0 C.Emax β F.smooth F.Φ_ge hP.pos_G
    hP.R0_pos rfl hC.Emax_pos.le hyβ hβ hen

/-- The gradient at the centre of stage `j < k`, from the energy at the state `j`. -/
lemma PathFacts.norm_grad_le (hP : C.toPeelParams.Valid) (hC : C.Valid)
    (F : PathFacts C Φ grad M Ψ fs o q₀ u S x xm z y gh T xs ws c q pq p₀ k) {j : ℕ} (hj : j < k)
    (hen : energyAt Φ fs C.γa (x j) (xm j) ≤ C.Emax * C.G) :
    ‖grad (y j)‖ ≤ 2 * √C.Emax * C.G / C.R0 := by
  have h := (F.grad_bound hP hC hj.le hen (F.center j hj)).1
  rw [le_div_iff₀ hP.R0_pos]
  linarith

/-- The sign term of stage `j < k` split with the ledgers' truncated increments, which are inactive there. -/
lemma PathFacts.sign_split (hP : C.toPeelParams.Valid) (hC : C.Valid)
    (F : PathFacts C Φ grad M Ψ fs o q₀ u S x xm z y gh T xs ws c q pq p₀ k) {j : ℕ} (hj : j < k)
    (hen : energyAt Φ fs C.γa (x j) (xm j) ≤ C.Emax * C.G) :
    ⟪-(S j)ᗮ.starProjection (grad (y j)) - T j, T j⟫ =
      ⟪-(S j)ᗮ.starProjection (grad (y j)) - xs j, xs j⟫
      + truncDot C.rς (clipWeight C.wB (-(S j)ᗮ.starProjection (grad (y j)) - (2 : ℝ) • xs j)) (T j - xs j)
      - truncSqNorm C.rς (T j - xs j) := by
  have ht0 : 0 ≤ C.t0star := Real.sqrt_nonneg _
  have hw := norm_weight_le (S j) (Ψ j) (gh j) (grad (y j)) (xs j) (pq j) (p₀ j) C.t0star ht0 (F.xs_mem j hj)
    (F.pq_mem j hj) (F.p₀_mem j hj) (F.prox_xs j hj) (F.prox_pq j hj) (F.prox_p₀ j hj) (F.Ψ_range j hj)
  have hg := F.norm_grad_le hP hC hj hen
  have he := F.err j hj
  have hwB : ‖-(S j)ᗮ.starProjection (grad (y j)) - (2 : ℝ) • xs j‖ ≤ C.wB := by
    rw [CountParams.wB_eq hP]; linarith
  have hs := F.solve j hj
  rw [clipWeight, ite_eq_left hwB, truncDot, ite_eq_left hs, truncSqNorm, ite_eq_left hs]
  exact inner_sub_self_split _ _ _

/-- The kept part of stage `j < k`: `‖x*‖ ≤ a_max + t₀⋆` and `λ' ‖x*‖ ≤ R`. -/
lemma PathFacts.norm_xs_le (hP : C.toPeelParams.Valid) (hC : C.Valid)
    (F : PathFacts C Φ grad M Ψ fs o q₀ u S x xm z y gh T xs ws c q pq p₀ k) {j : ℕ} (hj : j < k) :
    ‖xs j‖ ≤ C.amax + C.t0star ∧ C.lam * ‖xs j‖ ≤ C.R := by
  have ht0 : 0 ≤ C.t0star := Real.sqrt_nonneg _
  have h := norm_prox_le_add (S j) (Ψ j) (-(S j)ᗮ.starProjection (gh j)) (xs j) (p₀ j) C.t0star ht0
    (F.xs_mem j hj) (F.p₀_mem j hj) (F.prox_xs j hj) (F.prox_p₀ j hj) (F.Ψ_range j hj)
  have h1 : ‖-(S j)ᗮ.starProjection (gh j)‖ ≤ C.amax := by
    rw [norm_neg]; exact ((S j)ᗮ.norm_starProjection_apply_le (gh j)).trans (F.gh_le j hj)
  have h2 : ‖xs j‖ ≤ C.amax + C.t0star := by linarith
  refine ⟨h2, ?_⟩
  have hlam := (C.consts_nonneg hP hC).2.1
  calc C.lam * ‖xs j‖ ≤ C.lam * (C.amax + C.t0star) := mul_le_mul_of_nonneg_left h2 hlam.le
    _ ≤ C.R := hP.kept

/-- The ratio of the cut's noise: `2 b_F G λ'/(κ_f b₀) ≤ ρ`. -/
lemma noise_ratio_le (hP : C.toPeelParams.Valid) (hC : C.Valid) :
    2 * C.bF * C.G * C.lam / (C.κf * C.b0) ≤ C.ρ := by
  have hn : (0 : ℝ) < C.n := by exact_mod_cast hP.pos_n
  have hAp := hP.Ap_pos; have hCB := hP.CB_pos; have hτ := hP.τ0_pos; have hh := hP.h_pos
  have hCb := hP.Cb_pos; have hbF := hP.bF_pos; have hG := hP.pos_G
  have heq : 2 * C.bF * C.G * C.lam / (C.κf * C.b0) = C.bF * C.CB / C.Cb * (2 * C.G / C.τ0) := by
    unfold PeelParams.lam PeelParams.κf PeelParams.b0
    field_simp
  have hcut : 2 * C.G / C.τ0 ≤ C.cut2 := by rw [div_le_iff₀ hτ]; exact hC.noise_cut
  rw [heq, PeelParams.ρ, show C.cut2 * C.bF * C.CB / C.Cb = C.bF * C.CB / C.Cb * C.cut2 by ring]
  exact mul_le_mul_of_nonneg_left hcut (by positivity)

end Path

section Sums

variable {C : CountParams} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Φ : E → ℝ} {grad : E → E} {M : E → ℝ} {Ψ : ℕ → E → ℝ} {fs : ℝ} {o q₀ u : E} {S : ℕ → Submodule ℝ E}
  {x xm z y gh T xs ws c q pq p₀ : ℕ → E} {k : ℕ}

/-- The span's error in the cut's units: `2 b_F G/R + ‖Π_S e‖ ≤ (b_F + b_S) G/D`. -/
lemma PathFacts.cutL_le (hP : C.toPeelParams.Valid)
    (F : PathFacts C Φ grad M Ψ fs o q₀ u S x xm z y gh T xs ws c q pq p₀ k) {j : ℕ} (hj : j < k) :
    2 * C.bF * C.G / C.R + ‖(S j).starProjection (gh j - grad (y j))‖ ≤ (C.bF + C.bS) * C.G / C.D := by
  have hD := hP.D_pos
  have h1 : 2 * C.bF * C.G / C.R = C.bF * C.G / C.D := by
    unfold PeelParams.R; field_simp
  have h2 : ‖(S j).starProjection (gh j - grad (y j))‖ ≤ C.bS * C.G / C.D := by
    rw [le_div_iff₀ hD, mul_comm]; exact F.span j hj
  rw [h1, add_mul, add_div]
  linarith

/-- The sign term of stage `j < k` from below, in the form that the sign sums read. -/
lemma PathFacts.sign_lower (hP : C.toPeelParams.Valid) (hC : C.Valid)
    (F : PathFacts C Φ grad M Ψ fs o q₀ u S x xm z y gh T xs ws c q pq p₀ k) {j : ℕ} (hj : j < k) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 2 * (C.κf / C.lam) * C.δt + (C.bF + C.bS) * C.G / C.D ∧
      -(2 * C.bF * C.G / C.lam) - (1 + C.ρ) * (C.κf / C.lam) * ‖(S j)ᗮ.starProjection q₀‖ * ‖xs j‖
        - a ^ 2 / (2 * C.ε) ≤ ⟪-(S j)ᗮ.starProjection (grad (y j)) - xs j, xs j⟫ := by
  obtain ⟨hγ, hlam, hκf, hε, hρ0, -⟩ := C.consts_nonneg hP hC
  have hb0 : 0 < C.b0 := by unfold PeelParams.b0; have := hP.Cb_pos; have := hP.h_pos; positivity
  have hR : 0 < C.R := by unfold PeelParams.R; have := hP.D_pos; positivity
  have hN : 0 ≤ 2 * C.bF * C.G := by have := hP.bF_pos; have := hP.pos_G; positivity
  have hρ1 : C.ρ ≤ 1 := hP.ρ_le.trans (by norm_num)
  exact sign_lower_of_stage (S j) M (Ψ j) o q₀ (c j) (gh j) (grad (y j)) (xs j) (ws j) C.lam C.κf C.ε C.b0 C.R
    (2 * C.bF * C.G) C.ρ C.δt (C.clip * C.η) ((C.bF + C.bS) * C.G / C.D) F.M_convex hlam hκf hε hb0 hR hN
    (noise_ratio_le hP hC) hρ1 (F.far j hj) (F.c_mem j hj) (F.xs_mem j hj) (F.ws_mem j hj)
    (F.norm_xs_le hP hC hj).2 F.q₀_sub (F.prox_xs j hj) (F.Ψ_xs j hj) (F.Ψ_zero j hj) (F.tilt j hj) F.q₀_le
    hP.ρ_resid (F.cutL_le hP hj)

/-- The squares of the kept parts before stage `j < k`, from the energies up to the state `j` and the ledger of
(B-ς): `Σ_{i<j} ‖x*_i‖² ≤ X_max`. -/
lemma PathFacts.sum_sq_xs_le (hP : C.toPeelParams.Valid) (hC : C.Valid)
    (F : PathFacts C Φ grad M Ψ fs o q₀ u S x xm z y gh T xs ws c q pq p₀ k) {j : ℕ} (hj : j < k)
    (hE : energyAt Φ fs C.γa (x j) (xm j) + C.γa / 4 * ∑ l ∈ range j, ‖(S l).starProjection (gh l) - T l‖ ^ 2 ≤
      C.Emax * C.G) :
    ∑ i ∈ range j, ‖xs i‖ ^ 2 ≤ C.Xmax := by
  obtain ⟨hγ, -, -, -, -, -, -, -, -, -, -, -, -, -, hbς, -⟩ := C.consts_nonneg hP hC
  have hG := hP.pos_G
  have hen0 : 0 ≤ energyAt Φ fs C.γa (x j) (xm j) := by
    unfold energyAt; have := F.Φ_ge (x j); positivity
  -- the steps' squares
  have hg : ∑ l ∈ range j, ‖(S l).starProjection (gh l) - T l‖ ^ 2 ≤ 4 * C.Emax * C.G / C.γa := by
    rw [le_div_iff₀ hγ]; nlinarith
  -- the solve's errors' squares, from the ledger of (B-ς)
  have hq : ∑ l ∈ range j, ‖T l - xs l‖ ^ 2 ≤ C.bς * C.G / C.γa := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simp only [range_zero, sum_empty]; positivity
    · have hl := F.ledger_sq (j - 1) (by omega)
      rw [Nat.sub_add_cancel hpos] at hl
      have heq : ∑ l ∈ range j, truncSqNorm C.rς (T l - xs l) = ∑ l ∈ range j, ‖T l - xs l‖ ^ 2 :=
        sum_congr rfl fun l hl' => by
          rw [truncSqNorm, ite_eq_left (F.solve l (by simp at hl'; omega))]
      rw [heq] at hl
      rw [le_div_iff₀ hγ]; linarith
  have hterm : ∀ l ∈ range j, ‖xs l‖ ^ 2 ≤ 2 * ‖(S l).starProjection (gh l) - T l‖ ^ 2 + 2 * ‖T l - xs l‖ ^ 2 := by
    intro l hl
    have hlk : l < k := by simp at hl; omega
    have h1 := norm_sq_le_two_mul_add (xs l) (T l)
    have h2 : ‖T l‖ ≤ ‖(S l).starProjection (gh l) - T l‖ := norm_le_norm_step (S l) (F.T_mem l hlk)
    have h3 : ‖T l‖ ^ 2 ≤ ‖(S l).starProjection (gh l) - T l‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [norm_sub_rev] at h1
    linarith
  calc ∑ i ∈ range j, ‖xs i‖ ^ 2
      ≤ ∑ l ∈ range j, (2 * ‖(S l).starProjection (gh l) - T l‖ ^ 2 + 2 * ‖T l - xs l‖ ^ 2) := sum_le_sum hterm
    _ = 2 * ∑ l ∈ range j, ‖(S l).starProjection (gh l) - T l‖ ^ 2 + 2 * ∑ l ∈ range j, ‖T l - xs l‖ ^ 2 := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 2 * (4 * C.Emax * C.G / C.γa) + 2 * (C.bς * C.G / C.γa) := by linarith
    _ = C.Xmax := CountParams.Xmax_eq hP

/-- The sign sums along the path, at a stage `j < k` whose state and the states before it have their
energies bounded. -/
lemma PathFacts.sign_sum_le (hP : C.toPeelParams.Valid) (hC : C.Valid) (hk : k ≤ C.K)
    (F : PathFacts C Φ grad M Ψ fs o q₀ u S x xm z y gh T xs ws c q pq p₀ k) {j : ℕ} (hj : j < k)
    (hE : energyAt Φ fs C.γa (x j) (xm j) + C.γa / 4 * ∑ l ∈ range j, ‖(S l).starProjection (gh l) - T l‖ ^ 2 ≤
      C.Emax * C.G) :
    C.γa * ∑ i ∈ range (j + 1), max (-⟪-(S i)ᗮ.starProjection (grad (y i)) - xs i, xs i⟫) 0 ≤ C.csign * C.G := by
  obtain ⟨hγ, hlam, hκf, hε, hρ0, hcmax, ht0, -⟩ := C.consts_nonneg hP hC
  have hsl : ∀ i < k, ∃ a : ℝ, 0 ≤ a ∧ a ≤ 2 * (C.κf / C.lam) * C.δt + (C.bF + C.bS) * C.G / C.D ∧
      -(2 * C.bF * C.G / C.lam) - (1 + C.ρ) * (C.κf / C.lam) * ‖(S i)ᗮ.starProjection q₀‖ * ‖xs i‖
        - a ^ 2 / (2 * C.ε) ≤ ⟪-(S i)ᗮ.starProjection (grad (y i)) - xs i, xs i⟫ :=
    fun i hi => F.sign_lower hP hC hi
  choose! aF haF using hsl
  have hA : 0 ≤ 2 * (C.κf / C.lam) * C.δt := by have := hP.δt_pos; positivity
  have hB : 0 ≤ (C.bF + C.bS) * C.G / C.D := by
    have := hP.bF_pos; have := hC.bS_nonneg; have := hP.pos_G; have := hP.D_pos; positivity
  have hN : 0 ≤ 2 * C.bF * C.G := by have := hP.bF_pos; have := hP.pos_G; positivity
  have h := sum_negPart_sign_le j C.K (fun i => ⟪-(S i)ᗮ.starProjection (grad (y i)) - xs i, xs i⟫)
    (fun _ => 2 * C.bF * C.G) (fun i => ‖(S i)ᗮ.starProjection q₀‖) aF (fun i => ‖xs i‖) C.γa C.lam C.ε C.ρ
    (C.κf / C.lam) (2 * C.bF * C.G) (C.clip * C.η) (2 * (C.κf / C.lam) * C.δt) ((C.bF + C.bS) * C.G / C.D)
    C.amax C.t0star C.Xmax hγ hlam hε hρ0 (div_nonneg hκf.le hlam.le) hA hB (by omega)
    (fun i _ => norm_nonneg _) (fun i hi => (haF i (by omega)).2.2) (fun i _ => ⟨hN, le_rfl⟩)
    (fun i _ => ⟨norm_nonneg _, ((S i)ᗮ.norm_starProjection_apply_le q₀).trans F.q₀_le⟩)
    (fun i hi => ⟨(haF i (by omega)).1, (haF i (by omega)).2.1⟩)
    (F.sum_sq_xs_le hP hC hj hE) (F.norm_xs_le hP hC hj).1
  rw [CountParams.csign_eq hP] at h
  exact h

end Sums

section Energy

variable {C : CountParams} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Φ : E → ℝ} {grad : E → E} {M : E → ℝ} {Ψ : ℕ → E → ℝ} {fs : ℝ} {o q₀ u : E} {S : ℕ → Submodule ℝ E}
  {x xm z y gh T xs ws c q pq p₀ : ℕ → E} {k : ℕ}

lemma PathFacts.energy_nonneg (F : PathFacts C Φ grad M Ψ fs o q₀ u S x xm z y gh T xs ws c q pq p₀ k)
    (hγ : 0 < C.γa) (j : ℕ) : 0 ≤ energyAt Φ fs C.γa (x j) (xm j) := by
  unfold energyAt
  exact add_nonneg (sub_nonneg.mpr (F.Φ_ge _)) (div_nonneg (sq_nonneg _) (by linarith))

/-- The energy lemma along the path: the energy at every state `j ≤ k` with the steps' squares, and the sums of
the sign terms up to it. -/
lemma PathFacts.energy (hP : C.toPeelParams.Valid) (hC : C.Valid) (hk : k ≤ C.K)
    (F : PathFacts C Φ grad M Ψ fs o q₀ u S x xm z y gh T xs ws c q pq p₀ k) :
    ∀ j ≤ k, energyAt Φ fs C.γa (x j) (xm j) + C.γa / 4 * ∑ i ∈ range j, ‖(S i).starProjection (gh i) - T i‖ ^ 2 ≤
        C.Emax * C.G ∧
      C.γa * ∑ i ∈ range j, ⟪-(S i)ᗮ.starProjection (grad (y i)) - xs i, xs i⟫ ≤ C.cZB * C.G := by
  obtain ⟨hγ, -, -, -, -, -, -, -, -, -, -, hcs, -, hmς, hbς, -⟩ := C.consts_nonneg hP hC
  obtain ⟨spn, hspn_def⟩ : ∃ s : ℝ, s = C.R0 / C.D * (2 * C.bS * √C.Emax + C.bS ^ 2 / 2 * (C.R0 / C.D)) :=
    ⟨_, rfl⟩
  have hspn : 0 ≤ spn := by
    rw [hspn_def]; have := hC.bS_nonneg; have := hP.R0_pos; have := hP.D_pos; positivity
  have hKspn : (k : ℝ) * spn ≤ C.spanE := by
    rw [← CountParams.K_mul_spanStep, ← hspn_def]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hspn
  have hbud : C.E0 + k * spn + C.csign + C.mς + C.bς ≤ C.Emax := by
    have := CountParams.budget_le hC; linarith
  have hen0 : energyAt Φ fs C.γa (x 0) (xm 0) ≤ C.E0 * C.G := by
    rw [F.xm_zero]; unfold energyAt; rw [sub_self, norm_zero]
    have := F.start; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero]
    exact this
  have hstep : ∀ j < k, energyAt Φ fs C.γa (x j) (xm j) ≤ C.Emax * C.G →
      energyAt Φ fs C.γa (x (j + 1)) (xm (j + 1)) + C.γa / 4 * ‖(S j).starProjection (gh j) - T j‖ ^ 2 ≤
        energyAt Φ fs C.γa (x j) (xm j) - C.γa * (⟪-(S j)ᗮ.starProjection (grad (y j)) - xs j, xs j⟫
          + truncDot C.rς (clipWeight C.wB (-(S j)ᗮ.starProjection (grad (y j)) - (2 : ℝ) • xs j)) (T j - xs j)
          - truncSqNorm C.rς (T j - xs j)) + spn * C.G := by
    intro j hj hen
    obtain ⟨hgy, hxx, -⟩ := F.grad_bound hP hC hj.le hen (F.center j hj)
    obtain ⟨β, hβ, hyβ⟩ := F.momentum hP hj.le (F.center j hj)
    have hES := energy_stage_le E (S j) Φ grad (xm j) (x j) (y j) (gh j) (T j) fs C.γa C.G C.R0 C.D C.Emax C.bS β
      F.smooth hP.pos_G hP.R0_pos hP.D_pos rfl hC.Emax_pos.le hC.bS_nonneg hyβ hβ (F.step_mem j hj)
      (F.T_mem j hj) (F.span j hj) hgy hxx
    rw [F.sign_split hP hC hj hen, ← hspn_def] at hES
    rw [F.xm_succ j hj, F.x_succ j hj]
    linarith
  have hEP := energy_path_le k (fun j => energyAt Φ fs C.γa (x j) (xm j))
    (fun j => ‖(S j).starProjection (gh j) - T j‖ ^ 2)
    (fun j => ⟪-(S j)ᗮ.starProjection (grad (y j)) - xs j, xs j⟫
      + truncDot C.rς (clipWeight C.wB (-(S j)ᗮ.starProjection (grad (y j)) - (2 : ℝ) • xs j)) (T j - xs j)
      - truncSqNorm C.rς (T j - xs j))
    (fun j => ⟪-(S j)ᗮ.starProjection (grad (y j)) - xs j, xs j⟫)
    (fun j => truncDot C.rς (clipWeight C.wB (-(S j)ᗮ.starProjection (grad (y j)) - (2 : ℝ) • xs j)) (T j - xs j))
    (fun j => truncSqNorm C.rς (T j - xs j)) C.γa C.G C.Emax C.E0 spn C.csign C.mς C.bς hγ hP.pos_G hspn hcs hmς
    hbς hen0 (F.energy_nonneg hγ) (fun j => sq_nonneg _) hstep (fun j _ => rfl)
    (fun j hj H => F.sign_sum_le hP hC hk hj (H j le_rfl)) F.ledger_sign F.ledger_sq hbud
  intro j hj
  obtain ⟨h1, h2⟩ := hEP j hj
  refine ⟨h1, h2.trans ?_⟩
  rw [← CountParams.cZB_eq]
  exact mul_le_mul_of_nonneg_right (by linarith) hP.pos_G.le

end Energy

section Lead

variable {C : CountParams} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Φ : E → ℝ} {grad : E → E} {M : E → ℝ} {Ψ : ℕ → E → ℝ} {fs : ℝ} {o q₀ u : E} {S : ℕ → Submodule ℝ E}
  {x xm z y gh T xs ws c q pq p₀ : ℕ → E} {k : ℕ}

/-- The lead of a stage on the comparator over `λ'`: twice the gap `Λ`, the additive term, and the
tilt's and the partial minimum's share on the offset `2 o/λ' - Π_S(u/λ')`. -/
noncomputable def leadAt (C : CountParams) (M : E → ℝ) (o u : E) (S : Submodule ℝ E) (q c xs ws : E) : ℝ :=
  2 * leadGap M o C.lam C.κf q (xs + ws) + C.κf / C.lam ^ 2 * C.leadAdd
    + (‖c‖ + C.ε * ‖ws‖) * ‖(2 : ℝ) • (C.lam⁻¹ • o) - S.starProjection (C.lam⁻¹ • u)‖

/-- The lead of stage `j < k` on the comparator and the bound of its gap. -/
lemma PathFacts.lead_stage (hP : C.toPeelParams.Valid) (hC : C.Valid)
    (F : PathFacts C Φ grad M Ψ fs o q₀ u S x xm z y gh T xs ws c q pq p₀ k) {j : ℕ} (hj : j < k) :
    0 ≤ leadGap M o C.lam C.κf (q j) (xs j + ws j) ∧
      ⟪-(S j)ᗮ.starProjection (gh j) - xs j, u⟫ ≤ C.lam * leadAt C M o u (S j) (q j) (c j) (xs j) (ws j) ∧
      leadGap M o C.lam C.κf (q j) (xs j + ws j) ≤ ⟪-(S j)ᗮ.starProjection (grad (y j)) - xs j, xs j⟫
        + 2 * C.bF * C.G / C.lam + C.κf / C.lam ^ 2 * (C.lo * (C.C1 * C.h))
        + (‖c j‖ + (2 * C.bF * C.G / C.R + ‖(S j).starProjection (gh j - grad (y j))‖)) * ‖ws j‖
        - C.ε * ‖ws j‖ ^ 2 ∧
      C.lam * ‖(2 : ℝ) • (C.lam⁻¹ • o) - (S j).starProjection (C.lam⁻¹ • u)‖ ≤ 2 * ‖o‖ + ‖u‖ := by
  obtain ⟨-, hlam, hκf, hε, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hLc, -⟩ := C.consts_nonneg hP hC
  have hb0 : 0 < C.b0 := by unfold PeelParams.b0; have := hP.Cb_pos; have := hP.h_pos; positivity
  have hR : 0 < C.R := by unfold PeelParams.R; have := hP.D_pos; positivity
  have hN : 0 ≤ 2 * C.bF * C.G := by have := hP.bF_pos; have := hP.pos_G; positivity
  have hρ1 : C.ρ ≤ 1 := hP.ρ_le.trans (by norm_num)
  exact lead_bounds_of_stage (S j) M o u (q j) (c j) (gh j) (grad (y j)) (xs j) (ws j) C.lam C.κf C.ε C.b0 C.R
    (2 * C.bF * C.G) fs C.leadAdd (C.lo * (C.C1 * C.h)) F.M_convex hlam hκf hε.le hb0 hR hN
    ((noise_ratio_le hP hC).trans hρ1) hLc (F.far j hj) (F.c_mem j hj) (F.xs_mem j hj) (F.ws_mem j hj)
    (F.o_mem j hj) (F.norm_xs_le hP hC hj).2 F.M_ge F.Mo_le (F.q_sub j hj) (F.q_split j hj) (F.lead j hj)

lemma PathFacts.leadAt_nonneg (hP : C.toPeelParams.Valid) (hC : C.Valid)
    (F : PathFacts C Φ grad M Ψ fs o q₀ u S x xm z y gh T xs ws c q pq p₀ k) {j : ℕ} (hj : j < k) :
    0 ≤ leadAt C M o u (S j) (q j) (c j) (xs j) (ws j) := by
  obtain ⟨-, hlam, hκf, hε, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hLc, -⟩ := C.consts_nonneg hP hC
  have h := (F.lead_stage hP hC hj).1
  unfold leadAt
  positivity

/-- The sums of the leads: `λ' Σ_{i ≤ j} ℓ_i ≤ c_lead τ₀ K` for `j < k`, from the sums of the
sign terms up to the state `j + 1`. -/
lemma PathFacts.lead_sum (hP : C.toPeelParams.Valid) (hC : C.Valid) (hk : k ≤ C.K)
    (F : PathFacts C Φ grad M Ψ fs o q₀ u S x xm z y gh T xs ws c q pq p₀ k) {j : ℕ} (hj : j < k)
    (hZ : C.γa * ∑ i ∈ range (j + 1), ⟪-(S i)ᗮ.starProjection (grad (y i)) - xs i, xs i⟫ ≤ C.cZB * C.G) :
    C.lam * ∑ i ∈ range (j + 1), leadAt C M o u (S i) (q i) (c i) (xs i) (ws i) ≤ C.cLead * C.τ0 * C.K := by
  obtain ⟨hγ, hlam, hκf, hε, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hLc, -⟩ := C.consts_nonneg hP hC
  have hbF := hP.bF_pos; have hG := hP.pos_G; have hD := hP.D_pos; have hbS := hC.bS_nonneg
  have hR : 0 < C.R := by unfold PeelParams.R; positivity
  have hN : 0 ≤ 2 * C.bF * C.G := by positivity
  have hlev : 0 ≤ C.lo * (C.C1 * C.h) := by
    have := hC.lo_nonneg; have := hC.C1_nonneg; have := hP.h_pos; positivity
  have hoff : 2 * ‖o‖ + ‖u‖ ≤ C.pOff := by
    unfold CountParams.pOff; linarith [F.o_le, F.u_le]
  have h := mul_sum_lead_le j C.K
    (fun i => leadAt C M o u (S i) (q i) (c i) (xs i) (ws i))
    (fun i => leadGap M o C.lam C.κf (q i) (xs i + ws i))
    (fun i => ⟪-(S i)ᗮ.starProjection (grad (y i)) - xs i, xs i⟫)
    (fun _ => 2 * C.bF * C.G) (fun i => ‖c i‖)
    (fun i => ‖(2 : ℝ) • (C.lam⁻¹ • o) - (S i).starProjection (C.lam⁻¹ • u)‖)
    (fun i => 2 * C.bF * C.G / C.R + ‖(S i).starProjection (gh i - grad (y i))‖)
    (fun i => ‖ws i‖)
    C.lam C.κf C.ε C.leadAdd (C.lo * (C.C1 * C.h)) (C.cZB * C.G / C.γa) (2 * C.bF * C.G) C.cmax C.pOff
    ((C.bF + C.bS) * C.G / C.D) hlam hκf hε hLc hlev (by omega)
    (fun i _ => rfl)
    (fun i hi => (F.lead_stage hP hC (by omega : i < k)).2.2.1)
    (fun i _ => norm_nonneg _)
    (fun i _ => ⟨hN, le_rfl⟩)
    (fun i hi => ⟨norm_nonneg _, F.tilt_le i (by omega)⟩)
    (fun i hi => ⟨norm_nonneg _, (F.lead_stage hP hC (by omega : i < k)).2.2.2.trans hoff⟩)
    (fun i hi => ⟨by positivity, F.cutL_le hP (by omega : i < k)⟩)
    (by rw [le_div_iff₀ hγ, mul_comm]; exact hZ)
  rw [CountParams.lead_eq hP] at h
  exact h

end Lead

section Potential

variable {C : CountParams} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Φ : E → ℝ} {grad : E → E} {M : E → ℝ} {Ψ : ℕ → E → ℝ} {fs : ℝ} {o q₀ u : E} {S : ℕ → Submodule ℝ E}
  {x xm z y gh T xs ws c q pq p₀ : ℕ → E} {k : ℕ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma truncSqNorm_nonneg (r : ℝ) (s : E) : 0 ≤ truncSqNorm r s := by
  unfold truncSqNorm; split_ifs <;> positivity

/-- The bracket of the potential lemma's bound is at most `c'_pot(P̄)`: the span's steps, the sign
level, the two (M-ς) and (B-ς) levels, the drift and the comparator's ledger. -/
lemma pot_bracket_le (hP : C.toPeelParams.Valid) (hC : C.Valid) {k : ℕ} (hk : k ≤ C.K) :
    k * (C.R0 / C.D * (C.bS * √C.Emax + C.bS ^ 2 / 2 * (C.R0 / C.D))) + C.csign + C.mς + C.bς
      + (C.bF + C.bS * (1 + √(2 * C.Pbar + C.uLev * C.kr ^ 2))) + C.bu ≤ C.cpot C.Pbar := by
  have hmE2 := (C.consts_nonneg hP hC).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hD := hP.D_pos
  have hkK : (k : ℝ) ≤ C.K := Nat.cast_le.mpr hk
  have hsps0 : 0 ≤ C.R0 / C.D * (C.bS * √C.Emax + C.bS ^ 2 / 2 * (C.R0 / C.D)) := by
    have := hP.R0_pos; have := hC.bS_nonneg; positivity
  have hks : (k : ℝ) * (C.R0 / C.D * (C.bS * √C.Emax + C.bS ^ 2 / 2 * (C.R0 / C.D)))
      ≤ C.kr * (C.bS * √C.Emax + C.bS ^ 2 / 2 * (C.R0 / C.D)) := by
    calc (k : ℝ) * (C.R0 / C.D * (C.bS * √C.Emax + C.bS ^ 2 / 2 * (C.R0 / C.D)))
        ≤ (C.K : ℝ) * (C.R0 / C.D * (C.bS * √C.Emax + C.bS ^ 2 / 2 * (C.R0 / C.D))) :=
          mul_le_mul_of_nonneg_right hkK hsps0
      _ = C.kr * (C.bS * √C.Emax + C.bS ^ 2 / 2 * (C.R0 / C.D)) := by unfold CountParams.kr; ring
  have hsum : C.csign + C.mς + C.bς = C.Bpi + C.mE2 := by
    unfold CountParams.mς CountParams.bς CountParams.Bpi CountParams.pert CountParams.kr; ring
  have hbu : C.bu ≤ C.bsv := by
    unfold CountParams.bu
    rw [div_le_iff₀ hD]
    exact mul_le_mul_of_nonneg_left hC.D1_le hC.bsv_pos.le
  unfold CountParams.cpot
  linarith

/-- The start of the potential: `P₀ = ‖x₀ - u‖²/2 ≤ (1 + √2)² D₁²/2`. -/
lemma PathFacts.pot_zero_le (F : PathFacts C Φ grad M Ψ fs o q₀ u S x xm z y gh T xs ws c q pq p₀ k) :
    potentialAt Φ (wA C.γa 0) u (x 0) (z 0) ≤ C.P0 := by
  unfold potentialAt CountParams.P0
  rw [wA_zero, zero_mul, zero_add, F.z_zero]
  have h : ‖x 0 - u‖ ^ 2 ≤ ((1 + √2) * C.D1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) F.start_u 2
  rw [mul_pow] at h
  linarith

/-- The mirror point stays near the comparator while the potential is bounded: `‖z_j - u‖ ≤ ζ D`,
`ζ = (2 P̄ + uLev (K R₀/D)²)^{1/2}`. -/
lemma PathFacts.norm_z_sub_le (hP : C.toPeelParams.Valid)
    (F : PathFacts C Φ grad M Ψ fs o q₀ u S x xm z y gh T xs ws c q pq p₀ k) {j : ℕ} (hj : j ≤ C.K)
    (hpo : potentialAt Φ (wA C.γa j) u (x j) (z j) ≤ C.Pbar * C.D ^ 2) :
    ‖z j - u‖ ≤ √(2 * C.Pbar + C.uLev * C.kr ^ 2) * C.D := by
  have hγ := γa_pos_of_valid hP
  have hG := hP.pos_G; have hD := hP.D_pos
  have hA0 : 0 ≤ wA C.γa j := wA_nonneg hγ j
  have hAK : wA C.γa j ≤ C.γa * C.K ^ 2 := (wA_mono hγ hj).trans (wA_le hγ C.K)
  have hux : Φ u - Φ (x j) ≤ C.uLev * C.G := by linarith [F.Φ_ge (x j), F.Φu_le]
  have hul : 0 ≤ C.uLev * C.G := by linarith [F.Φ_ge u, F.Φu_le]
  have h1 : wA C.γa j * (Φ u - Φ (x j)) ≤ C.γa * C.K ^ 2 * (C.uLev * C.G) :=
    (mul_le_mul_of_nonneg_left hux hA0).trans (mul_le_mul_of_nonneg_right hAK hul)
  have hId : C.γa * (C.K : ℝ) ^ 2 * C.G = C.kr ^ 2 / 2 * C.D ^ 2 := by
    unfold CountParams.γa CountParams.kr; field_simp
  have h2 : C.γa * C.K ^ 2 * (C.uLev * C.G) = C.uLev * C.kr ^ 2 / 2 * C.D ^ 2 := by
    rw [show C.γa * C.K ^ 2 * (C.uLev * C.G) = C.uLev * (C.γa * C.K ^ 2 * C.G) by ring, hId]; ring
  unfold potentialAt at hpo
  have hsq : ‖z j - u‖ ^ 2 ≤ (2 * C.Pbar + C.uLev * C.kr ^ 2) * C.D ^ 2 := by
    have h3 : -(wA C.γa j * (Φ (x j) - Φ u)) = wA C.γa j * (Φ u - Φ (x j)) := by ring
    nlinarith
  have hD2 : 0 < C.D ^ 2 := by positivity
  have hnn : 0 ≤ 2 * C.Pbar + C.uLev * C.kr ^ 2 := by
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.mp hneg) hD2
    linarith [sq_nonneg ‖z j - u‖]
  have hsq' : (√(2 * C.Pbar + C.uLev * C.kr ^ 2) * C.D) ^ 2 = (2 * C.Pbar + C.uLev * C.kr ^ 2) * C.D ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hnn]
  rw [← hsq'] at hsq
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- One stage of the potential (the potential lemma at stage `j < k`), with the sign term split and the lead. -/
lemma PathFacts.pot_step (hP : C.toPeelParams.Valid) (hC : C.Valid) (hk : k ≤ C.K)
    (F : PathFacts C Φ grad M Ψ fs o q₀ u S x xm z y gh T xs ws c q pq p₀ k)
    (hen : ∀ j ≤ k, energyAt Φ fs C.γa (x j) (xm j) ≤ C.Emax * C.G) {j : ℕ} (hj : j < k)
    (hpo : potentialAt Φ (wA C.γa j) u (x j) (z j) ≤ C.Pbar * C.D ^ 2) :
    potentialAt Φ (wA C.γa (j + 1)) u (x (j + 1)) (z (j + 1)) ≤ potentialAt Φ (wA C.γa j) u (x j) (z j)
      + wA C.γa (j + 1) * (C.R0 / C.D * (C.bS * √C.Emax + C.bS ^ 2 / 2 * (C.R0 / C.D)) * C.G
        - C.γa * (⟪-(S j)ᗮ.starProjection (grad (y j)) - xs j, xs j⟫
          + truncDot C.rς (clipWeight C.wB (-(S j)ᗮ.starProjection (grad (y j)) - (2 : ℝ) • xs j)) (T j - xs j)
          - truncSqNorm C.rς (T j - xs j)))
      + wa C.γa (j + 1) * (C.lam * leadAt C M o u (S j) (q j) (c j) (xs j) (ws j) - truncDot C.rς u (T j - xs j)
        + (C.bF + C.bS * (1 + √(2 * C.Pbar + C.uLev * C.kr ^ 2))) * C.G) := by
  have hγ := γa_pos_of_valid hP
  have hz := F.norm_z_sub_le hP (hj.le.trans hk) hpo
  have hgy := (F.grad_bound hP hC hj.le (hen j hj.le) (F.center j hj)).1
  have hu : ‖u‖ ≤ C.D := F.u_le.trans hC.D1_le
  have hPS := pot_stage_le E (S j) Φ grad (x j) (y j) (z j) u (gh j) (T j) C.γa C.G C.R0 C.D C.Emax C.bS C.bF
    (√(2 * C.Pbar + C.uLev * C.kr ^ 2)) (wA C.γa j) (wA C.γa (j + 1)) (wa C.γa (j + 1))
    F.smooth hP.pos_G hP.R0_pos hP.D_pos rfl hC.Emax_pos.le hC.bS_nonneg (Real.sqrt_nonneg _) (wA_nonneg hγ j)
    (wa_nonneg hγ (j + 1)) (wA_succ j) (wa_sq hγ j) (F.center j hj) (F.z_mem j hj) (F.T_mem j hj) (F.span j hj)
    (F.far_u j hj) hu hz hgy
  rw [← F.x_succ j hj, ← F.z_succ j hj, F.sign_split hP hC hj (hen j hj.le)] at hPS
  have hlead := (F.lead_stage hP hC hj).2.1
  have hXu : truncDot C.rς u (T j - xs j) = ⟪u, T j - xs j⟫ := by rw [truncDot, ite_eq_left (F.solve j hj)]
  have hsplit : ⟪-(S j)ᗮ.starProjection (gh j) - T j, u⟫ =
      ⟪-(S j)ᗮ.starProjection (gh j) - xs j, u⟫ - ⟪u, T j - xs j⟫ := by
    rw [inner_sub_left, inner_sub_left, inner_sub_right, real_inner_comm u (T j), real_inner_comm u (xs j)]; ring
  have ha := wa_nonneg hγ (j + 1)
  have hle : wa C.γa (j + 1) * ⟪-(S j)ᗮ.starProjection (gh j) - T j, u⟫ ≤
      wa C.γa (j + 1) * (C.lam * leadAt C M o u (S j) (q j) (c j) (xs j) (ws j) - truncDot C.rς u (T j - xs j)) :=
    mul_le_mul_of_nonneg_left (by rw [hsplit, hXu]; linarith) ha
  linarith

/-- The potential lemma along the path: the potential at every state `j ≤ k`. -/
lemma PathFacts.potential (hP : C.toPeelParams.Valid) (hC : C.Valid) (hk : k ≤ C.K)
    (F : PathFacts C Φ grad M Ψ fs o q₀ u S x xm z y gh T xs ws c q pq p₀ k) :
    ∀ j ≤ k, potentialAt Φ (wA C.γa j) u (x j) (z j) ≤ potentialAt Φ (wA C.γa 0) u (x 0) (z 0)
      + wA C.γa C.K * (k * (C.R0 / C.D * (C.bS * √C.Emax + C.bS ^ 2 / 2 * (C.R0 / C.D))) + C.csign + C.mς
        + C.bς + (C.bF + C.bS * (1 + √(2 * C.Pbar + C.uLev * C.kr ^ 2))) + C.bu) * C.G
      + wa C.γa C.K * (C.cLead * C.τ0 * C.K) + C.mu * C.D ^ 2 := by
  obtain ⟨hγ, hlam, -, -, -, -, -, -, -, -, -, hcs, -, hmς, hbς, hbu, hmu, -, -, -, -, hcL, -⟩ :=
    C.consts_nonneg hP hC
  have hG := hP.pos_G; have hD := hP.D_pos; have hbS := hC.bS_nonneg; have hbF := hP.bF_pos
  have hτ := hP.τ0_pos; have hR0 := hP.R0_pos
  have hE := F.energy hP hC hk
  have hen : ∀ j ≤ k, energyAt Φ fs C.γa (x j) (xm j) ≤ C.Emax * C.G := fun j hj => by
    have h := (hE j hj).1
    have : 0 ≤ C.γa / 4 * ∑ i ∈ range j, ‖(S i).starProjection (gh i) - T i‖ ^ 2 := by positivity
    linarith
  obtain ⟨K', hK'⟩ : ∃ K', C.K = K' + 1 := ⟨C.K - 1, by have := hP.K_pos; omega⟩
  exact pot_path_le k (fun j => potentialAt Φ (wA C.γa j) u (x j) (z j)) (fun j => wA C.γa (j + 1))
    (fun j => wa C.γa (j + 1)) (fun j => leadAt C M o u (S j) (q j) (c j) (xs j) (ws j))
    (fun j => ⟪-(S j)ᗮ.starProjection (grad (y j)) - xs j, xs j⟫)
    (fun j => truncDot C.rς (clipWeight C.wB (-(S j)ᗮ.starProjection (grad (y j)) - (2 : ℝ) • xs j)) (T j - xs j))
    (fun j => truncSqNorm C.rς (T j - xs j)) (fun j => truncDot C.rς u (T j - xs j))
    C.γa C.G C.D C.Pbar (C.R0 / C.D * (C.bS * √C.Emax + C.bS ^ 2 / 2 * (C.R0 / C.D)))
    (C.bF + C.bS * (1 + √(2 * C.Pbar + C.uLev * C.kr ^ 2))) C.csign C.mς C.bς C.bu C.mu
    (C.cLead * C.τ0 * C.K) (wA C.γa C.K) (wa C.γa C.K) C.lam
    hγ hG hlam (wA_nonneg hγ _) (wa_nonneg hγ _) (by positivity) (by positivity) hcs hmς hbς hbu hmu
    (by positivity)
    (fun j hj => ⟨wA_nonneg hγ _, wA_mono hγ (by omega)⟩)
    (fun j hj => ⟨wa_nonneg hγ _, by rw [hK']; exact wa_succ_mono hγ (by omega)⟩)
    (fun j hj => by rw [sum_wa_eq_wA]; exact wA_mono hγ (by omega))
    (fun j hj => F.leadAt_nonneg hP hC hj)
    (fun j _ => truncSqNorm_nonneg _ _)
    (fun j hj hpo => F.pot_step hP hC hk hen hj hpo)
    (fun j hj => F.sign_sum_le hP hC hk hj (hE j hj.le).1)
    F.ledger_pot F.ledger_sq F.ledger_u
    (fun j hj => F.lead_sum hP hC hk hj (hE (j + 1) hj).2)
    (CountParams.pot_close hP hC hk F.pot_zero_le)

/-- The output lemma on the path of `K` stages: `Φ(x_K) - f⋆ ≤ c_out G`. -/
lemma PathFacts.output (hP : C.toPeelParams.Valid) (hC : C.Valid)
    (F : PathFacts C Φ grad M Ψ fs o q₀ u S x xm z y gh T xs ws c q pq p₀ C.K) :
    Φ (x C.K) - fs ≤ C.cout * C.G := by
  obtain ⟨hγ, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmu, -, -, -, -, hcL, -, -, hAlo⟩ :=
    C.consts_nonneg hP hC
  have hG := hP.pos_G; have hD := hP.D_pos
  have hpot := F.potential hP hC le_rfl C.K le_rfl
  have hp0 := F.pot_zero_le
  have hbr := pot_bracket_le hP hC (le_refl C.K)
  obtain ⟨K', hK'⟩ : ∃ K', C.K = K' + 1 := ⟨C.K - 1, by have := hP.K_pos; omega⟩
  have hAK0 : 0 ≤ wA C.γa C.K := wA_nonneg hγ _
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbr hAK0) hG.le
  have h6 : C.P0 / C.D ^ 2 * C.D ^ 2 = C.P0 := div_mul_cancel₀ _ (pow_ne_zero 2 hD.ne')
  have hPK : potentialAt Φ (wA C.γa C.K) u (x C.K) (z C.K) ≤
      (C.P0 / C.D ^ 2 + C.mu) * C.D ^ 2 + wa C.γa C.K * C.cLead * C.τ0 * C.K
        + wA C.γa C.K * C.cpot C.Pbar * C.G := by
    linarith
  have hAlo_eq : C.Alo * C.D ^ 2 / C.G = C.γa * C.K ^ 2 / 4 := by
    unfold CountParams.Alo CountParams.kr CountParams.γa; field_simp; ring
  have hP0 : 0 ≤ C.P0 / C.D ^ 2 := by unfold CountParams.P0; positivity
  have hout := sub_le_of_potential C.K (Φ (x C.K)) (Φ u) fs (potentialAt Φ (wA C.γa C.K) u (x C.K) (z C.K))
    (wA C.γa C.K) (wa C.γa C.K) C.γa C.cLead C.τ0 C.G C.D (C.P0 / C.D ^ 2) C.mu C.Alo (C.cpot C.Pbar) C.uLev
    (by exact_mod_cast hP.K_pos) hG hD hγ hAlo hcL hP.τ0_pos.le (by positivity) (wa_nonneg hγ _)
    (by rw [hK']; exact wa_sq hγ K') (wA_ge hγ C.K) (by rw [hAlo_eq]; exact wA_ge hγ C.K)
    (by unfold potentialAt; linarith [sq_nonneg ‖z C.K - u‖]) hPK F.Φu_le
  unfold CountParams.cout
  exact hout

end Potential

/-- The induction on a path: `PathInductionSpec`. -/
theorem path_induction : PathInductionSpec := by
  intro C E _ _ _ Φ grad M Ψ fs o q₀ u S x xm z y gh T xs ws c q pq p₀ k hP hC hk F
  have hγ := γa_pos_of_valid hP
  have hE := F.energy hP hC hk
  have hen : ∀ j ≤ k, energyAt Φ fs C.γa (x j) (xm j) ≤ C.Emax * C.G := fun j hj => by
    have h := (hE j hj).1
    have : 0 ≤ C.γa / 4 * ∑ i ∈ range j, ‖(S i).starProjection (gh i) - T i‖ ^ 2 := by positivity
    linarith
  refine ⟨hen, fun j hj => (F.potential hP hC hk j hj).trans (CountParams.pot_close hP hC hk F.pot_zero_le),
    ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨y', hy'⟩ : ∃ y' : E,
        wA C.γa (j + 1 + 1) • y' = wA C.γa (j + 1) • x (j + 1) + wa C.γa (j + 1 + 1) • z (j + 1) :=
      ⟨(wA C.γa (j + 1 + 1))⁻¹ • (wA C.γa (j + 1) • x (j + 1) + wa C.γa (j + 1 + 1) • z (j + 1)),
        smul_inv_smul₀ (wA_pos hγ (j + 1)).ne' _⟩
    have h := (F.grad_bound hP hC (j := j + 1) hj (hen (j + 1) hj) hy').2.1
    rwa [F.xm_succ j hj] at h
  · intro j hj y' hy'
    exact (F.grad_bound hP hC hj (hen j hj) hy').2.2
  · have hZ := (hE k le_rfl).2
    have hcs := (C.consts_nonneg hP hC).2.2.2.2.2.2.2.2.2.2.2.1
    have hneg : C.γa * ∑ j ∈ range k, max (-⟪-(S j)ᗮ.starProjection (grad (y j)) - xs j, xs j⟫) 0 ≤
        C.csign * C.G := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · subst h0; simp only [range_zero, sum_empty, mul_zero]; have := hP.pos_G; positivity
      · have h := F.sign_sum_le hP hC hk (j := k - 1) (by omega) (hE (k - 1) (by omega)).1
        rwa [Nat.sub_add_cancel hpos] at h
    have heq : ∑ j ∈ range k, max ⟪-(S j)ᗮ.starProjection (grad (y j)) - xs j, xs j⟫ 0 =
        ∑ j ∈ range k, ⟪-(S j)ᗮ.starProjection (grad (y j)) - xs j, xs j⟫
          + ∑ j ∈ range k, max (-⟪-(S j)ᗮ.starProjection (grad (y j)) - xs j, xs j⟫) 0 := by
      rw [← sum_add_distrib]; exact sum_congr rfl (fun j _ => max_zero_eq_add_max_neg _)
    rw [heq, mul_add, add_mul]
    linarith
  · intro hkK
    subst hkK
    exact F.output hP hC

end BcoDim.Count
