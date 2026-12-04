/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.UPieces
public import BcoDim.Width.UPath

@[expose] public section

/-!
# Lemma C.4 of the paper on the run

Lemma C.4 of the paper, at general parameters, on the anchor's run with the comparator `x⋆`.
For round `t` with state `s_t = stR t ω`: the increment `X_t = xCl` at the round's randomness (`xRun`), its frozen mean
(`xMean`), the frozen mean of `u_t` (`uMean`) and the truncation bias `E[(1 - J_t) X_t]` (`tailMean`).

* `xRun_sub_xMean`: a gated round (`e_t = 1`) with `J_t = 1` has `X_t - E X_t = ξ_t - E[(1 - J_t) X_t]`.
* `Blk.lemmaU_path` (**Lemma C.4 of the paper**, pathwise part): off the mixture event, on (S2), with every round before
  `T ≤ n` gated and `J_t = 1`, for every `b`,

    `|⟨Σ_{t<T} (X_t - E X_t) + Σ_{t<T} E u_t, b⟩| ≤ (U_mart + U_J + U_mean) ‖S_T b‖`,

  `U_mart = (2 log n + d log(1 + Σ_max⁻¹/d²))^{1/2} (2ϱγ_U n)^{1/2}`, `U_J = ϱ^{1/2} X̄/n²`,
  `U_mean = ϱ^{1/2} n κηλ D_max² · 2d` (`uMart`, `uJ`, `uMn`).
* `Blk.measure_jInd_eq_zero_le`, `Blk.measure_GJ_compl_le`: `P(J_t = 0) ≤ n⁻³` and `P(∃ t < n, J_t = 0) ≤ n⁻²`
  (`Conc.condExp_freeze` at round `t`, `integral_one_sub_jInd_le`).

With `Blk.measure_mix_le` (`P ≤ 1/n` for the mixture event) and `Blk.lemmaS` (`P(StabRun ∧ ¬Sandwich) ≤ 3/n`), these
are the probability statements of Lemma C.4 of the paper; the gate is the one of Lemma C.5 of the paper.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace
open BcoDim.Anchor

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Width

variable {d : ℕ}

section Run

variable (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (xs : Euc d) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω)

/-- The increment `X_t` of round `t` on the path. -/
noncomputable def xRun (t : ℕ) (ω : Ω) : Euc d := xCl p φ σ t (stR p φ σ G t ω) xs (G.W t ω) (G.Z t ω)

/-- Its frozen mean `E_t X_t`. -/
noncomputable def xMean (t : ℕ) (ω : Ω) : Euc d := ∫ q, xCl p φ σ t (stR p φ σ G t ω) xs q.1 q.2 ∂(nuN d (G.N t))

/-- The truncation bias `E_t[(1 - J_t) X_t]`. -/
noncomputable def tailMean (t : ℕ) (ω : Ω) : Euc d :=
  ∫ q, (1 - jInd p.n (stR p φ σ G t ω) xs q.1) • xCl p φ σ t (stR p φ σ G t ω) xs q.1 q.2 ∂(nuN d (G.N t))

/-- The frozen mean `E_t u_t`. -/
noncomputable def uMean (t : ℕ) (ω : Ω) : Euc d := ∫ q, uVec p φ σ t (stR p φ σ G t ω) q.1 q.2 ∂(nuN d (G.N t))

end Run

/-- `U_mart = (2 log n + d log(1 + Σ_max⁻¹/d²))^{1/2} (2ϱγ_U n)^{1/2}`. -/
noncomputable def uMart (p : LGPar d) : ℝ :=
  √(2 * log p.n + d * log (1 + p.SigInvMax / (d : ℝ) ^ 2)) * √(2 * rhoS p * gamU p * p.n)

/-- `U_J = ϱ^{1/2} X̄/n²`. -/
noncomputable def uJ (p : LGPar d) : ℝ := √(rhoS p) * xBar p / (p.n : ℝ) ^ 2

/-- `U_mean = ϱ^{1/2} n κηλ D_max² · 2d`. -/
noncomputable def uMn (p : LGPar d) : ℝ := √(rhoS p) * p.n * (kap p * p.eta * p.lam * p.Dmax ^ 2 * (2 * d))

theorem gate_of_eInd {p : LGPar d} {xs : Euc d} {s : LGState d} (h : eInd p xs s = 1) :
    precTrace s.S ≤ p.SigInvMax ∧ ‖alV s xs‖ ≤ p.D1 := by
  unfold eInd at h
  split_ifs at h with hc
  · exact hc
  · norm_num at h

theorem jInd_eq_zero_or_one (n : ℕ) (s : LGState d) (xs w : Euc d) : jInd n s xs w = 0 ∨ jInd n s xs w = 1 := by
  unfold jInd
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

section Frozen

variable (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ) (s : LGState d) (xs : Euc d) (ν₀ : ProbabilityMeasure ℝ)

theorem integrable_tail {φ : Euc d → ℝ} (hφ : Continuous φ) (hD : 0 ≤ p.Dmax) (hW : 0 ≤ p.Wmax) (hk : 0 ≤ kap p)
    (hl : 0 ≤ p.lam) (he : 0 ≤ p.eta) (hα : ‖alV s xs‖ ≤ p.D1) :
    Integrable (fun q : Euc d × ℝ => (1 - jInd p.n s xs q.1) • xCl p φ σ t s xs q.1 q.2) (nuN d ν₀) := by
  have hm : Measurable (fun q : Euc d × ℝ => (1 - jInd p.n s xs q.1) • xCl p φ σ t s xs q.1 q.2) :=
    (measurable_const.sub ((measurable_jInd p.n s xs).comp measurable_fst)).smul (measurable_xCl p σ t s xs hφ)
  refine Integrable.of_bound hm.aestronglyMeasurable (xBar p * ‖s.S‖) (ae_of_all _ fun q => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (jInd_mem s xs p.n q.1).1]
  calc (1 - jInd p.n s xs q.1) * ‖xCl p φ σ t s xs q.1 q.2‖ ≤ 1 * ‖xCl p φ σ t s xs q.1 q.2‖ :=
        mul_le_mul_of_nonneg_right (jInd_mem s xs p.n q.1).2 (norm_nonneg _)
    _ ≤ xBar p * ‖s.S‖ := by
        rw [one_mul]
        exact norm_xCl_le p φ σ t s xs hD hW hk hl he hα q.1 q.2

/-- `E X = E[J X] + E[(1 - J) X]`. -/
theorem integral_xCl_eq {φ : Euc d → ℝ} (hφ : Continuous φ) (hD : 0 ≤ p.Dmax) (hW : 0 ≤ p.Wmax) (hk : 0 ≤ kap p)
    (hl : 0 ≤ p.lam) (he : 0 ≤ p.eta) (hα : ‖alV s xs‖ ≤ p.D1) (hsJ : 1 ≤ sJ p.n) :
    ∫ q, xCl p φ σ t s xs q.1 q.2 ∂(nuN d ν₀) =
      xJmean p φ σ ν₀ t s xs + ∫ q, (1 - jInd p.n s xs q.1) • xCl p φ σ t s xs q.1 q.2 ∂(nuN d ν₀) := by
  have hJ : Integrable (fun q : Euc d × ℝ => xJ p φ σ t s xs q.1 q.2) (nuN d ν₀) :=
    Integrable.of_bound (measurable_xJ p σ t s xs hφ).aestronglyMeasurable _
      (ae_of_all _ fun q => norm_xJ_le p φ σ t s xs hD hW hk hl he hα hsJ q.1 q.2)
  rw [xJmean, ← integral_add hJ (integrable_tail p σ t s xs ν₀ hφ hD hW hk hl he hα)]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [xJ]
  rw [← add_smul, add_sub_cancel, one_smul]

end Frozen

/-- A gated round with `J_t = 1`: `X_t - E X_t = ξ_t - E[(1 - J_t) X_t]`. -/
theorem xRun_sub_xMean (p : LGPar d) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (xs : Euc d) {Ω : Type}
    [MeasurableSpace Ω] (G : LGSettingN d Ω) (t : ℕ) (ω : Ω) (hD : 0 ≤ p.Dmax) (hW : 0 ≤ p.Wmax) (hk : 0 ≤ kap p)
    (hl : 0 ≤ p.lam) (he : 0 ≤ p.eta) (hsJ : 1 ≤ sJ p.n) (hgate : eInd p xs (stR p φ σ G t ω) = 1)
    (hJ : jInd p.n (stR p φ σ G t ω) xs (G.W t ω) = 1) :
    xRun p φ σ xs G t ω - xMean p φ σ xs G t ω =
      xiU p φ σ xs G t (ω, LGSettingWN.U G t ω) - tailMean p φ σ xs G t ω := by
  have hα := (gate_of_eInd hgate).2
  simp only [xRun, xMean, tailMean, xiU, LGSettingWN.U]
  rw [hgate, one_smul, integral_xCl_eq p σ t _ xs (G.N t) hφ hD hW hk hl he hα hsJ, xJ, hJ, one_smul]
  abel

/-! ## The truncation event -/

theorem measurable_jInd_tup (m : ℕ) (xs : Euc d) :
    Measurable (fun a : Tup d × (Euc d × ℝ) => jInd m (ofTup a.1) xs a.2.1) := by
  have hal : Continuous (fun a : Tup d × (Euc d × ℝ) => alV (ofTup a.1) xs) :=
    (continuous_alV_tup xs).comp continuous_fst
  have hw : Continuous (fun a : Tup d × (Euc d × ℝ) => a.2.1) := by fun_prop
  unfold jInd
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le (hal.inner hw).abs.measurable (continuous_const.mul hal.norm).measurable

/-- A bounded frozen function of round `t` has `E f(·, U_t) ≤ c` when its frozen integral is at most `c`. -/
theorem integral_frozen_le {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω) (t : ℕ) {f : Ω × (Euc d × ℝ) → ℝ}
    (hf : Measurable[(G.F t).prod inferInstance] f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) {c : ℝ}
    (hc : ∀ ω, ∫ q, f (ω, q) ∂(nuN d (G.N t)) ≤ c) :
    ∫ ω, f (ω, LGSettingWN.U G t ω) ∂G.P ≤ c := by
  have := G.isProb
  have hfU : Measurable[G.F (t + 1)] (fun ω => f (ω, LGSettingWN.U G t ω)) :=
    measurable_frozen_vec (F := G.F) (LGSettingWN.measurable_U G t) hf
  have hint : Integrable (fun ω => f (ω, LGSettingWN.U G t ω)) G.P :=
    Integrable.of_bound (hfU.mono (G.F.le _) le_rfl).aestronglyMeasurable B
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hB _)
  have hfr := Conc.condExp_freeze (G.F.le t) ((LGSettingWN.measurable_U G t).mono (G.F.le (t + 1)) le_rfl)
    (LGSettingWN.indep_U G t) hf.stronglyMeasurable hint
  have hgi : Integrable (fun ω => ∫ u, f (ω, u) ∂(G.P.map (LGSettingWN.U G t))) G.P :=
    integrable_condExp.congr hfr
  rw [← integral_condExp (G.F.le t), integral_congr_ae hfr]
  rw [LGSettingWN.map_U] at hgi ⊢
  calc ∫ ω, ∫ u, f (ω, u) ∂(nuN d (G.N t)) ∂G.P ≤ ∫ _ω, c ∂G.P := integral_mono hgi (integrable_const c) hc
    _ = c := by simp

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

omit hb in
theorem norm_S_le_sqrt_rhoS (φ : Euc d → ℝ) (σ : ℝ) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω) (ω : Ω)
    (hS : Sandwich (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω)) {t T : ℕ} (htT : t ≤ T) (hT : T ≤ n) (b : Euc d) :
    ‖(stR (anchorPar k d n) φ σ G t ω).S b‖ ≤ √(rhoS (anchorPar k d n)) * ‖(stR (anchorPar k d n) φ σ G T ω).S b‖ := by
  have hρ : 0 ≤ rhoS (anchorPar k d n) := by unfold rhoS; positivity
  have h := hS.1 t T htT (by rw [anchorPar_n]; exact hT) b
  rw [← sqrt_sq (norm_nonneg ((stR (anchorPar k d n) φ σ G t ω).S b)),
    ← sqrt_sq (norm_nonneg ((stR (anchorPar k d n) φ σ G T ω).S b)), ← sqrt_mul hρ]
  exact sqrt_le_sqrt h

/-- **Lemma C.4 of the paper**, the pathwise part: off the mixture event, on (S2), with every round before `T ≤ n`
gated and with `J_t = 1`,
`|⟨Σ_{t<T} (X_t - E X_t) + Σ_{t<T} E u_t, b⟩| ≤ (U_mart + U_J + U_mean) ‖S_T b‖` for every `b`. -/
theorem lemmaU_path {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (xs : Euc d) {Ω : Type} [MeasurableSpace Ω]
    (G : LGSettingN d Ω) (ω : Ω) {T : ℕ} (hT : T ≤ n)
    (hgate : ∀ t < T, eInd (anchorPar k d n) xs (stR (anchorPar k d n) φ σ G t ω) = 1)
    (hJ : ∀ t < T, jInd n (stR (anchorPar k d n) φ σ G t ω) xs (G.W t ω) = 1)
    (hmix : ∀ T, ⟪vsum (xiU (anchorPar k d n) φ σ xs G) (LGSettingWN.U G) T ω,
        Ring.inverse (gsum (vZero (anchorPar k d n)) (gamRun (anchorPar k d n) φ σ xs G) T ω)
          (vsum (xiU (anchorPar k d n) φ σ xs G) (LGSettingWN.U G) T ω)⟫ <
      2 * log n + log (LinearMap.det (gsum (vZero (anchorPar k d n)) (gamRun (anchorPar k d n) φ σ xs G) T ω :
            Euc d →ₗ[ℝ] Euc d) / LinearMap.det (vZero (anchorPar k d n) : Euc d →ₗ[ℝ] Euc d)))
    (hS : Sandwich (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω)) (b : Euc d) :
    |⟪∑ t ∈ range T, (xRun (anchorPar k d n) φ σ xs G t ω - xMean (anchorPar k d n) φ σ xs G t ω) +
        ∑ t ∈ range T, uMean (anchorPar k d n) φ σ G t ω, b⟫| ≤
      (uMart (anchorPar k d n) + uJ (anchorPar k d n) + uMn (anchorPar k d n)) *
        ‖(stR (anchorPar k d n) φ σ G T ω).S b‖ := by
  set p := anchorPar k d n with hp
  have hD := hb.Dmax_pos.le
  have hW := hb.Wmax_pos.le
  have hk := hb.kap_pos.le
  have hl := hb.lam_pos.le
  have he := hb.eta_pos.le
  have hsJ := hb.one_le_sJ
  have hn : (0 : ℝ) < n := hb.n_pos
  have hn1 : 1 ≤ p.n := by rw [hp, anchorPar_n]; have := hb.two_le_n; omega
  have hpn : (p.n : ℝ) = n := by rw [hp, anchorPar_n]
  have hρ : 0 ≤ √(rhoS p) := sqrt_nonneg _
  set R := ‖(stR p φ σ G T ω).S b‖ with hR
  have hR0 : 0 ≤ R := norm_nonneg _
  have hX : 0 ≤ xBar p := by
    have := hb.D1_pos.le
    unfold xBar; positivity
  -- the sum of the centred increments
  have hsum : ∑ t ∈ range T, (xRun p φ σ xs G t ω - xMean p φ σ xs G t ω) =
      vsum (xiU p φ σ xs G) (LGSettingWN.U G) T ω - ∑ t ∈ range T, tailMean p φ σ xs G t ω := by
    rw [vsum, ← sum_sub_distrib]
    refine sum_congr rfl fun t ht => ?_
    have htT := mem_range.1 ht
    exact xRun_sub_xMean p hφ σ xs G t ω hD hW hk hl he hsJ (hgate t htT) (by rw [hp, anchorPar_n]; exact hJ t htT)
  rw [hsum, inner_add_left, inner_sub_left, sum_inner, sum_inner]
  -- the martingale part
  have hA : |⟪vsum (xiU p φ σ xs G) (LGSettingWN.U G) T ω, b⟫| ≤ uMart p * R := by
    have h := hb.abs_inner_vsum_le φ σ xs G ω hmix hS hT b
    rw [uMart, hpn]
    exact h
  -- the truncation bias
  have hB : ∑ t ∈ range T, |⟪tailMean p φ σ xs G t ω, b⟫| ≤ uJ p * R := by
    have h1 : ∀ t ∈ range T, |⟪tailMean p φ σ xs G t ω, b⟫| ≤ xBar p * (√(rhoS p) * R) / (n : ℝ) ^ 3 := by
      intro t ht
      have htT := (mem_range.1 ht).le
      have hα := (gate_of_eInd (hgate t (mem_range.1 ht))).2
      rw [real_inner_comm, tailMean]
      refine (abs_inner_integral_tail_le p σ t _ xs (G.N t) hφ hD hW hk hl he hα hn1 b).trans ?_
      rw [hpn]
      gcongr
      exact norm_S_le_sqrt_rhoS φ σ G ω hS htT hT b
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul, uJ, hpn]
    have hTn : (T : ℝ) ≤ n := by exact_mod_cast hT
    have h0 : 0 ≤ xBar p * (√(rhoS p) * R) / (n : ℝ) ^ 3 := by positivity
    calc (T : ℝ) * (xBar p * (√(rhoS p) * R) / (n : ℝ) ^ 3) ≤ n * (xBar p * (√(rhoS p) * R) / (n : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right hTn h0
      _ = √(rhoS p) * xBar p / (n : ℝ) ^ 2 * R := by
          field_simp
  -- the mean of u
  have hC : ∑ t ∈ range T, |⟪uMean p φ σ G t ω, b⟫| ≤ uMn p * R := by
    have hd := hb.one_le_d
    have h1 : ∀ t ∈ range T, |⟪uMean p φ σ G t ω, b⟫| ≤
        kap p * p.eta * p.lam * p.Dmax ^ 2 * (2 * d) * (√(rhoS p) * R) := by
      intro t ht
      have htT := (mem_range.1 ht).le
      rw [real_inner_comm, uMean]
      refine (abs_inner_integral_uVec_le p φ σ t _ (G.N t) (hb.run_SA φ σ (G.wseq ω) (G.zseq ω) t)
        hD hk hl he hd b).trans ?_
      gcongr
      exact norm_S_le_sqrt_rhoS φ σ G ω hS htT hT b
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul, uMn, hpn]
    have hTn : (T : ℝ) ≤ n := by exact_mod_cast hT
    have h0 : 0 ≤ kap p * p.eta * p.lam * p.Dmax ^ 2 * (2 * d) * (√(rhoS p) * R) := by positivity
    calc (T : ℝ) * (kap p * p.eta * p.lam * p.Dmax ^ 2 * (2 * d) * (√(rhoS p) * R)) ≤
          n * (kap p * p.eta * p.lam * p.Dmax ^ 2 * (2 * d) * (√(rhoS p) * R)) :=
          mul_le_mul_of_nonneg_right hTn h0
      _ = √(rhoS p) * n * (kap p * p.eta * p.lam * p.Dmax ^ 2 * (2 * d)) * R := by ring
  calc |⟪vsum (xiU p φ σ xs G) (LGSettingWN.U G) T ω, b⟫ - ∑ t ∈ range T, ⟪tailMean p φ σ xs G t ω, b⟫ +
        ∑ t ∈ range T, ⟪uMean p φ σ G t ω, b⟫|
      ≤ |⟪vsum (xiU p φ σ xs G) (LGSettingWN.U G) T ω, b⟫| + ∑ t ∈ range T, |⟪tailMean p φ σ xs G t ω, b⟫| +
          ∑ t ∈ range T, |⟪uMean p φ σ G t ω, b⟫| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl ?_)) ?_)
        · exact abs_sum_le_sum_abs _ _
        · exact abs_sum_le_sum_abs _ _
    _ ≤ uMart p * R + uJ p * R + uMn p * R := add_le_add (add_le_add hA hB) hC
    _ = (uMart p + uJ p + uMn p) * R := by ring
/-! ## The truncation event -/

/-- `P(J_t = 0) ≤ n⁻³`. -/
theorem measure_jInd_eq_zero_le (hRM : RunMeasN) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (xs : Euc d)
    {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω) (t : ℕ) :
    G.P {ω | jInd n (stR (anchorPar k d n) φ σ G t ω) xs (G.W t ω) = 0} ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 3) := by
  have := G.isProb
  have hn1 : 1 ≤ n := by have := hb.two_le_n; omega
  have hst := hRM k d n φ hφ σ Ω G t
  have hf : Measurable[(G.F t).prod inferInstance]
      (fun pr : Ω × (Euc d × ℝ) => jInd n (stR (anchorPar k d n) φ σ G t pr.1) xs pr.2.1) :=
    measurable_frozen_state hst (measurable_jInd_tup n xs)
  have hJm : Measurable (fun ω => jInd n (stR (anchorPar k d n) φ σ G t ω) xs (G.W t ω)) :=
    (measurable_frozen_vec (F := G.F) (LGSettingWN.measurable_U G t) hf).mono (G.F.le _) le_rfl
  set E := {ω | jInd n (stR (anchorPar k d n) φ σ G t ω) xs (G.W t ω) = 0} with hE
  have hEm : MeasurableSet E := hJm (measurableSet_singleton 0)
  have hind : E.indicator (1 : Ω → ℝ) = fun ω => 1 - jInd n (stR (anchorPar k d n) φ σ G t ω) xs (G.W t ω) := by
    funext ω
    rcases jInd_eq_zero_or_one n (stR (anchorPar k d n) φ σ G t ω) xs (G.W t ω) with h0 | h1
    · rw [Set.indicator_of_mem (show ω ∈ E from h0), Pi.one_apply, h0, sub_zero]
    · rw [Set.indicator_of_notMem (show ω ∉ E by
        change ¬ jInd n (stR (anchorPar k d n) φ σ G t ω) xs (G.W t ω) = 0
        rw [h1]; norm_num), h1, sub_self]
  have hreal : G.P.real E ≤ 1 / (n : ℝ) ^ 3 := by
    rw [← integral_indicator_one hEm, hind]
    have h := integral_frozen_le G t (f := fun pr => 1 - jInd n (stR (anchorPar k d n) φ σ G t pr.1) xs pr.2.1)
      (measurable_const.sub hf) (B := 1)
      (fun x => by
        rw [abs_le]
        constructor <;>
          linarith [(jInd_mem (stR (anchorPar k d n) φ σ G t x.1) xs n x.2.1).1,
            (jInd_mem (stR (anchorPar k d n) φ σ G t x.1) xs n x.2.1).2])
      (fun ω => integral_one_sub_jInd_le (stR (anchorPar k d n) φ σ G t ω) xs (G.N t) n hn1)
    exact h
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hreal

/-- `P(∃ t < n, J_t = 0) ≤ n⁻²`. -/
theorem measure_GJ_compl_le (hRM : RunMeasN) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (xs : Euc d)
    {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω) :
    G.P {ω | ∃ t < n, jInd n (stR (anchorPar k d n) φ σ G t ω) xs (G.W t ω) = 0} ≤
      ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
  have hn : (0 : ℝ) < n := hb.n_pos
  have hset : {ω | ∃ t < n, jInd n (stR (anchorPar k d n) φ σ G t ω) xs (G.W t ω) = 0} =
      ⋃ t ∈ range n, {ω | jInd n (stR (anchorPar k d n) φ σ G t ω) xs (G.W t ω) = 0} := by
    ext ω
    simp [mem_range]
  rw [hset]
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (sum_le_sum fun t _ => hb.measure_jInd_eq_zero_le hRM hφ σ xs G t).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp

end Blk

end BcoDim.Width
