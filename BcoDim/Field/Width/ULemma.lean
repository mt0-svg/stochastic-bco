/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.ULemma
public import BcoDim.Field.Width.UPieces
public import BcoDim.Field.Width.UPath

@[expose] public section

/-!
# Lemma C.4 of the paper on the run under a field noise

The declarations of `BcoDim/Width/ULemma.lean` that read the setting of the run or the noise law of a round, ported to
`G : LGSettingF d Ω` under a field noise (`BcoDim/Field/Anchor/Setting.lean`). The frozen means `xMeanF`, `tailMeanF`,
`uMeanF` read the law `G.lawAt t ω` of round `t` at the sample point `ω`; the frozen-mean bound `integral_frozen_leF`
uses the freezing lemma `G.condExp_freezeF`, whose right side is already the integral under the law of the round, so the
step through the law of the randomness `U_t` is not needed. Every deterministic declaration of the N3 file is used under
its original name (`uMart`, `uJ`, `uMn`, `gate_of_eInd`, `jInd_eq_zero_or_one`, `measurable_jInd_tup`).
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace
open BcoDim.Anchor

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Probability

namespace BcoDim.Width

variable {d : ℕ}

section Run

variable (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (xs : Euc d) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω)

/-- The increment `X_t` of round `t` on the path. -/
noncomputable def xRunF (t : ℕ) (ω : Ω) : Euc d := xCl p φ σ t (stRF p φ σ G t ω) xs (G.W t ω) (G.Z t ω)

/-- Its frozen mean `E_t X_t`. -/
noncomputable def xMeanF (t : ℕ) (ω : Ω) : Euc d := ∫ q, xCl p φ σ t (stRF p φ σ G t ω) xs q.1 q.2 ∂(nuF d (G.lawAt t ω))

/-- The truncation bias `E_t[(1 - J_t) X_t]`. -/
noncomputable def tailMeanF (t : ℕ) (ω : Ω) : Euc d :=
  ∫ q, (1 - jInd p.n (stRF p φ σ G t ω) xs q.1) • xCl p φ σ t (stRF p φ σ G t ω) xs q.1 q.2 ∂(nuF d (G.lawAt t ω))

/-- The frozen mean `E_t u_t`. -/
noncomputable def uMeanF (t : ℕ) (ω : Ω) : Euc d := ∫ q, uVec p φ σ t (stRF p φ σ G t ω) q.1 q.2 ∂(nuF d (G.lawAt t ω))

end Run

section Frozen

variable (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ) (s : LGState d) (xs : Euc d) (κ : NoiseLaw (Euc d))

theorem integrable_tailF {φ : Euc d → ℝ} (hφ : Continuous φ) (hD : 0 ≤ p.Dmax) (hW : 0 ≤ p.Wmax) (hk : 0 ≤ kap p)
    (hl : 0 ≤ p.lam) (he : 0 ≤ p.eta) (hα : ‖alV s xs‖ ≤ p.D1) :
    Integrable (fun q : Euc d × ℝ => (1 - jInd p.n s xs q.1) • xCl p φ σ t s xs q.1 q.2) (nuF d κ) := by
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
theorem integral_xCl_eqF {φ : Euc d → ℝ} (hφ : Continuous φ) (hD : 0 ≤ p.Dmax) (hW : 0 ≤ p.Wmax) (hk : 0 ≤ kap p)
    (hl : 0 ≤ p.lam) (he : 0 ≤ p.eta) (hα : ‖alV s xs‖ ≤ p.D1) (hsJ : 1 ≤ sJ p.n) :
    ∫ q, xCl p φ σ t s xs q.1 q.2 ∂(nuF d κ) =
      xJmeanF p φ σ κ t s xs + ∫ q, (1 - jInd p.n s xs q.1) • xCl p φ σ t s xs q.1 q.2 ∂(nuF d κ) := by
  have hJ : Integrable (fun q : Euc d × ℝ => xJ p φ σ t s xs q.1 q.2) (nuF d κ) :=
    Integrable.of_bound (measurable_xJ p σ t s xs hφ).aestronglyMeasurable _
      (ae_of_all _ fun q => norm_xJ_le p φ σ t s xs hD hW hk hl he hα hsJ q.1 q.2)
  rw [xJmeanF, ← integral_add hJ (integrable_tailF p σ t s xs κ hφ hD hW hk hl he hα)]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [xJ]
  rw [← add_smul, add_sub_cancel, one_smul]

end Frozen

/-- A gated round with `J_t = 1`: `X_t - E X_t = ξ_t - E[(1 - J_t) X_t]`. -/
theorem xRun_sub_xMeanF (p : LGPar d) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (xs : Euc d) {Ω : Type}
    [MeasurableSpace Ω] (G : LGSettingF d Ω) (t : ℕ) (ω : Ω) (hD : 0 ≤ p.Dmax) (hW : 0 ≤ p.Wmax) (hk : 0 ≤ kap p)
    (hl : 0 ≤ p.lam) (he : 0 ≤ p.eta) (hsJ : 1 ≤ sJ p.n) (hgate : eInd p xs (stRF p φ σ G t ω) = 1)
    (hJ : jInd p.n (stRF p φ σ G t ω) xs (G.W t ω) = 1) :
    xRunF p φ σ xs G t ω - xMeanF p φ σ xs G t ω =
      xiUF p φ σ xs G t (ω, G.U t ω) - tailMeanF p φ σ xs G t ω := by
  have hα := (gate_of_eInd hgate).2
  simp only [xRunF, xMeanF, tailMeanF, xiUF, LGSettingF.U]
  rw [hgate, one_smul, integral_xCl_eqF p σ t _ xs (G.lawAt t ω) hφ hD hW hk hl he hα hsJ, xJ, hJ, one_smul]
  abel

/-- A bounded frozen function of round `t` has `E f(·, U_t) ≤ c` when its frozen integral is at most `c`. -/
theorem integral_frozen_leF {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω) (t : ℕ) {f : Ω × (Euc d × ℝ) → ℝ}
    (hf : Measurable[(G.F t).prod inferInstance] f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) {c : ℝ}
    (hc : ∀ ω, ∫ q, f (ω, q) ∂(nuF d (G.lawAt t ω)) ≤ c) :
    ∫ ω, f (ω, G.U t ω) ∂G.P ≤ c := by
  have := G.isProb
  have hfU : Measurable[G.F (t + 1)] (fun ω => f (ω, G.U t ω)) :=
    measurable_frozen_vec (F := G.F) (G.measurable_U t) hf
  have hint : Integrable (fun ω => f (ω, G.U t ω)) G.P :=
    Integrable.of_bound (hfU.mono (G.F.le _) le_rfl).aestronglyMeasurable B
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hB _)
  have hfr := G.condExp_freezeF t hf.stronglyMeasurable hint
  have hgi : Integrable (fun ω => ∫ q, f (ω, q) ∂(nuF d (G.lawAt t ω))) G.P :=
    integrable_condExp.congr hfr
  rw [← integral_condExp (G.F.le t), integral_congr_ae hfr]
  calc ∫ ω, ∫ q, f (ω, q) ∂(nuF d (G.lawAt t ω)) ∂G.P ≤ ∫ _ω, c ∂G.P := integral_mono hgi (integrable_const c) hc
    _ = c := by simp

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

omit hb in
theorem norm_S_le_sqrt_rhoSF (φ : Euc d → ℝ) (σ : ℝ) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω) (ω : Ω)
    (hS : Sandwich (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω)) {t T : ℕ} (htT : t ≤ T) (hT : T ≤ n) (b : Euc d) :
    ‖(stRF (anchorPar k d n) φ σ G t ω).S b‖ ≤ √(rhoS (anchorPar k d n)) * ‖(stRF (anchorPar k d n) φ σ G T ω).S b‖ := by
  have hρ : 0 ≤ rhoS (anchorPar k d n) := by unfold rhoS; positivity
  have h := hS.1 t T htT (by rw [anchorPar_n]; exact hT) b
  rw [← sqrt_sq (norm_nonneg ((stRF (anchorPar k d n) φ σ G t ω).S b)),
    ← sqrt_sq (norm_nonneg ((stRF (anchorPar k d n) φ σ G T ω).S b)), ← sqrt_mul hρ]
  exact sqrt_le_sqrt h

/-- **Lemma C.4 of the paper**, the pathwise part: off the mixture event, on (S2), with every round before `T ≤ n`
gated and with `J_t = 1`,
`|⟨Σ_{t<T} (X_t - E X_t) + Σ_{t<T} E u_t, b⟩| ≤ (U_mart + U_J + U_mean) ‖S_T b‖` for every `b`. -/
theorem lemmaU_pathF {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (xs : Euc d) {Ω : Type} [MeasurableSpace Ω]
    (G : LGSettingF d Ω) (ω : Ω) {T : ℕ} (hT : T ≤ n)
    (hgate : ∀ t < T, eInd (anchorPar k d n) xs (stRF (anchorPar k d n) φ σ G t ω) = 1)
    (hJ : ∀ t < T, jInd n (stRF (anchorPar k d n) φ σ G t ω) xs (G.W t ω) = 1)
    (hmix : ∀ T, ⟪vsum (xiUF (anchorPar k d n) φ σ xs G) (G.U) T ω,
        Ring.inverse (gsum (vZero (anchorPar k d n)) (gamRunF (anchorPar k d n) φ σ xs G) T ω)
          (vsum (xiUF (anchorPar k d n) φ σ xs G) (G.U) T ω)⟫ <
      2 * log n + log (LinearMap.det (gsum (vZero (anchorPar k d n)) (gamRunF (anchorPar k d n) φ σ xs G) T ω :
            Euc d →ₗ[ℝ] Euc d) / LinearMap.det (vZero (anchorPar k d n) : Euc d →ₗ[ℝ] Euc d)))
    (hS : Sandwich (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω)) (b : Euc d) :
    |⟪∑ t ∈ range T, (xRunF (anchorPar k d n) φ σ xs G t ω - xMeanF (anchorPar k d n) φ σ xs G t ω) +
        ∑ t ∈ range T, uMeanF (anchorPar k d n) φ σ G t ω, b⟫| ≤
      (uMart (anchorPar k d n) + uJ (anchorPar k d n) + uMn (anchorPar k d n)) *
        ‖(stRF (anchorPar k d n) φ σ G T ω).S b‖ := by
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
  set R := ‖(stRF p φ σ G T ω).S b‖ with hR
  have hR0 : 0 ≤ R := norm_nonneg _
  have hX : 0 ≤ xBar p := by
    have := hb.D1_pos.le
    unfold xBar; positivity
  -- the sum of the centred increments
  have hsum : ∑ t ∈ range T, (xRunF p φ σ xs G t ω - xMeanF p φ σ xs G t ω) =
      vsum (xiUF p φ σ xs G) (G.U) T ω - ∑ t ∈ range T, tailMeanF p φ σ xs G t ω := by
    rw [vsum, ← sum_sub_distrib]
    refine sum_congr rfl fun t ht => ?_
    have htT := mem_range.1 ht
    exact xRun_sub_xMeanF p hφ σ xs G t ω hD hW hk hl he hsJ (hgate t htT) (by rw [hp, anchorPar_n]; exact hJ t htT)
  rw [hsum, inner_add_left, inner_sub_left, sum_inner, sum_inner]
  -- the martingale part
  have hA : |⟪vsum (xiUF p φ σ xs G) (G.U) T ω, b⟫| ≤ uMart p * R := by
    have h := hb.abs_inner_vsum_leF φ σ xs G ω hmix hS hT b
    rw [uMart, hpn]
    exact h
  -- the truncation bias
  have hB : ∑ t ∈ range T, |⟪tailMeanF p φ σ xs G t ω, b⟫| ≤ uJ p * R := by
    have h1 : ∀ t ∈ range T, |⟪tailMeanF p φ σ xs G t ω, b⟫| ≤ xBar p * (√(rhoS p) * R) / (n : ℝ) ^ 3 := by
      intro t ht
      have htT := (mem_range.1 ht).le
      have hα := (gate_of_eInd (hgate t (mem_range.1 ht))).2
      rw [real_inner_comm, tailMeanF]
      refine (abs_inner_integral_tail_leF p σ t _ xs (G.lawAt t ω) hφ hD hW hk hl he hα hn1 b).trans ?_
      rw [hpn]
      gcongr
      exact norm_S_le_sqrt_rhoSF φ σ G ω hS htT hT b
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul, uJ, hpn]
    have hTn : (T : ℝ) ≤ n := by exact_mod_cast hT
    have h0 : 0 ≤ xBar p * (√(rhoS p) * R) / (n : ℝ) ^ 3 := by positivity
    calc (T : ℝ) * (xBar p * (√(rhoS p) * R) / (n : ℝ) ^ 3) ≤ n * (xBar p * (√(rhoS p) * R) / (n : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right hTn h0
      _ = √(rhoS p) * xBar p / (n : ℝ) ^ 2 * R := by
          field_simp
  -- the mean of u
  have hC : ∑ t ∈ range T, |⟪uMeanF p φ σ G t ω, b⟫| ≤ uMn p * R := by
    have hd := hb.one_le_d
    have h1 : ∀ t ∈ range T, |⟪uMeanF p φ σ G t ω, b⟫| ≤
        kap p * p.eta * p.lam * p.Dmax ^ 2 * (2 * d) * (√(rhoS p) * R) := by
      intro t ht
      have htT := (mem_range.1 ht).le
      rw [real_inner_comm, uMeanF]
      refine (abs_inner_integral_uVec_leF p φ σ t _ (G.lawAt t ω) (hb.run_SA φ σ (G.wseq ω) (G.zseq ω) t)
        hD hk hl he hd b).trans ?_
      gcongr
      exact norm_S_le_sqrt_rhoSF φ σ G ω hS htT hT b
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul, uMn, hpn]
    have hTn : (T : ℝ) ≤ n := by exact_mod_cast hT
    have h0 : 0 ≤ kap p * p.eta * p.lam * p.Dmax ^ 2 * (2 * d) * (√(rhoS p) * R) := by positivity
    calc (T : ℝ) * (kap p * p.eta * p.lam * p.Dmax ^ 2 * (2 * d) * (√(rhoS p) * R)) ≤
          n * (kap p * p.eta * p.lam * p.Dmax ^ 2 * (2 * d) * (√(rhoS p) * R)) :=
          mul_le_mul_of_nonneg_right hTn h0
      _ = √(rhoS p) * n * (kap p * p.eta * p.lam * p.Dmax ^ 2 * (2 * d)) * R := by ring
  calc |⟪vsum (xiUF p φ σ xs G) (G.U) T ω, b⟫ - ∑ t ∈ range T, ⟪tailMeanF p φ σ xs G t ω, b⟫ +
        ∑ t ∈ range T, ⟪uMeanF p φ σ G t ω, b⟫|
      ≤ |⟪vsum (xiUF p φ σ xs G) (G.U) T ω, b⟫| + ∑ t ∈ range T, |⟪tailMeanF p φ σ xs G t ω, b⟫| +
          ∑ t ∈ range T, |⟪uMeanF p φ σ G t ω, b⟫| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl ?_)) ?_)
        · exact abs_sum_le_sum_abs _ _
        · exact abs_sum_le_sum_abs _ _
    _ ≤ uMart p * R + uJ p * R + uMn p * R := add_le_add (add_le_add hA hB) hC
    _ = (uMart p + uJ p + uMn p) * R := by ring

/-! ## The truncation event -/

/-- `P(J_t = 0) ≤ n⁻³`. -/
theorem measure_jInd_eq_zero_leF (hRM : RunMeasF) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (xs : Euc d)
    {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω) (t : ℕ) :
    G.P {ω | jInd n (stRF (anchorPar k d n) φ σ G t ω) xs (G.W t ω) = 0} ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 3) := by
  have := G.isProb
  have hn1 : 1 ≤ n := by have := hb.two_le_n; omega
  have hst := hRM k d n φ hφ σ Ω G t
  have hf : Measurable[(G.F t).prod inferInstance]
      (fun pr : Ω × (Euc d × ℝ) => jInd n (stRF (anchorPar k d n) φ σ G t pr.1) xs pr.2.1) :=
    measurable_frozen_state hst (measurable_jInd_tup n xs)
  have hJm : Measurable (fun ω => jInd n (stRF (anchorPar k d n) φ σ G t ω) xs (G.W t ω)) :=
    (measurable_frozen_vec (F := G.F) (G.measurable_U t) hf).mono (G.F.le _) le_rfl
  set E := {ω | jInd n (stRF (anchorPar k d n) φ σ G t ω) xs (G.W t ω) = 0} with hE
  have hEm : MeasurableSet E := hJm (measurableSet_singleton 0)
  have hind : E.indicator (1 : Ω → ℝ) = fun ω => 1 - jInd n (stRF (anchorPar k d n) φ σ G t ω) xs (G.W t ω) := by
    funext ω
    rcases jInd_eq_zero_or_one n (stRF (anchorPar k d n) φ σ G t ω) xs (G.W t ω) with h0 | h1
    · rw [Set.indicator_of_mem (show ω ∈ E from h0), Pi.one_apply, h0, sub_zero]
    · rw [Set.indicator_of_notMem (show ω ∉ E by
        change ¬ jInd n (stRF (anchorPar k d n) φ σ G t ω) xs (G.W t ω) = 0
        rw [h1]; norm_num), h1, sub_self]
  have hreal : G.P.real E ≤ 1 / (n : ℝ) ^ 3 := by
    rw [← integral_indicator_one hEm, hind]
    have h := integral_frozen_leF G t (f := fun pr => 1 - jInd n (stRF (anchorPar k d n) φ σ G t pr.1) xs pr.2.1)
      (measurable_const.sub hf) (B := 1)
      (fun x => by
        rw [abs_le]
        constructor <;>
          linarith [(jInd_mem (stRF (anchorPar k d n) φ σ G t x.1) xs n x.2.1).1,
            (jInd_mem (stRF (anchorPar k d n) φ σ G t x.1) xs n x.2.1).2])
      (fun ω => integral_one_sub_jInd_leF (stRF (anchorPar k d n) φ σ G t ω) xs (G.lawAt t ω) n hn1)
    exact h
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hreal

/-- `P(∃ t < n, J_t = 0) ≤ n⁻²`. -/
theorem measure_GJ_compl_leF (hRM : RunMeasF) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (xs : Euc d)
    {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω) :
    G.P {ω | ∃ t < n, jInd n (stRF (anchorPar k d n) φ σ G t ω) xs (G.W t ω) = 0} ≤
      ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
  have hn : (0 : ℝ) < n := hb.n_pos
  have hset : {ω | ∃ t < n, jInd n (stRF (anchorPar k d n) φ σ G t ω) xs (G.W t ω) = 0} =
      ⋃ t ∈ range n, {ω | jInd n (stRF (anchorPar k d n) φ σ G t ω) xs (G.W t ω) = 0} := by
    ext ω
    simp [mem_range]
  rw [hset]
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (sum_le_sum fun t _ => hb.measure_jInd_eq_zero_leF hRM hφ σ xs G t).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp

end Blk

end BcoDim.Width
