/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.CSEvents
public import BcoDim.Field.Width.CSRound
public import BcoDim.Field.Width.ULemma
public import BcoDim.Field.Anchor.Spec.P1

@[expose] public section

/-!
# Lemma C.5 of the paper under a field noise: the events `G_A` and `G_B`

The declarations of `BcoDim/Width/CSEvents.lean` that read the setting of the run or the noise law of a round, ported to
`G : LGSettingF d Ω` under a field noise (`BcoDim/Field/Anchor/Setting.lean`). The increments `incAF` and their frozen
means read the law `G.lawAt t ω` of round `t`; the family bound `measure_GA_compl_leF` is the Bernstein inequality
`G.bernstein_unionF` over the horizons; the (B-cond) bound `measure_B_round_leF` is the frozen-mean bound
`integral_frozen_leF`. The hypotheses `PsiAF` and `BCondF` take the noise law of the round directly. Every
deterministic declaration of the N3 file is used under its original name.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace
open BcoDim.Anchor

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Probability

namespace BcoDim.Width

variable {d : ℕ}

section Family

variable (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (xs : Euc d) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω)

/-- The increments of `G_A`, indexed by the horizon `T`: `1{1 ≤ t < T} e_t A_t(x⋆)` at the state of round `t`. -/
noncomputable def incAF (T t : ℕ) (pr : Ω × (Euc d × ℝ)) : ℝ :=
  cA p xs T t (stRF p φ σ G t pr.1) * linA p φ σ t (stRF p φ σ G t pr.1) xs pr.2.1 pr.2.2


end Family

theorem measurable_incAF (hRM : RunMeasF) (k : LGConst) (n : ℕ) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ)
    (xs : Euc d) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω) (T t : ℕ) :
    Measurable[(G.F t).prod inferInstance] (incAF (anchorPar k d n) φ σ xs G T t) := by
  have hst := hRM k d n φ hφ σ Ω G t
  have hΦ : Measurable (fun a : Tup d × (Euc d × ℝ) =>
      cA (anchorPar k d n) xs T t (ofTup a.1) * linA (anchorPar k d n) φ σ t (ofTup a.1) xs a.2.1 a.2.2) :=
    ((measurable_cA_tup _ xs T t).comp measurable_fst).mul (measurable_linA_tup _ hφ σ t xs)
  exact measurable_frozen_state hst hΦ

/-- The frozen mean of an increment of `G_A`: `E incAF = 1{1 ≤ t < T} e_t Ā_t(x⋆)`. -/
theorem integral_incAF (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (xs : Euc d) {Ω : Type} [MeasurableSpace Ω]
    (G : LGSettingF d Ω) (T t : ℕ) (ω : Ω) :
    ∫ u, incAF p φ σ xs G T t (ω, u) ∂(nuF d (G.lawAt t ω)) =
      cA p xs T t (stRF p φ σ G t ω) * linAbarF p φ σ (G.lawAt t ω) t (stRF p φ σ G t ω) xs := by
  simp only [incAF, linAbarF]
  exact integral_const_mul _ _

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

/-- (psi-A) for the increments of `G_A`: `E exp(|incAF|/α) ≤ 2`, the gate closed or open. -/
theorem psi_incAF (hPsi : PsiAF) {φ : Euc d → ℝ} (hφc : ConvexOn ℝ Set.univ φ) (hφl : LipschitzWith 1 φ) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (xs : Euc d) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω) (T t : ℕ)
    (ω : Ω) :
    ∫⁻ u, ENNReal.ofReal (exp (|incAF (anchorPar k d n) φ σ xs G T t (ω, u)| / alA (anchorPar k d n))) ∂(nuF d (G.lawAt t ω)) ≤
      2 := by
  set s := stRF (anchorPar k d n) φ σ G t ω with hs
  by_cases h : (1 ≤ t ∧ t < T) ∧ gateA (anchorPar k d n) xs s = 1
  · have hc : cA (anchorPar k d n) xs T t s = 1 := by
      unfold cA; rw [ite_eq_left h.1]; exact h.2
    have e : ∀ u : Euc d × ℝ, incAF (anchorPar k d n) φ σ xs G T t (ω, u) =
        linA (anchorPar k d n) φ σ t s xs u.1 u.2 := by
      intro u
      simp only [incAF, ← hs, hc, one_mul]
    simp only [e]
    obtain ⟨hst, hal⟩ := (gateA_eq_one_iff _ xs s).1 h.2
    exact hPsi k hb.valid d n hb.one_le_d hb.two_le_n hb.size φ hφc hφl σ hσ0 hσ1 (G.lawAt t ω)
      t h.1.1 s (hb.run_SA φ σ _ _ t) hst xs hal
  · have hc : cA (anchorPar k d n) xs T t s = 0 := by
      unfold cA
      split_ifs with h1
      · rcases gateA_eq_zero_or_one (anchorPar k d n) xs s with h0 | h0
        · exact h0
        · exact absurd ⟨h1, h0⟩ h
      · rfl
    have e : ∀ u : Euc d × ℝ, incAF (anchorPar k d n) φ σ xs G T t (ω, u) = 0 := by
      intro u
      simp only [incAF, ← hs, hc, zero_mul]
    simp only [e, abs_zero, zero_div, exp_zero, ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one]
    norm_num

/-- **`G_A`**: `P(∃ T ≤ n, N̄_A ≤ Σ_{t<n}(incA_T - E incA_T)) ≤ 1/n`. -/
theorem measure_GA_compl_leF (hRM : RunMeasF) (hPsi : PsiAF) {φ : Euc d → ℝ} (hφ : Continuous φ)
    (hφc : ConvexOn ℝ Set.univ φ) (hφl : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (xs : Euc d)
    {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω) :
    G.P {ω | ∃ T ∈ range (n + 1), nA (anchorPar k d n) ≤
        ∑ t ∈ range n, (incAF (anchorPar k d n) φ σ xs G T t (ω, G.U t ω) -
          ∫ u, incAF (anchorPar k d n) φ σ xs G T t (ω, u) ∂(nuF d (G.lawAt t ω)))} ≤ ENNReal.ofReal (1 / n) := by
  have := G.isProb
  have hn2 := hb.two_le_n
  have hn : (0 : ℝ) < n := hb.n_pos
  have hprod : (1 : ℝ) ≤ n * (n + 1) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    nlinarith
  have hL0 : 0 ≤ log ((n : ℝ) * (n + 1)) := log_nonneg hprod
  have hLN : log ((n : ℝ) * (n + 1)) ≤ n := by
    rw [log_le_iff_le_exp (by linarith)]
    exact mul_succ_le_exp hn2
  have h := G.bernstein_unionF (range (n + 1)) (g := fun T t => incAF (anchorPar k d n) φ σ xs G T t)
    (fun T t => measurable_incAF hRM k n hφ σ xs G T t) (α := fun _ => alA (anchorPar k d n))
    (fun _ => hb.alA_pos) (fun T t ω => hb.psi_incAF hPsi hφc hφl hσ0 hσ1 xs G T t ω) n hL0 hLN
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · rfl
  · congr 1
    rw [card_range, exp_neg, exp_log (by linarith)]
    push_cast
    field_simp

/-! ## `G_B` -/

/-- (B-cond) at round `t ≥ 1` under the gate: `P(1 ≤ t, e_t = 1, B̄₁ ≤ B_t(x⋆)) ≤ n⁻²`. -/
theorem measure_B_round_leF (hRM : RunMeasF) (hBC : BCondF) {φ : Euc d → ℝ} (hφ : Continuous φ)
    (hφc : ConvexOn ℝ Set.univ φ) (hφl : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (xs : Euc d)
    {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω) (t : ℕ) :
    G.P {ω | 1 ≤ t ∧ gateA (anchorPar k d n) xs (stRF (anchorPar k d n) φ σ G t ω) = 1 ∧
        thrB (anchorPar k d n) ≤ quadB (anchorPar k d n) φ σ t (stRF (anchorPar k d n) φ σ G t ω) xs (G.W t ω)
          (G.Z t ω)} ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
  have := G.isProb
  by_cases ht : 1 ≤ t
  swap
  · refine le_trans (measure_mono (t := ∅) fun ω hω => absurd hω.1 ht) ?_
    rw [measure_empty]
    exact zero_le
  have hst := hRM k d n φ hφ σ Ω G t
  -- the frozen indicator, through the closed form of `B`
  obtain ⟨f, hf⟩ : ∃ f : Ω × (Euc d × ℝ) → ℝ, f = fun pr =>
      gateA (anchorPar k d n) xs (stRF (anchorPar k d n) φ σ G t pr.1) *
        (if thrB (anchorPar k d n) ≤
            quadBc (anchorPar k d n) φ σ t (stRF (anchorPar k d n) φ σ G t pr.1) xs pr.2.1 pr.2.2 then 1 else 0) :=
    ⟨_, rfl⟩
  have hΦ : Measurable (fun a : Tup d × (Euc d × ℝ) => gateA (anchorPar k d n) xs (ofTup a.1) *
      (if thrB (anchorPar k d n) ≤ quadBc (anchorPar k d n) φ σ t (ofTup a.1) xs a.2.1 a.2.2 then (1 : ℝ) else 0)) :=
    ((measurable_gateA_tup _ xs).comp measurable_fst).mul
      (Measurable.ite (measurableSet_le measurable_const (measurable_quadBc_tup _ hφ σ t xs))
        measurable_const measurable_const)
  have hfm : Measurable[(G.F t).prod inferInstance] f := by
    rw [hf]
    exact measurable_frozen_state hst hΦ
  have hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := by
    intro x
    rw [hf]
    dsimp only
    rcases gateA_eq_zero_or_one (anchorPar k d n) xs (stRF (anchorPar k d n) φ σ G t x.1) with h | h <;>
      rw [h] <;> split_ifs <;> norm_num
  have hfU : Measurable[G.F (t + 1)] (fun ω => f (ω, G.U t ω)) :=
    measurable_frozen_vec (F := G.F) (G.measurable_U t) hfm
  have hint : Integrable (fun ω => f (ω, G.U t ω)) G.P :=
    Integrable.of_bound (hfU.mono (G.F.le _) le_rfl).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hf01 (ω, G.U t ω)])
  have hmean : ∀ ω, ∫ q, f (ω, q) ∂(nuF d (G.lawAt t ω)) ≤ 1 / (n : ℝ) ^ 2 := by
    intro ω
    have hn0 : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
    rcases gateA_eq_zero_or_one (anchorPar k d n) xs (stRF (anchorPar k d n) φ σ G t ω) with h | h
    · have e : (fun q : Euc d × ℝ => f (ω, q)) = fun _ => 0 := by
        funext q
        rw [hf]
        dsimp only
        rw [h, zero_mul]
      rw [e, integral_zero]
      exact hn0
    · obtain ⟨hstab, hal⟩ := (gateA_eq_one_iff _ xs _).1 h
      have hSA : ∀ x, (stRF (anchorPar k d n) φ σ G t ω).S ((stRF (anchorPar k d n) φ σ G t ω).A x) = x :=
        hb.run_SA φ σ _ _ t
      have hB := hBC k hb.valid d n hb.one_le_d hb.two_le_n hb.size φ hφc hφl σ hσ0 hσ1 (G.lawAt t ω)
        t ht _ hSA hstab xs hal
      have hmeas : MeasurableSet {q : Euc d × ℝ | thrB (anchorPar k d n) ≤
          quadBc (anchorPar k d n) φ σ t (stRF (anchorPar k d n) φ σ G t ω) xs q.1 q.2} :=
        measurableSet_le measurable_const (measurable_quadBc _ hφ σ t _ xs)
      have hset : {q : Euc d × ℝ | thrB (anchorPar k d n) ≤
            quadBc (anchorPar k d n) φ σ t (stRF (anchorPar k d n) φ σ G t ω) xs q.1 q.2} =
          {q : Euc d × ℝ | 31 * d * (anchorPar k d n).eta ^ 2 * (anchorPar k d n).Dmax ^ 2 * (anchorPar k d n).LP ≤
            quadB (anchorPar k d n) φ σ t (stRF (anchorPar k d n) φ σ G t ω) xs q.1 q.2} := by
        ext q
        simp only [Set.mem_ofPred_eq, thrB, quadB_eq_quadBc _ φ σ t hSA]
      have e : (fun q : Euc d × ℝ => f (ω, q)) = {q : Euc d × ℝ | thrB (anchorPar k d n) ≤
          quadBc (anchorPar k d n) φ σ t (stRF (anchorPar k d n) φ σ G t ω) xs q.1 q.2}.indicator 1 := by
        funext q
        rw [hf]
        dsimp only
        rw [h, one_mul]
        simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
      rw [e, integral_indicator_one hmeas, hset]
      exact ENNReal.toReal_le_of_le_ofReal hn0 hB
  have hE := integral_frozen_leF G t hfm (B := 1)
    (fun x => by rw [abs_le]; constructor <;> linarith [hf01 x]) hmean
  have hM := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => (hf01 (ω, G.U t ω)).1) hint 1
  rw [one_mul] at hM
  have hsub : {ω | 1 ≤ t ∧ gateA (anchorPar k d n) xs (stRF (anchorPar k d n) φ σ G t ω) = 1 ∧
      thrB (anchorPar k d n) ≤
        quadB (anchorPar k d n) φ σ t (stRF (anchorPar k d n) φ σ G t ω) xs (G.W t ω) (G.Z t ω)} ⊆
      {ω | 1 ≤ f (ω, G.U t ω)} := by
    intro ω hω
    obtain ⟨-, hg, hq⟩ := hω
    have hSA : ∀ x, (stRF (anchorPar k d n) φ σ G t ω).S ((stRF (anchorPar k d n) φ σ G t ω).A x) = x :=
      hb.run_SA φ σ _ _ t
    rw [quadB_eq_quadBc _ φ σ t hSA] at hq
    show 1 ≤ f (ω, G.U t ω)
    rw [hf]
    dsimp only [LGSettingF.U]
    rw [hg, one_mul, ite_eq_left hq]
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (hM.trans hE)

/-- **`G_B`**: `P(∃ t < n, 1 ≤ t, e_t = 1, B̄₁ ≤ B_t(x⋆)) ≤ 1/n`. -/
theorem measure_GB_compl_leF (hRM : RunMeasF) (hBC : BCondF) {φ : Euc d → ℝ} (hφ : Continuous φ)
    (hφc : ConvexOn ℝ Set.univ φ) (hφl : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (xs : Euc d)
    {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω) :
    G.P {ω | ∃ t < n, 1 ≤ t ∧ gateA (anchorPar k d n) xs (stRF (anchorPar k d n) φ σ G t ω) = 1 ∧
        thrB (anchorPar k d n) ≤ quadB (anchorPar k d n) φ σ t (stRF (anchorPar k d n) φ σ G t ω) xs (G.W t ω)
          (G.Z t ω)} ≤ ENNReal.ofReal (1 / n) := by
  have hn : (0 : ℝ) < n := hb.n_pos
  have hset : {ω | ∃ t < n, 1 ≤ t ∧ gateA (anchorPar k d n) xs (stRF (anchorPar k d n) φ σ G t ω) = 1 ∧
        thrB (anchorPar k d n) ≤ quadB (anchorPar k d n) φ σ t (stRF (anchorPar k d n) φ σ G t ω) xs (G.W t ω)
          (G.Z t ω)} =
      ⋃ t ∈ range n, {ω | 1 ≤ t ∧ gateA (anchorPar k d n) xs (stRF (anchorPar k d n) φ σ G t ω) = 1 ∧
        thrB (anchorPar k d n) ≤ quadB (anchorPar k d n) φ σ t (stRF (anchorPar k d n) φ σ G t ω) xs (G.W t ω)
          (G.Z t ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_range, exists_prop]
  rw [hset]
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (sum_le_sum fun t _ => hb.measure_B_round_leF hRM hBC hφ hφc hφl hσ0 hσ1 xs G t).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp
end Blk

end BcoDim.Width
