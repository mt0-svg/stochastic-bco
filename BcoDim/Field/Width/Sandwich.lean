/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.Sandwich
public import BcoDim.Field.Width.SandPath

@[expose] public section

/-!
# Lemma C.2 of the paper, the sandwich, under a field noise

`Blk.lemmaS` of `BcoDim/Width/Sandwich.lean` on a setting under a field noise: `P(StabRun ∧ ¬ Sandwich) ≤ 3/n`
(`Blk.lemmaSF`). The three families of frozen increments are those of the N3 file, read at the state `stRF`; their
`ψ₁` bounds hold under the noise law of every round (`lintegral_exp_abs_yInc_leF`), and Bernstein's inequality is
applied through `LGSettingF.bernstein_unionF`. The deterministic part (`Blk.sandwich_of_net`, the counts) is that of
the N3 file.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace
open BcoDim.Anchor

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Probability

namespace BcoDim.Width

variable {d : ℕ}

/-- A frozen increment `c(state) · y(state, q)` of round `r` is measurable for `F r ⊗ B`. -/
theorem measurable_frozen_mul_yIncF (hRM : RunMeasF) (k : LGConst) (n : ℕ) {φ : Euc d → ℝ} (hφ : Continuous φ)
    (σ : ℝ) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω) (r : ℕ) (x : Euc d) {c : Tup d → ℝ}
    (hc : Measurable c) :
    Measurable[(G.F r).prod inferInstance] (fun pr : Ω × (Euc d × ℝ) =>
      c (LGState.tup ((anchorPar k d n).run φ σ (G.wseq pr.1) (G.zseq pr.1) r)) *
        yInc (anchorPar k d n) φ σ r ((anchorPar k d n).run φ σ (G.wseq pr.1) (G.zseq pr.1) r) x pr.2.1 pr.2.2) := by
  have hst := hRM k d n φ hφ σ Ω G r
  have hΦ : Measurable (fun a : Tup d × (Euc d × ℝ) =>
      c a.1 * yInc (anchorPar k d n) φ σ r (ofTup a.1) x a.2.1 a.2.2) :=
    (hc.comp measurable_fst).mul (measurable_yInc_tup _ hφ σ r x)
  exact measurable_frozen_state hst hΦ

/-- `|y|` frozen at round `r` is measurable for `F r ⊗ B`. -/
theorem measurable_frozen_abs_yIncF (hRM : RunMeasF) (k : LGConst) (n : ℕ) {φ : Euc d → ℝ} (hφ : Continuous φ)
    (σ : ℝ) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω) (r : ℕ) (x : Euc d) :
    Measurable[(G.F r).prod inferInstance] (fun pr : Ω × (Euc d × ℝ) =>
      |yInc (anchorPar k d n) φ σ r ((anchorPar k d n).run φ σ (G.wseq pr.1) (G.zseq pr.1) r) x pr.2.1 pr.2.2|) := by
  have hst := hRM k d n φ hφ σ Ω G r
  have hΦ : Measurable (fun a : Tup d × (Euc d × ℝ) => |yInc (anchorPar k d n) φ σ r (ofTup a.1) x a.2.1 a.2.2|) :=
    (measurable_yInc_tup _ hφ σ r x).abs
  exact measurable_frozen_state hst hΦ


namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

/-- The `ψ₁` bound of a weighted step: `E exp(|c y|/(M · 5 κ λ D_max)) ≤ 2` for `|c| ≤ M`. -/
theorem lintegral_exp_abs_mul_yInc_leF (φ : Euc d → ℝ) (σ : ℝ) (κ : NoiseLaw (Euc d)) (t : ℕ) (s : LGState d)
    (x : Euc d) {c M : ℝ}
    (hM : 0 < M) (hc : |c| ≤ M) :
    ∫⁻ q, ENNReal.ofReal (exp (|c * yInc (anchorPar k d n) φ σ t s x q.1 q.2| /
        (M * (5 * (kap (anchorPar k d n) * (anchorPar k d n).lam * (anchorPar k d n).Dmax))))) ∂(nuF d κ) ≤ 2 := by
  set α := 5 * (kap (anchorPar k d n) * (anchorPar k d n).lam * (anchorPar k d n).Dmax)
  have hα : 0 < α := by
    have := hb.kap_pos
    have := hb.lam_pos
    have := hb.Dmax_pos
    positivity
  refine le_trans (lintegral_mono fun q => ?_) (hb.lintegral_exp_abs_yInc_leF φ σ κ t s x)
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
  rw [abs_mul]
  calc |c| * |yInc (anchorPar k d n) φ σ t s x q.1 q.2| / (M * α) ≤
      M * |yInc (anchorPar k d n) φ σ t s x q.1 q.2| / (M * α) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) (by positivity)
    _ = |yInc (anchorPar k d n) φ σ t s x q.1 q.2| / α := mul_div_mul_left _ _ hM.ne'

end Blk

/-! ## The three families -/

section Families

variable (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω)

/-- Family 1, the pairs `i = (x, t, T)`: `-1{t ≤ r < T} y_r(x)`. -/
noncomputable def incPairF (i : Euc d × ℕ × ℕ) (r : ℕ) (pr : Ω × (Euc d × ℝ)) : ℝ :=
  (if i.2.1 ≤ r ∧ r < i.2.2 then (-1 : ℝ) else 0) * yInc p φ σ r (stRF p φ σ G r pr.1) i.1 pr.2.1 pr.2.2

/-- Family 2: `|y_r(x)|`. -/
noncomputable def incAbsF (x : Euc d) (r : ℕ) (pr : Ω × (Euc d × ℝ)) : ℝ :=
  |yInc p φ σ r (stRF p φ σ G r pr.1) x pr.2.1 pr.2.2|


/-- Family 3, the peeled sums: `1{r < T, ρ_r ≤ ℓ_j} ρ_r y_r(x)`. -/
noncomputable def incPeelF (i : Euc d × ℕ × ℕ) (r : ℕ) (pr : Ω × (Euc d × ℝ)) : ℝ :=
  peelW p i r (stRF p φ σ G r pr.1) * yInc p φ σ r (stRF p φ σ G r pr.1) i.1 pr.2.1 pr.2.2

theorem sum_incPair_eqF (x : Euc d) (t T n : ℕ) (ω : Ω) :
    ∑ r ∈ range n, (incPairF p φ σ G (x, t, T) r (ω, G.U r ω) -
        ∫ u, incPairF p φ σ G (x, t, T) r (ω, u) ∂(nuF d (G.lawAt r ω))) =
      ∑ r ∈ range n, ((if t ≤ r ∧ r < T then (-1 : ℝ) else 0) * yR p φ σ (G.wseq ω) (G.zseq ω) x r -
        (if t ≤ r ∧ r < T then (-1 : ℝ) else 0) * eRF p φ σ (G.wseq ω) (G.zseq ω) (fun r => G.lawAt r ω) x r) := by
  refine sum_congr rfl fun r _ => ?_
  simp only [incPairF, integral_const_mul]
  rfl

theorem sum_incAbs_eqF (x : Euc d) (n : ℕ) (ω : Ω) :
    ∑ r ∈ range n, (incAbsF p φ σ G x r (ω, G.U r ω) - ∫ u, incAbsF p φ σ G x r (ω, u) ∂(nuF d (G.lawAt r ω))) =
      ∑ r ∈ range n, (|yR p φ σ (G.wseq ω) (G.zseq ω) x r| - aRF p φ σ (G.wseq ω) (G.zseq ω) (fun r => G.lawAt r ω) x r) :=
  sum_congr rfl fun _ _ => rfl

theorem sum_incPeel_eqF (x : Euc d) (j T n : ℕ) (ω : Ω) :
    ∑ r ∈ range n, (incPeelF p φ σ G (x, j, T) r (ω, G.U r ω) -
        ∫ u, incPeelF p φ σ G (x, j, T) r (ω, u) ∂(nuF d (G.lawAt r ω))) =
      ∑ r ∈ range n,
        ((if r < T ∧ rhoR p φ σ (G.wseq ω) (G.zseq ω) x r ≤ rhoR p φ σ (G.wseq ω) (G.zseq ω) x 0 * 2 ^ j then
            rhoR p φ σ (G.wseq ω) (G.zseq ω) x r else 0) * yR p φ σ (G.wseq ω) (G.zseq ω) x r -
          (if r < T ∧ rhoR p φ σ (G.wseq ω) (G.zseq ω) x r ≤ rhoR p φ σ (G.wseq ω) (G.zseq ω) x 0 * 2 ^ j then
            rhoR p φ σ (G.wseq ω) (G.zseq ω) x r else 0) * eRF p φ σ (G.wseq ω) (G.zseq ω) (fun r => G.lawAt r ω) x r) := by
  refine sum_congr rfl fun r _ => ?_
  simp only [incPeelF, integral_const_mul]
  rfl

end Families

theorem measurable_incPairF (hRM : RunMeasF) (k : LGConst) (n : ℕ) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ)
    {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω) (i : Euc d × ℕ × ℕ) (r : ℕ) :
    Measurable[(G.F r).prod inferInstance] (incPairF (anchorPar k d n) φ σ G i r) :=
  measurable_frozen_mul_yIncF hRM k n hφ σ G r i.1
    (c := fun _ => if i.2.1 ≤ r ∧ r < i.2.2 then (-1 : ℝ) else 0) measurable_const

theorem measurable_incAbsF (hRM : RunMeasF) (k : LGConst) (n : ℕ) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ)
    {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω) (x : Euc d) (r : ℕ) :
    Measurable[(G.F r).prod inferInstance] (incAbsF (anchorPar k d n) φ σ G x r) :=
  measurable_frozen_abs_yIncF hRM k n hφ σ G r x

theorem measurable_incPeelF (hRM : RunMeasF) (k : LGConst) (n : ℕ) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ)
    {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω) (i : Euc d × ℕ × ℕ) (r : ℕ) :
    Measurable[(G.F r).prod inferInstance] (incPeelF (anchorPar k d n) φ σ G i r) :=
  measurable_frozen_mul_yIncF hRM k n hφ σ G r i.1
    (c := fun a => peelW (anchorPar k d n) i r (ofTup a))
    (measurable_peelWeight r i.2.2 i.1 (‖(anchorPar k d n).init.S i.1‖ ^ 2 * 2 ^ i.2.1))

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

variable (φ : Euc d → ℝ) (σ : ℝ) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω)

theorem psi_incPairF (i : Euc d × ℕ × ℕ) (r : ℕ) (ω : Ω) :
    ∫⁻ u, ENNReal.ofReal (exp (|incPairF (anchorPar k d n) φ σ G i r (ω, u)| /
      (5 * (kap (anchorPar k d n) * (anchorPar k d n).lam * (anchorPar k d n).Dmax)))) ∂(nuF d (G.lawAt r ω)) ≤ 2 := by
  have h := hb.lintegral_exp_abs_mul_yInc_leF φ σ (G.lawAt r ω) r (stRF (anchorPar k d n) φ σ G r ω) i.1 (M := 1) one_pos
    (c := if i.2.1 ≤ r ∧ r < i.2.2 then (-1 : ℝ) else 0) (by split_ifs <;> simp)
  rw [one_mul] at h
  exact h

theorem psi_incAbsF (x : Euc d) (r : ℕ) (ω : Ω) :
    ∫⁻ u, ENNReal.ofReal (exp (|incAbsF (anchorPar k d n) φ σ G x r (ω, u)| /
      (5 * (kap (anchorPar k d n) * (anchorPar k d n).lam * (anchorPar k d n).Dmax)))) ∂(nuF d (G.lawAt r ω)) ≤ 2 := by
  simp only [incAbsF, abs_abs]
  exact hb.lintegral_exp_abs_yInc_leF φ σ (G.lawAt r ω) r _ x

theorem psi_incPeelF (i : Euc d × ℕ × ℕ) (r : ℕ) (ω : Ω) :
    ∫⁻ u, ENNReal.ofReal (exp (|incPeelF (anchorPar k d n) φ σ G i r (ω, u)| /
      (peelM (anchorPar k d n) i *
        (5 * (kap (anchorPar k d n) * (anchorPar k d n).lam * (anchorPar k d n).Dmax))))) ∂(nuF d (G.lawAt r ω)) ≤ 2 := by
  have e : ∀ u : Euc d × ℝ, incPeelF (anchorPar k d n) φ σ G i r (ω, u) =
      peelW (anchorPar k d n) i r (stRF (anchorPar k d n) φ σ G r ω) *
        yInc (anchorPar k d n) φ σ r (stRF (anchorPar k d n) φ σ G r ω) i.1 u.1 u.2 := fun _ => rfl
  simp only [e]
  exact hb.lintegral_exp_abs_mul_yInc_leF φ σ (G.lawAt r ω) r (stRF (anchorPar k d n) φ σ G r ω) i.1 (hb.peelM_pos i)
    (abs_peelW_le_peelM i r (stRF (anchorPar k d n) φ σ G r ω))


/-! ## Lemma C.2 of the paper -/

/-- Off the three Bernstein events, a stable path satisfies (S2) and (S1). -/
theorem sandwich_of_goodF (hCF : CloudFacts) (hBB : BiasBF) {φ : Euc d → ℝ} (hφc : ConvexOn ℝ Set.univ φ)
    (hφL : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {C : Finset (Euc d)}
    (hCball : ∀ x ∈ C, ‖x‖ ≤ 1) (hCnet : ∀ u : Euc d, ‖u‖ ≤ 1 → ∃ x ∈ C, ‖u - x‖ ≤ 1 / (anchorPar k d n).cP)
    {Ω : Type} [MeasurableSpace Ω] (G : LGSettingF d Ω) (ω : Ω)
    (hst : StabRun (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω))
    (h1 : ∀ x ∈ C, x ≠ 0 → ∀ t ≤ n, ∀ T ≤ n,
      ∑ r ∈ range n, (incPairF (anchorPar k d n) φ σ G (x, t, T) r (ω, G.U r ω) -
        ∫ u, incPairF (anchorPar k d n) φ σ G (x, t, T) r (ω, u) ∂(nuF d (G.lawAt r ω))) < (anchorPar k d n).epsB)
    (h2 : ∀ x ∈ C, x ≠ 0 →
      ∑ r ∈ range n, (incAbsF (anchorPar k d n) φ σ G x r (ω, G.U r ω) -
        ∫ u, incAbsF (anchorPar k d n) φ σ G x r (ω, u) ∂(nuF d (G.lawAt r ω))) < (anchorPar k d n).epsB)
    (h3 : ∀ x ∈ C, x ≠ 0 → ∀ j ≤ ⌈(anchorPar k d n).SigInvMax⌉₊, ∀ T ≤ n,
      |∑ r ∈ range n, (incPeelF (anchorPar k d n) φ σ G (x, j, T) r (ω, G.U r ω) -
        ∫ u, incPeelF (anchorPar k d n) φ σ G (x, j, T) r (ω, u) ∂(nuF d (G.lawAt r ω)))| <
        ‖(anchorPar k d n).init.S x‖ ^ 2 * 2 ^ j * (anchorPar k d n).epsB) :
    Sandwich (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) := by
  have hS2 : ∀ x ∈ C, x ≠ 0 → ∀ t T, t ≤ T → T ≤ n →
      rhoR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) x t ≤
        exp (anchorPar k d n).epsTwo * rhoR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) x T := by
    intro x hx hx0 t T htT hTn
    refine hb.rho_le_exp_mulF (Ls := fun r => G.lawAt r ω) hCF hBB hφc hφL hσ0 hσ1 hst hx0 (fun t' ht' T' hT' => ?_) ?_ htT hTn
    · rw [← sum_incPair_eqF]
      exact h1 x hx hx0 t' ht' T' hT'
    · rw [← sum_incAbs_eqF]
      exact h2 x hx hx0
  have hS1 : ∀ x ∈ C, x ≠ 0 → ∀ T ≤ n,
      |rhoR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) x T - qR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) T x| ≤
        (anchorPar k d n).epsOne * rhoR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) x T := by
    intro x hx hx0 T hTn
    refine hb.abs_rho_sub_qR_leF (Ls := fun r => G.lawAt r ω) hBB hφc hφL hσ0 hσ1 hst hx0 (hS2 x hx hx0) (fun j hj T' hT' => ?_) hTn
    rw [← sum_incPeel_eqF]
    exact h3 x hx hx0 j hj T' hT'
  exact hb.sandwich_of_net hCF hφc hφL hst hCball hCnet hS2 hS1

/-- **Lemma C.2 of the paper**: for constants under `Blk` with `3 d L_P ≤ n`, a convex
`1`-Lipschitz loss read with noise `σ Z`, `0 ≤ σ ≤ 1`, the stable paths of the run on which (S2) or (S1) fails have
probability at most `3/n`. -/
theorem lemmaSF (hCF : CloudFacts) (hBB : BiasBF) (hRM : RunMeasF) (hL : 3 * d * (anchorPar k d n).LP ≤ n)
    {φ : Euc d → ℝ} (hφc : ConvexOn ℝ Set.univ φ) (hφL : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (Ω : Type) [MeasurableSpace Ω] (G : LGSettingF d Ω) :
    G.P {ω | StabRun (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) ∧
      ¬ Sandwich (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω)} ≤ ENNReal.ofReal (3 / n) := by
  classical
  have := G.isProb
  have hφ : Continuous φ := hφL.continuous
  have hcP := hb.cP_pos
  obtain ⟨C, hCball, -, hCnet, hCcard⟩ :=
    BcoDim.Vendor.AdversarialBco.Poly.existsNet d 1 (1 / (anchorPar k d n).cP) zero_le_one (by positivity)
  have hCball' : ∀ x ∈ C, ‖x‖ ≤ 1 := fun x hx => by
    have := hCball hx
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  have hCnet' : ∀ u : Euc d, ‖u‖ ≤ 1 → ∃ x ∈ C, ‖u - x‖ ≤ 1 / (anchorPar k d n).cP := fun u hu => by
    obtain ⟨x, hx, hdist⟩ := hCnet u (by rwa [Metric.mem_closedBall, dist_zero_right])
    exact ⟨x, hx, by rwa [dist_eq_norm] at hdist⟩
  obtain ⟨C', hC'⟩ : ∃ C' : Finset (Euc d), C' = C.filter (fun x => x ≠ 0) := ⟨_, rfl⟩
  have hmem : ∀ x ∈ C, x ≠ 0 → x ∈ C' := fun x hx hx0 => by rw [hC']; exact mem_filter.2 ⟨hx, hx0⟩
  have hC'card : (C'.card : ℝ) ≤ (3 * (anchorPar k d n).cP) ^ d := by
    have h1 : (C'.card : ℝ) ≤ C.card := by rw [hC']; exact_mod_cast card_filter_le _ _
    have h2 : (1 + 2 * 1 / (1 / (anchorPar k d n).cP)) ≤ 3 * (anchorPar k d n).cP := by
      rw [mul_one, div_div_eq_mul_div, div_one]
      linarith [hb.two_le_cP]
    exact h1.trans (hCcard.trans (pow_le_pow_left₀ (by positivity) h2 d))
  obtain ⟨α0, hα0⟩ : ∃ α0 : ℝ, α0 = 5 * (kap (anchorPar k d n) * (anchorPar k d n).lam * (anchorPar k d n).Dmax) :=
    ⟨_, rfl⟩
  have hα0pos : 0 < α0 := by
    rw [hα0]
    have := hb.kap_pos
    have := hb.lam_pos
    have := hb.Dmax_pos
    positivity
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = 3 * d * (anchorPar k d n).LP := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hLdef]; have := hb.LP_pos; positivity
  have hLn : L ≤ n := by rw [hLdef]; exact hL
  have hεB : (anchorPar k d n).epsB = 66 * α0 * √(n * L) := by rw [hα0, hLdef]; exact epsB_eq
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈(anchorPar k d n).SigInvMax⌉₊ := ⟨_, rfl⟩
  obtain ⟨I1, hI1⟩ : ∃ I1 : Finset (Euc d × ℕ × ℕ), I1 = C' ×ˢ (range (n + 1) ×ˢ range (n + 1)) := ⟨_, rfl⟩
  obtain ⟨I3, hI3⟩ : ∃ I3 : Finset (Euc d × ℕ × ℕ), I3 = C' ×ˢ (range (K + 1) ×ˢ range (n + 1)) := ⟨_, rfl⟩
  have hB1 := G.bernstein_unionF I1
    (measurable_incPairF hRM k n hφ σ G) (fun _ => hα0pos) (by rw [hα0]; exact hb.psi_incPairF φ σ G) n hL0 hLn
  have hB2 := G.bernstein_unionF C'
    (measurable_incAbsF hRM k n hφ σ G) (fun _ => hα0pos) (by rw [hα0]; exact hb.psi_incAbsF φ σ G) n hL0 hLn
  have hB3 := G.bernstein_union_absF I3
    (measurable_incPeelF hRM k n hφ σ G) (fun i => mul_pos (hb.peelM_pos i) hα0pos)
    (by rw [hα0]; exact hb.psi_incPeelF φ σ G) n hL0 hLn
  refine le_trans (measure_le_of_subset_union3 G.P ?_ hB1 hB2 hB3) ?_
  · intro ω hω
    obtain ⟨hst, hns⟩ := hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    refine hns (hb.sandwich_of_goodF hCF hBB hφc hφL hσ0 hσ1 hCball' hCnet' G ω hst ?_ ?_ ?_)
    · intro x hx hx0 t ht T hT
      rw [hεB]
      exact h1 (x, t, T) (by rw [hI1]; exact mem_product.2 ⟨hmem x hx hx0, mem_product.2
        ⟨mem_range.2 (show t < n + 1 by omega), mem_range.2 (show T < n + 1 by omega)⟩⟩)
    · intro x hx hx0
      rw [hεB]
      exact h2 x (hmem x hx hx0)
    · intro x hx hx0 j hj T hT
      have h := h3 (x, j, T) (by rw [hI3]; exact mem_product.2 ⟨hmem x hx hx0, mem_product.2
        ⟨mem_range.2 (show j < K + 1 by omega), mem_range.2 (show T < n + 1 by omega)⟩⟩)
      have hM : peelM (anchorPar k d n) (x, j, T) = ‖(anchorPar k d n).init.S x‖ ^ 2 * 2 ^ j := by
        simp [peelM, hx0]
      rw [hM] at h
      rw [hεB]
      calc _ < 66 * (‖(anchorPar k d n).init.S x‖ ^ 2 * 2 ^ j * α0) * √(n * L) := h
        _ = _ := by ring
  · have hc1 : (I1.card : ℝ) * exp (-L) ≤ 1 / n := by
      have hcard : (I1.card : ℝ) = C'.card * (((n : ℝ) + 1) * (n + 1)) := by
        rw [hI1, card_product, card_product, card_range]
        push_cast
        ring
      rw [hcard, hLdef]
      exact hb.count_pairs (by positivity) hC'card
    have hc2 : (C'.card : ℝ) * exp (-L) ≤ 1 / n := by
      rw [hLdef]
      exact hb.count_one (by positivity) hC'card
    have hc3 : 2 * (I3.card : ℝ) * exp (-L) ≤ 1 / n := by
      have hcard : 2 * (I3.card : ℝ) = C'.card * (2 * (((K : ℝ) + 1) * ((n : ℝ) + 1))) := by
        rw [hI3, card_product, card_product, card_range, card_range]
        push_cast
        ring
      rw [hcard, hLdef, hK]
      exact hb.count_peel (by positivity) hC'card
    calc _ ≤ ENNReal.ofReal (1 / n) + ENNReal.ofReal (1 / n) + ENNReal.ofReal (1 / n) :=
          add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hc1) (ENNReal.ofReal_le_ofReal hc2))
            (ENNReal.ofReal_le_ofReal hc3)
      _ = ENNReal.ofReal (3 / n) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring

end Blk

end BcoDim.Width
