/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.SandPath
public import BcoDim.Vendor.AdversarialBco.Poly.CoverProof

@[expose] public section

/-!
# Lemma C.2 of the paper: the sandwich

On a probability setting of the anchor's run (horizon `n`, constants under
`Blk`, `3 d L_P ≤ n`), the stable paths on which (S2) or (S1) fails have probability at most `3/n`:

  `P(StabRun ∧ ¬ Sandwich) ≤ 3/n`  (`Blk.lemmaS`),

with (S2) `‖S_t x‖² ≤ ϱ ‖S_T x‖²` for `t ≤ T ≤ n`, `ϱ ≤ 1.25` (`Blk.rhoS_le`), and (S1)
`|‖S_T x‖² - q_R(T, x)| ≤ ε_S ‖S_T x‖²`, `ε_S ≤ 1/10` (`LGPar.SizeOK.K4`).

The proof applies Bernstein's inequality (`bernstein_unionN`, `bernstein_union_absN`, at `L = 3 d L_P`) to three
finite families of frozen increments indexed by the nonzero points `x` of a `1/c_P`-net `C` of the unit ball
(`BcoDim.Vendor.AdversarialBco.Poly.existsNet`, `|C| ≤ (1 + 2 c_P)^d`):

1. `(x, t, T)`, `t, T ≤ n`: `-1{t ≤ r < T} y_r(x)`, upper tail;
2. `x`: `|y_r(x)|`, upper tail;
3. `(x, j, T)`, `j ≤ ⌈Σ_max⁻¹⌉₊`, `T ≤ n`: `1{r < T, ρ_r ≤ ℓ_j} ρ_r y_r(x)` with `ℓ_j = ‖S_0 x‖² 2^j`, both tails.

Each fails with probability at most `1/n` by the count `(3 c_P)^d F n ≤ c_P^{3d} = e^L` (`(K2)`); off the three
events, `Blk.sandwich_of_net` gives (S2) and (S1).
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace
open BcoDim.Anchor

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Width

variable {d : ℕ}

/-- A frozen increment `c(state) · y(state, q)` of round `r` is measurable for `F r ⊗ B`. -/
theorem measurable_frozen_mul_yInc (hRM : RunMeasN) (k : LGConst) (n : ℕ) {φ : Euc d → ℝ} (hφ : Continuous φ)
    (σ : ℝ) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω) (r : ℕ) (x : Euc d) {c : Tup d → ℝ}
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
theorem measurable_frozen_abs_yInc (hRM : RunMeasN) (k : LGConst) (n : ℕ) {φ : Euc d → ℝ} (hφ : Continuous φ)
    (σ : ℝ) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω) (r : ℕ) (x : Euc d) :
    Measurable[(G.F r).prod inferInstance] (fun pr : Ω × (Euc d × ℝ) =>
      |yInc (anchorPar k d n) φ σ r ((anchorPar k d n).run φ σ (G.wseq pr.1) (G.zseq pr.1) r) x pr.2.1 pr.2.2|) := by
  have hst := hRM k d n φ hφ σ Ω G r
  have hΦ : Measurable (fun a : Tup d × (Euc d × ℝ) => |yInc (anchorPar k d n) φ σ r (ofTup a.1) x a.2.1 a.2.2|) :=
    (measurable_yInc_tup _ hφ σ r x).abs
  exact measurable_frozen_state hst hΦ

/-- The weight `1{r < T, ‖S x‖² ≤ ℓ} ‖S x‖²` of the peeled family is a measurable function of the state. -/
theorem measurable_peelWeight (r T : ℕ) (x : Euc d) (l : ℝ) :
    Measurable (fun a : Tup d => if r < T ∧ ‖(ofTup a).S x‖ ^ 2 ≤ l then ‖(ofTup a).S x‖ ^ 2 else 0) := by
  have hc : Continuous (fun a : Tup d => ‖(ofTup a).S x‖ ^ 2) := by
    simp only [ofTup]; fun_prop
  refine Measurable.ite ?_ hc.measurable measurable_const
  rw [Set.ofPred_and]
  exact (MeasurableSet.const _).inter (measurableSet_le hc.measurable measurable_const)

/-- The count of the union bound: `N F e^{-L} ≤ 1/n` for `N ≤ (3 c_P)^d` and `3 F n ≤ c_P²`, `L = 3 d L_P`. -/
theorem Blk.count_le {k : LGConst} {n : ℕ} (hb : Blk k d n) {N F : ℝ} (_hN0 : 0 ≤ N)
    (hN : N ≤ (3 * (anchorPar k d n).cP) ^ d) (hF : 0 ≤ F) (h : 3 * (F * n) ≤ (anchorPar k d n).cP ^ 2) :
    N * F * exp (-(3 * d * (anchorPar k d n).LP)) ≤ 1 / n := by
  have hc := hb.two_le_cP
  have hn := hb.n_pos
  have hexp : exp (3 * d * (anchorPar k d n).LP) = (anchorPar k d n).cP ^ (3 * d) := by
    have : (3 * d * (anchorPar k d n).LP) = ((3 * d : ℕ) : ℝ) * (anchorPar k d n).LP := by push_cast; ring
    rw [this, exp_natCast_mul, LGPar.LP, exp_log hb.cP_pos]
  have h1 := three_mul_pow_mul_le hc (by positivity) h hb.one_le_d
  have h2 : N * (F * n) ≤ (3 * (anchorPar k d n).cP) ^ d * (F * n) :=
    mul_le_mul_of_nonneg_right hN (by positivity)
  rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) hn, hexp, one_mul]
  nlinarith

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

/-- The `ψ₁` bound of a weighted step: `E exp(|c y|/(M · 5 κ λ D_max)) ≤ 2` for `|c| ≤ M`. -/
theorem lintegral_exp_abs_mul_yInc_le (φ : Euc d → ℝ) (σ : ℝ) (ν₀ : ProbabilityMeasure ℝ) (t : ℕ) (s : LGState d)
    (x : Euc d) {c M : ℝ}
    (hM : 0 < M) (hc : |c| ≤ M) :
    ∫⁻ q, ENNReal.ofReal (exp (|c * yInc (anchorPar k d n) φ σ t s x q.1 q.2| /
        (M * (5 * (kap (anchorPar k d n) * (anchorPar k d n).lam * (anchorPar k d n).Dmax))))) ∂(nuN d ν₀) ≤ 2 := by
  set α := 5 * (kap (anchorPar k d n) * (anchorPar k d n).lam * (anchorPar k d n).Dmax)
  have hα : 0 < α := by
    have := hb.kap_pos
    have := hb.lam_pos
    have := hb.Dmax_pos
    positivity
  refine le_trans (lintegral_mono fun q => ?_) (hb.lintegral_exp_abs_yInc_le φ σ ν₀ t s x)
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
  rw [abs_mul]
  calc |c| * |yInc (anchorPar k d n) φ σ t s x q.1 q.2| / (M * α) ≤
      M * |yInc (anchorPar k d n) φ σ t s x q.1 q.2| / (M * α) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) (by positivity)
    _ = |yInc (anchorPar k d n) φ σ t s x q.1 q.2| / α := mul_div_mul_left _ _ hM.ne'

end Blk

/-! ## The three families -/

section Families

variable (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω)

/-- The state before round `r` on the path of `ω`. -/
noncomputable def stR (r : ℕ) (ω : Ω) : LGState d := p.run φ σ (G.wseq ω) (G.zseq ω) r

/-- Family 1, the pairs `i = (x, t, T)`: `-1{t ≤ r < T} y_r(x)`. -/
noncomputable def incPair (i : Euc d × ℕ × ℕ) (r : ℕ) (pr : Ω × (Euc d × ℝ)) : ℝ :=
  (if i.2.1 ≤ r ∧ r < i.2.2 then (-1 : ℝ) else 0) * yInc p φ σ r (stR p φ σ G r pr.1) i.1 pr.2.1 pr.2.2

/-- Family 2: `|y_r(x)|`. -/
noncomputable def incAbs (x : Euc d) (r : ℕ) (pr : Ω × (Euc d × ℝ)) : ℝ :=
  |yInc p φ σ r (stR p φ σ G r pr.1) x pr.2.1 pr.2.2|

/-- The weight of family 3 at `i = (x, j, T)`: `1{r < T, ‖S x‖² ≤ ℓ_j} ‖S x‖²`, `ℓ_j = ‖S_0 x‖² 2^j`. -/
noncomputable def peelW (i : Euc d × ℕ × ℕ) (r : ℕ) (s : LGState d) : ℝ :=
  if r < i.2.2 ∧ ‖s.S i.1‖ ^ 2 ≤ ‖p.init.S i.1‖ ^ 2 * 2 ^ i.2.1 then ‖s.S i.1‖ ^ 2 else 0

/-- Family 3, the peeled sums: `1{r < T, ρ_r ≤ ℓ_j} ρ_r y_r(x)`. -/
noncomputable def incPeel (i : Euc d × ℕ × ℕ) (r : ℕ) (pr : Ω × (Euc d × ℝ)) : ℝ :=
  peelW p i r (stR p φ σ G r pr.1) * yInc p φ σ r (stR p φ σ G r pr.1) i.1 pr.2.1 pr.2.2

/-- The scale of family 3: `ℓ_j` for `x ≠ 0`, and `1` at `x = 0`, where the weight vanishes. -/
noncomputable def peelM (i : Euc d × ℕ × ℕ) : ℝ := if i.1 = 0 then 1 else ‖p.init.S i.1‖ ^ 2 * 2 ^ i.2.1

theorem sum_incPair_eq (x : Euc d) (t T n : ℕ) (ω : Ω) :
    ∑ r ∈ range n, (incPair p φ σ G (x, t, T) r (ω, LGSettingWN.U G r ω) -
        ∫ u, incPair p φ σ G (x, t, T) r (ω, u) ∂(nuN d (G.N r))) =
      ∑ r ∈ range n, ((if t ≤ r ∧ r < T then (-1 : ℝ) else 0) * yR p φ σ (G.wseq ω) (G.zseq ω) x r -
        (if t ≤ r ∧ r < T then (-1 : ℝ) else 0) * eR p φ σ (G.wseq ω) (G.zseq ω) G.N x r) := by
  refine sum_congr rfl fun r _ => ?_
  simp only [incPair, integral_const_mul]
  rfl

theorem sum_incAbs_eq (x : Euc d) (n : ℕ) (ω : Ω) :
    ∑ r ∈ range n, (incAbs p φ σ G x r (ω, LGSettingWN.U G r ω) - ∫ u, incAbs p φ σ G x r (ω, u) ∂(nuN d (G.N r))) =
      ∑ r ∈ range n, (|yR p φ σ (G.wseq ω) (G.zseq ω) x r| - aR p φ σ (G.wseq ω) (G.zseq ω) G.N x r) :=
  sum_congr rfl fun _ _ => rfl

theorem sum_incPeel_eq (x : Euc d) (j T n : ℕ) (ω : Ω) :
    ∑ r ∈ range n, (incPeel p φ σ G (x, j, T) r (ω, LGSettingWN.U G r ω) -
        ∫ u, incPeel p φ σ G (x, j, T) r (ω, u) ∂(nuN d (G.N r))) =
      ∑ r ∈ range n,
        ((if r < T ∧ rhoR p φ σ (G.wseq ω) (G.zseq ω) x r ≤ rhoR p φ σ (G.wseq ω) (G.zseq ω) x 0 * 2 ^ j then
            rhoR p φ σ (G.wseq ω) (G.zseq ω) x r else 0) * yR p φ σ (G.wseq ω) (G.zseq ω) x r -
          (if r < T ∧ rhoR p φ σ (G.wseq ω) (G.zseq ω) x r ≤ rhoR p φ σ (G.wseq ω) (G.zseq ω) x 0 * 2 ^ j then
            rhoR p φ σ (G.wseq ω) (G.zseq ω) x r else 0) * eR p φ σ (G.wseq ω) (G.zseq ω) G.N x r) := by
  refine sum_congr rfl fun r _ => ?_
  simp only [incPeel, integral_const_mul]
  rfl

end Families

theorem measurable_incPair (hRM : RunMeasN) (k : LGConst) (n : ℕ) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ)
    {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω) (i : Euc d × ℕ × ℕ) (r : ℕ) :
    Measurable[(G.F r).prod inferInstance] (incPair (anchorPar k d n) φ σ G i r) :=
  measurable_frozen_mul_yInc hRM k n hφ σ G r i.1
    (c := fun _ => if i.2.1 ≤ r ∧ r < i.2.2 then (-1 : ℝ) else 0) measurable_const

theorem measurable_incAbs (hRM : RunMeasN) (k : LGConst) (n : ℕ) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ)
    {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω) (x : Euc d) (r : ℕ) :
    Measurable[(G.F r).prod inferInstance] (incAbs (anchorPar k d n) φ σ G x r) :=
  measurable_frozen_abs_yInc hRM k n hφ σ G r x

theorem measurable_incPeel (hRM : RunMeasN) (k : LGConst) (n : ℕ) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ)
    {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω) (i : Euc d × ℕ × ℕ) (r : ℕ) :
    Measurable[(G.F r).prod inferInstance] (incPeel (anchorPar k d n) φ σ G i r) :=
  measurable_frozen_mul_yInc hRM k n hφ σ G r i.1
    (c := fun a => peelW (anchorPar k d n) i r (ofTup a))
    (measurable_peelWeight r i.2.2 i.1 (‖(anchorPar k d n).init.S i.1‖ ^ 2 * 2 ^ i.2.1))

theorem measure_le_of_subset_union3 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {S A B C : Set Ω}
    {a b c : ENNReal} (h : S ⊆ A ∪ B ∪ C) (ha : μ A ≤ a) (hb : μ B ≤ b) (hc : μ C ≤ c) : μ S ≤ a + b + c :=
  (measure_mono h).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add ha hb)) hc))

theorem abs_peelW_le (p : LGPar d) (i : Euc d × ℕ × ℕ) (r : ℕ) (s : LGState d) :
    |peelW p i r s| ≤ ‖p.init.S i.1‖ ^ 2 * 2 ^ i.2.1 := by
  simp only [peelW]
  split_ifs with h
  · rw [abs_of_nonneg (sq_nonneg _)]
    exact h.2
  · rw [abs_zero]
    positivity

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

theorem peelM_pos (i : Euc d × ℕ × ℕ) : 0 < peelM (anchorPar k d n) i := by
  by_cases hx : i.1 = 0
  · simp [peelM, hx]
  · simp only [peelM, hx, ite_false]
    have h : (anchorPar k d n).init.S i.1 ≠ 0 := by
      rw [hb.init_S_apply]
      exact smul_ne_zero (sqrt_pos.2 hb.d_pos).ne' hx
    have : 0 < ‖(anchorPar k d n).init.S i.1‖ := norm_pos_iff.2 h
    positivity

omit hb in
theorem abs_peelW_le_peelM (i : Euc d × ℕ × ℕ) (r : ℕ) (s : LGState d) :
    |peelW (anchorPar k d n) i r s| ≤ peelM (anchorPar k d n) i := by
  refine (abs_peelW_le _ i r s).trans ?_
  by_cases hx : i.1 = 0
  · simp [peelM, hx]
  · simp [peelM, hx]

variable (φ : Euc d → ℝ) (σ : ℝ) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω)

theorem psi_incPair (i : Euc d × ℕ × ℕ) (r : ℕ) (ω : Ω) :
    ∫⁻ u, ENNReal.ofReal (exp (|incPair (anchorPar k d n) φ σ G i r (ω, u)| /
      (5 * (kap (anchorPar k d n) * (anchorPar k d n).lam * (anchorPar k d n).Dmax)))) ∂(nuN d (G.N r)) ≤ 2 := by
  have h := hb.lintegral_exp_abs_mul_yInc_le φ σ (G.N r) r (stR (anchorPar k d n) φ σ G r ω) i.1 (M := 1) one_pos
    (c := if i.2.1 ≤ r ∧ r < i.2.2 then (-1 : ℝ) else 0) (by split_ifs <;> simp)
  rw [one_mul] at h
  exact h

theorem psi_incAbs (x : Euc d) (r : ℕ) (ω : Ω) :
    ∫⁻ u, ENNReal.ofReal (exp (|incAbs (anchorPar k d n) φ σ G x r (ω, u)| /
      (5 * (kap (anchorPar k d n) * (anchorPar k d n).lam * (anchorPar k d n).Dmax)))) ∂(nuN d (G.N r)) ≤ 2 := by
  simp only [incAbs, abs_abs]
  exact hb.lintegral_exp_abs_yInc_le φ σ (G.N r) r _ x

theorem psi_incPeel (i : Euc d × ℕ × ℕ) (r : ℕ) (ω : Ω) :
    ∫⁻ u, ENNReal.ofReal (exp (|incPeel (anchorPar k d n) φ σ G i r (ω, u)| /
      (peelM (anchorPar k d n) i *
        (5 * (kap (anchorPar k d n) * (anchorPar k d n).lam * (anchorPar k d n).Dmax))))) ∂(nuN d (G.N r)) ≤ 2 := by
  have e : ∀ u : Euc d × ℝ, incPeel (anchorPar k d n) φ σ G i r (ω, u) =
      peelW (anchorPar k d n) i r (stR (anchorPar k d n) φ σ G r ω) *
        yInc (anchorPar k d n) φ σ r (stR (anchorPar k d n) φ σ G r ω) i.1 u.1 u.2 := fun _ => rfl
  simp only [e]
  exact hb.lintegral_exp_abs_mul_yInc_le φ σ (G.N r) r (stR (anchorPar k d n) φ σ G r ω) i.1 (hb.peelM_pos i)
    (abs_peelW_le_peelM i r (stR (anchorPar k d n) φ σ G r ω))

/-! ## The count -/

theorem eight_le_n_cube : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hb.two_le_n_real 3
  norm_num at h
  exact h

/-- `12 n³ ≤ c_P²`, from `c_P ≥ 2 n³` (K2). -/
theorem twelve_n_cube_le : 12 * (n : ℝ) ^ 3 ≤ (anchorPar k d n).cP ^ 2 := by
  have hK2 := hb.size.K2b
  simp only [anchorPar_n] at hK2
  have hn3 := hb.eight_le_n_cube
  have h3 : (2 * (n : ℝ) ^ 3) ^ 2 ≤ (anchorPar k d n).cP ^ 2 := pow_le_pow_left₀ (by positivity) hK2 2
  have h4 : 4 * (n : ℝ) ^ 3 * 3 ≤ 4 * (n : ℝ) ^ 3 * (n : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h5 : (2 * (n : ℝ) ^ 3) ^ 2 = 4 * (n : ℝ) ^ 3 * (n : ℝ) ^ 3 := by ring
  linarith

theorem count_pairs {N : ℝ} (hN0 : 0 ≤ N) (hN : N ≤ (3 * (anchorPar k d n).cP) ^ d) :
    N * (((n : ℝ) + 1) * (n + 1)) * exp (-(3 * d * (anchorPar k d n).LP)) ≤ 1 / n := by
  refine hb.count_le hN0 hN (by positivity) ?_
  have hn2 := hb.two_le_n_real
  have h0 := hb.twelve_n_cube_le
  have h1 : ((n : ℝ) + 1) * (n + 1) ≤ 2 * n * (2 * n) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have h2 : 3 * (((n : ℝ) + 1) * (n + 1) * n) ≤ 3 * (2 * n * (2 * n) * n) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) (by norm_num)
  have h3 : 3 * (2 * (n : ℝ) * (2 * n) * n) = 12 * (n : ℝ) ^ 3 := by ring
  linarith

theorem count_one {N : ℝ} (hN0 : 0 ≤ N) (hN : N ≤ (3 * (anchorPar k d n).cP) ^ d) :
    N * exp (-(3 * d * (anchorPar k d n).LP)) ≤ 1 / n := by
  have hn2 := hb.two_le_n_real
  have h0 := hb.twelve_n_cube_le
  have hn3 := hb.eight_le_n_cube
  have h1 : 3 * (1 * (n : ℝ)) ≤ 12 * (n : ℝ) ^ 3 := by
    have : (n : ℝ) * 1 ≤ (n : ℝ) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h' : (n : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ 3 := by ring
    nlinarith
  have h := hb.count_le (F := 1) hN0 hN zero_le_one (h1.trans h0)
  rwa [mul_one] at h

theorem count_peel {N : ℝ} (hN0 : 0 ≤ N) (hN : N ≤ (3 * (anchorPar k d n).cP) ^ d) :
    N * (2 * (((⌈(anchorPar k d n).SigInvMax⌉₊ : ℝ) + 1) * ((n : ℝ) + 1))) *
      exp (-(3 * d * (anchorPar k d n).LP)) ≤ 1 / n := by
  refine hb.count_le hN0 hN (by positivity) ?_
  have hK2 := hb.size.K2c
  simp only [anchorPar_n] at hK2
  have hn2 := hb.two_le_n_real
  have hSig := hb.one_le_SigInvMax
  have hcP := hb.cP_pos
  have hn3 := hb.eight_le_n_cube
  have hcn : 12 * (n : ℝ) ^ 3 ≤ (anchorPar k d n).cP ^ 2 := hb.twelve_n_cube_le
  have hKle : ((⌈(anchorPar k d n).SigInvMax⌉₊ : ℝ)) + 1 ≤ 3 * (anchorPar k d n).SigInvMax := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (anchorPar k d n).SigInvMax by linarith)
    linarith
  have hnc : (n : ℝ) ≤ (anchorPar k d n).cP := by
    have hcP2 := hb.two_le_cP
    by_contra h
    have h' : (anchorPar k d n).cP < n := lt_of_not_ge h
    have : (anchorPar k d n).cP ^ 2 < (n : ℝ) ^ 2 := pow_lt_pow_left₀ h' hcP.le two_ne_zero
    nlinarith
  have h1 : (n : ℝ) + 1 ≤ 2 * n := by linarith
  have h2 : ((⌈(anchorPar k d n).SigInvMax⌉₊ : ℝ) + 1) * ((n : ℝ) + 1) ≤
      (3 * (anchorPar k d n).SigInvMax) * (2 * n) :=
    mul_le_mul hKle h1 (by positivity) (by positivity)
  have hA : 3 * (2 * (((⌈(anchorPar k d n).SigInvMax⌉₊ : ℝ) + 1) * ((n : ℝ) + 1)) * n) ≤
      3 * (2 * ((3 * (anchorPar k d n).SigInvMax) * (2 * n)) * n) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2 (by norm_num)) (by positivity)) (by norm_num)
  have hB : 3 * (2 * ((3 * (anchorPar k d n).SigInvMax) * (2 * n)) * (n : ℝ)) =
      36 / 10 ^ 4 * ((10 ^ 4 * n * (anchorPar k d n).SigInvMax) * n) := by ring
  have hC : (10 ^ 4 * n * (anchorPar k d n).SigInvMax) * (n : ℝ) ≤ (anchorPar k d n).cP * (anchorPar k d n).cP :=
    mul_le_mul hK2 hnc (by positivity) hcP.le
  have hD : 36 / 10 ^ 4 * ((10 ^ 4 * n * (anchorPar k d n).SigInvMax) * (n : ℝ)) ≤
      36 / 10 ^ 4 * ((anchorPar k d n).cP * (anchorPar k d n).cP) :=
    mul_le_mul_of_nonneg_left hC (by norm_num)
  have hE : 36 / 10 ^ 4 * ((anchorPar k d n).cP * (anchorPar k d n).cP) ≤ (anchorPar k d n).cP ^ 2 := by
    have : 0 ≤ (anchorPar k d n).cP * (anchorPar k d n).cP := by positivity
    nlinarith
  linarith

/-! ## Lemma C.2 of the paper -/

/-- Off the three Bernstein events, a stable path satisfies (S2) and (S1). -/
theorem sandwich_of_good (hCF : CloudFacts) (hBB : BiasBN) {φ : Euc d → ℝ} (hφc : ConvexOn ℝ Set.univ φ)
    (hφL : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {C : Finset (Euc d)}
    (hCball : ∀ x ∈ C, ‖x‖ ≤ 1) (hCnet : ∀ u : Euc d, ‖u‖ ≤ 1 → ∃ x ∈ C, ‖u - x‖ ≤ 1 / (anchorPar k d n).cP)
    {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω) (ω : Ω)
    (hst : StabRun (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω))
    (h1 : ∀ x ∈ C, x ≠ 0 → ∀ t ≤ n, ∀ T ≤ n,
      ∑ r ∈ range n, (incPair (anchorPar k d n) φ σ G (x, t, T) r (ω, LGSettingWN.U G r ω) -
        ∫ u, incPair (anchorPar k d n) φ σ G (x, t, T) r (ω, u) ∂(nuN d (G.N r))) < (anchorPar k d n).epsB)
    (h2 : ∀ x ∈ C, x ≠ 0 →
      ∑ r ∈ range n, (incAbs (anchorPar k d n) φ σ G x r (ω, LGSettingWN.U G r ω) -
        ∫ u, incAbs (anchorPar k d n) φ σ G x r (ω, u) ∂(nuN d (G.N r))) < (anchorPar k d n).epsB)
    (h3 : ∀ x ∈ C, x ≠ 0 → ∀ j ≤ ⌈(anchorPar k d n).SigInvMax⌉₊, ∀ T ≤ n,
      |∑ r ∈ range n, (incPeel (anchorPar k d n) φ σ G (x, j, T) r (ω, LGSettingWN.U G r ω) -
        ∫ u, incPeel (anchorPar k d n) φ σ G (x, j, T) r (ω, u) ∂(nuN d (G.N r)))| <
        ‖(anchorPar k d n).init.S x‖ ^ 2 * 2 ^ j * (anchorPar k d n).epsB) :
    Sandwich (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) := by
  have hS2 : ∀ x ∈ C, x ≠ 0 → ∀ t T, t ≤ T → T ≤ n →
      rhoR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) x t ≤
        exp (anchorPar k d n).epsTwo * rhoR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) x T := by
    intro x hx hx0 t T htT hTn
    refine hb.rho_le_exp_mul hCF hBB G.hN hφc hφL hσ0 hσ1 hst hx0 (fun t' ht' T' hT' => ?_) ?_ htT hTn
    · rw [← sum_incPair_eq]
      exact h1 x hx hx0 t' ht' T' hT'
    · rw [← sum_incAbs_eq]
      exact h2 x hx hx0
  have hS1 : ∀ x ∈ C, x ≠ 0 → ∀ T ≤ n,
      |rhoR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) x T - qR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) T x| ≤
        (anchorPar k d n).epsOne * rhoR (anchorPar k d n) φ σ (G.wseq ω) (G.zseq ω) x T := by
    intro x hx hx0 T hTn
    refine hb.abs_rho_sub_qR_le hBB G.hN hφc hφL hσ0 hσ1 hst hx0 (hS2 x hx hx0) (fun j hj T' hT' => ?_) hTn
    rw [← sum_incPeel_eq]
    exact h3 x hx hx0 j hj T' hT'
  exact hb.sandwich_of_net hCF hφc hφL hst hCball hCnet hS2 hS1

/-- **Lemma C.2 of the paper**: for constants under `Blk` with `3 d L_P ≤ n`, a convex
`1`-Lipschitz loss read with noise `σ Z`, `0 ≤ σ ≤ 1`, the stable paths of the run on which (S2) or (S1) fails have
probability at most `3/n`. -/
theorem lemmaS (hCF : CloudFacts) (hBB : BiasBN) (hRM : RunMeasN) (hL : 3 * d * (anchorPar k d n).LP ≤ n)
    {φ : Euc d → ℝ} (hφc : ConvexOn ℝ Set.univ φ) (hφL : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (Ω : Type) [MeasurableSpace Ω] (G : LGSettingN d Ω) :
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
  have hB1 := bernstein_unionN I1 (LGSettingWN.measurable_U G) (LGSettingWN.indep_U G) (LGSettingWN.map_U G)
    (measurable_incPair hRM k n hφ σ G) (fun _ => hα0pos) (by rw [hα0]; exact hb.psi_incPair φ σ G) n hL0 hLn
  have hB2 := bernstein_unionN C' (LGSettingWN.measurable_U G) (LGSettingWN.indep_U G) (LGSettingWN.map_U G)
    (measurable_incAbs hRM k n hφ σ G) (fun _ => hα0pos) (by rw [hα0]; exact hb.psi_incAbs φ σ G) n hL0 hLn
  have hB3 := bernstein_union_absN I3 (LGSettingWN.measurable_U G) (LGSettingWN.indep_U G) (LGSettingWN.map_U G)
    (measurable_incPeel hRM k n hφ σ G) (fun i => mul_pos (hb.peelM_pos i) hα0pos)
    (by rw [hα0]; exact hb.psi_incPeel φ σ G) n hL0 hLn
  refine le_trans (measure_le_of_subset_union3 G.P ?_ hB1 hB2 hB3) ?_
  · intro ω hω
    obtain ⟨hst, hns⟩ := hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    refine hns (hb.sandwich_of_good hCF hBB hφc hφL hσ0 hσ1 hCball' hCnet' G ω hst ?_ ?_ ?_)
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
