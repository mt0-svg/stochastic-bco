/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.CSRound
public import BcoDim.Width.ULemma

@[expose] public section

/-!
# Lemma C.5 of the paper: the events `G_A` and `G_B`

The gate of a round is `e_t = 1{StabAB, ‖S_t(μ_t - x⋆)‖ ≤ D₁}` (`gateA`), the hypothesis of the ψ₁ bound of the
linear part and of (B-cond).

* `G_A`: Bernstein (`bernstein_unionN`) over the horizons `T ∈ range (n + 1)`, increments
  `1{1 ≤ t < T} e_t A_t(x⋆)` (`incA`), `ψ₁` scale `α = 6ηD_max F_max^{1/2}`, `L = log(n(n + 1)) ≤ n`:
  `P(∃ T ≤ n, N̄_A ≤ Σ_{t<n}(incA - E incA)) ≤ 1/n` (`Blk.measure_GA_compl_le`), `N̄_A = 66α(n L)^{1/2}` (`nA`).
* `G_B`: (B-cond) at each round `1 ≤ t < n` under the gate and a union over `t`:
  `P(∃ t < n, 1 ≤ t, e_t = 1, B̄₁ ≤ B_t(x⋆)) ≤ 1/n` (`Blk.measure_GB_compl_le`), `B̄₁ = 31 d η² D_max² L_P`
  (`thrB`).
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace
open BcoDim.Anchor

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Width

variable {d : ℕ}

/-! ## The gate -/

open Classical in
/-- The gate of `G_A` and `G_B`: `1{StabAB, ‖S(μ - x⋆)‖ ≤ D₁}`. -/
noncomputable def gateA (p : LGPar d) (xs : Euc d) (s : LGState d) : ℝ :=
  if p.StabAB s ∧ ‖alV s xs‖ ≤ p.D1 then 1 else 0

theorem gateA_eq_one_iff (p : LGPar d) (xs : Euc d) (s : LGState d) :
    gateA p xs s = 1 ↔ p.StabAB s ∧ ‖alV s xs‖ ≤ p.D1 := by
  unfold gateA
  split_ifs with h
  · simp [h]
  · simp [h]

theorem gateA_eq_zero_or_one (p : LGPar d) (xs : Euc d) (s : LGState d) : gateA p xs s = 0 ∨ gateA p xs s = 1 := by
  unfold gateA
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem measurableSet_gateA (p : LGPar d) (xs : Euc d) :
    MeasurableSet {a : Tup d | p.StabAB (ofTup a) ∧ ‖alV (ofTup a) xs‖ ≤ p.D1} := by
  have h1 : IsClosed {a : Tup d | ∀ x : Euc d,
      ‖ContinuousLinearMap.adjoint (ofTup a).A x‖ ^ 2 ≤ 2 * p.sig1 ^ 2 * ‖x‖ ^ 2} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
    simp only [ofTup]
    have : Continuous (fun a : Tup d => ContinuousLinearMap.adjoint a.2.1) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Euc d) (F := Euc d)).continuous.comp
        (continuous_fst.comp continuous_snd)
    exact ((this.clm_apply continuous_const).norm).pow 2
  have h2 : Continuous (fun a : Tup d => precTrace (ofTup a).S) := by
    simp only [precTrace, ofTup]; fun_prop
  have hset : {a : Tup d | p.StabAB (ofTup a) ∧ ‖alV (ofTup a) xs‖ ≤ p.D1} =
      ({a : Tup d | ∀ x : Euc d, ‖ContinuousLinearMap.adjoint (ofTup a).A x‖ ^ 2 ≤ 2 * p.sig1 ^ 2 * ‖x‖ ^ 2} ∩
        {a | precTrace (ofTup a).S ≤ p.SigInvMax}) ∩ {a | ‖alV (ofTup a) xs‖ ≤ p.D1} := by
    ext a
    simp only [LGPar.StabAB, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [hset]
  exact (h1.measurableSet.inter (measurableSet_le h2.measurable measurable_const)).inter
    (measurableSet_le (continuous_alV_tup xs).norm.measurable measurable_const)

theorem measurable_gateA_tup (p : LGPar d) (xs : Euc d) : Measurable (fun a : Tup d => gateA p xs (ofTup a)) := by
  unfold gateA
  exact Measurable.ite (measurableSet_gateA p xs) measurable_const measurable_const

/-- `A_t(x⋆)` is a measurable function of the tuple of the state and the randomness of the round. -/
theorem measurable_linA_tup (p : LGPar d) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (t : ℕ) (xs : Euc d) :
    Measurable (fun a : Tup d × (Euc d × ℝ) => linA p φ σ t (ofTup a.1) xs a.2.1 a.2.2) := by
  have hD := measurable_rdD_tup p hφ σ t
  have hal : Continuous (fun a : Tup d × (Euc d × ℝ) => alV (ofTup a.1) xs) :=
    (continuous_alV_tup xs).comp continuous_fst
  have hw : Continuous (fun a : Tup d × (Euc d × ℝ) => a.2.1) := by fun_prop
  have h : (fun a : Tup d × (Euc d × ℝ) => linA p φ σ t (ofTup a.1) xs a.2.1 a.2.2) = fun a =>
      -p.eta * rdD p φ σ t (ofTup a.1) a.2.1 a.2.2 * ⟪a.2.1, alV (ofTup a.1) xs⟫ +
        kap p / 2 * (p.lam * rdD p φ σ t (ofTup a.1) a.2.1 a.2.2) *
          (⟪a.2.1, alV (ofTup a.1) xs⟫ ^ 2 - ‖alV (ofTup a.1) xs‖ ^ 2) := by
    funext a
    exact linA_eq p φ σ t (ofTup a.1) a.2.1 a.2.2 xs
  rw [h]
  have hi : Measurable (fun a : Tup d × (Euc d × ℝ) => ⟪a.2.1, alV (ofTup a.1) xs⟫) := (hw.inner hal).measurable
  exact ((measurable_const.mul hD).mul hi).add ((measurable_const.mul (measurable_const.mul hD)).mul
    ((hi.pow_const 2).sub (hal.norm.measurable.pow_const 2)))

/-- The closed form of `B_t(v)` when `S A = I` (`quadB_eq`). -/
noncomputable def quadBc (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ) (s : LGState d) (v : Euc d) (w : Euc d)
    (z : ℝ) : ℝ :=
  p.eta ^ 2 / 2 * rdD p φ σ t s w z ^ 2 * ‖w‖ ^ 2 -
    kap p * p.eta * p.lam * rdD p φ σ t s w z ^ 2 * (‖w‖ ^ 2 - 1) * ⟪w, s.S (s.mu - v)⟫ +
    kap p * p.eta ^ 2 / 2 * p.lam * rdD p φ σ t s w z ^ 3 * (‖w‖ ^ 2 - 1) * ‖w‖ ^ 2

theorem quadB_eq_quadBc (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ) {s : LGState d}
    (hSA : ∀ x, s.S (s.A x) = x) (v w : Euc d) (z : ℝ) : quadB p φ σ t s v w z = quadBc p φ σ t s v w z :=
  quadB_eq p φ σ t w z hSA v

theorem measurable_quadBc (p : LGPar d) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (t : ℕ) (s : LGState d)
    (xs : Euc d) : Measurable (fun q : Euc d × ℝ => quadBc p φ σ t s xs q.1 q.2) := by
  have hD := measurable_rdD p hφ σ t s
  have hi : Measurable (fun q : Euc d × ℝ => ⟪q.1, s.S (s.mu - xs)⟫) :=
    (continuous_fst.inner continuous_const).measurable
  have hn : Measurable (fun q : Euc d × ℝ => ‖q.1‖) := continuous_fst.norm.measurable
  unfold quadBc
  exact (((measurable_const.mul (hD.pow_const 2)).mul (hn.pow_const 2)).sub
    ((((measurable_const.mul (hD.pow_const 2)).mul ((hn.pow_const 2).sub measurable_const)).mul hi))).add
    (((measurable_const.mul (hD.pow_const 3)).mul ((hn.pow_const 2).sub measurable_const)).mul (hn.pow_const 2))

theorem measurable_quadBc_tup (p : LGPar d) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (t : ℕ) (xs : Euc d) :
    Measurable (fun a : Tup d × (Euc d × ℝ) => quadBc p φ σ t (ofTup a.1) xs a.2.1 a.2.2) := by
  have hD := measurable_rdD_tup p hφ σ t
  have hal : Continuous (fun a : Tup d × (Euc d × ℝ) => alV (ofTup a.1) xs) :=
    (continuous_alV_tup xs).comp continuous_fst
  have hw : Continuous (fun a : Tup d × (Euc d × ℝ) => a.2.1) := by fun_prop
  have hi : Measurable (fun a : Tup d × (Euc d × ℝ) => ⟪a.2.1, (ofTup a.1).S ((ofTup a.1).mu - xs)⟫) :=
    (hw.inner hal).measurable
  have hn := hw.norm.measurable
  unfold quadBc
  exact (((measurable_const.mul (hD.pow_const 2)).mul (hn.pow_const 2)).sub
    ((((measurable_const.mul (hD.pow_const 2)).mul ((hn.pow_const 2).sub measurable_const)).mul hi))).add
    (((measurable_const.mul (hD.pow_const 3)).mul ((hn.pow_const 2).sub measurable_const)).mul (hn.pow_const 2))

/-! ## The family of `G_A` -/

/-- The `ψ₁` scale of (psi-A), `α = 6 η D_max F_max^{1/2}`. -/
noncomputable def alA (p : LGPar d) : ℝ := 6 * p.eta * p.Dmax * √p.Fmax

/-- The level of `G_A`, `N̄_A = 66 α (n log(n(n + 1)))^{1/2}`. -/
noncomputable def nA (p : LGPar d) : ℝ := 66 * alA p * √(p.n * log (p.n * (p.n + 1)))

/-- The level of `G_B` in one round, `31 d η² D_max² L_P`. -/
noncomputable def thrB (p : LGPar d) : ℝ := 31 * d * p.eta ^ 2 * p.Dmax ^ 2 * p.LP

section Family

variable (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (xs : Euc d) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω)

/-- The coefficient of round `t` in the family of horizon `T`: `1{1 ≤ t < T} e_t`. -/
noncomputable def cA (T t : ℕ) (s : LGState d) : ℝ := if 1 ≤ t ∧ t < T then gateA p xs s else 0

/-- The increments of `G_A`, indexed by the horizon `T`: `1{1 ≤ t < T} e_t A_t(x⋆)` at the state of round `t`. -/
noncomputable def incA (T t : ℕ) (pr : Ω × (Euc d × ℝ)) : ℝ :=
  cA p xs T t (stR p φ σ G t pr.1) * linA p φ σ t (stR p φ σ G t pr.1) xs pr.2.1 pr.2.2

theorem measurable_cA_tup (T t : ℕ) : Measurable (fun a : Tup d => cA p xs T t (ofTup a)) := by
  unfold cA
  split_ifs
  · exact measurable_gateA_tup p xs
  · exact measurable_const

end Family

theorem measurable_incA (hRM : RunMeasN) (k : LGConst) (n : ℕ) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ)
    (xs : Euc d) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω) (T t : ℕ) :
    Measurable[(G.F t).prod inferInstance] (incA (anchorPar k d n) φ σ xs G T t) := by
  have hst := hRM k d n φ hφ σ Ω G t
  have hΦ : Measurable (fun a : Tup d × (Euc d × ℝ) =>
      cA (anchorPar k d n) xs T t (ofTup a.1) * linA (anchorPar k d n) φ σ t (ofTup a.1) xs a.2.1 a.2.2) :=
    ((measurable_cA_tup _ xs T t).comp measurable_fst).mul (measurable_linA_tup _ hφ σ t xs)
  exact measurable_frozen_state hst hΦ

/-- The frozen mean of an increment of `G_A`: `E incA = 1{1 ≤ t < T} e_t Ā_t(x⋆)`. -/
theorem integral_incA (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (xs : Euc d) {Ω : Type} [MeasurableSpace Ω]
    (G : LGSettingN d Ω) (T t : ℕ) (ω : Ω) :
    ∫ u, incA p φ σ xs G T t (ω, u) ∂(nuN d (G.N t)) =
      cA p xs T t (stR p φ σ G t ω) * linAbar p φ σ (G.N t) t (stR p φ σ G t ω) xs := by
  simp only [incA, linAbar]
  exact integral_const_mul _ _

/-- `n(n + 1) ≤ e^n` for `n ≥ 2`. -/
theorem mul_succ_le_exp {n : ℕ} (hn : 2 ≤ n) : (n : ℝ) * (n + 1) ≤ exp n := by
  have he := Real.exp_one_gt_d9
  induction n, hn using Nat.le_induction with
  | base =>
    have h2 : exp ((2 : ℕ) : ℝ) = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    rw [h2]
    norm_num
    nlinarith
  | succ m hm ih =>
    push_cast
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have he2 : (2 : ℝ) ≤ exp 1 := by linarith
    rw [exp_add]
    calc ((m : ℝ) + 1) * (m + 1 + 1) ≤ (m * (m + 1)) * 2 := by nlinarith
      _ ≤ exp m * exp 1 := mul_le_mul ih he2 (by norm_num) (exp_pos _).le

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

theorem alA_pos : 0 < alA (anchorPar k d n) := by
  have h1 := hb.eta_pos
  have h2 := hb.Dmax_pos
  have h3 := sqrt_pos.2 hb.Fmax_pos
  unfold alA
  positivity

/-- (psi-A) for the increments of `G_A`: `E exp(|incA|/α) ≤ 2`, the gate closed or open. -/
theorem psi_incA (hPsi : PsiAN) {φ : Euc d → ℝ} (hφc : ConvexOn ℝ Set.univ φ) (hφl : LipschitzWith 1 φ) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (xs : Euc d) {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω) (T t : ℕ)
    (ω : Ω) :
    ∫⁻ u, ENNReal.ofReal (exp (|incA (anchorPar k d n) φ σ xs G T t (ω, u)| / alA (anchorPar k d n))) ∂(nuN d (G.N t)) ≤
      2 := by
  set s := stR (anchorPar k d n) φ σ G t ω with hs
  by_cases h : (1 ≤ t ∧ t < T) ∧ gateA (anchorPar k d n) xs s = 1
  · have hc : cA (anchorPar k d n) xs T t s = 1 := by
      unfold cA; rw [ite_eq_left h.1]; exact h.2
    have e : ∀ u : Euc d × ℝ, incA (anchorPar k d n) φ σ xs G T t (ω, u) =
        linA (anchorPar k d n) φ σ t s xs u.1 u.2 := by
      intro u
      simp only [incA, ← hs, hc, one_mul]
    simp only [e]
    obtain ⟨hst, hal⟩ := (gateA_eq_one_iff _ xs s).1 h.2
    exact hPsi k hb.valid d n hb.one_le_d hb.two_le_n hb.size φ hφc hφl σ hσ0 hσ1 (G.N t)
      (LGSettingWN.law_mem G t) t h.1.1 s (hb.run_SA φ σ _ _ t) hst xs hal
  · have hc : cA (anchorPar k d n) xs T t s = 0 := by
      unfold cA
      split_ifs with h1
      · rcases gateA_eq_zero_or_one (anchorPar k d n) xs s with h0 | h0
        · exact h0
        · exact absurd ⟨h1, h0⟩ h
      · rfl
    have e : ∀ u : Euc d × ℝ, incA (anchorPar k d n) φ σ xs G T t (ω, u) = 0 := by
      intro u
      simp only [incA, ← hs, hc, zero_mul]
    simp only [e, abs_zero, zero_div, exp_zero, ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one]
    norm_num

/-- **`G_A`**: `P(∃ T ≤ n, N̄_A ≤ Σ_{t<n}(incA_T - E incA_T)) ≤ 1/n`. -/
theorem measure_GA_compl_le (hRM : RunMeasN) (hPsi : PsiAN) {φ : Euc d → ℝ} (hφ : Continuous φ)
    (hφc : ConvexOn ℝ Set.univ φ) (hφl : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (xs : Euc d)
    {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω) :
    G.P {ω | ∃ T ∈ range (n + 1), nA (anchorPar k d n) ≤
        ∑ t ∈ range n, (incA (anchorPar k d n) φ σ xs G T t (ω, LGSettingWN.U G t ω) -
          ∫ u, incA (anchorPar k d n) φ σ xs G T t (ω, u) ∂(nuN d (G.N t)))} ≤ ENNReal.ofReal (1 / n) := by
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
  have h := bernstein_unionN (range (n + 1)) (LGSettingWN.measurable_U G) (LGSettingWN.indep_U G) (LGSettingWN.map_U G)
    (g := fun T t => incA (anchorPar k d n) φ σ xs G T t) (fun T t => measurable_incA hRM k n hφ σ xs G T t)
    (α := fun _ => alA (anchorPar k d n)) (fun _ => hb.alA_pos)
    (fun T t ω => hb.psi_incA hPsi hφc hφl hσ0 hσ1 xs G T t ω) n hL0 hLN
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · rfl
  · congr 1
    rw [card_range, exp_neg, exp_log (by linarith)]
    push_cast
    field_simp

/-! ## `G_B` -/

/-- (B-cond) at round `t ≥ 1` under the gate: `P(1 ≤ t, e_t = 1, B̄₁ ≤ B_t(x⋆)) ≤ n⁻²`. -/
theorem measure_B_round_le (hRM : RunMeasN) (hBC : BCondN) {φ : Euc d → ℝ} (hφ : Continuous φ)
    (hφc : ConvexOn ℝ Set.univ φ) (hφl : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (xs : Euc d)
    {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω) (t : ℕ) :
    G.P {ω | 1 ≤ t ∧ gateA (anchorPar k d n) xs (stR (anchorPar k d n) φ σ G t ω) = 1 ∧
        thrB (anchorPar k d n) ≤ quadB (anchorPar k d n) φ σ t (stR (anchorPar k d n) φ σ G t ω) xs (G.W t ω)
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
      gateA (anchorPar k d n) xs (stR (anchorPar k d n) φ σ G t pr.1) *
        (if thrB (anchorPar k d n) ≤
            quadBc (anchorPar k d n) φ σ t (stR (anchorPar k d n) φ σ G t pr.1) xs pr.2.1 pr.2.2 then 1 else 0) :=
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
    rcases gateA_eq_zero_or_one (anchorPar k d n) xs (stR (anchorPar k d n) φ σ G t x.1) with h | h <;>
      rw [h] <;> split_ifs <;> norm_num
  have hfU : Measurable[G.F (t + 1)] (fun ω => f (ω, LGSettingWN.U G t ω)) :=
    measurable_frozen_vec (F := G.F) (LGSettingWN.measurable_U G t) hfm
  have hint : Integrable (fun ω => f (ω, LGSettingWN.U G t ω)) G.P :=
    Integrable.of_bound (hfU.mono (G.F.le _) le_rfl).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hf01 (ω, LGSettingWN.U G t ω)])
  have hmean : ∀ ω, ∫ q, f (ω, q) ∂(nuN d (G.N t)) ≤ 1 / (n : ℝ) ^ 2 := by
    intro ω
    have hn0 : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
    rcases gateA_eq_zero_or_one (anchorPar k d n) xs (stR (anchorPar k d n) φ σ G t ω) with h | h
    · have e : (fun q : Euc d × ℝ => f (ω, q)) = fun _ => 0 := by
        funext q
        rw [hf]
        dsimp only
        rw [h, zero_mul]
      rw [e, integral_zero]
      exact hn0
    · obtain ⟨hstab, hal⟩ := (gateA_eq_one_iff _ xs _).1 h
      have hSA : ∀ x, (stR (anchorPar k d n) φ σ G t ω).S ((stR (anchorPar k d n) φ σ G t ω).A x) = x :=
        hb.run_SA φ σ _ _ t
      have hB := hBC k hb.valid d n hb.one_le_d hb.two_le_n hb.size φ hφc hφl σ hσ0 hσ1 (G.N t)
        (LGSettingWN.law_mem G t) t ht _ hSA hstab xs hal
      have hmeas : MeasurableSet {q : Euc d × ℝ | thrB (anchorPar k d n) ≤
          quadBc (anchorPar k d n) φ σ t (stR (anchorPar k d n) φ σ G t ω) xs q.1 q.2} :=
        measurableSet_le measurable_const (measurable_quadBc _ hφ σ t _ xs)
      have hset : {q : Euc d × ℝ | thrB (anchorPar k d n) ≤
            quadBc (anchorPar k d n) φ σ t (stR (anchorPar k d n) φ σ G t ω) xs q.1 q.2} =
          {q : Euc d × ℝ | 31 * d * (anchorPar k d n).eta ^ 2 * (anchorPar k d n).Dmax ^ 2 * (anchorPar k d n).LP ≤
            quadB (anchorPar k d n) φ σ t (stR (anchorPar k d n) φ σ G t ω) xs q.1 q.2} := by
        ext q
        simp only [Set.mem_ofPred_eq, thrB, quadB_eq_quadBc _ φ σ t hSA]
      have e : (fun q : Euc d × ℝ => f (ω, q)) = {q : Euc d × ℝ | thrB (anchorPar k d n) ≤
          quadBc (anchorPar k d n) φ σ t (stR (anchorPar k d n) φ σ G t ω) xs q.1 q.2}.indicator 1 := by
        funext q
        rw [hf]
        dsimp only
        rw [h, one_mul]
        simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
      rw [e, integral_indicator_one hmeas, hset]
      exact ENNReal.toReal_le_of_le_ofReal hn0 hB
  have hE := integral_frozen_le G t hfm (B := 1)
    (fun x => by rw [abs_le]; constructor <;> linarith [hf01 x]) hmean
  have hM := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => (hf01 (ω, LGSettingWN.U G t ω)).1) hint 1
  rw [one_mul] at hM
  have hsub : {ω | 1 ≤ t ∧ gateA (anchorPar k d n) xs (stR (anchorPar k d n) φ σ G t ω) = 1 ∧
      thrB (anchorPar k d n) ≤
        quadB (anchorPar k d n) φ σ t (stR (anchorPar k d n) φ σ G t ω) xs (G.W t ω) (G.Z t ω)} ⊆
      {ω | 1 ≤ f (ω, LGSettingWN.U G t ω)} := by
    intro ω hω
    obtain ⟨-, hg, hq⟩ := hω
    have hSA : ∀ x, (stR (anchorPar k d n) φ σ G t ω).S ((stR (anchorPar k d n) φ σ G t ω).A x) = x :=
      hb.run_SA φ σ _ _ t
    rw [quadB_eq_quadBc _ φ σ t hSA] at hq
    show 1 ≤ f (ω, LGSettingWN.U G t ω)
    rw [hf]
    dsimp only [LGSettingWN.U]
    rw [hg, one_mul, ite_eq_left hq]
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (hM.trans hE)

/-- **`G_B`**: `P(∃ t < n, 1 ≤ t, e_t = 1, B̄₁ ≤ B_t(x⋆)) ≤ 1/n`. -/
theorem measure_GB_compl_le (hRM : RunMeasN) (hBC : BCondN) {φ : Euc d → ℝ} (hφ : Continuous φ)
    (hφc : ConvexOn ℝ Set.univ φ) (hφl : LipschitzWith 1 φ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (xs : Euc d)
    {Ω : Type} [MeasurableSpace Ω] (G : LGSettingN d Ω) :
    G.P {ω | ∃ t < n, 1 ≤ t ∧ gateA (anchorPar k d n) xs (stR (anchorPar k d n) φ σ G t ω) = 1 ∧
        thrB (anchorPar k d n) ≤ quadB (anchorPar k d n) φ σ t (stR (anchorPar k d n) φ σ G t ω) xs (G.W t ω)
          (G.Z t ω)} ≤ ENNReal.ofReal (1 / n) := by
  have hn : (0 : ℝ) < n := hb.n_pos
  have hset : {ω | ∃ t < n, 1 ≤ t ∧ gateA (anchorPar k d n) xs (stR (anchorPar k d n) φ σ G t ω) = 1 ∧
        thrB (anchorPar k d n) ≤ quadB (anchorPar k d n) φ σ t (stR (anchorPar k d n) φ σ G t ω) xs (G.W t ω)
          (G.Z t ω)} =
      ⋃ t ∈ range n, {ω | 1 ≤ t ∧ gateA (anchorPar k d n) xs (stR (anchorPar k d n) φ σ G t ω) = 1 ∧
        thrB (anchorPar k d n) ≤ quadB (anchorPar k d n) φ σ t (stR (anchorPar k d n) φ σ G t ω) xs (G.W t ω)
          (G.Z t ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_range, exists_prop]
  rw [hset]
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (sum_le_sum fun t _ => hb.measure_B_round_le hRM hBC hφ hφc hφl hσ0 hσ1 xs G t).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp

end Blk

end BcoDim.Width
