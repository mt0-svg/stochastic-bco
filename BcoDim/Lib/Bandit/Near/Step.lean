/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Near.Smooth
public import BcoDim.Lib.Bandit.FixedRead
public import BcoDim.Lib.Bandit.Loss
public import BcoDim.Lib.Bandit.Extension

@[expose] public section

/-!
# One iteration of the near stage: a projected step along a two-point Gaussian estimate

The state is `(y, ȳ, k)`: the iterate, the mean of the iterates before it, their number. One iteration draws
`W ~ N(0, I_D)`, reads the physical loss `m` times at `y + σ W` and `m` times at `y - σ W` (the reads are played at
`retr`, and the machine adds `betaR (max 1 ‖x‖)`, so that each mean estimates the radial extension `ext f`), forms

`g = ((Z⁺ - Z⁻) / (2 σ)) W`,

and moves to `(retr (y - η g), (k ȳ + y)/(k + 1), k + 1)`; `retr` is the projection onto the unit ball
(`nearStep`, a `fixedRead` machine).

For `f ∈ LossB D`, `e = ext f` (convex, `5/2`-Lipschitz, Lemma 2.2 of the paper), its Gaussian smoothing
`h = smooth e σ`, a minimiser `x°` of `f` on the ball and `ε = (5/2) σ √D`:

* `nearGrad_hist`: the estimate is `((e(y + σ W) - e(y - σ W) + ξ) / (2 σ)) W`, `ξ` a weighted sum of the noise of
  mean `0` and second moment `2/m`;
* `retr_dist_sq_le`: the projection does not move away from a point of the ball;
* the potential `‖y - x°‖² + η k (h(ȳ) - h(x°) + ε)`, plus `η/(2m)` times the bill of the iteration, rises by at
  most `η² B² + 2 η ε` in expectation (`nearStep_potential`), with `B² = (5/2)² (D² + 2D) + D/(2 m σ²)`.
-/

open MeasureTheory ProbabilityTheory Metric
open scoped RealInnerProductSpace NNReal

namespace BcoDim.Lib.Bandit

variable {D : ℕ}

/-! ### The ball, the retraction, the extension -/

lemma retr_of_norm_le {x : Euc D} (hx : ‖x‖ ≤ 1) : retr x = x := by
  rw [retr, max_eq_left hx, inv_one, one_smul]

lemma retr_of_one_le {x : Euc D} (hx : 1 ≤ ‖x‖) : retr x = ‖x‖⁻¹ • x := by
  rw [retr, max_eq_right hx]

/-- The projection onto the unit ball does not move away from a point of the ball. -/
lemma retr_dist_sq_le (x : Euc D) {u : Euc D} (hu : ‖u‖ ≤ 1) : ‖retr x - u‖ ^ 2 ≤ ‖x - u‖ ^ 2 := by
  rcases le_total ‖x‖ 1 with hx | hx
  · rw [retr_of_norm_le hx]
  · rw [retr_of_one_le hx, norm_sub_sq_real, norm_sub_sq_real, norm_smul, real_inner_smul_left,
      Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
    have ht : 0 < ‖x‖ := by linarith
    have hp : ⟪x, u⟫ ≤ ‖x‖ := (real_inner_le_norm x u).trans (by nlinarith [norm_nonneg u])
    have h1 : ‖x‖⁻¹ * ‖x‖ = 1 := inv_mul_cancel₀ ht.ne'
    have key : 2 * (‖x‖⁻¹ * ⟪x, u⟫) ≥ 2 * ⟪x, u⟫ - (‖x‖ ^ 2 - 1) := by
      have h2 : ⟪x, u⟫ * (1 - ‖x‖⁻¹) ≤ ‖x‖ * (1 - ‖x‖⁻¹) :=
        mul_le_mul_of_nonneg_right hp (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hx)
      have h3 : ‖x‖ * (1 - ‖x‖⁻¹) = ‖x‖ - 1 := by rw [mul_sub, mul_one, mul_inv_cancel₀ ht.ne']
      nlinarith [sq_nonneg (‖x‖ - 1)]
    have hsq : (‖x‖⁻¹ * ‖x‖) ^ 2 = 1 := by rw [h1, one_pow]
    nlinarith [hsq]

/-- The correction a machine adds to a physical read at `x` to read the radial extension. -/
noncomputable def corr (x : Euc D) : ℝ := betaR (max 1 ‖x‖)

lemma measurable_betaR : Measurable betaR := by
  unfold betaR; fun_prop

lemma measurable_corr : Measurable (corr : Euc D → ℝ) :=
  measurable_betaR.comp (measurable_const.max measurable_norm)

lemma ext_eq_add_corr (f : Euc D → ℝ) (x : Euc D) : ext f x = physOracle f x + corr x := rfl

lemma corr_nonneg (x : Euc D) : 0 ≤ corr x := by
  unfold corr betaR
  have h : 1 ≤ max 1 ‖x‖ := le_max_left _ _
  have h0 : 0 < 2 * max 1 ‖x‖ := by linarith
  have := div_nonneg (sq_nonneg (max 1 ‖x‖ - 1)) h0.le
  linarith

section LossB

variable {f : Euc D → ℝ} (hf : f ∈ LossB D)
include hf

lemma LossB.exists_minimizer : ∃ x₀ ∈ closedBall (0 : Euc D) 1, f x₀ = minB f := by
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_closedBall (0 : Euc D) 1).exists_isMinOn
    ⟨0, mem_closedBall_self zero_le_one⟩ hf.2.continuousOn
  refine ⟨x₀, hx₀, ?_⟩
  have hl : IsLeast (f '' closedBall (0 : Euc D) 1) (f x₀) :=
    ⟨⟨x₀, hx₀, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
  exact hl.csInf_eq.symm

omit hf in
/-- The physical excess is at most the excess of the extension. -/
lemma excess_le_ext (x : Euc D) : excess f x ≤ ext f x - minB f := by
  unfold excess
  rw [ext_eq_add_corr]
  have := corr_nonneg x
  unfold physOracle
  linarith

lemma LossB.minB_le_ext (x : Euc D) : minB f ≤ ext f x := by
  have h1 := excess_le_ext (f := f) x
  have h2 := LossB.excess_nonneg hf x
  linarith

lemma LossB.ext_convex : ConvexOn ℝ Set.univ (ext f) := (radialExtFacts D f hf).2.1

lemma LossB.ext_lipschitz : LipschitzWith (5 / 2) (ext f) := (radialExtFacts D f hf).2.2.1

lemma LossB.ext_eq_of_mem {x : Euc D} (hx : x ∈ closedBall (0 : Euc D) 1) : ext f x = f x :=
  (radialExtFacts D f hf).1 x hx

end LossB

/-! ### The machine -/

/-- The parameters of the near stage: smoothing radius `σ`, step `η`, reads per point `m`. -/
structure NearPar where
  σ : ℝ
  η : ℝ
  m : ℕ

/-- The state of the near stage: the iterate, the mean of the iterates before it, their number. -/
abbrev NState (D : ℕ) := Euc D × Euc D × ℕ

namespace NearPar

variable (P : NearPar)

/-- The point read in round `t` of an iteration from the state `q.1` with the direction `q.2`. -/
noncomputable def pt (t : ℕ) (q : NState D × Euc D) : Euc D :=
  if t < P.m then q.1.1 + P.σ • q.2 else q.1.1 - P.σ • q.2

lemma measurable_pt (t : ℕ) : Measurable (P.pt (D := D) t) := by
  unfold pt
  by_cases ht : t < P.m
  · simp only [ht, ↓reduceIte]; fun_prop
  · simp only [ht, ↓reduceIte]; fun_prop

/-- The two-point estimate from the history `H` of an iteration. -/
noncomputable def grad (q : NState D × Euc D) (H : ℕ → ℝ) : Euc D :=
  (((∑ t ∈ Finset.range P.m, H t) / P.m + corr (q.1.1 + P.σ • q.2) -
    ((∑ t ∈ Finset.Ico P.m (2 * P.m), H t) / P.m + corr (q.1.1 - P.σ • q.2))) / (2 * P.σ)) • q.2

/-- The state after an iteration. -/
noncomputable def upd (q : NState D × Euc D) (H : ℕ → ℝ) : NState D :=
  (retr (q.1.1 - P.η • P.grad q H),
    ((q.1.2.2 : ℝ) / (q.1.2.2 + 1)) • q.1.2.1 + (1 / ((q.1.2.2 : ℝ) + 1)) • q.1.1, q.1.2.2 + 1)

lemma measurable_grad : Measurable fun p : (NState D × Euc D) × (ℕ → ℝ) => P.grad p.1 p.2 := by
  unfold grad
  have hs1 : Measurable fun p : (NState D × Euc D) × (ℕ → ℝ) => ∑ t ∈ Finset.range P.m, p.2 t :=
    Finset.measurable_sum _ fun t _ => (measurable_pi_apply t).comp measurable_snd
  have hs2 : Measurable fun p : (NState D × Euc D) × (ℕ → ℝ) => ∑ t ∈ Finset.Ico P.m (2 * P.m), p.2 t :=
    Finset.measurable_sum _ fun t _ => (measurable_pi_apply t).comp measurable_snd
  have hc1 : Measurable fun p : (NState D × Euc D) × (ℕ → ℝ) => corr (p.1.1.1 + P.σ • p.1.2) :=
    measurable_corr.comp (by fun_prop)
  have hc2 : Measurable fun p : (NState D × Euc D) × (ℕ → ℝ) => corr (p.1.1.1 - P.σ • p.1.2) :=
    measurable_corr.comp (by fun_prop)
  exact ((((hs1.div_const _).add hc1).sub ((hs2.div_const _).add hc2)).div_const _).smul
    (measurable_snd.comp measurable_fst)

lemma measurable_upd : Measurable fun p : (NState D × Euc D) × (ℕ → ℝ) => P.upd p.1 p.2 := by
  unfold upd
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · have hg' : Measurable fun p : (NState D × Euc D) × (ℕ → ℝ) => P.η • P.grad p.1 p.2 :=
      P.measurable_grad.const_smul P.η
    exact continuous_retr.measurable.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).sub hg')
  · have hk : Measurable fun p : (NState D × Euc D) × (ℕ → ℝ) => (p.1.1.2.2 : ℝ) :=
      measurable_from_nat.comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))
    exact ((hk.div (hk.add_const 1)).smul
      (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))).add
      ((measurable_const.div (hk.add_const 1)).smul (measurable_fst.comp (measurable_fst.comp measurable_fst)))
  · exact (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))).add_const 1

end NearPar

/-- One iteration of the near stage. -/
noncomputable def nearStep (P : NearPar) : Machine (Euc D) (NState D) (NState D) :=
  fixedRead (gaussW D) (2 * P.m) (pt := fun t => P.pt t) (fun t => P.measurable_pt t) P.measurable_upd

end BcoDim.Lib.Bandit
