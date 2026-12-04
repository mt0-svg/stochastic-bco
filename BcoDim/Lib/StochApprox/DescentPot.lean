/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.DescentMachine
public import BcoDim.Lib.StochApprox.DescentConvex
public import BcoDim.Lib.StochApprox.DescentReal
public import BcoDim.Lib.StochApprox.RecurMin

/-!
# The potentials of the descent machine

A fixed run of the descent machine (`BcoDim.Lib.Descent.descent`) on one admissible input: the oracle, the objective `F`
(convex, `β`-smooth, field `g`, lower bound `Fl`), the oracle's unbiasedness, variance `σ²` and bill `κ (F - Fl)` under
every noise law of a shift-closed class `C` (`Setting`). Round `u + 1` minimises `recurReg F λ c u` (`Φ u c`), whose
minimiser `xs u c` is the Lipschitz function of the centres of `RecurMinSpec`.

Each step of round `u + 1` lowers in mean two potentials: the excess
potential `‖x - x*‖²/τ_{k-1} + σ² ∑_{l ≥ k} τ_l + (k - 1)(Φ(s/(k-1)) - Φ*)` (`Pex`), whose value after the round is
`T e_{u+1}`, and the bill potential `κ (‖x - x*‖²/τ_{k-1} + σ² ∑_{l ≥ k} τ_l + (T - k + 1)(Φ* - Fl))` (`Pb`), with the
oracle's bill of the step. A function of the first `u + 1` centres is not changed by the later steps (`Pfz`). Every
potential is `⊤` off the states of the run (input `i`, first centre `x₀`), which keeps the steps' bounds true on every
state; such a potential is not measurable, and `BcoDim/Lib/Bandit/N3/PotC.lean` composes potentials without measurability.
-/

@[expose] public section

open MeasureTheory BcoDim.Lib.Bandit BcoDim.Lib.Bandit.Machine
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Lib.Descent

/-- `r` on the condition `p`, `⊤` off it. -/
noncomputable def gate (p : Prop) (r : ℝ≥0∞) : ℝ≥0∞ := by
  classical
  exact if p then r else ⊤

lemma gate_of_pos {p : Prop} (h : p) (r : ℝ≥0∞) : gate p r = r := by
  classical
  simp [gate, h]

lemma gate_of_neg {p : Prop} (h : ¬ p) (r : ℝ≥0∞) : gate p r = ⊤ := by
  classical
  simp [gate, h]

lemma rnd_add (T u q : ℕ) (hq : q < T) : rnd T (u * T + q) = u + 1 := by
  unfold rnd
  have hT : 0 < T := by omega
  rw [Nat.add_comm (u * T) q, Nat.add_mul_div_right _ _ hT, Nat.div_eq_of_lt hq, zero_add]

lemma stp_add (T u q : ℕ) (hq : q < T) : stp T (u * T + q) = q + 1 := by
  unfold stp
  rw [Nat.add_comm (u * T) q, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]

section Upd

variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma sum_Icc_split (f : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    ∑ l ∈ Finset.Icc a b, f l = f a + ∑ l ∈ Finset.Icc (a + 1) b, f l := by
  rw [← Finset.insert_Icc_succ_left_eq_Icc h, Finset.sum_insert (by simp)]
  rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma qpt_of_ne {T j : ℕ} (h : stp T j ≠ 1) (y : DState ι E) : qpt T j y = y.2.1 := by
  simp [qpt, h]

omit [InnerProductSpace ℝ E] in
lemma qsum_of_ne {T j : ℕ} (h : stp T j ≠ 1) (y : DState ι E) : qsum T j y = y.2.2.1 := by
  simp [qsum, h]

lemma upd_of_ne {lam β : ℝ} {T j : ℕ} (h : stp T j ≠ T) (y : DState ι E) (γ : E) :
    upd lam β T j (y, γ) = (y.1, qpt T j y - tau lam β (rnd T j) (stp T j) • (γ + regGrad lam (rnd T j) y.2.2.2
      (qpt T j y)), qsum T j y + qpt T j y, y.2.2.2) := by
  simp [upd, h]

lemma upd_of_eq {lam β : ℝ} {T j : ℕ} (h : stp T j = T) (y : DState ι E) (γ : E) :
    upd lam β T j (y, γ) = (y.1, (1 / (T : ℝ)) • (qsum T j y + qpt T j y), 0,
      Function.update y.2.2.2 (rnd T j) ((1 / (T : ℝ)) • (qsum T j y + qpt T j y))) := by
  simp [upd, h]

end Upd

variable {X ι E : Type} [MeasurableSpace X] [Inhabited X] [MeasurableSpace ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A run of the descent on one admissible input, with the hypotheses of the descent theorem on it. -/
structure Setting (X ι E : Type) [MeasurableSpace X] [Inhabited X] [MeasurableSpace ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] where
  Or : Machine X (ι × E) E
  lam : ℝ
  β : ℝ
  T : ℕ
  φ : X → ℝ
  b : X → ℝ≥0∞
  C : Set NoiseSeq
  i : ι
  F : E → ℝ
  g : E → E
  Fl : ℝ
  σ2 : ℝ
  κ : ℝ
  x0 : E
  Δ : ℝ
  hφ : Measurable φ
  hb : Measurable b
  hC : ShiftClosed C
  hlam : 0 < lam
  hβ : lam ≤ β
  hT : 1 ≤ T
  hσ : 0 ≤ σ2
  hκ : 0 ≤ κ
  hlow : ∀ x y, F x + ⟪g x, y - x⟫ ≤ F y
  hup : ∀ x y, F y ≤ F x + ⟪g x, y - x⟫ + β / 2 * ‖y - x‖ ^ 2
  hFl : ∀ x, Fl ≤ F x
  hmem : ∀ N ∈ C, ∀ z, MemLp id 2 (Or.olawN N φ (i, z))
  hmean : ∀ N ∈ C, ∀ z, ∫ γ, γ ∂(Or.olawN N φ (i, z)) = g z
  hvar : ∀ N ∈ C, ∀ z, ∫ γ, ‖γ - g z‖ ^ 2 ∂(Or.olawN N φ (i, z)) ≤ σ2
  hbill : ∀ N ∈ C, ∀ z, Or.ecostN N φ b (i, z) ≤ ENNReal.ofReal (κ * (F z - Fl))
  hx0 : F x0 - Fl ≤ Δ

namespace Setting

variable (K : Setting X ι E)

lemma hβ0 : 0 ≤ K.β := K.hlam.le.trans K.hβ

lemma exists_min (u : ℕ) : ∃ m : (ℕ → E) → E, (∀ c y, recurReg K.F K.lam c u (m c) ≤ recurReg K.F K.lam c u y) ∧
    ∀ c c', K.lam * (2 ^ (u + 1) - 1) * ‖m c - m c'‖ ≤
      ∑ k ∈ Finset.range (u + 1), K.lam * 2 ^ k * ‖c k - c' k‖ :=
  exists_lipschitz_recurReg_min E K.F K.g K.β K.lam K.hβ0 K.hlam K.hlow K.hup u

/-- The minimiser of the objective of round `u + 1`, as a function of the centres. -/
noncomputable def xs (u : ℕ) : (ℕ → E) → E := Classical.choose (K.exists_min u)

lemma xs_min (u : ℕ) (c : ℕ → E) (y : E) : recurReg K.F K.lam c u (K.xs u c) ≤ recurReg K.F K.lam c u y :=
  (Classical.choose_spec (K.exists_min u)).1 c y

lemma xs_lip (u : ℕ) (c c' : ℕ → E) : K.lam * (2 ^ (u + 1) - 1) * ‖K.xs u c - K.xs u c'‖ ≤
    ∑ k ∈ Finset.range (u + 1), K.lam * 2 ^ k * ‖c k - c' k‖ :=
  (Classical.choose_spec (K.exists_min u)).2 c c'

lemma mu_pos (u : ℕ) : 0 < mu K.lam (u + 1) := by
  unfold mu
  have : (1 : ℝ) < 2 ^ (u + 1) := one_lt_pow₀ (by norm_num) (by omega)
  exact mul_pos K.hlam (by linarith)

lemma xs_cont (u : ℕ) : Continuous (K.xs u) ∧ ∀ c c', (∀ k ≤ u, c k = c' k) → K.xs u c = K.xs u c' :=
  min_continuous E (K.xs u) u (K.lam * (2 ^ (u + 1) - 1)) (fun k => K.lam * 2 ^ k)
    (by have := K.mu_pos u; unfold mu at this; exact this) (K.xs_lip u)

lemma F_cont : Continuous K.F := continuous_of_bounds E K.F K.g K.β K.hlow K.hup

/-- The objective of round `u + 1`. -/
noncomputable def Φ (u : ℕ) (c : ℕ → E) (x : E) : ℝ := recurReg K.F K.lam c u x

/-- Its minimum. -/
noncomputable def Φs (u : ℕ) (c : ℕ → E) : ℝ := K.Φ u c (K.xs u c)

/-- The excess of round `u + 1` at its mean point `c (u + 1)`. -/
noncomputable def e (u : ℕ) (c : ℕ → E) : ℝ := K.Φ u c (c (u + 1)) - K.Φs u c

/-- The squared distance of the start `c u` of round `u + 1` to its minimiser. -/
noncomputable def D (u : ℕ) (c : ℕ → E) : ℝ := ‖c u - K.xs u c‖ ^ 2

lemma Φs_le (u : ℕ) (c : ℕ → E) (x : E) : K.Φs u c ≤ K.Φ u c x := K.xs_min u c x

lemma e_nonneg (u : ℕ) (c : ℕ → E) : 0 ≤ K.e u c := sub_nonneg.2 (K.Φs_le u c _)

lemma F_le_Φ (u : ℕ) (c : ℕ → E) (x : E) : K.F x ≤ K.Φ u c x := by
  unfold Φ recurReg
  have : 0 ≤ ∑ k ∈ Finset.range (u + 1), K.lam * 2 ^ k / 2 * ‖x - c k‖ ^ 2 :=
    Finset.sum_nonneg fun k _ => by have := K.hlam; positivity
  linarith

lemma Fl_le_Φs (u : ℕ) (c : ℕ → E) : K.Fl ≤ K.Φs u c := (K.hFl _).trans (K.F_le_Φ u c _)

/-- The objective of round `u + 1` reads only the first `u + 1` centres. -/
lemma Φ_congr {u : ℕ} {c c' : ℕ → E} (h : ∀ k ≤ u, c k = c' k) : K.Φ u c = K.Φ u c' :=
  (recurReg_continuous E K.F K.lam u K.F_cont).2 c c' h

lemma Φs_congr {u : ℕ} {c c' : ℕ → E} (h : ∀ k ≤ u, c k = c' k) : K.Φs u c = K.Φs u c' := by
  unfold Φs
  rw [K.Φ_congr h, (K.xs_cont u).2 c c' h]

lemma e_congr {u : ℕ} {c c' : ℕ → E} (h : ∀ k ≤ u + 1, c k = c' k) : K.e u c = K.e u c' := by
  have h' : ∀ k ≤ u, c k = c' k := fun k hk => h k (by omega)
  unfold e
  rw [K.Φ_congr h', K.Φs_congr h', h (u + 1) le_rfl]

lemma D_congr {u : ℕ} {c c' : ℕ → E} (h : ∀ k ≤ u, c k = c' k) : K.D u c = K.D u c' := by
  unfold D
  rw [(K.xs_cont u).2 c c' h, h u le_rfl]

/-- The states of the run: the input `i` and the first centre `x₀`. -/
def good (y : DState ι E) : Prop := y.1 = K.i ∧ y.2.2.2 0 = K.x0

/-- The state at the start of the run. -/
def y0 : DState ι E := dinit (K.i, K.x0)

lemma good_y0 : K.good K.y0 := ⟨rfl, rfl⟩

/-- The step machine `j`. -/
noncomputable def R (j : ℕ) : Machine X (DState ι E) (DState ι E) := dstep K.Or K.lam K.β K.T j

/-- The law of the state after `m` steps from the start, under `N`. -/
noncomputable def L (N : NoiseSeq) (m : ℕ) : Measure (DState ι E) :=
  (seqM K.R m).olawN N K.φ K.y0


lemma toff_ge (u : ℕ) :
    2 * (K.β + mu K.lam (u + 1)) / mu K.lam (u + 1) ≤ (toff K.lam K.β (u + 1) : ℝ) ∧
      1 ≤ toff K.lam K.β (u + 1) ∧
      mu K.lam (u + 1) * (toff K.lam K.β (u + 1) : ℝ) ≤ 2 * K.β + 3 * mu K.lam (u + 1) :=
  start_real K.β (mu K.lam (u + 1)) K.hβ0 (K.mu_pos u)

lemma tau_nonneg (u : ℕ) (k : ℝ) (hk : 0 ≤ k) : 0 ≤ tau K.lam K.β (u + 1) k := by
  unfold tau
  have := K.mu_pos u
  positivity

/-- One step of round `u + 1` at the point `x` with the centres `c`, step `k = q + 1`: the one-round bound on
the oracle's answer shifted by the regulariser's field, in the form of `StepRealSpec`. -/
lemma step_core (u q : ℕ) {N' : NoiseSeq} (hN' : N' ∈ K.C) (c : ℕ → E) (x : E) :
    Integrable (fun γ => ‖x - tau K.lam K.β (u + 1) ((q + 1 : ℕ) : ℝ) • (γ + regGrad K.lam (u + 1) c x) -
      K.xs u c‖ ^ 2) (K.Or.olawN N' K.φ (K.i, x)) ∧
    (∫ γ, ‖x - tau K.lam K.β (u + 1) ((q + 1 : ℕ) : ℝ) • (γ + regGrad K.lam (u + 1) c x) - K.xs u c‖ ^ 2
        ∂(K.Or.olawN N' K.φ (K.i, x))) * (mu K.lam (u + 1) * (((q + 1 : ℕ) : ℝ) + toff K.lam K.β (u + 1))) +
      (K.Φ u c x - K.Φs u c) ≤
    ‖x - K.xs u c‖ ^ 2 * (mu K.lam (u + 1) * (((q + 1 : ℕ) : ℝ) - 1 + toff K.lam K.β (u + 1))) +
      tau K.lam K.β (u + 1) ((q + 1 : ℕ) : ℝ) * K.σ2 := by
  have hμ := K.mu_pos u
  obtain ⟨hst1, -, -⟩ := K.toff_ge u
  set μ := mu K.lam (u + 1) with hμ_def
  set t0 := toff K.lam K.β (u + 1) with ht0_def
  set τ := tau K.lam K.β (u + 1) ((q + 1 : ℕ) : ℝ) with hτ_def
  set r := regGrad K.lam (u + 1) c x with hr_def
  set ρ := K.Or.olawN N' K.φ (K.i, x) with hρ_def
  have hτ0 : 0 ≤ τ := K.tau_nonneg u _ (Nat.cast_nonneg _)
  obtain ⟨hlo, hhi⟩ := recurReg_bounds E K.F K.g K.β K.lam c u K.hlow K.hup
  have hmem := K.hmem N' hN' x
  have hmap : Measurable fun γ : E => γ + r := measurable_id.add measurable_const
  set ρ' := ρ.map fun γ => γ + r with hρ'_def
  have hint : Integrable (fun γ : E => γ) ρ := hmem.integrable one_le_two
  have hgrad : recurGrad K.g K.lam c u x = K.g x + r := rfl
  have hmem' : MemLp id 2 ρ' :=
    (memLp_map_measure_iff aestronglyMeasurable_id hmap.aemeasurable).2 (hmem.add (memLp_const r))
  have hmean' : ∫ γ, γ ∂ρ' = recurGrad K.g K.lam c u x := by
    rw [hρ'_def, integral_map (f := fun γ : E => γ) hmap.aemeasurable aestronglyMeasurable_id,
      integral_add hint (integrable_const r), integral_const, probReal_univ, one_smul, hgrad, ← K.hmean N' hN' x]
  have hvar' : ∫ γ, ‖γ - recurGrad K.g K.lam c u x‖ ^ 2 ∂ρ' ≤ K.σ2 := by
    rw [integral_map hmap.aemeasurable (by fun_prop), hgrad]
    simp only [add_sub_add_right_eq_sub]
    exact K.hvar N' hN' x
  have hround := integral_norm_step_sub_sq_le E (K.Φ u c) (recurGrad K.g K.lam c u) μ (K.β + μ) τ K.σ2 x
    (K.xs u c) ρ' hμ (by linarith [K.hβ0]) hτ0 (fun y z => hlo y z) (fun y z => hhi y z) (K.xs_min u c) hmem'
    hmean' hvar'
  have hf : Measurable fun γ : E => ‖x - τ • γ - K.xs u c‖ ^ 2 := by fun_prop
  rw [integral_map hmap.aemeasurable hf.aestronglyMeasurable] at hround
  rw [integrable_map_measure hf.aestronglyMeasurable hmap.aemeasurable] at hround
  refine ⟨hround.1, ?_⟩
  have hP : 0 ≤ K.Φ u c x - K.Φs u c := sub_nonneg.2 (K.Φs_le u c x)
  exact step_real_le μ (K.β + μ) K.σ2 _ _ _ t0 (q + 1) hμ (by linarith [K.hβ0]) hst1 (by omega) hP hround.2


lemma tangent (u : ℕ) (c : ℕ → E) (y z : E) :
    K.Φ u c y + ⟪recurGrad K.g K.lam c u y, z - y⟫ ≤ K.Φ u c z := by
  have h := (recurReg_bounds E K.F K.g K.β K.lam c u K.hlow K.hup).1 y z
  have : 0 ≤ K.lam * (2 ^ (u + 1) - 1) / 2 * ‖z - y‖ ^ 2 := by
    have := K.mu_pos u
    unfold mu at this
    positivity
  unfold Φ
  linarith

/-- The excess potential of round `u + 1` at step `k`, point `x`, sum `s`, centres `c`, on reals:
`‖x - x*‖²/τ_{k-1} + σ² ∑_{k ≤ l ≤ T} τ_l + (k - 1)(Φ(s/(k-1)) - Φ*)`. -/
noncomputable def V (u k : ℕ) (x s : E) (c : ℕ → E) : ℝ :=
  ‖x - K.xs u c‖ ^ 2 * (mu K.lam (u + 1) * ((k : ℝ) - 1 + toff K.lam K.β (u + 1))) +
    K.σ2 * ∑ l ∈ Finset.Icc k K.T, tau K.lam K.β (u + 1) (l : ℝ) +
    ((k : ℝ) - 1) * (K.Φ u c ((1 / ((k : ℝ) - 1)) • s) - K.Φs u c)

/-- The bill potential of round `u + 1` at step `k`, point `x`, centres `c`, on reals:
`κ (‖x - x*‖²/τ_{k-1} + σ² ∑_{k ≤ l ≤ T} τ_l + (T - k + 1)(Φ* - Fl))`. -/
noncomputable def W (u k : ℕ) (x : E) (c : ℕ → E) : ℝ :=
  K.κ * (‖x - K.xs u c‖ ^ 2 * (mu K.lam (u + 1) * ((k : ℝ) - 1 + toff K.lam K.β (u + 1))) +
    K.σ2 * ∑ l ∈ Finset.Icc k K.T, tau K.lam K.β (u + 1) (l : ℝ) + ((K.T : ℝ) - k + 1) * (K.Φs u c - K.Fl))

/-- The excess potential of round `u + 1` before the step `j`, and `T e_{u+1}` after the round; `⊤` off the run. -/
noncomputable def Pex (u j : ℕ) (y : DState ι E) : ℝ≥0∞ :=
  if j < u * K.T + K.T then gate (K.good y) (ENNReal.ofReal (K.V u (stp K.T j) (qpt K.T j y) (qsum K.T j y) y.2.2.2))
  else gate (K.good y) (ENNReal.ofReal (K.T * K.e u y.2.2.2))

/-- The bill potential of round `u + 1` before the step `j`, and `0` after the round; `⊤` off the run. -/
noncomputable def Pb (u j : ℕ) (y : DState ι E) : ℝ≥0∞ :=
  if j < u * K.T + K.T then gate (K.good y) (ENNReal.ofReal (K.W u (stp K.T j) (qpt K.T j y) y.2.2.2)) else 0

/-- A function of the centres on the states of the run, `⊤` off them. -/
noncomputable def Pfz (f : (ℕ → E) → ℝ≥0∞) (y : DState ι E) : ℝ≥0∞ := gate (K.good y) (f y.2.2.2)

lemma Pex_of_lt {u j : ℕ} (h : j < u * K.T + K.T) (y : DState ι E) :
    K.Pex u j y = gate (K.good y) (ENNReal.ofReal (K.V u (stp K.T j) (qpt K.T j y) (qsum K.T j y) y.2.2.2)) := by
  simp [Pex, h]

lemma Pex_of_ge {u j : ℕ} (h : u * K.T + K.T ≤ j) (y : DState ι E) :
    K.Pex u j y = gate (K.good y) (ENNReal.ofReal (K.T * K.e u y.2.2.2)) := by
  simp [Pex, not_lt.2 h]

lemma Pb_of_lt {u j : ℕ} (h : j < u * K.T + K.T) (y : DState ι E) :
    K.Pb u j y = gate (K.good y) (ENNReal.ofReal (K.W u (stp K.T j) (qpt K.T j y) y.2.2.2)) := by
  simp [Pb, h]

lemma Pb_of_ge {u j : ℕ} (h : u * K.T + K.T ≤ j) (y : DState ι E) : K.Pb u j y = 0 := by
  simp [Pb, not_lt.2 h]


lemma ecostN_zero_bill' {α β' : Type} [MeasurableSpace α] [MeasurableSpace β'] (M : Machine X α β') (N : NoiseSeq)
    (a : α) : M.ecostN N K.φ (fun _ => 0) a = 0 := by
  simp [ecostN, cost_eq_costN, costN_zero_bill]

lemma avg (u q : ℕ) (c : ℕ → E) (s x : E) (hs : q = 0 → s = 0) :
    ((q + 1 : ℕ) : ℝ) * (K.Φ u c ((1 / ((q + 1 : ℕ) : ℝ)) • (s + x)) - K.Φs u c) ≤
      (((q + 1 : ℕ) : ℝ) - 1) * (K.Φ u c ((1 / (((q + 1 : ℕ) : ℝ) - 1)) • s) - K.Φs u c) + (K.Φ u c x - K.Φs u c) :=
  avg_step_le E (K.Φ u c) (recurGrad K.g K.lam c u) (K.tangent u c) (q + 1) s x (K.Φs u c) (by omega)
    (fun h => hs (by omega))

/-- An inner step of round `u + 1` (`q + 1 < T`) lowers the excess potential in mean. -/
lemma pex_step_inner (u q : ℕ) (hq : q + 1 < K.T) {N' : NoiseSeq} (hN' : N' ∈ K.C) (y : DState ι E)
    (hy : K.good y) :
    ∫⁻ γ, K.Pex u (u * K.T + q + 1) (upd K.lam K.β K.T (u * K.T + q) (y, γ)) ∂(K.Or.olawN N' K.φ (K.i,
      qpt K.T (u * K.T + q) y)) ≤
      ENNReal.ofReal (K.V u (q + 1) (qpt K.T (u * K.T + q) y) (qsum K.T (u * K.T + q) y) y.2.2.2) := by
  have hrnd : rnd K.T (u * K.T + q) = u + 1 := rnd_add K.T u q (by omega)
  have hstp : stp K.T (u * K.T + q) = q + 1 := stp_add K.T u q (by omega)
  have hstp1 : stp K.T (u * K.T + q + 1) = q + 2 := by
    have := stp_add K.T u (q + 1) hq
    rwa [← add_assoc] at this
  have hne : stp K.T (u * K.T + q) ≠ K.T := by omega
  have hj1 : u * K.T + q + 1 < u * K.T + K.T := by omega
  set x := qpt K.T (u * K.T + q) y with hx_def
  set s := qsum K.T (u * K.T + q) y with hs_def
  set c := y.2.2.2 with hc_def
  set τ := tau K.lam K.β (u + 1) ((q + 1 : ℕ) : ℝ) with hτ_def
  set r := regGrad K.lam (u + 1) c x with hr_def
  set μ := mu K.lam (u + 1) with hμ_def
  set t0 := toff K.lam K.β (u + 1) with ht0_def
  have hμ : 0 < μ := K.mu_pos u
  set B : ℝ := K.σ2 * ∑ l ∈ Finset.Icc (q + 2) K.T, tau K.lam K.β (u + 1) (l : ℝ) +
    ((q + 1 : ℕ) : ℝ) * (K.Φ u c ((1 / ((q + 1 : ℕ) : ℝ)) • (s + x)) - K.Φs u c) with hB_def
  set a : ℝ := μ * (((q + 1 : ℕ) : ℝ) + t0) with ha_def
  have hgood : ∀ γ, K.good (upd K.lam K.β K.T (u * K.T + q) (y, γ)) := fun γ => by
    rw [upd_of_ne hne]; exact hy
  have hint : ∀ γ, K.Pex u (u * K.T + q + 1) (upd K.lam K.β K.T (u * K.T + q) (y, γ)) =
      ENNReal.ofReal (‖x - τ • (γ + r) - K.xs u c‖ ^ 2 * a + B) := by
    intro γ
    have hn1 : stp K.T (u * K.T + q + 1) ≠ 1 := by rw [hstp1]; omega
    rw [K.Pex_of_lt hj1, gate_of_pos (hgood γ), upd_of_ne hne, hstp1, qpt_of_ne hn1, qsum_of_ne hn1, hrnd, hstp]
    have h2 : ((q + 2 : ℕ) : ℝ) - 1 = ((q + 1 : ℕ) : ℝ) := by push_cast; ring
    simp only [V, h2]
    rw [add_assoc]
  simp_rw [hint]
  obtain ⟨hA, hstep⟩ := K.step_core u q hN' c x
  have hτ0 : 0 ≤ τ := K.tau_nonneg u _ (Nat.cast_nonneg _)
  have ha0 : 0 ≤ a := by positivity
  have hB0 : 0 ≤ B := by
    have h1 : 0 ≤ ∑ l ∈ Finset.Icc (q + 2) K.T, tau K.lam K.β (u + 1) (l : ℝ) :=
      Finset.sum_nonneg fun l _ => K.tau_nonneg u _ (Nat.cast_nonneg _)
    have h2 : 0 ≤ K.Φ u c ((1 / ((q + 1 : ℕ) : ℝ)) • (s + x)) - K.Φs u c := sub_nonneg.2 (K.Φs_le u c _)
    have := K.hσ
    positivity
  have hI : Integrable (fun γ => ‖x - τ • (γ + r) - K.xs u c‖ ^ 2 * a + B) (K.Or.olawN N' K.φ (K.i, x)) :=
    (hA.mul_const a).add (integrable_const B)
  rw [← hy.1, ← ofReal_integral_eq_lintegral_ofReal (by rwa [hy.1])
    (Filter.Eventually.of_forall fun γ => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hy.1, integral_add (hA.mul_const a) (integrable_const B), integral_mul_const, integral_const, probReal_univ,
    one_smul]
  have havg := K.avg u q c s x (fun h0 => by
    subst h0
    have h1 := hstp
    simp only [add_zero, zero_add] at h1
    simp [hs_def, qsum, h1])
  have hsplit := sum_Icc_split (fun l : ℕ => tau K.lam K.β (u + 1) (l : ℝ)) (show q + 1 ≤ K.T by omega)
  unfold V
  rw [hsplit]
  have hP := K.Φs_le u c x
  nlinarith [hstep, havg, K.hσ]


lemma good_upd_of_eq {u q : ℕ} (hq : q + 1 = K.T) {y : DState ι E} (hy : K.good y) (γ : E) :
    K.good (upd K.lam K.β K.T (u * K.T + q) (y, γ)) := by
  have hstp : stp K.T (u * K.T + q) = K.T := by rw [stp_add K.T u q (by omega), hq]
  rw [upd_of_eq hstp, rnd_add K.T u q (by omega)]
  refine ⟨hy.1, ?_⟩
  simp only
  rw [Function.update_of_ne (by omega)]
  exact hy.2

lemma e_upd_of_eq {u q : ℕ} (hq : q + 1 = K.T) (y : DState ι E) (γ : E) :
    K.e u (upd K.lam K.β K.T (u * K.T + q) (y, γ)).2.2.2 =
      K.Φ u y.2.2.2 ((1 / (K.T : ℝ)) • (qsum K.T (u * K.T + q) y + qpt K.T (u * K.T + q) y)) -
        K.Φs u y.2.2.2 := by
  have hstp : stp K.T (u * K.T + q) = K.T := by rw [stp_add K.T u q (by omega), hq]
  have hrnd : rnd K.T (u * K.T + q) = u + 1 := rnd_add K.T u q (by omega)
  rw [upd_of_eq hstp, hrnd]
  simp only
  have hagree : ∀ k ≤ u, Function.update y.2.2.2 (u + 1)
      ((1 / (K.T : ℝ)) • (qsum K.T (u * K.T + q) y + qpt K.T (u * K.T + q) y)) k = y.2.2.2 k :=
    fun k hk => Function.update_of_ne (by omega) _ _
  unfold e
  rw [K.Φ_congr hagree, K.Φs_congr hagree, Function.update_self]

/-- The last step of round `u + 1` (`q + 1 = T`) takes the excess potential to `T e_{u+1}`. -/
lemma pex_step_last (u q : ℕ) (hq : q + 1 = K.T) {N' : NoiseSeq} (hN' : N' ∈ K.C) (y : DState ι E)
    (hy : K.good y) :
    ∫⁻ γ, K.Pex u (u * K.T + q + 1) (upd K.lam K.β K.T (u * K.T + q) (y, γ)) ∂(K.Or.olawN N' K.φ (K.i,
      qpt K.T (u * K.T + q) y)) ≤
      ENNReal.ofReal (K.V u (q + 1) (qpt K.T (u * K.T + q) y) (qsum K.T (u * K.T + q) y) y.2.2.2) := by
  have hstp : stp K.T (u * K.T + q) = q + 1 := stp_add K.T u q (by omega)
  have hge : u * K.T + K.T ≤ u * K.T + q + 1 := by omega
  set x := qpt K.T (u * K.T + q) y with hx_def
  set s := qsum K.T (u * K.T + q) y with hs_def
  set c := y.2.2.2 with hc_def
  have hint : ∀ γ, K.Pex u (u * K.T + q + 1) (upd K.lam K.β K.T (u * K.T + q) (y, γ)) =
      ENNReal.ofReal (K.T * (K.Φ u c ((1 / (K.T : ℝ)) • (s + x)) - K.Φs u c)) := by
    intro γ
    rw [K.Pex_of_ge hge, gate_of_pos (K.good_upd_of_eq hq hy γ), K.e_upd_of_eq hq]
  simp_rw [hint]
  rw [lintegral_const, measure_univ, mul_one]
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨hA, hstep⟩ := K.step_core u q hN' c x
  have hQ : 0 ≤ ∫ γ, ‖x - tau K.lam K.β (u + 1) ((q + 1 : ℕ) : ℝ) • (γ + regGrad K.lam (u + 1) c x) -
      K.xs u c‖ ^ 2 ∂(K.Or.olawN N' K.φ (K.i, x)) := integral_nonneg fun γ => by positivity
  have ha : 0 ≤ mu K.lam (u + 1) * (((q + 1 : ℕ) : ℝ) + toff K.lam K.β (u + 1)) := by
    have := K.mu_pos u; positivity
  have havg := K.avg u q c s x (fun h0 => by
    subst h0
    have h1 := hstp
    simp only [add_zero, zero_add] at h1
    simp [hs_def, qsum, h1])
  have hT : ((q + 1 : ℕ) : ℝ) = (K.T : ℝ) := by rw [hq]
  rw [hT] at havg
  have hsplit := sum_Icc_split (fun l : ℕ => tau K.lam K.β (u + 1) (l : ℝ)) (show q + 1 ≤ K.T by omega)
  have hrest : 0 ≤ ∑ l ∈ Finset.Icc (q + 1 + 1) K.T, tau K.lam K.β (u + 1) (l : ℝ) :=
    Finset.sum_nonneg fun l _ => K.tau_nonneg u _ (Nat.cast_nonneg _)
  unfold V
  rw [hsplit, hT]
  rw [hT] at hstep hQ ha
  have := K.hσ
  linarith [mul_nonneg hQ ha, mul_nonneg K.hσ hrest]

/-- Each step of round `u + 1` lowers the excess potential in mean, from every state (the bill is `0`). -/
theorem pex_step (u q : ℕ) (hq : q < K.T) {N' : NoiseSeq} (hN' : N' ∈ K.C) (y : DState ι E) :
    (K.R (u * K.T + q)).ecostN N' K.φ (fun _ => 0) y +
        ∫⁻ y', K.Pex u (u * K.T + q + 1) y' ∂((K.R (u * K.T + q)).olawN N' K.φ y) ≤
      K.Pex u (u * K.T + q) y := by
  refine (ecostN_add_lintegral_queryStep_le K.hφ measurable_const K.Or (measurable_query K.T (u * K.T + q))
    (measurable_upd K.lam K.β K.T (u * K.T + q)) N' y).trans ?_
  rw [K.ecostN_zero_bill', zero_add, K.Pex_of_lt (by omega)]
  by_cases hy : K.good y
  · rw [gate_of_pos hy, stp_add K.T u q hq]
    have hy1 : (y.1, qpt K.T (u * K.T + q) y) = (K.i, qpt K.T (u * K.T + q) y) := by rw [hy.1]
    show ∫⁻ γ, _ ∂(K.Or.olawN N' K.φ (y.1, qpt K.T (u * K.T + q) y)) ≤ _
    rw [hy1]
    rcases Nat.lt_or_ge (q + 1) K.T with hlt | hge
    · exact K.pex_step_inner u q hlt hN' y hy
    · exact K.pex_step_last u q (by omega) hN' y hy
  · rw [gate_of_neg hy]
    exact le_top


lemma bill_le {N' : NoiseSeq} (hN' : N' ∈ K.C) (u : ℕ) (c : ℕ → E) (x : E) :
    K.Or.ecostN N' K.φ K.b (K.i, x) ≤
      ENNReal.ofReal (K.κ * ((K.Φ u c x - K.Φs u c) + (K.Φs u c - K.Fl))) := by
  refine (K.hbill N' hN' x).trans (ENNReal.ofReal_le_ofReal ?_)
  have := K.F_le_Φ u c x
  have := K.hκ
  nlinarith

/-- An inner step of round `u + 1` (`q + 1 < T`): its bill plus the mean bill potential after it is at most the bill
potential before it. -/
lemma pb_step_inner (u q : ℕ) (hq : q + 1 < K.T) {N' : NoiseSeq} (hN' : N' ∈ K.C) (y : DState ι E)
    (hy : K.good y) :
    K.Or.ecostN N' K.φ K.b (K.i, qpt K.T (u * K.T + q) y) +
      ∫⁻ γ, K.Pb u (u * K.T + q + 1) (upd K.lam K.β K.T (u * K.T + q) (y, γ)) ∂(K.Or.olawN N' K.φ (K.i,
        qpt K.T (u * K.T + q) y)) ≤
      ENNReal.ofReal (K.W u (q + 1) (qpt K.T (u * K.T + q) y) y.2.2.2) := by
  have hrnd : rnd K.T (u * K.T + q) = u + 1 := rnd_add K.T u q (by omega)
  have hstp : stp K.T (u * K.T + q) = q + 1 := stp_add K.T u q (by omega)
  have hstp1 : stp K.T (u * K.T + q + 1) = q + 2 := by
    have := stp_add K.T u (q + 1) hq
    rwa [← add_assoc] at this
  have hne : stp K.T (u * K.T + q) ≠ K.T := by omega
  have hj1 : u * K.T + q + 1 < u * K.T + K.T := by omega
  set x := qpt K.T (u * K.T + q) y with hx_def
  set c := y.2.2.2 with hc_def
  set τ := tau K.lam K.β (u + 1) ((q + 1 : ℕ) : ℝ) with hτ_def
  set r := regGrad K.lam (u + 1) c x with hr_def
  set μ := mu K.lam (u + 1) with hμ_def
  set t0 := toff K.lam K.β (u + 1) with ht0_def
  have hμ : 0 < μ := K.mu_pos u
  set B : ℝ := K.σ2 * ∑ l ∈ Finset.Icc (q + 2) K.T, tau K.lam K.β (u + 1) (l : ℝ) +
    ((K.T : ℝ) - ((q + 2 : ℕ) : ℝ) + 1) * (K.Φs u c - K.Fl) with hB_def
  set a : ℝ := μ * (((q + 1 : ℕ) : ℝ) + t0) with ha_def
  have hgood : ∀ γ, K.good (upd K.lam K.β K.T (u * K.T + q) (y, γ)) := fun γ => by
    rw [upd_of_ne hne]; exact hy
  have hint : ∀ γ, K.Pb u (u * K.T + q + 1) (upd K.lam K.β K.T (u * K.T + q) (y, γ)) =
      ENNReal.ofReal (K.κ * (‖x - τ • (γ + r) - K.xs u c‖ ^ 2 * a + B)) := by
    intro γ
    have hn1 : stp K.T (u * K.T + q + 1) ≠ 1 := by rw [hstp1]; omega
    rw [K.Pb_of_lt hj1, gate_of_pos (hgood γ), upd_of_ne hne, hstp1, qpt_of_ne hn1, hrnd, hstp]
    have h2 : ((q + 2 : ℕ) : ℝ) - 1 = ((q + 1 : ℕ) : ℝ) := by push_cast; ring
    simp only [W, h2]
    rw [add_assoc]
  simp_rw [hint]
  obtain ⟨hA, hstep⟩ := K.step_core u q hN' c x
  have hτ0 : 0 ≤ τ := K.tau_nonneg u _ (Nat.cast_nonneg _)
  have ha0 : 0 ≤ a := by positivity
  have hB0 : 0 ≤ B := by
    have h1 : 0 ≤ ∑ l ∈ Finset.Icc (q + 2) K.T, tau K.lam K.β (u + 1) (l : ℝ) :=
      Finset.sum_nonneg fun l _ => K.tau_nonneg u _ (Nat.cast_nonneg _)
    have h2 : 0 ≤ K.Φs u c - K.Fl := sub_nonneg.2 (K.Fl_le_Φs u c)
    have h3 : 0 ≤ (K.T : ℝ) - ((q + 2 : ℕ) : ℝ) + 1 := by
      have : ((q + 2 : ℕ) : ℝ) ≤ K.T := by exact_mod_cast hq
      linarith
    have := K.hσ
    positivity
  have hκ := K.hκ
  have hI : Integrable (fun γ => K.κ * (‖x - τ • (γ + r) - K.xs u c‖ ^ 2 * a + B)) (K.Or.olawN N' K.φ (K.i, x)) :=
    ((hA.mul_const a).add (integrable_const B)).const_mul K.κ
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun γ => by positivity),
    integral_const_mul, integral_add (hA.mul_const a) (integrable_const B), integral_mul_const, integral_const,
    probReal_univ, one_smul]
  refine (add_le_add (K.bill_le hN' u c x) le_rfl).trans ?_
  have hQ : 0 ≤ ∫ γ, ‖x - τ • (γ + r) - K.xs u c‖ ^ 2 ∂(K.Or.olawN N' K.φ (K.i, x)) :=
    integral_nonneg fun γ => by positivity
  have hP := K.Φs_le u c x
  have hF := K.Fl_le_Φs u c
  rw [← ENNReal.ofReal_add (by nlinarith) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsplit := sum_Icc_split (fun l : ℕ => tau K.lam K.β (u + 1) (l : ℝ)) (show q + 1 ≤ K.T by omega)
  unfold W
  rw [hsplit]
  have hc2 : ((q + 2 : ℕ) : ℝ) = ((q + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hB_def, hc2]
  have key : (∫ γ, ‖x - τ • (γ + r) - K.xs u c‖ ^ 2 ∂(K.Or.olawN N' K.φ (K.i, x))) * a +
      (K.Φ u c x - K.Φs u c) ≤ ‖x - K.xs u c‖ ^ 2 * (μ * (((q + 1 : ℕ) : ℝ) - 1 + t0)) + τ * K.σ2 := hstep
  have hk := mul_le_mul_of_nonneg_left key hκ
  nlinarith [hk]

/-- The last step of round `u + 1` (`q + 1 = T`): its bill is at most the bill potential before it. -/
lemma pb_step_last (u q : ℕ) (hq : q + 1 = K.T) {N' : NoiseSeq} (hN' : N' ∈ K.C) (y : DState ι E) :
    K.Or.ecostN N' K.φ K.b (K.i, qpt K.T (u * K.T + q) y) +
      ∫⁻ γ, K.Pb u (u * K.T + q + 1) (upd K.lam K.β K.T (u * K.T + q) (y, γ)) ∂(K.Or.olawN N' K.φ (K.i,
        qpt K.T (u * K.T + q) y)) ≤
      ENNReal.ofReal (K.W u (q + 1) (qpt K.T (u * K.T + q) y) y.2.2.2) := by
  have hge : u * K.T + K.T ≤ u * K.T + q + 1 := by omega
  simp_rw [K.Pb_of_ge hge, lintegral_zero, add_zero]
  set x := qpt K.T (u * K.T + q) y with hx_def
  set c := y.2.2.2 with hc_def
  refine (K.bill_le hN' u c x).trans (ENNReal.ofReal_le_ofReal ?_)
  obtain ⟨hA, hstep⟩ := K.step_core u q hN' c x
  have hQ : 0 ≤ ∫ γ, ‖x - tau K.lam K.β (u + 1) ((q + 1 : ℕ) : ℝ) • (γ + regGrad K.lam (u + 1) c x) -
      K.xs u c‖ ^ 2 ∂(K.Or.olawN N' K.φ (K.i, x)) := integral_nonneg fun γ => by positivity
  have ha : 0 ≤ mu K.lam (u + 1) * (((q + 1 : ℕ) : ℝ) + toff K.lam K.β (u + 1)) := by
    have := K.mu_pos u; positivity
  have hsplit := sum_Icc_split (fun l : ℕ => tau K.lam K.β (u + 1) (l : ℝ)) (show q + 1 ≤ K.T by omega)
  have hrest : 0 ≤ ∑ l ∈ Finset.Icc (q + 1 + 1) K.T, tau K.lam K.β (u + 1) (l : ℝ) :=
    Finset.sum_nonneg fun l _ => K.tau_nonneg u _ (Nat.cast_nonneg _)
  have hT : ((q + 1 : ℕ) : ℝ) = (K.T : ℝ) := by rw [hq]
  have hκ := K.hκ
  have hσ := K.hσ
  have key : K.Φ u c x - K.Φs u c ≤ ‖x - K.xs u c‖ ^ 2 * (mu K.lam (u + 1) * (((q + 1 : ℕ) : ℝ) - 1 +
      toff K.lam K.β (u + 1))) + tau K.lam K.β (u + 1) ((q + 1 : ℕ) : ℝ) * K.σ2 := by
    nlinarith [mul_nonneg hQ ha]
  unfold W
  rw [hsplit]
  have hk := mul_le_mul_of_nonneg_left key hκ
  have hr := mul_nonneg hκ (mul_nonneg hσ hrest)
  rw [hT] at hk ⊢
  nlinarith [hk, hr]

/-- Each step of round `u + 1`: its bill plus the mean bill potential after it is at most the bill potential before it,
from every state. -/
theorem pb_step (u q : ℕ) (hq : q < K.T) {N' : NoiseSeq} (hN' : N' ∈ K.C) (y : DState ι E) :
    (K.R (u * K.T + q)).ecostN N' K.φ K.b y +
        ∫⁻ y', K.Pb u (u * K.T + q + 1) y' ∂((K.R (u * K.T + q)).olawN N' K.φ y) ≤
      K.Pb u (u * K.T + q) y := by
  refine (ecostN_add_lintegral_queryStep_le K.hφ K.hb K.Or (measurable_query K.T (u * K.T + q))
    (measurable_upd K.lam K.β K.T (u * K.T + q)) N' y).trans ?_
  rw [K.Pb_of_lt (by omega)]
  by_cases hy : K.good y
  · rw [gate_of_pos hy, stp_add K.T u q hq]
    have hy1 : (y.1, qpt K.T (u * K.T + q) y) = (K.i, qpt K.T (u * K.T + q) y) := by rw [hy.1]
    show K.Or.ecostN N' K.φ K.b (y.1, qpt K.T (u * K.T + q) y) +
      ∫⁻ γ, _ ∂(K.Or.olawN N' K.φ (y.1, qpt K.T (u * K.T + q) y)) ≤ _
    rw [hy1]
    rcases Nat.lt_or_ge (q + 1) K.T with hlt | hge
    · exact K.pb_step_inner u q hlt hN' y hy
    · exact K.pb_step_last u q (by omega) hN' y
  · rw [gate_of_neg hy]
    exact le_top


lemma upd_fst (j : ℕ) (y : DState ι E) (γ : E) : (upd K.lam K.β K.T j (y, γ)).1 = y.1 := by
  unfold upd; split_ifs <;> rfl

lemma upd_c (j : ℕ) (y : DState ι E) (γ : E) {k : ℕ} (hk : k < rnd K.T j) :
    (upd K.lam K.β K.T j (y, γ)).2.2.2 k = y.2.2.2 k := by
  unfold upd
  split_ifs
  · exact Function.update_of_ne (by omega) _ _
  · rfl

lemma rnd_pos (j : ℕ) : 0 < rnd K.T j := Nat.succ_pos _

lemma lt_rnd {t j : ℕ} (h : t * K.T ≤ j) : t < rnd K.T j := by
  unfold rnd
  have hT := K.hT
  have : t ≤ j / K.T := (Nat.le_div_iff_mul_le (by omega)).2 h
  omega

/-- A function of the first `t + 1` centres is not changed by the steps of the later rounds. -/
theorem pfz_step (f : (ℕ → E) → ℝ≥0∞) {t : ℕ} (hf : ∀ c c' : ℕ → E, (∀ k ≤ t, c k = c' k) → f c = f c') {j : ℕ}
    (hj : t * K.T ≤ j) (N' : NoiseSeq) (y : DState ι E) :
    (K.R j).ecostN N' K.φ (fun _ => 0) y + ∫⁻ y', K.Pfz f y' ∂((K.R j).olawN N' K.φ y) ≤ K.Pfz f y := by
  refine (ecostN_add_lintegral_queryStep_le K.hφ measurable_const K.Or (measurable_query K.T j)
    (measurable_upd K.lam K.β K.T j) N' y).trans ?_
  rw [K.ecostN_zero_bill', zero_add]
  by_cases hy : K.good y
  · have hlt := K.lt_rnd hj
    have hval : ∀ γ, K.Pfz f (upd K.lam K.β K.T j (y, γ)) = K.Pfz f y := by
      intro γ
      have hg : K.good (upd K.lam K.β K.T j (y, γ)) :=
        ⟨by rw [K.upd_fst]; exact hy.1, by rw [K.upd_c j y γ (K.rnd_pos j)]; exact hy.2⟩
      unfold Pfz
      rw [gate_of_pos hg, gate_of_pos hy]
      exact hf _ _ fun k hk => K.upd_c j y γ (by omega)
    simp_rw [hval]
    rw [lintegral_const, measure_univ, mul_one]
  · unfold Pfz
    rw [gate_of_neg hy]
    exact le_top


/-! ### Through a round, and through the later rounds -/

variable {N : NoiseSeq}

/-- The excess potential through round `u + 1`: the mean of `T e_{u+1}` after the round is at most the mean of the
potential at the round's start. -/
theorem pex_chain (hN : N ∈ K.C) (u : ℕ) :
    ∫⁻ y, K.Pex u (u * K.T + K.T) y ∂(K.L N (u * K.T + K.T)) ≤ ∫⁻ y, K.Pex u (u * K.T) y ∂(K.L N (u * K.T)) := by
  have h := seqM_pot_le K.hC K.hφ (measurable_const : Measurable fun _ : X => (0 : ℝ≥0∞)) K.R (Ψ := K.Pex u)
    (u * K.T) hN K.y0 K.T (fun j h1 h2 N' hN' y => by
      obtain ⟨q, rfl⟩ : ∃ q, j = u * K.T + q := ⟨j - u * K.T, by omega⟩
      exact K.pex_step u q (by omega) hN' y)
  rw [K.ecostN_zero_bill', K.ecostN_zero_bill', zero_add, zero_add] at h
  exact h

/-- The bill through round `u + 1`: at most the bill before it plus the mean bill potential at its start. -/
theorem pb_chain (hN : N ∈ K.C) (u : ℕ) :
    (seqM K.R (u * K.T + K.T)).ecostN N K.φ K.b K.y0 ≤
      (seqM K.R (u * K.T)).ecostN N K.φ K.b K.y0 + ∫⁻ y, K.Pb u (u * K.T) y ∂(K.L N (u * K.T)) := by
  have h := seqM_pot_le K.hC K.hφ K.hb K.R (Ψ := K.Pb u) (u * K.T) hN K.y0 K.T (fun j h1 h2 N' hN' y => by
      obtain ⟨q, rfl⟩ : ∃ q, j = u * K.T + q := ⟨j - u * K.T, by omega⟩
      exact K.pb_step u q (by omega) hN' y)
  simp_rw [K.Pb_of_ge (u := u) (j := u * K.T + K.T) le_rfl, lintegral_zero, add_zero] at h
  exact h

/-- A function of the first `t + 1` centres has, after the round `t`, a mean that the later steps do not raise. -/
theorem pfz_chain (hN : N ∈ K.C) (f : (ℕ → E) → ℝ≥0∞)
    {t : ℕ} (hf : ∀ c c' : ℕ → E, (∀ k ≤ t, c k = c' k) → f c = f c') {a : ℕ} (ha : t * K.T ≤ a) (n : ℕ) :
    ∫⁻ y, K.Pfz f y ∂(K.L N (a + n)) ≤ ∫⁻ y, K.Pfz f y ∂(K.L N a) := by
  have h := seqM_pot_le K.hC K.hφ (measurable_const : Measurable fun _ : X => (0 : ℝ≥0∞)) K.R
    (Ψ := fun _ => K.Pfz f) a hN K.y0 n (fun j h1 _ N' _ y => K.pfz_step f hf (by omega) N' y)
  rw [K.ecostN_zero_bill', K.ecostN_zero_bill', zero_add, zero_add] at h
  exact h

lemma stp_start (u : ℕ) : stp K.T (u * K.T) = 1 := by
  have := stp_add K.T u 0 (by have := K.hT; omega)
  simpa using this

lemma rnd_start (u : ℕ) : rnd K.T (u * K.T) = u + 1 := by
  have := rnd_add K.T u 0 (by have := K.hT; omega)
  simpa using this

lemma Pex_start (u : ℕ) (y : DState ι E) :
    K.Pex u (u * K.T) y = gate (K.good y) (ENNReal.ofReal (K.D u y.2.2.2 *
      (mu K.lam (u + 1) * toff K.lam K.β (u + 1)) + K.σ2 * ∑ l ∈ Finset.Icc 1 K.T, tau K.lam K.β (u + 1) (l : ℝ))) := by
  rw [K.Pex_of_lt (by have := K.hT; omega), K.stp_start]
  congr 2
  simp [V, D, qpt, qsum, K.stp_start, K.rnd_start]

lemma Pex_end (u : ℕ) (y : DState ι E) :
    K.Pex u (u * K.T + K.T) y = gate (K.good y) (ENNReal.ofReal (K.T * K.e u y.2.2.2)) :=
  K.Pex_of_ge le_rfl y

lemma Pb_start (u : ℕ) (y : DState ι E) :
    K.Pb u (u * K.T) y = gate (K.good y) (ENNReal.ofReal (K.κ * (K.D u y.2.2.2 *
      (mu K.lam (u + 1) * toff K.lam K.β (u + 1)) + K.σ2 * ∑ l ∈ Finset.Icc 1 K.T, tau K.lam K.β (u + 1) (l : ℝ) +
        K.T * (K.Φs u y.2.2.2 - K.Fl)))) := by
  rw [K.Pb_of_lt (by have := K.hT; omega), K.stp_start]
  congr 2
  simp [W, D, qpt, K.stp_start, K.rnd_start]

end Setting

end BcoDim.Lib.Descent
