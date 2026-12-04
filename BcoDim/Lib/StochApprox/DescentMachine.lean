/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.N3.PotC

/-!
# The descent machine of the descent theorem

The descent as a machine on the state `(i, x, s, c)`: the input `i`, the
iterate `x`, the sum `s` of the points queried in the current round, and the centres `c : ℕ → E` (`c 0 = x₀`, `c t`
the mean point of round `t`, never overwritten afterwards). The global step `j` (from `0`) is the step `k = j % T + 1`
of the round `t = j / T + 1`. It queries the oracle at `qpt j`, the centre `c (t - 1)` at `k = 1` and the iterate
after, and moves to `x - τ_{t,k} (γ + ∑_{l < t} λ 2^l (x - c l))`, `τ_{t,k} = 1/(μ_t (k + t₀_t))`,
`μ_t = λ (2^t - 1)`, `t₀_t = ⌈2 (β + μ_t)/μ_t⌉`; at `k = T` it ends the round: the mean of the `T` queried points
becomes `c t` and the iterate. The descent runs `(S + 1) T` steps from `(i, x₀, 0, x₀)` and outputs `c (S + 1)`.
Every step is static in `j`, so every step machine is defined on every state.
-/

@[expose] public section

open MeasureTheory BcoDim.Lib.Bandit BcoDim.Lib.Bandit.Machine
open scoped ENNReal

namespace BcoDim.Lib.Descent

/-- The state of the descent: the input, the iterate, the sum of the round's queried points, the centres. -/
abbrev DState (ι E : Type) : Type := ι × E × E × (ℕ → E)

/-- The round of the global step `j`, from `1`. -/
def rnd (T j : ℕ) : ℕ := j / T + 1

/-- The step of the global step `j` within its round, from `1` to `T`. -/
def stp (T j : ℕ) : ℕ := j % T + 1

/-- The strong convexity of the objective of round `t`, `μ_t = λ (2^t - 1)`. -/
noncomputable def mu (lam : ℝ) (t : ℕ) : ℝ := lam * (2 ^ t - 1)

/-- The offset of the steps of round `t`, `t₀ = ⌈2 (β + μ_t)/μ_t⌉`. -/
noncomputable def toff (lam β : ℝ) (t : ℕ) : ℕ := ⌈2 * (β + mu lam t) / mu lam t⌉₊

/-- The step `τ_{t,k} = 1/(μ_t (k + t₀))` of round `t`. -/
noncomputable def tau (lam β : ℝ) (t : ℕ) (k : ℝ) : ℝ := 1 / (mu lam t * (k + toff lam β t))

variable {ι E : Type}

/-- The point queried at step `j`: the last centre at the first step of a round, the iterate after. -/
noncomputable def qpt (T j : ℕ) (y : DState ι E) : E := if stp T j = 1 then y.2.2.2 (rnd T j - 1) else y.2.1

/-- The sum of the round's queried points before step `j`: `0` at the first step of a round. -/
noncomputable def qsum [Zero E] (T j : ℕ) (y : DState ι E) : E := if stp T j = 1 then 0 else y.2.2.1

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The regulariser's field of round `t` at `x`: `∑_{l < t} λ 2^l (x - c l)`. -/
noncomputable def regGrad (lam : ℝ) (t : ℕ) (c : ℕ → E) (x : E) : E :=
  ∑ l ∈ Finset.range t, (lam * 2 ^ l) • (x - c l)

/-- The update of step `j` from the state `y` and the oracle's answer `γ`. -/
noncomputable def upd (lam β : ℝ) (T j : ℕ) (p : DState ι E × E) : DState ι E :=
  if stp T j = T then
    (p.1.1, (1 / (T : ℝ)) • (qsum T j p.1 + qpt T j p.1), 0,
      Function.update p.1.2.2.2 (rnd T j) ((1 / (T : ℝ)) • (qsum T j p.1 + qpt T j p.1)))
  else
    (p.1.1, qpt T j p.1 - tau lam β (rnd T j) (stp T j) • (p.2 + regGrad lam (rnd T j) p.1.2.2.2 (qpt T j p.1)),
      qsum T j p.1 + qpt T j p.1, p.1.2.2.2)

/-- The state at the start, from the input `(i, x₀)`. -/
def dinit (p : ι × E) : DState ι E := (p.1, p.2, 0, fun _ => p.2)

variable [MeasurableSpace ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma measurable_qpt (T j : ℕ) : Measurable (qpt (ι := ι) (E := E) T j) := by
  unfold qpt
  split_ifs
  · exact (measurable_pi_apply _).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  · exact measurable_fst.comp measurable_snd

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma measurable_qsum (T j : ℕ) : Measurable (qsum (ι := ι) (E := E) T j) := by
  unfold qsum
  split_ifs
  · exact measurable_const
  · exact measurable_fst.comp (measurable_snd.comp measurable_snd)

lemma measurable_regGrad (lam : ℝ) (t : ℕ) :
    Measurable fun p : (ℕ → E) × E => regGrad lam t p.1 p.2 := by
  unfold regGrad
  exact Finset.measurable_sum _ fun l _ =>
    (measurable_snd.sub ((measurable_pi_apply l).comp measurable_fst)).const_smul _

lemma measurable_upd (lam β : ℝ) (T j : ℕ) : Measurable (upd (ι := ι) (E := E) lam β T j) := by
  have hc : Measurable fun p : DState ι E × E => p.1.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hq : Measurable fun p : DState ι E × E => qpt T j p.1 := (measurable_qpt T j).comp measurable_fst
  have hs : Measurable fun p : DState ι E × E => qsum T j p.1 := (measurable_qsum T j).comp measurable_fst
  have hi : Measurable fun p : DState ι E × E => p.1.1 := measurable_fst.comp measurable_fst
  unfold upd
  split_ifs
  · have hm : Measurable fun p : DState ι E × E => (1 / (T : ℝ)) • (qsum T j p.1 + qpt T j p.1) :=
      (hs.add hq).const_smul _
    exact hi.prodMk (hm.prodMk (measurable_const.prodMk (measurable_update'.comp (hc.prodMk hm))))
  · exact hi.prodMk ((hq.sub ((measurable_snd.add ((measurable_regGrad lam (rnd T j)).comp
      (hc.prodMk hq))).const_smul _)).prodMk ((hs.add hq).prodMk hc))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma measurable_dinit : Measurable (dinit (ι := ι) (E := E)) :=
  measurable_fst.prodMk (measurable_snd.prodMk (measurable_const.prodMk (Measurable.of_eval fun _ => measurable_snd)))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma measurable_query (T j : ℕ) : Measurable fun y : DState ι E => (y.1, qpt T j y) :=
  measurable_fst.prodMk (measurable_qpt T j)

variable {X : Type} [MeasurableSpace X] [Inhabited X]

/-- Step `j` of the descent: one call of the oracle at `(i, qpt j)`, then the update. -/
noncomputable def dstep (Or : Machine X (ι × E) E) (lam β : ℝ) (T j : ℕ) : Machine X (DState ι E) (DState ι E) :=
  queryStep Or (measurable_query T j) (measurable_upd lam β T j)

/-- The descent machine: `(S + 1) T` steps from `(i, x₀, 0, x₀)`, output `c (S + 1)`. -/
noncomputable def descent (Or : Machine X (ι × E) E) (lam β : ℝ) (S T : ℕ) : Machine X (ι × E) E :=
  andThen (pure (X := X) dinit measurable_dinit)
    (andThen (seqM (dstep Or lam β T) ((S + 1) * T))
      (pure (X := X) (fun y : DState ι E => y.2.2.2 (S + 1))
        ((measurable_pi_apply (S + 1)).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))

lemma descent_bound (Or : Machine X (ι × E) E) (lam β : ℝ) (S T : ℕ) :
    (descent Or lam β S T).bound = (S + 1) * T * Or.bound := by
  have h : (seqM (dstep Or lam β T) ((S + 1) * T)).bound = (S + 1) * T * Or.bound := by
    rw [seqM_bound]
    simp [dstep, queryStep_bound]
  change 0 + ((seqM (dstep Or lam β T) ((S + 1) * T)).bound + 0) = _
  rw [h]
  ring

end BcoDim.Lib.Descent
