/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Solve.Machine
public import BcoDim.Lib.StochApprox.SpecSgdPi
public import BcoDim.Lib.StochApprox.SgdPi
public import BcoDim.Stage.N3.Law

/-!
# The paths of the solve machine are runs of the iteration

On `ω : Fin T → Ω₀ × (ℕ → ℝ)` (a seed and a noise sequence per oracle call), run `r < m` of the vote is the
iteration `piRun` reading the coordinates `r N₀, ..., r N₀ + N₀ - 1`, and the last run reads the coordinates from
`m N₀` on. The state the machine reaches after its first `k ≤ T` calls on the prefix of `ω` holds the iterates
`z_1, ..., z_k` of these runs (`pathMap_prefix`). So the ends of the vote's runs and the levels of the last run that
the output reads are iterates of the runs.
-/

@[expose] public section

open MeasureTheory BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Bandit.Machine BcoDim.Stage BcoDim.Stage.N3

namespace BcoDim.Solve

section Defs

variable (V : SolveParams) {X ι E Ω₀ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The oracle's estimate at the point `z` of the input `i`, from the seed and the noise `p`. -/
noncomputable def orcOf (pt : ℕ → (ι × E) × Ω₀ → X) (o : (ι × E) × Ω₀ → (ℕ → ℝ) → E) (φ : X → ℝ) (i : ι) (z : E)
    (p : Ω₀ × (ℕ → ℝ)) : E :=
  o ((i, z), p.1) (fixedHist φ pt 2 ((i, z), p.1) p.2)

/-- The number of calls of run `r` among `T`: `N₀` for the runs of the vote, the rest for the last run. -/
def runLen (T r : ℕ) : ℕ := if r < V.msv then V.N0 else T - V.msv * V.N0

/-- The iterate `t` of run `r` (run `msv` is the last run). -/
noncomputable def runX (pt : ℕ → (ι × E) × Ω₀ → X) (o : (ι × E) × Ω₀ → (ℕ → ℝ) → E) (φ : X → ℝ) (G : E → E)
    (a : ι → E) (i : ι) {T : ℕ} (ω : Fin T → Ω₀ × (ℕ → ℝ)) (r t : ℕ) : E :=
  piRun (orcOf pt o φ i) G (a i) V.ts (r * V.N0) (runLen V T r) ω t

/-- The iterate written by call `j - 1`, `0` at `j = 0`. -/
noncomputable def zAt (pt : ℕ → (ι × E) × Ω₀ → X) (o : (ι × E) × Ω₀ → (ℕ → ℝ) → E) (φ : X → ℝ) (G : E → E)
    (a : ι → E) (i : ι) {T : ℕ} (ω : Fin T → Ω₀ × (ℕ → ℝ)) (j : ℕ) : E :=
  if j = 0 then 0
  else if j - 1 < V.msv * V.N0 then runX V pt o φ G a i ω ((j - 1) / V.N0) ((j - 1) % V.N0 + 2)
  else runX V pt o φ G a i ω V.msv (j - 1 - V.msv * V.N0 + 2)

end Defs

section Couple

variable (V : SolveParams) {X ι E : Type} [MeasurableSpace X] [MeasurableSpace ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω₀ : Type} [MeasurableSpace Ω₀] {pt : ℕ → (ι × E) × Ω₀ → X} {o : (ι × E) × Ω₀ → (ℕ → ℝ) → E}
  {a : ι → E} (φ : X → ℝ) (G : E → E)

omit [MeasurableSpace X] [MeasurableSpace ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace Ω₀] in
private lemma pred_divmod (N k : ℕ) (h : 1 ≤ k % N) : (k - 1) / N = k / N ∧ (k - 1) % N = k % N - 1 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp only [Nat.div_zero, Nat.mod_zero, and_self]
  · have h1 := Nat.div_add_mod k N
    have h2 := Nat.mod_lt k hN
    exact (Nat.div_mod_unique hN).2 ⟨by omega, by omega⟩

omit [MeasurableSpace X] [MeasurableSpace ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace Ω₀] in
/-- The point of call `k`: the iterate `t = runIdx k` of its run. -/
theorem query_eq_runX (i : ι) {T : ℕ} (ω : Fin T → Ω₀ × (ℕ → ℝ)) (k : ℕ) :
    query V ((i, k, fun j => if j ≤ k then zAt V pt o φ G a i ω j else 0) : SState ι E) =
      if k < V.msv * V.N0 then runX V pt o φ G a i ω (k / V.N0) (k % V.N0 + 1)
      else runX V pt o φ G a i ω V.msv (k - V.msv * V.N0 + 1) := by
  unfold query runIdx
  simp only [le_refl, ↓reduceIte]
  by_cases hk : k < V.msv * V.N0
  · simp only [hk, ↓reduceIte]
    by_cases hu : k % V.N0 = 0
    · simp only [hu, zero_add, ↓reduceIte, runX, piRun_one]
    · have hu1 : 1 ≤ k % V.N0 := Nat.one_le_iff_ne_zero.2 hu
      have hk0 : k ≠ 0 := by
        intro h0
        rw [h0, Nat.zero_mod] at hu
        exact hu rfl
      have hpd := pred_divmod V.N0 k hu1
      have hk1 : k - 1 < V.msv * V.N0 := by omega
      simp only [show k % V.N0 + 1 ≠ 1 by omega, ↓reduceIte, zAt, hk0, hk1, hpd.1, hpd.2]
      congr 1
      omega
  · simp only [hk, ↓reduceIte]
    by_cases hu : k - V.msv * V.N0 = 0
    · simp only [hu, zero_add, ↓reduceIte, runX, piRun_one]
    · have hk0 : k ≠ 0 := by omega
      have hk1 : ¬ k - 1 < V.msv * V.N0 := by omega
      simp only [show k - V.msv * V.N0 + 1 ≠ 1 by omega, ↓reduceIte, zAt, hk0, hk1]
      congr 1
      omega

omit [MeasurableSpace X] [MeasurableSpace ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace Ω₀] in
/-- The iterate written by call `k < T` is the step of its run from the point of the call with the estimate read
from the coordinate `k`. -/
theorem zAt_succ (i : ι) {T : ℕ} (ω : Fin T → Ω₀ × (ℕ → ℝ)) (k : ℕ) (hk : k < T) :
    zAt V pt o φ G a i ω (k + 1) =
      sgdStep V (runIdx V k) (a i) (query V ((i, k, fun j => if j ≤ k then zAt V pt o φ G a i ω j else 0) :
        SState ι E))
        (orcOf pt o φ i (query V ((i, k, fun j => if j ≤ k then zAt V pt o φ G a i ω j else 0) : SState ι E))
          (ω ⟨k, hk⟩)) := by
  rw [query_eq_runX]
  unfold runIdx
  by_cases hm : k < V.msv * V.N0
  · have hN : 0 < V.N0 := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at hm; omega
    have hr : k / V.N0 < V.msv := (Nat.div_lt_iff_lt_mul hN).2 hm
    have hmod := Nat.mod_lt k hN
    have hdm := Nat.div_add_mod' k V.N0
    simp only [hm, ↓reduceIte, zAt, Nat.add_one_ne_zero, Nat.add_sub_cancel]
    rw [show k % V.N0 + 2 = (k % V.N0 + 1) + 1 by omega, runX, piRun_succ (by omega)]
    have hc : 1 ≤ k % V.N0 + 1 ∧ k % V.N0 + 1 ≤ runLen V T (k / V.N0) ∧
        k / V.N0 * V.N0 + (k % V.N0 + 1) - 1 < T := by
      refine ⟨by omega, ?_, by omega⟩
      simp only [runLen, hr, ↓reduceIte]
      omega
    rw [piGrad_of_cond hc]
    have hω : ω ⟨k / V.N0 * V.N0 + (k % V.N0 + 1) - 1, hc.2.2⟩ = ω ⟨k, hk⟩ :=
      congrArg ω (Fin.ext (by dsimp only; omega))
    rw [hω]
    rfl
  · simp only [hm, ↓reduceIte, zAt, Nat.add_one_ne_zero, Nat.add_sub_cancel]
    rw [show k - V.msv * V.N0 + 2 = (k - V.msv * V.N0 + 1) + 1 by omega, runX, piRun_succ (by omega)]
    have hc : 1 ≤ k - V.msv * V.N0 + 1 ∧ k - V.msv * V.N0 + 1 ≤ runLen V T V.msv ∧
        V.msv * V.N0 + (k - V.msv * V.N0 + 1) - 1 < T := by
      refine ⟨by omega, ?_, by omega⟩
      simp only [runLen, lt_irrefl, ↓reduceIte]
      omega
    rw [piGrad_of_cond hc]
    have hω : ω ⟨V.msv * V.N0 + (k - V.msv * V.N0 + 1) - 1, hc.2.2⟩ = ω ⟨k, hk⟩ :=
      congrArg ω (Fin.ext (by dsimp only; omega))
    rw [hω]
    rfl

omit [MeasurableSpace X] [MeasurableSpace ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace Ω₀] in
/-- After `k ≤ T` calls on the prefix of `ω`, the state holds the input, `k`, and the iterates `z_1, ..., z_k`. -/
theorem pathMap_prefix (i : ι) {T : ℕ} (ω : Fin T → Ω₀ × (ℕ → ℝ)) :
    ∀ (k : ℕ) (hk : k ≤ T), pathMap (fixedStep 2 (stepPt V pt) (stepOut V a o) φ) k (initS i)
      (fun j : Fin k => ω (Fin.castLE hk j)) =
        ((i, k, fun j => if j ≤ k then zAt V pt o φ G a i ω j else 0) : SState ι E)
  | 0, _ => by
    simp only [pathMap, initS, Nat.le_zero]
    refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte, zAt, Pi.zero_apply]
    · simp only [hj, ↓reduceIte, Pi.zero_apply]
  | k + 1, hk => by
    have ih := pathMap_prefix i ω k (by omega)
    have e1 : (Fin.init fun j : Fin (k + 1) => ω (Fin.castLE hk j)) =
        fun j : Fin k => ω (Fin.castLE (by omega) j) := rfl
    have e2 : ω (Fin.castLE hk (Fin.last k)) = ω ⟨k, by omega⟩ := rfl
    show fixedStep 2 (stepPt V pt) (stepOut V a o) φ
        (pathMap (fixedStep 2 (stepPt V pt) (stepOut V a o) φ) k (initS i)
          (Fin.init fun j : Fin (k + 1) => ω (Fin.castLE hk j))) (ω (Fin.castLE hk (Fin.last k))) = _
    rw [e1, ih, e2]
    show update V a ((i, k, fun j => if j ≤ k then zAt V pt o φ G a i ω j else 0) : SState ι E)
      (orcOf pt o φ i (query V ((i, k, fun j => if j ≤ k then zAt V pt o φ G a i ω j else 0) : SState ι E))
        (ω ⟨k, by omega⟩)) = _
    unfold update
    refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
    by_cases hj : j = k + 1
    · subst hj
      simp only [Function.update_self, le_refl, ↓reduceIte]
      exact (zAt_succ V φ G i ω k (by omega)).symm
    · simp only [Function.update_of_ne hj]
      by_cases hjk : j ≤ k
      · simp only [hjk, ↓reduceIte, show j ≤ k + 1 by omega]
      · simp only [hjk, ↓reduceIte, show ¬ j ≤ k + 1 by omega]

end Couple

end BcoDim.Solve
