/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Field.Calculus
public import BcoDim.Lib.Bandit.Field.Play
public import BcoDim.Lib.Bandit.N3.PotC

@[expose] public section

/-!
# Potentials through composed machines, against a random oracle

PotC.lean of N3, against a random oracle `O` (Field/Run.lean), lemma for lemma in the order of N3/PotC.lean. The bill of
a machine plus the mean of a potential at its output, through `bind`, `andThen`, a call of a machine followed by a
deterministic update (`queryStep`) and a sequence of machines run one after the other (`seqM`), against the one oracle
`O` at every round. The potentials need not be measurable: the lower integral of a function that is not measurable is
the integral of a measurable minorant (`exists_measurable_le_lintegral_eq`).

The second machine of a composite sees the same oracle at every round, so the bound it satisfies for `O` is the bound
the composite needs: N3/PotC.lean takes the supremum of the bills of the second machine over the countably many shifts
of the noise sequence, which is not needed here. The measurable bound of the second machine is its own bill plus
potential as a function of its input, which is measurable by the measurability of the run in its input.

`queryStep`, `seqM` are the noise-free definitions of N3/PotC.lean, reused as they are.
-/

open MeasureTheory
open scoped ENNReal

namespace BcoDim.Lib.Bandit

namespace Machine

variable {X : Type} [MeasurableSpace X] {O : ROracle X} {b : X → ℝ≥0∞}

/-- The bill plus the mean potential of a composite, from the input `i`, is at most the bill of the first machine plus
the mean of `Ψm`, when the second machine from `(i, y)` has bill plus mean potential at most `Ψm y`. The potentials
need not be measurable. -/
theorem ecostF_add_lintegral_bind_le {ι β γ : Type} [MeasurableSpace ι] [MeasurableSpace β] [MeasurableSpace γ]
    (hb : Measurable b) (M₁ : Machine X ι β) (M₂ : Machine X (ι × β) γ) {Ψm : β → ℝ≥0∞} {Ψ' : γ → ℝ≥0∞} (i : ι)
    (h₂ : ∀ y, M₂.ecostF O b (i, y) + ∫⁻ y', Ψ' y' ∂(M₂.olawF O (i, y)) ≤ Ψm y) :
    (bind M₁ M₂).ecostF O b i + ∫⁻ y, Ψ' y ∂((bind M₁ M₂).olawF O i) ≤
      M₁.ecostF O b i + ∫⁻ y, Ψm y ∂(M₁.olawF O i) := by
  obtain ⟨h, hm, hle, heq⟩ := exists_measurable_le_lintegral_eq ((bind M₁ M₂).olawF O i) Ψ'
  have hpay : ∀ y : β, M₂.payF O b h (i, y) = M₂.ecostF O b (i, y) + ∫⁻ y', h y' ∂(M₂.olawF O (i, y)) :=
    fun y => payF_eq hb hm _
  have hu : Measurable fun y : β => M₂.payF O b h (i, y) := by
    unfold payF
    refine Measurable.lintegral_prod_right'
      (f := fun q : β × M₂.Ω => M₂.valF O b (h ∘ M₂.out) M₂.bound (M₂.init (i, q.1) q.2)) ?_
    exact (measurable_valF hb (hm.comp M₂.measurable_out) M₂.bound).comp
      (M₂.measurable_init.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  have hbind := payF_bind_rel M₁ M₂ intRel_le hb hm i hu (fun y => le_rfl)
  rw [heq, ← payF_eq hb hm]
  refine hbind.trans ?_
  rw [payF_eq hb hu]
  refine add_le_add le_rfl (lintegral_mono fun y => ?_)
  show M₂.payF O b h (i, y) ≤ Ψm y
  rw [hpay]
  exact le_trans (add_le_add le_rfl (lintegral_mono hle)) (h₂ y)

/-- `ecostF_add_lintegral_bind_le` for a second machine that reads the output of the first only. -/
theorem ecostF_add_lintegral_andThen_le {ι β γ : Type} [MeasurableSpace ι] [MeasurableSpace β]
    [MeasurableSpace γ] (hb : Measurable b) (M₁ : Machine X ι β) (M₂ : Machine X β γ) {Ψm : β → ℝ≥0∞}
    {Ψ' : γ → ℝ≥0∞} (i : ι)
    (h₂ : ∀ y, M₂.ecostF O b y + ∫⁻ y', Ψ' y' ∂(M₂.olawF O y) ≤ Ψm y) :
    (andThen M₁ M₂).ecostF O b i + ∫⁻ y, Ψ' y ∂((andThen M₁ M₂).olawF O i) ≤
      M₁.ecostF O b i + ∫⁻ y, Ψm y ∂(M₁.olawF O i) :=
  ecostF_add_lintegral_bind_le hb M₁ (M₂.comap Prod.snd measurable_snd) i
    (fun y => by simp only [ecostF_comap, olawF_comap]; exact h₂ y)

section Query

variable [Inhabited X] {κ Y β : Type} [MeasurableSpace κ] [MeasurableSpace Y] [MeasurableSpace β]

/-- The bill plus the mean potential after a query step: the bill of the call plus the mean of the potential at the
update, over the law of the answer. -/
theorem ecostF_add_lintegral_queryStep_le (hb : Measurable b) (Or : Machine X κ β)
    {q : Y → κ} (hq : Measurable q) {u : Y × β → Y} (hu : Measurable u) {Ψ' : Y → ℝ≥0∞} (y : Y) :
    (queryStep Or hq hu).ecostF O b y + ∫⁻ y', Ψ' y' ∂((queryStep Or hq hu).olawF O y) ≤
      Or.ecostF O b (q y) + ∫⁻ a, Ψ' (u (y, a)) ∂(Or.olawF O (q y)) := by
  have h := ecostF_add_lintegral_bind_le (O := O) hb (Or.comap q hq) (pure u hu)
    (Ψm := fun a => Ψ' (u (y, a)))
    (Ψ' := Ψ') y (fun a => by
      rw [ecostF_pure, olawF_pure, zero_add]
      obtain ⟨f, hf, hfle, hfeq⟩ := exists_measurable_le_lintegral_eq (Measure.dirac (u (y, a))) Ψ'
      rw [hfeq, lintegral_dirac' _ hf]
      exact hfle _)
  simp only [ecostF_comap, olawF_comap] at h
  exact h

end Query

section Seq

variable [Inhabited X] {Y : Type} [MeasurableSpace Y]

/-- Potentials through a stretch `a, ..., a + n - 1` of the sequence: if the run `j` takes the potential `Ψ (j + 1)` in
mean, its bill included, below `Ψ j` from every state, then the bill plus mean potential after `a + n` runs is at most
the bill plus mean potential after `a` runs. -/
theorem seqM_pot_leF (hb : Measurable b) (R : ℕ → Machine X Y Y)
    {Ψ : ℕ → Y → ℝ≥0∞} (a : ℕ) (y0 : Y) :
    ∀ n, (∀ j, a ≤ j → j < a + n → ∀ y,
        (R j).ecostF O b y + ∫⁻ y', Ψ (j + 1) y' ∂((R j).olawF O y) ≤ Ψ j y) →
      (seqM R (a + n)).ecostF O b y0 + ∫⁻ y, Ψ (a + n) y ∂((seqM R (a + n)).olawF O y0) ≤
        (seqM R a).ecostF O b y0 + ∫⁻ y, Ψ a y ∂((seqM R a).olawF O y0)
  | 0, _ => le_rfl
  | n + 1, h => by
    have hstep := ecostF_add_lintegral_andThen_le hb (seqM R (a + n)) (R (a + n)) (Ψm := Ψ (a + n))
      (Ψ' := Ψ (a + n + 1)) y0 (h (a + n) (by omega) (by omega))
    exact hstep.trans (seqM_pot_leF hb R a y0 n fun j h1 h2 => h j h1 (by omega))

end Seq

end Machine

end BcoDim.Lib.Bandit
