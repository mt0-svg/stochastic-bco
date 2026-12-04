/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Spec.P1
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Tactic.Linter.Style
public import Mathlib.Topology.Separation.CompletelyRegular
public import Std.Internal.Order.Automation

@[expose] public section

/-!
# Measurability of the run

One round maps the tuple `(μ, A, S, Y_prev)` and the randomness `(w, z)` to the next tuple (`stepTup`); it is
measurable for a continuous loss: the truncation and the rank-one coefficient are `if`s on measurable sets, the rest is
continuous (`L d` carries its Borel σ-algebra and is second countable). By induction the state before round `t` is
`F t`-measurable, since `W t` and `Z t` are `F (t + 1)`-measurable.
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Anchor

variable {d : ℕ} {α : Type*} [MeasurableSpace α]

theorem measurable_rankCoef {a q r : α → ℝ} (ha : Measurable a) (hq : Measurable q) (hr : Measurable r) :
    Measurable fun x => rankCoef (a x) (q x) (r x) := by
  unfold rankCoef
  exact Measurable.ite (measurableSet_eq_fun hr measurable_const) measurable_const ((hq.sub ha).div hr)

theorem continuous_rankOne_self : Continuous fun v : Euc d => InnerProductSpace.rankOne ℝ v v := by
  rw [continuous_clm_apply]
  intro z
  simp only [InnerProductSpace.rankOne_apply]
  fun_prop

theorem measurable_sqrtFactor {c : α → ℝ} {w : α → Euc d} (hc : Measurable c) (hw : Measurable w) :
    Measurable fun x => sqrtFactor (c x) (w x) := by
  unfold sqrtFactor
  have hn : Measurable fun x => ‖w x‖ ^ 2 := hw.norm.pow_const 2
  have h1 : Measurable fun x => √(1 - c x) := (measurable_const.sub hc).sqrt
  have h2 : Measurable fun x => √(1 - c x + c x * ‖w x‖ ^ 2) := ((measurable_const.sub hc).add (hc.mul hn)).sqrt
  exact (h1.smul measurable_const).add
    ((measurable_rankCoef h1 h2 hn).smul (continuous_rankOne_self.measurable.comp hw))

theorem measurable_sqrtInvFactor {c : α → ℝ} {w : α → Euc d} (hc : Measurable c) (hw : Measurable w) :
    Measurable fun x => sqrtInvFactor (c x) (w x) := by
  unfold sqrtInvFactor
  have hn : Measurable fun x => ‖w x‖ ^ 2 := hw.norm.pow_const 2
  have h1 : Measurable fun x => 1 / √(1 - c x) := measurable_const.div (measurable_const.sub hc).sqrt
  have h2 : Measurable fun x => 1 / √(1 - c x + c x * ‖w x‖ ^ 2) :=
    measurable_const.div ((measurable_const.sub hc).add (hc.mul hn)).sqrt
  exact (h1.smul measurable_const).add
    ((measurable_rankCoef h1 h2 hn).smul (continuous_rankOne_self.measurable.comp hw))

theorem measurable_dtrunc (p : LGPar d) (t : ℕ) {yp : α → ℝ} {w : α → Euc d} {y : α → ℝ}
    (hyp : Measurable yp) (hw : Measurable w) (hy : Measurable y) :
    Measurable fun x => p.dtrunc t (yp x) (w x) (y x) := by
  unfold LGPar.dtrunc
  by_cases ht : t = 0
  · simp only [ht, ↓reduceIte]
    exact measurable_const
  · simp only [ht, ↓reduceIte]
    refine Measurable.ite ?_ (hy.sub hyp) measurable_const
    rw [Set.ofPred_and]
    exact (measurableSet_le (continuous_abs.measurable.comp (hy.sub hyp)) measurable_const).inter
      (measurableSet_le hw.norm measurable_const)

/-- One round of the run on the tuple `(μ, A, S, Y_prev)`, the exploration vector and the noise. -/
noncomputable def stepTup (p : LGPar d) (t : ℕ) (φ : Euc d → ℝ) (σ : ℝ)
    (q : (Euc d × L d × L d × ℝ) × (Euc d × ℝ)) : Euc d × L d × L d × ℝ :=
  Width.LGState.tup (p.step t ⟨q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2⟩ q.2.1 (φ (q.1.1 + q.1.2.1 q.2.1) + σ * q.2.2))

theorem measurable_stepTup (p : LGPar d) (t : ℕ) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) :
    Measurable (stepTup p t φ σ) := by
  let Y : (Euc d × L d × L d × ℝ) × (Euc d × ℝ) → ℝ := fun q => φ (q.1.1 + q.1.2.1 q.2.1) + σ * q.2.2
  let D : (Euc d × L d × L d × ℝ) × (Euc d × ℝ) → ℝ := fun q => p.dtrunc t q.1.2.2.2 q.2.1 (Y q)
  let c : (Euc d × L d × L d × ℝ) × (Euc d × ℝ) → ℝ := fun q => p.precCoef (D q)
  have e : stepTup p t φ σ = fun q => (q.1.1 - (p.eta * D q) • q.1.2.1 q.2.1,
      q.1.2.1.comp (sqrtInvFactor (c q) q.2.1), (sqrtFactor (c q) q.2.1).comp q.1.2.2.1, Y q) := rfl
  have hmu : Measurable fun q : (Euc d × L d × L d × ℝ) × (Euc d × ℝ) => q.1.1 := measurable_fst.fst
  have hA : Measurable fun q : (Euc d × L d × L d × ℝ) × (Euc d × ℝ) => q.1.2.1 := measurable_fst.snd.fst
  have hS : Measurable fun q : (Euc d × L d × L d × ℝ) × (Euc d × ℝ) => q.1.2.2.1 :=
    measurable_fst.snd.snd.fst
  have hyp : Measurable fun q : (Euc d × L d × L d × ℝ) × (Euc d × ℝ) => q.1.2.2.2 :=
    measurable_fst.snd.snd.snd
  have hw : Measurable fun q : (Euc d × L d × L d × ℝ) × (Euc d × ℝ) => q.2.1 := measurable_snd.fst
  have hz : Measurable fun q : (Euc d × L d × L d × ℝ) × (Euc d × ℝ) => q.2.2 := measurable_snd.snd
  have hAw : Measurable fun q : (Euc d × L d × L d × ℝ) × (Euc d × ℝ) => q.1.2.1 q.2.1 :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp (hA.prodMk hw)
  have hY : Measurable Y := (hφ.measurable.comp (hmu.add hAw)).add (hz.const_mul σ)
  have hD : Measurable D := measurable_dtrunc p t hyp hw hY
  have hc : Measurable c := by
    show Measurable fun q => p.theta0 * p.eta * p.lam * D q / 4
    exact (hD.const_mul _).div_const _
  have hcomp : Measurable fun r : L d × L d => r.1.comp r.2 := (continuous_fst.clm_comp continuous_snd).measurable
  rw [e]
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_ hY))
  · exact hmu.sub ((hD.const_mul p.eta).smul hAw)
  · exact hcomp.comp (hA.prodMk (measurable_sqrtInvFactor hc hw))
  · exact hcomp.comp ((measurable_sqrtFactor hc hw).prodMk hS)

theorem tup_run_succ (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) (t : ℕ) :
    Width.LGState.tup (p.run φ σ w z (t + 1)) = stepTup p t φ σ (Width.LGState.tup (p.run φ σ w z t), (w t, z t)) :=
  rfl

/-- The run of any parameters is adapted, for a continuous loss, on a setting of the noise class N3. -/
theorem measurable_runN (p : LGPar d) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) {Ω : Type*}
    [MeasurableSpace Ω] (G : LGSettingN d Ω) (t : ℕ) :
    Measurable[G.F t] (fun ω => Width.LGState.tup (p.run φ σ (G.wseq ω) (G.zseq ω) t)) := by
  induction t with
  | zero =>
    show Measurable[G.F 0] fun _ => Width.LGState.tup p.init
    exact measurable_const
  | succ t ih =>
    have hpair : Measurable[G.F (t + 1)] fun ω =>
        (Width.LGState.tup (p.run φ σ (G.wseq ω) (G.zseq ω) t), (G.W t ω, G.Z t ω)) :=
      (ih.mono (G.F.mono (Nat.le_succ t)) le_rfl).prodMk ((G.measW t).prodMk (G.measZ t))
    have e : (fun ω => Width.LGState.tup (p.run φ σ (G.wseq ω) (G.zseq ω) (t + 1))) =
        stepTup p t φ σ ∘ fun ω => (Width.LGState.tup (p.run φ σ (G.wseq ω) (G.zseq ω) t), (G.W t ω, G.Z t ω)) := by
      funext ω
      exact tup_run_succ p φ σ (G.wseq ω) (G.zseq ω) t
    rw [e]
    exact (measurable_stepTup p t hφ σ).comp hpair

/-- **RunMeas** of P1 on a setting of the noise class N3. -/
theorem runMeasN : Width.RunMeasN :=
  fun k d n _φ hφ σ _Ω _ G t => measurable_runN (anchorPar k d n) hφ σ G t

end BcoDim.Anchor
