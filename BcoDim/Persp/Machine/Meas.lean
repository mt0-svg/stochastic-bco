/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.Machine.Defs
public import BcoDim.Persp.ReadMeas
public import BcoDim.Lib.StochApprox.Saddle.RunMeas

/-!
# The schedule read from a history is measurable

The plays, the halting set and the output of the schedule are measurable functions of the input, the seed and the
history, given that the projection of a run is measurable in the input and the point (`PSProjMeasSpec`).

* A run's transition depends on the input through `U = span s`: the projection on `span s` is
  `⟪s, v⟫/|s|² s` (`measurable_span_starProj`), so the transition `sadNext` with `U` varying measurably with a
  parameter is measurable in the parameter, the state and the step's input (`measurable_sadNext_fam`), and so is the
  chain it drives (`measurable_iChain_param`).
* The level and the shift of the seed are countable: a function of the seed is measurable when it is at each level and
  shift (`measurable_seed_glue`).
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp.MachineAux

/-- The chain driven by the inputs, with a transition that depends measurably on a parameter, is measurable in the
parameter and the inputs. -/
theorem measurable_iChain_param {Θ S Ξ : Type} [MeasurableSpace Θ] [MeasurableSpace S] [MeasurableSpace Ξ]
    (G : Θ → S → Ξ → S) (hG : Measurable fun q : Θ × S × Ξ => G q.1 q.2.1 q.2.2) (x : S) :
    ∀ m, Measurable fun p : Θ × (ℕ → Ξ) => iChain (G p.1) x p.2 m
  | 0 => measurable_const
  | m + 1 => hG.comp (measurable_fst.prodMk ((measurable_iChain_param G hG x m).prodMk
      ((measurable_pi_apply m).comp measurable_snd)))

/-- A function of the input, the seed and the history is measurable when it is at each level and shift. -/
theorem measurable_seed_glue {ι E γ : Type} [MeasurableSpace ι] [MeasurableSpace E] [MeasurableSpace γ]
    {f : (ι × Seed E) × (ℕ → ℝ) → γ}
    (hf : ∀ (J : ℕ) (u : Fin 3), Measurable fun q : ι × (ℕ → E) × (ℕ → ℝ) => f ((q.1, (J, u, q.2.1)), q.2.2)) :
    Measurable f := by
  have h := measurable_from_prod_countable_right
    (f := fun x : (ℕ × Fin 3) × (ι × (ℕ → E) × (ℕ → ℝ)) => f ((x.2.1, (x.1.1, x.1.2, x.2.2.1)), x.2.2.2))
    fun q => hf q.1 q.2
  have he : Measurable fun p : (ι × Seed E) × (ℕ → ℝ) => ((p.1.2.1, p.1.2.2.1), (p.1.1, p.1.2.2.2, p.2)) := by
    fun_prop
  exact h.comp he

section Fam

variable {Θ E Ξ : Type} [MeasurableSpace Θ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]
  (U : Θ → Submodule ℝ E) [∀ θ, (U θ).HasOrthogonalProjection]
  (hU : Measurable fun p : Θ × E => (U p.1).starProjection p.2)

/-- The projection on the line of `s` is measurable in `s` and the point. -/
theorem measurable_span_starProj : Measurable fun p : E × E => (Submodule.span ℝ {p.1}).starProjection p.2 := by
  have h : (fun p : E × E => (Submodule.span ℝ {p.1}).starProjection p.2) =
      fun p => (⟪p.1, p.2⟫ / ‖p.1‖ ^ 2) • p.1 := by
    funext p
    rw [Submodule.starProjection_singleton]
    rfl
  rw [h]
  fun_prop

include hU in
theorem measurable_starProj_orth_fam : Measurable fun p : Θ × E => (U p.1)ᗮ.starProjection p.2 := by
  have h : (fun p : Θ × E => (U p.1)ᗮ.starProjection p.2) = fun p => p.2 - (U p.1).starProjection p.2 := by
    funext p
    exact Submodule.starProjection_orthogonal_val p.2
  rw [h]
  exact measurable_snd.sub hU

include hU in
theorem measurable_sadNormSq_fam (ρ σ : ℝ) : Measurable fun p : Θ × (E × ℝ × ℝ) => sadNormSq (U p.1) ρ σ p.2 := by
  have h1 := (measurable_starProj_orth_fam U hU).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd) : Measurable fun p : Θ × (E × ℝ × ℝ) => (p.1, p.2.1))
  have h2 := hU.comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd) : Measurable fun p : Θ × (E × ℝ × ℝ) => (p.1, p.2.1))
  unfold sadNormSq
  refine (((h1.norm.pow_const 2).add ((h2.norm.pow_const 2).const_mul ρ)).add ?_).add ?_
  · fun_prop
  · fun_prop

include hU in
omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_starProj_fam_comp {α : Type} [MeasurableSpace α] {f : α → Θ} {v : α → E} (hf : Measurable f)
    (hv : Measurable v) : Measurable fun a => (U (f a)).starProjection (v a) := by
  have h := hU.comp (hf.prodMk hv)
  exact h

include hU in
theorem measurable_starProj_orth_fam_comp {α : Type} [MeasurableSpace α] {f : α → Θ} {v : α → E}
    (hf : Measurable f) (hv : Measurable v) : Measurable fun a => (U (f a))ᗮ.starProjection (v a) := by
  have h := (measurable_starProj_orth_fam U hU).comp (hf.prodMk hv)
  exact h

include hU in
theorem measurable_sadNormSq_fam_comp {α : Type} [MeasurableSpace α] {f : α → Θ} {x : α → E × ℝ × ℝ}
    (hf : Measurable f) (hx : Measurable x) (ρ σ : ℝ) : Measurable fun a => sadNormSq (U (f a)) ρ σ (x a) := by
  have h := (measurable_sadNormSq_fam U hU ρ σ).comp (hf.prodMk hx)
  exact h

include hU in
theorem measurableSet_sadAlive_fam (ρ σ lam Δ0 : ℝ) :
    MeasurableSet {p : Θ × (E × ℝ × ℝ) | sadNormSq (U p.1) ρ σ (p.2 - sadStart lam) ≤ (3 * Δ0) ^ 2} := by
  have h2 : Measurable fun p : Θ × (E × ℝ × ℝ) => sadNormSq (U p.1) ρ σ (p.2 - sadStart lam) :=
    measurable_sadNormSq_fam_comp U hU measurable_fst (by fun_prop) ρ σ
  exact measurableSet_le (f := fun p : Θ × (E × ℝ × ℝ) => sadNormSq (U p.1) ρ σ (p.2 - sadStart lam))
    (g := fun _ => (3 * Δ0) ^ 2) h2 measurable_const

include hU in
theorem measurable_sadG_fam {P dP : ℝ → ℝ} (hP : Measurable P) (hdP : Measurable dP) (B b ρ ω : ℝ) {a : Θ → E}
    (ha : Measurable a) :
    Measurable fun p : Θ × (E × ℝ × ℝ) × (ℝ × E) => sadG (U p.1) P dP B b ρ ω (a p.1) p.2.1 p.2.2 := by
  unfold sadG
  have hinv : Measurable fun p : Θ × (E × ℝ × ℝ) × (ℝ × E) => p.2.1.2.1⁻¹ := by fun_prop
  have hPq : Measurable fun p : Θ × (E × ℝ × ℝ) × (ℝ × E) => P p.2.1.2.2 := by fun_prop
  have hdPq : Measurable fun p : Θ × (E × ℝ × ℝ) × (ℝ × E) => dP p.2.1.2.2 := by fun_prop
  have hin : Measurable fun p : Θ × (E × ℝ × ℝ) × (ℝ × E) => ⟪p.2.2.2, p.2.1.2.1⁻¹ • p.2.1.1⟫ := by fun_prop
  have h1 : Measurable fun p : Θ × (E × ℝ × ℝ) × (ℝ × E) => (U p.1)ᗮ.starProjection (p.2.1.1 - a p.1) :=
    measurable_starProj_orth_fam_comp U hU measurable_fst (by fun_prop)
  have h2 : Measurable fun p : Θ × (E × ℝ × ℝ) × (ℝ × E) => (U p.1).starProjection p.2.1.1 :=
    measurable_starProj_fam_comp U hU measurable_fst (by fun_prop)
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · fun_prop
  · fun_prop
  · fun_prop

include hU in
theorem measurable_sadPre_fam (ρ σ η : ℝ) :
    Measurable fun p : Θ × (E × ℝ × ℝ) × (E × ℝ × ℝ) => sadPre (U p.1) ρ σ η p.2.1 p.2.2 := by
  unfold sadPre
  have h1 : Measurable fun p : Θ × (E × ℝ × ℝ) × (E × ℝ × ℝ) => (U p.1)ᗮ.starProjection p.2.2.1 :=
    measurable_starProj_orth_fam_comp U hU measurable_fst (by fun_prop)
  have h2 : Measurable fun p : Θ × (E × ℝ × ℝ) × (E × ℝ × ℝ) => (U p.1).starProjection p.2.2.1 :=
    measurable_starProj_fam_comp U hU measurable_fst (by fun_prop)
  fun_prop

include hU in
theorem measurable_sadStep_fam {proj : Θ → E × ℝ → E × ℝ} (hproj : Measurable fun p : Θ × (E × ℝ) => proj p.1 p.2)
    (ρ σ η : ℝ) :
    Measurable fun p : Θ × (E × ℝ × ℝ) × (E × ℝ × ℝ) => sadStep (U p.1) (proj p.1) ρ σ η p.2.1 p.2.2 := by
  have hpre := measurable_sadPre_fam U hU ρ σ η
  have hpz : Measurable fun p : Θ × (E × ℝ × ℝ) × (E × ℝ × ℝ) =>
      proj p.1 ((sadPre (U p.1) ρ σ η p.2.1 p.2.2).1, (sadPre (U p.1) ρ σ η p.2.1 p.2.2).2.1) := by
    have h := hproj.comp (measurable_fst.prodMk ((measurable_fst.comp hpre).prodMk
      (measurable_fst.comp (measurable_snd.comp hpre))))
    exact h
  unfold sadStep
  have h3 : Measurable fun p : Θ × (E × ℝ × ℝ) × (E × ℝ × ℝ) => (sadPre (U p.1) ρ σ η p.2.1 p.2.2).2.2 := by
    have h := measurable_snd.comp (measurable_snd.comp hpre)
    exact h
  fun_prop

include hU in
theorem measurable_sadNext_fam {proj : Θ → E × ℝ → E × ℝ} (hproj : Measurable fun p : Θ × (E × ℝ) => proj p.1 p.2)
    {est : Θ → E × ℝ × ℝ → Ξ → ℝ × E} (hest : Measurable fun p : Θ × (E × ℝ × ℝ) × Ξ => est p.1 p.2.1 p.2.2)
    {P dP : ℝ → ℝ} (hP : Measurable P) (hdP : Measurable dP) (B b ρ ω lam σ η Δ0 : ℝ) {a : Θ → E}
    (ha : Measurable a) :
    Measurable fun p : Θ × (E × ℝ × ℝ) × Ξ =>
      sadNext (U p.1) (proj p.1) (est p.1) P dP B b ρ ω lam σ η Δ0 (a p.1) p.2.1 p.2.2 := by
  classical
  have hg : Measurable fun p : Θ × (E × ℝ × ℝ) × Ξ =>
      sadG (U p.1) P dP B b ρ ω (a p.1) p.2.1 (est p.1 p.2.1 p.2.2) := by
    have h := (measurable_sadG_fam U hU hP hdP B b ρ ω ha).comp
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk hest))
    exact h
  have hs : Measurable fun p : Θ × (E × ℝ × ℝ) × Ξ =>
      sadStep (U p.1) (proj p.1) ρ σ η p.2.1 (sadG (U p.1) P dP B b ρ ω (a p.1) p.2.1 (est p.1 p.2.1 p.2.2)) := by
    have h := (measurable_sadStep_fam U hU hproj ρ σ η).comp
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk hg))
    exact h
  have hA : MeasurableSet {p : Θ × (E × ℝ × ℝ) × Ξ |
      sadNormSq (U p.1) ρ σ (p.2.1 - sadStart lam) ≤ (3 * Δ0) ^ 2} := by
    have h := (measurableSet_sadAlive_fam U hU ρ σ lam Δ0).preimage
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd) :
        Measurable fun p : Θ × (E × ℝ × ℝ) × Ξ => (p.1, p.2.1))
    exact h
  unfold sadNext
  exact Measurable.ite hA hs (measurable_fst.comp measurable_snd)

include hU in
theorem measurable_sadOut_fam (ρ lam σ Δ0 : ℝ) {a : Θ → E} (ha : Measurable a) :
    Measurable fun p : Θ × (E × ℝ × ℝ) => sadOut (U p.1) ρ lam σ Δ0 (a p.1) p.2 := by
  classical
  unfold sadOut
  have h1 : Measurable fun p : Θ × (E × ℝ × ℝ) => (U p.1)ᗮ.starProjection p.2.1 :=
    measurable_starProj_orth_fam_comp U hU measurable_fst (by fun_prop)
  have h2 : Measurable fun p : Θ × (E × ℝ × ℝ) => (U p.1).starProjection (a p.1) :=
    measurable_starProj_fam_comp U hU measurable_fst (by fun_prop)
  exact Measurable.ite (measurableSet_sadAlive_fam U hU ρ σ lam Δ0) (h1.add h2) h2

end Fam

section PS

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] (P : PSParams)

/-- The projection on the line of the held vector is measurable in the input and the point. -/
theorem measurable_psSpan : Measurable fun p : PSIn E F × E =>
    (Submodule.span ℝ {p.1.2.2.2.2}).starProjection p.2 := by
  have h := measurable_span_starProj.comp (by fun_prop : Measurable fun p : PSIn E F × E => (p.1.2.2.2.2, p.2))
  exact h

theorem measurable_svEst : Measurable fun p : PSIn E F × (E × ℝ × ℝ) × (E × ℝ × ℝ) => svEst P p.1 p.2.1 p.2.2 := by
  have hin : Measurable fun p : PSIn E F × (E × ℝ × ℝ) × (E × ℝ × ℝ) =>
      ((p.1.2.2.1, p.1.2.2.2.2, p.2.1.2.1⁻¹ • p.2.1.1), p.2.2) := by fun_prop
  have h := (psReadObs_measurable E P).comp hin
  exact h

theorem measurable_pen : Measurable P.pen := by
  have : P.pen = fun q => q ^ 2 / 2 + q ^ P.ell := by
    funext q
    rfl
  rw [this]
  fun_prop

theorem measurable_psDP : Measurable (psDP P) := by
  have : psDP P = fun q : ℝ => q + (P.ell : ℝ) * q ^ (P.ell - 1) := by
    funext q
    rfl
  rw [this]
  fun_prop

variable [FiniteDimensional ℝ F] [BorelSpace F]

/-- The transition of a run from the observations is measurable in the input, the state and the observations. -/
theorem measurable_svNext (hproj : PSProjMeasSpec) (hV : P.Valid) (j : ℕ) :
    Measurable fun p : PSIn E F × (E × ℝ × ℝ) × (E × ℝ × ℝ) => svNext P p.1 j p.2.1 p.2.2 := by
  have h := measurable_sadNext_fam (fun i : PSIn E F => Submodule.span ℝ {i.2.2.2.2}) measurable_psSpan
    (hproj E F P hV) (measurable_svEst P) (measurable_pen P) (measurable_psDP P) P.B P.b P.ρ P.ω P.lam P.σ
    (P.η j) P.Δ0 (by fun_prop : Measurable fun i : PSIn E F => i.2.2.2.1)
  exact h

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The inputs of the class `r` read from the directions and the history are measurable in them. -/
theorem measurable_psClassIn (r : Fin 3) :
    Measurable fun p : (ℕ → E) × (ℕ → ℝ) => psClassIn r p.1 p.2 := by
  unfold psClassIn
  refine measurable_pi_iff.2 fun n => ?_
  fun_prop

/-- At a level and a shift, the replayed run is measurable in the input, the directions and the history. -/
theorem measurable_svX_at (hproj : PSProjMeasSpec) (hV : P.Valid) (J : ℕ) (u r : Fin 3) (n : ℕ) :
    Measurable fun q : PSIn E F × (ℕ → E) × (ℕ → ℝ) => svX P q.1 (J, u, q.2.1) q.2.2 r n := by
  have h := (measurable_iChain_param (fun i : PSIn E F => svNext P i (svLev P J u r))
    (measurable_svNext P hproj hV _) (sadStart P.lam) (min n (P.Nst (svLev P J u r)))).comp
    (measurable_fst.prodMk ((measurable_psClassIn r).comp measurable_snd))
  exact h

omit [FiniteDimensional ℝ F] [BorelSpace F] in
theorem measurable_svAlive : Measurable fun p : PSIn E F × (E × ℝ × ℝ) => svAlive P p.1 p.2 := by
  have h := measurableSet_sadAlive_fam (fun i : PSIn E F => Submodule.span ℝ {i.2.2.2.2})
    measurable_psSpan P.ρ P.σ P.lam P.Δ0
  exact measurableSet_setOfPred.1 h

theorem measurable_svAct_at (hproj : PSProjMeasSpec) (hV : P.Valid) (J : ℕ) (u r : Fin 3) (n : ℕ) :
    Measurable fun q : PSIn E F × (ℕ → E) × (ℕ → ℝ) => svAct P q.1 (J, u, q.2.1) q.2.2 r n := by
  have h := measurable_const.and ((measurable_svAlive P).comp
    (measurable_fst.prodMk (measurable_svX_at P hproj hV J u r n)))
    (p := fun _ : PSIn E F × (ℕ → E) × (ℕ → ℝ) => n < P.Nst (svLev P J u r))
  exact h

/-- Whether the run of class `r` reads at step `n` is measurable in the input, the seed and the history. -/
theorem measurable_svAct (hproj : PSProjMeasSpec) (hV : P.Valid) (r : Fin 3) (n : ℕ) :
    Measurable fun p : (PSIn E F × Seed E) × (ℕ → ℝ) => svAct P p.1.1 p.1.2 p.2 r n :=
  measurable_seed_glue fun J u => measurable_svAct_at P hproj hV J u r n

omit [MeasurableSpace F] [FiniteDimensional ℝ F] [BorelSpace F] in
theorem measurable_svPt (ph : ℕ) :
    Measurable fun q : (E × ℝ × ℝ) × E => svPt P q.1 q.2 ph := by
  unfold svPt
  by_cases h : ph = 0
  · simp only [h, ↓reduceIte]
    fun_prop
  · simp only [h, ↓reduceIte]
    fun_prop

/-- The play of round `t` is measurable in the input, the seed and the history. -/
theorem measurable_svPlay (hproj : PSProjMeasSpec) (hV : P.Valid) (t : ℕ) :
    Measurable (svPlay (E := E) (F := F) P t) := by
  classical
  refine measurable_seed_glue fun J u => ?_
  have hW : Measurable fun q : PSIn E F × (ℕ → E) × (ℕ → ℝ) => q.2.1 (3 * (t / 6) + rdCls t) := by fun_prop
  have hp : Measurable fun q : PSIn E F × (ℕ → E) × (ℕ → ℝ) =>
      svPt P (svX P q.1 (J, u, q.2.1) q.2.2 (rdCls t) (t / 6)) (q.2.1 (3 * (t / 6) + rdCls t)) (t % 2) := by
    have h := (measurable_svPt (E := E) P (t % 2)).comp
      ((measurable_svX_at (F := F) P hproj hV J u (rdCls t) (t / 6)).prodMk hW)
    exact h
  have hA := measurableSet_setOfPred.2 (measurable_svAct_at (E := E) (F := F) P hproj hV J u (rdCls t) (t / 6))
  have h := @Measurable.ite _ _ _ _ _ _ _ (Classical.decPred _) hA hp (measurable_const (a := (0 : E)))
  exact h

/-- The halting set is measurable. -/
theorem measurableSet_svHalt (hproj : PSProjMeasSpec) (hV : P.Valid) :
    MeasurableSet (svHalt (E := E) (F := F) P) := by
  refine measurableSet_setOfPred.2 (measurable_from_prod_countable_right fun t => ?_)
  have h := (measurable_const (a := t % 6 = 0)).and
    (Measurable.forall fun r => (measurable_svAct (E := E) (F := F) P hproj hV r (t / 6)).not)
  exact h

theorem measurable_svRunOut_at (hproj : PSProjMeasSpec) (hV : P.Valid) (J : ℕ) (u r : Fin 3) (n : ℕ) :
    Measurable fun q : PSIn E F × (ℕ → E) × (ℕ → ℝ) => svRunOut P q.1 (J, u, q.2.1) q.2.2 r n := by
  have h := (measurable_sadOut_fam (fun i : PSIn E F => Submodule.span ℝ {i.2.2.2.2}) measurable_psSpan P.ρ P.lam
    P.σ P.Δ0 (by fun_prop : Measurable fun i : PSIn E F => i.2.2.2.1)).comp
    (measurable_fst.prodMk (measurable_svX_at P hproj hV J u r n))
  exact h

/-- The output is measurable in the state. -/
theorem measurable_svOut (hproj : PSProjMeasSpec) (hV : P.Valid) :
    Measurable (svOut (E := E) (F := F) P) := by
  refine measurable_from_prod_countable_right fun t => ?_
  refine measurable_seed_glue fun J u => ?_
  have h := (measurable_svRunOut_at (E := E) (F := F) P hproj hV J u u (t / 6)).add
    (((measurable_svRunOut_at (E := E) (F := F) P hproj hV J u (u + 1) (t / 6)).sub
      (measurable_svRunOut_at (E := E) (F := F) P hproj hV J u (u + 2) (t / 6))).const_smul (P.πJ J)⁻¹)
  exact h

end PS

end BcoDim.Persp.MachineAux
