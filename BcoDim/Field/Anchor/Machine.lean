/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Alone
public import BcoDim.Field.Anchor.Setting

@[expose] public section

/-!
# The anchor against a field, on the space of its paths

A field `ν : Θ → ℝ^d → ℝ` gives the noise `ν(θ_t, X_t)` of round `t` at the played point `X_t`, the parameters `θ_t`
i.i.d. of law `Q` and independent of the exploration vectors. The run of the anchor against the field
(`fieldRun`) is the run of `LGPar.run` with the realised noise `z_t = ν(θ_t, X_t)` (`fieldZ`, `run_fieldZ`): the state
before round `t` reads the noise of the rounds before `t` only.

On the space `(ℕ → ℝ^d) × (ℕ → Θ)` of the paths, under `N(0, I)^ℕ ⊗ Q^ℕ` and the filtration of the first `t`
exploration vectors and parameters (`pathFilt`), the state is adapted (`measurable_fieldRun`), so the field read at the
state of round `t` is a noise of `LGSettingF` (`pathSetting`), whose noise sequence is the realised noise
(`pathSetting_zseq`).
-/

open MeasureTheory ProbabilityTheory Finset

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Probability

namespace BcoDim.Anchor

variable {d : ℕ} {Θ : Type}

/-! ### The run against a field -/

/-- The run of `p` on `φ` against the field `ν`: round `t` plays `X_t = μ_t + A_t w_t` and reads
`φ(X_t) + σ ν(θ_t, X_t)`. -/
noncomputable def fieldRun (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (ν : Θ → Euc d → ℝ) (w : ℕ → Euc d)
    (θ : ℕ → Θ) : ℕ → LGState d
  | 0 => p.init
  | t + 1 => p.step t (fieldRun p φ σ ν w θ t) (w t)
      (φ ((fieldRun p φ σ ν w θ t).play (w t)) + σ * ν (θ t) ((fieldRun p φ σ ν w θ t).play (w t)))

/-- The realised noise of the run against a field: `z_t = ν(θ_t, X_t)`. -/
noncomputable def fieldZ (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (ν : Θ → Euc d → ℝ) (w : ℕ → Euc d) (θ : ℕ → Θ)
    (t : ℕ) : ℝ :=
  ν (θ t) ((fieldRun p φ σ ν w θ t).play (w t))

/-- The run against a field is the run with the realised noise. -/
theorem run_fieldZ (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (ν : Θ → Euc d → ℝ) (w : ℕ → Euc d) (θ : ℕ → Θ) :
    ∀ t, p.run φ σ w (fieldZ p φ σ ν w θ) t = fieldRun p φ σ ν w θ t
  | 0 => rfl
  | t + 1 => by
    show p.step t (p.run φ σ w (fieldZ p φ σ ν w θ) t) (w t)
      (φ ((p.run φ σ w (fieldZ p φ σ ν w θ) t).play (w t)) + σ * fieldZ p φ σ ν w θ t) = _
    rw [run_fieldZ p φ σ ν w θ t]
    rfl

/-- The plays of the run with the realised noise are those of the run against the field. -/
theorem runPlay_fieldZ (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (ν : Θ → Euc d → ℝ) (w : ℕ → Euc d) (θ : ℕ → Θ)
    (t : ℕ) : p.runPlay φ σ w (fieldZ p φ σ ν w θ) t = (fieldRun p φ σ ν w θ t).play (w t) := by
  rw [LGPar.runPlay, run_fieldZ]

/-! ### The paths and their filtration -/

variable [MeasurableSpace Θ]

/-- The first `t` exploration vectors and parameters. -/
def restrPathF (t : ℕ) (ω : (ℕ → Euc d) × (ℕ → Θ)) : (range t → Euc d) × (range t → Θ) :=
  (Alone.restr t ω.1, Alone.restr t ω.2)

lemma measurable_restrPathF (t : ℕ) : Measurable (restrPathF (d := d) (Θ := Θ) t) :=
  ((Alone.measurable_restr t).comp measurable_fst).prodMk ((Alone.measurable_restr t).comp measurable_snd)

lemma restrPathF_mono {s t : ℕ} (hst : s ≤ t) :
    ∃ g : (range t → Euc d) × (range t → Θ) → (range s → Euc d) × (range s → Θ), Measurable g ∧
      restrPathF (d := d) (Θ := Θ) s = g ∘ restrPathF t := by
  have hm : ∀ i : range s, (i : ℕ) ∈ range t := fun i =>
    Finset.mem_range.2 ((Finset.mem_range.1 i.2).trans_le hst)
  have h1 : Measurable fun q : (range t → Euc d) × (range t → Θ) => fun i : range s => q.1 ⟨i, hm i⟩ :=
    Measurable.of_eval fun i => (measurable_pi_apply (⟨i, hm i⟩ : range t)).comp measurable_fst
  have h2 : Measurable fun q : (range t → Euc d) × (range t → Θ) => fun i : range s => q.2 ⟨i, hm i⟩ :=
    Measurable.of_eval fun i => (measurable_pi_apply (⟨i, hm i⟩ : range t)).comp measurable_snd
  exact ⟨_, h1.prodMk h2, rfl⟩

variable (d Θ) in
/-- The filtration of the first `t` exploration vectors and parameters. -/
def pathFilt : Filtration ℕ (inferInstance : MeasurableSpace ((ℕ → Euc d) × (ℕ → Θ))) where
  seq t := MeasurableSpace.comap (restrPathF t) inferInstance
  mono' s t hst := by
    obtain ⟨g, hg, e⟩ := restrPathF_mono (d := d) (Θ := Θ) hst
    show MeasurableSpace.comap (restrPathF s) _ ≤ MeasurableSpace.comap (restrPathF t) _
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hg.comap_le
  le' t := (measurable_restrPathF t).comap_le

lemma measurable_path_fst (t : ℕ) :
    Measurable[pathFilt d Θ (t + 1)] fun ω : (ℕ → Euc d) × (ℕ → Θ) => ω.1 t :=
  ((measurable_pi_apply (⟨t, Finset.self_mem_range_succ t⟩ : range (t + 1))).comp measurable_fst).comp
    (comap_measurable (restrPathF (t + 1)))

lemma measurable_path_snd (t : ℕ) :
    Measurable[pathFilt d Θ (t + 1)] fun ω : (ℕ → Euc d) × (ℕ → Θ) => ω.2 t :=
  ((measurable_pi_apply (⟨t, Finset.self_mem_range_succ t⟩ : range (t + 1))).comp measurable_snd).comp
    (comap_measurable (restrPathF (t + 1)))

/-- The play `μ + A w` read on the tuple of a state. -/
lemma measurable_play_tup :
    Measurable fun x : (Euc d × L d × L d × ℝ) × Euc d => x.1.1 + x.1.2.1 x.2 :=
  (continuous_fst.fst.add (continuous_fst.snd.fst.clm_apply continuous_snd)).measurable

/-- The run against a measurable field is adapted to the filtration of the paths. -/
theorem measurable_fieldRun (p : LGPar d) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) {ν : Θ → Euc d → ℝ}
    (hν : Measurable fun q : Θ × Euc d => ν q.1 q.2) :
    ∀ t, Measurable[pathFilt d Θ t]
      fun ω : (ℕ → Euc d) × (ℕ → Θ) => Width.LGState.tup (fieldRun p φ σ ν ω.1 ω.2 t)
  | 0 => by
    show Measurable[pathFilt d Θ 0] fun _ => Width.LGState.tup p.init
    exact measurable_const
  | t + 1 => by
    have ih := (measurable_fieldRun p hφ σ hν t).mono ((pathFilt d Θ).mono (Nat.le_succ t)) le_rfl
    have hw := measurable_path_fst (d := d) (Θ := Θ) t
    have ha := measurable_path_snd (d := d) (Θ := Θ) t
    have hz : Measurable[pathFilt d Θ (t + 1)] fun ω : (ℕ → Euc d) × (ℕ → Θ) =>
        ν (ω.2 t) ((Width.LGState.tup (fieldRun p φ σ ν ω.1 ω.2 t)).1 +
          (Width.LGState.tup (fieldRun p φ σ ν ω.1 ω.2 t)).2.1 (ω.1 t)) :=
      hν.comp (ha.prodMk (measurable_play_tup.comp (ih.prodMk hw)))
    exact (measurable_stepTup p t hφ σ).comp (ih.prodMk (hw.prodMk hz))

/-! ### The setting of the paths -/

/-- The anchor's setting on the space of its paths against the field `ν` of law `Q`: exploration vectors i.i.d.
`N(0, I_d)`, parameters i.i.d. of law `Q`, all independent, and the noise of round `t` the field at the play of the run
against the field. -/
noncomputable def pathSetting (p : LGPar d) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (Q : Measure Θ)
    [IsProbabilityMeasure Q] {ν : Θ → Euc d → ℝ} (hν : Measurable fun q : Θ × Euc d => ν q.1 q.2)
    (hsub : ∀ x, HasSubgaussianMGF (fun a => ν a x) 1 Q) : LGSettingF d ((ℕ → Euc d) × (ℕ → Θ)) where
  P := (Measure.infinitePi fun _ : ℕ => gam d).prod (Measure.infinitePi fun _ : ℕ => Q)
  F := pathFilt d Θ
  Θ := Θ
  Q := Q
  W t ω := ω.1 t
  θ t ω := ω.2 t
  measW t := measurable_path_fst t
  measθ t := measurable_path_snd t
  indep t := by
    have h := Alone.indepFun_prod_pair (f₁ := fun w : ℕ → Euc d => w t) (g₁ := Alone.restr t)
      (f₂ := fun a : ℕ → Θ => a t) (g₂ := Alone.restr t) (measurable_pi_apply t) (Alone.measurable_restr t)
      (measurable_pi_apply t) (Alone.measurable_restr t) (Alone.indepFun_eval_restrict (fun _ => gam d) t)
      (Alone.indepFun_eval_restrict (fun _ => Q) t)
    exact (IndepFun_iff_Indep _ _ _).1 h.symm
  law t := by
    show Measure.map (Prod.map (fun w : ℕ → Euc d => w t) (fun a : ℕ → Θ => a t)) _ = _
    rw [← Measure.map_prod_map _ _ (measurable_pi_apply t) (measurable_pi_apply t), Measure.infinitePi_map_eval,
      Measure.infinitePi_map_eval]
  nz t x := ν x.2.2 ((fieldRun p φ σ ν x.1.1 x.1.2 t).play x.2.1)
  measNz t := by
    have hfst : @Measurable _ _ ((pathFilt d Θ t).prod inferInstance) (pathFilt d Θ t)
        (fun x : ((ℕ → Euc d) × (ℕ → Θ)) × (Euc d × Θ) => x.1) :=
      @measurable_fst _ _ (pathFilt d Θ t) _
    have hsnd : @Measurable _ _ ((pathFilt d Θ t).prod inferInstance) _
        (fun x : ((ℕ → Euc d) × (ℕ → Θ)) × (Euc d × Θ) => x.2) :=
      @measurable_snd _ _ (pathFilt d Θ t) _
    have hst := (measurable_fieldRun p hφ σ hν t).comp hfst
    exact hν.comp (hsnd.snd.prodMk (measurable_play_tup.comp (hst.prodMk hsnd.fst)))
  subG t ω w := hsub ((fieldRun p φ σ ν ω.1 ω.2 t).play w)

section Path

variable (p : LGPar d) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) (Q : Measure Θ) [IsProbabilityMeasure Q]
  {ν : Θ → Euc d → ℝ} (hν : Measurable fun q : Θ × Euc d => ν q.1 q.2)
  (hsub : ∀ x, HasSubgaussianMGF (fun a => ν a x) 1 Q)

lemma pathSetting_P :
    (pathSetting p hφ σ Q hν hsub).P =
      (Measure.infinitePi fun _ : ℕ => gam d).prod (Measure.infinitePi fun _ : ℕ => Q) := rfl

lemma pathSetting_wseq (ω : (ℕ → Euc d) × (ℕ → Θ)) : (pathSetting p hφ σ Q hν hsub).wseq ω = ω.1 := rfl

lemma pathSetting_zseq (ω : (ℕ → Euc d) × (ℕ → Θ)) :
    (pathSetting p hφ σ Q hν hsub).zseq ω = fieldZ p φ σ ν ω.1 ω.2 := rfl

end Path

end BcoDim.Anchor
