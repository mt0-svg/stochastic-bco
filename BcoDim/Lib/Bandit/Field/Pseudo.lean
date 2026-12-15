/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Field.Play

@[expose] public section

/-!
# The realised observations of a run and their means

Against a random oracle `O`, the observation of round `t` at the point `x_t` the machine plays is `O.ev (θ t) x_t`,
and `x_t` depends on the parameters of the earlier rounds only. So the expected sum of the observations of the first
`k` plays equals the expected sum of their means `φ x_t` (`lintegral_obs_playPt`), for nonnegative observations
whose mean at every point is `φ`. This is the identity `𝔼 l_t(x_t) = 𝔼 f(x_t)` of Lemma "Regret and bill"
of the paper, read in the machine semantics; a halted machine plays its output (`playPt`).

* `trajF_congr`: the state after `t` rounds reads the parameters of the rounds before `t` only.
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib.Bandit

namespace Machine

variable {X ι : Type} [MeasurableSpace X] [MeasurableSpace ι]
  {O : ROracle X}

section Traj

variable {α : Type} [MeasurableSpace α] (M : Machine X ι α)

/-- The state after `t` rounds reads the parameters of the rounds before `t` only. -/
lemma trajF_congr (s : M.S) {θ θ' : ℕ → O.Θ} : ∀ t, (∀ u < t, θ u = θ' u) → M.trajF O s θ t = M.trajF O s θ' t
  | 0, _ => rfl
  | t + 1, h => by
    have ih := trajF_congr s t fun u hu => h u (Nat.lt_succ_of_lt hu)
    by_cases hm : M.trajF O s θ t ∈ M.halt
    · rw [trajF_succ_of_mem hm, trajF_succ_of_mem (ih ▸ hm), ih]
    · rw [trajF_succ_of_not_mem hm, trajF_succ_of_not_mem (ih ▸ hm), ih, h t (Nat.lt_succ_self t)]

end Traj

variable (M : Machine X ι X)

/-- **The observations of the first `k` plays and their means have the same expectation**, for nonnegative
observations whose mean at every point is `φ`. -/
theorem lintegral_obs_playPt {φ : X → ℝ} (hφ : Measurable φ)
    (hmean : ∀ x, ∫⁻ a, ENNReal.ofReal (O.ev a x) ∂O.P = ENNReal.ofReal (φ x)) :
    ∀ (k : ℕ) (s : M.S),
      ∫⁻ θ, ∑ t ∈ Finset.range k, ENNReal.ofReal (O.ev (θ t) (M.playPt (M.trajF O s θ t))) ∂O.seqLaw =
        ∫⁻ θ, ∑ t ∈ Finset.range k, ENNReal.ofReal (φ (M.playPt (M.trajF O s θ t))) ∂O.seqLaw := by
  have hev : ∀ t, Measurable fun p : M.S × (ℕ → O.Θ) =>
      ENNReal.ofReal (O.ev (p.2 t) (M.playPt (M.trajF O p.1 p.2 t))) := fun t =>
    ENNReal.measurable_ofReal.comp (O.measurable_ev.comp (((measurable_pi_apply t).comp measurable_snd).prodMk
      (M.measurable_playPt.comp (measurable_trajF t))))
  have hph : ∀ t, Measurable fun p : M.S × (ℕ → O.Θ) => ENNReal.ofReal (φ (M.playPt (M.trajF O p.1 p.2 t))) :=
    fun t => ENNReal.measurable_ofReal.comp (hφ.comp (M.measurable_playPt.comp (measurable_trajF t)))
  have hcoord : ∀ (t : ℕ) (x : X), ∫⁻ θ, ENNReal.ofReal (O.ev (θ t) x) ∂O.seqLaw = ENNReal.ofReal (φ x) := by
    intro t x
    have hm : Measurable fun a : O.Θ => ENNReal.ofReal (O.ev a x) :=
      ENNReal.measurable_ofReal.comp (O.measurable_ev.comp (measurable_id.prodMk measurable_const))
    rw [← hmean x, ROracle.seqLaw, ← lintegral_map hm (measurable_pi_apply t), Measure.infinitePi_map_eval]
  intro k
  induction k with
  | zero => intro s; simp
  | succ k ih =>
    intro s
    by_cases hs : s ∈ M.halt
    · simp only [trajF_of_mem hs]
      rw [lintegral_finsetSum (Finset.range (k + 1))
        (f := fun t (θ : ℕ → O.Θ) => ENNReal.ofReal (O.ev (θ t) (M.playPt s)))
        (fun t _ => by
          have hp : Measurable fun θ : ℕ → O.Θ => (θ t, M.playPt s) :=
            (measurable_pi_apply t).prodMk measurable_const
          exact ENNReal.measurable_ofReal.comp (O.measurable_ev.comp hp))]
      simp only [hcoord]
      rw [lintegral_finsetSum (Finset.range (k + 1))
        (f := fun _ (_ : ℕ → O.Θ) => ENNReal.ofReal (φ (M.playPt s))) (fun t _ => measurable_const)]
      simp
    · have hsplit : ∀ (G : ℕ → (ℕ → O.Θ) → ENNReal) (θ : ℕ → O.Θ),
          ∑ t ∈ Finset.range (k + 1), G t θ = G 0 θ + ∑ t ∈ Finset.range k, G (t + 1) θ := fun G θ => by
        rw [Finset.sum_range_succ', add_comm]
      simp_rw [hsplit (fun t θ => ENNReal.ofReal (O.ev (θ t) (M.playPt (M.trajF O s θ t)))),
        hsplit (fun t θ => ENNReal.ofReal (φ (M.playPt (M.trajF O s θ t)))), trajF_zero,
        trajF_succ_shift hs, playPt_of_not_mem M hs]
      have hp0 : Measurable fun θ : ℕ → O.Θ => (θ 0, M.act s) := (measurable_pi_apply 0).prodMk measurable_const
      have hobs0 : Measurable fun θ : ℕ → O.Θ => O.ev (θ 0) (M.act s) := O.measurable_ev.comp hp0
      have hps : Measurable fun θ : ℕ → O.Θ => (s, O.ev (θ 0) (M.act s)) := measurable_const.prodMk hobs0
      have hst : Measurable fun θ : ℕ → O.Θ => M.step s (O.ev (θ 0) (M.act s)) := M.measurable_step.comp hps
      have hA : Measurable fun θ : ℕ → O.Θ => ENNReal.ofReal (O.ev (θ 0) (M.act s)) :=
        ENNReal.measurable_ofReal.comp hobs0
      have hB : Measurable fun θ : ℕ → O.Θ => ∑ t ∈ Finset.range k, ENNReal.ofReal (O.ev (θ (t + 1))
          (M.playPt (M.trajF O (M.step s (O.ev (θ 0) (M.act s))) (tailP θ) t))) :=
        Finset.measurable_sum _ fun t _ => (hev t).comp (hst.prodMk measurable_tailP)
      have hB' : Measurable fun θ : ℕ → O.Θ => ∑ t ∈ Finset.range k, ENNReal.ofReal
          (φ (M.playPt (M.trajF O (M.step s (O.ev (θ 0) (M.act s))) (tailP θ) t))) :=
        Finset.measurable_sum _ fun t _ => (hph t).comp (hst.prodMk measurable_tailP)
      have hAB : Measurable fun θ : ℕ → O.Θ => ENNReal.ofReal (O.ev (θ 0) (M.act s)) + ∑ t ∈ Finset.range k,
          ENNReal.ofReal (O.ev (θ (t + 1)) (M.playPt (M.trajF O (M.step s (O.ev (θ 0) (M.act s))) (tailP θ) t))) :=
        hA.add hB
      have hAB' : Measurable fun θ : ℕ → O.Θ => ENNReal.ofReal (φ (M.act s)) + ∑ t ∈ Finset.range k,
          ENNReal.ofReal (φ (M.playPt (M.trajF O (M.step s (O.ev (θ 0) (M.act s))) (tailP θ) t))) :=
        measurable_const.add hB'
      rw [ROracle.seqLaw, lintegral_infinitePi_cons O.P hAB, lintegral_infinitePi_cons O.P hAB']
      simp only [consP_zero, consP_succ, tailP_consP]
      have h1 : ∀ a : O.Θ, ∫⁻ w, (ENNReal.ofReal (O.ev a (M.act s)) + ∑ t ∈ Finset.range k,
          ENNReal.ofReal (O.ev (w t) (M.playPt (M.trajF O (M.step s (O.ev a (M.act s))) w t))))
            ∂(Measure.infinitePi fun _ : ℕ => O.P) =
          ENNReal.ofReal (O.ev a (M.act s)) + ∫⁻ w, ∑ t ∈ Finset.range k,
            ENNReal.ofReal (φ (M.playPt (M.trajF O (M.step s (O.ev a (M.act s))) w t)))
              ∂(Measure.infinitePi fun _ : ℕ => O.P) := by
        intro a
        rw [lintegral_const_add_prob]
        congr 1
        exact ih _
      simp_rw [h1, lintegral_const_add_prob]
      have hpa : Measurable fun a : O.Θ => (a, M.act s) := measurable_id.prodMk measurable_const
      have hea : Measurable fun a : O.Θ => O.ev a (M.act s) := O.measurable_ev.comp hpa
      have hsa : Measurable fun a : O.Θ => (s, O.ev a (M.act s)) := measurable_const.prodMk hea
      have hstm : Measurable fun a : O.Θ => M.step s (O.ev a (M.act s)) := M.measurable_step.comp hsa
      have hW : Measurable fun a : O.Θ => ∫⁻ w, ∑ t ∈ Finset.range k,
          ENNReal.ofReal (φ (M.playPt (M.trajF O (M.step s (O.ev a (M.act s))) w t)))
            ∂(Measure.infinitePi fun _ : ℕ => O.P) :=
        (Measurable.lintegral_prod_right' (Finset.measurable_sum _ fun t _ => hph t)).comp hstm
      rw [lintegral_add_right _ hW, hmean]

end Machine

end BcoDim.Lib.Bandit
