/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.OctFParam

@[expose] public section

/-!
# Theorem 6.3 of the paper for the parametric octave: the value and the distance of the output together

`octFP_tailN`: under `OctHypN` at the frozen parameter `θ` and under every noise of N3, the output `Y` of `octFP`
(OctFParam.lean) has `φ(Y) - ψ⋆ > a G` or `|Y - v| > 4.75 D + (200 a)^{1/2} R` with probability at most
`K p_st + N_tot δ_L + 0.34/a`. Items 1 to 3 of `octFN`, and Markov's inequality on `φ(Y) - ψ⋆ + (λ/2)|Y - x_K|²`
over the good event, `λ = G/(100 R²)`: below `a G` it bounds both the value and `|Y - x_K| ≤ (200 a)^{1/2} R`, and
`|x_K - v| ≤ 4.75 D` on the good event. The retry loop of Case S of Lemma 7.7 of the paper checks the norm of `Y` and
starts the next level at `(1 - s) Y`, so it reads both.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Oct30.Count

open BcoDim.Oct30

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

attribute [local instance] inhabE

/-- **The output of the parametric octave**: value above `a G` or distance to `v` above `4.75 D + (200 a)^{1/2} R`
with probability at most `K p_st + N_tot δ_L + 0.34/a`, under every noise of N3. -/
theorem octFP_tailN {P : OctParams} (hτ : 0 < P.τ0) {Θ : Type} [MeasurableSpace Θ] (St : Machine E (Θ × E) E)
    (O : Machine E (Θ × E) (Bool × E)) (θ : Θ) {φ : E → ℝ} {ψs : ℝ} {v x0 w0 : E} {Kout Dir : Set E}
    {pst δL : ℝ}
    (H : OctHypN P φ ψs v x0 w0 Kout Dir pst δL (St.comap (Prod.mk θ) measurable_prodMk_left)
      (O.comap (Prod.mk θ) measurable_prodMk_left))
    {Nz : NoiseSeq} (hNz : Nz ∈ noiseN3) {a : ℝ} (ha : 0 < a) :
    (octFP P St O hτ).toMachine.olawN Nz φ (θ, (w0, x0))
        {x | a * P.G < φ x - ψs ∨ 4.75 * P.D + √(200 * a) * P.R < ‖x - v‖} ≤
      P.K * ENNReal.ofReal pst + P.Ntot * ENNReal.ofReal δL + ENNReal.ofReal (0.34 / a) := by
  set St' := St.comap (Prod.mk θ) measurable_prodMk_left with hSt'
  set O' := O.comap (Prod.mk θ) measurable_prodMk_left with hO'
  have hOc : ∀ Nz ∈ noiseN3, ∀ g, O'.ecostN Nz φ (octBill φ ψs) g ≤ ⊤ := fun _ _ _ => le_top
  obtain ⟨h1, -, h3, -, -⟩ := octFN H hτ hOc hNz
  have hφ := H.base.measurable_φ
  have hfz := octFP_freeze P St O hτ θ
  have hA : MeasurableSet {x : E | a * P.G < φ x - ψs ∨ 4.75 * P.D + √(200 * a) * P.R < ‖x - v‖} :=
    (measurableSet_lt measurable_const (hφ.sub_const _)).union
      (measurableSet_lt measurable_const (measurable_id.sub_const v).norm)
  rw [PMachine.olawN_toMachine, hfz, Machine.olawN_andThen_pure hφ _ measurable_snd _ hA, Machine.olawN_comap]
  set μ := (octM P (finParOct P) St' O' hτ).olawN Nz φ (initRun w0 x0)
  set Hg := octGood P φ ψs x0 v
  have hHm : MeasurableSet Hg := measurableSet_runEnd H.base.measurable_Φ
  have hG := H.regime.pos_G
  have hR := H.regime.pos_R
  have haG : 0 < a * P.G := mul_pos ha hG
  have hlamE : (finParOct P).lam = P.G / (100 * P.R ^ 2) := rfl
  have hlam : 0 < (finParOct P).lam := by rw [hlamE]; positivity
  set S := {o : RunSt E (P.K + 2) × E | o.1 ∈ Hg ∧
    a * P.G < φ o.2 - ψs + (finParOct P).lam / 2 * ‖o.2 - rx o.1‖ ^ 2} with hSdef
  have hSm : MeasurableSet S := by
    have hrx : Measurable fun o : RunSt E (P.K + 2) × E => rx o.1 := measurable_rx.comp measurable_fst
    have hF : Measurable fun o : RunSt E (P.K + 2) × E =>
        φ o.2 - ψs + (finParOct P).lam / 2 * ‖o.2 - rx o.1‖ ^ 2 :=
      ((hφ.comp measurable_snd).sub_const ψs).add
        (measurable_const.mul ((measurable_snd.sub hrx).norm.pow_const 2))
    exact (measurable_fst hHm).inter (measurableSet_lt measurable_const hF)
  have hsub : (fun o : RunSt E (P.K + 2) × E => o.2) ⁻¹'
      {x | a * P.G < φ x - ψs ∨ 4.75 * P.D + √(200 * a) * P.R < ‖x - v‖} ⊆ {o | o.1 ∉ Hg} ∪ S := by
    intro o ho
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at ho
    by_cases h : o.1 ∈ Hg
    · refine Or.inr ⟨h, ?_⟩
      by_contra hn'
      have hn := not_lt.1 hn'
      have hlow := H.frame.lower o.2
      have hq : 0 ≤ (finParOct P).lam / 2 * ‖o.2 - rx o.1‖ ^ 2 := by positivity
      rcases ho with hv | hd
      · linarith
      · have hsq : ‖o.2 - rx o.1‖ ^ 2 ≤ (√(200 * a) * P.R) ^ 2 := by
          have h4 : (finParOct P).lam / 2 * ‖o.2 - rx o.1‖ ^ 2 ≤ a * P.G := by linarith
          rw [hlamE] at h4
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          have hRR : 0 < P.R ^ 2 := by positivity
          have e : P.G / (100 * P.R ^ 2) / 2 * ‖o.2 - rx o.1‖ ^ 2 =
              P.G * (‖o.2 - rx o.1‖ ^ 2 / (200 * P.R ^ 2)) := by
            field_simp
            ring
          rw [e] at h4
          have h5 : ‖o.2 - rx o.1‖ ^ 2 / (200 * P.R ^ 2) ≤ a := by
            have := (mul_le_mul_iff_of_pos_left hG).1 (by linarith : P.G * (‖o.2 - rx o.1‖ ^ 2 / (200 * P.R ^ 2)) ≤
              P.G * a)
            exact this
          rw [div_le_iff₀ (by positivity)] at h5
          linarith
        have hn2 : ‖o.2 - rx o.1‖ ≤ √(200 * a) * P.R := (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
        have hd2 := octGood_dist h
        have htri : ‖o.2 - v‖ ≤ ‖o.2 - rx o.1‖ + ‖rx o.1 - v‖ := by
          calc ‖o.2 - v‖ = ‖(o.2 - rx o.1) + (rx o.1 - v)‖ := by rw [sub_add_sub_cancel]
            _ ≤ _ := norm_add_le _ _
        linarith
    · exact Or.inl h
  set g : RunSt E (P.K + 2) × E → ℝ≥0∞ := {o : RunSt E (P.K + 2) × E | o.1 ∈ Hg}.indicator
    (fun o => ENNReal.ofReal (φ o.2 - ψs + (finParOct P).lam / 2 * ‖o.2 - rx o.1‖ ^ 2)) with hgdef
  have hpt : ∀ o, S.indicator (fun _ => ENNReal.ofReal (a * P.G)) o ≤ g o := by
    intro o
    by_cases ho : o ∈ S
    · rw [Set.indicator_of_mem ho, hgdef,
        Set.indicator_of_mem (show o ∈ {o : RunSt E (P.K + 2) × E | o.1 ∈ Hg} from ho.1)]
      exact ENNReal.ofReal_le_ofReal ho.2.le
    · rw [Set.indicator_of_notMem ho]
      exact zero_le
  have hS1 : ENNReal.ofReal (a * P.G) * μ S ≤ ENNReal.ofReal (0.34 * P.G) := by
    calc ENNReal.ofReal (a * P.G) * μ S = ∫⁻ o, S.indicator (fun _ => ENNReal.ofReal (a * P.G)) o ∂μ :=
          (lintegral_indicator_const hSm _).symm
      _ ≤ ∫⁻ o, g o ∂μ := lintegral_mono hpt
      _ ≤ ENNReal.ofReal (0.34 * P.G) * μ {o | o.1 ∈ Hg} := h3
      _ ≤ ENNReal.ofReal (0.34 * P.G) * 1 := by gcongr; exact prob_le_one
      _ = ENNReal.ofReal (0.34 * P.G) := mul_one _
  have hS2 : μ S ≤ ENNReal.ofReal (0.34 / a) := by
    have hne : ENNReal.ofReal (a * P.G) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact haG
    have e : ENNReal.ofReal (0.34 / a) = ENNReal.ofReal (0.34 * P.G) / ENNReal.ofReal (a * P.G) := by
      rw [← ENNReal.ofReal_div_of_pos haG]
      congr 1
      field_simp
    rw [e, ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hS1
  calc μ ((fun o : RunSt E (P.K + 2) × E => o.2) ⁻¹'
        {x | a * P.G < φ x - ψs ∨ 4.75 * P.D + √(200 * a) * P.R < ‖x - v‖})
      ≤ μ ({o | o.1 ∉ Hg} ∪ S) := measure_mono hsub
    _ ≤ μ {o | o.1 ∉ Hg} + μ S := measure_union_le _ _
    _ ≤ (P.K * ENNReal.ofReal pst + P.Ntot * ENNReal.ofReal δL) + ENNReal.ofReal (0.34 / a) := add_le_add h1 hS2

end BcoDim.Oct30.Count
