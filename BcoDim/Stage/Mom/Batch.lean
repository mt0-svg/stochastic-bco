/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.Mom.Young
public import BcoDim.Lib.Probability.Moments.OneStep
public import BcoDim.Stage.Mom.Spec

@[expose] public section

/-!
# The moment of order `2q` of a sum of independent centred vectors

`batchMom : BatchMomSpec`: `B` independent copies of a centred vector `Y` with `E ‖Y‖^{2q} ≤ M` have
`E ‖Σ_i Y_i‖^{2q} ≤ cBatch q B^q M`, `cBatch q = u^q`, `u = 2·4^q/q`. This is the batch moment bound with the
weighted Young inequality in place of Lyapunov's: the one-step
inequality (`norm_sub_smul_pow_le`) at `S_B` and the fresh `Y`, then `sum_cStar_mul_le` at the weight
`θ = 1/(uB)`, give after the mean over `Y` (the cross term is centred)
`E ‖S_{B+1}‖^{2q} ≤ (1 + q/(2B)) E ‖S_B‖^{2q} + 4^q u^{q-1} B^{q-1} M`, and Bernoulli's inequality closes the induction
`E ‖S_B‖^{2q} ≤ u^q B^q M`. The recursion is written on lower integrals, so that no integrability is needed before the
end.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

open BcoDim.Lib

namespace BcoDim.Stage.Mom

open BcoDim BcoDim.Stage

section Split

variable {α : Type} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]

/-- The last coordinate of `B + 1` independent draws of `ν` is independent of the first `B`. -/
theorem batchMom_lintegral_pi_succ {B : ℕ} {F : (Fin B → α) → α → ℝ≥0∞}
    (hF : Measurable fun p : (Fin B → α) × α => F p.1 p.2) :
    ∫⁻ V, F (fun i => V i.castSucc) (V (Fin.last B)) ∂(Measure.pi fun _ : Fin (B + 1) => ν) =
      ∫⁻ W, ∫⁻ a, F W a ∂ν ∂(Measure.pi fun _ : Fin B => ν) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (B + 1) => ν) (Fin.last B)
  have hG : Measurable fun p : α × (Fin B → α) => F p.2 p.1 := hF.comp (measurable_snd.prodMk measurable_fst)
  have e : ∀ V : Fin (B + 1) → α, F (fun i => V i.castSucc) (V (Fin.last B)) =
      (fun p : α × (Fin B → α) => F p.2 p.1) (MeasurableEquiv.piFinSuccAbove (fun _ => α) (Fin.last B) V) := by
    intro V
    show F (fun i => V i.castSucc) (V (Fin.last B)) = F (fun j => V ((Fin.last B).succAbove j)) (V (Fin.last B))
    simp only [Fin.succAbove_last]
  rw [lintegral_congr e, hmp.lintegral_comp hG, lintegral_prod _ hG.aemeasurable]
  exact lintegral_lintegral_swap (f := fun a W => F W a) hG.aemeasurable

end Split

section Batch

variable {α : Type} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν] {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- One step at a fixed partial sum `S`, pathwise: `‖S + Y‖^{2q} ≤ (1 + 4^q θ) ‖S‖^{2q} + 2q ‖S‖^{2q-2} ⟪S, Y⟫ +
4^q ‖Y‖^{2q}/θ^{q-1}`. -/
theorem batchMom_step_pt {q : ℕ} (hq : 1 ≤ q) (S Z : E) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ‖S + Z‖ ^ (2 * q) ≤ (1 + 4 ^ q * θ) * ‖S‖ ^ (2 * q) + 2 * q * ‖S‖ ^ (2 * q - 2) * ⟪S, Z⟫ +
      4 ^ q * (‖Z‖ ^ (2 * q) / θ ^ (q - 1)) := by
  have h := norm_sub_smul_pow_le E q S (-Z) 1 hq zero_le_one
  have e1 : S - (1 : ℝ) • -Z = S + Z := by rw [one_smul, sub_neg_eq_add]
  have e2 : ∀ k, ‖S‖ ^ (2 * q - k) * (1 * ‖-Z‖) ^ k = ‖S‖ ^ (2 * q - k) * ‖Z‖ ^ k := fun k => by
    rw [one_mul, norm_neg]
  rw [e1, inner_neg_right] at h
  simp only [mul_assoc, e2] at h
  have hY := sum_cStar_mul_le q (norm_nonneg S) (norm_nonneg Z) hθ hθ1
  simp only [mul_assoc] at hY
  have : ‖S‖ ^ (2 * q) - 2 * (q * (1 * (‖S‖ ^ (2 * q - 2) * -⟪S, Z⟫))) =
      ‖S‖ ^ (2 * q) + 2 * q * ‖S‖ ^ (2 * q - 2) * ⟪S, Z⟫ := by ring
  rw [this] at h
  nlinarith [h, hY]

omit [MeasurableSpace E] [BorelSpace E] in
/-- One step in mean over the fresh vector: `E_a ‖S + Y a‖^{2q} ≤ (1 + 4^q θ) ‖S‖^{2q} + 4^q M/θ^{q-1}`. -/
theorem batchMom_step {Y : α → E} {q : ℕ} (hq : 1 ≤ q) (hYi : Integrable Y ν) (hY0 : ∫ a, Y a ∂ν = 0)
    (hY2i : Integrable (fun a => ‖Y a‖ ^ (2 * q)) ν) {M : ℝ} (hM : ∫ a, ‖Y a‖ ^ (2 * q) ∂ν ≤ M) (S : E) {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∫⁻ a, ENNReal.ofReal (‖S + Y a‖ ^ (2 * q)) ∂ν ≤
      ENNReal.ofReal ((1 + 4 ^ q * θ) * ‖S‖ ^ (2 * q) + 4 ^ q * (M / θ ^ (q - 1))) := by
  set g : α → ℝ := fun a => (1 + 4 ^ q * θ) * ‖S‖ ^ (2 * q) + 2 * q * ‖S‖ ^ (2 * q - 2) * ⟪S, Y a⟫ +
    4 ^ q * (‖Y a‖ ^ (2 * q) / θ ^ (q - 1)) with hg
  have hpt : ∀ a, ‖S + Y a‖ ^ (2 * q) ≤ g a := fun a => batchMom_step_pt hq S (Y a) hθ hθ1
  have hin : Integrable (fun a => ⟪S, Y a⟫) ν := hYi.const_inner S
  have hgi : Integrable g ν :=
    ((integrable_const _).add (hin.const_mul _)).add ((hY2i.div_const _).const_mul _)
  have hg0 : ∀ a, 0 ≤ g a := fun a => (by positivity : (0 : ℝ) ≤ ‖S + Y a‖ ^ (2 * q)).trans (hpt a)
  have hgint : ∫ a, g a ∂ν = (1 + 4 ^ q * θ) * ‖S‖ ^ (2 * q) +
      4 ^ q * ((∫ a, ‖Y a‖ ^ (2 * q) ∂ν) / θ ^ (q - 1)) := by
    have i1 : Integrable (fun a => (1 + 4 ^ q * θ) * ‖S‖ ^ (2 * q) + 2 * q * ‖S‖ ^ (2 * q - 2) * ⟪S, Y a⟫) ν :=
      (integrable_const _).add (hin.const_mul _)
    have i2 : Integrable (fun a => 4 ^ q * (‖Y a‖ ^ (2 * q) / θ ^ (q - 1))) ν := (hY2i.div_const _).const_mul _
    have i3 : Integrable (fun a => 2 * q * ‖S‖ ^ (2 * q - 2) * ⟪S, Y a⟫) ν := hin.const_mul _
    simp only [hg]
    rw [integral_add i1 i2, integral_add (integrable_const _) i3, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul, integral_div, integral_inner hYi, hY0, inner_zero_right, mul_zero,
      add_zero]
  calc ∫⁻ a, ENNReal.ofReal (‖S + Y a‖ ^ (2 * q)) ∂ν ≤ ∫⁻ a, ENNReal.ofReal (g a) ∂ν :=
        lintegral_mono fun a => ENNReal.ofReal_le_ofReal (hpt a)
    _ = ENNReal.ofReal (∫ a, g a ∂ν) :=
        (ofReal_integral_eq_lintegral_ofReal hgi (Filter.Eventually.of_forall hg0)).symm
    _ ≤ _ := by
        rw [hgint]
        refine ENNReal.ofReal_le_ofReal ?_
        have : 0 < θ ^ (q - 1) := pow_pos hθ _
        gcongr

/-- The arithmetic of the induction: `(1 + 4^q θ) u^q B^q M + 4^q M/θ^{q-1} ≤ u^q (B + 1)^q M` at `θ = 1/(uB)`,
`u = 2·4^q/q`. -/
theorem batchMom_arith {q B : ℕ} (hq : 1 ≤ q) (hB : 1 ≤ B) {M : ℝ} (hM : 0 ≤ M) :
    (1 + 4 ^ q * (1 / ((2 * 4 ^ q / q) * B))) * ((2 * 4 ^ q / q) ^ q * (B : ℝ) ^ q * M) +
      4 ^ q * (M / (1 / ((2 * 4 ^ q / q) * B)) ^ (q - 1)) ≤ (2 * 4 ^ q / q) ^ q * ((B : ℝ) + 1) ^ q * M := by
  set u : ℝ := 2 * 4 ^ q / q with hu
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hu0 : 0 < u := by positivity
  have h4 : (4 : ℝ) ^ q = u * q / 2 := by rw [hu]; field_simp
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hr : r + 1 - 1 = r := by omega
  rw [hr]
  set t : ℝ := (B : ℝ) ^ r
  have ht : 0 ≤ t := by positivity
  have hBern := pow_succ_ge B (r + 1)
  rw [hr] at hBern
  have e1 : (1 / (u * B)) ^ r = 1 / (u ^ r * t) := by rw [div_pow, one_pow, mul_pow]
  rw [e1, h4]
  have hB0 : (0 : ℝ) < B := by linarith
  have hur : 0 < u ^ r := pow_pos hu0 r
  have hlhs : (1 + u * ↑(r + 1) / 2 * (1 / (u * ↑B))) * (u ^ (r + 1) * ↑B ^ (r + 1) * M) +
      u * ↑(r + 1) / 2 * (M / (1 / (u ^ r * t))) = u ^ (r + 1) * M * ((B : ℝ) ^ (r + 1) + ↑(r + 1) * t) := by
    simp only [t]
    field_simp
    ring
  rw [hlhs]
  have : u ^ (r + 1) * M * ((B : ℝ) ^ (r + 1) + ↑(r + 1) * t) ≤ u ^ (r + 1) * M * ((B : ℝ) + 1) ^ (r + 1) :=
    mul_le_mul_of_nonneg_left hBern (by positivity)
  linarith

theorem one_le_cBatch {q : ℕ} (hq : 1 ≤ q) : 1 ≤ cBatch q := by
  unfold cBatch
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h4 : (q : ℝ) ≤ 4 ^ q := by
    have := Nat.lt_pow_self (by norm_num : 1 < 4) (n := q)
    exact_mod_cast this.le
  have : 1 ≤ 2 * 4 ^ q / (q : ℝ) := by rw [le_div_iff₀ (by linarith)]; linarith
  exact one_le_pow₀ this

theorem batchMom : BatchMomSpec := by
  intro α _ ν _ E _ _ _ _ _ Y q B M hq hYm hYi hY0 hY2i hM
  have hM0 : 0 ≤ M := (integral_nonneg fun a => by positivity).trans hM
  set u : ℝ := 2 * 4 ^ q / q with hu
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hu1 : 1 ≤ u := by
    have := one_le_cBatch hq
    unfold cBatch at this
    by_contra h
    replace h := lt_of_not_ge h
    have : u ^ q < 1 := pow_lt_one₀ (by positivity) h (by omega)
    linarith
  have hSm : ∀ B : ℕ, Measurable fun W : Fin B → α => ENNReal.ofReal (‖∑ i, Y (W i)‖ ^ (2 * q)) := fun B =>
    ENNReal.measurable_ofReal.comp ((Finset.measurable_sum _ fun i _ => hYm.comp (measurable_pi_apply i)).norm.pow_const
      _)
  -- the induction on lower integrals
  have key : ∀ B : ℕ, ∫⁻ W, ENNReal.ofReal (‖∑ i, Y (W i)‖ ^ (2 * q)) ∂(Measure.pi fun _ : Fin B => ν) ≤
      ENNReal.ofReal (u ^ q * (B : ℝ) ^ q * M) := by
    intro B
    induction B with
    | zero =>
      have h0 : (0 : ℝ) ^ (2 * q) = 0 := zero_pow (by omega)
      simp only [Finset.univ_eq_empty, Finset.sum_empty, norm_zero, h0, ENNReal.ofReal_zero, lintegral_const,
        zero_mul]
      exact zero_le
    | succ B ih =>
      have hF : Measurable fun p : (Fin B → α) × α => ENNReal.ofReal (‖∑ i, Y (p.1 i) + Y p.2‖ ^ (2 * q)) :=
        ENNReal.measurable_ofReal.comp (((Finset.measurable_sum _ fun i _ =>
          hYm.comp ((measurable_pi_apply i).comp measurable_fst)).add (hYm.comp measurable_snd)).norm.pow_const _)
      have e : ∀ V : Fin (B + 1) → α, ENNReal.ofReal (‖∑ i, Y (V i)‖ ^ (2 * q)) =
          ENNReal.ofReal (‖∑ i : Fin B, Y (V i.castSucc) + Y (V (Fin.last B))‖ ^ (2 * q)) := fun V => by
        rw [Fin.sum_univ_castSucc]
      rw [lintegral_congr e]
      refine (batchMom_lintegral_pi_succ ν (F := fun W a => ENNReal.ofReal (‖∑ i, Y (W i) + Y a‖ ^ (2 * q)))
        hF).le.trans ?_
      rcases Nat.eq_zero_or_pos B with hB0 | hBpos
      · subst hB0
        simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
        rw [← ofReal_integral_eq_lintegral_ofReal hY2i (Filter.Eventually.of_forall fun a => by positivity),
          lintegral_const, measure_univ, mul_one]
        refine ENNReal.ofReal_le_ofReal (hM.trans ?_)
        have : 1 ≤ u ^ q := one_le_pow₀ hu1
        have e : u ^ q * ((0 + 1 : ℕ) : ℝ) ^ q * M = u ^ q * M := by simp
        rw [e]
        nlinarith
      · have hB1 : 1 ≤ B := hBpos
        have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB1
        set θ : ℝ := 1 / (u * B) with hθ
        have hθ0 : 0 < θ := by positivity
        have hθ1 : θ ≤ 1 := by
          rw [hθ, div_le_one (by positivity)]
          nlinarith
        have hin : ∀ W : Fin B → α, ∫⁻ a, ENNReal.ofReal (‖∑ i, Y (W i) + Y a‖ ^ (2 * q)) ∂ν ≤
            ENNReal.ofReal (1 + 4 ^ q * θ) * ENNReal.ofReal (‖∑ i, Y (W i)‖ ^ (2 * q)) +
              ENNReal.ofReal (4 ^ q * (M / θ ^ (q - 1))) := fun W => by
          refine (batchMom_step hq hYi hY0 hY2i hM (∑ i, Y (W i)) hθ0 hθ1).trans (le_of_eq ?_)
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity)]
        refine (lintegral_mono hin).trans ?_
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const,
          measure_univ, mul_one]
        calc ENNReal.ofReal (1 + 4 ^ q * θ) * ∫⁻ W, ENNReal.ofReal (‖∑ i, Y (W i)‖ ^ (2 * q))
              ∂(Measure.pi fun _ : Fin B => ν) + ENNReal.ofReal (4 ^ q * (M / θ ^ (q - 1)))
            ≤ ENNReal.ofReal (1 + 4 ^ q * θ) * ENNReal.ofReal (u ^ q * (B : ℝ) ^ q * M) +
                ENNReal.ofReal (4 ^ q * (M / θ ^ (q - 1))) := by gcongr
          _ = ENNReal.ofReal ((1 + 4 ^ q * θ) * (u ^ q * (B : ℝ) ^ q * M) + 4 ^ q * (M / θ ^ (q - 1))) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          _ ≤ ENNReal.ofReal (u ^ q * ((B + 1 : ℕ) : ℝ) ^ q * M) := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [Nat.cast_add, Nat.cast_one]
              exact batchMom_arith hq hB1 hM0
  -- back to integrals
  have hfin := key B
  have hmeas : AEStronglyMeasurable (fun W : Fin B → α => ‖∑ i, Y (W i)‖ ^ (2 * q)) (Measure.pi fun _ => ν) :=
    ((Finset.measurable_sum _ fun i _ => hYm.comp (measurable_pi_apply i)).norm.pow_const _).aestronglyMeasurable
  have hint : Integrable (fun W : Fin B → α => ‖∑ i, Y (W i)‖ ^ (2 * q)) (Measure.pi fun _ => ν) := by
    refine ⟨hmeas, ?_⟩
    unfold HasFiniteIntegral
    have e : ∀ W : Fin B → α, ‖‖∑ i, Y (W i)‖ ^ (2 * q)‖ₑ = ENNReal.ofReal (‖∑ i, Y (W i)‖ ^ (2 * q)) := fun W =>
      Real.eNorm_of_nonneg (by positivity)
    simp only [e]
    exact hfin.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun W => by positivity) hmeas]
  have hX : 0 ≤ u ^ q * (B : ℝ) ^ q * M := by positivity
  calc (∫⁻ W, ENNReal.ofReal (‖∑ i, Y (W i)‖ ^ (2 * q)) ∂(Measure.pi fun _ => ν)).toReal
      ≤ (ENNReal.ofReal (u ^ q * (B : ℝ) ^ q * M)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin
    _ = cBatch q * (B : ℝ) ^ q * M := by rw [ENNReal.toReal_ofReal hX]; rfl

end Batch

end BcoDim.Stage.Mom
