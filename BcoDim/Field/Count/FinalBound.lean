/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Count.FinalStage
public import BcoDim.Count.FinalBound
public import BcoDim.Lib.Bandit.Field.Calculus

@[expose] public section

/-!
# The final stage of Lemma 4.6 of the paper against a random oracle: one pair, in mean over the oracle

Field port of BcoDim/Count/FinalBound.lean. The loss `φ` is the mean of a random oracle `O` centred at `φ` with proxy
`1` (`O.Centred φ 1`) in place of `Nz ∈ noiseN3`. The expectations over the noise sequence become expectations over
the parameter sequence `O.seqLaw`. A pair reads at `pt 0` and `pt 1`, and its history `fixedHistF O pt 2 (q, W) θ` is
the N3 history `fixedHist φ pt 2 (q, W) z` at the centred observations `z = readNoiseF φ (fun u => pt u (q, W)) θ`
(`fixedHistF_eq_fixedHist`). The pointwise algebra of N3 (`path_bound`, `expand_est`) therefore applies unchanged, and
only the integrals change.

* `lintegral_olawF_pairM`, `lintegral_olawF_pairM_congr`: the law of one pair against `O`;
* `pair_R_nonnegF`: the quadratic of one pair is nonnegative for every direction `W`;
* `noise_boundF`: one pair in mean over the parameters, for a fixed direction `W`;
* `pair_coreF`: `F_c(z) - ψ⋆ + E A(z') ≤ A(z) + F_c(w) - ψ⋆ + ηV/2` for `w ∈ B(c, ρ)`;
* `pairM_ecostF`: the expected bill of a pair is `2(f̂(z) - ψ⋆)`, whatever the oracle.

The declarations of FinalBound.lean that do not read the noise (`Fobj`, `FinPar.Apot`, `finV`, `FinHyp` and its
lemmas, `path_bound`, `expand_est`, `measurable_potOn`) are used by name from that module.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Count

open BcoDim BcoDim.Stage

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

variable {P : OctParams} {F : FinPar} {φ : E → ℝ} {ψs L : ℝ}

/-- The history of a fixed schedule read through the oracle: round `u < n` observes `O.ev (θ u) (pt u p)`, which is
`φ (pt u p)` plus the centred noise `readNoiseF`. Hence it is the N3 history `fixedHist` at that noise. -/
lemma fixedHistF_eq_fixedHist {X κ : Type} [MeasurableSpace X] {O : ROracle X} (φ : X → ℝ) (pt : ℕ → κ → X)
    (n : ℕ) (p : κ) (θ : ℕ → O.Θ) :
    fixedHistF O pt n p θ = fixedHist φ pt n p (readNoiseF φ (fun u => pt u p) θ) := by
  funext u
  simp only [fixedHistF, fixedHist, readNoiseF]
  split_ifs <;> ring

/-- The law of one pair against the oracle `O`: the mean over the direction `W` of the mean over the parameters of
the state the pair reaches. -/
lemma lintegral_olawF_pairM (O : ROracle E) (q : FinSt E) {G : FinSt E → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y, G y ∂((pairM F P).olawF O q) =
      ∫⁻ W, ∫⁻ θ, G (F.upd P (q, W) (fixedHistF O (fun t => FinPar.pt P t) 2 (q, W) θ)) ∂O.seqLaw
        ∂stdGaussian E := by
  unfold pairM
  exact Machine.lintegral_olawF_fixedRead _ _ _ _ q hG

lemma lintegral_olawF_pairM_congr (O : ROracle E) (q : FinSt E) {G₁ G₂ : FinSt E → ℝ≥0∞}
    (h₁ : Measurable G₁) (h₂ : Measurable G₂) (h : ∀ W H, G₁ (F.upd P (q, W) H) = G₂ (F.upd P (q, W) H)) :
    ∫⁻ y, G₁ y ∂((pairM F P).olawF O q) = ∫⁻ y, G₂ y ∂((pairM F P).olawF O q) := by
  rw [lintegral_olawF_pairM O q h₁, lintegral_olawF_pairM O q h₂]
  simp_rw [h]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The quadratic of one pair, `A(z) - ⟪pe, z - w⟫ + (η/2)‖pe‖² + (η/2)(κ²/2)‖W‖²`, is nonnegative: by Cauchy-Schwarz
and `⟪pe, d⟫ ≤ ‖pe‖‖d‖ ≤ (η/2)‖pe‖² + ‖d‖²/(2η)`. -/
lemma pair_R_nonnegF (H : FinHyp P F φ ψs L) (q : FinSt E) (W w : E) :
    0 ≤ ‖q.2.1 - w‖ ^ 2 / (2 * F.η) + F.lam / 2 * ‖w - q.1‖ ^ 2 - ⟪pairEst P φ q.2.1 W, q.2.1 - w⟫ +
      F.η / 2 * ‖pairEst P φ q.2.1 W‖ ^ 2 + F.η / 2 * (P.κ ^ 2 / 2) * ‖W‖ ^ 2 := by
  have hη := H.η_pos
  have hη0 : F.η ≠ 0 := hη.ne'
  have hl := H.lam_nonneg
  have hc : ⟪pairEst P φ q.2.1 W, q.2.1 - w⟫ ≤ ‖pairEst P φ q.2.1 W‖ * ‖q.2.1 - w‖ :=
    real_inner_le_norm _ _
  have key : 0 ≤ F.η / 2 * ‖pairEst P φ q.2.1 W‖ ^ 2 + ‖q.2.1 - w‖ ^ 2 / (2 * F.η) -
      ‖pairEst P φ q.2.1 W‖ * ‖q.2.1 - w‖ := by
    have e : F.η / 2 * ‖pairEst P φ q.2.1 W‖ ^ 2 + ‖q.2.1 - w‖ ^ 2 / (2 * F.η) -
        ‖pairEst P φ q.2.1 W‖ * ‖q.2.1 - w‖ =
        (F.η * ‖pairEst P φ q.2.1 W‖ - ‖q.2.1 - w‖) ^ 2 / (2 * F.η) := by
      field_simp
      ring
    rw [e]
    positivity
  have h1 : 0 ≤ F.lam / 2 * ‖w - q.1‖ ^ 2 := by positivity
  have h2 : 0 ≤ F.η / 2 * (P.κ ^ 2 / 2) * ‖W‖ ^ 2 := by positivity
  linarith

/-- One pair in mean over the parameters of an oracle centred at `φ` with proxy `1`, for a fixed direction `W`: the
bound of `noise_boundN` with the noise sequence of N3 replaced by the centred observations of the oracle. -/
lemma noise_boundF {O : ROracle E} (H : FinHyp P F φ ψs L) (hO : O.Centred φ 1) (q : FinSt E) (W : E) {w : E}
    (hw : ‖w - q.1‖ ≤ F.ρ) :
    ∫⁻ θ, ENNReal.ofReal (F.Apot w (F.upd P (q, W) (fixedHistF O (fun t => FinPar.pt P t) 2 (q, W) θ)))
        ∂O.seqLaw ≤
      ENNReal.ofReal (‖q.2.1 - w‖ ^ 2 / (2 * F.η) + F.lam / 2 * ‖w - q.1‖ ^ 2 -
        ⟪pairEst P φ q.2.1 W, q.2.1 - w⟫ + F.η / 2 * ‖pairEst P φ q.2.1 W‖ ^ 2 +
          F.η / 2 * (P.κ ^ 2 / 2) * ‖W‖ ^ 2) := by
  set K := ‖q.2.1 - w‖ ^ 2 / (2 * F.η) + F.lam / 2 * ‖w - q.1‖ ^ 2 with hK
  set pe := pairEst P φ q.2.1 W with hpe
  set d := q.2.1 - w with hd
  set a := K - ⟪pe, d⟫ + F.η / 2 * ‖pe‖ ^ 2 with ha
  set b := -(P.κ / 2 * ⟪W, d⟫) + F.η * (P.κ / 2) * ⟪pe, W⟫ with hb
  set g := F.η / 2 * (P.κ / 2) ^ 2 * ‖W‖ ^ 2 with hg
  have hpt : ∀ z : ℕ → ℝ, F.Apot w (F.upd P (q, W) (fixedHist φ (fun t => FinPar.pt P t) 2 (q, W) z)) ≤
      a + b * (z 0 - z 1) + g * (z 0 - z 1) ^ 2 := fun z =>
    (path_bound H q W z hw).trans_eq (expand_est pe W d F.η (P.κ / 2) (z 0 - z 1) K)
  set Q : (ℕ → O.Θ) → ℝ := fun θ => a + b * (readNoiseF φ (fun u => FinPar.pt P u (q, W)) θ 0 -
    readNoiseF φ (fun u => FinPar.pt P u (q, W)) θ 1) + g * (readNoiseF φ (fun u => FinPar.pt P u (q, W)) θ 0 -
    readNoiseF φ (fun u => FinPar.pt P u (q, W)) θ 1) ^ 2 with hQ
  have hpt' : ∀ θ : ℕ → O.Θ,
      F.Apot w (F.upd P (q, W) (fixedHistF O (fun t => FinPar.pt P t) 2 (q, W) θ)) ≤ Q θ := by
    intro θ
    rw [fixedHistF_eq_fixedHist]
    exact hpt (readNoiseF φ (fun u => FinPar.pt P u (q, W)) θ)
  have hg0 : 0 ≤ g := by rw [hg]; have := H.η_pos; positivity
  have hnn : ∀ θ, 0 ≤ Q θ := fun θ => (H.Apot_nonneg w _).trans (hpt' θ)
  have hi : Integrable Q O.seqLaw :=
    integrable_noiseOf_quadF hO (fun u => FinPar.pt P u (q, W)) a b g
  have hint : ∫ θ, Q θ ∂O.seqLaw ≤ a + 2 * g :=
    integral_noiseOf_quad_leF hO (fun u => FinPar.pt P u (q, W)) a b hg0
  have hfin : a + 2 * g = K - ⟪pe, d⟫ + F.η / 2 * ‖pe‖ ^ 2 + F.η / 2 * (P.κ ^ 2 / 2) * ‖W‖ ^ 2 := by
    rw [ha, hg]; ring
  calc ∫⁻ θ, ENNReal.ofReal (F.Apot w (F.upd P (q, W) (fixedHistF O (fun t => FinPar.pt P t) 2 (q, W) θ)))
        ∂O.seqLaw ≤ ∫⁻ θ, ENNReal.ofReal (Q θ) ∂O.seqLaw :=
        lintegral_mono fun θ => ENNReal.ofReal_le_ofReal (hpt' θ)
    _ = ENNReal.ofReal (∫ θ, Q θ ∂O.seqLaw) :=
        (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnn)).symm
    _ ≤ ENNReal.ofReal (a + 2 * g) := ENNReal.ofReal_le_ofReal hint
    _ = _ := by rw [hfin]

/-- One pair in mean under the parameters of an oracle centred at `φ` with proxy `1`:
`F_c(z) - ψ⋆ + E A(z') ≤ A(z) + F_c(w) - ψ⋆ + ηV/2` for `w ∈ B(c, ρ)`. -/
theorem pair_coreF (H : FinHyp P F φ ψs L) {O : ROracle E} (hO : O.Centred φ 1) (q : FinSt E) {w : E}
    (hw : ‖w - q.1‖ ≤ F.ρ) :
    ENNReal.ofReal (Fobj P φ F.lam q.1 q.2.1 - ψs) + ∫⁻ y, ENNReal.ofReal (F.Apot w y) ∂((pairM F P).olawF O q) ≤
      ENNReal.ofReal (F.Apot w q) + ENNReal.ofReal (Fobj P φ F.lam q.1 w - ψs + F.η / 2 * finV E P L) := by
  obtain ⟨hpi, hpe2⟩ := H.pe_second q.2.1
  have hpe := integrable_pairEst P H.L_pos.le H.lip q.2.1
  have hW2 : Integrable (fun W : E => ‖W‖ ^ 2) (stdGaussian E) := integrable_norm_pow_std 2
  set K := ‖q.2.1 - w‖ ^ 2 / (2 * F.η) + F.lam / 2 * ‖w - q.1‖ ^ 2 with hK
  set R : E → ℝ := fun W => K - ⟪pairEst P φ q.2.1 W, q.2.1 - w⟫ + F.η / 2 * ‖pairEst P φ q.2.1 W‖ ^ 2 +
    F.η / 2 * (P.κ ^ 2 / 2) * ‖W‖ ^ 2 with hR
  have hRi : Integrable R (stdGaussian E) :=
    (((integrable_const K).sub (hpe.inner_const _)).add (hpi.const_mul _)).add (hW2.const_mul _)
  have hRnn : ∀ W, 0 ≤ R W := fun W => pair_R_nonnegF H q W w
  have hin : ∫ W, ⟪pairEst P φ q.2.1 W, q.2.1 - w⟫ ∂stdGaussian E = ⟪steinGrad φ P.s q.2.1, q.2.1 - w⟫ := by
    have e : (fun W => ⟪pairEst P φ q.2.1 W, q.2.1 - w⟫) = fun W => ⟪q.2.1 - w, pairEst P φ q.2.1 W⟫ :=
      funext fun W => real_inner_comm _ _
    rw [e, integral_inner hpe, integral_pairEst P H.L_pos.le H.lip, real_inner_comm]
  have hRint : ∫ W, R W ∂stdGaussian E = K - ⟪steinGrad φ P.s q.2.1, q.2.1 - w⟫ +
      F.η / 2 * ∫ W, ‖pairEst P φ q.2.1 W‖ ^ 2 ∂stdGaussian E +
        F.η / 2 * (P.κ ^ 2 / 2) * Module.finrank ℝ E := by
    have hA1 : Integrable (fun W => K - ⟪pairEst P φ q.2.1 W, q.2.1 - w⟫) (stdGaussian E) :=
      (integrable_const K).sub (hpe.inner_const _)
    have hA2 : Integrable (fun W => K - ⟪pairEst P φ q.2.1 W, q.2.1 - w⟫ +
        F.η / 2 * ‖pairEst P φ q.2.1 W‖ ^ 2) (stdGaussian E) := hA1.add (hpi.const_mul _)
    rw [hR]
    beta_reduce
    rw [integral_add hA2 (hW2.const_mul _), integral_add hA1 (hpi.const_mul _),
      integral_sub (integrable_const K) (hpe.inner_const _), integral_const, probReal_univ, one_smul, hin,
      integral_const_mul, integral_const_mul, integral_norm_sq_std]
  have hconv := smoothed_sub_le_inner H.L_pos.le H.lip H.convex H.s_pos q.2.1 w
  have hRle : ∫ W, R W ∂stdGaussian E ≤ K - (smoothed φ P.s q.2.1 - smoothed φ P.s w) + F.η / 2 * finV E P L := by
    rw [hRint]
    unfold finV
    have hη := H.η_pos
    nlinarith [mul_le_mul_of_nonneg_left hpe2 (by positivity : (0 : ℝ) ≤ F.η / 2)]
  have hbound : ∫⁻ y, ENNReal.ofReal (F.Apot w y) ∂((pairM F P).olawF O q) ≤
      ENNReal.ofReal (∫ W, R W ∂stdGaussian E) := by
    rw [lintegral_olawF_pairM O q (G := fun y => ENNReal.ofReal (F.Apot w y))
        (ENNReal.measurable_ofReal.comp (H.measurable_Apot w)),
      ofReal_integral_eq_lintegral_ofReal hRi (Eventually.of_forall hRnn)]
    exact lintegral_mono fun W => noise_boundF H hO q W hw
  have h0 : 0 ≤ Fobj P φ F.lam q.1 q.2.1 - ψs := sub_nonneg.2 (H.lower_Fobj _ _)
  have h1 : 0 ≤ ∫ W, R W ∂stdGaussian E := integral_nonneg hRnn
  calc ENNReal.ofReal (Fobj P φ F.lam q.1 q.2.1 - ψs) + ∫⁻ y, ENNReal.ofReal (F.Apot w y) ∂((pairM F P).olawF O q)
      ≤ ENNReal.ofReal (Fobj P φ F.lam q.1 q.2.1 - ψs) + ENNReal.ofReal (∫ W, R W ∂stdGaussian E) :=
        add_le_add le_rfl hbound
    _ = ENNReal.ofReal (Fobj P φ F.lam q.1 q.2.1 - ψs + ∫ W, R W ∂stdGaussian E) :=
        (ENNReal.ofReal_add h0 h1).symm
    _ ≤ ENNReal.ofReal (F.Apot w q + (Fobj P φ F.lam q.1 w - ψs + F.η / 2 * finV E P L)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        unfold Fobj FinPar.Apot
        rw [hK] at hRle
        linarith
    _ ≤ _ := ENNReal.ofReal_add_le

/-- The expected bill of a pair is `2(f̂(z) - ψ⋆)`, whatever the oracle: the bill of the plays does not depend on the
observations. -/
theorem pairM_ecostF (H : FinHyp P F φ ψs L) (O : ROracle E) (q : FinSt E) :
    (pairM F P).ecostF O (octBill φ ψs) q = ENNReal.ofReal (2 * (smoothed φ P.s q.2.1 - ψs)) := by
  have hbm : Measurable (octBill φ ψs) :=
    ENNReal.measurable_ofReal.comp (H.measurable_φ.sub_const _)
  have hi1 := integrable_comp_affine H.L_pos.le H.lip q.2.1 P.s
  have hi2 : Integrable (fun w => φ (q.2.1 - P.s • w)) (stdGaussian E) := by
    have := integrable_comp_affine H.L_pos.le H.lip q.2.1 (-P.s)
    simpa only [neg_smul, ← sub_eq_add_neg] using this
  have hneg : ∫ w, φ (q.2.1 - P.s • w) ∂stdGaussian E = smoothed φ P.s q.2.1 := by
    have := integral_neg_eq (fun w : E => φ (q.2.1 + P.s • w))
    simp only [smul_neg, ← sub_eq_add_neg] at this
    exact this
  have hnn : ∀ W : E, 0 ≤ (φ (q.2.1 + P.s • W) - ψs) + (φ (q.2.1 - P.s • W) - ψs) := fun W =>
    add_nonneg (sub_nonneg.2 (H.lower _)) (sub_nonneg.2 (H.lower _))
  have hpt : ∀ W : E, ∑ t ∈ Finset.range 2, octBill φ ψs (FinPar.pt P t (q, W)) =
      ENNReal.ofReal ((φ (q.2.1 + P.s • W) - ψs) + (φ (q.2.1 - P.s • W) - ψs)) := fun W => by
    rw [Finset.sum_range_succ, Finset.sum_range_one,
      ENNReal.ofReal_add (sub_nonneg.2 (H.lower _)) (sub_nonneg.2 (H.lower _))]
    simp only [FinPar.pt, octBill, ↓reduceIte, one_ne_zero]
  unfold pairM
  rw [Machine.fixedRead_ecostF _ _ _ _ hbm]
  simp_rw [hpt]
  have hj1 : Integrable (fun W => φ (q.2.1 + P.s • W) - ψs) (stdGaussian E) := hi1.sub (integrable_const ψs)
  have hj2 : Integrable (fun W => φ (q.2.1 - P.s • W) - ψs) (stdGaussian E) := hi2.sub (integrable_const ψs)
  have hj : Integrable (fun W => (φ (q.2.1 + P.s • W) - ψs) + (φ (q.2.1 - P.s • W) - ψs)) (stdGaussian E) :=
    hj1.add hj2
  rw [← ofReal_integral_eq_lintegral_ofReal hj (Eventually.of_forall hnn)]
  congr 1
  rw [integral_add hj1 hj2,
    integral_sub hi1 (integrable_const ψs), integral_sub hi2 (integrable_const ψs), hneg, integral_const,
    probReal_univ, one_smul]
  have hs : ∫ w, φ (q.2.1 + P.s • w) ∂stdGaussian E = smoothed φ P.s q.2.1 := rfl
  rw [hs]
  ring

end BcoDim.Count
