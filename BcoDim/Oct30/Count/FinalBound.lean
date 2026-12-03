/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.FinalStage
public import BcoDim.Oct30.Model.N3.Calculus
public import BcoDim.Oct30.Stage.AntiConc.Lemma

@[expose] public section

/-!
# The final stage of Lemma 5.7 of the paper: its value and its bill

The analysis of the machine `finalM` of FinalStage.lean, for a loss `φ` that is convex, `L`-Lipschitz and at least
`ψ⋆` (`FinHyp`), with `F_c = Fobj P φ λ c`, `A(q) = ‖z - w‖²/(2η) + (λ/2)‖z - c‖²` (`FinPar.Apot`) and
`V = (17 n/2 + 1) L² + κ² n/2` (`finV`).

* one pair in mean, `F_c(z) - ψ⋆ + E A(z') ≤ A(z) + F_c(w) - ψ⋆ + ηV/2` for `w ∈ B(c, ρ)`.
* the expected bill of a pair is `2(f̂(z) - ψ⋆)`.
* the two potentials of the iteration, `j (F_c(m) - ψ⋆) + A(z)` with bill `0`, and
  `2 A(z)` with the bill of the plays, each raised by at most the constant `F_c(w) - ψ⋆ + ηV/2` (twice it for the
  bill) per pair; the indices count the pairs left (`PotLe.iterM_idx`), and `potOn` restricts them to the states of a
  run from `c`.
* the value bound `E F_c(m_T) - ψ⋆ ≤ F_c(w) - ψ⋆ + ‖c - w‖²/(2ηT) + ηV/2`; the expected bill is at
  most `‖c - w‖²/η + T (2(F_c(w) - ψ⋆) + ηV)`; both for every `w ∈ B(c, ρ)`.

Under the noise class of Lemma 2.1 of the paper: the same bound for every noise sequence of the class (through
`integral_noiseOf_quad_le`) and `pairM_ecostN` (the bill of a pair does not depend on the noise); the statements
above are their Gaussian cases.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Oct30.Count

open BcoDim.Oct30 BcoDim.Oct30.Stage

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The objective of the final stage at the centre `c`, `F_c(x) = f̂(x) + (λ/2)‖x - c‖²`. -/
noncomputable def Fobj (P : OctParams) (φ : E → ℝ) (lam : ℝ) (c x : E) : ℝ :=
  smoothed φ P.s x + lam / 2 * ‖x - c‖ ^ 2

/-- The distance part of the potential, `A(c, z, m, j) = ‖z - w‖²/(2η) + (λ/2)‖z - c‖²`. -/
noncomputable def FinPar.Apot (F : FinPar) (w : E) (q : FinSt E) : ℝ :=
  ‖q.2.1 - w‖ ^ 2 / (2 * F.η) + F.lam / 2 * ‖q.2.1 - q.1‖ ^ 2

/-- The second moment of the estimate of a pair, `V = (17 n/2 + 1) L² + κ² n/2`. -/
noncomputable def finV (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P : OctParams) (L : ℝ) : ℝ :=
  (17 / 2 * Module.finrank ℝ E + 1) * L ^ 2 + P.κ ^ 2 * Module.finrank ℝ E / 2

/-- The hypotheses of the final stage: `φ` convex, `L`-Lipschitz (`L > 0`) and at least `ψs`; `s > 0`; `n ≥ 1`;
`η > 0`, `λ ≥ 0`, `ρ > 0`. -/
structure FinHyp (P : OctParams) (F : FinPar) (φ : E → ℝ) (ψs L : ℝ) : Prop where
  lip : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖
  L_pos : 0 < L
  convex : ConvexOn ℝ Set.univ φ
  lower : ∀ y, ψs ≤ φ y
  s_pos : 0 < P.s
  dim : 1 ≤ Module.finrank ℝ E
  η_pos : 0 < F.η
  lam_nonneg : 0 ≤ F.lam
  ρ_pos : 0 < F.ρ

lemma measurable_potOn {ι : Type} [MeasurableSpace ι] {A : Set ι} (hA : MeasurableSet A) {Ψ : ι → ℝ≥0∞}
    (hΨ : Measurable Ψ) : Measurable (potOn A Ψ) := by
  unfold potOn
  exact Measurable.ite hA hΨ measurable_const

/-- The expansion of the estimate with its noise part: with `ĝ = pe + (k t) W`,
`K - ⟪ĝ, d⟫ + (η/2)‖ĝ‖² = (K - ⟪pe, d⟫ + (η/2)‖pe‖²) + (-k⟪W, d⟫ + ηk⟪pe, W⟫) t + ((η/2) k² ‖W‖²) t²`. -/
lemma expand_est (pe W d : E) (η k t K : ℝ) :
    K - ⟪pe + (k * t) • W, d⟫ + η / 2 * ‖pe + (k * t) • W‖ ^ 2 =
      (K - ⟪pe, d⟫ + η / 2 * ‖pe‖ ^ 2) + (-(k * ⟪W, d⟫) + η * k * ⟪pe, W⟫) * t +
        (η / 2 * k ^ 2 * ‖W‖ ^ 2) * t ^ 2 := by
  rw [inner_add_left, real_inner_smul_left, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

variable {P : OctParams} {F : FinPar} {φ : E → ℝ} {ψs L : ℝ}

namespace FinHyp

variable (H : FinHyp P F φ ψs L)
include H

lemma measurable_φ : Measurable φ := (continuous_of_lip H.lip).measurable

lemma continuous_smoothed : Continuous (smoothed φ P.s) :=
  continuous_of_lip (lip_smoothed H.L_pos.le H.lip P.s)

lemma lower_smoothed (x : E) : ψs ≤ smoothed φ P.s x := by
  have h := integral_mono (integrable_const ψs) (integrable_comp_affine H.L_pos.le H.lip x P.s)
    (fun w => H.lower (x + P.s • w))
  rwa [integral_const, probReal_univ, one_smul] at h

/-- Jensen for the symmetric Gaussian: `φ ≤ f̂`. -/
lemma self_le_smoothed (x : E) : φ x ≤ smoothed φ P.s x := by
  have hi1 := integrable_comp_affine H.L_pos.le H.lip x P.s
  have hi2 : Integrable (fun w => φ (x - P.s • w)) (stdGaussian E) := by
    have := integrable_comp_affine H.L_pos.le H.lip x (-P.s)
    simpa only [neg_smul, ← sub_eq_add_neg] using this
  have hneg : ∫ w, φ (x - P.s • w) ∂stdGaussian E = smoothed φ P.s x := by
    have := integral_neg_eq (fun w : E => φ (x + P.s • w))
    simp only [smul_neg, ← sub_eq_add_neg] at this
    exact this
  have hpt : ∀ w, φ x ≤ (φ (x + P.s • w) + φ (x - P.s • w)) / 2 := fun w => by
    have h := H.convex.2 (Set.mem_univ (x + P.s • w)) (Set.mem_univ (x - P.s • w))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have e : (1 / 2 : ℝ) • (x + P.s • w) + (1 / 2 : ℝ) • (x - P.s • w) = x := by
      rw [smul_add, smul_sub, add_add_sub_cancel, ← add_smul]; norm_num
    rw [e, smul_eq_mul, smul_eq_mul] at h
    linarith
  have hsum : Integrable (fun w => (φ (x + P.s • w) + φ (x - P.s • w)) / 2) (stdGaussian E) :=
    (hi1.add hi2).div_const 2
  have h := integral_mono (integrable_const (φ x)) hsum hpt
  rw [integral_const, probReal_univ, one_smul, integral_div, integral_add hi1 hi2, hneg] at h
  have hs : ∫ w, φ (x + P.s • w) ∂stdGaussian E = smoothed φ P.s x := rfl
  rw [hs] at h
  linarith

lemma lower_Fobj (c x : E) : ψs ≤ Fobj P φ F.lam c x := by
  have := H.lower_smoothed x
  have := H.lam_nonneg
  unfold Fobj
  nlinarith [sq_nonneg ‖x - c‖]

lemma smoothed_le_Fobj (c x : E) : smoothed φ P.s x ≤ Fobj P φ F.lam c x := by
  have := H.lam_nonneg
  unfold Fobj
  nlinarith [sq_nonneg ‖x - c‖]

lemma continuous_Fobj : Continuous fun p : E × E => Fobj P φ F.lam p.1 p.2 := by
  unfold Fobj
  exact (H.continuous_smoothed.comp continuous_snd).add
    (continuous_const.mul ((continuous_snd.sub continuous_fst).norm.pow 2))

lemma Fobj_combo {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (c x y : E) :
    Fobj P φ F.lam c (a • x + b • y) ≤ a * Fobj P φ F.lam c x + b * Fobj P φ F.lam c y := by
  have h1 := (convexOn_smoothed H.L_pos.le H.lip H.convex P.s).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have h2 := norm_sq_combo_le ha hb hab x y c
  simp only [smul_eq_mul] at h1
  have hl : 0 ≤ F.lam / 2 := by linarith [H.lam_nonneg]
  unfold Fobj
  nlinarith [mul_le_mul_of_nonneg_left h2 hl]

/-- The mean of the points played: `(j + 1)(F_c(m') - ψ⋆) ≤ j (F_c(m) - ψ⋆) + F_c(z) - ψ⋆`. -/
lemma Fobj_mean (c m z : E) (j : ℕ) :
    ((j : ℝ) + 1) * (Fobj P φ F.lam c (((j : ℝ) / (j + 1)) • m + (1 / ((j : ℝ) + 1)) • z) - ψs) ≤
      j * (Fobj P φ F.lam c m - ψs) + (Fobj P φ F.lam c z - ψs) := by
  have hj : (0 : ℝ) < j + 1 := by positivity
  have hab : (j : ℝ) / (j + 1) + 1 / ((j : ℝ) + 1) = 1 := by field_simp
  have h := H.Fobj_combo (div_nonneg (Nat.cast_nonneg j) hj.le) (div_nonneg zero_le_one hj.le) hab c m z
  have h' := mul_le_mul_of_nonneg_left h hj.le
  have e : ((j : ℝ) + 1) * ((j : ℝ) / (j + 1) * Fobj P φ F.lam c m + 1 / ((j : ℝ) + 1) * Fobj P φ F.lam c z) =
      j * Fobj P φ F.lam c m + Fobj P φ F.lam c z := by
    field_simp
  rw [e] at h'
  nlinarith [h']

lemma Apot_nonneg (w : E) (q : FinSt E) : 0 ≤ F.Apot w q := by
  unfold FinPar.Apot
  have := H.η_pos
  have := H.lam_nonneg
  positivity

lemma measurable_Apot (w : E) : Measurable (F.Apot w : FinSt E → ℝ) := by
  unfold FinPar.Apot
  fun_prop

/-- The second moment of the antithetic estimate: `E ‖pe‖² = E ‖pe - ∇f̂‖² + ‖∇f̂‖² ≤ (17 n/2 + 1) L²`. -/
lemma pe_second (z : E) :
    Integrable (fun W => ‖pairEst P φ z W‖ ^ 2) (stdGaussian E) ∧
      ∫ W, ‖pairEst P φ z W‖ ^ 2 ∂stdGaussian E ≤ (17 / 2 * Module.finrank ℝ E + 1) * L ^ 2 := by
  obtain ⟨hi, hle⟩ := integral_norm_sub_pairEst_le P H.L_pos H.lip H.s_pos H.dim z
  have hpe := integrable_pairEst P H.L_pos.le H.lip z
  have hm := integral_pairEst P H.L_pos.le H.lip z
  set sg := steinGrad φ P.s z
  have hpt : ∀ W, ‖pairEst P φ z W‖ ^ 2 =
      ‖pairEst P φ z W - sg‖ ^ 2 + (2 * ⟪sg, pairEst P φ z W⟫ - ‖sg‖ ^ 2) := fun W => by
    rw [norm_sub_sq_real, real_inner_comm]; ring
  have hin : Integrable (fun W => ⟪sg, pairEst P φ z W⟫) (stdGaussian E) := hpe.const_inner sg
  have hC : Integrable (fun W => 2 * ⟪sg, pairEst P φ z W⟫) (stdGaussian E) := hin.const_mul 2
  have hB : Integrable (fun W => 2 * ⟪sg, pairEst P φ z W⟫ - ‖sg‖ ^ 2) (stdGaussian E) :=
    hC.sub (integrable_const _)
  have hi2 : Integrable (fun W => ‖pairEst P φ z W - sg‖ ^ 2 + (2 * ⟪sg, pairEst P φ z W⟫ - ‖sg‖ ^ 2))
      (stdGaussian E) := hi.add hB
  refine ⟨hi2.congr (Eventually.of_forall fun W => (hpt W).symm), ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_add hi hB,
    integral_sub hC (integrable_const _), integral_const_mul, integral_inner hpe sg, hm,
    real_inner_self_eq_norm_sq, integral_const, probReal_univ, one_smul]
  have hg2 : ‖sg‖ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_steinGrad_le H.L_pos.le H.lip H.s_pos z) 2
  nlinarith [hle, hg2]

end FinHyp

/-! ### One pair -/

section Pair

lemma est_hist (q : FinSt E) (W : E) (ζ : ℕ → ℝ) :
    FinPar.est P (q, W) (fixedHist φ (fun t => FinPar.pt P t) 2 (q, W) ζ) =
      pairEst P φ q.2.1 W + (P.κ / 2 * (ζ 0 - ζ 1)) • W := by
  have h0 : (0 : ℕ) < 2 := by norm_num
  have h1 : (1 : ℕ) < 2 := by norm_num
  simp only [FinPar.est, fixedHist, FinPar.pt, pairEst, h0, h1, ↓reduceIte, one_ne_zero]
  rw [← add_smul]
  congr 1
  ring

lemma lintegral_olawN_pairM (hφ : Measurable φ) (Nz : NoiseSeq) (q : FinSt E) {G : FinSt E → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ y, G y ∂((pairM F P).olawN Nz φ q) =
      ∫⁻ W, ∫⁻ ζ, G (F.upd P (q, W) (fixedHist φ (fun t => FinPar.pt P t) 2 (q, W) ζ)) ∂noiseOf Nz
        ∂stdGaussian E := by
  unfold pairM
  exact Machine.lintegral_olawN_fixedRead (N := Nz) _ _ _ _ hφ q hG

lemma lintegral_olawN_pairM_congr (hφ : Measurable φ) (Nz : NoiseSeq) (q : FinSt E) {G₁ G₂ : FinSt E → ℝ≥0∞}
    (h₁ : Measurable G₁) (h₂ : Measurable G₂) (h : ∀ W H, G₁ (F.upd P (q, W) H) = G₂ (F.upd P (q, W) H)) :
    ∫⁻ y, G₁ y ∂((pairM F P).olawN Nz φ q) = ∫⁻ y, G₂ y ∂((pairM F P).olawN Nz φ q) := by
  rw [lintegral_olawN_pairM hφ Nz q h₁, lintegral_olawN_pairM hφ Nz q h₂]
  simp_rw [h]

variable (H : FinHyp P F φ ψs L)
include H

/-- One pair on every path, through `prox_step`. -/
lemma path_bound (q : FinSt E) (W : E) (ζ : ℕ → ℝ) {w : E} (hw : ‖w - q.1‖ ≤ F.ρ) :
    F.Apot w (F.upd P (q, W) (fixedHist φ (fun t => FinPar.pt P t) 2 (q, W) ζ)) ≤
      (‖q.2.1 - w‖ ^ 2 / (2 * F.η) + F.lam / 2 * ‖w - q.1‖ ^ 2) -
        ⟪pairEst P φ q.2.1 W + (P.κ / 2 * (ζ 0 - ζ 1)) • W, q.2.1 - w⟫ +
          F.η / 2 * ‖pairEst P φ q.2.1 W + (P.κ / 2 * (ζ 0 - ζ 1)) • W‖ ^ 2 := by
  simp only [FinPar.Apot, FinPar.upd, FinPar.next]
  rw [est_hist]
  exact prox_step H.η_pos H.lam_nonneg H.ρ_pos hw _ _

/-- One pair in mean over the noise, for a fixed direction `W`. -/
lemma noise_bound (q : FinSt E) (W : E) {w : E} (hw : ‖w - q.1‖ ≤ F.ρ) :
    0 ≤ ‖q.2.1 - w‖ ^ 2 / (2 * F.η) + F.lam / 2 * ‖w - q.1‖ ^ 2 - ⟪pairEst P φ q.2.1 W, q.2.1 - w⟫ +
        F.η / 2 * ‖pairEst P φ q.2.1 W‖ ^ 2 + F.η / 2 * (P.κ ^ 2 / 2) * ‖W‖ ^ 2 ∧
    ∫⁻ ζ, ENNReal.ofReal (F.Apot w (F.upd P (q, W) (fixedHist φ (fun t => FinPar.pt P t) 2 (q, W) ζ))) ∂noise ≤
      ENNReal.ofReal (‖q.2.1 - w‖ ^ 2 / (2 * F.η) + F.lam / 2 * ‖w - q.1‖ ^ 2 -
        ⟪pairEst P φ q.2.1 W, q.2.1 - w⟫ + F.η / 2 * ‖pairEst P φ q.2.1 W‖ ^ 2 +
          F.η / 2 * (P.κ ^ 2 / 2) * ‖W‖ ^ 2) := by
  set K := ‖q.2.1 - w‖ ^ 2 / (2 * F.η) + F.lam / 2 * ‖w - q.1‖ ^ 2 with hK
  set pe := pairEst P φ q.2.1 W with hpe
  set d := q.2.1 - w with hd
  set a := K - ⟪pe, d⟫ + F.η / 2 * ‖pe‖ ^ 2 with ha
  set b := -(P.κ / 2 * ⟪W, d⟫) + F.η * (P.κ / 2) * ⟪pe, W⟫ with hb
  set g := F.η / 2 * (P.κ / 2) ^ 2 * ‖W‖ ^ 2 with hg
  have hpt : ∀ ζ : ℕ → ℝ, F.Apot w (F.upd P (q, W) (fixedHist φ (fun t => FinPar.pt P t) 2 (q, W) ζ)) ≤
      a + b * (ζ 0 - ζ 1) + g * (ζ 0 - ζ 1) ^ 2 := fun ζ =>
    (path_bound H q W ζ hw).trans_eq (expand_est pe W d F.η (P.κ / 2) (ζ 0 - ζ 1) K)
  have hnn : ∀ ζ : ℕ → ℝ, 0 ≤ a + b * (ζ 0 - ζ 1) + g * (ζ 0 - ζ 1) ^ 2 := fun ζ =>
    (H.Apot_nonneg w _).trans (hpt ζ)
  have hint := integral_noise_quad a b g
  have hfin : a + 2 * g = K - ⟪pe, d⟫ + F.η / 2 * ‖pe‖ ^ 2 + F.η / 2 * (P.κ ^ 2 / 2) * ‖W‖ ^ 2 := by
    rw [ha, hg]; ring
  refine ⟨?_, ?_⟩
  · rw [← hfin, ← hint]
    exact integral_nonneg hnn
  · calc ∫⁻ ζ, ENNReal.ofReal (F.Apot w (F.upd P (q, W) (fixedHist φ (fun t => FinPar.pt P t) 2 (q, W) ζ)))
          ∂noise ≤ ∫⁻ ζ, ENNReal.ofReal (a + b * (ζ 0 - ζ 1) + g * (ζ 0 - ζ 1) ^ 2) ∂noise :=
          lintegral_mono fun ζ => ENNReal.ofReal_le_ofReal (hpt ζ)
      _ = ENNReal.ofReal (∫ ζ : ℕ → ℝ, (a + b * (ζ 0 - ζ 1) + g * (ζ 0 - ζ 1) ^ 2) ∂noise) :=
          (ofReal_integral_eq_lintegral_ofReal (integrable_noise_quad a b g) (Eventually.of_forall hnn)).symm
      _ = _ := by rw [hint, hfin]

/-- One pair in mean over a noise sequence of the class N3, for a fixed direction `W`. -/
lemma noise_boundN {Nz : NoiseSeq} (hNz : Nz ∈ noiseN3) (q : FinSt E) (W : E) {w : E} (hw : ‖w - q.1‖ ≤ F.ρ) :
    ∫⁻ ζ, ENNReal.ofReal (F.Apot w (F.upd P (q, W) (fixedHist φ (fun t => FinPar.pt P t) 2 (q, W) ζ)))
        ∂noiseOf Nz ≤
      ENNReal.ofReal (‖q.2.1 - w‖ ^ 2 / (2 * F.η) + F.lam / 2 * ‖w - q.1‖ ^ 2 -
        ⟪pairEst P φ q.2.1 W, q.2.1 - w⟫ + F.η / 2 * ‖pairEst P φ q.2.1 W‖ ^ 2 +
          F.η / 2 * (P.κ ^ 2 / 2) * ‖W‖ ^ 2) := by
  set K := ‖q.2.1 - w‖ ^ 2 / (2 * F.η) + F.lam / 2 * ‖w - q.1‖ ^ 2 with hK
  set pe := pairEst P φ q.2.1 W with hpe
  set d := q.2.1 - w with hd
  set a := K - ⟪pe, d⟫ + F.η / 2 * ‖pe‖ ^ 2 with ha
  set b := -(P.κ / 2 * ⟪W, d⟫) + F.η * (P.κ / 2) * ⟪pe, W⟫ with hb
  set g := F.η / 2 * (P.κ / 2) ^ 2 * ‖W‖ ^ 2 with hg
  have hpt : ∀ ζ : ℕ → ℝ, F.Apot w (F.upd P (q, W) (fixedHist φ (fun t => FinPar.pt P t) 2 (q, W) ζ)) ≤
      a + b * (ζ 0 - ζ 1) + g * (ζ 0 - ζ 1) ^ 2 := fun ζ =>
    (path_bound H q W ζ hw).trans_eq (expand_est pe W d F.η (P.κ / 2) (ζ 0 - ζ 1) K)
  have hnn : ∀ ζ : ℕ → ℝ, 0 ≤ a + b * (ζ 0 - ζ 1) + g * (ζ 0 - ζ 1) ^ 2 := fun ζ =>
    (H.Apot_nonneg w _).trans (hpt ζ)
  have hg0 : 0 ≤ g := by rw [hg]; have := H.η_pos; positivity
  have hint := integral_noiseOf_quad_le hNz a b hg0
  have hfin : a + 2 * g = K - ⟪pe, d⟫ + F.η / 2 * ‖pe‖ ^ 2 + F.η / 2 * (P.κ ^ 2 / 2) * ‖W‖ ^ 2 := by
    rw [ha, hg]; ring
  calc ∫⁻ ζ, ENNReal.ofReal (F.Apot w (F.upd P (q, W) (fixedHist φ (fun t => FinPar.pt P t) 2 (q, W) ζ)))
        ∂noiseOf Nz ≤ ∫⁻ ζ, ENNReal.ofReal (a + b * (ζ 0 - ζ 1) + g * (ζ 0 - ζ 1) ^ 2) ∂noiseOf Nz :=
        lintegral_mono fun ζ => ENNReal.ofReal_le_ofReal (hpt ζ)
    _ = ENNReal.ofReal (∫ ζ : ℕ → ℝ, (a + b * (ζ 0 - ζ 1) + g * (ζ 0 - ζ 1) ^ 2) ∂noiseOf Nz) :=
        (ofReal_integral_eq_lintegral_ofReal (integrable_noiseOf_quad hNz a b g) (Eventually.of_forall hnn)).symm
    _ ≤ ENNReal.ofReal (a + 2 * g) := ENNReal.ofReal_le_ofReal hint
    _ = _ := by rw [hfin]

/-- One pair in mean under a noise sequence of the class N3: `F_c(z) - ψ⋆ + E A(z') ≤ A(z) + F_c(w) - ψ⋆ + ηV/2` for
`w ∈ B(c, ρ)`. -/
theorem pair_coreN {Nz : NoiseSeq} (hNz : Nz ∈ noiseN3) (q : FinSt E) {w : E} (hw : ‖w - q.1‖ ≤ F.ρ) :
    ENNReal.ofReal (Fobj P φ F.lam q.1 q.2.1 - ψs) + ∫⁻ y, ENNReal.ofReal (F.Apot w y) ∂((pairM F P).olawN Nz φ q) ≤
      ENNReal.ofReal (F.Apot w q) + ENNReal.ofReal (Fobj P φ F.lam q.1 w - ψs + F.η / 2 * finV E P L) := by
  obtain ⟨hpi, hpe2⟩ := H.pe_second q.2.1
  have hpe := integrable_pairEst P H.L_pos.le H.lip q.2.1
  have hW2 : Integrable (fun W : E => ‖W‖ ^ 2) (stdGaussian E) := integrable_norm_pow_std 2
  set K := ‖q.2.1 - w‖ ^ 2 / (2 * F.η) + F.lam / 2 * ‖w - q.1‖ ^ 2 with hK
  set R : E → ℝ := fun W => K - ⟪pairEst P φ q.2.1 W, q.2.1 - w⟫ + F.η / 2 * ‖pairEst P φ q.2.1 W‖ ^ 2 +
    F.η / 2 * (P.κ ^ 2 / 2) * ‖W‖ ^ 2 with hR
  have hRi : Integrable R (stdGaussian E) :=
    (((integrable_const K).sub (hpe.inner_const _)).add (hpi.const_mul _)).add (hW2.const_mul _)
  have hRnn : ∀ W, 0 ≤ R W := fun W => (noise_bound H q W hw).1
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
  have hbound : ∫⁻ y, ENNReal.ofReal (F.Apot w y) ∂((pairM F P).olawN Nz φ q) ≤
      ENNReal.ofReal (∫ W, R W ∂stdGaussian E) := by
    rw [lintegral_olawN_pairM H.measurable_φ Nz q (G := fun y => ENNReal.ofReal (F.Apot w y))
        (ENNReal.measurable_ofReal.comp (H.measurable_Apot w)),
      ofReal_integral_eq_lintegral_ofReal hRi (Eventually.of_forall hRnn)]
    exact lintegral_mono fun W => noise_boundN H hNz q W hw
  have h0 : 0 ≤ Fobj P φ F.lam q.1 q.2.1 - ψs := sub_nonneg.2 (H.lower_Fobj _ _)
  have h1 : 0 ≤ ∫ W, R W ∂stdGaussian E := integral_nonneg hRnn
  calc ENNReal.ofReal (Fobj P φ F.lam q.1 q.2.1 - ψs) + ∫⁻ y, ENNReal.ofReal (F.Apot w y) ∂((pairM F P).olawN Nz φ q)
      ≤ ENNReal.ofReal (Fobj P φ F.lam q.1 q.2.1 - ψs) + ENNReal.ofReal (∫ W, R W ∂stdGaussian E) :=
        add_le_add le_rfl hbound
    _ = ENNReal.ofReal (Fobj P φ F.lam q.1 q.2.1 - ψs + ∫ W, R W ∂stdGaussian E) := (ENNReal.ofReal_add h0 h1).symm
    _ ≤ ENNReal.ofReal (F.Apot w q + (Fobj P φ F.lam q.1 w - ψs + F.η / 2 * finV E P L)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        unfold Fobj FinPar.Apot
        rw [hK] at hRle
        linarith
    _ ≤ _ := ENNReal.ofReal_add_le

/-- The expected bill of a pair under any noise sequence is `2(f̂(z) - ψ⋆)`. -/
theorem pairM_ecostN (Nz : NoiseSeq) (q : FinSt E) :
    (pairM F P).ecostN Nz φ (octBill φ ψs) q = ENNReal.ofReal (2 * (smoothed φ P.s q.2.1 - ψs)) := by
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
  rw [Machine.fixedRead_ecostN (N := Nz) _ _ _ _ hbm]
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

end Pair

end BcoDim.Oct30.Count
