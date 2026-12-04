/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.N3.Machine
public import BcoDim.Stage.BatchUla.Ula
public import BcoDim.Stage.BatchUla.Cost

@[expose] public section

/-!
# One step of the calibrated stage: the second moment (class N3)

The one-step bill of the calibrated stage (Algorithm 5.4 of the paper) for `stageStepN`: from the point
`x` at the centre `y`, with
`h' = h/2`, `a' = 1/(2 T_B)`, `g = ∇f̂(y + x)`, `X` the antithetic estimate and a noise `N ∈ noiseN3`,

`E ‖x' - w‖² ≤ ‖(1 - a')x - w - h' g‖² + (h'²/B₀)(E ‖X - g‖² + κ² n (1 + D4/(32 B₀)))`
(`lintegral_stepXN_dist`).

The point after the step is `x' - w = v - Σ_i ζ_i u_i + p Ξ` (`stepXN_sub_eq`). The padding direction `Ξ`
averages out first (`integral_norm_add_smul_std`), then the noise (`integral_norm_sub_pairD`: the pair noises
`ζ_i` are centred and uncorrelated), then the directions (`integral_pi_step` at the parameters `halfP P`, whose
step is `h/2`), and last the coins, where the noise terms add up to `κ² n (h'²/B₀) E X` with `X = statX`
(Stat.lean, `E X ≤ 1 + D4/(32 B₀)`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage.N3

open BcoDim BcoDim.Count BcoDim.Lib.Bandit.Machine BcoDim.Stage

noncomputable section

/-! ### The parameters at the half step -/

/-- The parameters at the step `η/2`: `C₀` doubled. -/
def halfP (P : OctParams) : OctParams := { P with C0 := 2 * P.C0 }

theorem halfP_η (P : OctParams) : (halfP P).η = P.η / 2 := by
  show P.G / (2 * P.C0 * (1 / P.s) ^ 2 * P.n) = P.G / (P.C0 * (1 / P.s) ^ 2 * P.n) / 2
  ring

theorem halfP_h (P : OctParams) : (halfP P).h = P.h / 2 := by
  show (P.B0 : ℝ) * (halfP P).η = P.B0 * P.η / 2
  rw [halfP_η]
  ring

theorem halfP_TB (P : OctParams) : (halfP P).TB = 2 * P.TB := by
  show P.γ / (halfP P).η / P.B0 = 2 * (P.γ / P.η / P.B0)
  rw [halfP_η]
  ring

theorem halfP_s (P : OctParams) : (halfP P).s = P.s := rfl

theorem halfP_κ (P : OctParams) : (halfP P).κ = P.κ := rfl

theorem halfP_B0 (P : OctParams) : (halfP P).B0 = P.B0 := rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem halfP_pairEst (P : OctParams) : pairEst (E := E) (halfP P) = pairEst P := rfl

/-! ### The noise of the pairs -/

section Pairs

variable {N : NoiseSeq}

theorem integrable_pairD (hN : N ∈ noiseN3) (b : Bool) (i : ℕ) : Integrable (pairD b i) (noiseOf N) := by
  cases b
  · show Integrable (fun z : ℕ → ℝ => z (4 * i + 2) - z (4 * i + 3)) _
    exact (integrable_noiseOf_coord hN _).sub (integrable_noiseOf_coord hN _)
  · show Integrable (fun z : ℕ → ℝ => z (4 * i) - z (4 * i + 1)) _
    exact (integrable_noiseOf_coord hN _).sub (integrable_noiseOf_coord hN _)

theorem integral_pairD (hN : N ∈ noiseN3) (b : Bool) (i : ℕ) : ∫ z, pairD b i z ∂noiseOf N = 0 := by
  cases b
  · show ∫ z : ℕ → ℝ, (z (4 * i + 2) - z (4 * i + 3)) ∂noiseOf N = 0
    rw [integral_sub (integrable_noiseOf_coord hN _) (integrable_noiseOf_coord hN _),
      integral_noiseOf_coord hN, integral_noiseOf_coord hN, sub_zero]
  · show ∫ z : ℕ → ℝ, (z (4 * i) - z (4 * i + 1)) ∂noiseOf N = 0
    rw [integral_sub (integrable_noiseOf_coord hN _) (integrable_noiseOf_coord hN _),
      integral_noiseOf_coord hN, integral_noiseOf_coord hN, sub_zero]

theorem integrable_pairD_mul (hN : N ∈ noiseN3) (b b' : Bool) (i j : ℕ) :
    Integrable (fun z => pairD b i z * pairD b' j z) (noiseOf N) := by
  have hg : Integrable (fun z => pairD b i z ^ 2 + pairD b' j z ^ 2) (noiseOf N) :=
    (integrable_pairD_pow hN b i 2).add (integrable_pairD_pow hN b' j 2)
  refine hg.mono' ((measurable_pairD b i).mul (measurable_pairD b' j)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|pairD b i z| - |pairD b' j z|), sq_abs (pairD b i z), sq_abs (pairD b' j z)]

theorem integral_pairD_mul (hN : N ∈ noiseN3) {i j : ℕ} (hij : i ≠ j) (b b' : Bool) :
    ∫ z, pairD b i z * pairD b' j z ∂noiseOf N = 0 := by
  have h := indepFun_pairD (f := id) (g := id) N hij b b' measurable_id measurable_id
  have e : ∫ z, pairD b i z * pairD b' j z ∂noiseOf N =
      (∫ z, pairD b i z ∂noiseOf N) * ∫ z, pairD b' j z ∂noiseOf N :=
    h.integral_fun_mul_eq_mul_integral (measurable_pairD b i).aestronglyMeasurable
      (measurable_pairD b' j).aestronglyMeasurable
  rw [e, integral_pairD hN, zero_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `E ‖v - Σ_j ζ_j u_j‖² = ‖v‖² + Σ_j E ζ_j² ‖u_j‖²` for the pair noises `ζ_j = pairD (c j) j z`. -/
theorem integral_norm_sub_pairD (hN : N ∈ noiseN3) {B : ℕ} (c : Fin B → Bool) (v : E) (u : Fin B → E) :
    Integrable (fun z => ‖v - ∑ j : Fin B, pairD (c j) j z • u j‖ ^ 2) (noiseOf N) ∧
      ∫ z, ‖v - ∑ j : Fin B, pairD (c j) j z • u j‖ ^ 2 ∂noiseOf N =
        ‖v‖ ^ 2 + ∑ j, (∫ z, pairD (c j) j z ^ 2 ∂noiseOf N) * ‖u j‖ ^ 2 := by
  have hexp : ∀ z : ℕ → ℝ, ‖v - ∑ j : Fin B, pairD (c j) j z • u j‖ ^ 2 =
      ‖v‖ ^ 2 - 2 * ∑ j : Fin B, pairD (c j) j z * ⟪v, u j⟫ +
        ∑ j : Fin B, ∑ l : Fin B, pairD (c j) j z * (pairD (c l) l z * ⟪u j, u l⟫) :=
    fun z => norm_sub_sum_smul_sq v (fun j => pairD (c j) j z) u
  have iL : Integrable (fun z => ∑ j : Fin B, pairD (c j) j z * ⟪v, u j⟫) (noiseOf N) :=
    integrable_finsetSum _ fun j _ => (integrable_pairD hN _ _).mul_const _
  have iQ1 : ∀ j l : Fin B, Integrable (fun z => pairD (c j) j z * (pairD (c l) l z * ⟪u j, u l⟫))
      (noiseOf N) := fun j l => by
    simp_rw [← mul_assoc]
    exact (integrable_pairD_mul hN _ _ _ _).mul_const _
  have iQ : Integrable (fun z => ∑ j : Fin B, ∑ l : Fin B, pairD (c j) j z * (pairD (c l) l z * ⟪u j, u l⟫))
      (noiseOf N) := integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => iQ1 j l
  have iA : Integrable (fun z => ‖v‖ ^ 2 - 2 * ∑ j : Fin B, pairD (c j) j z * ⟪v, u j⟫) (noiseOf N) :=
    (integrable_const _).sub (iL.const_mul 2)
  refine ⟨?_, ?_⟩
  · simp_rw [hexp]
    exact iA.add iQ
  rw [integral_congr_ae (ae_of_all _ hexp)]
  have hL0 : ∫ z, ∑ j : Fin B, pairD (c j) j z * ⟪v, u j⟫ ∂noiseOf N = 0 := by
    rw [integral_finsetSum _ fun j _ => (integrable_pairD hN _ _).mul_const _]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_mul_const, integral_pairD hN, zero_mul]
  have hQ : ∫ z, ∑ j : Fin B, ∑ l : Fin B, pairD (c j) j z * (pairD (c l) l z * ⟪u j, u l⟫) ∂noiseOf N =
      ∑ j, (∫ z, pairD (c j) j z ^ 2 ∂noiseOf N) * ‖u j‖ ^ 2 := by
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => iQ1 j l]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun l _ => iQ1 j l, Finset.sum_eq_single j]
    · simp_rw [← mul_assoc, ← sq]
      rw [integral_mul_const, real_inner_self_eq_norm_sq]
    · intro l _ hl
      simp_rw [← mul_assoc]
      rw [integral_mul_const, integral_pairD_mul hN (fun h => hl (Fin.ext h).symm), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ j) h
  rw [integral_add iA iQ, integral_sub (integrable_const _) (iL.const_mul 2), integral_const_mul, hL0, hQ,
    integral_const, probReal_univ, one_smul]
  ring

end Pairs

/-! ### The seed of a step -/

omit [BorelSpace E] in
/-- The directions `W_i = V (castSucc i)` and the padding direction `Ξ = V (last B)` of `B + 1`
independent standard Gaussians are independent standard Gaussians. -/
theorem lintegral_pi_castSucc_last {B : ℕ} {F : (Fin B → E) → E → ℝ≥0∞}
    (hF : Measurable fun p : (Fin B → E) × E => F p.1 p.2) :
    ∫⁻ V, F (fun i => V i.castSucc) (V (Fin.last B)) ∂(Measure.pi fun _ : Fin (B + 1) => stdGaussian E) =
      ∫⁻ W, ∫⁻ Ξ, F W Ξ ∂stdGaussian E ∂(Measure.pi fun _ : Fin B => stdGaussian E) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (B + 1) => stdGaussian E) (Fin.last B)
  have hG : Measurable fun p : E × (Fin B → E) => F p.2 p.1 := hF.comp (measurable_snd.prodMk measurable_fst)
  have e : ∀ V : Fin (B + 1) → E, F (fun i => V i.castSucc) (V (Fin.last B)) =
      (fun p : E × (Fin B → E) => F p.2 p.1) (MeasurableEquiv.piFinSuccAbove (fun _ => E) (Fin.last B) V) := by
    intro V
    show F (fun i => V i.castSucc) (V (Fin.last B)) = F (fun j => V ((Fin.last B).succAbove j)) (V (Fin.last B))
    simp only [Fin.succAbove_last]
  rw [lintegral_congr e, hmp.lintegral_comp hG, lintegral_prod _ hG.aemeasurable]
  exact lintegral_lintegral_swap (f := fun Ξ W => F W Ξ) hG.aemeasurable

/-! ### The step -/

section Step

variable {N : NoiseSeq}

/-- The padding direction, then the noise, averaged out. -/
theorem lintegral_noise_pad (hN : N ∈ noiseN3) {B : ℕ} (c : Fin B → Bool) (Av : E) (u : Fin B → E)
    (pc : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ z, ∫⁻ Ξ, ENNReal.ofReal (‖Av - ∑ i, pairD (c i) i z • u i +
        (pc * Real.sqrt (2 * B * padP B c z)) • Ξ‖ ^ 2 / r) ∂stdGaussian E ∂noiseOf N =
      ENNReal.ofReal ((‖Av‖ ^ 2 + ∑ i, (∫ z, pairD (c i) i z ^ 2 ∂noiseOf N) * ‖u i‖ ^ 2 +
        pc ^ 2 * (2 * B * ∫ z, padP B c z ∂noiseOf N) * Module.finrank ℝ E) / r) := by
  have hin : ∀ z, ∫⁻ Ξ, ENNReal.ofReal (‖Av - ∑ i, pairD (c i) i z • u i +
      (pc * Real.sqrt (2 * B * padP B c z)) • Ξ‖ ^ 2 / r) ∂stdGaussian E =
      ENNReal.ofReal ((‖Av - ∑ i, pairD (c i) i z • u i‖ ^ 2 +
        pc ^ 2 * (2 * B * padP B c z) * Module.finrank ℝ E) / r) := by
    intro z
    obtain ⟨hi, he⟩ := integral_norm_add_smul_std (E := E) (Av - ∑ i, pairD (c i) i z • u i)
      (pc * Real.sqrt (2 * B * padP B c z))
    have hp : (pc * Real.sqrt (2 * B * padP B c z)) ^ 2 = pc ^ 2 * (2 * B * padP B c z) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (by positivity) (padP_nonneg B c z))]
    rw [← hp, ← he, ← integral_div, ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
      (Eventually.of_forall fun Ξ => div_nonneg (sq_nonneg _) hr.le)]
  rw [lintegral_congr hin]
  obtain ⟨hi1, he1⟩ := integral_norm_sub_pairD hN c Av u
  have hP : Integrable (padP B c) (noiseOf N) :=
    (integrable_const (2 : ℝ)).mono' (measurable_padP B c).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (padP_nonneg B c z)]
      exact padP_le B c z)
  have hP' : Integrable (fun z => pc ^ 2 * (2 * B * padP B c z) * Module.finrank ℝ E) (noiseOf N) :=
    ((hP.const_mul (2 * B)).const_mul (pc ^ 2)).mul_const _
  have hi : Integrable (fun z => (‖Av - ∑ i, pairD (c i) i z • u i‖ ^ 2 +
      pc ^ 2 * (2 * B * padP B c z) * Module.finrank ℝ E) / r) (noiseOf N) := (hi1.add hP').div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z => div_nonneg (add_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (padP_nonneg B c z))) (Nat.cast_nonneg _)))
      hr.le), integral_div, integral_add hi1 hP', he1, integral_mul_const, integral_const_mul, integral_const_mul]

theorem integrable_norm_smul_sq (k : ℝ) : Integrable (fun x : E => ‖k • x‖ ^ 2) (stdGaussian E) := by
  have e : (fun x : E => ‖k • x‖ ^ 2) = fun x => k ^ 2 * ‖x‖ ^ 2 := funext fun x => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [e]
  exact (integrable_norm_pow_std (E := E) 2).const_mul (k ^ 2)

/-- `E ‖k X‖² = k² n` for a standard Gaussian `X`. -/
theorem integral_norm_smul_sq (k : ℝ) :
    ∫ x : E, ‖k • x‖ ^ 2 ∂stdGaussian E = k ^ 2 * Module.finrank ℝ E := by
  have e : (fun x : E => ‖k • x‖ ^ 2) = fun x => k ^ 2 * ‖x‖ ^ 2 := funext fun x => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [e, integral_const_mul, integral_norm_sq_std]

/-- `E Σ_j ‖k W_j‖² = B k² n` for `B` independent standard Gaussians. -/
theorem integral_sum_norm_smul_sq {B : ℕ} (k : ℝ) :
    Integrable (fun W : Fin B → E => ∑ j, ‖k • W j‖ ^ 2) (Measure.pi fun _ : Fin B => stdGaussian E) ∧
      ∫ W : Fin B → E, ∑ j, ‖k • W j‖ ^ 2 ∂(Measure.pi fun _ : Fin B => stdGaussian E) =
        B * (k ^ 2 * Module.finrank ℝ E) := by
  have hj : ∀ j : Fin B, Integrable (fun W : Fin B → E => ‖k • W j‖ ^ 2)
      (Measure.pi fun _ : Fin B => stdGaussian E) := fun j =>
    integrable_comp_eval_pi (stdGaussian E) (integrable_norm_smul_sq k) j
  refine ⟨integrable_finsetSum _ fun j _ => hj j, ?_⟩
  rw [integral_finsetSum _ fun j _ => hj j]
  have hc : ∀ j : Fin B, ∫ W : Fin B → E, ‖k • W j‖ ^ 2 ∂(Measure.pi fun _ : Fin B => stdGaussian E) =
      k ^ 2 * Module.finrank ℝ E := fun j => by
    rw [integral_comp_eval_pi (F := ℝ) (stdGaussian E) (integrable_norm_smul_sq k).aestronglyMeasurable j,
      integral_norm_smul_sq]
  simp_rw [hc]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The directions averaged out. -/
theorem lintegral_pi_dir {B : ℕ} {A : (Fin B → E) → E}
    (hA : Integrable (fun W => ‖A W‖ ^ 2) (Measure.pi fun _ : Fin B => stdGaussian E)) (e : Fin B → ℝ)
    (he : ∀ i, 0 ≤ e i) (k Cc : ℝ) (hC : 0 ≤ Cc) {r : ℝ} (hr : 0 < r) :
    ∫⁻ W, ENNReal.ofReal ((‖A W‖ ^ 2 + ∑ i, e i * ‖k • W i‖ ^ 2 + Cc) / r)
        ∂(Measure.pi fun _ : Fin B => stdGaussian E) =
      ENNReal.ofReal ((∫ W, ‖A W‖ ^ 2 ∂(Measure.pi fun _ : Fin B => stdGaussian E) +
        k ^ 2 * Module.finrank ℝ E * ∑ i, e i + Cc) / r) := by
  have hik : ∀ i : Fin B, Integrable (fun W : Fin B → E => e i * ‖k • W i‖ ^ 2)
      (Measure.pi fun _ : Fin B => stdGaussian E) := fun i =>
    (integrable_comp_eval_pi (stdGaussian E) (integrable_norm_smul_sq k) i).const_mul _
  have hS : Integrable (fun W : Fin B → E => ∑ i, e i * ‖k • W i‖ ^ 2)
      (Measure.pi fun _ : Fin B => stdGaussian E) := integrable_finsetSum _ fun i _ => hik i
  have hAS : Integrable (fun W : Fin B → E => ‖A W‖ ^ 2 + ∑ i, e i * ‖k • W i‖ ^ 2)
      (Measure.pi fun _ : Fin B => stdGaussian E) := hA.add hS
  have hi : Integrable (fun W : Fin B → E => (‖A W‖ ^ 2 + ∑ i, e i * ‖k • W i‖ ^ 2 + Cc) / r)
      (Measure.pi fun _ : Fin B => stdGaussian E) := (hAS.add (integrable_const Cc)).div_const _
  have hcomp : ∀ i : Fin B, ∫ W : Fin B → E, e i * ‖k • W i‖ ^ 2 ∂(Measure.pi fun _ : Fin B => stdGaussian E) =
      e i * (k ^ 2 * Module.finrank ℝ E) := fun i => by
    rw [integral_const_mul, integral_comp_eval_pi (F := ℝ) (stdGaussian E)
      (integrable_norm_smul_sq k).aestronglyMeasurable i, integral_norm_smul_sq]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun W => div_nonneg (add_nonneg (add_nonneg
    (sq_nonneg _) (Finset.sum_nonneg fun i _ => mul_nonneg (he i) (sq_nonneg _))) hC) hr.le), integral_div,
    integral_add hAS (integrable_const Cc), integral_add hA hS, integral_finsetSum _ fun i _ => hik i,
    integral_const, probReal_univ, one_smul]
  simp_rw [hcomp]
  rw [← Finset.sum_mul, mul_comm (∑ i, e i)]

/-! ### A step for fixed drift -/

/-- The integrand of a step for the coins `c`, the directions `W`, the padding direction `Ξ` and the noise
`z`: `‖A W - Σ_i ζ_i k W_i + k (2 B padP)^{1/2} Ξ‖²/r`, with `ζ_i = pairD (c i) i z`. -/
def stepInt {B : ℕ} (c : Fin B → Bool) (A : (Fin B → E) → E) (k r : ℝ) (W : Fin B → E) (Ξ : E)
    (z : ℕ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖A W - ∑ i, pairD (c i) i z • (k • W i) + (k * Real.sqrt (2 * B * padP B c z)) • Ξ‖ ^ 2 / r)

theorem measurable_stepInt {B : ℕ} (c : Fin B → Bool) {A : (Fin B → E) → E} (hAm : Measurable A) (k r : ℝ) :
    Measurable fun p : ((Fin B → E) × E) × (ℕ → ℝ) => stepInt c A k r p.1.1 p.1.2 p.2 := by
  have hW : Measurable fun p : ((Fin B → E) × E) × (ℕ → ℝ) => p.1.1 := measurable_fst.comp measurable_fst
  have hX : Measurable fun p : ((Fin B → E) × E) × (ℕ → ℝ) => p.1.2 := measurable_snd.comp measurable_fst
  have hZ : Measurable fun p : ((Fin B → E) × E) × (ℕ → ℝ) => p.2 := measurable_snd
  have hsum : Measurable fun p : ((Fin B → E) × E) × (ℕ → ℝ) => ∑ i, pairD (c i) i p.2 • (k • p.1.1 i) :=
    Finset.measurable_sum _ fun i _ =>
      ((measurable_pairD _ _).comp hZ).smul (((measurable_pi_apply i).comp hW).const_smul _)
  have hpad : Measurable fun p : ((Fin B → E) × E) × (ℕ → ℝ) =>
      (k * Real.sqrt (2 * B * padP B c p.2)) • p.1.2 :=
    (measurable_const.mul ((measurable_const.mul ((measurable_padP B c).comp hZ)).sqrt)).smul hX
  unfold stepInt
  exact ENNReal.measurable_ofReal.comp (((((hAm.comp hW).sub hsum).add hpad).norm.pow_const 2).div_const _)

/-- The step for fixed coins: the padding direction, the noise and the directions averaged out, the noise
terms adding up to `k² n · 4 B E X`. -/
theorem lintegral_stepInt_coin (hN : N ∈ noiseN3) {B : ℕ} (hB : 0 < B) (c : Fin B → Bool)
    {A : (Fin B → E) → E} (hAm : Measurable A)
    (hA : Integrable (fun W => ‖A W‖ ^ 2) (Measure.pi fun _ : Fin B => stdGaussian E)) (k : ℝ) {r : ℝ}
    (hr : 0 < r) :
    ∫⁻ V, ∫⁻ z, stepInt c A k r (fun i => V i.castSucc) (V (Fin.last B)) z ∂noiseOf N
        ∂(Measure.pi fun _ : Fin (B + 1) => stdGaussian E) =
      ENNReal.ofReal ((∫ W, ‖A W‖ ^ 2 ∂(Measure.pi fun _ : Fin B => stdGaussian E) +
        k ^ 2 * Module.finrank ℝ E * (4 * B * ∫ z, statX B c z ∂noiseOf N)) / r) := by
  have hGm := measurable_stepInt c hAm k r
  have hswap : ∀ W : Fin B → E, ∫⁻ Ξ, ∫⁻ z, stepInt c A k r W Ξ z ∂noiseOf N ∂stdGaussian E =
      ∫⁻ z, ∫⁻ Ξ, stepInt c A k r W Ξ z ∂stdGaussian E ∂noiseOf N := fun W =>
    lintegral_lintegral_swap (f := fun Ξ z => stepInt c A k r W Ξ z)
      (hGm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable
  have hz : ∀ W : Fin B → E, ∫⁻ z, ∫⁻ Ξ, stepInt c A k r W Ξ z ∂stdGaussian E ∂noiseOf N =
      ENNReal.ofReal ((‖A W‖ ^ 2 + ∑ i, (∫ z, pairD (c i) i z ^ 2 ∂noiseOf N) * ‖k • W i‖ ^ 2 +
        k ^ 2 * (2 * B * ∫ z, padP B c z ∂noiseOf N) * Module.finrank ℝ E) / r) := fun W =>
    lintegral_noise_pad hN c (A W) (fun i => k • W i) k hr
  have hP : Integrable (padP B c) (noiseOf N) :=
    (integrable_const (2 : ℝ)).mono' (measurable_padP B c).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (padP_nonneg B c z)]
      exact padP_le B c z)
  have hCc : 0 ≤ k ^ 2 * (2 * B * ∫ z, padP B c z ∂noiseOf N) * Module.finrank ℝ E :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity)
      (integral_nonneg fun z => padP_nonneg B c z))) (Nat.cast_nonneg _)
  have hX : 4 * (B : ℝ) * ∫ z, statX B c z ∂noiseOf N =
      ∑ i, ∫ z, pairD (c i) i z ^ 2 ∂noiseOf N + 2 * B * ∫ z, padP B c z ∂noiseOf N := by
    rw [← integral_const_mul]
    simp_rw [four_mul_statX B hB c]
    rw [integral_add (integrable_sqSum B hN c) (hP.const_mul _), integral_const_mul]
    unfold sqSum
    rw [integral_finsetSum _ fun i _ => integrable_pairD_pow hN _ _ 2]
  calc ∫⁻ V, ∫⁻ z, stepInt c A k r (fun i => V i.castSucc) (V (Fin.last B)) z ∂noiseOf N
        ∂(Measure.pi fun _ : Fin (B + 1) => stdGaussian E)
      = ∫⁻ W, ∫⁻ Ξ, ∫⁻ z, stepInt c A k r W Ξ z ∂noiseOf N ∂stdGaussian E
          ∂(Measure.pi fun _ : Fin B => stdGaussian E) :=
        lintegral_pi_castSucc_last (F := fun W Ξ => ∫⁻ z, stepInt c A k r W Ξ z ∂noiseOf N)
          hGm.lintegral_prod_right'
    _ = ∫⁻ W, ENNReal.ofReal ((‖A W‖ ^ 2 + ∑ i, (∫ z, pairD (c i) i z ^ 2 ∂noiseOf N) * ‖k • W i‖ ^ 2 +
          k ^ 2 * (2 * B * ∫ z, padP B c z ∂noiseOf N) * Module.finrank ℝ E) / r)
          ∂(Measure.pi fun _ : Fin B => stdGaussian E) :=
        lintegral_congr fun W => (hswap W).trans (hz W)
    _ = ENNReal.ofReal ((∫ W, ‖A W‖ ^ 2 ∂(Measure.pi fun _ : Fin B => stdGaussian E) +
          k ^ 2 * Module.finrank ℝ E * ∑ i, (∫ z, pairD (c i) i z ^ 2 ∂noiseOf N) +
          k ^ 2 * (2 * B * ∫ z, padP B c z ∂noiseOf N) * Module.finrank ℝ E) / r) :=
        lintegral_pi_dir hA (fun i => ∫ z, pairD (c i) i z ^ 2 ∂noiseOf N)
          (fun i => integral_nonneg fun z => sq_nonneg _) k _ hCc hr
    _ = _ := by
        rw [hX]
        congr 2
        ring

/-- The step over its seed: the coins averaged out with `E X ≤ 1 + D4/(32 B)`. -/
theorem lintegral_stepInt_seed_le (hN : N ∈ noiseN3) {B : ℕ} (hB : 0 < B) {A : (Fin B → E) → E}
    (hAm : Measurable A) (hA : Integrable (fun W => ‖A W‖ ^ 2) (Measure.pi fun _ : Fin B => stdGaussian E))
    (k : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ ω, ∫⁻ z, stepInt ω.1 A k r (fun i => ω.2 i.castSucc) (ω.2 (Fin.last B)) z ∂noiseOf N ∂seedLaw E B ≤
      ENNReal.ofReal ((∫ W, ‖A W‖ ^ 2 ∂(Measure.pi fun _ : Fin B => stdGaussian E) +
        k ^ 2 * Module.finrank ℝ E * (4 * B * (1 + D4 / (32 * B)))) / r) := by
  have hVm : Measurable fun V : Fin (B + 1) → E => ((fun i : Fin B => V i.castSucc), V (Fin.last B)) :=
    (measurable_pi_iff.2 fun i => measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hHm : Measurable fun ω : SeedN E B =>
      ∫⁻ z, stepInt ω.1 A k r (fun i => ω.2 i.castSucc) (ω.2 (Fin.last B)) z ∂noiseOf N :=
    measurable_from_prod_countable_right fun c =>
      ((measurable_stepInt c hAm k r).comp (hVm.prodMap measurable_id)).lintegral_prod_right'
  have hfin : ∀ c : Fin B → Bool, 0 ≤ (∫ W, ‖A W‖ ^ 2 ∂(Measure.pi fun _ : Fin B => stdGaussian E) +
      k ^ 2 * Module.finrank ℝ E * (4 * B * ∫ z, statX B c z ∂noiseOf N)) / r := fun c =>
    div_nonneg (add_nonneg (integral_nonneg fun W => sq_nonneg _) (mul_nonneg (mul_nonneg (sq_nonneg _)
      (Nat.cast_nonneg _)) (mul_nonneg (by positivity) (integral_nonneg fun z => statX_nonneg B c z)))) hr.le
  have hcn : ∫ c, ∫ z, statX B c z ∂noiseOf N ∂coins B = ∫ p, statX B p.1 p.2 ∂cnLaw B N :=
    (integral_prod _ (integrable_statX_cn B hB hN)).symm
  calc ∫⁻ ω, ∫⁻ z, stepInt ω.1 A k r (fun i => ω.2 i.castSucc) (ω.2 (Fin.last B)) z ∂noiseOf N ∂seedLaw E B
      = ∫⁻ c, ∫⁻ V, ∫⁻ z, stepInt c A k r (fun i => V i.castSucc) (V (Fin.last B)) z ∂noiseOf N
          ∂(Measure.pi fun _ : Fin (B + 1) => stdGaussian E) ∂coins B := by
        rw [seedLaw]
        exact lintegral_prod _ hHm.aemeasurable
    _ = ∫⁻ c, ENNReal.ofReal ((∫ W, ‖A W‖ ^ 2 ∂(Measure.pi fun _ : Fin B => stdGaussian E) +
          k ^ 2 * Module.finrank ℝ E * (4 * B * ∫ z, statX B c z ∂noiseOf N)) / r) ∂coins B :=
        lintegral_congr fun c => lintegral_stepInt_coin hN hB c hAm hA k hr
    _ = ENNReal.ofReal (∫ c, (∫ W, ‖A W‖ ^ 2 ∂(Measure.pi fun _ : Fin B => stdGaussian E) +
          k ^ 2 * Module.finrank ℝ E * (4 * B * ∫ z, statX B c z ∂noiseOf N)) / r ∂coins B) :=
        (ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (Eventually.of_forall hfin)).symm
    _ = ENNReal.ofReal ((∫ W, ‖A W‖ ^ 2 ∂(Measure.pi fun _ : Fin B => stdGaussian E) +
          k ^ 2 * Module.finrank ℝ E * (4 * B * ∫ p, statX B p.1 p.2 ∂cnLaw B N)) / r) := by
        rw [integral_div, integral_add (integrable_const _) Integrable.of_finite, integral_const_mul,
          integral_const_mul, hcn, integral_const, probReal_univ, one_smul]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hr.le)
        have := integral_statX_le B hB hN
        gcongr

/-! ### The step of the machine -/

variable (P : OctParams)

/-- The drift of a step: `(1 - a')x - w - (h'/B₀) Σ_i X(W_i)`, with `h' = h/2` and `a' = 1/(2 T_B)`. -/
def driftN (φ : E → ℝ) (q : StState E) (w : E) (W : Fin P.B0 → E) : E :=
  (1 - (2 * P.TB)⁻¹) • q.2.1 - w - (P.h / 2 / P.B0) • ∑ i : Fin P.B0, pairEst P φ (q.1 + q.2.1) (W i)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem driftN_eq (φ : E → ℝ) (q : StState E) (w : E) (W : Fin P.B0 → E) :
    driftN P φ q w W = preNoise (halfP P) φ q w W := by
  unfold driftN preNoise
  rw [halfP_TB, halfP_h, halfP_pairEst]
  rfl

theorem measurable_driftN {φ : E → ℝ} (hφm : Measurable φ) (q : StState E) (w : E) :
    Measurable (driftN P φ q w) := by
  have hpair : Measurable fun W : E => pairEst P φ (q.1 + q.2.1) W := by
    unfold pairEst
    exact (measurable_const.mul ((hφm.comp (measurable_const.add (measurable_id.const_smul _))).sub
      (hφm.comp (measurable_const.sub (measurable_id.const_smul _))))).smul measurable_id
  unfold driftN
  exact measurable_const.sub ((Finset.measurable_sum _ fun i _ => hpair.comp (measurable_pi_apply i)).const_smul _)

/-- The drift's second moment, from the record's step (`integral_pi_step`) at the parameters `halfP P`. -/
theorem integral_driftN {φ : E → ℝ} {L : ℝ} (hL : 0 < L) (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    (hs : 0 < P.s) (hn : 1 ≤ Module.finrank ℝ E) (hB : 0 < P.B0) (q : StState E) (w : E) :
    Integrable (fun W => ‖driftN P φ q w W‖ ^ 2) (Measure.pi fun _ : Fin P.B0 => stdGaussian E) ∧
      ∫ W, ‖driftN P φ q w W‖ ^ 2 ∂(Measure.pi fun _ : Fin P.B0 => stdGaussian E) =
        ‖(1 - (2 * P.TB)⁻¹) • q.2.1 - w - (P.h / 2) • steinGrad φ P.s (q.1 + q.2.1)‖ ^ 2 +
          (P.h / 2) ^ 2 / P.B0 * (∫ W, ‖pairEst P φ (q.1 + q.2.1) W - steinGrad φ P.s (q.1 + q.2.1)‖ ^ 2
            ∂stdGaussian E + P.κ ^ 2 * Module.finrank ℝ E / 2) -
          2 * (P.B0 * ((P.h / 2 * P.κ / (2 * P.B0)) ^ 2 * Module.finrank ℝ E)) := by
  obtain ⟨hpi, hpe⟩ := integral_pi_step (halfP P) hL hφ hs hn hB q w
  have hpi' : Integrable (fun W : Fin P.B0 → E => ‖preNoise (halfP P) φ q w W‖ ^ 2 +
      2 * ∑ j : Fin P.B0, ‖((halfP P).h * (halfP P).κ / (2 * ((halfP P).B0 : ℝ))) • W j‖ ^ 2)
      (Measure.pi fun _ : Fin P.B0 => stdGaussian E) := hpi
  have hpe' : ∫ W : Fin P.B0 → E, (‖preNoise (halfP P) φ q w W‖ ^ 2 +
      2 * ∑ j : Fin P.B0, ‖((halfP P).h * (halfP P).κ / (2 * ((halfP P).B0 : ℝ))) • W j‖ ^ 2)
      ∂(Measure.pi fun _ : Fin P.B0 => stdGaussian E) =
      ‖(1 - (halfP P).TB⁻¹) • q.2.1 - w - (halfP P).h • steinGrad φ (halfP P).s (q.1 + q.2.1)‖ ^ 2 +
        (halfP P).h ^ 2 / ((halfP P).B0 : ℝ) * (∫ W, ‖pairEst (halfP P) φ (q.1 + q.2.1) W -
          steinGrad φ (halfP P).s (q.1 + q.2.1)‖ ^ 2 ∂stdGaussian E +
            (halfP P).κ ^ 2 * Module.finrank ℝ E / 2) := hpe
  rw [halfP_h, halfP_κ, halfP_B0] at hpi' hpe'
  rw [halfP_TB, halfP_s, halfP_pairEst] at hpe'
  obtain ⟨hSi, hSe⟩ := integral_sum_norm_smul_sq (E := E) (B := P.B0) (P.h / 2 * P.κ / (2 * P.B0))
  have hS2 := hSi.const_mul 2
  have e : (fun W : Fin P.B0 → E => ‖driftN P φ q w W‖ ^ 2) =
      fun W : Fin P.B0 → E => (‖preNoise (halfP P) φ q w W‖ ^ 2 +
      2 * ∑ j : Fin P.B0, ‖(P.h / 2 * P.κ / (2 * P.B0)) • W j‖ ^ 2) -
      2 * ∑ j : Fin P.B0, ‖(P.h / 2 * P.κ / (2 * P.B0)) • W j‖ ^ 2 := funext fun W => by
    rw [driftN_eq]
    ring
  refine ⟨by rw [e]; exact hpi'.sub hS2, ?_⟩
  rw [e, integral_sub hpi' hS2, hpe', integral_const_mul, hSe]

/-- **One step.** `E ‖x' - w‖² ≤ ‖(1 - a')x - w - h' g‖² + (h'²/B₀)(E ‖X - g‖² + κ² n (1 + D4/(32 B₀)))`, in
the form `∫⁻ ofReal(‖x' - w‖²/(2h'))`, for every noise of the class N3. -/
theorem lintegral_stepXN_dist {φ : E → ℝ} {L : ℝ} (hL : 0 < L) (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    (hs : 0 < P.s) (hn : 1 ≤ Module.finrank ℝ E) (hB : 0 < P.B0) (hh : 0 < P.h) (hN : N ∈ noiseN3)
    (q : StState E) (w : E) :
    ∫⁻ ω, ∫⁻ z, ENNReal.ofReal (‖stepXN P (q, ω) (fixedHist φ (stepPtN P) (4 * P.B0) (q, ω) z) - w‖ ^ 2 /
        (2 * (P.h / 2))) ∂noiseOf N ∂seedLaw E P.B0 ≤
      ENNReal.ofReal ((‖(1 - (2 * P.TB)⁻¹) • q.2.1 - w - (P.h / 2) • steinGrad φ P.s (q.1 + q.2.1)‖ ^ 2 +
        (P.h / 2) ^ 2 / P.B0 * (∫ W, ‖pairEst P φ (q.1 + q.2.1) W - steinGrad φ P.s (q.1 + q.2.1)‖ ^ 2
          ∂stdGaussian E + P.κ ^ 2 * Module.finrank ℝ E * (1 + D4 / (32 * P.B0)))) / (2 * (P.h / 2))) := by
  have hφm : Measurable φ := (continuous_of_lip hφ).measurable
  have h2 : 0 < 2 * (P.h / 2) := by linarith
  have hB' : (P.B0 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hB.ne'
  have hpc : P.η * P.κ / 4 = P.h / 2 * P.κ / (2 * P.B0) := by
    unfold OctParams.h
    field_simp
    ring
  have hstep : ∀ (ω : SeedN E P.B0) (z : ℕ → ℝ),
      ENNReal.ofReal (‖stepXN P (q, ω) (fixedHist φ (stepPtN P) (4 * P.B0) (q, ω) z) - w‖ ^ 2 / (2 * (P.h / 2))) =
        stepInt ω.1 (driftN P φ q w) (P.h / 2 * P.κ / (2 * P.B0)) (2 * (P.h / 2)) (fun i => ω.2 i.castSucc)
          (ω.2 (Fin.last P.B0)) z := by
    rintro ⟨c, V⟩ z
    rw [stepXN_sub_eq, hpc]
    rfl
  obtain ⟨hDi, hDe⟩ := integral_driftN P hL hφ hs hn hB q w
  calc ∫⁻ ω, ∫⁻ z, ENNReal.ofReal (‖stepXN P (q, ω) (fixedHist φ (stepPtN P) (4 * P.B0) (q, ω) z) - w‖ ^ 2 /
        (2 * (P.h / 2))) ∂noiseOf N ∂seedLaw E P.B0
      = ∫⁻ ω, ∫⁻ z, stepInt ω.1 (driftN P φ q w) (P.h / 2 * P.κ / (2 * P.B0)) (2 * (P.h / 2))
          (fun i => ω.2 i.castSucc) (ω.2 (Fin.last P.B0)) z ∂noiseOf N ∂seedLaw E P.B0 :=
        lintegral_congr fun ω => lintegral_congr fun z => hstep ω z
    _ ≤ ENNReal.ofReal ((∫ W, ‖driftN P φ q w W‖ ^ 2 ∂(Measure.pi fun _ : Fin P.B0 => stdGaussian E) +
          (P.h / 2 * P.κ / (2 * P.B0)) ^ 2 * Module.finrank ℝ E * (4 * P.B0 * (1 + D4 / (32 * P.B0)))) /
          (2 * (P.h / 2))) :=
        lintegral_stepInt_seed_le hN hB (measurable_driftN P hφm q w) hDi _ h2
    _ = _ := by
        congr 2
        rw [hDe]
        field_simp
        ring

end Step

end

end BcoDim.Stage.N3
