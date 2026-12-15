/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Persp.TeleAuxConst
public import BcoDim.Persp.Seed
public import BcoDim.Persp.SlotLaw
public import BcoDim.Persp.RunMeas
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Lemma "The telescoping sum": the decoded output of the interleaved schedule

`psTele_of : PSRunSpec → PSTeleSpec` (Lemma F.11 of the paper, parts (iii) and (iv)).

* One class (`TeleAux.out_spec`): the run of level `j₀ ≤ j ≤ j₁` on the inputs of class `r` reads, under the
  directions and the noise, inputs of the law `iLaw (psLaws ...)` of the noise laws of its rounds (`psSlot_law`), so
  Lemma "A run at level j" bounds its mean square error by `ε_j`; its output is square integrable and its mean lies within `ε_j^{1/2}`
  of `v` (Jensen).
* Mean (`TeleAux.mean_eq`): the seed's mean is the `π`- and shift-weighted sum of the means at a fixed level and shift
  (`psSeed_integral`); the uniform shift turns the class means `m(j, r)` into `M(j) = (1/3) Σ_r m(j, r)`, and the sum
  telescopes to `M(j₁)`.
* Second moment: `|v̂ - v|² ≤ 2|v_base - v|² + 4 π_J⁻² (|v_fine - v|² + |v_coarse - v|²)` pointwise, and the weighted
  sum is at most `c/K` (`TeleAux.sq_sum_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp

namespace TeleAux

/-! ### Algebra -/

/-- The uniform shift turns the class means of the three roles into their averages over the classes. -/
theorem fin3_shift {V : Type*} [AddCommGroup V] [Module ℝ V] (a b d : Fin 3 → V) (c : ℝ) :
    ∑ u : Fin 3, (3 : ℝ)⁻¹ • (a u + c • (b (u + 1) - d (u + 2))) =
      ∑ u : Fin 3, (3 : ℝ)⁻¹ • a u + c • (∑ u : Fin 3, (3 : ℝ)⁻¹ • b u - ∑ u : Fin 3, (3 : ℝ)⁻¹ • d u) := by
  have e1 : (0 : Fin 3) + 1 = 1 := rfl
  have e2 : (1 : Fin 3) + 1 = 2 := rfl
  have e3 : (2 : Fin 3) + 1 = 0 := rfl
  have e4 : (0 : Fin 3) + 2 = 2 := rfl
  have e5 : (1 : Fin 3) + 2 = 0 := rfl
  have e6 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [Fin.sum_univ_three, e1, e2, e3, e4, e5, e6]
  module

/-- The telescoping sum over `(a, b]`. -/
theorem tele_sum {V : Type*} [AddCommGroup V] (M : ℕ → V) (a b : ℕ) (hab : a ≤ b) :
    ∑ j ∈ Finset.Ioc a b, (M j - M (j - 1)) = M b - M a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ioc_succ_top hn, ih, Nat.add_sub_cancel]
    abel

/-- The mean of the decoded output telescopes: `Σ_j π_j (M(a) + (M(j) - M(j - 1))/π_j) = M(b)`. -/
theorem tele_mean {V : Type*} [AddCommGroup V] [Module ℝ V] (w : ℕ → ℝ) (M : ℕ → V) (a b : ℕ) (hab : a ≤ b)
    (hw : ∑ j ∈ Finset.Ioc a b, w j = 1) (hw0 : ∀ j ∈ Finset.Ioc a b, w j ≠ 0) :
    ∑ j ∈ Finset.Ioc a b, w j • (M a + (w j)⁻¹ • (M j - M (j - 1))) = M b := by
  have e : ∀ j ∈ Finset.Ioc a b, w j • (M a + (w j)⁻¹ • (M j - M (j - 1))) =
      w j • M a + (M j - M (j - 1)) := by
    intro j hj
    rw [smul_add, smul_smul, mul_inv_cancel₀ (hw0 j hj), one_smul]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.sum_smul, hw, one_smul, tele_sum M a b hab]
  abel

/-- `|a + c (b - d) - v|² ≤ 2 |a - v|² + 4 c² (|b - v|² + |d - v|²)`. -/
theorem norm_comb_sq_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (a b d v : V) (c : ℝ) :
    ‖a + c • (b - d) - v‖ ^ 2 ≤ 2 * ‖a - v‖ ^ 2 + 4 * c ^ 2 * (‖b - v‖ ^ 2 + ‖d - v‖ ^ 2) := by
  have sq2 : ∀ x y : V, ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    intro x y
    have h := norm_add_le x y
    have h0 := norm_nonneg (x + y)
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  have e : a + c • (b - d) - v = (a - v) + c • ((b - v) + -(d - v)) := by module
  rw [e]
  refine (sq2 _ _).trans ?_
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h2 := sq2 (b - v) (-(d - v))
  rw [norm_neg] at h2
  nlinarith [sq_nonneg c]

/-! ### One class -/

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F]

/-- The output of the run at level `j` on the inputs of class `r`. -/
noncomputable def out (P : PSParams) (φ : E → ℝ) (i : PSIn E F) (j : ℕ) (r : Fin 3) (q : (ℕ → E) × (ℕ → ℝ)) :
    E :=
  psRunOut P φ i j (psClassIn r q.1 q.2)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The inputs of a class are measurable in the directions and the noise. -/
theorem classIn_measurable (r : Fin 3) :
    Measurable fun q : (ℕ → E) × (ℕ → ℝ) => psClassIn r q.1 q.2 := by
  unfold psClassIn
  fun_prop

/-- The output of a run on the inputs of a class is measurable. -/
theorem out_measurable (P : PSParams) (φ : E → ℝ) (i : PSIn E F) (hP : P.Valid) (hφ : Continuous φ)
    (hm : ‖i.1‖ < P.CE) (j : ℕ) (r : Fin 3) : Measurable (out P φ i j r) :=
  (psRun_measurable E F P φ i j hP hφ hm).1.comp (classIn_measurable r)

/-- Lemma "A run at level j" transferred to the inputs of a class: `E |v^{(j, r)} - v|² ≤ ε_j` under the directions and the
noise. -/
theorem out_lintegral (hRun : PSRunSpec) (P : PSParams) (φ : E → ℝ) (b : E → ℝ≥0∞) (fs : ℝ) (i : PSIn E F)
    (N : NoiseSeq) (hP : P.Valid) (hR : P.Regime) (hd : Module.finrank ℝ E = P.d) (hH : PSHyp P φ b fs i)
    (hN : N ∈ noiseN3) (hφ : Continuous φ) (hm : ‖i.1‖ < P.CE) (j : ℕ) (hj0 : P.j0 ≤ j) (hj1 : j ≤ P.j1)
    (r : Fin 3) :
    ∫⁻ q, ENNReal.ofReal (‖out P φ i j r q - psV P φ i‖ ^ 2)
        ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N) ≤ ENNReal.ofReal (P.ε j) := by
  have hN' : ∀ t, N t ∈ subG1Laws := hN
  have hmap := psSlot_law E N r
  have hf : Measurable fun ξ : ℕ → E × ℝ × ℝ => ENNReal.ofReal (‖psRunOut P φ i j ξ - psV P φ i‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp
      ((((psRun_measurable E F P φ i j hP hφ hm).1.sub_const (psV P φ i)).norm).pow_const 2)
  have h := (hRun E F P φ b fs i j (fun n => N (6 * n + 2 * r)) (fun n => N (6 * n + 2 * r + 1)) hP hR hd hH
    (fun n => hN' _) (fun n => hN' _) hj0 hj1).1
  rw [← hmap, lintegral_map hf (classIn_measurable r)] at h
  exact h

/-- One class at a level `j₀ ≤ j ≤ j₁`: its output is square integrable, its mean square error is at most `ε_j`, and
its mean lies within `ε_j^{1/2}` of `v`. -/
theorem out_spec (hRun : PSRunSpec) (P : PSParams) (φ : E → ℝ) (b : E → ℝ≥0∞) (fs : ℝ) (i : PSIn E F)
    (N : NoiseSeq) (hP : P.Valid) (hR : P.Regime) (hd : Module.finrank ℝ E = P.d) (hH : PSHyp P φ b fs i)
    (hN : N ∈ noiseN3) (hφ : Continuous φ) (hm : ‖i.1‖ < P.CE) (j : ℕ) (hj0 : P.j0 ≤ j) (hj1 : j ≤ P.j1)
    (r : Fin 3) :
    MemLp (out P φ i j r) 2 ((Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N)) ∧
      Integrable (fun q => ‖out P φ i j r q - psV P φ i‖ ^ 2)
        ((Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N)) ∧
      ∫ q, ‖out P φ i j r q - psV P φ i‖ ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N) ≤ P.ε j ∧
      ‖(∫ q, out P φ i j r q ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N)) -
        psV P φ i‖ ≤ √(P.ε j) := by
  set μ := (Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N) with hμ
  have hL := out_lintegral hRun P φ b fs i N hP hR hd hH hN hφ hm j hj0 hj1 r
  rw [← hμ] at hL
  have hmeas := out_measurable P φ i hP hφ hm j r
  have hgm : AEStronglyMeasurable (fun q => out P φ i j r q - psV P φ i) μ :=
    (hmeas.sub_const _).aestronglyMeasurable
  have hsq : Integrable (fun q => ‖out P φ i j r q - psV P φ i‖ ^ 2) μ := by
    refine ⟨hgm.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => by positivity)]
    exact lt_of_le_of_lt hL ENNReal.ofReal_lt_top
  have hg : MemLp (fun q => out P φ i j r q - psV P φ i) 2 μ := (memLp_two_iff_integrable_sq_norm hgm).2 hsq
  have hout : MemLp (out P φ i j r) 2 μ := by
    have h := hg.add (memLp_const (psV P φ i))
    have e : ((fun q => out P φ i j r q - psV P φ i) + fun _ => psV P φ i) = out P φ i j r := by
      funext q
      simp
    rwa [e] at h
  have hI2 : ∫ q, ‖out P φ i j r q - psV P φ i‖ ^ 2 ∂μ ≤ P.ε j := by
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun q => ‖out P φ i j r q - psV P φ i‖ ^ 2)
      (ae_of_all _ fun _ => sq_nonneg _) hsq.1]
    exact ENNReal.toReal_le_of_le_ofReal (psLevels_aux_eps_pos P j).le hL
  refine ⟨hout, hsq, hI2, ?_⟩
  have hint : Integrable (fun q => out P φ i j r q - psV P φ i) μ := hg.integrable one_le_two
  have e : (∫ q, out P φ i j r q ∂μ) - psV P φ i = ∫ q, (out P φ i j r q - psV P φ i) ∂μ := by
    rw [integral_sub (hout.integrable one_le_two) (integrable_const _), integral_const, probReal_univ,
      one_smul]
  have hJ : ‖∫ q, (out P φ i j r q - psV P φ i) ∂μ‖ ^ 2 ≤ ∫ q, ‖out P φ i j r q - psV P φ i‖ ^ 2 ∂μ :=
    (convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2).map_integral_le
      (continuous_norm.pow 2).continuousOn isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _) hint hsq
  rw [e, ← abs_of_nonneg (norm_nonneg (∫ q, (out P φ i j r q - psV P φ i) ∂μ))]
  exact Real.abs_le_sqrt (hJ.trans hI2)

/-- The facts of every class at every level `j₀ ≤ j ≤ j₁` (`out_spec`). -/
def ClassSpec (P : PSParams) (φ : E → ℝ) (i : PSIn E F) (N : NoiseSeq) : Prop :=
  ∀ j, P.j0 ≤ j → j ≤ P.j1 → ∀ r : Fin 3,
    MemLp (out P φ i j r) 2 ((Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N)) ∧
      Integrable (fun q => ‖out P φ i j r q - psV P φ i‖ ^ 2)
        ((Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N)) ∧
      ∫ q, ‖out P φ i j r q - psV P φ i‖ ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N) ≤ P.ε j ∧
      ‖(∫ q, out P φ i j r q ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N)) -
        psV P φ i‖ ≤ √(P.ε j)

/-! ### The decoded output -/

/-- The decoded output is measurable. -/
theorem hat_measurable (P : PSParams) (φ : E → ℝ) (i : PSIn E F) (hP : P.Valid) (hφ : Continuous φ)
    (hm : ‖i.1‖ < P.CE) : Measurable (psHat P φ i) := by
  have hH : Measurable fun x : ((ℕ → E) × (ℕ → ℝ)) × (ℕ × Fin 3) =>
      out P φ i P.j0 x.2.2 x.1 + (P.πJ x.2.1)⁻¹ •
        (out P φ i x.2.1 (x.2.2 + 1) x.1 - out P φ i (x.2.1 - 1) (x.2.2 + 2) x.1) := by
    refine measurable_from_prod_countable_left fun y => ?_
    have h0 := out_measurable P φ i hP hφ hm P.j0 y.2
    have h1 := out_measurable P φ i hP hφ hm y.1 (y.2 + 1)
    have h2 := out_measurable P φ i hP hφ hm (y.1 - 1) (y.2 + 2)
    show Measurable fun x => out P φ i P.j0 y.2 x +
      (P.πJ y.1)⁻¹ • (out P φ i y.1 (y.2 + 1) x - out P φ i (y.1 - 1) (y.2 + 2) x)
    fun_prop
  have hg : Measurable fun p : (ℕ × Fin 3 × (ℕ → E)) × (ℕ → ℝ) => ((p.1.2.2, p.2), (p.1.1, p.1.2.1)) := by
    fun_prop
  have e : psHat P φ i = (fun x : ((ℕ → E) × (ℕ → ℝ)) × (ℕ × Fin 3) =>
      out P φ i P.j0 x.2.2 x.1 + (P.πJ x.2.1)⁻¹ •
        (out P φ i x.2.1 (x.2.2 + 1) x.1 - out P φ i (x.2.1 - 1) (x.2.2 + 2) x.1)) ∘
      (fun p : (ℕ × Fin 3 × (ℕ → E)) × (ℕ → ℝ) => ((p.1.2.2, p.2), (p.1.1, p.1.2.1))) := by
    funext p
    rfl
  rw [e]
  exact hH.comp hg

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] in
/-- The section of the decoded output at a level and a shift. -/
theorem hat_sec (P : PSParams) (φ : E → ℝ) (i : PSIn E F) (j : ℕ) (u : Fin 3) :
    (fun q : (ℕ → E) × (ℕ → ℝ) => psHat P φ i ((j, u, q.1), q.2)) =
      fun q => out P φ i P.j0 u q + (P.πJ j)⁻¹ • (out P φ i j (u + 1) q - out P φ i (j - 1) (u + 2) q) :=
  rfl

omit [BorelSpace E] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- The sections of the decoded output at the levels `j₀ < j ≤ j₁` are square integrable. -/
theorem sec_memLp {P : PSParams} {φ : E → ℝ} {i : PSIn E F} {N : NoiseSeq} (hC : ClassSpec P φ i N)
    (hR : P.Regime) (j : ℕ) (hj : j ∈ Finset.Ioc P.j0 P.j1) (u : Fin 3) :
    MemLp (fun q : (ℕ → E) × (ℕ → ℝ) => psHat P φ i ((j, u, q.1), q.2)) 2
      ((Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N)) := by
  rw [Finset.mem_Ioc] at hj
  have h0 := (hC P.j0 le_rfl hR.j_lt.le u).1
  have h1 := (hC j hj.1.le hj.2 (u + 1)).1
  have h2 := (hC (j - 1) (by omega) (by omega) (u + 2)).1
  rw [hat_sec]
  exact h0.add ((h1.sub h2).const_smul _)

/-- The decoded output is square integrable. -/
theorem hat_memLp {P : PSParams} {φ : E → ℝ} {i : PSIn E F} {N : NoiseSeq} (hC : ClassSpec P φ i N)
    (hP : P.Valid) (hR : P.Regime) (hφ : Continuous φ) (hm : ‖i.1‖ < P.CE) :
    MemLp (psHat P φ i) 2 ((psSeedLaw P).prod (noiseOf N)) := by
  have hmeas := hat_measurable P φ i hP hφ hm
  have hsec : ∀ j ∈ Finset.Ioc P.j0 P.j1, ∀ u : Fin 3,
      Integrable (fun q : (ℕ → E) × (ℕ → ℝ) => ‖psHat P φ i ((j, u, q.1), q.2)‖ ^ 2)
        ((Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N)) := fun j hj u =>
    (memLp_two_iff_integrable_sq_norm (sec_memLp hC hR j hj u).aestronglyMeasurable).1 (sec_memLp hC hR j hj u)
  obtain ⟨hI, -⟩ := psSeed_integral E ℝ P N (fun p => ‖psHat P φ i p‖ ^ 2) hP hR
    (hmeas.norm.pow_const 2).stronglyMeasurable hsec
  exact (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).2 hI

/-! ### Mean -/

omit [BorelSpace E] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- The mean of a section: `m(j₀, u) + (m(j, u + 1) - m(j - 1, u + 2))/π_j`. -/
theorem sec_integral {P : PSParams} {φ : E → ℝ} {i : PSIn E F} {N : NoiseSeq} (hC : ClassSpec P φ i N)
    (hR : P.Regime) (j : ℕ) (hj : j ∈ Finset.Ioc P.j0 P.j1) (u : Fin 3) :
    ∫ q, psHat P φ i ((j, u, q.1), q.2) ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N) =
      (∫ q, out P φ i P.j0 u q ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N)) +
        (P.πJ j)⁻¹ •
          ((∫ q, out P φ i j (u + 1) q ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N)) -
            ∫ q, out P φ i (j - 1) (u + 2) q
              ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N)) := by
  rw [Finset.mem_Ioc] at hj
  have h0 := (hC P.j0 le_rfl hR.j_lt.le u).1.integrable one_le_two
  have h1 := (hC j hj.1.le hj.2 (u + 1)).1.integrable one_le_two
  have h2 := (hC (j - 1) (by omega) (by omega) (u + 2)).1.integrable one_le_two
  change ∫ q, (out P φ i P.j0 u q + (P.πJ j)⁻¹ • (out P φ i j (u + 1) q - out P φ i (j - 1) (u + 2) q))
    ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N) = _
  have h12 : Integrable (fun q => (P.πJ j)⁻¹ • (out P φ i j (u + 1) q - out P φ i (j - 1) (u + 2) q))
      ((Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N)) := (h1.sub h2).smul _
  rw [integral_add h0 h12, integral_smul, integral_sub h1 h2]

/-- The mean of the decoded output is the class average `M(j₁)` at the top level. -/
theorem mean_eq {P : PSParams} {φ : E → ℝ} {i : PSIn E F} {N : NoiseSeq} (hC : ClassSpec P φ i N)
    (hP : P.Valid) (hR : P.Regime) (hφ : Continuous φ) (hm : ‖i.1‖ < P.CE) :
    ∫ p, psHat P φ i p ∂(psSeedLaw P).prod (noiseOf N) =
      ∑ r : Fin 3, (3 : ℝ)⁻¹ •
        ∫ q, out P φ i P.j1 r q ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N) := by
  obtain ⟨-, hI⟩ := psSeed_integral E E P N (psHat P φ i) hP hR
    (hat_measurable P φ i hP hφ hm).stronglyMeasurable
    (fun j hj u => (sec_memLp hC hR j hj u).integrable one_le_two)
  rw [hI]
  set M : ℕ → E := fun j => ∑ r : Fin 3, (3 : ℝ)⁻¹ •
    ∫ q, out P φ i j r q ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N) with hM
  have e : ∀ j ∈ Finset.Ioc P.j0 P.j1, P.πJ j • ∑ u : Fin 3, (3 : ℝ)⁻¹ •
      ∫ q, psHat P φ i ((j, u, q.1), q.2) ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N) =
      P.πJ j • (M P.j0 + (P.πJ j)⁻¹ • (M j - M (j - 1))) := by
    intro j hj
    congr 1
    simp_rw [sec_integral hC hR j hj]
    exact fin3_shift (V := E)
      (fun u => ∫ q, out P φ i P.j0 u q ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N))
      (fun u => ∫ q, out P φ i j u q ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N))
      (fun u => ∫ q, out P φ i (j - 1) u q ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N))
      (P.πJ j)⁻¹
  rw [Finset.sum_congr rfl e]
  exact tele_mean P.πJ M P.j0 P.j1 hR.j_lt.le (psLevels_aux_pi_sum P hR) (fun j _ => (piJ_pos P hR j).ne')

omit [BorelSpace E] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- The class average at the top level is within `ε_{j₁}^{1/2}` of `v`. -/
theorem mean_le {P : PSParams} {φ : E → ℝ} {i : PSIn E F} {N : NoiseSeq} (hC : ClassSpec P φ i N)
    (hR : P.Regime) :
    ‖(∑ r : Fin 3, (3 : ℝ)⁻¹ •
        ∫ q, out P φ i P.j1 r q ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N)) -
      psV P φ i‖ ≤ √(P.ε P.j1) := by
  have h := fun r => (hC P.j1 hR.j_lt.le le_rfl r).2.2.2
  set m : Fin 3 → E := fun r =>
    ∫ q, out P φ i P.j1 r q ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N) with hm
  have e : ∑ r : Fin 3, (3 : ℝ)⁻¹ • m r - psV P φ i = ∑ r : Fin 3, (3 : ℝ)⁻¹ • (m r - psV P φ i) := by
    simp only [Fin.sum_univ_three]
    module
  rw [e]
  calc ‖∑ r : Fin 3, (3 : ℝ)⁻¹ • (m r - psV P φ i)‖
      ≤ ∑ r : Fin 3, ‖(3 : ℝ)⁻¹ • (m r - psV P φ i)‖ := norm_sum_le _ _
    _ = ∑ r : Fin 3, (3 : ℝ)⁻¹ * ‖m r - psV P φ i‖ := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    _ ≤ ∑ r : Fin 3, (3 : ℝ)⁻¹ * √(P.ε P.j1) :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (h r) (by norm_num)
    _ = √(P.ε P.j1) := by
        simp only [Fin.sum_univ_three]
        ring

/-! ### Second moment -/

omit [BorelSpace E] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- The second moment of a section about `v`: at most `2 ε_{j₀} + 4 π_j⁻² (ε_j + ε_{j-1})`. -/
theorem sec_sq_le {P : PSParams} {φ : E → ℝ} {i : PSIn E F} {N : NoiseSeq} (hC : ClassSpec P φ i N)
    (hR : P.Regime) (j : ℕ) (hj : j ∈ Finset.Ioc P.j0 P.j1) (u : Fin 3) :
    ∫ q, ‖psHat P φ i ((j, u, q.1), q.2) - psV P φ i‖ ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N) ≤
      2 * P.ε P.j0 + 4 * ((P.πJ j)⁻¹) ^ 2 * (P.ε j + P.ε (j - 1)) := by
  rw [Finset.mem_Ioc] at hj
  obtain ⟨-, h0i, h0s, -⟩ := hC P.j0 le_rfl hR.j_lt.le u
  obtain ⟨-, h1i, h1s, -⟩ := hC j hj.1.le hj.2 (u + 1)
  obtain ⟨-, h2i, h2s, -⟩ := hC (j - 1) (by omega) (by omega) (u + 2)
  set μ := (Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N) with hμ
  set c := (P.πJ j)⁻¹ with hc
  set v := psV P φ i with hv
  have hB : Integrable (fun q => 2 * ‖out P φ i P.j0 u q - v‖ ^ 2 + 4 * c ^ 2 *
      (‖out P φ i j (u + 1) q - v‖ ^ 2 + ‖out P φ i (j - 1) (u + 2) q - v‖ ^ 2)) μ :=
    (h0i.const_mul 2).add ((h1i.add h2i).const_mul _)
  calc ∫ q, ‖psHat P φ i ((j, u, q.1), q.2) - v‖ ^ 2 ∂μ
      ≤ ∫ q, (2 * ‖out P φ i P.j0 u q - v‖ ^ 2 + 4 * c ^ 2 *
          (‖out P φ i j (u + 1) q - v‖ ^ 2 + ‖out P φ i (j - 1) (u + 2) q - v‖ ^ 2)) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hB (ae_of_all _ fun q =>
          norm_comb_sq_le (out P φ i P.j0 u q) (out P φ i j (u + 1) q) (out P φ i (j - 1) (u + 2) q) v c)
    _ = 2 * ∫ q, ‖out P φ i P.j0 u q - v‖ ^ 2 ∂μ + 4 * c ^ 2 *
          (∫ q, ‖out P φ i j (u + 1) q - v‖ ^ 2 ∂μ + ∫ q, ‖out P φ i (j - 1) (u + 2) q - v‖ ^ 2 ∂μ) := by
        have hA : Integrable (fun q => 2 * ‖out P φ i P.j0 u q - v‖ ^ 2) μ := h0i.const_mul 2
        have hD : Integrable (fun q => 4 * c ^ 2 *
            (‖out P φ i j (u + 1) q - v‖ ^ 2 + ‖out P φ i (j - 1) (u + 2) q - v‖ ^ 2)) μ :=
          (h1i.add h2i).const_mul _
        rw [integral_add hA hD, integral_const_mul, integral_const_mul, integral_add h1i h2i]
    _ ≤ 2 * P.ε P.j0 + 4 * c ^ 2 * (P.ε j + P.ε (j - 1)) := by
        gcongr

/-- The second moment of the decoded output about `v` is at most `c/K`. -/
theorem sq_le {P : PSParams} {φ : E → ℝ} {i : PSIn E F} {N : NoiseSeq} (hC : ClassSpec P φ i N)
    (hP : P.Valid) (hR : P.Regime) (hφ : Continuous φ) (hm : ‖i.1‖ < P.CE) :
    ∫ p, ‖psHat P φ i p - psV P φ i‖ ^ 2 ∂(psSeedLaw P).prod (noiseOf N) ≤ P.c / P.K := by
  have hsm : StronglyMeasurable fun p => ‖psHat P φ i p - psV P φ i‖ ^ 2 :=
    (((hat_measurable P φ i hP hφ hm).sub_const _).norm.pow_const 2).stronglyMeasurable
  have hsec : ∀ j ∈ Finset.Ioc P.j0 P.j1, ∀ u : Fin 3,
      Integrable (fun q : (ℕ → E) × (ℕ → ℝ) => ‖psHat P φ i ((j, u, q.1), q.2) - psV P φ i‖ ^ 2)
        ((Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N)) := by
    intro j hj u
    have h := (sec_memLp hC hR j hj u).sub (memLp_const (psV P φ i))
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h
  obtain ⟨-, hI⟩ := psSeed_integral E ℝ P N _ hP hR hsm hsec
  rw [hI]
  refine le_trans ?_ (sq_sum_le P hP hR)
  refine Finset.sum_le_sum fun j hj => ?_
  rw [smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (piJ_pos P hR j).le
  calc ∑ u : Fin 3, (3 : ℝ)⁻¹ • ∫ q, ‖psHat P φ i ((j, u, q.1), q.2) - psV P φ i‖ ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod (noiseOf N)
      ≤ ∑ u : Fin 3, (3 : ℝ)⁻¹ * (2 * P.ε P.j0 + 4 * ((P.πJ j)⁻¹) ^ 2 * (P.ε j + P.ε (j - 1))) :=
        Finset.sum_le_sum fun u _ => by
          rw [smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (sec_sq_le hC hR j hj u) (by norm_num)
    _ = 2 * P.ε P.j0 + 4 * ((P.πJ j)⁻¹) ^ 2 * (P.ε j + P.ε (j - 1)) := by
        simp only [Fin.sum_univ_three]
        ring

end TeleAux

open TeleAux in
/-- **Lemma "The telescoping sum"**: the decoded output is square integrable, its mean is within `c/K` of `psV` and its second
moment about `psV` is at most `c/K`. -/
theorem psTele_of (hRun : PSRunSpec) : PSTeleSpec := by
  intro E F _ _ _ _ _ _ _ _ _ _ P φ b fs i N hP hR hd hH hN
  have hφ : Continuous φ := continuousOn_univ.1 (ConvexOn.continuousOn isOpen_univ hH.convex)
  have hm : ‖i.1‖ < P.CE := lt_of_le_of_lt hH.m_le hP.Cm_lt
  have hC : ClassSpec P φ i N := fun j hj0 hj1 r =>
    out_spec hRun P φ b fs i N hP hR hd hH hN hφ hm j hj0 hj1 r
  refine ⟨hat_memLp hC hP hR hφ hm, ?_, sq_le hC hP hR hφ hm⟩
  rw [mean_eq hC hP hR hφ hm]
  exact (mean_le hC hR).trans (sqrt_eps_j1_le P hP)

end BcoDim.Persp
