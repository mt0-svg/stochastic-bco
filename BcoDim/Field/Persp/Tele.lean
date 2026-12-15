/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Persp.Run
public import BcoDim.Field.Persp.Seed
public import BcoDim.Field.Persp.SlotLaw
public import BcoDim.Persp.Tele

/-!
# Lemma "The telescoping sum" against a random oracle: the decoded output of the interleaved schedule

`psTeleF_of : PSRunSpecF → PSTeleSpecF`, the field form of BcoDim/Persp/Tele.lean (Theorem "The solve" of
the paper, read for random losses). The run of class `r` at level `j` reads, under the directions and the
rounds' parameters, inputs of the one law `iLaw (psLawsF O)` whatever `r` (`psSlotLawF`): this is where the field's
i.i.d. rounds give one law of output per level. Lemma "A run at level j" (`PSRunSpecF`) then bounds each class, and the mean and the
second moment of the decoded output follow as in the N3 proof (the algebra `TeleAux.fin3_shift`, `tele_mean`,
`norm_comb_sq_le` and the constants `sq_sum_le`, `sqrt_eps_j1_le` are imported), with the seed formula for the noise
factor `O.seqLaw` (`psSeed_integralF`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Persp

namespace TeleAux

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F]

/-- The output of the run at level `j` on the inputs of class `r`. -/
noncomputable def outF (P : PSParams) (O : ROracle E) (i : PSIn E F) (j : ℕ) (r : Fin 3) (q : (ℕ → E) × (ℕ → O.Θ)) :
    E :=
  psRunOutF P O i j (psClassInF r q.1 q.2)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The inputs of a class are measurable in the directions and the noise. -/
theorem classInF_measurable {Θ : Type} [MeasurableSpace Θ] (r : Fin 3) :
    Measurable fun q : (ℕ → E) × (ℕ → Θ) => psClassInF r q.1 q.2 := by
  unfold psClassInF
  fun_prop

/-- The output of a run on the inputs of a class is measurable. -/
theorem outF_measurable (P : PSParams) (O : ROracle E) (i : PSIn E F) (hP : P.Valid)
    (hm : ‖i.1‖ < P.CE) (j : ℕ) (r : Fin 3) : Measurable (outF P O i j r) :=
  (psRunF_measurable E F P O i j hP hm).1.comp (classInF_measurable r)

/-- Lemma "A run at level j" transferred to the inputs of a class: `E |v^{(j, r)} - v|² ≤ ε_j` under the directions and the
noise. -/
theorem outF_lintegral (hRun : PSRunSpecF) (P : PSParams) (O : ROracle E) (φ : E → ℝ) (b : E → ℝ≥0∞) (fs : ℝ)
    (i : PSIn E F) (hP : P.Valid) (hR : P.Regime) (hd : Module.finrank ℝ E = P.d) (hH : PSHyp P φ b fs i)
    (hO : PSOracleF O φ i) (hm : ‖i.1‖ < P.CE) (j : ℕ) (hj0 : P.j0 ≤ j) (hj1 : j ≤ P.j1)
    (r : Fin 3) :
    ∫⁻ q, ENNReal.ofReal (‖outF P O i j r q - psV P φ i‖ ^ 2)
        ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw ≤ ENNReal.ofReal (P.ε j) := by
  have hmap := psSlotLawF E O r
  have hf : Measurable fun ξ : ℕ → E × O.Θ × O.Θ => ENNReal.ofReal (‖psRunOutF P O i j ξ - psV P φ i‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp
      ((((psRunF_measurable E F P O i j hP hm).1.sub_const (psV P φ i)).norm).pow_const 2)
  have h := (hRun E F P O φ b fs i j hP hR hd hH hO hj0 hj1).1
  rw [← hmap, lintegral_map hf (classInF_measurable r)] at h
  exact h

/-- One class at a level `j₀ ≤ j ≤ j₁`: its output is square integrable, its mean square error is at most `ε_j`, and
its mean lies within `ε_j^{1/2}` of `v`. -/
theorem outF_spec (hRun : PSRunSpecF) (P : PSParams) (O : ROracle E) (φ : E → ℝ) (b : E → ℝ≥0∞) (fs : ℝ)
    (i : PSIn E F) (hP : P.Valid) (hR : P.Regime) (hd : Module.finrank ℝ E = P.d) (hH : PSHyp P φ b fs i)
    (hO : PSOracleF O φ i) (hm : ‖i.1‖ < P.CE) (j : ℕ) (hj0 : P.j0 ≤ j) (hj1 : j ≤ P.j1)
    (r : Fin 3) :
    MemLp (outF P O i j r) 2 ((Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw) ∧
      Integrable (fun q => ‖outF P O i j r q - psV P φ i‖ ^ 2)
        ((Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw) ∧
      ∫ q, ‖outF P O i j r q - psV P φ i‖ ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw ≤ P.ε j ∧
      ‖(∫ q, outF P O i j r q ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw) -
        psV P φ i‖ ≤ √(P.ε j) := by
  set μ := (Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw with hμ
  have hL := outF_lintegral hRun P O φ b fs i hP hR hd hH hO hm j hj0 hj1 r
  rw [← hμ] at hL
  have hmeas := outF_measurable P O i hP hm j r
  have hgm : AEStronglyMeasurable (fun q => outF P O i j r q - psV P φ i) μ :=
    (hmeas.sub_const _).aestronglyMeasurable
  have hsq : Integrable (fun q => ‖outF P O i j r q - psV P φ i‖ ^ 2) μ := by
    refine ⟨hgm.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => by positivity)]
    exact lt_of_le_of_lt hL ENNReal.ofReal_lt_top
  have hg : MemLp (fun q => outF P O i j r q - psV P φ i) 2 μ := (memLp_two_iff_integrable_sq_norm hgm).2 hsq
  have hout : MemLp (outF P O i j r) 2 μ := by
    have h := hg.add (memLp_const (psV P φ i))
    have e : ((fun q => outF P O i j r q - psV P φ i) + fun _ => psV P φ i) = outF P O i j r := by
      funext q
      simp
    rwa [e] at h
  have hI2 : ∫ q, ‖outF P O i j r q - psV P φ i‖ ^ 2 ∂μ ≤ P.ε j := by
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun q => ‖outF P O i j r q - psV P φ i‖ ^ 2)
      (ae_of_all _ fun _ => sq_nonneg _) hsq.1]
    exact ENNReal.toReal_le_of_le_ofReal (psLevels_aux_eps_pos P j).le hL
  refine ⟨hout, hsq, hI2, ?_⟩
  have hint : Integrable (fun q => outF P O i j r q - psV P φ i) μ := hg.integrable one_le_two
  have e : (∫ q, outF P O i j r q ∂μ) - psV P φ i = ∫ q, (outF P O i j r q - psV P φ i) ∂μ := by
    rw [integral_sub (hout.integrable one_le_two) (integrable_const _), integral_const, probReal_univ,
      one_smul]
  have hJ : ‖∫ q, (outF P O i j r q - psV P φ i) ∂μ‖ ^ 2 ≤ ∫ q, ‖outF P O i j r q - psV P φ i‖ ^ 2 ∂μ :=
    (convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2).map_integral_le
      (continuous_norm.pow 2).continuousOn isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _) hint hsq
  rw [e, ← abs_of_nonneg (norm_nonneg (∫ q, (outF P O i j r q - psV P φ i) ∂μ))]
  exact Real.abs_le_sqrt (hJ.trans hI2)

/-- The facts of every class at every level `j₀ ≤ j ≤ j₁` (`outF_spec`). -/
def ClassSpecF (P : PSParams) (O : ROracle E) (φ : E → ℝ) (i : PSIn E F) : Prop :=
  ∀ j, P.j0 ≤ j → j ≤ P.j1 → ∀ r : Fin 3,
    MemLp (outF P O i j r) 2 ((Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw) ∧
      Integrable (fun q => ‖outF P O i j r q - psV P φ i‖ ^ 2)
        ((Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw) ∧
      ∫ q, ‖outF P O i j r q - psV P φ i‖ ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw ≤ P.ε j ∧
      ‖(∫ q, outF P O i j r q ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw) -
        psV P φ i‖ ≤ √(P.ε j)

/-! ### The decoded output -/

/-- The decoded output is measurable. -/
theorem hatF_measurable (P : PSParams) (O : ROracle E) (i : PSIn E F) (hP : P.Valid)
    (hm : ‖i.1‖ < P.CE) : Measurable (psHatF P O i) := by
  have hH : Measurable fun x : ((ℕ → E) × (ℕ → O.Θ)) × (ℕ × Fin 3) =>
      outF P O i P.j0 x.2.2 x.1 + (P.πJ x.2.1)⁻¹ •
        (outF P O i x.2.1 (x.2.2 + 1) x.1 - outF P O i (x.2.1 - 1) (x.2.2 + 2) x.1) := by
    refine measurable_from_prod_countable_left fun y => ?_
    have h0 := outF_measurable P O i hP hm P.j0 y.2
    have h1 := outF_measurable P O i hP hm y.1 (y.2 + 1)
    have h2 := outF_measurable P O i hP hm (y.1 - 1) (y.2 + 2)
    show Measurable fun x => outF P O i P.j0 y.2 x +
      (P.πJ y.1)⁻¹ • (outF P O i y.1 (y.2 + 1) x - outF P O i (y.1 - 1) (y.2 + 2) x)
    fun_prop
  have hg : Measurable fun p : (ℕ × Fin 3 × (ℕ → E)) × (ℕ → O.Θ) => ((p.1.2.2, p.2), (p.1.1, p.1.2.1)) := by
    fun_prop
  have e : psHatF P O i = (fun x : ((ℕ → E) × (ℕ → O.Θ)) × (ℕ × Fin 3) =>
      outF P O i P.j0 x.2.2 x.1 + (P.πJ x.2.1)⁻¹ •
        (outF P O i x.2.1 (x.2.2 + 1) x.1 - outF P O i (x.2.1 - 1) (x.2.2 + 2) x.1)) ∘
      (fun p : (ℕ × Fin 3 × (ℕ → E)) × (ℕ → O.Θ) => ((p.1.2.2, p.2), (p.1.1, p.1.2.1))) := by
    funext p
    rfl
  rw [e]
  exact hH.comp hg

omit [FiniteDimensional ℝ E] [BorelSpace E] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- The section of the decoded output at a level and a shift. -/
theorem hatF_sec (P : PSParams) (O : ROracle E) (i : PSIn E F) (j : ℕ) (u : Fin 3) :
    (fun q : (ℕ → E) × (ℕ → O.Θ) => psHatF P O i ((j, u, q.1), q.2)) =
      fun q => outF P O i P.j0 u q + (P.πJ j)⁻¹ • (outF P O i j (u + 1) q - outF P O i (j - 1) (u + 2) q) :=
  rfl

omit [BorelSpace E] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- The sections of the decoded output at the levels `j₀ < j ≤ j₁` are square integrable. -/
theorem secF_memLp {P : PSParams} {φ : E → ℝ} {i : PSIn E F} {O : ROracle E} (hC : ClassSpecF P O φ i)
    (hR : P.Regime) (j : ℕ) (hj : j ∈ Finset.Ioc P.j0 P.j1) (u : Fin 3) :
    MemLp (fun q : (ℕ → E) × (ℕ → O.Θ) => psHatF P O i ((j, u, q.1), q.2)) 2
      ((Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw) := by
  rw [Finset.mem_Ioc] at hj
  have h0 := (hC P.j0 le_rfl hR.j_lt.le u).1
  have h1 := (hC j hj.1.le hj.2 (u + 1)).1
  have h2 := (hC (j - 1) (by omega) (by omega) (u + 2)).1
  rw [hatF_sec]
  exact h0.add ((h1.sub h2).const_smul _)

/-- The decoded output is square integrable. -/
theorem hatF_memLp {P : PSParams} {φ : E → ℝ} {i : PSIn E F} {O : ROracle E} (hC : ClassSpecF P O φ i)
    (hP : P.Valid) (hR : P.Regime) (hm : ‖i.1‖ < P.CE) :
    MemLp (psHatF P O i) 2 ((psSeedLaw P).prod O.seqLaw) := by
  have hmeas := hatF_measurable P O i hP hm
  have hsec : ∀ j ∈ Finset.Ioc P.j0 P.j1, ∀ u : Fin 3,
      Integrable (fun q : (ℕ → E) × (ℕ → O.Θ) => ‖psHatF P O i ((j, u, q.1), q.2)‖ ^ 2)
        ((Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw) := fun j hj u =>
    (memLp_two_iff_integrable_sq_norm (secF_memLp hC hR j hj u).aestronglyMeasurable).1 (secF_memLp hC hR j hj u)
  obtain ⟨hI, -⟩ := psSeed_integralF E (ℕ → O.Θ) ℝ P O.seqLaw (fun p => ‖psHatF P O i p‖ ^ 2) hP hR
    (hmeas.norm.pow_const 2).stronglyMeasurable hsec
  exact (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).2 hI

/-! ### Mean -/

omit [BorelSpace E] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- The mean of a section: `m(j₀, u) + (m(j, u + 1) - m(j - 1, u + 2))/π_j`. -/
theorem secF_integral {P : PSParams} {φ : E → ℝ} {i : PSIn E F} {O : ROracle E} (hC : ClassSpecF P O φ i)
    (hR : P.Regime) (j : ℕ) (hj : j ∈ Finset.Ioc P.j0 P.j1) (u : Fin 3) :
    ∫ q, psHatF P O i ((j, u, q.1), q.2) ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw =
      (∫ q, outF P O i P.j0 u q ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw) +
        (P.πJ j)⁻¹ •
          ((∫ q, outF P O i j (u + 1) q ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw) -
            ∫ q, outF P O i (j - 1) (u + 2) q
              ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw) := by
  rw [Finset.mem_Ioc] at hj
  have h0 := (hC P.j0 le_rfl hR.j_lt.le u).1.integrable one_le_two
  have h1 := (hC j hj.1.le hj.2 (u + 1)).1.integrable one_le_two
  have h2 := (hC (j - 1) (by omega) (by omega) (u + 2)).1.integrable one_le_two
  change ∫ q, (outF P O i P.j0 u q + (P.πJ j)⁻¹ • (outF P O i j (u + 1) q - outF P O i (j - 1) (u + 2) q))
    ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw = _
  have h12 : Integrable (fun q => (P.πJ j)⁻¹ • (outF P O i j (u + 1) q - outF P O i (j - 1) (u + 2) q))
      ((Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw) := (h1.sub h2).smul _
  rw [integral_add h0 h12, integral_smul, integral_sub h1 h2]

/-- The mean of the decoded output is the class average `M(j₁)` at the top level. -/
theorem meanF_eq {P : PSParams} {φ : E → ℝ} {i : PSIn E F} {O : ROracle E} (hC : ClassSpecF P O φ i)
    (hP : P.Valid) (hR : P.Regime) (hm : ‖i.1‖ < P.CE) :
    ∫ p, psHatF P O i p ∂(psSeedLaw P).prod O.seqLaw =
      ∑ r : Fin 3, (3 : ℝ)⁻¹ •
        ∫ q, outF P O i P.j1 r q ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw := by
  obtain ⟨-, hI⟩ := psSeed_integralF E (ℕ → O.Θ) E P O.seqLaw (psHatF P O i) hP hR
    (hatF_measurable P O i hP hm).stronglyMeasurable
    (fun j hj u => (secF_memLp hC hR j hj u).integrable one_le_two)
  rw [hI]
  set M : ℕ → E := fun j => ∑ r : Fin 3, (3 : ℝ)⁻¹ •
    ∫ q, outF P O i j r q ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw with hM
  have e : ∀ j ∈ Finset.Ioc P.j0 P.j1, P.πJ j • ∑ u : Fin 3, (3 : ℝ)⁻¹ •
      ∫ q, psHatF P O i ((j, u, q.1), q.2) ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw =
      P.πJ j • (M P.j0 + (P.πJ j)⁻¹ • (M j - M (j - 1))) := by
    intro j hj
    congr 1
    simp_rw [secF_integral hC hR j hj]
    exact fin3_shift (V := E)
      (fun u => ∫ q, outF P O i P.j0 u q ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw)
      (fun u => ∫ q, outF P O i j u q ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw)
      (fun u => ∫ q, outF P O i (j - 1) u q ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw)
      (P.πJ j)⁻¹
  rw [Finset.sum_congr rfl e]
  exact tele_mean P.πJ M P.j0 P.j1 hR.j_lt.le (psLevels_aux_pi_sum P hR) (fun j _ => (piJ_pos P hR j).ne')

omit [BorelSpace E] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- The class average at the top level is within `ε_{j₁}^{1/2}` of `v`. -/
theorem meanF_le {P : PSParams} {φ : E → ℝ} {i : PSIn E F} {O : ROracle E} (hC : ClassSpecF P O φ i)
    (hR : P.Regime) :
    ‖(∑ r : Fin 3, (3 : ℝ)⁻¹ •
        ∫ q, outF P O i P.j1 r q ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw) -
      psV P φ i‖ ≤ √(P.ε P.j1) := by
  have h := fun r => (hC P.j1 hR.j_lt.le le_rfl r).2.2.2
  set m : Fin 3 → E := fun r =>
    ∫ q, outF P O i P.j1 r q ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw with hm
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
theorem secF_sq_le {P : PSParams} {φ : E → ℝ} {i : PSIn E F} {O : ROracle E} (hC : ClassSpecF P O φ i)
    (hR : P.Regime) (j : ℕ) (hj : j ∈ Finset.Ioc P.j0 P.j1) (u : Fin 3) :
    ∫ q, ‖psHatF P O i ((j, u, q.1), q.2) - psV P φ i‖ ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw ≤
      2 * P.ε P.j0 + 4 * ((P.πJ j)⁻¹) ^ 2 * (P.ε j + P.ε (j - 1)) := by
  rw [Finset.mem_Ioc] at hj
  obtain ⟨-, h0i, h0s, -⟩ := hC P.j0 le_rfl hR.j_lt.le u
  obtain ⟨-, h1i, h1s, -⟩ := hC j hj.1.le hj.2 (u + 1)
  obtain ⟨-, h2i, h2s, -⟩ := hC (j - 1) (by omega) (by omega) (u + 2)
  set μ := (Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw with hμ
  set c := (P.πJ j)⁻¹ with hc
  set v := psV P φ i with hv
  have hB : Integrable (fun q => 2 * ‖outF P O i P.j0 u q - v‖ ^ 2 + 4 * c ^ 2 *
      (‖outF P O i j (u + 1) q - v‖ ^ 2 + ‖outF P O i (j - 1) (u + 2) q - v‖ ^ 2)) μ :=
    (h0i.const_mul 2).add ((h1i.add h2i).const_mul _)
  calc ∫ q, ‖psHatF P O i ((j, u, q.1), q.2) - v‖ ^ 2 ∂μ
      ≤ ∫ q, (2 * ‖outF P O i P.j0 u q - v‖ ^ 2 + 4 * c ^ 2 *
          (‖outF P O i j (u + 1) q - v‖ ^ 2 + ‖outF P O i (j - 1) (u + 2) q - v‖ ^ 2)) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hB (ae_of_all _ fun q =>
          norm_comb_sq_le (outF P O i P.j0 u q) (outF P O i j (u + 1) q) (outF P O i (j - 1) (u + 2) q) v c)
    _ = 2 * ∫ q, ‖outF P O i P.j0 u q - v‖ ^ 2 ∂μ + 4 * c ^ 2 *
          (∫ q, ‖outF P O i j (u + 1) q - v‖ ^ 2 ∂μ + ∫ q, ‖outF P O i (j - 1) (u + 2) q - v‖ ^ 2 ∂μ) := by
        have hA : Integrable (fun q => 2 * ‖outF P O i P.j0 u q - v‖ ^ 2) μ := h0i.const_mul 2
        have hD : Integrable (fun q => 4 * c ^ 2 *
            (‖outF P O i j (u + 1) q - v‖ ^ 2 + ‖outF P O i (j - 1) (u + 2) q - v‖ ^ 2)) μ :=
          (h1i.add h2i).const_mul _
        rw [integral_add hA hD, integral_const_mul, integral_const_mul, integral_add h1i h2i]
    _ ≤ 2 * P.ε P.j0 + 4 * c ^ 2 * (P.ε j + P.ε (j - 1)) := by
        gcongr

/-- The second moment of the decoded output about `v` is at most `c/K`. -/
theorem sqF_le {P : PSParams} {φ : E → ℝ} {i : PSIn E F} {O : ROracle E} (hC : ClassSpecF P O φ i)
    (hP : P.Valid) (hR : P.Regime) (hm : ‖i.1‖ < P.CE) :
    ∫ p, ‖psHatF P O i p - psV P φ i‖ ^ 2 ∂(psSeedLaw P).prod O.seqLaw ≤ P.c / P.K := by
  have hsm : StronglyMeasurable fun p => ‖psHatF P O i p - psV P φ i‖ ^ 2 :=
    (((hatF_measurable P O i hP hm).sub_const _).norm.pow_const 2).stronglyMeasurable
  have hsec : ∀ j ∈ Finset.Ioc P.j0 P.j1, ∀ u : Fin 3,
      Integrable (fun q : (ℕ → E) × (ℕ → O.Θ) => ‖psHatF P O i ((j, u, q.1), q.2) - psV P φ i‖ ^ 2)
        ((Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw) := by
    intro j hj u
    have h := (secF_memLp hC hR j hj u).sub (memLp_const (psV P φ i))
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h
  obtain ⟨-, hI⟩ := psSeed_integralF E (ℕ → O.Θ) ℝ P O.seqLaw _ hP hR hsm hsec
  rw [hI]
  refine le_trans ?_ (sq_sum_le P hP hR)
  refine Finset.sum_le_sum fun j hj => ?_
  rw [smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (piJ_pos P hR j).le
  calc ∑ u : Fin 3, (3 : ℝ)⁻¹ • ∫ q, ‖psHatF P O i ((j, u, q.1), q.2) - psV P φ i‖ ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => stdGaussian E).prod O.seqLaw
      ≤ ∑ u : Fin 3, (3 : ℝ)⁻¹ * (2 * P.ε P.j0 + 4 * ((P.πJ j)⁻¹) ^ 2 * (P.ε j + P.ε (j - 1))) :=
        Finset.sum_le_sum fun u _ => by
          rw [smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (secF_sq_le hC hR j hj u) (by norm_num)
    _ = 2 * P.ε P.j0 + 4 * ((P.πJ j)⁻¹) ^ 2 * (P.ε j + P.ε (j - 1)) := by
        simp only [Fin.sum_univ_three]
        ring

end TeleAux

open TeleAux in
/-- **Lemma "The telescoping sum"**: the decoded output is square integrable, its mean is within `c/K` of `psV` and its second
moment about `psV` is at most `c/K`. -/
theorem psTeleF_of (hRun : PSRunSpecF) : PSTeleSpecF := by
  intro E F _ _ _ _ _ _ _ _ _ _ P O φ b fs i hP hR hd hH hO
  have hm : ‖i.1‖ < P.CE := lt_of_le_of_lt hH.m_le hP.Cm_lt
  have hC : ClassSpecF P O φ i := fun j hj0 hj1 r =>
    outF_spec hRun P O φ b fs i hP hR hd hH hO hm j hj0 hj1 r
  refine ⟨hatF_memLp hC hP hR hm, ?_, sqF_le hC hP hR hm⟩
  rw [meanF_eq hC hP hR hm]
  exact (meanF_le hC hR).trans (sqrt_eps_j1_le P hP)

end BcoDim.Persp
