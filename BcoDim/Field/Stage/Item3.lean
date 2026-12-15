/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Stage.Couple
public import BcoDim.Field.Stage.PairMom
public import BcoDim.Field.Stage.Step
public import BcoDim.Stage.Gauss.Pisier
public import BcoDim.Stage.Mom.Item3

@[expose] public section

/-!
# Item 3 of the field stage at the moment `p = 2q`

The chain with the exact gradient of the field stage, `x̃`, reads the state `x` of the stage: at the stage's point
`z = c + x` it injects the noise `-k Σ_i ζ̄_i W_i + (η κ/4)(2 B₀ P)^{1/2} Ξ` (`tX`), where `ζ̄_i = zbar (β_i)` is the
mean over the probe of the noise of the stage pair of block `i` and `P` is the padding the stage reads. The padding
terms cancel, and the stage and `x̃` differ at a step by `Φ - h' Σ_i Y(W_i, β_i)` (`cXF_sub_tX`): `Φ` the difference
of the exact drifts, `h' = h/(2B₀)`, `Y = (κ/2) F_β(W) W - ∇f̂(z)` with `F_β(w) = ev(β 0)(z + s w) - ev(β 1)(z - s w) -
ζ̄(β)` (`pairY`). For each block `F_β` is centred under the probe and `2sL`-Lipschitz at the observations' Lipschitz
constant `L`, so the pair moment holds at every block (`pairMomF`); `Y` is centred over the probe and the block
jointly (the noise has mean zero over the block at every point, `ζ̄` has mean zero, the probe has mean zero), and the
`B₀` pairs `(W_i, β_i)` are independent of law `γ ⊗ P^{⊗4}` (`lintegral_cinLawF_blocks`). The step at the moment
`2q` is then N3's with the same constant `item3Mom_c` (`item3MomF_step`), the coupling of `Field/Stage/Couple`
replaces N3's, and Markov's inequality gives item 3 with N3's `item3Fail` (`item3MomF`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage.N3

open BcoDim BcoDim.Count BcoDim.Stage

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-! ### The pair of a block and the chain with the exact gradient -/

section Defs

variable (P : OctParams) (O : ROracle E) (φ : E → ℝ)

/-- The mean over the probe of the noise of the stage pair of a block at the point `z`. -/
def zbar (s : ℝ) (z : E) (b : Fin 4 → O.Θ) : ℝ := ∫ w, zBlk O φ (z + s • w) (z - s • w) b ∂stdGaussian E

/-- The centred read difference of the stage pair of a block: `Δ(w) + ξ(b, w) - ζ̄(b)`. -/
def pairF (s : ℝ) (z : E) (b : Fin 4 → O.Θ) (w : E) : ℝ :=
  (φ (z + s • w) - φ (z - s • w)) + (zBlk O φ (z + s • w) (z - s • w) b - zbar O φ s z b)

/-- The error of one pair of a step against the exact gradient, as a function of the probe and the block. -/
def pairY (z : E) (p : E × (Fin 4 → O.Θ)) : E := (P.κ / 2 * pairF O φ P.s z p.2 p.1) • p.1 - steinGrad φ P.s z

/-- The law of the probe and the block of one pair. -/
abbrev pairLaw (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (O : ROracle E) : Measure (E × (Fin 4 → O.Θ)) :=
  (stdGaussian E).prod (Measure.pi fun _ : Fin 4 => O.P)

/-- The new point of the chain with the exact gradient, from its state `q'` and the stage's state `q`: the exact
drift, the means over the probes of the pair noises and the stage's padding. -/
def tX (q q' : StState E) (ζ : CInF E P.B0 O.Θ) : E :=
  driftExN P φ q' -
      ∑ i : Fin P.B0, (P.h / 2 * P.κ / (2 * P.B0) * zbar O φ P.s (q.1 + q.2.1) (ζ.2 i)) • ζ.1.1 i.castSucc +
    (P.η * P.κ / 4 * Real.sqrt (2 * P.B0 * cPad P O q ζ)) • ζ.1.1 (Fin.last P.B0)

/-- The joint step of the stage and the chain with the exact gradient. -/
def pairStepF (p : StState E × StState E) (ζ : CInF E P.B0 O.Θ) : StState E × StState E :=
  (cStep (burnN P) (cXF P O) p.1 ζ, cStep (burnN P) (tX P O φ p.1) p.2 ζ)

/-- The joint path of the stage and the chain with the exact gradient from `(y, 0, 0, 0)` twice. -/
def pairPathF (y : E) (ω : Fin (nstepsN P) → CInF E P.B0 O.Θ) : StState E × StState E :=
  pathMap (pairStepF P O φ) (nstepsN P) (stageInit y, stageInit y) ω

end Defs

/-! ### Measurability and the identity of a step -/

section Meas

variable (P : OctParams) (O : ROracle E) (φ : E → ℝ)

theorem measurable_zBlk_joint (hφ : Measurable φ) (s : ℝ) :
    Measurable fun p : (E × (Fin 4 → O.Θ)) × E => zBlk O φ (p.1.1 + s • p.2) (p.1.1 - s • p.2) p.1.2 := by
  have ha : Measurable fun p : (E × (Fin 4 → O.Θ)) × E => p.1.1 + s • p.2 :=
    (measurable_fst.comp measurable_fst).add (measurable_snd.const_smul s)
  have hb : Measurable fun p : (E × (Fin 4 → O.Θ)) × E => p.1.1 - s • p.2 :=
    (measurable_fst.comp measurable_fst).sub (measurable_snd.const_smul s)
  have hβ : ∀ r : Fin 4, Measurable fun p : (E × (Fin 4 → O.Θ)) × E => p.1.2 r := fun r =>
    (measurable_pi_apply r).comp (measurable_snd.comp measurable_fst)
  unfold zBlk
  exact ((measurable_ev_comp O (hβ 0) ha).sub (hφ.comp ha)).sub ((measurable_ev_comp O (hβ 1) hb).sub (hφ.comp hb))

theorem measurable_zbar (hφ : Measurable φ) (s : ℝ) :
    Measurable fun p : E × (Fin 4 → O.Θ) => zbar O φ s p.1 p.2 :=
  ((measurable_zBlk_joint O φ hφ s).stronglyMeasurable.integral_prod_right' (ν := stdGaussian E)).measurable

theorem measurable_pairF (hφ : Measurable φ) (s : ℝ) (z : E) :
    Measurable fun p : E × (Fin 4 → O.Θ) => pairF O φ s z p.2 p.1 := by
  have h1 : Measurable fun p : E × (Fin 4 → O.Θ) => zBlk O φ (z + s • p.1) (z - s • p.1) p.2 :=
    (measurable_zBlk_joint O φ hφ s).comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
  have h2 : Measurable fun p : E × (Fin 4 → O.Θ) => zbar O φ s z p.2 :=
    (measurable_zbar O φ hφ s).comp (measurable_const.prodMk measurable_snd)
  unfold pairF
  exact ((hφ.comp (measurable_const.add (measurable_fst.const_smul s))).sub
    (hφ.comp (measurable_const.sub (measurable_fst.const_smul s)))).add (h1.sub h2)

theorem measurable_pairY (hφ : Measurable φ) (z : E) : Measurable (pairY P O φ z) := by
  unfold pairY
  exact ((measurable_const.mul (measurable_pairF O φ hφ P.s z)).smul measurable_fst).sub_const _

theorem measurable_tX (hφ : Measurable φ) (hg : Continuous (steinGrad φ P.s)) :
    Measurable fun p : (StState E × StState E) × CInF E P.B0 O.Θ => tX P O φ p.1.1 p.1.2 p.2 := by
  have hq : Measurable fun p : (StState E × StState E) × CInF E P.B0 O.Θ => p.1.1 :=
    measurable_fst.comp measurable_fst
  have hq' : Measurable fun p : (StState E × StState E) × CInF E P.B0 O.Θ => p.1.2 :=
    measurable_snd.comp measurable_fst
  have hz : Measurable fun p : (StState E × StState E) × CInF E P.B0 O.Θ => p.1.1.1 + p.1.1.2.1 :=
    (measurable_fst.comp hq).add (measurable_fst.comp (measurable_snd.comp hq))
  have hV : ∀ j : Fin (P.B0 + 1), Measurable fun p : (StState E × StState E) × CInF E P.B0 O.Θ => p.2.1.1 j :=
    fun j => (measurable_pi_apply j).comp (measurable_fst.comp (measurable_fst.comp measurable_snd))
  have hb : ∀ i : Fin P.B0, Measurable fun p : (StState E × StState E) × CInF E P.B0 O.Θ => p.2.2 i :=
    fun i => (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  unfold tX
  refine (((measurable_driftExN P φ hg).comp hq').sub (Finset.measurable_sum _ fun i _ =>
    (measurable_const.mul ((measurable_zbar O φ hφ P.s).comp (hz.prodMk (hb i)))).smul (hV _))).add ?_
  exact (measurable_const.mul ((measurable_const.mul ((measurable_cPad P O).comp
    (hq.prodMk measurable_snd))).sqrt)).smul (hV _)

omit [BorelSpace E] in
/-- The stage and the chain with the exact gradient differ at a step by the difference of the exact drifts and
`h' Σ_i Y(W_i, β_i)`. -/
theorem cXF_sub_tX (hB : 0 < P.B0) (q q' : StState E) (ζ : CInF E P.B0 O.Θ) :
    cXF P O q ζ - tX P O φ q q' ζ =
      (driftExN P φ q - driftExN P φ q') -
        (P.h / 2 / P.B0) • ∑ i : Fin P.B0, pairY P O φ (q.1 + q.2.1) (ζ.1.1 i.castSucc, ζ.2 i) := by
  have hB' : (P.B0 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hB.ne'
  have hF : ∀ i : Fin P.B0, pairF O φ P.s (q.1 + q.2.1) (ζ.2 i) (ζ.1.1 i.castSucc) =
      cDiff P O q ζ i - zbar O φ P.s (q.1 + q.2.1) (ζ.2 i) := fun i => by
    unfold pairF zBlk cDiff; ring
  have e1 : (P.h / 2) • ((P.B0 : ℝ)⁻¹ • ∑ i : Fin P.B0, (P.κ / 2 * cDiff P O q ζ i) • ζ.1.1 i.castSucc) =
      ∑ i : Fin P.B0, (P.h / 2 * (P.B0 : ℝ)⁻¹ * (P.κ / 2 * cDiff P O q ζ i)) • ζ.1.1 i.castSucc := by
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, smul_smul, mul_assoc]
  have e2 : (P.h / 2 / P.B0) • ∑ i : Fin P.B0, pairY P O φ (q.1 + q.2.1) (ζ.1.1 i.castSucc, ζ.2 i) =
      ∑ i : Fin P.B0, (P.h / 2 / P.B0 * (P.κ / 2 * (cDiff P O q ζ i - zbar O φ P.s (q.1 + q.2.1) (ζ.2 i)))) •
        ζ.1.1 i.castSucc - (P.h / 2) • steinGrad φ P.s (q.1 + q.2.1) := by
    simp only [pairY, hF]
    rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
    · congr 1
      field_simp
  have e3 : ∑ i : Fin P.B0, (P.h / 2 / P.B0 * (P.κ / 2 * (cDiff P O q ζ i - zbar O φ P.s (q.1 + q.2.1) (ζ.2 i)))) •
        ζ.1.1 i.castSucc =
      ∑ i : Fin P.B0, (P.h / 2 * (P.B0 : ℝ)⁻¹ * (P.κ / 2 * cDiff P O q ζ i)) • ζ.1.1 i.castSucc -
        ∑ i : Fin P.B0, (P.h / 2 * P.κ / (2 * P.B0) * zbar O φ P.s (q.1 + q.2.1) (ζ.2 i)) • ζ.1.1 i.castSucc := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul]
    congr 1
    ring
  unfold cXF tX driftExN
  rw [e1, e2, e3]
  abel

end Meas

/-! ### The moments of one pair -/

section Moments

variable (P : OctParams) {O : ROracle E} {φ : E → ℝ}

omit [BorelSpace E] in
theorem pairF_eq (s : ℝ) (z : E)
    (b : Fin 4 → O.Θ) (w : E) :
    pairF O φ s z b w = O.ev (b 0) (z + s • w) - O.ev (b 1) (z - s • w) - zbar O φ s z b := by
  unfold pairF zBlk; ring

omit [BorelSpace E] in
theorem lip_pairF {ℓ : ℝ} (hO : StageOracleF O φ ℓ) {s : ℝ} (hs : 0 < s) (z : E) (b : Fin 4 → O.Θ) :
    ∀ x y, |pairF O φ s z b x - pairF O φ s z b y| ≤ 2 * s * ℓ * ‖x - y‖ := by
  intro x y
  rw [pairF_eq, pairF_eq]
  have h1 := hO.lip (b 0) (z + s • x) (z + s • y)
  have h2 := hO.lip (b 1) (z - s • x) (z - s • y)
  have e1 : z + s • x - (z + s • y) = s • (x - y) := by rw [smul_sub]; abel
  have e2 : z - s • x - (z - s • y) = -(s • (x - y)) := by rw [smul_sub]; abel
  rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos hs] at h1
  rw [e2, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hs] at h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

omit [BorelSpace E] in
theorem abs_zbar_le {ℓ : ℝ} (hO : StageOracleF O φ ℓ) (s : ℝ) (z : E) (b : Fin 4 → O.Θ) :
    |zbar O φ s z b| ≤ 2 := by
  have h := norm_integral_le_of_norm_le_const (μ := stdGaussian E)
    (f := fun w => zBlk O φ (z + s • w) (z - s • w) b) (C := 2)
    (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact abs_zBlk_le hO _ _ b)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

theorem integral_pairF {ℓ : ℝ} (hO : StageOracleF O φ ℓ) {L : ℝ} (hL : 0 ≤ L)
    (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) {s : ℝ} (hs : 0 < s) (z : E) (b : Fin 4 → O.Θ) :
    ∫ w, pairF O φ s z b w ∂stdGaussian E = 0 := by
  have hφm : Measurable φ := (continuous_of_lip hφ).measurable
  have hΔ : Integrable (fun w => φ (z + s • w) - φ (z - s • w)) (stdGaussian E) :=
    integrable_lip (by positivity : 0 ≤ 2 * s * L) fun a c => by
      rw [Real.norm_eq_abs]; exact lip_antithetic hφ hs z a c
  have hm : Measurable fun w : E => zBlk O φ (z + s • w) (z - s • w) b :=
    (measurable_zBlk_joint O φ hφm s).comp
      (measurable_const.prodMk measurable_id : Measurable fun w : E => (((z, b) : E × (Fin 4 → O.Θ)), w))
  have hZ : Integrable (fun w : E => zBlk O φ (z + s • w) (z - s • w) b) (stdGaussian E) :=
    integrable_of_abs_le hm fun w => abs_zBlk_le hO _ _ b
  have hZc : Integrable (fun w : E => zBlk O φ (z + s • w) (z - s • w) b - zbar O φ s z b) (stdGaussian E) :=
    hZ.sub (integrable_const _)
  unfold pairF
  rw [integral_add hΔ hZc, integral_sub hZ (integrable_const _), integral_const,
    integral_antithetic_eq_zero φ s z]
  simp [zbar]

/-- The moments of one pair: `Y` is integrable and centred under the law of the probe and the block, and
`E ‖Y‖^{2q} ≤ cPair q (L² n)^q`. -/
theorem pairY_moments {L : ℝ} (hO : StageOracleF O φ L) (hL : 0 < L) (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    (hs : 0 < P.s) (hn : 1 ≤ Module.finrank ℝ E) (z : E) (q : ℕ) :
    Integrable (pairY P O φ z) (pairLaw E O) ∧ ∫ p, pairY P O φ z p ∂pairLaw E O = 0 ∧
      Integrable (fun p => ‖pairY P O φ z p‖ ^ (2 * q)) (pairLaw E O) ∧
      ∫ p, ‖pairY P O φ z p‖ ^ (2 * q) ∂pairLaw E O ≤ Mom.cPair q * (L ^ 2 * Module.finrank ℝ E) ^ q := by
  have hφm : Measurable φ := (continuous_of_lip hφ).measurable
  have hYm := measurable_pairY P O φ hφm z
  have hκ : 0 < P.κ := by unfold OctParams.κ; positivity
  have pM : ∀ b : Fin 4 → O.Θ, Integrable (fun w => ‖pairY P O φ z (w, b)‖ ^ (2 * q)) (stdGaussian E) ∧
      ∫ w, ‖pairY P O φ z (w, b)‖ ^ (2 * q) ∂stdGaussian E ≤ Mom.cPair q * (L ^ 2 * Module.finrank ℝ E) ^ q :=
    fun b => Mom.pairMomF Mom.gaussLipMom Mom.gaussNormMom P.s L hs hL q (pairF O φ P.s z b)
      (lip_pairF hO hs z b) (integral_pairF hO hL.le hφ hs z b) (steinGrad φ P.s z)
      (norm_steinGrad_le hL.le hφ hs z) hn
  -- the three parts of `Y`
  have hsplit : ∀ p : E × (Fin 4 → O.Θ), pairY P O φ z p =
      (pairEst P φ z p.1 - steinGrad φ P.s z) + (P.κ / 2 * zBlk O φ (z + P.s • p.1) (z - P.s • p.1) p.2) • p.1 -
        (P.κ / 2 * zbar O φ P.s z p.2) • p.1 := fun p => by
    unfold pairY pairF pairEst
    simp only [mul_add, mul_sub, add_smul, sub_smul]
    abel
  have hZm : Measurable fun p : E × (Fin 4 → O.Θ) => zBlk O φ (z + P.s • p.1) (z - P.s • p.1) p.2 :=
    (measurable_zBlk_joint O φ hφm P.s).comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
  have hzm : Measurable fun p : E × (Fin 4 → O.Θ) => zbar O φ P.s z p.2 :=
    (measurable_zbar O φ hφm P.s).comp (measurable_const.prodMk measurable_snd)
  have hnorm : Integrable (fun p : E × (Fin 4 → O.Θ) => P.κ * ‖p.1‖) (pairLaw E O) :=
    ((IsGaussian.integrable_id (μ := stdGaussian E)).norm.comp_fst _).const_mul P.κ
  have hY1 : Integrable (fun p : E × (Fin 4 → O.Θ) => pairEst P φ z p.1 - steinGrad φ P.s z) (pairLaw E O) :=
    ((integrable_pairEst P hL.le hφ z).sub (integrable_const _)).comp_fst _
  have hY2 : Integrable (fun p : E × (Fin 4 → O.Θ) =>
      (P.κ / 2 * zBlk O φ (z + P.s • p.1) (z - P.s • p.1) p.2) • p.1) (pairLaw E O) :=
    hnorm.mono' ((measurable_const.mul hZm).smul measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < P.κ / 2)]
        have h1 := abs_zBlk_le hO (z + P.s • p.1) (z - P.s • p.1) p.2
        calc P.κ / 2 * |zBlk O φ (z + P.s • p.1) (z - P.s • p.1) p.2| * ‖p.1‖ ≤ P.κ / 2 * 2 * ‖p.1‖ := by gcongr
          _ = P.κ * ‖p.1‖ := by ring)
  have hY3 : Integrable (fun p : E × (Fin 4 → O.Θ) => (P.κ / 2 * zbar O φ P.s z p.2) • p.1) (pairLaw E O) :=
    hnorm.mono' ((measurable_const.mul hzm).smul measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < P.κ / 2)]
        have h1 := abs_zbar_le hO P.s z p.2
        calc P.κ / 2 * |zbar O φ P.s z p.2| * ‖p.1‖ ≤ P.κ / 2 * 2 * ‖p.1‖ := by gcongr
          _ = P.κ * ‖p.1‖ := by ring)
  have hYeq : pairY P O φ z = fun p : E × (Fin 4 → O.Θ) => (pairEst P φ z p.1 - steinGrad φ P.s z) +
      (P.κ / 2 * zBlk O φ (z + P.s • p.1) (z - P.s • p.1) p.2) • p.1 - (P.κ / 2 * zbar O φ P.s z p.2) • p.1 :=
    funext hsplit
  have hYi : Integrable (pairY P O φ z) (pairLaw E O) := by rw [hYeq]; exact (hY1.add hY2).sub hY3
  refine ⟨hYi, ?_, ?_⟩
  · -- the mean
    simp_rw [hsplit]
    have hY12 : Integrable (fun p : E × (Fin 4 → O.Θ) => (pairEst P φ z p.1 - steinGrad φ P.s z) +
        (P.κ / 2 * zBlk O φ (z + P.s • p.1) (z - P.s • p.1) p.2) • p.1) (pairLaw E O) := hY1.add hY2
    rw [integral_sub hY12 hY3, integral_add hY1 hY2]
    have i1 : ∫ p, (pairEst P φ z p.1 - steinGrad φ P.s z) ∂pairLaw E O = 0 := by
      rw [integral_fun_fst (fun w => pairEst P φ z w - steinGrad φ P.s z), probReal_univ, one_smul,
        integral_sub (integrable_pairEst P hL.le hφ z) (integrable_const _), integral_pairEst P hL.le hφ z,
        integral_const, probReal_univ, one_smul, sub_self]
    have i2 : ∫ p, (P.κ / 2 * zBlk O φ (z + P.s • p.1) (z - P.s • p.1) p.2) • p.1 ∂pairLaw E O = 0 := by
      rw [integral_prod _ hY2]
      have h0 : ∀ w : E, ∫ b, (P.κ / 2 * zBlk O φ (z + P.s • w) (z - P.s • w) b) • w
          ∂(Measure.pi fun _ : Fin 4 => O.P) = 0 := fun w => by
        rw [integral_smul_const, integral_const_mul, integral_zBlk hO, mul_zero, zero_smul]
      simp only [h0, integral_zero]
    have i3 : ∫ p, (P.κ / 2 * zbar O φ P.s z p.2) • p.1 ∂pairLaw E O = 0 := by
      rw [integral_prod_symm _ hY3]
      have h0 : ∀ b : Fin 4 → O.Θ, ∫ w, (P.κ / 2 * zbar O φ P.s z b) • w ∂stdGaussian E = 0 := fun b => by
        rw [integral_smul, integral_id_stdGaussian, smul_zero]
      simp only [h0, integral_zero]
    rw [i1, i2, i3, add_zero, sub_zero]
  · -- the moment
    have hY2qm : Measurable fun p : E × (Fin 4 → O.Θ) => ‖pairY P O φ z p‖ ^ (2 * q) := hYm.norm.pow_const _
    have hinner : Measurable fun b : Fin 4 → O.Θ => ∫ w, ‖pairY P O φ z (w, b)‖ ^ (2 * q) ∂stdGaussian E :=
      (hY2qm.stronglyMeasurable.integral_prod_left' (μ := stdGaussian E)).measurable
    have hint : Integrable (fun p => ‖pairY P O φ z p‖ ^ (2 * q)) (pairLaw E O) := by
      rw [integrable_prod_iff' hY2qm.aestronglyMeasurable]
      refine ⟨ae_of_all _ fun b => (pM b).1, ?_⟩
      simp only [norm_pow, norm_norm]
      refine integrable_of_abs_le (C := Mom.cPair q * (L ^ 2 * Module.finrank ℝ E) ^ q) hinner fun b => ?_
      rw [abs_of_nonneg (integral_nonneg fun _ => by positivity)]
      exact (pM b).2
    refine ⟨hint, ?_⟩
    rw [integral_prod_symm _ hint]
    refine (integral_mono hint.integral_prod_right (integrable_const _) fun b => (pM b).2).trans (le_of_eq ?_)
    rw [integral_const, probReal_univ, one_smul]

end Moments

/-! ### The law of the pairs of a step -/

/-- Under the law of the canonical input, the pairs `(W_i, β_i)` of a step are independent of law `γ ⊗ P^{⊗4}`. -/
theorem lintegral_cinLawF_blocks {O : ROracle E}
    {B : ℕ} {G : (Fin B → E × (Fin 4 → O.Θ)) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ζ, G (fun i => (ζ.1.1 i.castSucc, ζ.2 i)) ∂cinLawF E O B =
      ∫⁻ u, G u ∂(Measure.pi fun _ : Fin B => pairLaw E O) := by
  set H : (Fin B → E) × (Fin B → Fin 4 → O.Θ) → ℝ≥0∞ := fun p => G (fun i => (p.1 i, p.2 i)) with hH
  have hHm : Measurable H :=
    hG.comp (MeasurableEquiv.arrowProdEquivProdArrow E (Fin 4 → O.Θ) (Fin B)).symm.measurable
  have hmp := measurePreserving_arrowProdEquivProdArrow E (Fin 4 → O.Θ) (Fin B) (fun _ => stdGaussian E)
    (fun _ => Measure.pi fun _ : Fin 4 => O.P)
  have hR : ∫⁻ u, G u ∂(Measure.pi fun _ : Fin B => pairLaw E O) =
      ∫⁻ p, H p ∂((Measure.pi fun _ : Fin B => stdGaussian E).prod
        (Measure.pi fun _ : Fin B => Measure.pi fun _ : Fin 4 => O.P)) :=
    hmp.lintegral_comp_emb (MeasurableEquiv.arrowProdEquivProdArrow E (Fin 4 → O.Θ) (Fin B)).measurableEmbedding H
  rw [hR]
  have hK : Measurable fun W : Fin B → E => ∫⁻ β, H (W, β) ∂(Measure.pi fun _ : Fin B => Measure.pi fun _ : Fin 4 => O.P) :=
    hHm.lintegral_prod_right'
  have hL1 : Measurable fun p : ((Fin (B + 1) → E) × (Fin B → E)) × (Fin B → Fin 4 → O.Θ) =>
      H (fun i => p.1.1 i.castSucc, p.2) :=
    hHm.comp (((measurable_pi_iff.2 fun i => (measurable_pi_apply i.castSucc).comp
      (measurable_fst.comp measurable_fst))).prodMk measurable_snd)
  have hL2 : Measurable fun x : (Fin (B + 1) → E) × (Fin B → E) =>
      ∫⁻ β, H (fun i => x.1 i.castSucc, β) ∂(Measure.pi fun _ : Fin B => Measure.pi fun _ : Fin 4 => O.P) :=
    hK.comp (measurable_pi_iff.2 fun i => (measurable_pi_apply i.castSucc).comp measurable_fst)
  show ∫⁻ ζ, H (fun i => ζ.1.1 i.castSucc, ζ.2) ∂cinLawF E O B = _
  unfold cinLawF
  rw [lintegral_prod _ hL1.aemeasurable]
  dsimp only
  rw [lintegral_prod _ hL2.aemeasurable]
  dsimp only
  simp only [lintegral_const, measure_univ, mul_one]
  have := lintegral_pi_castSucc_last (E := E) (B := B)
    (F := fun W _ => ∫⁻ β, H (W, β) ∂(Measure.pi fun _ : Fin B => Measure.pi fun _ : Fin 4 => O.P))
    (hK.comp measurable_fst)
  simp only [lintegral_const, measure_univ, mul_one] at this
  rw [this, lintegral_prod _ hHm.aemeasurable]

/-! ### One step at the moment `2q` and item 3 -/

/-- One step of the stage against the chain with the exact gradient, at the moment `2q`. -/
theorem item3MomF_step (P : OctParams) {O : ROracle E} {φ : E → ℝ} {q : ℕ} (hq : 1 ≤ q) {L : ℝ}
    (hS : StepHyp P φ L) (hO : StageOracleF O φ L) :
    Mom.CStepHypRF (2 * q) (cXF P O) (tX P O φ) (fun _ => cinLawF E O P.B0) (1 - (2 * P.TB)⁻¹)
      (fun _ => Mom.item3Mom_c P L (Module.finrank ℝ E) q) := by
  intro k q0 q0' hc
  have hφm : Measurable φ := (continuous_of_lip hS.lip).measurable
  set z := q0.1 + q0.2.1
  set A := driftExN P φ q0 - driftExN P φ q0'
  set c := P.h / 2 / P.B0
  set n : ℕ := Module.finrank ℝ E
  set M : ℝ := Mom.cPair q * (L ^ 2 * n) ^ q
  have hc0 : 0 ≤ c := by have := hS.h_pos; positivity
  obtain ⟨hYi, hY0, hY2i, hY2b⟩ := pairY_moments P hO hS.L_pos hS.lip hS.s_pos hS.dim z q
  have hYm := measurable_pairY P O φ hφm z
  obtain ⟨hξ2i, hξ2b⟩ := Mom.batchMom (E × (Fin 4 → O.Θ)) (pairLaw E O) E (pairY P O φ z) q P.B0 M hq hYm hYi hY0
    hY2i hY2b
  set ν := Measure.pi fun _ : Fin P.B0 => pairLaw E O
  set Z : (Fin P.B0 → E × (Fin 4 → O.Θ)) → E := fun u => -(c • ∑ i, pairY P O φ z (u i)) with hZ
  have hYev : ∀ i : Fin P.B0, Integrable (fun u : Fin P.B0 → E × (Fin 4 → O.Θ) => pairY P O φ z (u i)) ν :=
    fun i => ((measurePreserving_eval (fun _ : Fin P.B0 => pairLaw E O) i).integrable_comp
      hYi.aestronglyMeasurable).2 hYi
  have hξi : Integrable (fun u : Fin P.B0 → E × (Fin 4 → O.Θ) => ∑ i, pairY P O φ z (u i)) ν :=
    integrable_finsetSum _ fun i _ => hYev i
  have hZi : Integrable Z ν := (hξi.smul c).neg
  have hZ0 : ∫ u, Z u ∂ν = 0 := by
    simp only [hZ]
    rw [integral_neg, integral_smul, integral_finsetSum _ fun i _ => hYev i]
    have hEY : ∀ i : Fin P.B0, ∫ u, pairY P O φ z (u i) ∂ν = 0 := fun i =>
      (integral_comp_eval_pi (pairLaw E O) hYi.aestronglyMeasurable i).trans hY0
    simp only [hEY, Finset.sum_const_zero, smul_zero, neg_zero]
  have hZn : ∀ u, ‖Z u‖ ^ (2 * q) = c ^ (2 * q) * ‖∑ i, pairY P O φ z (u i)‖ ^ (2 * q) := fun u => by
    simp only [hZ, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0, mul_pow]
  have hZ2i : Integrable (fun u => ‖Z u‖ ^ (2 * q)) ν := by
    simp only [hZn]; exact hξ2i.const_mul _
  have hZ2b : ∫ u, ‖Z u‖ ^ (2 * q) ∂ν ≤ c ^ (2 * q) * (Mom.cBatch q * (P.B0 : ℝ) ^ q * M) := by
    simp only [hZn]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hξ2b (by positivity)
  -- Young's weight
  set a : ℝ := (2 * P.TB)⁻¹ with ha
  have h2a : (2 * P.TB)⁻¹ = P.TB⁻¹ / 2 := by rw [mul_inv]; ring
  have ha0 : 0 < a := by rw [ha, h2a]; have := hS.a_pos; positivity
  have ha1 : a ≤ 1 := by rw [ha, h2a]; have := hS.a_le; linarith
  set θ : ℝ := a / 4 ^ q with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by positivity)]
    exact ha1.trans (one_le_pow₀ (by norm_num))
  have hstep := Mom.batchMom_step (ν := ν) hq hZi hZ0 hZ2i hZ2b A hθ0 hθ1
  -- the step on the canonical input
  have hpt : ∀ ζ : CInF E P.B0 O.Θ, ENNReal.ofReal (‖cXF P O q0 ζ - tX P O φ q0 q0' ζ‖ ^ (2 * q)) =
      ENNReal.ofReal (‖A + Z (fun i => (ζ.1.1 i.castSucc, ζ.2 i))‖ ^ (2 * q)) := fun ζ => by
    rw [cXF_sub_tX P O φ hS.B0_pos q0 q0' ζ, sub_eq_add_neg]
  simp_rw [hpt]
  have hWm : Measurable fun u : Fin P.B0 → E × (Fin 4 → O.Θ) => ENNReal.ofReal (‖A + Z u‖ ^ (2 * q)) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.add ((Finset.measurable_sum _ fun j _ =>
      hYm.comp (measurable_pi_apply j)).const_smul c).neg).norm.pow_const _)
  refine (le_of_eq (lintegral_cinLawF_blocks (G := fun u => ENNReal.ofReal (‖A + Z u‖ ^ (2 * q))) hWm)).trans
    (hstep.trans (ENNReal.ofReal_le_ofReal ?_))
  -- the contraction
  have hA := norm_driftExN_sub_le P φ hS q0 q0' hc
  have h4θ : 4 ^ q * θ = a := by rw [hθ]; field_simp
  rw [h4θ]
  have hA2 : ‖A‖ ^ (2 * q) ≤ (1 - a) ^ (2 * q) * ‖q0.2.1 - q0'.2.1‖ ^ (2 * q) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hA _
  have hcon := Mom.item3Mom_contract ha0.le ha1 hq
  have h1 : (1 + a) * ‖A‖ ^ (2 * q) ≤ (1 - a) * ‖q0.2.1 - q0'.2.1‖ ^ (2 * q) := by
    calc (1 + a) * ‖A‖ ^ (2 * q) ≤ (1 + a) * ((1 - a) ^ (2 * q) * ‖q0.2.1 - q0'.2.1‖ ^ (2 * q)) :=
          mul_le_mul_of_nonneg_left hA2 (by linarith)
      _ = (1 + a) * (1 - a) ^ (2 * q) * ‖q0.2.1 - q0'.2.1‖ ^ (2 * q) := by ring
      _ ≤ (1 - a) * ‖q0.2.1 - q0'.2.1‖ ^ (2 * q) := mul_le_mul_of_nonneg_right hcon (by positivity)
  have e : 4 ^ q * (c ^ (2 * q) * (Mom.cBatch q * (P.B0 : ℝ) ^ q * M) / θ ^ (q - 1)) = Mom.item3Mom_c P L n q := rfl
  rw [e]
  linarith

/-- Item 3 of the field stage at the moment `p`, at (R'): the stage's and the exact-gradient chain's second-half
means differ by more than `b₃ γG/D` with probability at most `item3Fail`, under every oracle of the class. -/
theorem item3MomF (S : StageParams) (hR : S.Regime') {φ : E → ℝ} {ψs : ℝ} {Kout : Set E}
    (hF' : StageFrame' S φ ψs Kout) {O : ROracle E} (hO : StageOracleF O φ (5 / 2 * S.CL / √(S.n : ℝ))) (y : E) :
    (Measure.pi fun _ : Fin (nstepsN S.toOctParams) => cinLawF E O S.B0)
      {ω | S.γ * S.G * S.b3 / S.D < ‖stageOutN S.toOctParams (pairPathF S.toOctParams O φ y ω).1 -
        stageOutN S.toOctParams (pairPathF S.toOctParams O φ y ω).2‖} ≤ ENNReal.ofReal S.item3Fail := by
  have hRc : RegimeCore S.toOctParams := hR.toRegimeCore
  have hF := hF'.toFrame hR
  have hS := stepHyp_of_regime S.toOctParams hRc hF
  have hφm : Measurable φ := (continuous_of_lip hF.lip).measurable
  have hg := continuous_steinGrad_of_stepHyp S.toOctParams φ hS
  set q := S.p / 2 with hq_def
  have hp : S.p = 2 * q := hR.p_even
  have hq : 1 ≤ q := by have := hR.p_pos; omega
  have hb := stageN_burn_pos S.toOctParams hRc
  have hbR : (0 : ℝ) < burnN S.toOctParams := Nat.cast_pos.2 hb
  set a : ℝ := (2 * S.toOctParams.TB)⁻¹ with ha
  have h2a : (2 * S.toOctParams.TB)⁻¹ = S.toOctParams.TB⁻¹ / 2 := by rw [mul_inv]; ring
  have ha0 : 0 < a := by rw [ha, h2a]; have := hS.a_pos; positivity
  have ha1 : a ≤ 1 := by rw [ha, h2a]; have := hS.a_le; linarith
  set c := Mom.item3Mom_c S.toOctParams (5 / 2 * S.toOctParams.CL / √(S.toOctParams.n : ℝ))
    (Module.finrank ℝ E) q with hc_def
  have hc0 : 0 ≤ c := by
    have := Mom.one_le_cBatch hq
    have := Mom.cPair_nonneg q
    have hTB : 0 < (2 * S.toOctParams.TB)⁻¹ := ha0
    simp only [hc_def, Mom.item3Mom_c]
    have := hS.h_pos
    positivity
  have hstep := item3MomF_step S.toOctParams hq hS hO
  set T := Mom.coupleRF_joint (2 * q) (burnN S.toOctParams) (cXF S.toOctParams O) (tX S.toOctParams O φ)
  set μ := Measure.pi fun _ : Fin (nstepsN S.toOctParams) => cinLawF E O S.B0
  have hL2 := Mom.coupleRF_lintegral_out_le (2 * q) (burnN S.toOctParams) (fun _ => cinLawF E O S.B0) (by omega)
    (measurable_cXF S.toOctParams O) (measurable_tX S.toOctParams O φ hφm hg) (by linarith) (by linarith)
    (fun _ => hc0) hstep hb y (m := nstepsN S.toOctParams) (le_refl _)
  -- the joint path of the coupling and the pair path
  have hsc : ∀ ω, ((pathMap T (nstepsN S.toOctParams) (stageInit y, stageInit y, 0) ω).1,
      (pathMap T (nstepsN S.toOctParams) (stageInit y, stageInit y, 0) ω).2.1) = pairPathF S.toOctParams O φ y ω :=
    fun ω => pathMap_semiconj T (pairStepF S.toOctParams O φ) (fun j : JState E => (j.1, j.2.1)) (fun _ _ => rfl)
      (nstepsN S.toOctParams) (stageInit y, stageInit y, 0) ω
  have hset : {ω | S.γ * S.G * S.b3 / S.D < ‖stageOutN S.toOctParams (pairPathF S.toOctParams O φ y ω).1 -
        stageOutN S.toOctParams (pairPathF S.toOctParams O φ y ω).2‖} =
      {ω | S.γ * S.G * S.b3 / S.D <
        ‖(burnN S.toOctParams : ℝ)⁻¹ • (pathMap T (nstepsN S.toOctParams) (stageInit y, stageInit y, 0) ω).1.2.2.1 -
          (burnN S.toOctParams : ℝ)⁻¹ •
            (pathMap T (nstepsN S.toOctParams) (stageInit y, stageInit y, 0) ω).2.1.2.2.1‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ← hsc ω, stageOutN]
  rw [hset]
  -- the mean of the gap's power
  have hsum : (∑ _j ∈ Finset.range (nstepsN S.toOctParams), c) / ((1 - (1 - a)) * burnN S.toOctParams) =
      2 * c / a := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, nstepsN, Nat.cast_mul, Nat.cast_two, sub_sub_cancel]
    have ha' : a ≠ 0 := ha0.ne'
    have hb' : (burnN S.toOctParams : ℝ) ≠ 0 := hbR.ne'
    field_simp
  have hdim : Module.finrank ℝ E = S.toOctParams.n := hF.dim
  have hK : 2 * c / a = Mom.momK q * (75 * S.toOctParams.CL ^ 2 * S.toOctParams.η * S.toOctParams.γ) ^ q := by
    rw [hc_def, hdim]
    exact Mom.item3Mom_const S.toOctParams hRc hq
  set θ := S.γ * S.G * S.b3 / S.D with hθ
  have hγ := S.γ_pos hR
  have hD := S.D_pos hR
  have hG := hR.pos_G
  have hb3 : 0 < S.b3 := by
    unfold StageParams.b3 StageParams.b4 StageParams.unitInv
    have := hR.c3_pos; have := hR.pos_R; have := stage_B0_pos hRc
    have hC0 : 0 < S.C0 := by have := hR.C0_ge; linarith
    have : (0 : ℝ) < S.B0 := Nat.cast_pos.2 (stage_B0_pos hRc)
    positivity
  have hθ0 : 0 < θ := by positivity
  have hpm : Measurable fun ω : Fin (nstepsN S.toOctParams) → CInF E S.B0 O.Θ =>
      pathMap T (nstepsN S.toOctParams) (stageInit y, stageInit y, 0) ω :=
    (measurable_pathMap T (Mom.coupleRF_measurable_joint (2 * q) (burnN S.toOctParams) (cXF S.toOctParams O)
      (tX S.toOctParams O φ) (measurable_cXF S.toOctParams O) (measurable_tX S.toOctParams O φ hφm hg))
      (nstepsN S.toOctParams)).comp (measurable_const.prodMk measurable_id)
  have hm1 : Measurable fun ω : Fin (nstepsN S.toOctParams) → CInF E S.B0 O.Θ =>
      (burnN S.toOctParams : ℝ)⁻¹ • (pathMap T (nstepsN S.toOctParams) (stageInit y, stageInit y, 0) ω).1.2.2.1 :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp hpm)))).const_smul _
  have hm2 : Measurable fun ω : Fin (nstepsN S.toOctParams) → CInF E S.B0 O.Θ =>
      (burnN S.toOctParams : ℝ)⁻¹ • (pathMap T (nstepsN S.toOctParams) (stageInit y, stageInit y, 0) ω).2.1.2.2.1 :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp
      (measurable_snd.comp hpm))))).const_smul _
  set Dω : (Fin (nstepsN S.toOctParams) → CInF E S.B0 O.Θ) → ℝ := fun ω =>
    ‖(burnN S.toOctParams : ℝ)⁻¹ • (pathMap T (nstepsN S.toOctParams) (stageInit y, stageInit y, 0) ω).1.2.2.1 -
      (burnN S.toOctParams : ℝ)⁻¹ • (pathMap T (nstepsN S.toOctParams) (stageInit y, stageInit y, 0) ω).2.1.2.2.1‖
    with hDω
  have hf : AEMeasurable (fun ω => ENNReal.ofReal (Dω ω ^ (2 * q))) μ :=
    (ENNReal.measurable_ofReal.comp ((hm1.sub hm2).norm.pow_const _)).aemeasurable
  have hsub : {ω | θ < Dω ω} ⊆ {ω | ENNReal.ofReal (θ ^ (2 * q)) ≤ ENNReal.ofReal (Dω ω ^ (2 * q))} :=
    fun ω hω => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hθ0.le (le_of_lt hω) _)
  have hθ2 : ENNReal.ofReal (θ ^ (2 * q)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hL2' : ∫⁻ ω, ENNReal.ofReal (Dω ω ^ (2 * q)) ∂μ ≤
      ENNReal.ofReal (Mom.momK q * (75 * S.toOctParams.CL ^ 2 * S.toOctParams.η * S.toOctParams.γ) ^ q) := by
    rw [← hK, ← hsum]; exact hL2
  -- the failure
  have hm3 : S.m3 ^ (2 * q) = (75 * S.toOctParams.CL ^ 2 * S.toOctParams.η * S.toOctParams.γ) ^ q := by
    unfold StageParams.m3
    rw [pow_mul, Real.sq_sqrt (by have := hR.CL_pos; have := stage_η_pos hRc; positivity)]
  have hmom : Mom.momK q ≤ S.Λq ^ (2 * q) := by rw [← hp]; exact hR.Λq_mom
  have hX0 : 0 ≤ (75 * S.toOctParams.CL ^ 2 * S.toOctParams.η * S.toOctParams.γ) ^ q := by
    have := hR.CL_pos; have := stage_η_pos hRc; have := stage_γ_pos hRc; positivity
  have hfin : Mom.momK q * (75 * S.toOctParams.CL ^ 2 * S.toOctParams.η * S.toOctParams.γ) ^ q / θ ^ (2 * q) ≤
      S.item3Fail := by
    have e : S.b3 * (S.γ * S.G / S.D) = θ := by rw [hθ]; ring
    have hR' : S.item3Fail = S.Λq ^ (2 * q) *
        (75 * S.toOctParams.CL ^ 2 * S.toOctParams.η * S.toOctParams.γ) ^ q / θ ^ (2 * q) := by
      unfold StageParams.item3Fail
      rw [e, hp, div_pow, mul_pow, hm3]
    rw [hR']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmom hX0) (by positivity)
  calc μ {ω | θ < Dω ω}
      ≤ μ {ω | ENNReal.ofReal (θ ^ (2 * q)) ≤ ENNReal.ofReal (Dω ω ^ (2 * q))} := measure_mono hsub
    _ ≤ (∫⁻ ω, ENNReal.ofReal (Dω ω ^ (2 * q)) ∂μ) / ENNReal.ofReal (θ ^ (2 * q)) :=
        meas_ge_le_lintegral_div hf hθ2 ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Mom.momK q * (75 * S.toOctParams.CL ^ 2 * S.toOctParams.η * S.toOctParams.γ) ^ q) /
          ENNReal.ofReal (θ ^ (2 * q)) := ENNReal.div_le_div_right hL2' _
    _ = ENNReal.ofReal (Mom.momK q * (75 * S.toOctParams.CL ^ 2 * S.toOctParams.η * S.toOctParams.γ) ^ q /
          θ ^ (2 * q)) := (ENNReal.ofReal_div_of_pos (by positivity)).symm
    _ ≤ ENNReal.ofReal S.item3Fail := ENNReal.ofReal_le_ofReal hfin

end

end BcoDim.Stage.N3
