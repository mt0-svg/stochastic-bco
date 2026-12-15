/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Stage.Oracle
public import BcoDim.Stage.N3.Step
public import BcoDim.Stage.AntiConc.Lemma

@[expose] public section

/-!
# One step of the field stage: the second moment

For an oracle of `StageOracleF O φ ℓ`, from the point `x` at the centre `y` (`z = y + x`), with `h' = h/2`,
`a' = 1/(2 T_B)`, `g = ∇f̂(z)` and `X` the antithetic estimate of `φ`,

`E ‖x' - w‖² ≤ ‖(1 - a')x - w - h' g‖² + (h'²/B₀)(E ‖X - g‖² + κ² n (1 + 1/6))` (`lintegral_cXF_dist`),

the field form of `lintegral_stepXN_dist`.

The point after a canonical step is `x' - w = A(W) - Σ_i ζ_i k W_i + k (2 B₀ P)^{1/2} Ξ` (`cXF_sub_eq`), with
`A = driftN` the drift of the antithetic estimates of `φ`, `ζ_i` the noise of the stage pair of block `i`
(`zW`, the difference of two centred observations), `k = h' κ/(2 B₀)` and `P` the padding (`padW`). Averaged in
the order padding direction, blocks, calibration directions, probes:

* the padding direction gives `‖A - Σ_i ζ_i k W_i‖² + k² 2 B₀ P n`;
* the blocks: the `ζ_i` are centred and uncorrelated with `E ζ_i² = v(z + s W_i) + v(z - s W_i)`
  (`integral_norm_sub_zW`), and `E P = 2 - (1/B₀) Σ_i v(z + s W'_i)` since `|C_i| ≤ 1` leaves no clipping
  (`integral_padW`), `v = varF O φ`;
* the calibration directions: `E P = 2 - v̄`, `v̄ = E_W v(z + s W)`;
* the probes: `E (v(z + s W) + v(z - s W)) ‖W‖² ≤ 2 n v̄ + (2n)^{1/2}/4` (`integral_varF_norm_sq_le`: `v ≤ 1/4`
  and `E |‖W‖² - n| ≤ (2n)^{1/2}`), so the noise terms add up to at most `k² (4 B₀ n + B₀ (2n)^{1/2}/4)`: the pair
  noise and the padding cancel in `v̄`, and `(2n)^{1/2}/(16 n) ≤ 1/6`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage.N3

open BcoDim BcoDim.Count BcoDim.Lib.Bandit.Machine BcoDim.Stage

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-! ### The step in terms of the directions -/

section Decomp

variable (P : OctParams) (O : ROracle E) (φ : E → ℝ)

/-- The noise of the stage pair of block `i`, `ξ(β i 0, z + s W_i) - ξ(β i 1, z - s W_i)`. -/
def zW (q : StState E) (W : Fin P.B0 → E) (β : Fin P.B0 → Fin 4 → O.Θ) (i : Fin P.B0) : ℝ :=
  (O.ev (β i 0) (q.1 + q.2.1 + P.s • W i) - φ (q.1 + q.2.1 + P.s • W i)) -
    (O.ev (β i 1) (q.1 + q.2.1 - P.s • W i) - φ (q.1 + q.2.1 - P.s • W i))

/-- The padding of a step in terms of the calibration directions and the blocks. -/
def padW (q : StState E) (W' : Fin P.B0 → E) (β : Fin P.B0 → Fin 4 → O.Θ) : ℝ :=
  max (2 - (∑ i, (O.ev (β i 2) (q.1 + q.2.1 + P.s • W' i) - O.ev (β i 3) (q.1 + q.2.1 + P.s • W' i)) ^ 2) /
    (2 * P.B0)) 0

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem cPad_eq_padW (q : StState E) (V : Fin (P.B0 + 1) → E) (W' : Fin P.B0 → E) (β : Fin P.B0 → Fin 4 → O.Θ) :
    cPad P O q ((V, W'), β) = padW P O q W' β := rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The point after a canonical step: `x' - w = A(W) - Σ_i ζ_i k W_i + k (2 B₀ P)^{1/2} Ξ`. -/
theorem cXF_sub_eq (hB : 0 < P.B0) (q : StState E) (w : E) (V : Fin (P.B0 + 1) → E) (W' : Fin P.B0 → E)
    (β : Fin P.B0 → Fin 4 → O.Θ) :
    cXF P O q ((V, W'), β) - w =
      driftN P φ q w (fun i => V i.castSucc) -
        ∑ i : Fin P.B0, zW P O φ q (fun i => V i.castSucc) β i • ((P.h / 2 * P.κ / (2 * P.B0)) • V i.castSucc) +
        (P.h / 2 * P.κ / (2 * P.B0) * Real.sqrt (2 * P.B0 * padW P O q W' β)) • V (Fin.last P.B0) := by
  have hpc : P.η * P.κ / 4 = P.h / 2 * P.κ / (2 * P.B0) := by
    have hB' : (P.B0 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hB.ne'
    unfold OctParams.h
    field_simp
    ring
  have hsum : ∑ i : Fin P.B0, (P.h / 2 * (P.B0 : ℝ)⁻¹) • ((P.κ / 2 * cDiff P O q ((V, W'), β) i) • V i.castSucc) =
      (P.h / 2 / P.B0) • ∑ i : Fin P.B0, pairEst P φ (q.1 + q.2.1) (V i.castSucc) +
        ∑ i : Fin P.B0, zW P O φ q (fun i => V i.castSucc) β i • ((P.h / 2 * P.κ / (2 * P.B0)) • V i.castSucc) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : cDiff P O q ((V, W'), β) i = (φ (q.1 + q.2.1 + P.s • V i.castSucc) -
        φ (q.1 + q.2.1 - P.s • V i.castSucc)) + zW P O φ q (fun i => V i.castSucc) β i := by
      unfold cDiff zW
      dsimp only
      ring
    rw [hc]
    unfold pairEst
    rw [smul_smul, smul_smul, smul_smul, ← add_smul]
    congr 1
    ring
  unfold cXF driftN
  rw [cPad_eq_padW, smul_smul, Finset.smul_sum, hsum, hpc]
  dsimp only
  abel

end Decomp

/-! ### The moments of the blocks -/

section Moments

variable {O : ROracle E} {φ : E → ℝ} {ℓ : ℝ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
theorem integrable_of_abs_le {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hm : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)

variable (O φ) in
/-- The noise of a stage pair as a function of its block: `ξ(β 0, a) - ξ(β 1, b)`. -/
def zBlk (a b : E) (β : Fin 4 → O.Θ) : ℝ := (O.ev (β 0) a - φ a) - (O.ev (β 1) b - φ b)

variable (O) in
/-- The read difference of a calibration pair as a function of its block: `ev (β 2) p - ev (β 3) p`. -/
def calBlk (p : E) (β : Fin 4 → O.Θ) : ℝ := O.ev (β 2) p - O.ev (β 3) p

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_zBlk (a b : E) : Measurable (zBlk O φ a b) :=
  (((StageOracleF.measurable_ev_left (O := O) a).comp (measurable_pi_apply (0 : Fin 4))).sub_const (φ a)).sub
    (((StageOracleF.measurable_ev_left (O := O) b).comp (measurable_pi_apply (1 : Fin 4))).sub_const (φ b))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_calBlk (p : E) : Measurable (calBlk O p) :=
  ((StageOracleF.measurable_ev_left (O := O) p).comp (measurable_pi_apply (2 : Fin 4))).sub
    ((StageOracleF.measurable_ev_left (O := O) p).comp (measurable_pi_apply (3 : Fin 4)))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem integral_zBlk (hO : StageOracleF O φ ℓ) (a b : E) :
    ∫ β, zBlk O φ a b β ∂(Measure.pi fun _ : Fin 4 => O.P) = 0 :=
  integral_blkDiff hO 0 1 a b

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem abs_zBlk_le (hO : StageOracleF O φ ℓ) (a b : E) (β : Fin 4 → O.Θ) : |zBlk O φ a b β| ≤ 2 := by
  have h1 := hO.abs_ev_sub_le (β 0) a
  have h2 := hO.abs_ev_sub_le (β 1) b
  unfold zBlk
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem abs_calBlk_le (hO : StageOracleF O φ ℓ) (p : E) (β : Fin 4 → O.Θ) : |calBlk O p β| ≤ 1 :=
  hO.range p (β 2) (β 3)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem integral_calBlk_sq (hO : StageOracleF O φ ℓ) (p : E) :
    ∫ β, calBlk O p β ^ 2 ∂(Measure.pi fun _ : Fin 4 => O.P) = 2 * varF O φ p := by
  have e : ∀ β : Fin 4 → O.Θ, calBlk O p β ^ 2 = ((O.ev (β 2) p - φ p) - (O.ev (β 3) p - φ p)) ^ 2 :=
    fun β => by unfold calBlk; ring
  simp_rw [e]
  rw [integral_blkDiff_sq hO (by decide : (2 : Fin 4) ≠ 3)]
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The noises of the stage pairs of distinct blocks are centred and uncorrelated:
`E ‖A - Σ_i ζ_i u_i‖² = ‖A‖² + Σ_i (v(a_i) + v(b_i)) ‖u_i‖²`. -/
theorem integral_norm_sub_zW (hO : StageOracleF O φ ℓ) {B : ℕ} (a b : Fin B → E) {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : F) (u : Fin B → F) :
    Integrable (fun β : Fin B → Fin 4 → O.Θ => ‖A - ∑ i, zBlk O φ (a i) (b i) (β i) • u i‖ ^ 2)
      (Measure.pi fun _ : Fin B => Measure.pi fun _ : Fin 4 => O.P) ∧
    ∫ β, ‖A - ∑ i, zBlk O φ (a i) (b i) (β i) • u i‖ ^ 2
        ∂(Measure.pi fun _ : Fin B => Measure.pi fun _ : Fin 4 => O.P) =
      ‖A‖ ^ 2 + ∑ i, (varF O φ (a i) + varF O φ (b i)) * ‖u i‖ ^ 2 := by
  set μ := Measure.pi fun _ : Fin B => Measure.pi fun _ : Fin 4 => O.P
  set Z : Fin B → (Fin B → Fin 4 → O.Θ) → ℝ := fun j β => zBlk O φ (a j) (b j) (β j) with hZ
  have hZm : ∀ j, Measurable (Z j) := fun j => (measurable_zBlk (a j) (b j)).comp (measurable_pi_apply j)
  have hZb : ∀ j β, |Z j β| ≤ 2 := fun j β => abs_zBlk_le hO _ _ _
  have iZ : ∀ j, Integrable (Z j) μ := fun j => integrable_of_abs_le (hZm j) (hZb j)
  have iZZ : ∀ j l, Integrable (fun β => Z j β * Z l β) μ := fun j l =>
    integrable_of_abs_le ((hZm j).mul (hZm l)) (C := 4) fun β => by
      rw [abs_mul]
      nlinarith [hZb j β, hZb l β, abs_nonneg (Z j β), abs_nonneg (Z l β)]
  have hZ0 : ∀ j, ∫ β, Z j β ∂μ = 0 := fun j => by
    simp only [hZ]
    rw [integral_comp_eval_pi _ (measurable_zBlk (a j) (b j)).aestronglyMeasurable j]
    exact integral_blkDiff hO 0 1 (a j) (b j)
  have hZZ : ∀ j l, j ≠ l → ∫ β, Z j β * Z l β ∂μ = 0 := fun j l hjl => by
    simp only [hZ]
    rw [integral_mul_eval_pi _ (measurable_zBlk (a j) (b j)) (measurable_zBlk (a l) (b l)) hjl,
      integral_zBlk hO (a j) (b j), zero_mul]
  have hZsq : ∀ j, ∫ β, Z j β * Z j β ∂μ = varF O φ (a j) + varF O φ (b j) := fun j => by
    simp only [hZ, ← sq]
    rw [integral_comp_eval_pi _ ((measurable_zBlk (a j) (b j)).pow_const 2).aestronglyMeasurable j]
    exact integral_blkDiff_sq hO (by decide) (a j) (b j)
  have hexp : ∀ β, ‖A - ∑ i, zBlk O φ (a i) (b i) (β i) • u i‖ ^ 2 =
      ‖A‖ ^ 2 - 2 * ∑ j, Z j β * ⟪A, u j⟫ + ∑ j, ∑ l, Z j β * (Z l β * ⟪u j, u l⟫) :=
    fun β => norm_sub_sum_smul_sq A (fun j => Z j β) u
  have iL : Integrable (fun β => ∑ j, Z j β * ⟪A, u j⟫) μ :=
    integrable_finsetSum _ fun j _ => (iZ j).mul_const _
  have iQ1 : ∀ j l, Integrable (fun β => Z j β * (Z l β * ⟪u j, u l⟫)) μ := fun j l => by
    simp_rw [← mul_assoc]
    exact (iZZ j l).mul_const _
  have iQ : Integrable (fun β => ∑ j, ∑ l, Z j β * (Z l β * ⟪u j, u l⟫)) μ :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => iQ1 j l
  have iA : Integrable (fun β => ‖A‖ ^ 2 - 2 * ∑ j, Z j β * ⟪A, u j⟫) μ :=
    (integrable_const _).sub (iL.const_mul 2)
  refine ⟨?_, ?_⟩
  · simp_rw [hexp]
    exact iA.add iQ
  rw [integral_congr_ae (ae_of_all _ hexp)]
  have hL0 : ∫ β, ∑ j, Z j β * ⟪A, u j⟫ ∂μ = 0 := by
    rw [integral_finsetSum _ fun j _ => (iZ j).mul_const _]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_mul_const, hZ0, zero_mul]
  have hQ : ∫ β, ∑ j, ∑ l, Z j β * (Z l β * ⟪u j, u l⟫) ∂μ =
      ∑ j, (varF O φ (a j) + varF O φ (b j)) * ‖u j‖ ^ 2 := by
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => iQ1 j l]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun l _ => iQ1 j l, Finset.sum_eq_single j]
    · simp_rw [← mul_assoc]
      rw [integral_mul_const, hZsq, real_inner_self_eq_norm_sq]
    · intro l _ hl
      simp_rw [← mul_assoc]
      rw [integral_mul_const, hZZ j l (Ne.symm hl), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ j) h
  rw [integral_add iA iQ, integral_sub (integrable_const _) (iL.const_mul 2), integral_const_mul, hL0, hQ,
    integral_const, probReal_univ, one_smul]
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The padding has mean `2 - (1/B) Σ_i v(p_i)`: the calibration differences lie in `[-1, 1]`, so the padding is
never clipped, and `E C_i² = 2 v(p_i)`. -/
theorem integral_pad (hO : StageOracleF O φ ℓ) {B : ℕ} (hB : 0 < B) (p : Fin B → E) :
    ∫ β, max (2 - (∑ i, calBlk O (p i) (β i) ^ 2) / (2 * B)) 0
        ∂(Measure.pi fun _ : Fin B => Measure.pi fun _ : Fin 4 => O.P) =
      2 - (∑ i, varF O φ (p i)) / B := by
  set μ := Measure.pi fun _ : Fin B => Measure.pi fun _ : Fin 4 => O.P
  have hB' : (0 : ℝ) < B := Nat.cast_pos.2 hB
  have hC : ∀ (i : Fin B) (β : Fin B → Fin 4 → O.Θ), calBlk O (p i) (β i) ^ 2 ≤ 1 := fun i β => by
    have := abs_calBlk_le hO (p i) (β i)
    rw [← sq_abs]
    nlinarith [abs_nonneg (calBlk O (p i) (β i))]
  have hmax : ∀ β : Fin B → Fin 4 → O.Θ, max (2 - (∑ i, calBlk O (p i) (β i) ^ 2) / (2 * B)) 0 =
      2 - (∑ i, calBlk O (p i) (β i) ^ 2) / (2 * B) := fun β => by
    refine max_eq_left ?_
    have hs : ∑ i, calBlk O (p i) (β i) ^ 2 ≤ B := by
      calc ∑ i, calBlk O (p i) (β i) ^ 2 ≤ ∑ _i : Fin B, (1 : ℝ) := Finset.sum_le_sum fun i _ => hC i β
        _ = B := by simp
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith
  have iC : ∀ i : Fin B, Integrable (fun β : Fin B → Fin 4 → O.Θ => calBlk O (p i) (β i) ^ 2) μ := fun i =>
    integrable_of_abs_le (((measurable_calBlk (p i)).comp (measurable_pi_apply i)).pow_const 2) (C := 1)
      fun β => by rw [abs_of_nonneg (sq_nonneg _)]; exact hC i β
  simp_rw [hmax]
  rw [integral_sub (integrable_const _) ((integrable_finsetSum _ fun i _ => iC i).div_const _), integral_div,
    integral_finsetSum _ fun i _ => iC i, integral_const, probReal_univ, one_smul]
  have hi : ∀ i : Fin B, ∫ β, calBlk O (p i) (β i) ^ 2 ∂μ = 2 * varF O φ (p i) := fun i => by
    rw [integral_comp_eval_pi _ ((measurable_calBlk (p i)).pow_const 2).aestronglyMeasurable i]
    exact integral_calBlk_sq hO (p i)
  simp_rw [hi]
  rw [← Finset.mul_sum]
  field_simp

/-- The pair noise against the probe: `E (v(z + s W) + v(z - s W)) ‖W‖² ≤ 2 n v̄ + (2n)^{1/2}/4`, from `v ≤ 1/4` and
`E |‖W‖² - n| ≤ (2n)^{1/2}` (the fourth moment `E ‖W‖⁴ = n(n+2)`). -/
theorem integral_varF_norm_sq_le (hO : StageOracleF O φ ℓ) (hn : 1 ≤ Module.finrank ℝ E) (z : E) (s : ℝ) :
    ∫ w, (varF O φ (z + s • w) + varF O φ (z - s • w)) * ‖w‖ ^ 2 ∂stdGaussian E ≤
      2 * (Module.finrank ℝ E * ∫ w, varF O φ (z + s • w) ∂stdGaussian E) +
        Real.sqrt (2 * Module.finrank ℝ E) / 4 := by
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn_def
  have hn1 : (1 : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast hn
  set v : E → ℝ := fun w => varF O φ (z + s • w) with hv
  have hvm : Measurable v := hO.measurable_varF.comp (measurable_const.add (measurable_id.const_smul s))
  have hvm' : Measurable fun w : E => varF O φ (z - s • w) :=
    hO.measurable_varF.comp (measurable_const.sub (measurable_id.const_smul s))
  have hv0 : ∀ w, 0 ≤ v w := fun w => StageOracleF.varF_nonneg _
  have hv1 : ∀ w, v w ≤ 1 / 4 := fun w => hO.varF_le _
  have i2 : Integrable (fun w : E => ‖w‖ ^ 2) (stdGaussian E) := integrable_norm_pow_std 2
  have i4 : Integrable (fun w : E => ‖w‖ ^ 4) (stdGaussian E) := integrable_norm_pow_std 4
  have iv : Integrable v (stdGaussian E) := integrable_of_abs_le hvm (C := 1 / 4) fun w => by
    rw [abs_of_nonneg (hv0 w)]; exact hv1 w
  have ivw : Integrable (fun w => v w * ‖w‖ ^ 2) (stdGaussian E) :=
    i2.bdd_mul hvm.aestronglyMeasurable (c := 1 / 4) (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hv0 w)]; exact hv1 w)
  have ivw' : Integrable (fun w => varF O φ (z - s • w) * ‖w‖ ^ 2) (stdGaussian E) :=
    i2.bdd_mul hvm'.aestronglyMeasurable (c := 1 / 4) (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (StageOracleF.varF_nonneg _)]; exact hO.varF_le _)
  -- the symmetric half
  have hneg : ∫ w, varF O φ (z - s • w) * ‖w‖ ^ 2 ∂stdGaussian E = ∫ w, v w * ‖w‖ ^ 2 ∂stdGaussian E := by
    have h := integral_neg_eq (E := E) (fun w => v w * ‖w‖ ^ 2)
    simp only [hv, smul_neg, norm_neg, ← sub_eq_add_neg] at h
    exact h
  have hsplit : ∫ w, (varF O φ (z + s • w) + varF O φ (z - s • w)) * ‖w‖ ^ 2 ∂stdGaussian E =
      2 * ∫ w, v w * ‖w‖ ^ 2 ∂stdGaussian E := by
    simp_rw [add_mul]
    rw [integral_add ivw ivw', hneg]
    ring
  -- the centred part, with `|t| ≤ t²/(2a) + a/2` at `a = (2n)^{1/2}`
  set a : ℝ := Real.sqrt (2 * n) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 (by linarith)
  have ha2 : a ^ 2 = 2 * n := Real.sq_sqrt (by linarith)
  have hpt : ∀ w : E, v w * ‖w‖ ^ 2 ≤ n * v w +
      1 / 8 * ((‖w‖ ^ 4 - 2 * n * ‖w‖ ^ 2 + n ^ 2) / (2 * a) + a / 2) + 1 / 8 * (‖w‖ ^ 2 - n) := by
    intro w
    have h1 : (v w - 1 / 8) * (‖w‖ ^ 2 - n) ≤ 1 / 8 * |‖w‖ ^ 2 - n| := by
      have hb : |v w - 1 / 8| ≤ 1 / 8 := by rw [abs_le]; constructor <;> linarith [hv0 w, hv1 w]
      calc (v w - 1 / 8) * (‖w‖ ^ 2 - n) ≤ |(v w - 1 / 8) * (‖w‖ ^ 2 - n)| := le_abs_self _
        _ = |v w - 1 / 8| * |‖w‖ ^ 2 - n| := abs_mul _ _
        _ ≤ 1 / 8 * |‖w‖ ^ 2 - n| := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
    have h2 : |‖w‖ ^ 2 - n| ≤ (‖w‖ ^ 4 - 2 * n * ‖w‖ ^ 2 + n ^ 2) / (2 * a) + a / 2 := by
      have e : ‖w‖ ^ 4 - 2 * n * ‖w‖ ^ 2 + n ^ 2 = (‖w‖ ^ 2 - n) ^ 2 := by ring
      rw [e, div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (|‖w‖ ^ 2 - n| - a), sq_abs (‖w‖ ^ 2 - n)]
    nlinarith [h1, h2]
  have iQ : Integrable (fun w : E => ‖w‖ ^ 4 - 2 * n * ‖w‖ ^ 2 + n ^ 2) (stdGaussian E) :=
    (i4.sub (i2.const_mul (2 * n))).add (integrable_const _)
  have hQ : ∫ w : E, (‖w‖ ^ 4 - 2 * n * ‖w‖ ^ 2 + n ^ 2) ∂stdGaussian E = 2 * n := by
    have i4' : Integrable (fun w : E => ‖w‖ ^ 4 - 2 * n * ‖w‖ ^ 2) (stdGaussian E) := i4.sub (i2.const_mul (2 * n))
    rw [integral_add i4' (integrable_const _), integral_sub i4 (i2.const_mul (2 * n)), integral_const_mul,
      integral_norm_pow_four_std, integral_norm_sq_std]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [← hn_def]
    ring
  have i2n : Integrable (fun w : E => ‖w‖ ^ 2 - n) (stdGaussian E) := i2.sub (integrable_const _)
  have h2n : ∫ w : E, (‖w‖ ^ 2 - n) ∂stdGaussian E = 0 := by
    rw [integral_sub i2 (integrable_const _), integral_norm_sq_std]
    simp [hn_def]
  have iA : Integrable (fun w => n * v w) (stdGaussian E) := iv.const_mul n
  have iQd : Integrable (fun w : E => (‖w‖ ^ 4 - 2 * n * ‖w‖ ^ 2 + n ^ 2) / (2 * a)) (stdGaussian E) :=
    iQ.div_const _
  have iB' : Integrable (fun w : E => (‖w‖ ^ 4 - 2 * n * ‖w‖ ^ 2 + n ^ 2) / (2 * a) + a / 2) (stdGaussian E) :=
    iQd.add (integrable_const _)
  have iB : Integrable (fun w : E => 1 / 8 * ((‖w‖ ^ 4 - 2 * n * ‖w‖ ^ 2 + n ^ 2) / (2 * a) + a / 2))
      (stdGaussian E) := iB'.const_mul _
  have iC : Integrable (fun w : E => 1 / 8 * (‖w‖ ^ 2 - n)) (stdGaussian E) := i2n.const_mul _
  have iAB : Integrable (fun w => n * v w + 1 / 8 * ((‖w‖ ^ 4 - 2 * n * ‖w‖ ^ 2 + n ^ 2) / (2 * a) + a / 2))
      (stdGaussian E) := iA.add iB
  have iR : Integrable (fun w => n * v w + 1 / 8 * ((‖w‖ ^ 4 - 2 * n * ‖w‖ ^ 2 + n ^ 2) / (2 * a) + a / 2) +
      1 / 8 * (‖w‖ ^ 2 - n)) (stdGaussian E) := iAB.add iC
  have hR : ∫ w, (n * v w + 1 / 8 * ((‖w‖ ^ 4 - 2 * n * ‖w‖ ^ 2 + n ^ 2) / (2 * a) + a / 2) +
      1 / 8 * (‖w‖ ^ 2 - n)) ∂stdGaussian E = n * ∫ w, v w ∂stdGaussian E + a / 8 := by
    rw [integral_add iAB iC, integral_add iA iB, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_add iQd (integrable_const _), integral_div, hQ, h2n]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have e2 : 2 * n / (2 * a) = a / 2 := by
      rw [div_eq_iff (by positivity)]
      nlinarith [ha2]
    rw [e2]
    ring
  have hle : ∫ w, v w * ‖w‖ ^ 2 ∂stdGaussian E ≤ n * ∫ w, v w ∂stdGaussian E + a / 8 :=
    hR ▸ integral_mono ivw iR hpt
  rw [hsplit]
  linarith

end Moments

/-! ### The step -/

section Step

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_snoc {B : ℕ} : Measurable fun p : (Fin B → E) × E => (Fin.snoc p.1 p.2 : Fin (B + 1) → E) := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : (j : ℕ) < B
  · have e : (fun p : (Fin B → E) × E => (Fin.snoc p.1 p.2 : Fin (B + 1) → E) j) = fun p => p.1 ⟨j, h⟩ := by
      funext p
      simp [Fin.snoc, h]
      rfl
    rw [e]
    exact (measurable_pi_apply _).comp measurable_fst
  · have e : (fun p : (Fin B → E) × E => (Fin.snoc p.1 p.2 : Fin (B + 1) → E) j) = fun p => p.2 := by
      funext p
      simp [Fin.snoc, h]
    rw [e]
    exact measurable_snd

variable (P : OctParams) {O : ROracle E} {φ : E → ℝ} {ℓ : ℝ}

/-- **One field step.** `E ‖x' - w‖² ≤ ‖(1 - a')x - w - h' g‖² + (h'²/B₀)(E ‖X - g‖² + κ² n (1 + 1/6))`, in the form
`∫⁻ ofReal(‖x' - w‖²/(2h'))`, for every oracle of the field class. -/
theorem lintegral_cXF_dist (hO : StageOracleF O φ ℓ) {L : ℝ} (hL : 0 < L)
    (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (hs : 0 < P.s) (hn : 1 ≤ Module.finrank ℝ E) (hB : 0 < P.B0)
    (hh : 0 < P.h) (q : StState E) (w : E) :
    ∫⁻ ζ, ENNReal.ofReal (‖cXF P O q ζ - w‖ ^ 2 / (2 * (P.h / 2))) ∂cinLawF E O P.B0 ≤
      ENNReal.ofReal ((‖(1 - (2 * P.TB)⁻¹) • q.2.1 - w - (P.h / 2) • steinGrad φ P.s (q.1 + q.2.1)‖ ^ 2 +
        (P.h / 2) ^ 2 / P.B0 * (∫ W, ‖pairEst P φ (q.1 + q.2.1) W - steinGrad φ P.s (q.1 + q.2.1)‖ ^ 2
          ∂stdGaussian E + P.κ ^ 2 * Module.finrank ℝ E * (1 + 1 / 6))) / (2 * (P.h / 2))) := by
  set k : ℝ := P.h / 2 * P.κ / (2 * P.B0) with hk
  set r : ℝ := 2 * (P.h / 2) with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set z : E := q.1 + q.2.1 with hz
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn_def
  have hn1 : (1 : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast hn
  have hB' : (0 : ℝ) < P.B0 := Nat.cast_pos.2 hB
  have hφm : Measurable φ := (continuous_of_lip hφ).measurable
  set μV := Measure.pi fun _ : Fin (P.B0 + 1) => stdGaussian E with hμV
  set μW := Measure.pi fun _ : Fin P.B0 => stdGaussian E with hμW
  set μβ := Measure.pi fun _ : Fin P.B0 => Measure.pi fun _ : Fin 4 => O.P with hμβ
  set v : E → ℝ := varF O φ with hv
  set A : (Fin P.B0 → E) → E := driftN P φ q w with hA
  -- the integrand, through the assembled directions
  obtain ⟨G, hG⟩ : ∃ G : (Fin P.B0 → E) → E → (Fin P.B0 → E) → (Fin P.B0 → Fin 4 → O.Θ) → ℝ≥0∞,
      G = fun W Ξ W' β => ENNReal.ofReal (‖cXF P O q ((Fin.snoc W Ξ, W'), β) - w‖ ^ 2 / r) := ⟨_, rfl⟩
  have hGm : Measurable fun p : (((Fin P.B0 → E) × E) × (Fin P.B0 → E)) × (Fin P.B0 → Fin 4 → O.Θ) =>
      G p.1.1.1 p.1.1.2 p.1.2 p.2 := by
    rw [hG]
    have h1 : Measurable fun p : (((Fin P.B0 → E) × E) × (Fin P.B0 → E)) × (Fin P.B0 → Fin 4 → O.Θ) =>
        ((q, ((Fin.snoc p.1.1.1 p.1.1.2 : Fin (P.B0 + 1) → E), p.1.2), p.2) : StState E × CInF E P.B0 O.Θ) :=
      measurable_const.prodMk (((measurable_snoc.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    exact ENNReal.measurable_ofReal.comp (((((measurable_cXF P O).comp h1).sub_const w).norm.pow_const 2).div_const r)
  have hGform : ∀ W Ξ W' β, G W Ξ W' β = ENNReal.ofReal (‖A W - ∑ i, zBlk O φ (z + P.s • W i) (z - P.s • W i)
      (β i) • (k • W i) + (k * Real.sqrt (2 * P.B0 * max (2 - (∑ i, calBlk O (z + P.s • W' i) (β i) ^ 2) /
        (2 * P.B0)) 0)) • Ξ‖ ^ 2 / r) := by
    intro W Ξ W' β
    rw [hG]
    dsimp only
    rw [cXF_sub_eq P O φ hB q w]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rfl
  -- A: the canonical law to the iterated integral over the probes, the padding, the calibration and the blocks
  have hF : Measurable fun ζ : CInF E P.B0 O.Θ => ENNReal.ofReal (‖cXF P O q ζ - w‖ ^ 2 / r) :=
    ENNReal.measurable_ofReal.comp (((((measurable_cXF P O).comp (measurable_const.prodMk measurable_id)).sub_const
      w).norm.pow_const 2).div_const r)
  have hstepA : ∫⁻ ζ, ENNReal.ofReal (‖cXF P O q ζ - w‖ ^ 2 / r) ∂cinLawF E O P.B0 =
      ∫⁻ W, ∫⁻ Ξ, ∫⁻ W', ∫⁻ β, G W Ξ W' β ∂μβ ∂μW ∂stdGaussian E ∂μW := by
    have hF2 : Measurable fun vw : (Fin (P.B0 + 1) → E) × (Fin P.B0 → E) =>
        ∫⁻ β, ENNReal.ofReal (‖cXF P O q (vw, β) - w‖ ^ 2 / r) ∂μβ := hF.lintegral_prod_right'
    unfold cinLawF
    rw [lintegral_prod _ hF.aemeasurable, lintegral_prod _ hF2.aemeasurable]
    have hsnoc : ∀ V : Fin (P.B0 + 1) → E, ∫⁻ W', ∫⁻ β, ENNReal.ofReal (‖cXF P O q ((V, W'), β) - w‖ ^ 2 / r)
        ∂μβ ∂μW = (fun W Ξ => ∫⁻ W', ∫⁻ β, G W Ξ W' β ∂μβ ∂μW) (fun i => V i.castSucc) (V (Fin.last P.B0)) := by
      intro V
      rw [hG]
      have e : (Fin.snoc (fun i : Fin P.B0 => V i.castSucc) (V (Fin.last P.B0)) : Fin (P.B0 + 1) → E) = V :=
        Fin.snoc_init_self V
      dsimp only
      rw [e]
    rw [lintegral_congr hsnoc]
    exact lintegral_pi_castSucc_last (F := fun W Ξ => ∫⁻ W', ∫⁻ β, G W Ξ W' β ∂μβ ∂μW)
      (hGm.lintegral_prod_right'.lintegral_prod_right' : Measurable fun p : (Fin P.B0 → E) × E =>
        ∫⁻ W', ∫⁻ β, G p.1 p.2 W' β ∂μβ ∂μW)
  -- C: the padding direction innermost
  have hstepC : ∀ W, ∫⁻ Ξ, ∫⁻ W', ∫⁻ β, G W Ξ W' β ∂μβ ∂μW ∂stdGaussian E =
      ∫⁻ W', ∫⁻ β, ∫⁻ Ξ, G W Ξ W' β ∂stdGaussian E ∂μβ ∂μW := by
    intro W
    have h3 : Measurable fun p : (E × (Fin P.B0 → E)) × (Fin P.B0 → Fin 4 → O.Θ) => G W p.1.1 p.1.2 p.2 :=
      hGm.comp (((measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    rw [lintegral_lintegral_swap (h3.lintegral_prod_right' : Measurable fun p : E × (Fin P.B0 → E) =>
      ∫⁻ β, G W p.1 p.2 β ∂μβ).aemeasurable]
    refine lintegral_congr fun W' => ?_
    have h4 : Measurable fun p : E × (Fin P.B0 → Fin 4 → O.Θ) => G W p.1 W' p.2 :=
      hGm.comp (((measurable_const.prodMk measurable_fst).prodMk measurable_const).prodMk measurable_snd)
    exact lintegral_lintegral_swap h4.aemeasurable
  -- D: the padding direction averaged out
  have hstepD : ∀ W W' β, ∫⁻ Ξ, G W Ξ W' β ∂stdGaussian E =
      ENNReal.ofReal ((‖A W - ∑ i, zBlk O φ (z + P.s • W i) (z - P.s • W i) (β i) • (k • W i)‖ ^ 2 +
        k ^ 2 * (2 * P.B0 * max (2 - (∑ i, calBlk O (z + P.s • W' i) (β i) ^ 2) / (2 * P.B0)) 0) * n) / r) := by
    intro W W' β
    simp_rw [hGform]
    set pad := max (2 - (∑ i, calBlk O (z + P.s • W' i) (β i) ^ 2) / (2 * P.B0)) 0
    have hpad0 : 0 ≤ pad := le_max_right _ _
    obtain ⟨hi, he⟩ := integral_norm_add_smul_std (E := E)
      (A W - ∑ i, zBlk O φ (z + P.s • W i) (z - P.s • W i) (β i) • (k • W i)) (k * Real.sqrt (2 * P.B0 * pad))
    have hp : (k * Real.sqrt (2 * P.B0 * pad)) ^ 2 = k ^ 2 * (2 * P.B0 * pad) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hp] at he
    rw [← he, ← integral_div, ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
      (Eventually.of_forall fun Ξ => div_nonneg (sq_nonneg _) hr0.le)]
  -- E: the blocks averaged out
  have hv0 : ∀ x, 0 ≤ v x := fun x => StageOracleF.varF_nonneg x
  have hv1 : ∀ x, v x ≤ 1 / 4 := fun x => hO.varF_le x
  have hstepE : ∀ W W' : Fin P.B0 → E, ∫⁻ β, ENNReal.ofReal ((‖A W - ∑ i, zBlk O φ (z + P.s • W i) (z - P.s • W i) (β i) •
        (k • W i)‖ ^ 2 + k ^ 2 * (2 * P.B0 * max (2 - (∑ i, calBlk O (z + P.s • W' i) (β i) ^ 2) / (2 * P.B0)) 0) *
          n) / r) ∂μβ =
      ENNReal.ofReal ((‖A W‖ ^ 2 + ∑ i, (v (z + P.s • W i) + v (z - P.s • W i)) * ‖k • W i‖ ^ 2 +
        k ^ 2 * (2 * P.B0 * (2 - (∑ i, v (z + P.s • W' i)) / P.B0)) * n) / r) := by
    intro W W'
    obtain ⟨hi1, he1⟩ := integral_norm_sub_zW hO (fun i => z + P.s • W i) (fun i => z - P.s • W i) (A W)
      (fun i => k • W i)
    have hpad := integral_pad hO hB (fun i => z + P.s • W' i)
    have hPm : Measurable fun β : Fin P.B0 → Fin 4 → O.Θ =>
        max (2 - (∑ i, calBlk O (z + P.s • W' i) (β i) ^ 2) / (2 * P.B0)) 0 :=
      (measurable_const.sub ((Finset.measurable_sum _ fun i _ =>
        ((measurable_calBlk _).comp (measurable_pi_apply i)).pow_const 2).div_const _)).max measurable_const
    have iP : Integrable (fun β : Fin P.B0 → Fin 4 → O.Θ =>
        max (2 - (∑ i, calBlk O (z + P.s • W' i) (β i) ^ 2) / (2 * P.B0)) 0) μβ :=
      integrable_of_abs_le hPm (C := 2) fun β => by
        rw [abs_of_nonneg (le_max_right _ _)]
        refine max_le ?_ (by norm_num)
        have : 0 ≤ (∑ i, calBlk O (z + P.s • W' i) (β i) ^ 2) / (2 * P.B0) :=
          div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        linarith
    have iK : Integrable (fun β : Fin P.B0 → Fin 4 → O.Θ =>
        k ^ 2 * (2 * P.B0 * max (2 - (∑ i, calBlk O (z + P.s • W' i) (β i) ^ 2) / (2 * P.B0)) 0) * n) μβ :=
      ((iP.const_mul (2 * P.B0)).const_mul (k ^ 2)).mul_const n
    have iS : Integrable (fun β : Fin P.B0 → Fin 4 → O.Θ =>
        ‖A W - ∑ i, zBlk O φ (z + P.s • W i) (z - P.s • W i) (β i) • (k • W i)‖ ^ 2 +
          k ^ 2 * (2 * P.B0 * max (2 - (∑ i, calBlk O (z + P.s • W' i) (β i) ^ 2) / (2 * P.B0)) 0) * n) μβ :=
      hi1.add iK
    rw [← ofReal_integral_eq_lintegral_ofReal (iS.div_const r) (Eventually.of_forall fun β => div_nonneg
      (add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity)
        (le_max_right _ _))) (by positivity))) hr0.le), integral_div, integral_add hi1 iK, he1,
      integral_mul_const, integral_const_mul, integral_const_mul, hpad]
  -- F: the calibration directions averaged out
  set vbar : ℝ := ∫ x, v (z + P.s • x) ∂stdGaussian E with hvbar
  have hvzm : Measurable fun x : E => v (z + P.s • x) :=
    hO.measurable_varF.comp (measurable_const.add (measurable_id.const_smul _))
  have iv : Integrable (fun x : E => v (z + P.s • x)) (stdGaussian E) :=
    integrable_of_abs_le hvzm (C := 1 / 4) fun x => by rw [abs_of_nonneg (hv0 _)]; exact hv1 _
  have hstepF : ∀ W : Fin P.B0 → E, ∫⁻ W', ENNReal.ofReal ((‖A W‖ ^ 2 + ∑ i, (v (z + P.s • W i) + v (z - P.s • W i)) *
        ‖k • W i‖ ^ 2 + k ^ 2 * (2 * P.B0 * (2 - (∑ i, v (z + P.s • W' i)) / P.B0)) * n) / r) ∂μW =
      ENNReal.ofReal ((‖A W‖ ^ 2 + ∑ i, (v (z + P.s • W i) + v (z - P.s • W i)) * ‖k • W i‖ ^ 2 +
        k ^ 2 * (2 * P.B0 * (2 - vbar)) * n) / r) := by
    intro W
    set S := ‖A W‖ ^ 2 + ∑ i, (v (z + P.s • W i) + v (z - P.s • W i)) * ‖k • W i‖ ^ 2 with hS
    have hS0 : 0 ≤ S := add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (add_nonneg (hv0 _) (hv0 _)) (sq_nonneg _))
    have ivi : ∀ i : Fin P.B0, Integrable (fun W' : Fin P.B0 → E => v (z + P.s • W' i)) μW := fun i =>
      integrable_comp_eval_pi (stdGaussian E) iv i
    have isum : Integrable (fun W' : Fin P.B0 → E => ∑ i, v (z + P.s • W' i)) μW :=
      integrable_finsetSum _ fun i _ => ivi i
    have hsum0 : ∀ W' : Fin P.B0 → E, ∑ i, v (z + P.s • W' i) ≤ P.B0 / 4 := fun W' => by
      calc ∑ i, v (z + P.s • W' i) ≤ ∑ _i : Fin P.B0, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ => hv1 _
        _ = P.B0 / 4 := by simp; ring
    have iT : Integrable (fun W' : Fin P.B0 → E => S + k ^ 2 * (2 * P.B0 * (2 - (∑ i, v (z + P.s • W' i)) / P.B0)) * n)
        μW := (integrable_const S).add ((((integrable_const 2).sub (isum.div_const _)).const_mul _).const_mul _
          |>.mul_const _)
    have hT0 : ∀ W' : Fin P.B0 → E, 0 ≤ (S + k ^ 2 * (2 * P.B0 * (2 - (∑ i, v (z + P.s • W' i)) / P.B0)) * n) / r :=
      fun W' => by
        have h1 : (∑ i, v (z + P.s • W' i)) / P.B0 ≤ 1 / 4 := by
          rw [div_le_iff₀ hB']; linarith [hsum0 W']
        have h2 : 0 ≤ 2 - (∑ i, v (z + P.s • W' i)) / P.B0 := by linarith
        positivity
    rw [← ofReal_integral_eq_lintegral_ofReal (iT.div_const r) (Eventually.of_forall hT0), integral_div]
    congr 2
    have iT2 : Integrable (fun W' : Fin P.B0 → E => k ^ 2 * (2 * P.B0 * (2 - (∑ i, v (z + P.s • W' i)) / P.B0)) * n)
        μW := (((integrable_const 2).sub (isum.div_const _)).const_mul _).const_mul _ |>.mul_const _
    rw [integral_add (integrable_const S) iT2, integral_mul_const, integral_const_mul, integral_const_mul,
      integral_sub (integrable_const _) (isum.div_const _), integral_div, integral_finsetSum _ fun i _ => ivi i]
    have hi : ∀ i : Fin P.B0, ∫ W' : Fin P.B0 → E, v (z + P.s • W' i) ∂μW = vbar := fun i =>
      integral_comp_eval_pi (stdGaussian E) hvzm.aestronglyMeasurable i
    simp only [hi, integral_const, probReal_univ, smul_eq_mul, one_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  -- G: the probes
  obtain ⟨hDi, hDe⟩ := integral_driftN P hL hφ hs hn hB q w
  rw [← hn_def] at hDe
  have hstepG : ∫⁻ W, ENNReal.ofReal ((‖A W‖ ^ 2 + ∑ i, (v (z + P.s • W i) + v (z - P.s • W i)) *
        ‖k • W i‖ ^ 2 + k ^ 2 * (2 * P.B0 * (2 - vbar)) * n) / r) ∂μW ≤
      ENNReal.ofReal ((∫ W, ‖A W‖ ^ 2 ∂μW + P.B0 * (k ^ 2 * (2 * (n * vbar) + Real.sqrt (2 * n) / 4)) +
        k ^ 2 * (2 * P.B0 * (2 - vbar)) * n) / r) := by
    have hgm : Measurable fun x : E => (v (z + P.s • x) + v (z - P.s • x)) * ‖k • x‖ ^ 2 :=
      (hvzm.add (hO.measurable_varF.comp (measurable_const.sub (measurable_id.const_smul _)))).mul
        ((measurable_id.const_smul k).norm.pow_const 2)
    have ig : Integrable (fun x : E => (v (z + P.s • x) + v (z - P.s • x)) * ‖k • x‖ ^ 2) (stdGaussian E) :=
      (integrable_norm_smul_sq (E := E) k).bdd_mul
        (hvzm.add (hO.measurable_varF.comp (measurable_const.sub (measurable_id.const_smul _)))).aestronglyMeasurable
        (c := 1 / 2) (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (hv0 _) (hv0 _))]
          linarith [hv1 (z + P.s • x), hv1 (z - P.s • x)])
    have igi : ∀ i : Fin P.B0, Integrable (fun W : Fin P.B0 → E =>
        (v (z + P.s • W i) + v (z - P.s • W i)) * ‖k • W i‖ ^ 2) μW := fun i =>
      integrable_comp_eval_pi (stdGaussian E) ig i
    have iT : Integrable (fun W : Fin P.B0 → E => ‖A W‖ ^ 2 + ∑ i, (v (z + P.s • W i) + v (z - P.s • W i)) *
        ‖k • W i‖ ^ 2 + k ^ 2 * (2 * P.B0 * (2 - vbar)) * n) μW :=
      (hDi.add (integrable_finsetSum _ fun i _ => igi i)).add (integrable_const _)
    have hvb : vbar ≤ 1 / 4 := by
      calc vbar ≤ ∫ _x : E, (1 / 4 : ℝ) ∂stdGaussian E := integral_mono iv (integrable_const _) fun x => hv1 _
        _ = 1 / 4 := by simp
    have hT0 : ∀ W : Fin P.B0 → E, 0 ≤ (‖A W‖ ^ 2 + ∑ i, (v (z + P.s • W i) + v (z - P.s • W i)) *
        ‖k • W i‖ ^ 2 + k ^ 2 * (2 * P.B0 * (2 - vbar)) * n) / r := fun W => by
      have : 0 ≤ ∑ i, (v (z + P.s • W i) + v (z - P.s • W i)) * ‖k • W i‖ ^ 2 :=
        Finset.sum_nonneg fun i _ => mul_nonneg (add_nonneg (hv0 _) (hv0 _)) (sq_nonneg _)
      have h2 : 0 ≤ 2 - vbar := by linarith
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal (iT.div_const r) (Eventually.of_forall hT0), integral_div]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hr0.le)
    have iSg : Integrable (fun W : Fin P.B0 → E => ∑ i, (v (z + P.s • W i) + v (z - P.s • W i)) *
        ‖k • W i‖ ^ 2) μW := integrable_finsetSum _ fun i _ => igi i
    have iAS : Integrable (fun W : Fin P.B0 → E => ‖A W‖ ^ 2 + ∑ i, (v (z + P.s • W i) + v (z - P.s • W i)) *
        ‖k • W i‖ ^ 2) μW := hDi.add iSg
    have hDi' : Integrable (fun W : Fin P.B0 → E => ‖A W‖ ^ 2) μW := hDi
    rw [integral_add iAS (integrable_const _), integral_add hDi' iSg, integral_finsetSum _ fun i _ => igi i]
    have hgi : ∀ i : Fin P.B0, ∫ W : Fin P.B0 → E, (v (z + P.s • W i) + v (z - P.s • W i)) * ‖k • W i‖ ^ 2 ∂μW ≤
        k ^ 2 * (2 * (n * vbar) + Real.sqrt (2 * n) / 4) := fun i => by
      rw [integral_comp_eval_pi (stdGaussian E) hgm.aestronglyMeasurable i]
      have e : ∀ x : E, (v (z + P.s • x) + v (z - P.s • x)) * ‖k • x‖ ^ 2 =
          k ^ 2 * ((varF O φ (z + P.s • x) + varF O φ (z - P.s • x)) * ‖x‖ ^ 2) := fun x => by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hv]
        ring
      simp_rw [e]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_varF_norm_sq_le hO hn z P.s) (sq_nonneg _)
    have hsumle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hgi i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsumle
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith
  -- assembly
  rw [hstepA]
  calc ∫⁻ W, ∫⁻ Ξ, ∫⁻ W', ∫⁻ β, G W Ξ W' β ∂μβ ∂μW ∂stdGaussian E ∂μW
      = ∫⁻ W, ENNReal.ofReal ((‖A W‖ ^ 2 + ∑ i, (v (z + P.s • W i) + v (z - P.s • W i)) * ‖k • W i‖ ^ 2 +
          k ^ 2 * (2 * P.B0 * (2 - vbar)) * n) / r) ∂μW := by
        refine lintegral_congr fun W => ?_
        rw [hstepC W]
        simp_rw [hstepD W, hstepE W]
        exact hstepF W
    _ ≤ _ := hstepG
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hr0.le)
        rw [hDe]
        have hk2 : (P.B0 : ℝ) * k ^ 2 = (P.h / 2) ^ 2 * P.κ ^ 2 / P.B0 / 4 := by
          rw [hk]
          field_simp
          ring
        have hsq : Real.sqrt (2 * n) ≤ 8 * n / 3 := by
          rw [Real.sqrt_le_iff]
          constructor
          · positivity
          · nlinarith
        have hc : 0 ≤ (P.h / 2) ^ 2 * P.κ ^ 2 / P.B0 := by positivity
        have e1 : (P.h / 2) ^ 2 / P.B0 * (P.κ ^ 2 * n * (1 + 1 / 6)) =
            (P.h / 2) ^ 2 * P.κ ^ 2 / P.B0 * (7 / 6 * n) := by
          field_simp
          ring
        have e2 : (P.h / 2) ^ 2 / P.B0 * (P.κ ^ 2 * n / 2) = (P.h / 2) ^ 2 * P.κ ^ 2 / P.B0 * (n / 2) := by
          field_simp
        have e3 : P.B0 * (k ^ 2 * (2 * (n * vbar) + Real.sqrt (2 * n) / 4)) + k ^ 2 * (2 * P.B0 * (2 - vbar)) * n -
            2 * (P.B0 * (k ^ 2 * n)) = (P.B0 * k ^ 2) * (2 * n + Real.sqrt (2 * n) / 4) := by ring
        nlinarith [mul_le_mul_of_nonneg_left hsq hc, e1, e2, e3, hk2]

end Step

end

end BcoDim.Stage.N3
