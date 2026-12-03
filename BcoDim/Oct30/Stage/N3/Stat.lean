/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Stage.N3.Fourth

@[expose] public section

/-!
# The calibration statistic of the stage in the class N3

A step of the calibrated stage (Algorithm 5.4 of the paper) reads `4 B` rounds in `B` blocks of
four. A fair coin `c i` per block chooses its stage pair: rounds `4i, 4i+1` when `c i = true`,
rounds `4i+2, 4i+3` otherwise; the other pair of the block plays one point twice, so its read
difference is the noise difference alone. With `S` the sum over the stage pairs and `C` the sum
over the calibration pairs of the squared noise differences, the padding variance is
`P = (2 - C/(2B))₊` and the injected noise has variance factor `X = (S + 2 B P)/(4 B)`.

Main results, under `cnLaw B N = coins B ⊗ noiseOf N` for `N ∈ noiseN3`:

* `integral_statX_sub_one_sq_le : ∫ (X - 1)^2 ≤ 3 D4 / (16 B)`;
* `integral_statX_le : ∫ X ≤ 1 + D4 / (32 B)`.

`X - 1 = a + (C/(4B) - 1)₊` with `a = (S - C)/(4B) = (1/(4B)) Σ sgn(c i) e_i` a Rademacher
sum of the block differences `e_i`, so `E a = 0` and `E a^2 = (1/(16 B^2)) Σ E e_i^2`; the positive
part is a deviation of a sum of `B` independent squared pair differences above twice its mean.
-/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace BcoDim.Oct30.Stage.N3

open BcoDim.Oct30

noncomputable section

/-! ### Pairs and blocks -/

/-- The noise difference of the pair of block `i` that the bit `b` selects: rounds `4i, 4i+1`
for `true`, rounds `4i+2, 4i+3` for `false`. -/
def pairD : Bool → ℕ → (ℕ → ℝ) → ℝ
  | true, i, z => z (4 * i) - z (4 * i + 1)
  | false, i, z => z (4 * i + 2) - z (4 * i + 3)

theorem measurable_pairD (b : Bool) (i : ℕ) : Measurable (pairD b i) := by
  cases b
  · show Measurable fun z : ℕ → ℝ => z (4 * i + 2) - z (4 * i + 3)
    exact (measurable_pi_apply _).sub (measurable_pi_apply _)
  · show Measurable fun z : ℕ → ℝ => z (4 * i) - z (4 * i + 1)
    exact (measurable_pi_apply _).sub (measurable_pi_apply _)

/-- The sign of a coin. -/
def sgnB : Bool → ℝ
  | true => 1
  | false => -1

theorem sgnB_mul_self (b : Bool) : sgnB b * sgnB b = 1 := by cases b <;> norm_num [sgnB]

/-- The difference of the squared noise differences of the two pairs of block `i`. -/
def blkE (i : ℕ) (z : ℕ → ℝ) : ℝ := pairD true i z ^ 2 - pairD false i z ^ 2

theorem pairD_sq_sub (b : Bool) (i : ℕ) (z : ℕ → ℝ) :
    pairD b i z ^ 2 - pairD (!b) i z ^ 2 = sgnB b * blkE i z := by
  cases b <;> simp only [Bool.not_true, Bool.not_false, sgnB, blkE] <;> ring

/-! ### The statistic -/

variable (B : ℕ)

/-- The sum over the blocks of the squared noise differences of the pairs that `κ` selects. -/
def sqSum (κ : Fin B → Bool) (z : ℕ → ℝ) : ℝ := ∑ i : Fin B, pairD (κ i) i z ^ 2

theorem sqSum_nonneg (κ : Fin B → Bool) (z : ℕ → ℝ) : 0 ≤ sqSum B κ z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem measurable_sqSum (κ : Fin B → Bool) : Measurable (sqSum B κ) := by
  unfold sqSum
  exact Finset.measurable_sum _ fun i _ => (measurable_pairD _ _).pow_const 2

theorem sqSum_sub (c : Fin B → Bool) (z : ℕ → ℝ) :
    sqSum B c z - sqSum B (fun i => !c i) z = ∑ i : Fin B, sgnB (c i) * blkE i z := by
  unfold sqSum
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => pairD_sq_sub (c i) i z

/-- The padding variance `P = (2 - σ̂²)₊`, `σ̂² = C/(2B)` with `C` the calibration sum. -/
def padP (c : Fin B → Bool) (z : ℕ → ℝ) : ℝ := max (2 - sqSum B (fun i => !c i) z / (2 * B)) 0

/-- The variance factor `X = (S + 2 B P)/(4 B)` of the injected noise. -/
def statX (c : Fin B → Bool) (z : ℕ → ℝ) : ℝ := (sqSum B c z + 2 * B * padP B c z) / (4 * B)

theorem padP_nonneg (c : Fin B → Bool) (z : ℕ → ℝ) : 0 ≤ padP B c z := le_max_right _ _

theorem padP_le (c : Fin B → Bool) (z : ℕ → ℝ) : padP B c z ≤ 2 := by
  have : 0 ≤ sqSum B (fun i => !c i) z / (2 * B) := div_nonneg (sqSum_nonneg _ _ _) (by positivity)
  exact max_le (by linarith) (by norm_num)

theorem statX_nonneg (c : Fin B → Bool) (z : ℕ → ℝ) : 0 ≤ statX B c z :=
  div_nonneg (add_nonneg (sqSum_nonneg _ _ _) (mul_nonneg (by positivity) (padP_nonneg _ _ _)))
    (by positivity)

theorem measurable_padP (c : Fin B → Bool) : Measurable (padP B c) := by
  unfold padP
  exact (measurable_const.sub ((measurable_sqSum B _).div_const _)).max measurable_const

theorem measurable_statX (c : Fin B → Bool) : Measurable (statX B c) := by
  unfold statX
  exact ((measurable_sqSum B c).add (measurable_const.mul (measurable_padP B c))).div_const _

theorem four_mul_statX (hB : 0 < B) (c : Fin B → Bool) (z : ℕ → ℝ) :
    4 * B * statX B c z = sqSum B c z + 2 * B * padP B c z := by
  have hB' : (0 : ℝ) < B := Nat.cast_pos.2 hB
  unfold statX
  field_simp

theorem statX_eq' (hB : 0 < B) (c : Fin B → Bool) (z : ℕ → ℝ) :
    statX B c z = sqSum B c z / (4 * B) + padP B c z / 2 := by
  have hB' : (0 : ℝ) < B := Nat.cast_pos.2 hB
  unfold statX
  field_simp
  ring

theorem statX_le (hB : 0 < B) (c : Fin B → Bool) (z : ℕ → ℝ) :
    statX B c z ≤ sqSum B c z / (4 * B) + 1 := by
  rw [statX_eq' B hB]
  linarith [padP_le B c z]

/-- `X = 1 + (S - C)/(4B) + (C/(4B) - 1)₊`. -/
theorem statX_eq (hB : 0 < B) (c : Fin B → Bool) (z : ℕ → ℝ) :
    statX B c z = 1 + (sqSum B c z - sqSum B (fun i => !c i) z) / (4 * B) +
      max (sqSum B (fun i => !c i) z / (4 * B) - 1) 0 := by
  have hB' : (0 : ℝ) < B := Nat.cast_pos.2 hB
  rw [statX_eq' B hB]
  unfold padP
  rcases le_or_gt (sqSum B (fun i => !c i) z) (4 * B) with h | h
  · rw [max_eq_left (by rw [sub_nonneg, div_le_iff₀ (by positivity)]; linarith),
      max_eq_right (by rw [sub_nonpos, div_le_one (by positivity)]; exact h)]
    ring
  · rw [max_eq_right (by rw [sub_nonpos, le_div_iff₀ (by positivity)]; linarith),
      max_eq_left (by rw [sub_nonneg, one_le_div (by positivity)]; exact h.le)]
    ring

theorem sq_one_add_max_le {a c' s : ℝ} (hs : s - 1 = a + c') :
    (1 + a + max c' 0 - 1) ^ 2 ≤ a ^ 2 + max (s - 1) 0 ^ 2 := by
  rw [hs]
  rcases le_or_gt c' 0 with h | h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (max (a + c') 0)]
  · rw [max_eq_left h.le]
    rcases le_or_gt 0 (a + c') with h' | h'
    · rw [max_eq_left h']
      nlinarith [sq_nonneg a]
    · rw [max_eq_right h'.le]
      nlinarith [mul_pos h (show 0 < -(2 * a + c') by linarith)]

/-- `(X - 1)^2 ≤ ((S - C)/(4B))^2 + (S/(4B) - 1)₊^2`. -/
theorem statX_sub_one_sq_le (hB : 0 < B) (c : Fin B → Bool) (z : ℕ → ℝ) :
    (statX B c z - 1) ^ 2 ≤ ((sqSum B c z - sqSum B (fun i => !c i) z) / (4 * B)) ^ 2 +
      max (sqSum B c z / (4 * B) - 1) 0 ^ 2 := by
  rw [statX_eq B hB]
  exact sq_one_add_max_le (by ring)

theorem max_sub_one_sq_le {y d : ℝ} (h : y ≤ d + 1 / 2) : max (y - 1) 0 ^ 2 ≤ d ^ 2 := by
  rcases le_or_gt (y - 1) 0 with h' | h'
  · rw [max_eq_right h']
    nlinarith [sq_nonneg d]
  · rw [max_eq_left h'.le]
    nlinarith [mul_pos (show 0 < d - (y - 1) by linarith) (show 0 < d + (y - 1) by linarith)]

theorem max_sub_one_le {y d : ℝ} (h : y ≤ d + 1 / 2) : max (y - 1) 0 ≤ d ^ 2 / 2 := by
  rcases le_or_gt (y - 1) 0 with h' | h'
  · rw [max_eq_right h']
    positivity
  · rw [max_eq_left h'.le]
    nlinarith [sq_nonneg (d - 1)]

/-! ### Fair coins -/

/-- A fair coin. -/
def coinLaw : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure coinLaw := ⟨by
  rw [coinLaw, smul_apply, add_apply, measure_univ, measure_univ, smul_eq_mul,
    one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩

theorem integral_coinLaw (f : Bool → ℝ) : ∫ b, f b ∂coinLaw = (f true + f false) / 2 := by
  rw [coinLaw, integral_smul_measure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- Independent fair coins, one per block. -/
def coins : Measure (Fin B → Bool) := Measure.pi fun _ => coinLaw

instance : IsProbabilityMeasure (coins B) := by unfold coins; infer_instance

theorem integral_sgnB_coins (i : Fin B) : ∫ c, sgnB (c i) ∂coins B = 0 := by
  rw [coins, integral_comp_eval (μ := fun _ : Fin B => coinLaw) (i := i)
    (measurable_of_finite sgnB).aestronglyMeasurable, integral_coinLaw]
  norm_num [sgnB]

theorem integral_sgnB_mul_coins {i j : Fin B} (hij : i ≠ j) :
    ∫ c, sgnB (c i) * sgnB (c j) ∂coins B = 0 := by
  have h := (iIndepFun_pi (μ := fun _ : Fin B => coinLaw) (X := fun _ => sgnB)
    fun _ => (measurable_of_finite _).aemeasurable).indepFun hij
  have e : ∫ c, sgnB (c i) * sgnB (c j) ∂coins B =
      (∫ c, sgnB (c i) ∂coins B) * ∫ c, sgnB (c j) ∂coins B :=
    h.integral_fun_mul_eq_mul_integral (measurable_of_finite _).aestronglyMeasurable
      (measurable_of_finite _).aestronglyMeasurable
  rw [e, integral_sgnB_coins, zero_mul]

/-- A Rademacher sum: `E (Σ sgn(c i) e_i)^2 = Σ e_i^2`. -/
theorem integral_rademacher_sq (e : Fin B → ℝ) :
    ∫ c, (∑ i, sgnB (c i) * e i) ^ 2 ∂coins B = ∑ i, e i ^ 2 := by
  have hexp : ∀ c : Fin B → Bool, (∑ i, sgnB (c i) * e i) ^ 2 =
      ∑ i, ∑ j, e i * e j * (sgnB (c i) * sgnB (c j)) := by
    intro c
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ => Integrable.of_finite]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => Integrable.of_finite]
  simp_rw [integral_const_mul]
  rw [Finset.sum_eq_single i (fun j _ hji => by rw [integral_sgnB_mul_coins B (Ne.symm hji), mul_zero])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp_rw [sgnB_mul_self]
  simp [sq]

/-! ### Moments of the pair differences -/

section Noise

variable {N : NoiseSeq}

theorem integrable_pairD_pow (hN : N ∈ noiseN3) (b : Bool) (i k : ℕ) :
    Integrable (fun z => pairD b i z ^ k) (noiseOf N) := by
  cases b
  · exact integrable_noiseOf_pair_pow hN (show 4 * i + 2 ≠ 4 * i + 3 by omega) k
  · exact integrable_noiseOf_pair_pow hN (show 4 * i ≠ 4 * i + 1 by omega) k

theorem integral_pairD_sq_le (hN : N ∈ noiseN3) (b : Bool) (i : ℕ) :
    ∫ z, pairD b i z ^ 2 ∂noiseOf N ≤ 2 := by
  cases b
  · exact integral_noiseOf_pair_sq_le hN (show 4 * i + 2 ≠ 4 * i + 3 by omega)
  · exact integral_noiseOf_pair_sq_le hN (show 4 * i ≠ 4 * i + 1 by omega)

theorem integral_pairD_pow_four_le (hN : N ∈ noiseN3) (b : Bool) (i : ℕ) :
    ∫ z, pairD b i z ^ 4 ∂noiseOf N ≤ D4 := by
  cases b
  · exact integral_noiseOf_pair_pow_four_le hN (show 4 * i + 2 ≠ 4 * i + 3 by omega)
  · exact integral_noiseOf_pair_pow_four_le hN (show 4 * i ≠ 4 * i + 1 by omega)

theorem memLp_pairD_sq (hN : N ∈ noiseN3) (b : Bool) (i : ℕ) :
    MemLp (fun z => pairD b i z ^ 2) 2 (noiseOf N) :=
  (memLp_two_iff_integrable_sq ((measurable_pairD b i).pow_const 2).aestronglyMeasurable).2
    ((integrable_pairD_pow hN b i 4).congr (ae_of_all _ fun z => by ring))

/-- Extension by zero of a function on a finite set of rounds. -/
def extS (S : Finset ℕ) (w : S → ℝ) : ℕ → ℝ := fun t => if h : t ∈ S then w ⟨t, h⟩ else 0

theorem measurable_extS (S : Finset ℕ) : Measurable (extS S) := by
  refine measurable_pi_iff.2 fun t => ?_
  by_cases h : t ∈ S
  · simp only [extS, h, ↓reduceDIte]
    exact measurable_pi_apply _
  · simp only [extS, h, ↓reduceDIte]
    exact measurable_const

theorem extS_restrict (S : Finset ℕ) (z : ℕ → ℝ) {t : ℕ} (ht : t ∈ S) :
    extS S (fun u : S => z u) t = z t := by
  simp only [extS, ht, ↓reduceDIte]

theorem pairD_extS (b : Bool) (i : ℕ) (z : ℕ → ℝ) :
    pairD b i (extS (Finset.Ico (4 * i) (4 * i + 4)) fun u => z u) = pairD b i z := by
  cases b
  · simp only [pairD]
    rw [extS_restrict _ _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩ : 4 * i + 2 ∈ Finset.Ico (4 * i) (4 * i + 4)),
      extS_restrict _ _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩ : 4 * i + 3 ∈ Finset.Ico (4 * i) (4 * i + 4))]
  · simp only [pairD]
    rw [extS_restrict _ _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩ : 4 * i ∈ Finset.Ico (4 * i) (4 * i + 4)),
      extS_restrict _ _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩ : 4 * i + 1 ∈ Finset.Ico (4 * i) (4 * i + 4))]

/-- Functions of the pair differences of two different blocks are independent. -/
theorem indepFun_pairD (N : NoiseSeq) {i j : ℕ} (hij : i ≠ j) (b b' : Bool) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    IndepFun (fun z => f (pairD b i z)) (fun z => g (pairD b' j z)) (noiseOf N) := by
  have hST : Disjoint (Finset.Ico (4 * i) (4 * i + 4)) (Finset.Ico (4 * j) (4 * j + 4)) := by
    rw [Finset.disjoint_left]
    intro t htS htT
    rw [Finset.mem_Ico] at htS htT
    omega
  have h := (iIndepFun_noiseOf N (Y := fun _ x => x) fun _ => measurable_id).indepFun_finset _ _ hST
    fun t => measurable_pi_apply t
  have h2 := h.comp (hf.comp ((measurable_pairD b i).comp (measurable_extS _)))
    (hg.comp ((measurable_pairD b' j).comp (measurable_extS _)))
  convert h2 using 1
  · funext z
    simp only [Function.comp_apply]
    rw [pairD_extS]
  · funext z
    simp only [Function.comp_apply]
    rw [pairD_extS]

end Noise

/-! ### The sums for a fixed choice of pairs -/

section Sums

variable {N : NoiseSeq}

theorem memLp_sqSum (hN : N ∈ noiseN3) (κ : Fin B → Bool) : MemLp (sqSum B κ) 2 (noiseOf N) := by
  unfold sqSum
  exact memLp_finsetSum _ fun i _ => memLp_pairD_sq hN _ _

theorem integrable_sqSum (hN : N ∈ noiseN3) (κ : Fin B → Bool) : Integrable (sqSum B κ) (noiseOf N) :=
  (memLp_sqSum B hN κ).integrable one_le_two

theorem integral_sqSum_le (hN : N ∈ noiseN3) (κ : Fin B → Bool) :
    ∫ z, sqSum B κ z ∂noiseOf N ≤ 2 * B := by
  unfold sqSum
  rw [integral_finsetSum _ fun i _ => integrable_pairD_pow hN _ _ 2]
  calc ∑ i : Fin B, ∫ z, pairD (κ i) i z ^ 2 ∂noiseOf N ≤ ∑ _i : Fin B, (2 : ℝ) :=
        Finset.sum_le_sum fun i _ => integral_pairD_sq_le hN _ _
    _ = 2 * B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- The variance of a sum of `B` independent squared pair differences is at most `B D4`. -/
theorem integral_sqSum_sub_sq_le (hN : N ∈ noiseN3) (κ : Fin B → Bool) :
    ∫ z, (sqSum B κ z - ∫ z', sqSum B κ z' ∂noiseOf N) ^ 2 ∂noiseOf N ≤ B * D4 := by
  set Y : Fin B → (ℕ → ℝ) → ℝ := fun i z => pairD (κ i) i z ^ 2 with hYdef
  have hY : sqSum B κ = ∑ i, Y i := by
    funext z
    simp only [sqSum, Y, Finset.sum_apply]
  have hYm : ∀ i, Measurable (Y i) := fun i => (measurable_pairD _ _).pow_const 2
  have hY2 : ∀ i, MemLp (Y i) 2 (noiseOf N) := fun i => memLp_pairD_sq hN _ _
  have hvar : variance (sqSum B κ) (noiseOf N) = ∑ i, variance (Y i) (noiseOf N) := by
    rw [hY]
    exact IndepFun.variance_sum (fun i _ => hY2 i) fun i _ j _ hij =>
      indepFun_pairD (f := fun x => x ^ 2) (g := fun x => x ^ 2) N (Fin.val_injective.ne hij) _ _
        (by fun_prop) (by fun_prop)
  have hle : ∀ i, variance (Y i) (noiseOf N) ≤ D4 := fun i => by
    refine (variance_le_expectation_sq (hYm i).aestronglyMeasurable).trans ?_
    calc ∫ z, (Y i ^ 2) z ∂noiseOf N = ∫ z, pairD (κ i) i z ^ 4 ∂noiseOf N := by
          congr 1
          funext z
          simp only [Pi.pow_apply, Y]
          ring
      _ ≤ D4 := integral_pairD_pow_four_le hN _ _
  have hmeas : AEMeasurable (sqSum B κ) (noiseOf N) := (measurable_sqSum B κ).aemeasurable
  rw [← variance_eq_integral hmeas, hvar]
  calc ∑ i, variance (Y i) (noiseOf N) ≤ ∑ _i : Fin B, D4 := Finset.sum_le_sum fun i _ => hle i
    _ = B * D4 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Square integrability of a linear combination of two square integrable functions. -/
theorem integrable_lin_sq {f g : (ℕ → ℝ) → ℝ} (hf : MemLp f 2 (noiseOf N)) (hg : MemLp g 2 (noiseOf N))
    (a b d : ℝ) : Integrable (fun z => (a * f z + b * g z + d) ^ 2) (noiseOf N) :=
  (((hf.const_mul a).add (hg.const_mul b)).add (memLp_const d)).integrable_sq

theorem integrable_posSq_sqSum (hN : N ∈ noiseN3) (κ : Fin B → Bool) :
    Integrable (fun z => max (sqSum B κ z / (4 * B) - 1) 0 ^ 2) (noiseOf N) := by
  refine (integrable_lin_sq (memLp_sqSum B hN κ) (memLp_sqSum B hN κ) ((4 * (B : ℝ))⁻¹) 0 (-1)).mono'
    (((((measurable_sqSum B κ).div_const _).sub_const 1).max measurable_const).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have e : (4 * (B : ℝ))⁻¹ * sqSum B κ z + 0 * sqSum B κ z + -1 = sqSum B κ z / (4 * B) - 1 := by ring
  rw [e]
  rcases le_or_gt (sqSum B κ z / (4 * B) - 1) 0 with h | h
  · rw [max_eq_right h, zero_pow two_ne_zero]
    positivity
  · rw [max_eq_left h.le]

theorem integrable_pos_sqSum (hN : N ∈ noiseN3) (κ : Fin B → Bool) :
    Integrable (fun z => max (sqSum B κ z / (4 * B) - 1) 0) (noiseOf N) := by
  have hg : Integrable (fun z => sqSum B κ z / (4 * B) + 1) (noiseOf N) :=
    ((integrable_sqSum B hN κ).div_const _).add (integrable_const 1)
  refine hg.mono' ((((measurable_sqSum B κ).div_const _).sub_const 1).max measurable_const).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  have h0 : 0 ≤ sqSum B κ z / (4 * B) := div_nonneg (sqSum_nonneg B κ z) (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith) (by linarith)

/-- `E ((S/(4B) - 1)₊)^2 ≤ D4/(16 B)` for a sum `S` of `B` independent squared pair differences. -/
theorem integral_posSq_sqSum_le (hB : 0 < B) (hN : N ∈ noiseN3) (κ : Fin B → Bool) :
    ∫ z, max (sqSum B κ z / (4 * B) - 1) 0 ^ 2 ∂noiseOf N ≤ D4 / (16 * B) := by
  have hB' : (0 : ℝ) < B := Nat.cast_pos.2 hB
  have hvar := integral_sqSum_sub_sq_le B hN κ
  have hm := integral_sqSum_le B hN κ
  set m := ∫ z, sqSum B κ z ∂noiseOf N
  have hpt : ∀ z, max (sqSum B κ z / (4 * B) - 1) 0 ^ 2 ≤ (sqSum B κ z - m) ^ 2 / (16 * B ^ 2) := by
    intro z
    have h1 : sqSum B κ z / (4 * B) ≤ (sqSum B κ z - m) / (4 * B) + 1 / 2 := by
      have : m / (4 * B) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have e : sqSum B κ z / (4 * B) = (sqSum B κ z - m) / (4 * B) + m / (4 * B) := by ring
      linarith
    calc _ ≤ ((sqSum B κ z - m) / (4 * B)) ^ 2 := max_sub_one_sq_le h1
      _ = (sqSum B κ z - m) ^ 2 / (16 * B ^ 2) := by ring
  have hint : Integrable (fun z => (sqSum B κ z - m) ^ 2 / (16 * B ^ 2)) (noiseOf N) :=
    (((memLp_sqSum B hN κ).sub (memLp_const m)).integrable_sq).div_const _
  calc ∫ z, max (sqSum B κ z / (4 * B) - 1) 0 ^ 2 ∂noiseOf N
      ≤ ∫ z, (sqSum B κ z - m) ^ 2 / (16 * B ^ 2) ∂noiseOf N :=
        integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _) hint (ae_of_all _ hpt)
    _ = (∫ z, (sqSum B κ z - m) ^ 2 ∂noiseOf N) / (16 * B ^ 2) := integral_div _ _
    _ ≤ B * D4 / (16 * B ^ 2) := by gcongr
    _ = D4 / (16 * B) := by field_simp

/-- `E (S/(4B) - 1)₊ ≤ D4/(32 B)`. -/
theorem integral_pos_sqSum_le (hB : 0 < B) (hN : N ∈ noiseN3) (κ : Fin B → Bool) :
    ∫ z, max (sqSum B κ z / (4 * B) - 1) 0 ∂noiseOf N ≤ D4 / (32 * B) := by
  have hB' : (0 : ℝ) < B := Nat.cast_pos.2 hB
  have hvar := integral_sqSum_sub_sq_le B hN κ
  have hm := integral_sqSum_le B hN κ
  set m := ∫ z, sqSum B κ z ∂noiseOf N
  have hpt : ∀ z, max (sqSum B κ z / (4 * B) - 1) 0 ≤ (sqSum B κ z - m) ^ 2 / (32 * B ^ 2) := by
    intro z
    have h1 : sqSum B κ z / (4 * B) ≤ (sqSum B κ z - m) / (4 * B) + 1 / 2 := by
      have : m / (4 * B) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have e : sqSum B κ z / (4 * B) = (sqSum B κ z - m) / (4 * B) + m / (4 * B) := by ring
      linarith
    calc _ ≤ ((sqSum B κ z - m) / (4 * B)) ^ 2 / 2 := max_sub_one_le h1
      _ = (sqSum B κ z - m) ^ 2 / (32 * B ^ 2) := by ring
  have hint : Integrable (fun z => (sqSum B κ z - m) ^ 2 / (32 * B ^ 2)) (noiseOf N) :=
    (((memLp_sqSum B hN κ).sub (memLp_const m)).integrable_sq).div_const _
  calc ∫ z, max (sqSum B κ z / (4 * B) - 1) 0 ∂noiseOf N
      ≤ ∫ z, (sqSum B κ z - m) ^ 2 / (32 * B ^ 2) ∂noiseOf N :=
        integral_mono_of_nonneg (ae_of_all _ fun z => le_max_right _ _) hint (ae_of_all _ hpt)
    _ = (∫ z, (sqSum B κ z - m) ^ 2 ∂noiseOf N) / (32 * B ^ 2) := integral_div _ _
    _ ≤ B * D4 / (32 * B ^ 2) := by gcongr
    _ = D4 / (32 * B) := by field_simp

theorem blkE_sq_le (i : ℕ) (z : ℕ → ℝ) : blkE i z ^ 2 ≤ pairD true i z ^ 4 + pairD false i z ^ 4 := by
  unfold blkE
  nlinarith [mul_nonneg (sq_nonneg (pairD true i z)) (sq_nonneg (pairD false i z))]

theorem integrable_blkE_sq (hN : N ∈ noiseN3) (i : ℕ) : Integrable (fun z => blkE i z ^ 2) (noiseOf N) := by
  have hg : Integrable (fun z => pairD true i z ^ 4 + pairD false i z ^ 4) (noiseOf N) :=
    (integrable_pairD_pow hN true i 4).add (integrable_pairD_pow hN false i 4)
  refine hg.mono' ?_ (ae_of_all _ fun z => ?_)
  · exact ((((measurable_pairD true i).pow_const 2).sub ((measurable_pairD false i).pow_const 2)).pow_const
      2).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact blkE_sq_le i z

theorem integral_blkE_sq_le (hN : N ∈ noiseN3) (i : ℕ) : ∫ z, blkE i z ^ 2 ∂noiseOf N ≤ 2 * D4 := by
  have h4t := integrable_pairD_pow hN true i 4
  have h4f := integrable_pairD_pow hN false i 4
  calc ∫ z, blkE i z ^ 2 ∂noiseOf N ≤ ∫ z, (pairD true i z ^ 4 + pairD false i z ^ 4) ∂noiseOf N :=
        integral_mono (integrable_blkE_sq hN i) (h4t.add h4f) fun z => blkE_sq_le i z
    _ = ∫ z, pairD true i z ^ 4 ∂noiseOf N + ∫ z, pairD false i z ^ 4 ∂noiseOf N := integral_add h4t h4f
    _ ≤ D4 + D4 := add_le_add (integral_pairD_pow_four_le hN _ _) (integral_pairD_pow_four_le hN _ _)
    _ = 2 * D4 := by ring

end Sums

/-! ### The statistic under coins and noise -/

section Joint

variable {N : NoiseSeq}

/-- The law of the coins and the noise of a step. -/
abbrev cnLaw (N : NoiseSeq) : Measure ((Fin B → Bool) × (ℕ → ℝ)) := (coins B).prod (noiseOf N)

theorem measurable_cn {g : (Fin B → Bool) → (ℕ → ℝ) → ℝ} (hm : ∀ c, Measurable (g c)) :
    Measurable fun p : (Fin B → Bool) × (ℕ → ℝ) => g p.1 p.2 :=
  measurable_from_prod_countable_right (f := fun p => g p.1 p.2) hm

theorem integrable_cnLaw {g : (Fin B → Bool) → (ℕ → ℝ) → ℝ} (hm : ∀ c, Measurable (g c))
    (hi : ∀ c, Integrable (g c) (noiseOf N)) :
    Integrable (fun p : (Fin B → Bool) × (ℕ → ℝ) => g p.1 p.2) (cnLaw B N) :=
  (integrable_prod_iff (measurable_cn B hm).aestronglyMeasurable).2 ⟨ae_of_all _ hi, Integrable.of_finite⟩

theorem measurable_statX_cn : Measurable fun p : (Fin B → Bool) × (ℕ → ℝ) => statX B p.1 p.2 :=
  measurable_cn B (measurable_statX B)

theorem integrable_aSq (hN : N ∈ noiseN3) (c : Fin B → Bool) :
    Integrable (fun z => ((sqSum B c z - sqSum B (fun i => !c i) z) / (4 * B)) ^ 2) (noiseOf N) :=
  (integrable_lin_sq (memLp_sqSum B hN c) (memLp_sqSum B hN fun i => !c i) ((4 * (B : ℝ))⁻¹) (-(4 * (B : ℝ))⁻¹) 0).congr
    (ae_of_all _ fun z => by ring)

theorem integrable_statX (hB : 0 < B) (hN : N ∈ noiseN3) (c : Fin B → Bool) :
    Integrable (statX B c) (noiseOf N) := by
  have hg : Integrable (fun z => sqSum B c z / (4 * B) + 1) (noiseOf N) :=
    ((integrable_sqSum B hN c).div_const _).add (integrable_const 1)
  refine hg.mono' (measurable_statX B c).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (statX_nonneg B c z)]
  exact statX_le B hB c z

theorem integrable_statX_sub_one_sq (hB : 0 < B) (hN : N ∈ noiseN3) (c : Fin B → Bool) :
    Integrable (fun z => (statX B c z - 1) ^ 2) (noiseOf N) := by
  have hg : Integrable (fun z => ((sqSum B c z - sqSum B (fun i => !c i) z) / (4 * B)) ^ 2 +
      max (sqSum B c z / (4 * B) - 1) 0 ^ 2) (noiseOf N) :=
    (integrable_aSq B hN c).add (integrable_posSq_sqSum B hN c)
  refine hg.mono' (((measurable_statX B c).sub_const 1).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact statX_sub_one_sq_le B hB c z

theorem integrable_statX_cn (hB : 0 < B) (hN : N ∈ noiseN3) :
    Integrable (fun p : (Fin B → Bool) × (ℕ → ℝ) => statX B p.1 p.2) (cnLaw B N) :=
  integrable_cnLaw B (measurable_statX B) (integrable_statX B hB hN)

theorem integrable_statX_sub_one_sq_cn (hB : 0 < B) (hN : N ∈ noiseN3) :
    Integrable (fun p : (Fin B → Bool) × (ℕ → ℝ) => (statX B p.1 p.2 - 1) ^ 2) (cnLaw B N) :=
  integrable_cnLaw B (g := fun c z => (statX B c z - 1) ^ 2)
    (fun c => ((measurable_statX B c).sub_const 1).pow_const 2) (integrable_statX_sub_one_sq B hB hN)

theorem integral_aSq_le (hB : 0 < B) (hN : N ∈ noiseN3) :
    ∫ p : (Fin B → Bool) × (ℕ → ℝ), ((sqSum B p.1 p.2 - sqSum B (fun i => !p.1 i) p.2) / (4 * B)) ^ 2
      ∂cnLaw B N ≤ D4 / (8 * B) := by
  have hB' : (0 : ℝ) < B := Nat.cast_pos.2 hB
  have hint := integrable_cnLaw B (N := N) (g := fun c z => ((sqSum B c z - sqSum B (fun i => !c i) z) / (4 * B)) ^ 2)
    (fun c => (((measurable_sqSum B c).sub (measurable_sqSum B _)).div_const _).pow_const 2) (integrable_aSq B hN)
  rw [integral_prod_symm _ hint]
  dsimp only
  have hin : ∀ z, ∫ c, ((sqSum B c z - sqSum B (fun i => !c i) z) / (4 * B)) ^ 2 ∂coins B =
      (∑ i : Fin B, blkE i z ^ 2) / (16 * B ^ 2) := by
    intro z
    have e : ∀ c : Fin B → Bool, ((sqSum B c z - sqSum B (fun i => !c i) z) / (4 * B)) ^ 2 =
        (∑ i, sgnB (c i) * blkE i z) ^ 2 / (16 * B ^ 2) := by
      intro c
      rw [sqSum_sub B c z]
      ring
    simp_rw [e]
    rw [integral_div, integral_rademacher_sq]
  simp_rw [hin]
  rw [integral_div, integral_finsetSum _ fun (i : Fin B) _ => integrable_blkE_sq hN i]
  have hsum : ∑ i : Fin B, ∫ z, blkE i z ^ 2 ∂noiseOf N ≤ B * (2 * D4) := by
    calc _ ≤ ∑ _i : Fin B, 2 * D4 := Finset.sum_le_sum fun i _ => integral_blkE_sq_le hN i
      _ = B * (2 * D4) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ 8 * B)]

theorem integral_posSq_le (hB : 0 < B) (hN : N ∈ noiseN3) :
    ∫ p : (Fin B → Bool) × (ℕ → ℝ), max (sqSum B p.1 p.2 / (4 * B) - 1) 0 ^ 2 ∂cnLaw B N ≤ D4 / (16 * B) := by
  have hint := integrable_cnLaw B (N := N) (g := fun c z => max (sqSum B c z / (4 * B) - 1) 0 ^ 2)
    (fun c => ((((measurable_sqSum B c).div_const _).sub_const 1).max measurable_const).pow_const 2)
    (integrable_posSq_sqSum B hN)
  rw [integral_prod _ hint]
  dsimp only
  calc ∫ c, ∫ z, max (sqSum B c z / (4 * B) - 1) 0 ^ 2 ∂noiseOf N ∂coins B ≤ ∫ _c, D4 / (16 * B) ∂coins B :=
        integral_mono Integrable.of_finite (integrable_const _) fun c => integral_posSq_sqSum_le B hB hN c
    _ = D4 / (16 * B) := by simp

/-- **The second moment.** `E (X - 1)^2 ≤ 3 D4/(16 B)`. -/
theorem integral_statX_sub_one_sq_le (hB : 0 < B) (hN : N ∈ noiseN3) :
    ∫ p : (Fin B → Bool) × (ℕ → ℝ), (statX B p.1 p.2 - 1) ^ 2 ∂cnLaw B N ≤ 3 * D4 / (16 * B) := by
  have hB' : (0 : ℝ) < B := Nat.cast_pos.2 hB
  have hA := integrable_cnLaw B (N := N) (g := fun c z => ((sqSum B c z - sqSum B (fun i => !c i) z) / (4 * B)) ^ 2)
    (fun c => (((measurable_sqSum B c).sub (measurable_sqSum B _)).div_const _).pow_const 2) (integrable_aSq B hN)
  have hP := integrable_cnLaw B (N := N) (g := fun c z => max (sqSum B c z / (4 * B) - 1) 0 ^ 2)
    (fun c => ((((measurable_sqSum B c).div_const _).sub_const 1).max measurable_const).pow_const 2)
    (integrable_posSq_sqSum B hN)
  calc ∫ p : (Fin B → Bool) × (ℕ → ℝ), (statX B p.1 p.2 - 1) ^ 2 ∂cnLaw B N
      ≤ ∫ p : (Fin B → Bool) × (ℕ → ℝ), (((sqSum B p.1 p.2 - sqSum B (fun i => !p.1 i) p.2) / (4 * B)) ^ 2 +
          max (sqSum B p.1 p.2 / (4 * B) - 1) 0 ^ 2) ∂cnLaw B N :=
        integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _) (hA.add hP)
          (ae_of_all _ fun p => statX_sub_one_sq_le B hB p.1 p.2)
    _ = ∫ p : (Fin B → Bool) × (ℕ → ℝ), ((sqSum B p.1 p.2 - sqSum B (fun i => !p.1 i) p.2) / (4 * B)) ^ 2
          ∂cnLaw B N + ∫ p : (Fin B → Bool) × (ℕ → ℝ), max (sqSum B p.1 p.2 / (4 * B) - 1) 0 ^ 2 ∂cnLaw B N :=
        integral_add hA hP
    _ ≤ D4 / (8 * B) + D4 / (16 * B) := add_le_add (integral_aSq_le B hB hN) (integral_posSq_le B hB hN)
    _ = 3 * D4 / (16 * B) := by field_simp; ring

theorem integral_a_cn (hN : N ∈ noiseN3) :
    ∫ p : (Fin B → Bool) × (ℕ → ℝ), (sqSum B p.1 p.2 - sqSum B (fun i => !p.1 i) p.2) / (4 * B) ∂cnLaw B N = 0 := by
  have hint := integrable_cnLaw B (N := N) (g := fun c z => (sqSum B c z - sqSum B (fun i => !c i) z) / (4 * B))
    (fun c => ((measurable_sqSum B c).sub (measurable_sqSum B _)).div_const _)
    (fun c => ((integrable_sqSum B hN c).sub (integrable_sqSum B hN _)).div_const _)
  rw [integral_prod_symm _ hint]
  dsimp only
  have hin : ∀ z, ∫ c, (sqSum B c z - sqSum B (fun i => !c i) z) / (4 * B) ∂coins B = 0 := by
    intro z
    simp_rw [sqSum_sub B _ z]
    rw [integral_div, integral_finsetSum _ fun i _ => Integrable.of_finite]
    simp_rw [integral_mul_const, integral_sgnB_coins B, zero_mul, Finset.sum_const_zero, zero_div]
  simp_rw [hin, integral_zero]

/-- **The mean.** `E X ≤ 1 + D4/(32 B)`. -/
theorem integral_statX_le (hB : 0 < B) (hN : N ∈ noiseN3) :
    ∫ p : (Fin B → Bool) × (ℕ → ℝ), statX B p.1 p.2 ∂cnLaw B N ≤ 1 + D4 / (32 * B) := by
  have ha := integrable_cnLaw B (N := N) (g := fun c z => (sqSum B c z - sqSum B (fun i => !c i) z) / (4 * B))
    (fun c => ((measurable_sqSum B c).sub (measurable_sqSum B _)).div_const _)
    (fun c => ((integrable_sqSum B hN c).sub (integrable_sqSum B hN _)).div_const _)
  have h1 : Integrable (fun p : (Fin B → Bool) × (ℕ → ℝ) =>
      1 + (sqSum B p.1 p.2 - sqSum B (fun i => !p.1 i) p.2) / (4 * B)) (cnLaw B N) :=
    (integrable_const 1).add ha
  have hc := integrable_cnLaw B (N := N) (g := fun c z => max (sqSum B (fun i => !c i) z / (4 * B) - 1) 0)
    (fun c => (((measurable_sqSum B _).div_const _).sub_const 1).max measurable_const)
    (fun c => integrable_pos_sqSum B hN _)
  have e : (fun p : (Fin B → Bool) × (ℕ → ℝ) => statX B p.1 p.2) = fun p =>
      1 + (sqSum B p.1 p.2 - sqSum B (fun i => !p.1 i) p.2) / (4 * B) +
        max (sqSum B (fun i => !p.1 i) p.2 / (4 * B) - 1) 0 :=
    funext fun p => statX_eq B hB p.1 p.2
  rw [e, integral_add h1 hc, integral_add (integrable_const 1) ha, integral_a_cn B hN]
  have hcl : ∫ p : (Fin B → Bool) × (ℕ → ℝ), max (sqSum B (fun i => !p.1 i) p.2 / (4 * B) - 1) 0 ∂cnLaw B N ≤
      D4 / (32 * B) := by
    rw [integral_prod _ hc]
    dsimp only
    calc ∫ c, ∫ z, max (sqSum B (fun i => !c i) z / (4 * B) - 1) 0 ∂noiseOf N ∂coins B
        ≤ ∫ _c, D4 / (32 * B) ∂coins B :=
          integral_mono Integrable.of_finite (integrable_const _) fun c => integral_pos_sqSum_le B hB hN _
      _ = D4 / (32 * B) := by simp
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, add_zero]
  linarith

end Joint

end

end BcoDim.Oct30.Stage.N3
