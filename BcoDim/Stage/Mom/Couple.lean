/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.Mom.Spec

@[expose] public section

/-!
# The coupling of two chains at the exponent `r ≥ 1`

`coupleR : CoupleRSpec` is the moment-`r` form of `lintegral_cOut_le` of `BcoDim.Stage.N3.Couple`. Two chains of the
form of a stage, driven by the same inputs under independent steps of laws `μ k`, have their second-half means within
`Σ_{j<m} c_j/((1 - ρ) b)` in `r`-th mean, when one step brings the `r`-th mean gap of the new points to at most
`ρ ‖x - x'‖^r + c_k`.

The joint path carries the ghost sum `Q` of the `r`-th powers of the gaps of the second half. The invariant
`‖S - S'‖^r ≤ (k - b)^(r-1) Q` is kept by `coupleR_norm_add_pow_le`, which replaces the squared triangle inequality of
`N3.Couple` by the convexity of `t ↦ t^r`. The rest follows `N3.Couple` step by step.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage.Mom

open BcoDim BcoDim.Count BcoDim.Stage BcoDim.Stage.N3

noncomputable section

section Pathwise

/-- The weight identity of the convexity step, with the powers as atoms: `A = a^(s+1)`, `X = (c+1)^s`, `Y = c^s`,
`B = b^(s+1)`. -/
theorem coupleR_weight_eq (C A B X Y : ℝ) (hC : C ≠ 0) (hC1 : C + 1 ≠ 0) (hY : Y ≠ 0) :
    C / (C + 1) * (A * (X * (C + 1)) / (Y * C)) + 1 / (C + 1) * (X * (C + 1) * B) = X * (A / Y + B) := by
  field_simp

/-- The real form of the pathwise step: if `a^(s+1) ≤ c^s Q`, then `(a + b)^(s+1) ≤ (c+1)^s (Q + b^(s+1))`. -/
theorem coupleR_pow_add_le (s c : ℕ) {a b Q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hQ : 0 ≤ Q)
    (h : a ^ (s + 1) ≤ (c : ℝ) ^ s * Q) :
    (a + b) ^ (s + 1) ≤ ((c + 1 : ℕ) : ℝ) ^ s * (Q + b ^ (s + 1)) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have h1 : a ≤ Q := by simpa using h
    norm_num
    linarith
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [Nat.cast_zero, zero_pow hs.ne', zero_mul] at h
    have ha0 : a = 0 := (pow_eq_zero_iff (Nat.succ_ne_zero s)).1 (le_antisymm h (pow_nonneg ha _))
    subst ha0
    norm_num
    linarith
  · have hC : (0 : ℝ) < c := by exact_mod_cast hc
    have hC0 : (c : ℝ) ≠ 0 := hC.ne'
    have hC1 : (c : ℝ) + 1 ≠ 0 := by positivity
    have hx : a * ((c : ℝ) + 1) / c ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by positivity)
    have hy : ((c : ℝ) + 1) * b ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by positivity)
    have hw1 : (0 : ℝ) ≤ (c : ℝ) / ((c : ℝ) + 1) := by positivity
    have hw2 : (0 : ℝ) ≤ 1 / ((c : ℝ) + 1) := by positivity
    have hw : (c : ℝ) / ((c : ℝ) + 1) + 1 / ((c : ℝ) + 1) = 1 := by
      rw [← add_div, div_self hC1]
    have key := (convexOn_pow (𝕜 := ℝ) (s + 1)).2 hx hy hw1 hw2 hw
    have e : (c : ℝ) / ((c : ℝ) + 1) * (a * ((c : ℝ) + 1) / c) +
        1 / ((c : ℝ) + 1) * (((c : ℝ) + 1) * b) = a + b := by
      field_simp
    simp only [smul_eq_mul] at key
    rw [e] at key
    have hT : (c : ℝ) / ((c : ℝ) + 1) * (a * ((c : ℝ) + 1) / c) ^ (s + 1) +
        1 / ((c : ℝ) + 1) * (((c : ℝ) + 1) * b) ^ (s + 1) =
        ((c : ℝ) + 1) ^ s * (a ^ (s + 1) / (c : ℝ) ^ s + b ^ (s + 1)) := by
      have p1 : ((c : ℝ) + 1) ^ (s + 1) = ((c : ℝ) + 1) ^ s * ((c : ℝ) + 1) := pow_succ _ _
      have p2 : (c : ℝ) ^ (s + 1) = (c : ℝ) ^ s * c := pow_succ _ _
      have p3 : (a * ((c : ℝ) + 1) / c) ^ (s + 1) =
          a ^ (s + 1) * (((c : ℝ) + 1) ^ s * ((c : ℝ) + 1)) / ((c : ℝ) ^ s * c) := by
        rw [div_pow, mul_pow, p1, p2]
      have p4 : (((c : ℝ) + 1) * b) ^ (s + 1) = ((c : ℝ) + 1) ^ s * ((c : ℝ) + 1) * b ^ (s + 1) := by
        rw [mul_pow, p1]
      rw [p3, p4]
      exact coupleR_weight_eq _ _ _ _ _ hC0 hC1 (pow_ne_zero s hC0)
    have hQ' : a ^ (s + 1) / (c : ℝ) ^ s ≤ Q := by
      rw [div_le_iff₀ (pow_pos hC s), mul_comm]
      exact h
    push_cast
    calc (a + b) ^ (s + 1) ≤ _ := key
      _ = ((c : ℝ) + 1) ^ s * (a ^ (s + 1) / (c : ℝ) ^ s + b ^ (s + 1)) := hT
      _ ≤ ((c : ℝ) + 1) ^ s * (Q + b ^ (s + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The pathwise step at the exponent `r ≥ 1` in a normed space: if `‖Δ‖^r ≤ c^(r-1) Q`, then
`‖Δ + d‖^r ≤ (c+1)^(r-1) (Q + ‖d‖^r)`. -/
theorem coupleR_norm_add_pow_le {E : Type} [NormedAddCommGroup E] (r c : ℕ) (hr : 1 ≤ r) {Δ d : E} {Q : ℝ}
    (hQ : 0 ≤ Q) (hΔ : ‖Δ‖ ^ r ≤ (c : ℝ) ^ (r - 1) * Q) :
    ‖Δ + d‖ ^ r ≤ ((c + 1 : ℕ) : ℝ) ^ (r - 1) * (Q + ‖d‖ ^ r) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hΔ ⊢
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _).trans
    (coupleR_pow_add_le s c (norm_nonneg _) (norm_nonneg _) hQ hΔ)

/-- `(b⁻¹)^r b^(r-1) = b⁻¹` for `r ≥ 1` and `b > 0`. -/
theorem coupleR_inv_pow_mul {r : ℕ} (hr : 1 ≤ r) {b : ℝ} (hb : 0 < b) :
    b⁻¹ ^ r * b ^ (r - 1) = b⁻¹ := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have h1 : b⁻¹ ^ s * b ^ s = 1 := by rw [← mul_pow, inv_mul_cancel₀ hb.ne', one_pow]
  rw [Nat.add_sub_cancel]
  calc b⁻¹ ^ (s + 1) * b ^ s = b⁻¹ * (b⁻¹ ^ s * b ^ s) := by ring
    _ = b⁻¹ := by rw [h1, mul_one]

end Pathwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {Ξ : Type} [MeasurableSpace Ξ]

section Couple

variable (r b : ℕ) (X X' : StState E → Ξ → E)

/-- The joint step of two chains at the exponent `r`: the ghost sum adds the `r`-th power of the gap of the new
points while the count is at least `b`. -/
def coupleR_joint (q : JState E) (ξ : Ξ) : JState E :=
  (cStep b X q.1 ξ, cStep b X' q.2.1 ξ, q.2.2 + if b ≤ q.1.2.2.2 then ‖X q.1 ξ - X' q.2.1 ξ‖ ^ r else 0)

theorem coupleR_measurable_joint (hX : Measurable fun p : StState E × Ξ => X p.1 p.2)
    (hX' : Measurable fun p : StState E × Ξ => X' p.1 p.2) :
    Measurable fun p : JState E × Ξ => coupleR_joint r b X X' p.1 p.2 := by
  have h1 : Measurable fun p : JState E × Ξ => cStep b X p.1.1 p.2 :=
    (measurable_cStep b X hX).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h2 : Measurable fun p : JState E × Ξ => cStep b X' p.1.2.1 p.2 :=
    (measurable_cStep b X' hX').comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hk : Measurable fun p : JState E × Ξ => p.1.1.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))
  have hset : MeasurableSet {p : JState E × Ξ | b ≤ p.1.1.2.2.2} :=
    hk (MeasurableSet.of_discrete (s := {k : ℕ | b ≤ k}))
  have hd : Measurable fun p : JState E × Ξ => ‖X p.1.1 p.2 - X' p.1.2.1 p.2‖ ^ r :=
    ((hX.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
      (hX'.comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))).norm.pow_const r
  unfold coupleR_joint
  exact h1.prodMk (h2.prodMk ((measurable_snd.comp (measurable_snd.comp measurable_fst)).add
    (Measurable.ite hset hd measurable_const)))

/-- The pathwise invariant at the exponent `r`: the same centre and count, a nonnegative ghost sum `Q`, and
`‖S - S'‖^r ≤ (k - b)^(r-1) Q`. -/
def coupleR_inv (q : JState E) : Prop :=
  q.1.1 = q.2.1.1 ∧ q.1.2.2.2 = q.2.1.2.2.2 ∧ 0 ≤ q.2.2 ∧
    ‖q.1.2.2.1 - q.2.1.2.2.1‖ ^ r ≤ ((q.1.2.2.2 - b : ℕ) : ℝ) ^ (r - 1) * q.2.2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ] in
theorem coupleR_inv_step (hr : 1 ≤ r) (q : JState E) (ξ : Ξ) (hq : coupleR_inv r b q) :
    coupleR_inv r b (coupleR_joint r b X X' q ξ) := by
  obtain ⟨hc, hk, hQ, hΔ⟩ := hq
  refine ⟨hc, by simp only [coupleR_joint, cStep, hk], ?_, ?_⟩
  · show 0 ≤ q.2.2 + if b ≤ q.1.2.2.2 then ‖X q.1 ξ - X' q.2.1 ξ‖ ^ r else 0
    split_ifs
    · positivity
    · rw [add_zero]; exact hQ
  · show ‖(q.1.2.2.1 + if b ≤ q.1.2.2.2 then X q.1 ξ else 0) -
        (q.2.1.2.2.1 + if b ≤ q.2.1.2.2.2 then X' q.2.1 ξ else 0)‖ ^ r ≤
        ((q.1.2.2.2 + 1 - b : ℕ) : ℝ) ^ (r - 1) *
          (q.2.2 + if b ≤ q.1.2.2.2 then ‖X q.1 ξ - X' q.2.1 ξ‖ ^ r else 0)
    rw [← hk]
    by_cases hb : b ≤ q.1.2.2.2
    · simp only [hb, ↓reduceIte]
      have e1 : q.1.2.2.1 + X q.1 ξ - (q.2.1.2.2.1 + X' q.2.1 ξ) =
          (q.1.2.2.1 - q.2.1.2.2.1) + (X q.1 ξ - X' q.2.1 ξ) := by abel
      have e2 : q.1.2.2.2 + 1 - b = (q.1.2.2.2 - b) + 1 := by omega
      rw [e1, e2]
      exact coupleR_norm_add_pow_le r (q.1.2.2.2 - b) hr hQ hΔ
    · simp only [hb, ↓reduceIte, add_zero]
      have e2 : q.1.2.2.2 + 1 - b = 0 := by omega
      have e3 : q.1.2.2.2 - b = 0 := by omega
      rw [e3, Nat.cast_zero] at hΔ
      rw [e2, Nat.cast_zero]
      exact hΔ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ] in
theorem coupleR_pathMap_fst (m : ℕ) (q : JState E) (ω : Fin m → Ξ) :
    (pathMap (coupleR_joint r b X X') m q ω).1 = pathMap (cStep b X) m q.1 ω :=
  pathMap_semiconj (coupleR_joint r b X X') (cStep b X) Prod.fst (fun _ _ => rfl) m q ω

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ] in
theorem coupleR_pathMap_snd (m : ℕ) (q : JState E) (ω : Fin m → Ξ) :
    (pathMap (coupleR_joint r b X X') m q ω).2.1 = pathMap (cStep b X') m q.2.1 ω :=
  pathMap_semiconj (coupleR_joint r b X X') (cStep b X') (fun q => q.2.1) (fun _ _ => rfl) m q ω

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ] in
/-- The count of the joint path: `k` grows by one a step. -/
theorem coupleR_pathMap_count (m : ℕ) (q : JState E) (ω : Fin m → Ξ) :
    (pathMap (coupleR_joint r b X X') m q ω).1.2.2.2 = q.1.2.2.2 + m := by
  have := pathMap_semiconj (coupleR_joint r b X X') (fun k (_ : Ξ) => k + 1) (fun q : JState E => q.1.2.2.2)
    (fun _ _ => rfl) m q ω
  rw [this, pathMap_succ_count]

variable {X X'} (μ : ℕ → Measure Ξ) [hμ : ∀ k, IsProbabilityMeasure (μ k)] {ρ : ℝ} {c : ℕ → ℝ}

/-- `E ‖x_m - x'_m‖^r ≤ D_m` along the joint path from a state with `x = x'` and the same centre. -/
theorem coupleR_lintegral_dist_le (hr : 1 ≤ r) (hX : Measurable fun p : StState E × Ξ => X p.1 p.2)
    (hX' : Measurable fun p : StState E × Ξ => X' p.1 p.2) (hρ : 0 ≤ ρ) (hc : ∀ k, 0 ≤ c k)
    (hS : CStepHypR r X X' μ ρ c) (q : JState E) (hq : coupleR_inv r b q) (h0 : q.1.2.1 = q.2.1.2.1) :
    ∀ m : ℕ, ∫⁻ ω, ENNReal.ofReal (‖(pathMap (coupleR_joint r b X X') m q ω).1.2.1 -
      (pathMap (coupleR_joint r b X X') m q ω).2.1.2.1‖ ^ r) ∂(Measure.pi fun k : Fin m => μ k) ≤
      ENNReal.ofReal (dSeq ρ c m) := by
  have hr0 : r ≠ 0 := by omega
  have hD : Measurable fun q : JState E => ENNReal.ofReal (‖q.1.2.1 - q.2.1.2.1‖ ^ r) :=
    ENNReal.measurable_ofReal.comp (((measurable_fst.comp (measurable_snd.comp measurable_fst)).sub
      (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))).norm.pow_const r)
  intro m
  induction m with
  | zero =>
    simp only [pathMap, h0, sub_self, norm_zero, zero_pow hr0, ENNReal.ofReal_zero, lintegral_const, zero_mul]
    exact zero_le
  | succ m ih =>
    rw [lintegral_pathMap_succ_pi (coupleR_joint r b X X') (fun k : Fin (m + 1) => μ k)
      (coupleR_measurable_joint r b X X' hX hX') hD q]
    have hstep : ∀ ω : Fin m → Ξ,
        ∫⁻ ξ, ENNReal.ofReal (‖(coupleR_joint r b X X' (pathMap (coupleR_joint r b X X') m q ω) ξ).1.2.1 -
          (coupleR_joint r b X X' (pathMap (coupleR_joint r b X X') m q ω) ξ).2.1.2.1‖ ^ r) ∂μ m ≤
        ENNReal.ofReal ρ * ENNReal.ofReal (‖(pathMap (coupleR_joint r b X X') m q ω).1.2.1 -
          (pathMap (coupleR_joint r b X X') m q ω).2.1.2.1‖ ^ r) + ENNReal.ofReal (c m) := fun ω => by
      have hinv := pathMap_inv (coupleR_joint r b X X') (fun q ξ hq => coupleR_inv_step r b X X' hr q ξ hq) m q ω hq
      refine (hS m _ _ hinv.1).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_add (by positivity) (hc m), ENNReal.ofReal_mul hρ]
    refine (lintegral_mono hstep).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const,
      measure_univ, mul_one]
    calc ENNReal.ofReal ρ * ∫⁻ ω, ENNReal.ofReal (‖(pathMap (coupleR_joint r b X X') m q ω).1.2.1 -
            (pathMap (coupleR_joint r b X X') m q ω).2.1.2.1‖ ^ r) ∂(Measure.pi fun k : Fin m => μ k) +
          ENNReal.ofReal (c m)
        ≤ ENNReal.ofReal ρ * ENNReal.ofReal (dSeq ρ c m) + ENNReal.ofReal (c m) := by gcongr
      _ = ENNReal.ofReal (dSeq ρ c (m + 1)) := by
          rw [← ENNReal.ofReal_mul hρ, ← ENNReal.ofReal_add (mul_nonneg hρ (dSeq_nonneg hρ hc m)) (hc m)]
          rfl

/-- The ghost sum: `E Q_m ≤ Σ_{j<m} D_{j+1}` from `x = x'` and `Q = 0`. -/
theorem coupleR_lintegral_ghost_le (hr : 1 ≤ r) (hX : Measurable fun p : StState E × Ξ => X p.1 p.2)
    (hX' : Measurable fun p : StState E × Ξ => X' p.1 p.2) (hρ : 0 ≤ ρ) (hc : ∀ k, 0 ≤ c k)
    (hS : CStepHypR r X X' μ ρ c) (q : JState E) (hq : coupleR_inv r b q) (h0 : q.1.2.1 = q.2.1.2.1)
    (hQ : q.2.2 = 0) :
    ∀ m : ℕ, ∫⁻ ω, ENNReal.ofReal ((pathMap (coupleR_joint r b X X') m q ω).2.2)
        ∂(Measure.pi fun k : Fin m => μ k) ≤
      ENNReal.ofReal (∑ j ∈ Finset.range m, dSeq ρ c (j + 1)) := by
  have hG : Measurable fun q : JState E => ENNReal.ofReal q.2.2 :=
    ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_snd)
  have hD : Measurable fun q : JState E => ENNReal.ofReal (‖q.1.2.1 - q.2.1.2.1‖ ^ r) :=
    ENNReal.measurable_ofReal.comp (((measurable_fst.comp (measurable_snd.comp measurable_fst)).sub
      (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))).norm.pow_const r)
  have hpm := measurable_pathMap (coupleR_joint r b X X') (coupleR_measurable_joint r b X X' hX hX')
  intro m
  induction m with
  | zero =>
    simp only [pathMap, hQ, ENNReal.ofReal_zero, lintegral_const, zero_mul]
    exact zero_le
  | succ m ih =>
    rw [lintegral_pathMap_succ_pi (coupleR_joint r b X X') (fun k : Fin (m + 1) => μ k)
      (coupleR_measurable_joint r b X X' hX hX') hG q]
    have hD1 := coupleR_lintegral_dist_le r b μ hr hX hX' hρ hc hS q hq h0 (m + 1)
    rw [lintegral_pathMap_succ_pi (coupleR_joint r b X X') (fun k : Fin (m + 1) => μ k)
      (coupleR_measurable_joint r b X X' hX hX') hD q] at hD1
    have hQnn : ∀ ω : Fin m → Ξ, 0 ≤ (pathMap (coupleR_joint r b X X') m q ω).2.2 := fun ω =>
      (pathMap_inv (coupleR_joint r b X X') (fun q ξ hq => coupleR_inv_step r b X X' hr q ξ hq) m q ω hq).2.2.1
    have hpt : ∀ ω : Fin m → Ξ, ∀ ξ : Ξ,
        ENNReal.ofReal (coupleR_joint r b X X' (pathMap (coupleR_joint r b X X') m q ω) ξ).2.2 ≤
          ENNReal.ofReal (pathMap (coupleR_joint r b X X') m q ω).2.2 +
            ENNReal.ofReal (‖(coupleR_joint r b X X' (pathMap (coupleR_joint r b X X') m q ω) ξ).1.2.1 -
              (coupleR_joint r b X X' (pathMap (coupleR_joint r b X X') m q ω) ξ).2.1.2.1‖ ^ r) := fun ω ξ => by
      rw [← ENNReal.ofReal_add (hQnn ω) (pow_nonneg (norm_nonneg _) r)]
      refine ENNReal.ofReal_le_ofReal ?_
      show (pathMap (coupleR_joint r b X X') m q ω).2.2 +
        (if b ≤ (pathMap (coupleR_joint r b X X') m q ω).1.2.2.2 then _ else 0) ≤ _
      split_ifs
      · exact le_refl _
      · rw [add_zero]; exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) r)
    have hin : ∀ ω : Fin m → Ξ,
        ∫⁻ ξ, ENNReal.ofReal (coupleR_joint r b X X' (pathMap (coupleR_joint r b X X') m q ω) ξ).2.2 ∂μ m ≤
          ENNReal.ofReal (pathMap (coupleR_joint r b X X') m q ω).2.2 +
            ∫⁻ ξ, ENNReal.ofReal (‖(coupleR_joint r b X X' (pathMap (coupleR_joint r b X X') m q ω) ξ).1.2.1 -
              (coupleR_joint r b X X' (pathMap (coupleR_joint r b X X') m q ω) ξ).2.1.2.1‖ ^ r) ∂μ m := fun ω => by
      refine (lintegral_mono (hpt ω)).trans (le_of_eq ?_)
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    have hQm : Measurable fun ω : Fin m → Ξ => ENNReal.ofReal (pathMap (coupleR_joint r b X X') m q ω).2.2 :=
      hG.comp (hpm m |>.comp (measurable_const.prodMk measurable_id))
    refine (lintegral_mono hin).trans ?_
    rw [lintegral_add_left hQm, Finset.sum_range_succ,
      ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => dSeq_nonneg hρ hc (j + 1)) (dSeq_nonneg hρ hc (m + 1))]
    exact add_le_add ih hD1

/-- The second-half means of two coupled chains of `m ≤ 2b` steps from `(y, 0, 0, 0)`:
`E ‖S_m/b - S'_m/b‖^r ≤ Σ_{j<m} c_j/((1 - ρ) b)`. -/
theorem coupleR_lintegral_out_le (hr : 1 ≤ r) (hX : Measurable fun p : StState E × Ξ => X p.1 p.2)
    (hX' : Measurable fun p : StState E × Ξ => X' p.1 p.2) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hc : ∀ k, 0 ≤ c k)
    (hS : CStepHypR r X X' μ ρ c) (hb : 0 < b) (y : E) {m : ℕ} (hm : m ≤ 2 * b) :
    ∫⁻ ω, ENNReal.ofReal (‖(b : ℝ)⁻¹ • (pathMap (cStep b X) m (stageInit y) ω).2.2.1 -
        (b : ℝ)⁻¹ • (pathMap (cStep b X') m (stageInit y) ω).2.2.1‖ ^ r) ∂(Measure.pi fun k : Fin m => μ k) ≤
      ENNReal.ofReal ((∑ j ∈ Finset.range m, c j) / ((1 - ρ) * b)) := by
  set q0 : JState E := (stageInit y, stageInit y, 0)
  have hr0 : r ≠ 0 := by omega
  have hq0 : coupleR_inv r b q0 := by
    refine ⟨rfl, rfl, le_refl _, ?_⟩
    simp [q0, stageInit, hr0]
  have hbR : (0 : ℝ) < b := Nat.cast_pos.2 hb
  have hpt : ∀ ω : Fin m → Ξ,
      ENNReal.ofReal (‖(b : ℝ)⁻¹ • (pathMap (cStep b X) m (stageInit y) ω).2.2.1 -
        (b : ℝ)⁻¹ • (pathMap (cStep b X') m (stageInit y) ω).2.2.1‖ ^ r) ≤
      ENNReal.ofReal ((b : ℝ)⁻¹) * ENNReal.ofReal ((pathMap (coupleR_joint r b X X') m q0 ω).2.2) := by
    intro ω
    have hinv := pathMap_inv (coupleR_joint r b X X') (fun q ξ hq => coupleR_inv_step r b X X' hr q ξ hq) m q0 ω hq0
    have hcnt : (pathMap (coupleR_joint r b X X') m q0 ω).1.2.2.2 - b ≤ b := by
      rw [coupleR_pathMap_count]
      show 0 + m - b ≤ b
      omega
    have hΔ := hinv.2.2.2
    have hQ := hinv.2.2.1
    have hΔ' : ‖(pathMap (coupleR_joint r b X X') m q0 ω).1.2.2.1 -
        (pathMap (coupleR_joint r b X X') m q0 ω).2.1.2.2.1‖ ^ r ≤
        (b : ℝ) ^ (r - 1) * (pathMap (coupleR_joint r b X X') m q0 ω).2.2 :=
      hΔ.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hcnt) _) hQ)
    rw [← coupleR_pathMap_fst r b X X' m q0 ω, ← coupleR_pathMap_snd r b X X' m q0 ω,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hbR.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, abs_inv, abs_of_pos hbR]
    have hpow : (0 : ℝ) ≤ ((b : ℝ)⁻¹) ^ r := by positivity
    refine (mul_le_mul_of_nonneg_left hΔ' hpow).trans (le_of_eq ?_)
    rw [← mul_assoc, coupleR_inv_pow_mul hr hbR]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hG := coupleR_lintegral_ghost_le r b μ hr hX hX' hρ hc hS q0 hq0 rfl rfl m
  have hsum := dSeq_sum_le hρ hc m
  have h1ρ : 0 < 1 - ρ := by linarith
  have hA : ∑ j ∈ Finset.range m, dSeq ρ c (j + 1) ≤ (∑ j ∈ Finset.range m, c j) / (1 - ρ) := by
    rw [le_div_iff₀ h1ρ, mul_comm]; exact hsum
  calc ENNReal.ofReal ((b : ℝ)⁻¹) * ∫⁻ ω, ENNReal.ofReal (pathMap (coupleR_joint r b X X') m q0 ω).2.2
        ∂(Measure.pi fun k : Fin m => μ k)
      ≤ ENNReal.ofReal ((b : ℝ)⁻¹) * ENNReal.ofReal ((∑ j ∈ Finset.range m, c j) / (1 - ρ)) :=
        mul_le_mul_right (hG.trans (ENNReal.ofReal_le_ofReal hA)) _
    _ = ENNReal.ofReal ((∑ j ∈ Finset.range m, c j) / ((1 - ρ) * b)) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hbR.le)]
        congr 1
        field_simp

end Couple

/-- The coupling at the exponent `r ≥ 1`: the second-half means of two coupled chains of `m ≤ 2b` steps from
`(y, 0, 0, 0)` have `E ‖S_m/b - S'_m/b‖^r ≤ Σ_{j<m} c_j/((1 - ρ) b)`. -/
theorem coupleR : CoupleRSpec := by
  intro E _ _ _ _ _ Ξ _ r b X X' μ _ ρ c hr hX hX' hρ hρ1 hc hS hb y m hm
  exact coupleR_lintegral_out_le r b μ hr hX hX' hρ hρ1 hc hS hb y hm

end

end BcoDim.Stage.Mom
