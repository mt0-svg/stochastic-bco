/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.ProductMeasure
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation

@[expose] public section

/-!
# Item 5 of Lemma 5.6 of the paper: invariant laws of random contractions

The existence of invariant laws for random contractions (the backward iteration of random contractions, Letac's principle,
Contemp. Math. 50, 1986; Diaconis and Freedman, "Iterated random functions", SIAM Review 41, 1999). For a measurable
`F : X → Ξ → X` that is a `ρ`-contraction in its first argument (`RContr`), `ρ < 1`, and a probability `ν` on `Ξ`:

* existence (`exists_invariant`): on `ℕ → Ξ` under `Measure.infinitePi ν`, the backward iterates
  `F(·, ω₀) ∘ ⋯ ∘ F(·, ω_{T-1})(0)` (`bwd`) converge almost surely (`blim`); their limit satisfies
  `blim ω = F(blim (ω ∘ succ), ω₀)` and its law is invariant, `(μ ⊗ ν).map F = μ`, with a second moment when
  `E ‖F(0, ξ)‖² < ∞`;
* uniqueness (`invariant_unique`): two invariant probability laws with a first moment agree, since a bounded
  `C`-Lipschitz test function `G` has `∫ G dμ = ∫ Q^k G dμ` with `Q^k G` bounded and `ρ^k C`-Lipschitz; the
  characteristic functions decide (`Measure.ext_of_charFunDual`).

The head and tail of a sequence are independent under `infinitePi` (`map_ncons`).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace BcoDim.Oct30.Stage

section Shift

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- `ncons ξ ω = (ξ, ω₀, ω₁, ...)`. -/
def ncons (ξ : Ξ) (ω : ℕ → Ξ) : ℕ → Ξ
  | 0 => ξ
  | k + 1 => ω k

/-- `ntail ω = (ω₁, ω₂, ...)`. -/
def ntail (ω : ℕ → Ξ) : ℕ → Ξ := fun k => ω (k + 1)

theorem measurable_ntail : Measurable (ntail (Ξ := Ξ)) :=
  Measurable.of_eval fun k => measurable_pi_apply (k + 1)

theorem measurable_ncons : Measurable (fun p : (ℕ → Ξ) × Ξ => ncons p.2 p.1) := by
  refine Measurable.of_eval fun k => ?_
  cases k with
  | zero => exact measurable_snd
  | succ k => exact (measurable_pi_apply k).comp measurable_fst

theorem prod_succ_split (s : Finset ℕ) (f : ℕ → ℝ≥0∞) :
    ∏ i ∈ s, f i = (∏ k ∈ s.preimage Nat.succ Nat.succ_injective.injOn, f (k + 1)) *
      (if 0 ∈ s then f 0 else 1) := by
  rw [← Finset.prod_filter_mul_prod_filter_not s (fun i => i ≠ 0)]
  congr 1
  · refine Finset.prod_nbij' (fun i => i - 1) (fun k => k + 1) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter] at ha
      simp only [Finset.mem_preimage, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero ha.2)]
      exact ha.1
    · intro k hk
      simp only [Finset.mem_preimage, Nat.succ_eq_add_one] at hk
      simp only [Finset.mem_filter]
      exact ⟨hk, Nat.succ_ne_zero k⟩
    · intro a ha
      simp only [Finset.mem_filter] at ha
      exact Nat.sub_add_cancel (Nat.pos_of_ne_zero ha.2)
    · intro k _
      simp
    · intro a ha
      simp only [Finset.mem_filter] at ha
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero ha.2)]
  · simp only [ne_eq, not_not]
    rw [Finset.filter_eq' s 0]
    split_ifs <;> simp

/-- The head and the tail of a sequence are independent under `infinitePi`. -/
theorem map_ncons (ν : Measure Ξ) [IsProbabilityMeasure ν] :
    ((Measure.infinitePi (fun _ : ℕ => ν)).prod ν).map (fun p => ncons p.2 p.1) =
      Measure.infinitePi (fun _ : ℕ => ν) := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply measurable_ncons (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have hpre : (fun p : (ℕ → Ξ) × Ξ => ncons p.2 p.1) ⁻¹' (Set.pi ↑s t) =
      Set.pi ↑(s.preimage Nat.succ Nat.succ_injective.injOn) (fun k => t (k + 1)) ×ˢ
        (if 0 ∈ s then t 0 else Set.univ) := by
    ext ⟨ω, ξ⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_preimage]
    constructor
    · intro h
      refine ⟨fun k hk => h (k + 1) hk, ?_⟩
      split_ifs with h0
      · exact h 0 h0
      · exact Set.mem_univ _
    · rintro ⟨h1, h2⟩ i hi
      cases i with
      | zero => simp only [hi, ite_true] at h2; exact h2
      | succ k => exact h1 k hi
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi (fun _ => ν) (fun i _ => ht _),
    prod_succ_split s (fun i => ν (t i))]
  congr 1
  split_ifs <;> simp

theorem integral_eval_infinitePi (ν : Measure Ξ) [IsProbabilityMeasure ν] (t : ℕ) {g : Ξ → ℝ} (hg : Measurable g) :
    ∫ ω, g (ω t) ∂Measure.infinitePi (fun _ : ℕ => ν) = ∫ ξ, g ξ ∂ν := by
  have := integral_map (μ := Measure.infinitePi (fun _ : ℕ => ν)) (measurable_pi_apply t).aemeasurable
    hg.aestronglyMeasurable
  rw [(measurePreserving_eval_infinitePi (fun _ : ℕ => ν) t).map_eq] at this
  exact this.symm

end Shift

section Contraction

variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [CompleteSpace X]
variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- `μ` is invariant for the random map `F` with noise law `ν`. -/
def Invariant (F : X → Ξ → X) (ν : Measure Ξ) (μ : Measure X) : Prop :=
  (μ.prod ν).map (fun p => F p.1 p.2) = μ

/-- A measurable random `ρ`-contraction, `0 < ρ < 1`. -/
structure RContr (F : X → Ξ → X) (ρ : ℝ) : Prop where
  meas : Measurable (fun p : X × Ξ => F p.1 p.2)
  ρ_pos : 0 < ρ
  ρ_lt : ρ < 1
  lip : ∀ ξ a b, ‖F a ξ - F b ξ‖ ≤ ρ * ‖a - b‖

omit [NormedAddCommGroup X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X] in
/-- Integrals under an invariant law. -/
theorem integral_invariant {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {F : X → Ξ → X}
    {ν : Measure Ξ} [SFinite ν] {μ : Measure X} [SFinite μ] (hF : Measurable (fun p : X × Ξ => F p.1 p.2))
    (hμ : Invariant F ν μ) {G : X → E'} (hG : AEStronglyMeasurable G μ)
    (hi : Integrable (fun p : X × Ξ => G (F p.1 p.2)) (μ.prod ν)) :
    ∫ a, G a ∂μ = ∫ a, ∫ ξ, G (F a ξ) ∂ν ∂μ := by
  conv_lhs => rw [← hμ]
  rw [integral_map hF.aemeasurable (by rw [hμ]; exact hG)]
  exact integral_prod _ hi

namespace RContr

variable {F : X → Ξ → X} {ρ : ℝ} (h : RContr F ρ)
include h

omit [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X] in
theorem continuous_left (ξ : Ξ) : Continuous fun a => F a ξ :=
  (LipschitzWith.of_dist_le_mul fun a b => by
    rw [dist_eq_norm, dist_eq_norm]
    exact (h.lip ξ a b).trans (le_of_eq (by rw [Real.coe_toNNReal _ h.ρ_pos.le])) :
    LipschitzWith ρ.toNNReal fun a => F a ξ).continuous

omit [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X] in
theorem measurable_right (a : X) : Measurable fun ξ => F a ξ :=
  h.meas.comp (measurable_const.prodMk measurable_id)

end RContr

/-- The backward iterates `F(·, ω₀) ∘ ⋯ ∘ F(·, ω_{T-1})(0)`. -/
def bwd (F : X → Ξ → X) : ℕ → (ℕ → Ξ) → X
  | 0, _ => 0
  | T + 1, ω => F (bwd F T (ntail ω)) (ω 0)

omit [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X] in
theorem measurable_bwd {F : X → Ξ → X} (hF : Measurable (fun p : X × Ξ => F p.1 p.2)) :
    ∀ T, Measurable (bwd F T)
  | 0 => measurable_const
  | T + 1 => hF.comp (((measurable_bwd hF T).comp measurable_ntail).prodMk (measurable_pi_apply 0))

/-- The sum `Σ_T ρ^T ‖F(0, ω_T)‖` that dominates the increments of the backward iterates. -/
noncomputable def bsum (F : X → Ξ → X) (ρ : ℝ) (ω : ℕ → Ξ) : ℝ≥0∞ :=
  ∑' T, ENNReal.ofReal (ρ ^ T * ‖F 0 (ω T)‖)

open Classical in
/-- The limit of the backward iterates where `bsum` is finite, `0` elsewhere. -/
noncomputable def blim (F : X → Ξ → X) (ρ : ℝ) (ω : ℕ → Ξ) : X :=
  limUnder atTop fun T => if bsum F ρ ω < ⊤ then bwd F T ω else 0

namespace RContr

variable {F : X → Ξ → X} {ρ : ℝ} (h : RContr F ρ)
include h

omit [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X] in
theorem norm_bwd_succ_sub : ∀ T ω, ‖bwd F (T + 1) ω - bwd F T ω‖ ≤ ρ ^ T * ‖F 0 (ω T)‖
  | 0, ω => by simp [bwd]
  | T + 1, ω => by
      have := norm_bwd_succ_sub T (ntail ω)
      calc ‖bwd F (T + 1 + 1) ω - bwd F (T + 1) ω‖
          = ‖F (bwd F (T + 1) (ntail ω)) (ω 0) - F (bwd F T (ntail ω)) (ω 0)‖ := rfl
        _ ≤ ρ * ‖bwd F (T + 1) (ntail ω) - bwd F T (ntail ω)‖ := h.lip _ _ _
        _ ≤ ρ * (ρ ^ T * ‖F 0 (ntail ω T)‖) := mul_le_mul_of_nonneg_left this h.ρ_pos.le
        _ = ρ ^ (T + 1) * ‖F 0 (ω (T + 1))‖ := by simp only [ntail]; ring

omit [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X] in
theorem norm_bwd_le : ∀ T ω, ‖bwd F T ω‖ ≤ ∑ t ∈ Finset.range T, ρ ^ t * ‖F 0 (ω t)‖
  | 0, ω => by simp [bwd]
  | T + 1, ω => by
      rw [Finset.sum_range_succ]
      have h1 := h.norm_bwd_succ_sub T ω
      have h2 := norm_bwd_le T ω
      calc ‖bwd F (T + 1) ω‖ = ‖bwd F T ω + (bwd F (T + 1) ω - bwd F T ω)‖ := by rw [add_sub_cancel]
        _ ≤ ‖bwd F T ω‖ + ‖bwd F (T + 1) ω - bwd F T ω‖ := norm_add_le _ _
        _ ≤ _ := add_le_add h2 h1

omit [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X] in
theorem sq_norm_bwd_le (T : ℕ) (ω : ℕ → Ξ) :
    ‖bwd F T ω‖ ^ 2 ≤ (1 - ρ)⁻¹ * ∑ t ∈ Finset.range T, ρ ^ t * ‖F 0 (ω t)‖ ^ 2 := by
  have hρ := h.ρ_pos
  have h1 := h.norm_bwd_le T ω
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T) (fun t => √(ρ ^ t))
    (fun t => √(ρ ^ t) * ‖F 0 (ω t)‖)
  have e1 : ∀ t, √(ρ ^ t) * (√(ρ ^ t) * ‖F 0 (ω t)‖) = ρ ^ t * ‖F 0 (ω t)‖ := fun t => by
    rw [← mul_assoc, Real.mul_self_sqrt (pow_nonneg hρ.le t)]
  have e2 : ∀ t, √(ρ ^ t) ^ 2 = ρ ^ t := fun t => Real.sq_sqrt (pow_nonneg hρ.le t)
  have e3 : ∀ t, (√(ρ ^ t) * ‖F 0 (ω t)‖) ^ 2 = ρ ^ t * ‖F 0 (ω t)‖ ^ 2 := fun t => by
    rw [mul_pow, e2]
  simp only [e1, e2, e3] at hcs
  have hg : ∑ t ∈ Finset.range T, ρ ^ t ≤ (1 - ρ)⁻¹ := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := T) hρ.le h.ρ_lt
    rwa [← Finset.range_eq_Ico, pow_zero, one_div] at this
  have hs0 : 0 ≤ ∑ t ∈ Finset.range T, ρ ^ t * ‖F 0 (ω t)‖ ^ 2 :=
    Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg hρ.le t) (sq_nonneg _)
  calc ‖bwd F T ω‖ ^ 2 ≤ (∑ t ∈ Finset.range T, ρ ^ t * ‖F 0 (ω t)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ t ∈ Finset.range T, ρ ^ t) * ∑ t ∈ Finset.range T, ρ ^ t * ‖F 0 (ω t)‖ ^ 2 := hcs
    _ ≤ _ := mul_le_mul_of_nonneg_right hg hs0

omit [SecondCountableTopology X] [CompleteSpace X] in
theorem measurable_bsum : Measurable (bsum F ρ) :=
  Measurable.tsum fun T => ENNReal.measurable_ofReal.comp
    (measurable_const.mul ((h.measurable_right 0).comp (measurable_pi_apply T)).norm)

omit [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X] in
theorem bsum_eq (ω : ℕ → Ξ) :
    bsum F ρ ω = ENNReal.ofReal ‖F 0 (ω 0)‖ + ENNReal.ofReal ρ * bsum F ρ (ntail ω) := by
  unfold bsum
  rw [tsum_eq_zero_add' CompleteLattice.summable, ← ENNReal.tsum_mul_left]
  congr 1
  · simp
  · refine tsum_congr fun T => ?_
    rw [← ENNReal.ofReal_mul h.ρ_pos.le, pow_succ]
    simp only [ntail]
    ring_nf

omit [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X] in
theorem bsum_ntail_lt {ω : ℕ → Ξ} (hω : bsum F ρ ω < ⊤) : bsum F ρ (ntail ω) < ⊤ := by
  rw [h.bsum_eq] at hω
  have : ENNReal.ofReal ρ * bsum F ρ (ntail ω) ≠ ⊤ := (lt_of_le_of_lt le_add_self hω).ne
  exact ENNReal.lt_top_of_mul_ne_top_right this (by simpa using h.ρ_pos)

omit [BorelSpace X] [SecondCountableTopology X] in
theorem tendsto_bwd {ω : ℕ → Ξ} (hω : bsum F ρ ω < ⊤) :
    Tendsto (fun T => bwd F T ω) atTop (𝓝 (blim F ρ ω)) := by
  have hc : CauchySeq fun T => bwd F T ω := by
    refine cauchySeq_of_edist_le_of_tsum_ne_top (fun T => ENNReal.ofReal (ρ ^ T * ‖F 0 (ω T)‖))
      (fun T => ?_) hω.ne
    rw [edist_dist, dist_comm, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (h.norm_bwd_succ_sub T ω)
  have e : (fun T => if bsum F ρ ω < ⊤ then bwd F T ω else 0) = fun T => bwd F T ω :=
    funext fun T => by simp only [hω, ite_true]
  unfold blim
  rw [e]
  exact hc.tendsto_limUnder

theorem measurable_blim : Measurable (blim F ρ) := by
  classical
  have hm : ∀ T, Measurable fun ω => if bsum F ρ ω < ⊤ then bwd F T ω else 0 := fun T =>
    Measurable.ite (measurableSet_lt h.measurable_bsum measurable_const) (measurable_bwd h.meas T)
      measurable_const
  refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun ω => ?_)
  by_cases hω : bsum F ρ ω < ⊤
  · have e : (fun T => if bsum F ρ ω < ⊤ then bwd F T ω else 0) = fun T => bwd F T ω :=
      funext fun T => by simp only [hω, ite_true]
    simp only [e]
    exact h.tendsto_bwd hω
  · have e : (fun T => if bsum F ρ ω < ⊤ then bwd F T ω else 0) = fun _ => 0 :=
      funext fun T => by simp only [hω, ite_false]
    have hb : blim F ρ ω = 0 := by
      unfold blim
      rw [e]
      exact tendsto_const_nhds.limUnder_eq
    simp only [e, hb]
    exact tendsto_const_nhds

theorem blim_fix {ω : ℕ → Ξ} (hω : bsum F ρ ω < ⊤) : blim F ρ ω = F (blim F ρ (ntail ω)) (ω 0) := by
  have h1 := h.tendsto_bwd hω
  have h2 : Tendsto (fun T => bwd F (T + 1) ω) atTop (𝓝 (blim F ρ ω)) := h1.comp (tendsto_add_atTop_nat 1)
  have h3 : Tendsto (fun T => bwd F (T + 1) ω) atTop (𝓝 (F (blim F ρ (ntail ω)) (ω 0))) :=
    ((h.continuous_left (ω 0)).tendsto _).comp (h.tendsto_bwd (h.bsum_ntail_lt hω))
  exact tendsto_nhds_unique h2 h3

variable (ν : Measure Ξ) [IsProbabilityMeasure ν]

omit [SecondCountableTopology X] [CompleteSpace X] in
theorem lintegral_bsum_ne_top (h1 : Integrable (fun ξ => ‖F 0 ξ‖) ν) :
    ∫⁻ ω, bsum F ρ ω ∂Measure.infinitePi (fun _ : ℕ => ν) ≠ ⊤ := by
  have hm : ∀ T, Measurable fun ω : ℕ → Ξ => ENNReal.ofReal (ρ ^ T * ‖F 0 (ω T)‖) := fun T =>
    ENNReal.measurable_ofReal.comp (measurable_const.mul ((h.measurable_right 0).comp (measurable_pi_apply T)).norm)
  unfold bsum
  rw [lintegral_tsum fun T => (hm T).aemeasurable]
  have hT : ∀ T, ∫⁻ ω, ENNReal.ofReal (ρ ^ T * ‖F 0 (ω T)‖) ∂Measure.infinitePi (fun _ : ℕ => ν) =
      ENNReal.ofReal ρ ^ T * ∫⁻ ξ, ENNReal.ofReal ‖F 0 ξ‖ ∂ν := by
    intro T
    rw [(measurePreserving_eval_infinitePi (fun _ : ℕ => ν) T).lintegral_comp
      (f := fun ξ => ENNReal.ofReal (ρ ^ T * ‖F 0 ξ‖))
      (ENNReal.measurable_ofReal.comp (measurable_const.mul (h.measurable_right 0).norm))]
    simp_rw [ENNReal.ofReal_mul (pow_nonneg h.ρ_pos.le T), ENNReal.ofReal_pow h.ρ_pos.le]
    rw [lintegral_const_mul _ (h.measurable_right 0).norm.ennreal_ofReal]
  simp_rw [hT]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 ?_) ?_
  · exact (tsub_pos_of_lt (by simpa using h.ρ_lt)).ne'
  · rw [← ofReal_integral_eq_lintegral_ofReal h1 (Eventually.of_forall fun _ => norm_nonneg _)]
    exact ENNReal.ofReal_ne_top

theorem ae_bsum_lt (h1 : Integrable (fun ξ => ‖F 0 ξ‖) ν) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => ν), bsum F ρ ω < ⊤ :=
  ae_lt_top h.measurable_bsum (h.lintegral_bsum_ne_top ν h1)

/-- The law of the limit of the backward iterates is invariant. -/
theorem invariant_blim (h1 : Integrable (fun ξ => ‖F 0 ξ‖) ν) :
    Invariant F ν ((Measure.infinitePi (fun _ : ℕ => ν)).map (blim F ρ)) := by
  set P := Measure.infinitePi (fun _ : ℕ => ν)
  have hgood := h.ae_bsum_lt ν h1
  rw [← map_ncons ν] at hgood
  have hgood' := ae_of_ae_map measurable_ncons.aemeasurable hgood
  have hfix : (fun p : (ℕ → Ξ) × Ξ => blim F ρ (ncons p.2 p.1)) =ᵐ[P.prod ν] fun p => F (blim F ρ p.1) p.2 :=
    hgood'.mono fun p hp => h.blim_fix hp
  unfold Invariant
  have hb := h.measurable_blim
  calc ((P.map (blim F ρ)).prod ν).map (fun p => F p.1 p.2)
      = ((P.map (blim F ρ)).prod (ν.map id)).map (fun p => F p.1 p.2) := by rw [Measure.map_id]
    _ = ((P.prod ν).map (Prod.map (blim F ρ) id)).map (fun p => F p.1 p.2) := by
        rw [Measure.map_prod_map _ _ hb measurable_id]
    _ = (P.prod ν).map (fun p => F (blim F ρ p.1) p.2) := by
        rw [Measure.map_map h.meas (hb.prodMap measurable_id)]
        rfl
    _ = (P.prod ν).map (fun p => blim F ρ (ncons p.2 p.1)) := Measure.map_congr hfix.symm
    _ = ((P.prod ν).map (fun p => ncons p.2 p.1)).map (blim F ρ) := by
        rw [Measure.map_map hb measurable_ncons]
        rfl
    _ = P.map (blim F ρ) := by rw [map_ncons ν]

/-- The law of the limit has a second moment. -/
theorem lintegral_sq_blim_le (h2 : Integrable (fun ξ => ‖F 0 ξ‖ ^ 2) ν) (h1 : Integrable (fun ξ => ‖F 0 ξ‖) ν) :
    ∫⁻ ω, ENNReal.ofReal (‖blim F ρ ω‖ ^ 2) ∂Measure.infinitePi (fun _ : ℕ => ν) ≤
      ENNReal.ofReal ((1 - ρ)⁻¹ * ((1 - ρ)⁻¹ * ∫ ξ, ‖F 0 ξ‖ ^ 2 ∂ν)) := by
  set P := Measure.infinitePi (fun _ : ℕ => ν)
  set C := ∫ ξ, ‖F 0 ξ‖ ^ 2 ∂ν
  have hC : 0 ≤ C := integral_nonneg fun _ => by positivity
  have hρ1 : 0 < 1 - ρ := by linarith [h.ρ_lt]
  have hmT : ∀ T, Measurable fun ω => ENNReal.ofReal (‖bwd F T ω‖ ^ 2) := fun T =>
    ENNReal.measurable_ofReal.comp ((measurable_bwd h.meas T).norm.pow_const 2)
  have hlim : ∀ᵐ ω ∂P, liminf (fun T => ENNReal.ofReal (‖bwd F T ω‖ ^ 2)) atTop =
      ENNReal.ofReal (‖blim F ρ ω‖ ^ 2) := by
    filter_upwards [h.ae_bsum_lt ν h1] with ω hω
    exact (((ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)).tendsto _).comp
      (h.tendsto_bwd hω)).liminf_eq
  have hT : ∀ T, ∫⁻ ω, ENNReal.ofReal (‖bwd F T ω‖ ^ 2) ∂P ≤
      ENNReal.ofReal ((1 - ρ)⁻¹ * ((1 - ρ)⁻¹ * C)) := by
    intro T
    have hi : ∀ t, Integrable (fun ω : ℕ → Ξ => ρ ^ t * ‖F 0 (ω t)‖ ^ 2) P := fun t =>
      ((measurePreserving_eval_infinitePi (fun _ : ℕ => ν) t).integrable_comp_of_integrable h2).const_mul _
    calc ∫⁻ ω, ENNReal.ofReal (‖bwd F T ω‖ ^ 2) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal ((1 - ρ)⁻¹ * ∑ t ∈ Finset.range T, ρ ^ t * ‖F 0 (ω t)‖ ^ 2) ∂P :=
          lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (h.sq_norm_bwd_le T ω)
      _ = ENNReal.ofReal (∫ ω, (1 - ρ)⁻¹ * ∑ t ∈ Finset.range T, ρ ^ t * ‖F 0 (ω t)‖ ^ 2 ∂P) := by
          rw [ofReal_integral_eq_lintegral_ofReal ((integrable_finsetSum _ fun t _ => hi t).const_mul _)
            (Eventually.of_forall fun ω => mul_nonneg (inv_nonneg.2 hρ1.le)
              (Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg h.ρ_pos.le t) (sq_nonneg _)))]
      _ ≤ ENNReal.ofReal ((1 - ρ)⁻¹ * ((1 - ρ)⁻¹ * C)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_const_mul, integral_finsetSum _ fun t _ => hi t]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hρ1.le)
          have e : ∀ t, ∫ ω, ρ ^ t * ‖F 0 (ω t)‖ ^ 2 ∂P = ρ ^ t * C := fun t => by
            rw [integral_const_mul, integral_eval_infinitePi ν t ((h.measurable_right 0).norm.pow_const 2)]
          simp_rw [e, ← Finset.sum_mul]
          have hg : ∑ t ∈ Finset.range T, ρ ^ t ≤ (1 - ρ)⁻¹ := by
            have := geom_sum_Ico_le_of_lt_one (m := 0) (n := T) h.ρ_pos.le h.ρ_lt
            rwa [← Finset.range_eq_Ico, pow_zero, one_div] at this
          exact mul_le_mul_of_nonneg_right hg hC
  calc ∫⁻ ω, ENNReal.ofReal (‖blim F ρ ω‖ ^ 2) ∂P
      = ∫⁻ ω, liminf (fun T => ENNReal.ofReal (‖bwd F T ω‖ ^ 2)) atTop ∂P :=
        lintegral_congr_ae (hlim.mono fun ω hω => hω.symm)
    _ ≤ liminf (fun T => ∫⁻ ω, ENNReal.ofReal (‖bwd F T ω‖ ^ 2) ∂P) atTop :=
        lintegral_liminf_le' fun T => (hmT T).aemeasurable
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hT)

/-- A random contraction with `E ‖F(0, ξ)‖² < ∞` has an invariant probability law with a second
moment. -/
theorem exists_invariant (h2 : Integrable (fun ξ => ‖F 0 ξ‖ ^ 2) ν) (h1 : Integrable (fun ξ => ‖F 0 ξ‖) ν) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ Invariant F ν μ ∧ Integrable (fun a => ‖a‖ ^ 2) μ := by
  set P := Measure.infinitePi (fun _ : ℕ => ν)
  have hb := h.measurable_blim
  refine ⟨P.map (blim F ρ), inferInstance, h.invariant_blim ν h1, ?_⟩
  refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [lintegral_map (by fun_prop) hb]
  have e : ∀ ω, ‖‖blim F ρ ω‖ ^ 2‖ₑ = ENNReal.ofReal (‖blim F ρ ω‖ ^ 2) := fun ω => by
    rw [Real.eNorm_eq_ofReal (by positivity)]
  simp_rw [e]
  exact lt_of_le_of_lt (h.lintegral_sq_blim_le ν h2 h1) ENNReal.ofReal_lt_top

end RContr

end Contraction

end BcoDim.Oct30.Stage
