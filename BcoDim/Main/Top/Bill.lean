/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Compose
public import BcoDim.Main.Top.Machine

@[expose] public section

/-!
# The bill of the run of the octave, phase by phase

The run's mean bill is at most the first link's, plus, phase by phase, the bill of the phase on the good set before
it and the plays of the rest of the run at excess at most `2` a play weighted by the probability of leaving that good
set (`topM_ecostN_le`): with `p₁`, `p₂`, `p₃` the failures of the first link, the origin and the run of the count,
`B_O`, `B_R`, `B_F` the bills of the origin, the run and the final stage on their good sets (in the frame's currency
`ofReal(φ - f(x°))`, which bounds the physical one), and `B_F'` the final stage's bill from every output of the run
in a reach set `T₃'` that the run leaves with probability zero, the bill is at most
`B_L + 2 b₁ p₁ + B_O + 2 b₂ p₂ + B_R + B_F' p₃ + B_F`, `b₁`, `b₂` the plays bounds of the rest of the run after the
first link and the origin (`ecostN_bind_le_of_reach` for the last phase). A flagged origin ends the run with no
further play.
-/

open MeasureTheory

namespace BcoDim.Main

open BcoDim.Lib.Bandit BcoDim.Count

section Reach

variable {X ι β γ : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace β] [MeasurableSpace γ]
  (M₁ : Machine X ι β) (M₂ : Machine X (ι × β) γ) {N : NoiseSeq} {ℓ : X → ℝ} {b : X → ENNReal}
  {C : Set NoiseSeq}

/-- **The bill of a composite with a reach set.** If the first machine leaves `T` with probability at most `p` and
lands in `T'` almost surely, and the second costs at most `B_g` from every output of `T` and at most `B_b` from every
output of `T'`, the composite costs at most the first machine's bill plus `B_b p + B_g`. -/
theorem ecostN_bind_le_of_reach (hC : ShiftClosed C) (hℓ : Measurable ℓ) (hb : Measurable b) (i : ι)
    {T T' : Set β} {p Bg Bb : ENNReal} (hN : N ∈ C) (h1 : M₁.olawN N ℓ i Tᶜ ≤ p)
    (h0 : M₁.olawN N ℓ i T'ᶜ = 0) (h2 : ∀ N' ∈ C, ∀ y ∈ T, M₂.ecostN N' ℓ b (i, y) ≤ Bg)
    (h3 : ∀ N' ∈ C, ∀ y ∈ T', M₂.ecostN N' ℓ b (i, y) ≤ Bb) :
    (Machine.bind M₁ M₂).ecostN N ℓ b i ≤ M₁.ecostN N ℓ b i + (Bb * p + Bg) := by
  set μ := M₁.olawN N ℓ i
  set U := toMeasurable μ Tᶜ with hU
  set V := toMeasurable μ T'ᶜ with hV
  have hUm : MeasurableSet U := measurableSet_toMeasurable _ _
  have hVm : MeasurableSet V := measurableSet_toMeasurable _ _
  have hTU : Tᶜ ⊆ U := subset_toMeasurable _ _
  have hTV : T'ᶜ ⊆ V := subset_toMeasurable _ _
  have hg : Measurable fun y : β => U.indicator (fun _ => Bb) y + V.indicator (fun _ => (⊤ : ENNReal)) y + Bg :=
    ((measurable_const.indicator hUm).add (measurable_const.indicator hVm)).add measurable_const
  refine (Machine.ecostN_bind_le M₁ M₂ hC hℓ hb i hg (fun N' hN' y => ?_) hN).trans ?_
  · by_cases hyV : y ∈ V
    · rw [Set.indicator_of_mem hyV]
      simp
    · have hyT' : y ∈ T' := by
        by_contra h
        exact hyV (hTV h)
      by_cases hyU : y ∈ U
      · rw [Set.indicator_of_mem hyU]
        exact (h3 N' hN' y hyT').trans (le_self_add.trans le_self_add)
      · rw [Set.indicator_of_notMem hyU, Set.indicator_of_notMem hyV, zero_add, zero_add]
        have hyT : y ∈ T := by
          by_contra h
          exact hyU (hTU h)
        exact h2 N' hN' y hyT
  · refine add_le_add le_rfl ?_
    rw [lintegral_add_right _ measurable_const, lintegral_add_left (measurable_const.indicator hUm),
      lintegral_indicator hUm, lintegral_indicator hVm, setLIntegral_const, setLIntegral_const, lintegral_const,
      measure_univ, mul_one, hU, hV, measure_toMeasurable, measure_toMeasurable, h0, mul_zero, add_zero]
    exact add_le_add (mul_le_mul_right h1 Bb) le_rfl

end Reach

variable {n : ℕ} (x0 : LinkFrame n → Euc n → Euc n) (hx0 : Measurable fun p : LinkFrame n × Euc n => x0 p.1 p.2)
  {f : Euc n → ℝ} {xo : Euc n}

/-- The bill of the live branch: the run of the count, then the final stage. -/
theorem topLive_ecostN_le (hf : f ∈ LossB n) (hxo : f xo = minB f) (Rm : Machine (Euc n) (Euc n × Euc n) (Euc n))
    (Fm : Machine (Euc n) (Euc n) (Euc n)) {N : NoiseSeq} (hN : N ∈ noiseN3) (c : Euc n) (fr : LinkFrame n)
    (y : Euc n × Bool) {T3 T3' : Set (Euc n)} {p3 BR BF BFb : ENNReal}
    (h3 : Rm.olawN (complSeq 1 0 N) (frameLoss f fr) (x0 fr c, y.1) T3ᶜ ≤ p3)
    (h0 : Rm.olawN (complSeq 1 0 N) (frameLoss f fr) (x0 fr c, y.1) T3'ᶜ = 0)
    (hR : Rm.ecostN (complSeq 1 0 N) (frameLoss f fr) (octBill (frameLoss f fr) (f xo)) (x0 fr c, y.1) ≤ BR)
    (hF : ∀ N' ∈ noiseN3, ∀ z ∈ T3,
      Fm.ecostN (complSeq 1 0 N') (frameLoss f fr) (octBill (frameLoss f fr) (f xo)) z ≤ BF)
    (hFb : ∀ N' ∈ noiseN3, ∀ z ∈ T3',
      Fm.ecostN (complSeq 1 0 N') (frameLoss f fr) (octBill (frameLoss f fr) (f xo)) z ≤ BFb) :
    (topLive x0 hx0 Rm Fm).ecostN N (physOracle f) (physBill f) ((c, fr), y) ≤ BR + (BFb * p3 + BF) := by
  have hℓ := LossB.measurable_physOracle hf
  have hb := LossB.measurable_physBill hf
  refine (ecostN_bind_le_of_reach _ _ shiftClosed_noiseN3 hℓ hb _ (T := T3) (T' := T3') (p := p3) (Bg := BF)
    (Bb := BFb) hN ?_ ?_ ?_ ?_).trans ?_
  · rw [Machine.olawN_comap]
    show (frameSimIn (Rm.comap Prod.snd measurable_snd)).olawN N (physOracle f) (fr, (x0 fr c, y.1)) T3ᶜ ≤ p3
    rw [frameSimIn_olawN hf, Machine.olawN_comap]
    exact h3
  · rw [Machine.olawN_comap]
    show (frameSimIn (Rm.comap Prod.snd measurable_snd)).olawN N (physOracle f) (fr, (x0 fr c, y.1)) T3'ᶜ = 0
    rw [frameSimIn_olawN hf, Machine.olawN_comap]
    exact h0
  · intro N' hN' z hz
    rw [Machine.ecostN_comap]
    refine (frameSim_ecostN_le hf hxo _ N' fr z).trans ?_
    rw [Machine.ecostN_comap]
    exact hF N' hN' z hz
  · intro N' hN' z hz
    rw [Machine.ecostN_comap]
    refine (frameSim_ecostN_le hf hxo _ N' fr z).trans ?_
    rw [Machine.ecostN_comap]
    exact hFb N' hN' z hz
  · gcongr
    rw [Machine.ecostN_comap]
    refine (frameSimIn_ecostN_le hf hxo _ N fr (x0 fr c, y.1)).trans ?_
    rw [Machine.ecostN_comap]
    exact hR

/-- **The bill of the run of the octave**, phase by phase. -/
theorem topM_ecostN_le (hf : f ∈ LossB n) (hxo : f xo = minB f) (L : Machine (Euc n) (Euc n) (LinkFrame n))
    (Om : Machine (Euc n) Unit (Euc n × Bool)) (Rm : Machine (Euc n) (Euc n × Euc n) (Euc n))
    (Fm : Machine (Euc n) (Euc n) (Euc n)) {N : NoiseSeq} (hN : N ∈ noiseN3) (c : Euc n)
    {T1 : Set (LinkFrame n)} {T2 : LinkFrame n → Set (Euc n × Bool)} {T3 T3' : LinkFrame n → Euc n × Bool → Set (Euc n)}
    {p1 p2 p3 BO BR BF BFb : ENNReal}
    (h1 : L.olawN N (physOracle f) (retr c) T1ᶜ ≤ p1)
    (hO : ∀ N' ∈ noiseN3, ∀ fr ∈ T1,
      Om.ecostN (complSeq 1 0 N') (frameLoss f fr) (octBill (frameLoss f fr) (f xo)) () ≤ BO)
    (h2 : ∀ N' ∈ noiseN3, ∀ fr ∈ T1, Om.olawN (complSeq 1 0 N') (frameLoss f fr) () (T2 fr)ᶜ ≤ p2)
    (hflag : ∀ fr ∈ T1, ∀ y ∈ T2 fr, y.2 = false)
    (h3 : ∀ N' ∈ noiseN3, ∀ fr ∈ T1, ∀ y ∈ T2 fr,
      Rm.olawN (complSeq 1 0 N') (frameLoss f fr) (x0 fr c, y.1) (T3 fr y)ᶜ ≤ p3)
    (h0 : ∀ N' ∈ noiseN3, ∀ fr ∈ T1, ∀ y ∈ T2 fr,
      Rm.olawN (complSeq 1 0 N') (frameLoss f fr) (x0 fr c, y.1) (T3' fr y)ᶜ = 0)
    (hR : ∀ N' ∈ noiseN3, ∀ fr ∈ T1, ∀ y ∈ T2 fr,
      Rm.ecostN (complSeq 1 0 N') (frameLoss f fr) (octBill (frameLoss f fr) (f xo)) (x0 fr c, y.1) ≤ BR)
    (hF : ∀ N' ∈ noiseN3, ∀ fr ∈ T1, ∀ y ∈ T2 fr, ∀ z ∈ T3 fr y,
      Fm.ecostN (complSeq 1 0 N') (frameLoss f fr) (octBill (frameLoss f fr) (f xo)) z ≤ BF)
    (hFb : ∀ N' ∈ noiseN3, ∀ fr ∈ T1, ∀ y ∈ T2 fr, ∀ z ∈ T3' fr y,
      Fm.ecostN (complSeq 1 0 N') (frameLoss f fr) (octBill (frameLoss f fr) (f xo)) z ≤ BFb) :
    (topM x0 hx0 L Om Rm Fm).ecostN N (physOracle f) (physBill f) c ≤
      L.ecostN N (physOracle f) (physBill f) (retr c) +
        (((Om.bound + max 0 (Rm.bound + Fm.bound) : ℕ) : ENNReal) * 2 * p1 +
          (BO + (((max 0 (Rm.bound + Fm.bound) : ℕ) : ENNReal) * 2 * p2 +
            (BR + (BFb * p3 + BF))))) := by
  have hℓ := LossB.measurable_physOracle hf
  have hb := LossB.measurable_physBill hf
  refine (Machine.ecostN_bind_le_of _ _ shiftClosed_noiseN3 hℓ hb c (T := T1) (p := p1)
    (Bg := BO + (((max 0 (Rm.bound + Fm.bound) : ℕ) : ENNReal) * 2 * p2 + (BR + (BFb * p3 + BF))))
    (Bb := ((Om.bound + max 0 (Rm.bound + Fm.bound) : ℕ) : ENNReal) * 2) hN (by rwa [Machine.olawN_comap])
    (fun N' hN' fr hfr => ?_) (fun N' _ fr => ?_)).trans ?_
  · refine (Machine.ecostN_bind_le_of _ _ shiftClosed_noiseN3 hℓ hb _ (T := T2 fr) (p := p2)
      (Bg := BR + (BFb * p3 + BF))
      (Bb := ((max 0 (Rm.bound + Fm.bound) : ℕ) : ENNReal) * 2) hN' ?_ (fun N'' hN'' y hy => ?_)
      (fun N'' _ y => ?_)).trans ?_
    · rw [Machine.olawN_comap]
      show (frameSimIn (Om.comap Prod.snd measurable_snd)).olawN N' (physOracle f) (fr, ()) (T2 fr)ᶜ ≤ p2
      rw [frameSimIn_olawN hf, Machine.olawN_comap]
      exact h2 N' hN' fr hfr
    · have hnf : ((c, fr), y) ∉ topFlag := by
        simp only [topFlag, Set.mem_ofPred_eq, hflag fr hfr y hy]
        decide
      rw [ecostN_condM_of_not_mem _ _ _ hℓ hb _ hnf]
      exact topLive_ecostN_le x0 hx0 hf hxo Rm Fm hN'' c fr y (h3 N'' hN'' fr hfr y hy)
        (h0 N'' hN'' fr hfr y hy) (hR N'' hN'' fr hfr y hy)
        (fun N4 hN4 z hz => hF N4 hN4 fr hfr y hy z hz) (fun N4 hN4 z hz => hFb N4 hN4 fr hfr y hy z hz)
    · refine (Machine.ecostN_le_bound_mul _ (LossB.physBill_le_two hf) _).trans (le_of_eq ?_)
      rfl
    · gcongr
      rw [Machine.ecostN_comap]
      refine (frameSimIn_ecostN_le hf hxo _ N' fr ()).trans ?_
      rw [Machine.ecostN_comap]
      exact hO N' hN' fr hfr
  · refine (Machine.ecostN_le_bound_mul _ (LossB.physBill_le_two hf) _).trans (le_of_eq ?_)
    rfl
  · rw [Machine.ecostN_comap]

end BcoDim.Main
