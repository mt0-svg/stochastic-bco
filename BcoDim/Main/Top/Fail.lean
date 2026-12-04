/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Top.Machine
public import BcoDim.Lib.Bandit.Compose

@[expose] public section

/-!
# The failure of the run of the octave, phase by phase

The run lands in a set `A` of outputs with probability at most `p₁ + (p₂ + (p₃ + p₄))` when the first link leaves its
good set `T₁` with probability at most `p₁`, the origin leaves its good set `T₂ fr` (where it has no flag) with
probability at most `p₂` at every frame of `T₁`, the run of the count leaves its good set `T₃ fr` with probability at
most `p₃`, and from every point of `T₃ fr` the final stage lands in `A` with probability at most `p₄`
(`topM_olawN_le`, by the composition lemma of the bind three times; the machines of the frame are read against the
loss in the frame under the completed laws, which stay in the class N3).
-/

open MeasureTheory

namespace BcoDim.Main

open BcoDim.Lib.Bandit BcoDim.Count

variable {n : ℕ} (x0 : LinkFrame n → Euc n → Euc n) (hx0 : Measurable fun p : LinkFrame n × Euc n => x0 p.1 p.2)
  {f : Euc n → ℝ}

/-- The failure of the live branch: the run of the count, then the final stage. -/
theorem topLive_olawN_le (hf : f ∈ LossB n) (Rm : Machine (Euc n) (Euc n × Euc n) (Euc n))
    (Fm : Machine (Euc n) (Euc n) (Euc n)) {N : NoiseSeq} (hN : N ∈ noiseN3) (c : Euc n) (fr : LinkFrame n)
    (y : Euc n × Bool) {A : Set (Euc n)} (hA : MeasurableSet A) {T3 : Set (Euc n)} {p3 p4 : ENNReal}
    (h3 : ∀ N' ∈ noiseN3, Rm.olawN (complSeq 1 0 N') (frameLoss f fr) (x0 fr c, y.1) T3ᶜ ≤ p3)
    (h4 : ∀ N' ∈ noiseN3, ∀ z ∈ T3, Fm.olawN (complSeq 1 0 N') (frameLoss f fr) z (framePt fr ⁻¹' A) ≤ p4) :
    (topLive x0 hx0 Rm Fm).olawN N (physOracle f) ((c, fr), y) A ≤ p3 + p4 := by
  refine Machine.olawN_bind_le_of _ _ shiftClosed_noiseN3 (LossB.measurable_physOracle hf) _ hA (T := T3) hN ?_ ?_
  · rw [Machine.olawN_comap]
    show (frameSimIn (Rm.comap Prod.snd measurable_snd)).olawN N (physOracle f) (fr, (x0 fr c, y.1)) T3ᶜ ≤ p3
    rw [frameSimIn_olawN hf, Machine.olawN_comap]
    exact h3 N hN
  · intro N' hN' z hz
    rw [Machine.olawN_comap]
    show (frameSim (Fm.comap Prod.snd measurable_snd)).olawN N' (physOracle f) (fr, z) A ≤ p4
    have hm : Measurable (framePt fr) := measurable_framePt.comp (measurable_const.prodMk measurable_id)
    rw [frameSim_olawN hf, Measure.map_apply hm hA, Machine.olawN_comap]
    exact h4 N' hN' z hz

/-- **The failure of the run of the octave**, phase by phase. -/
theorem topM_olawN_le (hf : f ∈ LossB n) (L : Machine (Euc n) (Euc n) (LinkFrame n))
    (Om : Machine (Euc n) Unit (Euc n × Bool)) (Rm : Machine (Euc n) (Euc n × Euc n) (Euc n))
    (Fm : Machine (Euc n) (Euc n) (Euc n)) {N : NoiseSeq} (hN : N ∈ noiseN3) (c : Euc n) {A : Set (Euc n)}
    (hA : MeasurableSet A) {T1 : Set (LinkFrame n)} {T2 : LinkFrame n → Set (Euc n × Bool)}
    {T3 : LinkFrame n → Euc n × Bool → Set (Euc n)} {p1 p2 p3 p4 : ENNReal}
    (h1 : L.olawN N (physOracle f) (retr c) T1ᶜ ≤ p1)
    (h2 : ∀ N' ∈ noiseN3, ∀ fr ∈ T1, Om.olawN (complSeq 1 0 N') (frameLoss f fr) () (T2 fr)ᶜ ≤ p2)
    (hflag : ∀ fr ∈ T1, ∀ y ∈ T2 fr, y.2 = false)
    (h3 : ∀ N' ∈ noiseN3, ∀ fr ∈ T1, ∀ y ∈ T2 fr,
      Rm.olawN (complSeq 1 0 N') (frameLoss f fr) (x0 fr c, y.1) (T3 fr y)ᶜ ≤ p3)
    (h4 : ∀ N' ∈ noiseN3, ∀ fr ∈ T1, ∀ y ∈ T2 fr, ∀ z ∈ T3 fr y,
      Fm.olawN (complSeq 1 0 N') (frameLoss f fr) z (framePt fr ⁻¹' A) ≤ p4) :
    (topM x0 hx0 L Om Rm Fm).olawN N (physOracle f) c A ≤ p1 + (p2 + (p3 + p4)) := by
  have hℓ := LossB.measurable_physOracle hf
  refine Machine.olawN_bind_le_of _ _ shiftClosed_noiseN3 hℓ c hA (T := T1) hN (by rwa [Machine.olawN_comap])
    fun N' hN' fr hfr => ?_
  refine Machine.olawN_bind_le_of _ _ shiftClosed_noiseN3 hℓ _ hA (T := T2 fr) hN' ?_ fun N'' hN'' y hy => ?_
  · rw [Machine.olawN_comap]
    show (frameSimIn (Om.comap Prod.snd measurable_snd)).olawN N' (physOracle f) (fr, ()) (T2 fr)ᶜ ≤ p2
    rw [frameSimIn_olawN hf, Machine.olawN_comap]
    exact h2 N' hN' fr hfr
  · have hnf : ((c, fr), y) ∉ topFlag := by
      simp only [topFlag, Set.mem_ofPred_eq, hflag fr hfr y hy]
      decide
    rw [olawN_condM_of_not_mem _ _ _ hℓ _ hnf]
    exact topLive_olawN_le x0 hx0 hf Rm Fm hN'' c fr y hA (fun N3 hN3 => h3 N3 hN3 fr hfr y hy)
      (fun N4 hN4 z hz => h4 N4 hN4 fr hfr y hy z hz)

end BcoDim.Main
