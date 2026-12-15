/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.Top

@[expose] public section

/-!
# The failure and the bill of the run by route PS, phase by phase

The composition lemmas of `topPS` (BcoDim/PMain/Top.lean), on the pattern of BcoDim/Main/Top/Fail.lean and
BcoDim/Main/Top/Bill.lean, for a loss `f ∈ LossB n`. Every machine of the frame is read against the loss in the frame
`frameLoss f fr` under the completed laws `complSeq 1 0 N'`, which stay in the class N3.

* `topPS_olawN_le`: the run lands in a measurable set `A` with probability at most `p₁ + (p₂ + (p₃ + p₄))` when link
  1 leaves its good set `T₁` with probability at most `p₁`, the reference reads leave `T₂ fr` with probability at most
  `p₂` at every frame of `T₁`, the loop leaves `T₃ fr r` (where it has no flag) with probability at most `p₃`, and from
  every output of `T₃ fr r` the final phase lands in the preimage of `A` with probability at most `p₄`.
* `topPS_ecostN_le`: the run's mean bill is at most link 1's, plus the plays of the later phases at excess at most `2`
  each weighted by `p₁`, the reference reads' bill `B_ref` on `T₁`, the plays of the loop and of the final phase
  weighted by `p₂`, the loop's bill `B_loop` on `T₂ fr`, and the mean over the loop's output of a measurable bound
  `g_F` of the final phase's bill (in the frame's currency `ofReal(φ - f(x°))`) from every output without the flag;
  after the flag the run plays no more.
-/

open MeasureTheory

namespace BcoDim.PMain

open BcoDim.Lib.Bandit BcoDim.Count BcoDim.Main

variable {n : ℕ} (R : ℝ) (x0 : LinkFrame n → Euc n → Euc n)
  (hx0 : Measurable fun p : LinkFrame n × Euc n => x0 p.1 p.2) {f : Euc n → ℝ}

/-- The loop's phase reads the loop of the frame at `(θ, ξ₀)`, on every set. -/
theorem topLoopPS_olawN (hf : f ∈ LossB n) (Lp : Machine (Euc n) (PTheta n × Euc n) (Euc n × Bool)) (N : NoiseSeq)
    (c : Euc n) (fr : LinkFrame n) (r : ℝ) :
    (topLoopPS R x0 hx0 Lp).olawN N (physOracle f) ((c, fr), r) =
      Lp.olawN (complSeq 1 0 N) (frameLoss f fr) ((fr.1, fr.2.1, r), R⁻¹ • x0 fr c) := by
  rw [topLoopPS, Machine.olawN_comap]
  show (frameSimIn (Lp.comap Prod.snd measurable_snd)).olawN N (physOracle f)
    (fr, ((fr.1, fr.2.1, r), R⁻¹ • x0 fr c)) = _
  rw [frameSimIn_olawN hf, Machine.olawN_comap]

/-- The reference phase reads the reference reads of the frame, on every set. -/
theorem topRefPS_olawN (hf : f ∈ LossB n) (Rf : Machine (Euc n) (LinkFrame n × Unit) ℝ) (N : NoiseSeq) (c : Euc n)
    (fr : LinkFrame n) :
    (topRefPS Rf).olawN N (physOracle f) (c, fr) = Rf.olawN (complSeq 1 0 N) (frameLoss f fr) (fr, ()) := by
  rw [topRefPS, Machine.olawN_comap]
  exact frameSimIn_olawN hf Rf N fr ()

/-- **The failure of the run by route PS**, phase by phase. -/
theorem topPS_olawN_le (hf : f ∈ LossB n) (L : Machine (Euc n) (Euc n) (LinkFrame n))
    (Rf : Machine (Euc n) (LinkFrame n × Unit) ℝ) (Lp : Machine (Euc n) (PTheta n × Euc n) (Euc n × Bool))
    (Fm : Machine (Euc n) (Euc n) (Euc n)) {N : NoiseSeq} (hN : N ∈ noiseN3) (c : Euc n) {A : Set (Euc n)}
    (hA : MeasurableSet A) {T1 : Set (LinkFrame n)} {T2 : LinkFrame n → Set ℝ}
    {T3 : LinkFrame n → ℝ → Set (Euc n × Bool)} {p1 p2 p3 p4 : ENNReal}
    (h1 : L.olawN N (physOracle f) (retr c) T1ᶜ ≤ p1)
    (h2 : ∀ N' ∈ noiseN3, ∀ fr ∈ T1, Rf.olawN (complSeq 1 0 N') (frameLoss f fr) (fr, ()) (T2 fr)ᶜ ≤ p2)
    (h3 : ∀ N' ∈ noiseN3, ∀ fr ∈ T1, ∀ r ∈ T2 fr,
      Lp.olawN (complSeq 1 0 N') (frameLoss f fr) ((fr.1, fr.2.1, r), R⁻¹ • x0 fr c) (T3 fr r)ᶜ ≤ p3)
    (hflag : ∀ fr ∈ T1, ∀ r ∈ T2 fr, ∀ o ∈ T3 fr r, o.2 = false)
    (h4 : ∀ N' ∈ noiseN3, ∀ fr ∈ T1, ∀ r ∈ T2 fr, ∀ o ∈ T3 fr r,
      Fm.olawN (complSeq 1 0 N') (frameLoss f fr) (R • o.1) (framePt fr ⁻¹' A) ≤ p4) :
    (topPS R x0 hx0 L Rf Lp Fm).olawN N (physOracle f) c A ≤ p1 + (p2 + (p3 + p4)) := by
  have hℓ := LossB.measurable_physOracle hf
  refine Machine.olawN_bind_le_of _ _ shiftClosed_noiseN3 hℓ c hA (T := T1) hN (by rwa [Machine.olawN_comap])
    fun N' hN' fr hfr => ?_
  refine Machine.olawN_bind_le_of _ _ shiftClosed_noiseN3 hℓ _ hA (T := T2 fr) hN' ?_ fun N'' hN'' r hr => ?_
  · rw [topRefPS_olawN hf]
    exact h2 N' hN' fr hfr
  refine Machine.olawN_bind_le_of _ _ shiftClosed_noiseN3 hℓ _ hA (T := T3 fr r) hN'' ?_ fun N3 hN3 o ho => ?_
  · rw [topLoopPS_olawN R x0 hx0 hf]
    exact h3 N'' hN'' fr hfr r hr
  have hnf : (((c, fr), r), o) ∉ topFlagPS := by
    simp only [topFlagPS, Set.mem_ofPred_eq, hflag fr hfr r hr o ho]
    decide
  rw [topEndPS, olawN_condM_of_not_mem _ _ _ hℓ _ hnf, Machine.olawN_comap]
  show (frameSim (Fm.comap (topCentre R) (measurable_topCentre R))).olawN N3 (physOracle f) (fr, o.1) A ≤ p4
  have hm : Measurable (framePt fr) := measurable_framePt.comp (measurable_const.prodMk measurable_id)
  rw [frameSim_olawN hf, Measure.map_apply hm hA, Machine.olawN_comap]
  exact h4 N3 hN3 fr hfr r hr o ho

/-- **The bill of the run by route PS**, phase by phase. -/
theorem topPS_ecostN_le (hf : f ∈ LossB n) {xo : Euc n} (hxo : f xo = minB f)
    (L : Machine (Euc n) (Euc n) (LinkFrame n)) (Rf : Machine (Euc n) (LinkFrame n × Unit) ℝ)
    (Lp : Machine (Euc n) (PTheta n × Euc n) (Euc n × Bool)) (Fm : Machine (Euc n) (Euc n) (Euc n))
    {N : NoiseSeq} (hN : N ∈ noiseN3) (c : Euc n) {T1 : Set (LinkFrame n)} {T2 : LinkFrame n → Set ℝ}
    {p1 p2 BRef BLoop BFin : ENNReal} (gF : LinkFrame n → ℝ → Euc n × Bool → ENNReal)
    (hgF : ∀ fr r, Measurable (gF fr r))
    (h1 : L.olawN N (physOracle f) (retr c) T1ᶜ ≤ p1)
    (hRef : ∀ N' ∈ noiseN3, ∀ fr ∈ T1,
      Rf.ecostN (complSeq 1 0 N') (frameLoss f fr) (octBill (frameLoss f fr) (f xo)) (fr, ()) ≤ BRef)
    (h2 : ∀ N' ∈ noiseN3, ∀ fr ∈ T1, Rf.olawN (complSeq 1 0 N') (frameLoss f fr) (fr, ()) (T2 fr)ᶜ ≤ p2)
    (hLoop : ∀ N' ∈ noiseN3, ∀ fr ∈ T1, ∀ r ∈ T2 fr,
      Lp.ecostN (complSeq 1 0 N') (frameLoss f fr) (octBill (frameLoss f fr) (f xo))
        ((fr.1, fr.2.1, r), R⁻¹ • x0 fr c) ≤ BLoop)
    (hF : ∀ N' ∈ noiseN3, ∀ fr ∈ T1, ∀ r ∈ T2 fr, ∀ o : Euc n × Bool, o.2 = false →
      Fm.ecostN (complSeq 1 0 N') (frameLoss f fr) (octBill (frameLoss f fr) (f xo)) (R • o.1) ≤ gF fr r o)
    (hFint : ∀ N' ∈ noiseN3, ∀ fr ∈ T1, ∀ r ∈ T2 fr,
      ∫⁻ o, gF fr r o ∂(Lp.olawN (complSeq 1 0 N') (frameLoss f fr) ((fr.1, fr.2.1, r), R⁻¹ • x0 fr c)) ≤ BFin) :
    (topPS R x0 hx0 L Rf Lp Fm).ecostN N (physOracle f) (physBill f) c ≤
      L.ecostN N (physOracle f) (physBill f) (retr c) +
        (((Rf.bound + (Lp.bound + max 0 Fm.bound) : ℕ) : ENNReal) * 2 * p1 +
          (BRef + (((Lp.bound + max 0 Fm.bound : ℕ) : ENNReal) * 2 * p2 + (BLoop + BFin)))) := by
  have hℓ := LossB.measurable_physOracle hf
  have hb := LossB.measurable_physBill hf
  refine (Machine.ecostN_bind_le_of _ _ shiftClosed_noiseN3 hℓ hb c (T := T1) (p := p1)
    (Bg := BRef + (((Lp.bound + max 0 Fm.bound : ℕ) : ENNReal) * 2 * p2 + (BLoop + BFin)))
    (Bb := ((Rf.bound + (Lp.bound + max 0 Fm.bound) : ℕ) : ENNReal) * 2) hN (by rwa [Machine.olawN_comap])
    (fun N' hN' fr hfr => ?_) (fun N' _ fr => ?_)).trans ?_
  · refine (Machine.ecostN_bind_le_of _ _ shiftClosed_noiseN3 hℓ hb _ (T := T2 fr) (p := p2)
      (Bg := BLoop + BFin) (Bb := ((Lp.bound + max 0 Fm.bound : ℕ) : ENNReal) * 2) hN' ?_
      (fun N'' hN'' r hr => ?_) (fun N'' _ r => ?_)).trans ?_
    · rw [topRefPS_olawN hf]
      exact h2 N' hN' fr hfr
    · refine (Machine.ecostN_bind_le _ _ shiftClosed_noiseN3 hℓ hb _ (hgF fr r) (fun N3 hN3 o => ?_) hN'').trans ?_
      · by_cases hfl : (((c, fr), r), o) ∈ topFlagPS
        · rw [topEndPS, ecostN_condM_of_mem _ _ _ hℓ hb _ hfl, Machine.ecostN_pure]
          exact zero_le
        · rw [topEndPS, ecostN_condM_of_not_mem _ _ _ hℓ hb _ hfl, Machine.ecostN_comap]
          refine (frameSim_ecostN_le hf hxo _ N3 fr o.1).trans ?_
          rw [Machine.ecostN_comap]
          have ho : o.2 = false := by
            simpa [topFlagPS] using hfl
          exact hF N3 hN3 fr hfr r hr o ho
      · refine add_le_add ?_ ?_
        · rw [topLoopPS, Machine.ecostN_comap]
          refine (frameSimIn_ecostN_le hf hxo _ N'' fr _).trans ?_
          rw [Machine.ecostN_comap]
          exact hLoop N'' hN'' fr hfr r hr
        · rw [topLoopPS_olawN R x0 hx0 hf]
          exact hFint N'' hN'' fr hfr r hr
    · exact (Machine.ecostN_le_bound_mul _ (LossB.physBill_le_two hf) _).trans (le_of_eq rfl)
    · gcongr
      rw [topRefPS, Machine.ecostN_comap]
      refine (frameSimIn_ecostN_le hf hxo _ N' fr ()).trans ?_
      exact hRef N' hN' fr hfr
  · exact (Machine.ecostN_le_bound_mul _ (LossB.physBill_le_two hf) _).trans (le_of_eq rfl)
  · rw [Machine.ecostN_comap]

end BcoDim.PMain
