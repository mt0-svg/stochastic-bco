/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.Top
public import BcoDim.Field.Main.Sim
public import BcoDim.Field.Count.Cond
public import BcoDim.Lib.Bandit.Field.Compose

@[expose] public section

/-!
# The run of the octave by route PS against a random loss, phase by phase

The field form of BcoDim/PMain/TopComp.lean. Against the oracle of a random loss `RL`, the reference reads and the
loop of the run `topPS` read the frame machines against the frame oracle `frameOracle RL fr`
(`topRefPS_olawF`, `topLoopPS_olawF`); the failure and the bill of the run are read phase by phase from those of link
1, the reference reads, the loop and the final phase (`topPS_olawF_le`, `topPS_ecostF_le`).
-/

open MeasureTheory

namespace BcoDim.PMain

open BcoDim.Lib.Bandit BcoDim.Count BcoDim.Main

variable {n : ℕ} (R : ℝ) (x0 : LinkFrame n → Euc n → Euc n)
  (hx0 : Measurable fun p : LinkFrame n × Euc n => x0 p.1 p.2) (RL : RandLoss n)

/-- The loop's phase reads the loop of the frame against the frame oracle. -/
theorem topLoopPS_olawF (Lp : Machine (Euc n) (PTheta n × Euc n) (Euc n × Bool)) (c : Euc n) (fr : LinkFrame n)
    (r : ℝ) :
    (topLoopPS R x0 hx0 Lp).olawF RL.oracle ((c, fr), r) =
      Lp.olawF (frameOracle RL fr) ((fr.1, fr.2.1, r), R⁻¹ • x0 fr c) := by
  rw [topLoopPS, Machine.olawF_comap]
  show (frameSimIn (Lp.comap Prod.snd measurable_snd)).olawF RL.oracle
    (fr, ((fr.1, fr.2.1, r), R⁻¹ • x0 fr c)) = _
  rw [frameSimIn_olawF, Machine.olawF_comap]

/-- The reference phase reads the reference reads of the frame against the frame oracle. -/
theorem topRefPS_olawF (Rf : Machine (Euc n) (LinkFrame n × Unit) ℝ) (c : Euc n) (fr : LinkFrame n) :
    (topRefPS Rf).olawF RL.oracle (c, fr) = Rf.olawF (frameOracle RL fr) (fr, ()) := by
  rw [topRefPS, Machine.olawF_comap]
  exact frameSimIn_olawF RL Rf fr ()

/-- **The failure of the run by route PS against a random loss**, phase by phase. -/
theorem topPS_olawF_le (L : Machine (Euc n) (Euc n) (LinkFrame n))
    (Rf : Machine (Euc n) (LinkFrame n × Unit) ℝ) (Lp : Machine (Euc n) (PTheta n × Euc n) (Euc n × Bool))
    (Fm : Machine (Euc n) (Euc n) (Euc n)) (c : Euc n) {A : Set (Euc n)}
    (hA : MeasurableSet A) {T1 : Set (LinkFrame n)} {T2 : LinkFrame n → Set ℝ}
    {T3 : LinkFrame n → ℝ → Set (Euc n × Bool)} {p1 p2 p3 p4 : ENNReal}
    (h1 : L.olawF RL.oracle (retr c) T1ᶜ ≤ p1)
    (h2 : ∀ fr ∈ T1, Rf.olawF (frameOracle RL fr) (fr, ()) (T2 fr)ᶜ ≤ p2)
    (h3 : ∀ fr ∈ T1, ∀ r ∈ T2 fr,
      Lp.olawF (frameOracle RL fr) ((fr.1, fr.2.1, r), R⁻¹ • x0 fr c) (T3 fr r)ᶜ ≤ p3)
    (hflag : ∀ fr ∈ T1, ∀ r ∈ T2 fr, ∀ o ∈ T3 fr r, o.2 = false)
    (h4 : ∀ fr ∈ T1, ∀ r ∈ T2 fr, ∀ o ∈ T3 fr r,
      Fm.olawF (frameOracle RL fr) (R • o.1) (framePt fr ⁻¹' A) ≤ p4) :
    (topPS R x0 hx0 L Rf Lp Fm).olawF RL.oracle c A ≤ p1 + (p2 + (p3 + p4)) := by
  refine Machine.olawF_bind_le_of _ _ c hA (T := T1) (by rwa [Machine.olawF_comap]) fun fr hfr => ?_
  refine Machine.olawF_bind_le_of _ _ _ hA (T := T2 fr) ?_ fun r hr => ?_
  · rw [topRefPS_olawF]
    exact h2 fr hfr
  refine Machine.olawF_bind_le_of _ _ _ hA (T := T3 fr r) ?_ fun o ho => ?_
  · rw [topLoopPS_olawF R x0 hx0 RL]
    exact h3 fr hfr r hr
  have hnf : (((c, fr), r), o) ∉ topFlagPS := by
    simp only [topFlagPS, Set.mem_ofPred_eq, hflag fr hfr r hr o ho]
    decide
  rw [topEndPS, olawF_condM_of_not_mem _ _ _ _ hnf, Machine.olawF_comap]
  show (frameSim (Fm.comap (topCentre R) (measurable_topCentre R))).olawF RL.oracle (fr, o.1) A ≤ p4
  have hm : Measurable (framePt fr) := measurable_framePt.comp (measurable_const.prodMk measurable_id)
  rw [frameSim_olawF, Measure.map_apply hm hA, Machine.olawF_comap]
  exact h4 fr hfr r hr o ho

/-- **The bill of the run by route PS against a random loss**, phase by phase. -/
theorem topPS_ecostF_le {xo : Euc n} (hxo : RL.mean xo = minB RL.mean)
    (L : Machine (Euc n) (Euc n) (LinkFrame n)) (Rf : Machine (Euc n) (LinkFrame n × Unit) ℝ)
    (Lp : Machine (Euc n) (PTheta n × Euc n) (Euc n × Bool)) (Fm : Machine (Euc n) (Euc n) (Euc n))
    (c : Euc n) {T1 : Set (LinkFrame n)} {T2 : LinkFrame n → Set ℝ}
    {p1 p2 BRef BLoop BFin : ENNReal} (gF : LinkFrame n → ℝ → Euc n × Bool → ENNReal)
    (hgF : ∀ fr r, Measurable (gF fr r))
    (h1 : L.olawF RL.oracle (retr c) T1ᶜ ≤ p1)
    (hRef : ∀ fr ∈ T1,
      Rf.ecostF (frameOracle RL fr) (octBill (frameLoss RL.mean fr) (RL.mean xo)) (fr, ()) ≤ BRef)
    (h2 : ∀ fr ∈ T1, Rf.olawF (frameOracle RL fr) (fr, ()) (T2 fr)ᶜ ≤ p2)
    (hLoop : ∀ fr ∈ T1, ∀ r ∈ T2 fr,
      Lp.ecostF (frameOracle RL fr) (octBill (frameLoss RL.mean fr) (RL.mean xo))
        ((fr.1, fr.2.1, r), R⁻¹ • x0 fr c) ≤ BLoop)
    (hF : ∀ fr ∈ T1, ∀ r ∈ T2 fr, ∀ o : Euc n × Bool, o.2 = false →
      Fm.ecostF (frameOracle RL fr) (octBill (frameLoss RL.mean fr) (RL.mean xo)) (R • o.1) ≤ gF fr r o)
    (hFint : ∀ fr ∈ T1, ∀ r ∈ T2 fr,
      ∫⁻ o, gF fr r o ∂(Lp.olawF (frameOracle RL fr) ((fr.1, fr.2.1, r), R⁻¹ • x0 fr c)) ≤ BFin) :
    (topPS R x0 hx0 L Rf Lp Fm).ecostF RL.oracle (physBill RL.mean) c ≤
      L.ecostF RL.oracle (physBill RL.mean) (retr c) +
        (((Rf.bound + (Lp.bound + max 0 Fm.bound) : ℕ) : ENNReal) * 2 * p1 +
          (BRef + (((Lp.bound + max 0 Fm.bound : ℕ) : ENNReal) * 2 * p2 + (BLoop + BFin)))) := by
  have hb := LossB.measurable_physBill RL.mean_mem
  refine (Machine.ecostF_bind_le_of _ _ hb c (T := T1) (p := p1)
    (Bg := BRef + (((Lp.bound + max 0 Fm.bound : ℕ) : ENNReal) * 2 * p2 + (BLoop + BFin)))
    (Bb := ((Rf.bound + (Lp.bound + max 0 Fm.bound) : ℕ) : ENNReal) * 2) (by rwa [Machine.olawF_comap])
    (fun fr hfr => ?_) (fun fr => ?_)).trans ?_
  · refine (Machine.ecostF_bind_le_of _ _ hb _ (T := T2 fr) (p := p2)
      (Bg := BLoop + BFin) (Bb := ((Lp.bound + max 0 Fm.bound : ℕ) : ENNReal) * 2) ?_
      (fun r hr => ?_) (fun r => ?_)).trans ?_
    · rw [topRefPS_olawF]
      exact h2 fr hfr
    · refine (Machine.ecostF_bind_le _ _ hb _ (hgF fr r) (fun o => ?_)).trans ?_
      · by_cases hfl : (((c, fr), r), o) ∈ topFlagPS
        · rw [topEndPS, ecostF_condM_of_mem _ _ _ hb _ hfl, Machine.ecostF_pure]
          exact zero_le
        · rw [topEndPS, ecostF_condM_of_not_mem _ _ _ hb _ hfl, Machine.ecostF_comap]
          refine (frameSim_ecostF_le RL hxo _ fr o.1).trans ?_
          rw [Machine.ecostF_comap]
          have ho : o.2 = false := by
            simpa [topFlagPS] using hfl
          exact hF fr hfr r hr o ho
      · refine add_le_add ?_ ?_
        · rw [topLoopPS, Machine.ecostF_comap]
          refine (frameSimIn_ecostF_le RL hxo _ fr _).trans ?_
          rw [Machine.ecostF_comap]
          exact hLoop fr hfr r hr
        · rw [topLoopPS_olawF R x0 hx0 RL]
          exact hFint fr hfr r hr
    · exact (Machine.ecostF_le_bound_mul _ (LossB.physBill_le_two RL.mean_mem) _).trans (le_of_eq rfl)
    · gcongr
      rw [topRefPS, Machine.ecostF_comap]
      refine (frameSimIn_ecostF_le RL hxo _ fr ()).trans ?_
      exact hRef fr hfr
  · exact (Machine.ecostF_le_bound_mul _ (LossB.physBill_le_two RL.mean_mem) _).trans (le_of_eq rfl)
  · rw [Machine.ecostF_comap]

end BcoDim.PMain
