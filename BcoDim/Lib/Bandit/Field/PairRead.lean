/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.PairRead
public import BcoDim.Lib.Bandit.Field.NoisePair
public import BcoDim.Lib.Bandit.Field.Calculus

/-!
# A fixed schedule of reads in pairs, against a random oracle

The field form of BcoDim/Lib/Bandit/PairRead.lean. Against a random oracle `O` with parameters `θ`, the pair `k` of the
schedule `pairRead ρ hq hG` reads its two plays at `q 0 (i, ω k)` and `q 1 (i, ω k)` and observes `O.ev θa` and
`O.ev θb` there, the parameters `(θa, θb)` of the pair having the law `O.P ⊗ O.P`. The pair's datum is
`pairEv O q i (ω, (θa, θb)) = (ω, (O.ev θa (q 0 (i, ω)), O.ev θb (q 1 (i, ω))))`.

* `measurable_pairEv`: the observation of a pair is measurable.
* `Machine.olawF_fixedRead_eq`: the law of the output of a fixed schedule against `O` is the image of `ν ⊗ O.seqLaw`
  by the output read through the parameters (the field form of `olawN_fixedRead`, proved here from `fixedRead_finalF`).
* `olawF_pairRead`: the law of the output of a schedule of pairs is the image of the product of the pair laws
  `ρ k ⊗ (O.P ⊗ O.P)` by the observations (the field form of `olawN_pairRead`, with `map_seed_pairs_seqLaw`).
* `ecostF_pairRead`: the mean bill of a schedule of pairs is the sum over the pairs of the mean bills of their two plays
  (the field form of `ecostN_pairRead`; the bill does not depend on the oracle).

The noise-free `pairPt`, `pairObs`, `pairRead` and their two index lemmas are used by name from BcoDim/Lib/Bandit/PairRead.lean.
-/

@[expose] public section

open MeasureTheory

namespace BcoDim.Lib.Bandit

variable {X ι α Ξ : Type} [MeasurableSpace X] [Inhabited X] [MeasurableSpace ι] [MeasurableSpace α]
  [MeasurableSpace Ξ]

/-- The observation of a pair against the oracle `O`: the seed is kept, the two plays at `q 0 (i, ξ)` and `q 1 (i, ξ)`
observe `O.ev θa` and `O.ev θb`, for the parameters `(θa, θb)` of the pair. -/
def pairEv (O : ROracle X) (q : Fin 2 → ι × Ξ → X) (i : ι) (u : Ξ × (O.Θ × O.Θ)) : Ξ × (ℝ × ℝ) :=
  (u.1, (O.ev u.2.1 (q 0 (i, u.1)), O.ev u.2.2 (q 1 (i, u.1))))

omit [Inhabited X] in
lemma measurable_pairEv (O : ROracle X) {q : Fin 2 → ι × Ξ → X} (hq : ∀ a, Measurable (q a)) (i : ι) :
    Measurable (pairEv O q i) := by
  have h0 : Measurable fun u : Ξ × (O.Θ × O.Θ) => O.ev u.2.1 (q 0 (i, u.1)) :=
    O.measurable_ev.comp ((measurable_fst.comp measurable_snd).prodMk
      ((hq 0).comp (measurable_const.prodMk measurable_fst)))
  have h1 : Measurable fun u : Ξ × (O.Θ × O.Θ) => O.ev u.2.2 (q 1 (i, u.1)) :=
    O.measurable_ev.comp ((measurable_snd.comp measurable_snd).prodMk
      ((hq 1).comp (measurable_const.prodMk measurable_fst)))
  exact measurable_fst.prodMk (h0.prodMk h1)

/-- The sum over the first `2m` plays is the sum over the pairs. -/
lemma pairF_sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ m : ℕ, ∑ t ∈ Finset.range (2 * m), f t = ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1))
  | 0 => by simp
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      pairF_sum_range_two_mul f m, Finset.sum_range_succ, add_assoc]

namespace Machine

variable {ι α Ω : Type} [MeasurableSpace ι] [MeasurableSpace α] [MeasurableSpace Ω]

omit [Inhabited X] in
/-- The law of the output of a fixed schedule against the oracle `O`: the image of `ν ⊗ O.seqLaw` by the output
`g (i, ω) (fixedHistF O pt n (i, ω) θ)`, the history read through the parameters `θ`. -/
theorem olawF_fixedRead_eq (ν : Measure Ω) [IsProbabilityMeasure ν] (n : ℕ) {pt : ℕ → ι × Ω → X}
    (hpt : ∀ t, Measurable (pt t)) {g : ι × Ω → (ℕ → ℝ) → α}
    (hg : Measurable fun p : (ι × Ω) × (ℕ → ℝ) => g p.1 p.2) (O : ROracle X) (i : ι) :
    (fixedRead ν n hpt hg).olawF O i =
      (ν.prod O.seqLaw).map fun p => g (i, p.1) (fixedHistF O pt n (i, p.1) p.2) := by
  unfold Machine.olawF Machine.PF
  congr 1
  funext p
  have hfin : (fixedRead ν n hpt hg).trajF O ((fixedRead ν n hpt hg).init i p.1) p.2
      (fixedRead ν n hpt hg).bound = (n, ((i, p.1), fixedHistF O pt n (i, p.1) p.2)) :=
    fixedRead_finalF ν n hpt hg i p.1 p.2
  rw [hfin]

end Machine

/-- The law of the output of a schedule of `m` pairs against the oracle `O`: the image of the product of the pair laws
`ρ k ⊗ (O.P ⊗ O.P)` by the observations of the pairs and `G i`. -/
theorem olawF_pairRead {m : ℕ} (ρ : Fin m → Measure Ξ) [∀ k, IsProbabilityMeasure (ρ k)]
    {q : Fin 2 → ι × Ξ → X} (hq : ∀ a, Measurable (q a)) {G : ι → (Fin m → Ξ × (ℝ × ℝ)) → α}
    (hG : Measurable fun p : ι × (Fin m → Ξ × (ℝ × ℝ)) => G p.1 p.2) (O : ROracle X) (i : ι) :
    (pairRead ρ hq hG).olawF O i =
      (Measure.pi fun k => (ρ k).prod (O.P.prod O.P)).map fun u => G i fun k => pairEv O q i (u k) := by
  have hF2 : Measurable fun u : Fin m → Ξ × (O.Θ × O.Θ) => G i fun k => pairEv O q i (u k) :=
    hG.comp (measurable_const.prodMk (measurable_pi_iff.2 fun k =>
      (measurable_pairEv O hq i).comp (measurable_pi_apply k)))
  have hP : Measurable fun p : (Fin m → Ξ) × (ℕ → O.Θ) =>
      fun k : Fin m => (p.1 k, (p.2 (2 * k), p.2 (2 * k + 1))) :=
    measurable_pi_iff.2 fun k => ((measurable_pi_apply k).comp measurable_fst).prodMk
      (((measurable_pi_apply _).comp measurable_snd).prodMk ((measurable_pi_apply _).comp measurable_snd))
  unfold pairRead
  rw [Machine.olawF_fixedRead_eq]
  have hΦ : (fun p : (Fin m → Ξ) × (ℕ → O.Θ) =>
      G i (pairObs m p.1 (fixedHistF O (pairPt m q) (2 * m) (i, p.1) p.2))) =
      (fun u : Fin m → Ξ × (O.Θ × O.Θ) => G i fun k => pairEv O q i (u k)) ∘
        (fun p : (Fin m → Ξ) × (ℕ → O.Θ) => fun k : Fin m => (p.1 k, (p.2 (2 * k), p.2 (2 * k + 1)))) := by
    funext p
    simp only [Function.comp]
    congr 1
    funext k
    have h1 : 2 * (k : ℕ) < 2 * m := by omega
    have h2 : 2 * (k : ℕ) + 1 < 2 * m := by omega
    simp only [pairObs, fixedHistF, pairEv]
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2), pairPt_two_mul,
      pairPt_two_mul_add_one]
  dsimp only
  rw [hΦ, ← Measure.map_map hF2 hP, map_seed_pairs_seqLaw O ρ]

/-- The mean bill of a schedule of `m` pairs against the oracle `O`: the sum over the pairs of the mean bills of their
two plays, which do not depend on the oracle. -/
theorem ecostF_pairRead {m : ℕ} (ρ : Fin m → Measure Ξ) [∀ k, IsProbabilityMeasure (ρ k)]
    {q : Fin 2 → ι × Ξ → X} (hq : ∀ a, Measurable (q a)) {G : ι → (Fin m → Ξ × (ℝ × ℝ)) → α}
    (hG : Measurable fun p : ι × (Fin m → Ξ × (ℝ × ℝ)) => G p.1 p.2) (O : ROracle X) {b : X → ENNReal}
    (hb : Measurable b) (i : ι) :
    (pairRead ρ hq hG).ecostF O b i = ∑ k : Fin m, ∫⁻ ξ, (b (q 0 (i, ξ)) + b (q 1 (i, ξ))) ∂(ρ k) := by
  have hb0 : ∀ a, Measurable fun ξ : Ξ => b (q a (i, ξ)) := fun a =>
    hb.comp ((hq a).comp (measurable_const.prodMk measurable_id))
  have hsum : ∀ ω : Fin m → Ξ, ∑ t ∈ Finset.range (2 * m), b (pairPt m q t (i, ω)) =
      ∑ k : Fin m, (b (q 0 (i, ω k)) + b (q 1 (i, ω k))) := fun ω => by
    rw [pairF_sum_range_two_mul, ← Fin.sum_univ_eq_sum_range
      (fun k => b (pairPt m q (2 * k) (i, ω)) + b (pairPt m q (2 * k + 1) (i, ω))) m]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pairPt_two_mul, pairPt_two_mul_add_one]
  unfold pairRead
  rw [Machine.fixedRead_ecostF _ _ _ _ hb]
  simp_rw [hsum]
  rw [lintegral_finsetSum (f := fun k (ω : Fin m → Ξ) => b (q 0 (i, ω k)) + b (q 1 (i, ω k))) _
    fun k _ => ((hb0 0).add (hb0 1)).comp (measurable_pi_apply k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (measurePreserving_eval ρ k).lintegral_comp (f := fun ξ => b (q 0 (i, ξ)) + b (q 1 (i, ξ)))
    ((hb0 0).add (hb0 1))

end BcoDim.Lib.Bandit
