/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.FixedReadLaw
public import BcoDim.Lib.Bandit.NoisePair
public import BcoDim.Lib.Bandit.N3.Calculus

/-!
# A fixed schedule of reads in pairs

`pairRead ρ q G`: from the input `i` and `m` independent seeds `ω k ~ ρ k`, the machine reads the pair `k` at the two
points `q 0 (i, ω k)` and `q 1 (i, ω k)` (plays `2k` and `2k + 1`) and outputs `G i` of the `m` triples
`(ω k, (H (2k), H (2k + 1)))` of seeds and observations. Under the noise laws `N` the triples are independent, the
triple `k` with the law of `(ξ, (φ (q 0 (i, ξ)) + z₀, φ (q 1 (i, ξ)) + z₁))` under `ρ k ⊗ (N (2k) ⊗ N (2k + 1))`
(`olawN_pairRead`); the mean bill is the sum over the pairs of the mean bills of their two plays (`ecostN_pairRead`).
The tests of the origin and the tilt are such schedules, with one estimate or one difference a pair.
-/

@[expose] public section

open MeasureTheory

namespace BcoDim.Lib.Bandit

variable {X ι α Ξ : Type} [MeasurableSpace X] [Inhabited X] [MeasurableSpace ι] [MeasurableSpace α]
  [MeasurableSpace Ξ]

/-- The play `t` of a schedule of `m` pairs: the read `t % 2` of the pair `t / 2`. -/
noncomputable def pairPt (m : ℕ) (q : Fin 2 → ι × Ξ → X) (t : ℕ) (p : ι × (Fin m → Ξ)) : X :=
  if h : t / 2 < m then q ⟨t % 2, Nat.mod_lt _ (by norm_num)⟩ (p.1, p.2 ⟨t / 2, h⟩) else default

lemma measurable_pairPt (m : ℕ) {q : Fin 2 → ι × Ξ → X} (hq : ∀ a, Measurable (q a)) (t : ℕ) :
    Measurable (pairPt m q t) := by
  unfold pairPt
  split_ifs with h
  · exact (hq _).comp (measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd))
  · exact measurable_const

/-- The seeds and the observations of the pairs. -/
def pairObs (m : ℕ) (ω : Fin m → Ξ) (H : ℕ → ℝ) : Fin m → Ξ × (ℝ × ℝ) :=
  fun k => (ω k, (H (2 * k), H (2 * k + 1)))

lemma measurable_pairObs (m : ℕ) :
    Measurable fun p : (Fin m → Ξ) × (ℕ → ℝ) => pairObs m p.1 p.2 :=
  measurable_pi_iff.2 fun k => ((measurable_pi_apply k).comp measurable_fst).prodMk
    (((measurable_pi_apply _).comp measurable_snd).prodMk ((measurable_pi_apply _).comp measurable_snd))

/-- The schedule of `m` pairs of reads with the seeds `ρ k`, output `G i` of the seeds and observations. -/
noncomputable def pairRead {m : ℕ} (ρ : Fin m → Measure Ξ) [∀ k, IsProbabilityMeasure (ρ k)]
    {q : Fin 2 → ι × Ξ → X} (hq : ∀ a, Measurable (q a)) {G : ι → (Fin m → Ξ × (ℝ × ℝ)) → α}
    (hG : Measurable fun p : ι × (Fin m → Ξ × (ℝ × ℝ)) => G p.1 p.2) : Machine X ι α :=
  fixedRead (Measure.pi ρ) (2 * m) (measurable_pairPt m hq)
    (g := fun p H => G p.1 (pairObs m p.2 H))
    (hG.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_pairObs m).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))

lemma pairRead_bound {m : ℕ} (ρ : Fin m → Measure Ξ) [∀ k, IsProbabilityMeasure (ρ k)]
    {q : Fin 2 → ι × Ξ → X} (hq : ∀ a, Measurable (q a)) {G : ι → (Fin m → Ξ × (ℝ × ℝ)) → α}
    (hG : Measurable fun p : ι × (Fin m → Ξ × (ℝ × ℝ)) => G p.1 p.2) : (pairRead ρ hq hG).bound = 2 * m := by
  simp [pairRead]

/-- The observation of a pair from its seed and its two noises. -/
def pairNoisy (φ : X → ℝ) (q : Fin 2 → ι × Ξ → X) (i : ι) (u : Ξ × (ℝ × ℝ)) : Ξ × (ℝ × ℝ) :=
  (u.1, (φ (q 0 (i, u.1)) + u.2.1, φ (q 1 (i, u.1)) + u.2.2))

omit [Inhabited X] in
lemma measurable_pairNoisy {φ : X → ℝ} (hφ : Measurable φ) {q : Fin 2 → ι × Ξ → X} (hq : ∀ a, Measurable (q a))
    (i : ι) : Measurable (pairNoisy φ q i) :=
  measurable_fst.prodMk ((hφ.comp ((hq 0).comp (measurable_const.prodMk measurable_fst))).add
    (measurable_fst.comp measurable_snd) |>.prodMk ((hφ.comp ((hq 1).comp (measurable_const.prodMk measurable_fst))).add
      (measurable_snd.comp measurable_snd)))

omit [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace Ξ] in
lemma pairPt_two_mul {m : ℕ} (q : Fin 2 → ι × Ξ → X) (k : Fin m) (p : ι × (Fin m → Ξ)) :
    pairPt m q (2 * k) p = q 0 (p.1, p.2 k) := by
  have h : 2 * (k : ℕ) / 2 < m := by omega
  unfold pairPt
  rw [dite_eq_left_of_eq_true (eq_true h)]
  have e1 : (⟨2 * (k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = 0 := Fin.ext (show 2 * (k : ℕ) % 2 = 0 by omega)
  have e2 : (⟨2 * (k : ℕ) / 2, h⟩ : Fin m) = k := Fin.ext (show 2 * (k : ℕ) / 2 = k by omega)
  rw [e1, e2]

omit [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace Ξ] in
lemma pairPt_two_mul_add_one {m : ℕ} (q : Fin 2 → ι × Ξ → X) (k : Fin m) (p : ι × (Fin m → Ξ)) :
    pairPt m q (2 * k + 1) p = q 1 (p.1, p.2 k) := by
  have h : (2 * (k : ℕ) + 1) / 2 < m := by omega
  unfold pairPt
  rw [dite_eq_left_of_eq_true (eq_true h)]
  have e1 : (⟨(2 * (k : ℕ) + 1) % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = 1 := Fin.ext (show (2 * (k : ℕ) + 1) % 2 = 1 by omega)
  have e2 : (⟨(2 * (k : ℕ) + 1) / 2, h⟩ : Fin m) = k := Fin.ext (show (2 * (k : ℕ) + 1) / 2 = k by omega)
  rw [e1, e2]

/-- The law of the output of a schedule of pairs: the image of the product of the laws
`ρ k ⊗ (N (2k) ⊗ N (2k + 1))` by the observations and `G i`. -/
theorem olawN_pairRead {m : ℕ} (ρ : Fin m → Measure Ξ) [∀ k, IsProbabilityMeasure (ρ k)]
    {q : Fin 2 → ι × Ξ → X} (hq : ∀ a, Measurable (q a)) {G : ι → (Fin m → Ξ × (ℝ × ℝ)) → α}
    (hG : Measurable fun p : ι × (Fin m → Ξ × (ℝ × ℝ)) => G p.1 p.2) (N : NoiseSeq) {φ : X → ℝ}
    (hφ : Measurable φ) (i : ι) :
    (pairRead ρ hq hG).olawN N φ i =
      (Measure.pi fun k => (ρ k).prod ((N (2 * k) : Measure ℝ).prod (N (2 * k + 1) : Measure ℝ))).map
        fun u => G i fun k => pairNoisy φ q i (u k) := by
  have hGi : Measurable fun u : Fin m → Ξ × (ℝ × ℝ) => G i fun k => pairNoisy φ q i (u k) :=
    hG.comp (measurable_const.prodMk (measurable_pi_iff.2 fun k =>
      (measurable_pairNoisy hφ hq i).comp (measurable_pi_apply k)))
  have hP : Measurable fun p : (Fin m → Ξ) × (ℕ → ℝ) => fun k : Fin m => (p.1 k, (p.2 (2 * k), p.2 (2 * k + 1))) :=
    measurable_pi_iff.2 fun k => ((measurable_pi_apply k).comp measurable_fst).prodMk
      (((measurable_pi_apply _).comp measurable_snd).prodMk ((measurable_pi_apply _).comp measurable_snd))
  unfold pairRead
  rw [Machine.olawN_fixedRead, ← map_seed_pairs_noiseOf ρ N, Measure.map_map hGi hP]
  congr 1
  funext p
  simp only [Function.comp]
  congr 1
  funext k
  simp only [pairObs, fixedHist, pairNoisy]
  have h1 : 2 * (k : ℕ) < 2 * m := by omega
  have h2 : 2 * (k : ℕ) + 1 < 2 * m := by omega
  rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2), pairPt_two_mul, pairPt_two_mul_add_one]


private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ m : ℕ, ∑ t ∈ Finset.range (2 * m), f t = ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1))
  | 0 => by simp
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_range_two_mul f m, Finset.sum_range_succ, add_assoc]

/-- The mean bill of a schedule of pairs: the sum over the pairs of the mean bills of their two plays. -/
theorem ecostN_pairRead {m : ℕ} (ρ : Fin m → Measure Ξ) [∀ k, IsProbabilityMeasure (ρ k)]
    {q : Fin 2 → ι × Ξ → X} (hq : ∀ a, Measurable (q a)) {G : ι → (Fin m → Ξ × (ℝ × ℝ)) → α}
    (hG : Measurable fun p : ι × (Fin m → Ξ × (ℝ × ℝ)) => G p.1 p.2) (N : NoiseSeq) (φ : X → ℝ)
    {b : X → ENNReal} (hb : Measurable b) (i : ι) :
    (pairRead ρ hq hG).ecostN N φ b i = ∑ k : Fin m, ∫⁻ ξ, (b (q 0 (i, ξ)) + b (q 1 (i, ξ))) ∂(ρ k) := by
  have hb0 : ∀ a, Measurable fun ξ : Ξ => b (q a (i, ξ)) := fun a =>
    hb.comp ((hq a).comp (measurable_const.prodMk measurable_id))
  have hsum : ∀ ω : Fin m → Ξ, ∑ t ∈ Finset.range (2 * m), b (pairPt m q t (i, ω)) =
      ∑ k : Fin m, (b (q 0 (i, ω k)) + b (q 1 (i, ω k))) := fun ω => by
    rw [sum_range_two_mul, ← Fin.sum_univ_eq_sum_range
      (fun k => b (pairPt m q (2 * k) (i, ω)) + b (pairPt m q (2 * k + 1) (i, ω))) m]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pairPt_two_mul, pairPt_two_mul_add_one]
  unfold pairRead
  rw [Machine.fixedRead_ecostN _ _ _ _ hb]
  simp_rw [hsum]
  rw [lintegral_finsetSum (f := fun k (ω : Fin m → Ξ) => b (q 0 (i, ω k)) + b (q 1 (i, ω k))) _
    fun k _ => ((hb0 0).add (hb0 1)).comp (measurable_pi_apply k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (measurePreserving_eval ρ k).lintegral_comp (f := fun ξ => b (q 0 (i, ξ)) + b (q 1 (i, ξ)))
    ((hb0 0).add (hb0 1))

end BcoDim.Lib.Bandit
