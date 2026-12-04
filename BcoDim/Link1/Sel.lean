/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Link1.Spec
public import BcoDim.Vendor.AdversarialBco.Poly.GaussConcProof
public import BcoDim.Anchor.Alone
public import Std.Tactic.BVDecide.Normalize.Prop

@[expose] public section

/-!
# Link 1, second phase: the selection of a cloud

The second phase of the link-1 machine: from the record `x` of the anchor's clouds (BcoDim/Link1/Run.lean), draw `k`
rounds `r_j` uniformly among the first `m + 1`, read the cloud of each `N` times at `μ + A W` with fresh Gaussian
vectors `W`, estimate its mean of `e = ext f` by the mean of the corrected reads `y + β(max(1, |x|))`, keep the round
of least estimate (`bestIdx`), and output its frame `(μ, A, S)` if it passes the check `OK`, else the frame `dflt`.
It is a machine with a fixed schedule of reads (`fixedRead`, BcoDim/Lib/Bandit/FixedRead.lean): `selMachine`.

* `ecostN_selMachine`: under any noise laws the expected bill is
  `Σ_{t < kN} (m+1)⁻¹ Σ_a E b(μ_a + A_a W)`, each read a uniform round and a fresh vector.
* `cloud_wsum_abs`: Hoeffding's bound for a sum of `Λ`-Lipschitz functions of independent standard Gaussian
  vectors, from the sharp Gaussian concentration of a Lipschitz function (BcoDim.Vendor.AdversarialBco,
  `hasSubgaussianMGF_sub_integral_of_lipschitz_sharp`) and Mathlib's `measure_sum_ge_le_of_iIndepFun`.
* if every candidate frame passes the check and has `‖A‖ ≤ Λ`, if at most half of the rounds
  have mean above `c₀ + h`, and if every frame of mean at most `c₀ + 2h` is in the measurable set `Good`, then the
  output leaves `Good` with probability at most `2^{-k} + k (2 e^{-N h²/(32 (5Λ/2)²)} + 2 e^{-N h²/32})`. Off the
  event where all `k` rounds are above `c₀ + h` and off the events where a cloud term or a noise term of an estimate
  exceeds `N h/4`, each estimate is within `h/2` of its mean, so the kept round has mean at most `c₀ + 2h`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim

open Anchor

namespace Link1

variable {D m : ℕ}

/-! ### The uniform law on the rounds -/

/-- The uniform law on `Fin (m + 1)`. -/
noncomputable def unifFin (m : ℕ) : Measure (Fin (m + 1)) := ((m + 1 : ℝ≥0∞)⁻¹) • Measure.count

instance (m : ℕ) : IsProbabilityMeasure (unifFin m) := by
  constructor
  rw [unifFin, smul_apply, Measure.count_univ, smul_eq_mul]
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.toENNReal_coe]
  push_cast
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

lemma lintegral_unifFin (G : Fin (m + 1) → ℝ≥0∞) : ∫⁻ a, G a ∂unifFin m = (m + 1 : ℝ≥0∞)⁻¹ * ∑ a, G a := by
  rw [unifFin, lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul]

lemma unifFin_apply_finset (s : Finset (Fin (m + 1))) : unifFin m (s : Set (Fin (m + 1))) = s.card / (m + 1) := by
  rw [unifFin, smul_apply, Measure.count_apply_finset, smul_eq_mul, ENNReal.div_eq_inv_mul]

/-! ### The selection machine -/

/-- The input of the selection: the point `v` of link 1 and the record of the anchor's clouds. -/
abbrev SelIn (D : ℕ) := Euc D × (ℕ → Alone.Tup D)

/-- The seed of the selection: the rounds of the candidates and the Gaussian vectors of the reads. -/
abbrev SelSeed (D m : ℕ) := (ℕ → Fin (m + 1)) × (ℕ → Euc D)

/-- The law of the seed: uniform rounds, standard Gaussian vectors, all independent. -/
noncomputable def selSeed (D m : ℕ) : Measure (SelSeed D m) :=
  (Measure.infinitePi fun _ : ℕ => unifFin m).prod (Measure.infinitePi fun _ : ℕ => gam D)

instance : IsProbabilityMeasure (selSeed D m) := by
  unfold selSeed
  infer_instance

/-- The tuple of candidate `j`: the record at its round. -/
def candT (q : SelIn D × SelSeed D m) (j : ℕ) : Alone.Tup D := q.1.2 (q.2.1 j : ℕ)

/-- The frame of a tuple. -/
def frOf (x : Alone.Tup D) : LinkFrame D := (x.1, x.2.1, x.2.2.1)

/-- The point of read `t`: `μ + A W_t` for the cloud of candidate `t / N`. -/
def selPt (N t : ℕ) (q : SelIn D × SelSeed D m) : Euc D :=
  (candT q (t / N)).1 + (candT q (t / N)).2.1 (q.2.2 t)

lemma measurable_candT (j : ℕ) : Measurable fun q : SelIn D × SelSeed D m => candT q j := by
  have h : Measurable fun p : (ℕ → Alone.Tup D) × Fin (m + 1) => p.1 (p.2 : ℕ) :=
    measurable_from_prod_countable_left fun a => measurable_pi_apply (a : ℕ)
  exact h.comp (measurable_fst.snd.prodMk ((measurable_pi_apply j).comp measurable_snd.fst))

lemma measurable_frOf : Measurable (frOf (D := D)) :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)

lemma measurable_selPt (N t : ℕ) : Measurable (selPt (D := D) (m := m) N t) := by
  have hc := measurable_candT (D := D) (m := m) (t / N)
  exact hc.fst.add ((continuous_fst.clm_apply continuous_snd).measurable.comp
    (hc.snd.fst.prodMk ((measurable_pi_apply t).comp measurable_snd.snd)))

/-- The estimate of candidate `j` from the history `H`: the mean of its `N` corrected reads. -/
noncomputable def selEst (N : ℕ) (q : SelIn D × SelSeed D m) (H : ℕ → ℝ) (j : ℕ) : ℝ :=
  (∑ r ∈ range N, (H (j * N + r) + betaR (max 1 ‖selPt N (j * N + r) q‖))) / N

/-- The first index of least value among `0, …, j`. -/
noncomputable def bestIdx (e : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if e (j + 1) < e (bestIdx e j) then j + 1 else bestIdx e j

lemma bestIdx_le (e : ℕ → ℝ) : ∀ j, bestIdx e j ≤ j
  | 0 => le_rfl
  | j + 1 => by
    simp only [bestIdx]
    split_ifs
    · exact le_rfl
    · exact (bestIdx_le e j).trans (Nat.le_succ j)

lemma bestIdx_min (e : ℕ → ℝ) : ∀ j, ∀ i ≤ j, e (bestIdx e j) ≤ e i
  | 0, i, hi => by
    rw [Nat.le_zero.1 hi]
    exact le_rfl
  | j + 1, i, hi => by
    have ih := bestIdx_min e j
    simp only [bestIdx]
    rcases Nat.le_succ_iff.1 hi with hi | rfl
    · split_ifs with h
      · exact h.le.trans (ih i hi)
      · exact ih i hi
    · split_ifs with h
      · exact le_rfl
      · exact not_lt.1 h

lemma measurable_bestIdx : ∀ j, Measurable fun e : ℕ → ℝ => bestIdx e j
  | 0 => measurable_const
  | j + 1 => by
    have ih := measurable_bestIdx j
    have hev : Measurable fun e : ℕ → ℝ => e (bestIdx e j) :=
      (measurable_from_prod_countable_left (f := fun p : (ℕ → ℝ) × ℕ => p.1 p.2)
        fun n => measurable_pi_apply n).comp (measurable_id.prodMk ih)
    show Measurable fun e : ℕ → ℝ => if e (j + 1) < e (bestIdx e j) then j + 1 else bestIdx e j
    exact Measurable.ite (measurableSet_lt (measurable_pi_apply _) hev) measurable_const ih

/-- The output: the frame of the candidate of least estimate if it passes the check `OK`, else `dflt`. -/
noncomputable def selOut (OK : Set (LinkFrame D)) (dflt : LinkFrame D) (N k : ℕ) (q : SelIn D × SelSeed D m)
    (H : ℕ → ℝ) : LinkFrame D := by
  classical
  exact if frOf (candT q (bestIdx (selEst N q H) (k - 1))) ∈ OK then frOf (candT q (bestIdx (selEst N q H) (k - 1)))
    else dflt

lemma measurable_selOut {OK : Set (LinkFrame D)} (hOK : MeasurableSet OK) (dflt : LinkFrame D) (N k : ℕ) :
    Measurable fun p : (SelIn D × SelSeed D m) × (ℕ → ℝ) => selOut OK dflt N k p.1 p.2 := by
  classical
  have hE : Measurable fun p : (SelIn D × SelSeed D m) × (ℕ → ℝ) => selEst N p.1 p.2 := by
    have hx : ∀ t, Measurable fun p : (SelIn D × SelSeed D m) × (ℕ → ℝ) => max (1 : ℝ) ‖selPt N t p.1‖ :=
      fun t => measurable_const.max ((measurable_selPt N t).comp measurable_fst).norm
    refine measurable_pi_iff.2 fun j => ?_
    refine (Finset.measurable_sum _ fun r _ => ?_).div_const _
    exact ((measurable_pi_apply _).comp measurable_snd).add (measurable_betaR.comp (hx _))
  have hI : Measurable fun p : (SelIn D × SelSeed D m) × (ℕ → ℝ) => bestIdx (selEst N p.1 p.2) (k - 1) :=
    (measurable_bestIdx (k - 1)).comp hE
  have hC : Measurable fun p : (SelIn D × SelSeed D m) × (ℕ → ℝ) =>
      frOf (candT p.1 (bestIdx (selEst N p.1 p.2) (k - 1))) :=
    measurable_frOf.comp ((measurable_from_prod_countable_left
      (f := fun q : (SelIn D × SelSeed D m) × ℕ => candT q.1 q.2) fun n => measurable_candT n).comp
        (measurable_fst.prodMk hI))
  unfold selOut
  exact Measurable.ite (hC hOK) hC measurable_const

lemma selOut_mem {OK : Set (LinkFrame D)} {dflt : LinkFrame D} (hd : dflt ∈ OK) (N k : ℕ)
    (q : SelIn D × SelSeed D m) (H : ℕ → ℝ) : selOut OK dflt N k q H ∈ OK := by
  unfold selOut
  split_ifs with h
  · exact h
  · exact hd

/-- **The selection machine**: `k N` reads at the clouds of `k` uniform rounds among the first `m + 1`, then the
frame of least estimate, checked against `OK`. -/
noncomputable def selMachine (OK : Set (LinkFrame D)) (hOK : MeasurableSet OK) (dflt : LinkFrame D) (m N k : ℕ) :
    Machine (Euc D) (SelIn D) (LinkFrame D) :=
  fixedRead (selSeed D m) (k * N) (pt := selPt N) (measurable_selPt N) (g := selOut OK dflt N k)
    (measurable_selOut hOK dflt N k)

variable {OK : Set (LinkFrame D)} {hOK : MeasurableSet OK} {dflt : LinkFrame D} {N k : ℕ}

/-- Every output passes the check, once the frame `dflt` does. -/
lemma selMachine_out_mem (hd : dflt ∈ OK) (s : (selMachine OK hOK dflt m N k).S) :
    (selMachine OK hOK dflt m N k).out s ∈ OK :=
  selOut_mem hd N k _ _

/-! ### The bill -/

/-- The bill of a read: a uniform round, a fresh Gaussian vector. -/
lemma lintegral_selPt {b : Euc D → ℝ≥0∞} (hb : Measurable b) (i : SelIn D) (t : ℕ) :
    ∫⁻ ω, b (selPt N t (i, ω)) ∂selSeed D m =
      (m + 1 : ℝ≥0∞)⁻¹ * ∑ a : Fin (m + 1), ∫⁻ w, b ((i.2 a).1 + (i.2 a).2.1 w) ∂gam D := by
  have hG : ∀ a : Fin (m + 1), Measurable fun w : Euc D => b ((i.2 a).1 + (i.2 a).2.1 w) := fun a =>
    hb.comp (measurable_const.add (i.2 a).2.1.continuous.measurable)
  have hm : Measurable fun ω : SelSeed D m => b (selPt N t (i, ω)) :=
    hb.comp ((measurable_selPt N t).comp (measurable_const.prodMk measurable_id))
  rw [selSeed, lintegral_prod _ hm.aemeasurable]
  have hin : ∀ r : ℕ → Fin (m + 1), ∫⁻ W, b (selPt N t (i, (r, W))) ∂(Measure.infinitePi fun _ : ℕ => gam D) =
      ∫⁻ w, b ((i.2 (r (t / N))).1 + (i.2 (r (t / N))).2.1 w) ∂gam D := by
    intro r
    have h := lintegral_map (μ := Measure.infinitePi fun _ : ℕ => gam D) (hG (r (t / N))) (measurable_pi_apply t)
    rw [Measure.infinitePi_map_eval] at h
    rw [h]
    rfl
  simp_rw [hin]
  have hK : Measurable fun a : Fin (m + 1) => ∫⁻ w, b ((i.2 a).1 + (i.2 a).2.1 w) ∂gam D :=
    measurable_of_countable _
  have h2 := lintegral_map (μ := Measure.infinitePi fun _ : ℕ => unifFin m) hK (measurable_pi_apply (t / N))
  rw [Measure.infinitePi_map_eval] at h2
  rw [← lintegral_unifFin, h2]

/-- The expected bill of the selection under the noise laws `nz`: the same sum, since its reads are fixed. -/
lemma ecostN_selMachine {nz : NoiseSeq} {ℓ : Euc D → ℝ} {b : Euc D → ℝ≥0∞} (hb : Measurable b) (i : SelIn D) :
    (selMachine OK hOK dflt m N k).ecostN nz ℓ b i =
      ∑ _t ∈ range (k * N), (m + 1 : ℝ≥0∞)⁻¹ * ∑ a : Fin (m + 1), ∫⁻ w, b ((i.2 a).1 + (i.2 a).2.1 w) ∂gam D := by
  unfold selMachine
  rw [Machine.fixedRead_ecostN _ _ _ _ hb, lintegral_finsetSum (range (k * N))
    (f := fun t (ω : SelSeed D m) => b (selPt N t (i, ω)))
    fun t _ => hb.comp ((measurable_selPt N t).comp (measurable_const.prodMk measurable_id))]
  exact Finset.sum_congr rfl fun t _ => lintegral_selPt hb i t

/-! ### Concentration of the reads -/

/-- Hoeffding's bound for a sum of `Λ`-Lipschitz functions of independent standard Gaussian vectors, one side. -/
lemma cloud_wsum_ge {G : ℕ → Euc D → ℝ} {Λ : ℝ≥0} (hG : ∀ t, LipschitzWith Λ (G t)) (s : Finset ℕ) {r : ℝ}
    (hr : 0 ≤ r) :
    (Measure.infinitePi fun _ : ℕ => gam D) {W | r ≤ ∑ t ∈ s, (G t (W t) - ∫ w, G t w ∂gam D)} ≤
      ENNReal.ofReal (exp (-r ^ 2 / (2 * (s.card * (Λ : ℝ) ^ 2)))) := by
  set μW := Measure.infinitePi fun _ : ℕ => gam D
  have hind : iIndepFun (fun t (W : ℕ → Euc D) => G t (W t) - ∫ w, G t w ∂gam D) μW :=
    iIndepFun_infinitePi (P := fun _ : ℕ => gam D) (X := fun t w => G t w - ∫ w', G t w' ∂gam D)
      fun t => (hG t).continuous.measurable.sub_const _
  have hsub : ∀ t ∈ s, HasSubgaussianMGF (fun W : ℕ → Euc D => G t (W t) - ∫ w, G t w ∂gam D) (Λ ^ 2) μW := by
    intro t _
    have h := BcoDim.Vendor.AdversarialBco.Poly.GConc.hasSubgaussianMGF_sub_integral_of_lipschitz_sharp (hG t)
    have h' : HasSubgaussianMGF (fun w => G t w - ∫ w', G t w' ∂gam D) (Λ ^ 2) (μW.map fun W => W t) := by
      rw [Measure.infinitePi_map_eval]
      exact h
    exact HasSubgaussianMGF.of_map (X := fun w => G t w - ∫ w', G t w' ∂gam D) (Y := fun W : ℕ → Euc D => W t)
      (measurable_pi_apply t).aemeasurable h'
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsub hr
  have hc : ((∑ _t ∈ s, Λ ^ 2 : ℝ≥0) : ℝ) = s.card * (Λ : ℝ) ^ 2 := by
    rw [NNReal.coe_sum, Finset.sum_const, nsmul_eq_mul, NNReal.coe_pow]
  rw [← ENNReal.ofReal_toReal (measure_ne_top μW _)]
  refine ENNReal.ofReal_le_ofReal (h.trans (le_of_eq ?_))
  rw [hc]

/-- Hoeffding's bound for a sum of `Λ`-Lipschitz functions of independent standard Gaussian vectors. -/
lemma cloud_wsum_abs {G : ℕ → Euc D → ℝ} {Λ : ℝ≥0} (hG : ∀ t, LipschitzWith Λ (G t)) (s : Finset ℕ) {r : ℝ}
    (hr : 0 ≤ r) :
    (Measure.infinitePi fun _ : ℕ => gam D) {W | r ≤ |∑ t ∈ s, (G t (W t) - ∫ w, G t w ∂gam D)|} ≤
      2 * ENNReal.ofReal (exp (-r ^ 2 / (2 * (s.card * (Λ : ℝ) ^ 2)))) := by
  have hG' : ∀ t, LipschitzWith Λ (fun w => -G t w) := fun t => lipschitzWith_neg_iff.2 (hG t)
  have hneg := cloud_wsum_ge hG' s hr
  have e : ∀ W : ℕ → Euc D, ∑ t ∈ s, (-G t (W t) - ∫ w, -G t w ∂gam D) =
      -∑ t ∈ s, (G t (W t) - ∫ w, G t w ∂gam D) := fun W => by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [integral_neg]
    ring
  simp_rw [e] at hneg
  calc (Measure.infinitePi fun _ : ℕ => gam D) {W | r ≤ |∑ t ∈ s, (G t (W t) - ∫ w, G t w ∂gam D)|}
      ≤ (Measure.infinitePi fun _ : ℕ => gam D) ({W | r ≤ ∑ t ∈ s, (G t (W t) - ∫ w, G t w ∂gam D)} ∪
          {W | r ≤ -∑ t ∈ s, (G t (W t) - ∫ w, G t w ∂gam D)}) := by
        refine measure_mono fun W hW => ?_
        change r ≤ |_| at hW
        rcases le_abs'.1 hW with h | h
        · right
          show r ≤ -_
          linarith
        · left
          exact h
    _ ≤ _ := (measure_union_le _ _).trans (by rw [two_mul]; exact add_le_add (cloud_wsum_ge hG s hr) hneg)

end Link1

end BcoDim
