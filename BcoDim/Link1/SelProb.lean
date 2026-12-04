/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Link1.Sel
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

/-!
# Link 1, second phase: the probability that the selection misses

`selMachine_olawN_bad`: for the selection machine of BcoDim/Link1/Sel.lean read on `physOracle f`, `f ∈ LossB D`, from an
input whose candidate frames all pass the check `OK` and have `‖A‖ ≤ Λ`, if at most half of the rounds have a cloud
mean `F_a = E e(μ_a + A_a W)` above `c₀ + h` and every frame of mean at most `c₀ + 2h` lies in the measurable set
`Good`, the output leaves `Good` with probability at most
`2^{-k} + k (2 exp(-(N h/4)²/(2 N (5Λ/2)²)) + 2 exp(-(N h/4)²/(2 N)))`.

The events (`selE1`, `selEW`, `selEz`): all `k` drawn rounds have mean above `c₀ + h`; the cloud term
`Σ_r (e(μ_a + A_a W_{jN+r}) - F_a)` of candidate `j` reaches `N h/4` in absolute value; its noise term
`Σ_r z_{jN+r}` does. Off them every estimate is within `h/2` of its mean (`selEst_eq`, `selPt_block`), so the
candidate of least estimate has mean at most `c₀ + 2h` (`selOut_mem_good`). The first event has probability at
most `2^{-k}` (independent uniform rounds, `Measure.infinitePi_pi`), the second at most
`2 exp(-(N h/4)²/(2 N (5Λ/2)²))` by `cloud_wsum_abs` (`e(μ + A ·)` is `(5/2) Λ`-Lipschitz), the third at most
`2 exp(-(N h/4)²/(2 N))` by `noiseOf_wsum_abs` (BcoDim/Lib/Bandit/N3/Moments.lean), under any noise laws of the class N3.
The version at the standard Gaussian noise is the instance of this statement.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim

open Anchor

namespace Link1

variable {D m N k : ℕ}

/-! ### The estimates on a block of reads -/

/-- The loss on the cloud of round `a` of the record: `w ↦ e(μ_a + A_a w)`. -/
noncomputable def cloudG (f : Euc D → ℝ) (i : SelIn D) (a : ℕ) (w : Euc D) : ℝ :=
  ext f ((i.2 a).1 + (i.2 a).2.1 w)

/-- The mean of the loss on the cloud of round `a`. -/
noncomputable def cloudF (f : Euc D → ℝ) (i : SelIn D) (a : ℕ) : ℝ := ∫ w, cloudG f i a w ∂gam D

lemma div_block {j r : ℕ} (hN : 0 < N) (hr : r < N) : (j * N + r) / N = j := by
  rw [Nat.add_comm, Nat.add_mul_div_right r j hN, Nat.div_eq_of_lt hr, zero_add]

lemma selPt_block {j r : ℕ} (hN : 0 < N) (hr : r < N) (q : SelIn D × SelSeed D m) :
    selPt N (j * N + r) q = (candT q j).1 + (candT q j).2.1 (q.2.2 (j * N + r)) := by
  simp only [selPt, div_block hN hr]

lemma selEst_eq {f : Euc D → ℝ} (hN : 0 < N) {j : ℕ} (hj : j < k) (i : SelIn D) (ω : SelSeed D m)
    (z : ℕ → ℝ) :
    selEst N (i, ω) (fixedHist (physOracle f) (selPt N) (k * N) (i, ω) z) j =
      (∑ r ∈ range N, (cloudG f i (ω.1 j) (ω.2 (j * N + r)) + z (j * N + r))) / N := by
  unfold selEst
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' := Finset.mem_range.1 hr
  have hlt : j * N + r < k * N := by
    calc j * N + r < j * N + N := by omega
      _ = (j + 1) * N := by ring
      _ ≤ k * N := Nat.mul_le_mul_right _ hj
  simp only [fixedHist, hlt, ↓reduceIte]
  rw [selPt_block hN hr']
  unfold cloudG Bandit.ext physOracle candT
  ring

/-! ### The events and the deterministic core -/

/-- All `k` drawn rounds have mean above `c₀ + h`. -/
def selE1 (f : Euc D → ℝ) (i : SelIn D) (c0 h : ℝ) (k : ℕ) : Set (SelSeed D m) :=
  {ω | ∀ j < k, c0 + h < cloudF f i (ω.1 j)}

/-- The cloud term of candidate `j` reaches `N h/4`. -/
def selEW (f : Euc D → ℝ) (i : SelIn D) (N : ℕ) (h : ℝ) (j : ℕ) : Set (SelSeed D m) :=
  {ω | N * h / 4 ≤ |∑ r ∈ range N, (cloudG f i (ω.1 j) (ω.2 (j * N + r)) - cloudF f i (ω.1 j))|}

/-- The noise term of candidate `j` reaches `N h/4`. -/
def selEz (N : ℕ) (h : ℝ) (j : ℕ) : Set (ℕ → ℝ) := {z | N * h / 4 ≤ |∑ r ∈ range N, z (j * N + r)|}

variable {OK : Set (LinkFrame D)} {dflt : LinkFrame D} {f : Euc D → ℝ} {i : SelIn D} {c0 h : ℝ}

/-- Off the three events, each estimate is within `h/2` of its mean. -/
lemma selEst_close (hN : 0 < N) {j : ℕ} (hj : j < k) (ω : SelSeed D m) (z : ℕ → ℝ) (hW : ω ∉ selEW f i N h j)
    (hz : z ∉ selEz N h j) :
    |selEst N (i, ω) (fixedHist (physOracle f) (selPt N) (k * N) (i, ω) z) j - cloudF f i (ω.1 j)| < h / 2 := by
  rw [selEst_eq hN hj]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hW' : |∑ r ∈ range N, (cloudG f i (ω.1 j) (ω.2 (j * N + r)) - cloudF f i (ω.1 j))| < N * h / 4 :=
    not_le.1 hW
  have hz' : |∑ r ∈ range N, z (j * N + r)| < N * h / 4 := not_le.1 hz
  have e : (∑ r ∈ range N, (cloudG f i (ω.1 j) (ω.2 (j * N + r)) + z (j * N + r))) / N - cloudF f i (ω.1 j) =
      ((∑ r ∈ range N, (cloudG f i (ω.1 j) (ω.2 (j * N + r)) - cloudF f i (ω.1 j))) +
        ∑ r ∈ range N, z (j * N + r)) / N := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
    ring
  rw [e, abs_div, abs_of_pos hN', div_lt_iff₀ hN']
  calc |(∑ r ∈ range N, (cloudG f i (ω.1 j) (ω.2 (j * N + r)) - cloudF f i (ω.1 j))) +
        ∑ r ∈ range N, z (j * N + r)|
      ≤ |∑ r ∈ range N, (cloudG f i (ω.1 j) (ω.2 (j * N + r)) - cloudF f i (ω.1 j))| +
          |∑ r ∈ range N, z (j * N + r)| := abs_add_le _ _
    _ < N * h / 4 + N * h / 4 := add_lt_add hW' hz'
    _ = h / 2 * N := by ring

/-- Off the three events the selection outputs a frame of `Good`. -/
lemma selOut_mem_good (hN : 0 < N) (hk : 0 < k) {Good : Set (LinkFrame D)}
    (hcandOK : ∀ a : Fin (m + 1), frOf (i.2 a) ∈ OK)
    (hgood : ∀ a : Fin (m + 1), cloudF f i a ≤ c0 + 2 * h → frOf (i.2 a) ∈ Good)
    (ω : SelSeed D m) (z : ℕ → ℝ) (h1 : ω ∉ selE1 f i c0 h k)
    (h2 : ∀ j < k, ω ∉ selEW f i N h j ∧ z ∉ selEz N h j) :
    selOut OK dflt N k (i, ω) (fixedHist (physOracle f) (selPt N) (k * N) (i, ω) z) ∈ Good := by
  set est := selEst N (i, ω) (fixedHist (physOracle f) (selPt N) (k * N) (i, ω) z) with hest
  have hclose : ∀ j < k, |est j - cloudF f i (ω.1 j)| < h / 2 := fun j hj =>
    selEst_close hN hj ω z (h2 j hj).1 (h2 j hj).2
  obtain ⟨j₀, hj₀, hF₀⟩ : ∃ j < k, cloudF f i (ω.1 j) ≤ c0 + h := by
    by_contra hne
    push Not at hne
    exact h1 hne
  set js := bestIdx est (k - 1) with hjs
  have hjs_lt : js < k := lt_of_le_of_lt (bestIdx_le est (k - 1)) (by omega)
  have hmin : est js ≤ est j₀ := bestIdx_min est (k - 1) j₀ (by omega)
  have c1 := abs_lt.1 (hclose js hjs_lt)
  have c2 := abs_lt.1 (hclose j₀ hj₀)
  have hFs : cloudF f i (ω.1 js) ≤ c0 + 2 * h := by linarith
  have hcand : candT (i, ω) js = i.2 (ω.1 js) := rfl
  unfold selOut
  rw [← hest, ← hjs, hcand, ite_eq_left (hcandOK (ω.1 js))]
  exact hgood (ω.1 js) hFs

/-- The indicator of a miss is at most the sum of the indicators of the three events. -/
lemma indicator_miss_le (hN : 0 < N) (hk : 0 < k) {Good : Set (LinkFrame D)}
    (hcandOK : ∀ a : Fin (m + 1), frOf (i.2 a) ∈ OK)
    (hgood : ∀ a : Fin (m + 1), cloudF f i a ≤ c0 + 2 * h → frOf (i.2 a) ∈ Good) (ω : SelSeed D m) (z : ℕ → ℝ) :
    (Goodᶜ).indicator 1 (selOut OK dflt N k (i, ω) (fixedHist (physOracle f) (selPt N) (k * N) (i, ω) z)) ≤
      (selE1 f i c0 h k).indicator (1 : SelSeed D m → ℝ≥0∞) ω +
        ∑ j ∈ range k, ((selEW f i N h j).indicator (1 : SelSeed D m → ℝ≥0∞) ω +
          (selEz N h j).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) z) := by
  by_cases hg : selOut OK dflt N k (i, ω) (fixedHist (physOracle f) (selPt N) (k * N) (i, ω) z) ∈ Good
  · rw [Set.indicator_of_notMem (show _ ∉ Goodᶜ from fun h => h hg)]
    exact zero_le
  · rw [Set.indicator_of_mem (show _ ∈ Goodᶜ from hg), Pi.one_apply]
    by_cases hE1 : ω ∈ selE1 f i c0 h k
    · rw [Set.indicator_of_mem hE1, Pi.one_apply]
      exact le_self_add
    · obtain ⟨j, hj, hj'⟩ : ∃ j ∈ range k, ω ∈ selEW f i N h j ∨ z ∈ selEz N h j := by
        by_contra hne
        push Not at hne
        exact hg (selOut_mem_good hN hk hcandOK hgood ω z hE1 fun j hj => hne j (Finset.mem_range.2 hj))
      refine le_add_left (le_trans ?_ (Finset.single_le_sum (f := fun j =>
        (selEW f i N h j).indicator (1 : SelSeed D m → ℝ≥0∞) ω +
          (selEz N h j).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) z) (fun _ _ => zero_le) hj))
      rcases hj' with h' | h'
      · show (1 : ℝ≥0∞) ≤ (selEW f i N h j).indicator 1 ω + (selEz N h j).indicator 1 z
        rw [Set.indicator_of_mem h', Pi.one_apply]
        exact le_self_add
      · show (1 : ℝ≥0∞) ≤ (selEW f i N h j).indicator 1 ω + (selEz N h j).indicator 1 z
        rw [Set.indicator_of_mem h' (1 : (ℕ → ℝ) → ℝ≥0∞), Pi.one_apply]
        exact le_add_self

/-! ### Measurability of the events -/

lemma measurable_cloudF_comp (j : ℕ) : Measurable fun ω : SelSeed D m => cloudF f i (ω.1 j) :=
  (measurable_of_countable (fun a : Fin (m + 1) => cloudF f i a)).comp ((measurable_pi_apply j).comp measurable_fst)

lemma measurableSet_selE1 : MeasurableSet (selE1 (m := m) f i c0 h k) := by
  have e : selE1 (m := m) f i c0 h k = ⋂ j, ⋂ (_ : j < k), {ω : SelSeed D m | c0 + h < cloudF f i (ω.1 j)} := by
    ext ω
    simp only [selE1, Set.mem_iInter]
    rfl
  rw [e]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const (measurable_cloudF_comp j)

lemma measurableSet_selEW (hf : f ∈ LossB D) (j : ℕ) : MeasurableSet (selEW (m := m) f i N h j) := by
  have hc : ∀ a : ℕ, Continuous fun w => cloudG f i a w := fun a => by
    unfold cloudG
    exact (LossB.ext_lipschitz hf).continuous.comp (continuous_const.add (i.2 a).2.1.continuous)
  have hG : Measurable fun p : Fin (m + 1) × Euc D => cloudG f i p.1 p.2 - cloudF f i p.1 := by
    refine measurable_from_prod_countable_right fun a => ?_
    exact (hc a).measurable.sub_const (cloudF f i a)
  have hS : Measurable fun ω : SelSeed D m =>
      ∑ r ∈ range N, (cloudG f i (ω.1 j) (ω.2 (j * N + r)) - cloudF f i (ω.1 j)) := by
    refine Finset.measurable_sum _ fun r _ => ?_
    have hpair : Measurable fun ω : SelSeed D m => (ω.1 j, ω.2 (j * N + r)) :=
      ((measurable_pi_apply j).comp measurable_fst).prodMk ((measurable_pi_apply (j * N + r)).comp measurable_snd)
    have h2 := hG.comp hpair
    exact h2
  exact measurableSet_le measurable_const hS.abs

lemma measurableSet_selEz (j : ℕ) : MeasurableSet (selEz N h j) :=
  measurableSet_le measurable_const (Measurable.abs (Finset.measurable_sum _ fun _ _ => measurable_pi_apply _))

/-! ### The probabilities of the events -/

/-- All `k` rounds above `c₀ + h`: probability at most `2^{-k}` when at most half of the rounds are. -/
lemma selSeed_selE1_le (hhalf : 2 * (univ.filter fun a : Fin (m + 1) => c0 + h < cloudF f i a).card ≤ m + 1) :
    selSeed D m (selE1 f i c0 h k) ≤ 2⁻¹ ^ k := by
  set Bad : Finset (Fin (m + 1)) := univ.filter fun a : Fin (m + 1) => c0 + h < cloudF f i a with hBad
  have e : selE1 (m := m) f i c0 h k =
      (Set.pi (range k : Set ℕ) fun _ => (Bad : Set (Fin (m + 1)))) ×ˢ (Set.univ : Set (ℕ → Euc D)) := by
    ext ω
    simp only [selE1, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_pi, Finset.coe_range, Set.mem_Iio, Set.mem_univ,
      and_true, hBad, Finset.coe_filter, Finset.mem_univ, true_and]
  rw [e, selSeed, Measure.prod_prod, measure_univ, mul_one,
    Measure.infinitePi_pi _ fun _ _ => MeasurableSet.of_discrete, Finset.prod_const, Finset.card_range,
    unifFin_apply_finset]
  refine pow_le_pow_left₀ zero_le ?_ k
  refine ENNReal.div_le_of_le_mul ?_
  calc (Bad.card : ℝ≥0∞) = 2⁻¹ * (2 * Bad.card) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2⁻¹ * (m + 1) := by
        gcongr
        exact_mod_cast hhalf

/-- The cloud term of a candidate: probability at most `2 exp(-(N h/4)²/(2 N (5Λ/2)²))`. -/
lemma selSeed_selEW_le (hf : f ∈ LossB D) {Λ : ℝ≥0} (hLip : ∀ a : Fin (m + 1), ‖(i.2 a).2.1‖ ≤ Λ)
    (hN : 0 < N) (hh : 0 ≤ h) (j : ℕ) :
    selSeed D m (selEW f i N h j) ≤
      2 * ENNReal.ofReal (exp (-(N * h / 4) ^ 2 / (2 * (N * (((5 / 2 : ℝ≥0) * Λ : ℝ≥0) : ℝ) ^ 2)))) := by
  have hLipG : ∀ a : Fin (m + 1), LipschitzWith ((5 / 2 : ℝ≥0) * Λ) (cloudG f i a) := fun a =>
    LipschitzWith.of_dist_le_mul fun x y => by
      have h1 := (LossB.ext_lipschitz hf).dist_le_mul ((i.2 a).1 + (i.2 a).2.1 x) ((i.2 a).1 + (i.2 a).2.1 y)
      have h2 : dist ((i.2 a).1 + (i.2 a).2.1 x) ((i.2 a).1 + (i.2 a).2.1 y) ≤ Λ * dist x y := by
        rw [dist_add_left, dist_eq_norm, dist_eq_norm, ← map_sub]
        exact ((i.2 a).2.1.le_opNorm _).trans (mul_le_mul_of_nonneg_right (hLip a) (norm_nonneg _))
      unfold cloudG
      push_cast at h1 ⊢
      calc dist (ext f ((i.2 a).1 + (i.2 a).2.1 x)) (ext f ((i.2 a).1 + (i.2 a).2.1 y))
          ≤ 5 / 2 * dist ((i.2 a).1 + (i.2 a).2.1 x) ((i.2 a).1 + (i.2 a).2.1 y) := h1
        _ ≤ 5 / 2 * (Λ * dist x y) := by gcongr
        _ = 5 / 2 * Λ * dist x y := by ring
  have hinj : Set.InjOn (fun r => j * N + r) (range N : Set ℕ) := fun _ _ _ _ h => by simpa using h
  rw [selSeed, Measure.prod_apply (measurableSet_selEW hf j)]
  calc ∫⁻ r, (Measure.infinitePi fun _ : ℕ => gam D) (Prod.mk r ⁻¹' selEW f i N h j)
        ∂(Measure.infinitePi fun _ : ℕ => unifFin m)
      ≤ ∫⁻ _r, 2 * ENNReal.ofReal (exp (-(N * h / 4) ^ 2 / (2 * (N * (((5 / 2 : ℝ≥0) * Λ : ℝ≥0) : ℝ) ^ 2))))
          ∂(Measure.infinitePi fun _ : ℕ => unifFin m) := by
        refine lintegral_mono fun r => ?_
        have hb := cloud_wsum_abs (G := fun _ => cloudG f i (r j)) (fun _ => hLipG (r j))
          ((range N).image fun r' => j * N + r') (r := N * h / 4) (by positivity)
        rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hb
        refine le_trans (le_of_eq ?_) hb
        congr 1
        ext W
        simp only [Set.mem_preimage, selEW, Set.mem_ofPred_eq, Finset.sum_image fun _ ha _ hb h => hinj ha hb h]
        rfl
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- The noise term of a candidate under the noise laws `nz ∈ noiseN3`: probability at most `2 exp(-(N h/4)²/(2 N))`. -/
lemma noise_selEz_leN {nz : NoiseSeq} (hnz : nz ∈ noiseN3) (hh : 0 ≤ h) (j : ℕ) :
    noiseOf nz (selEz N h j) ≤ 2 * ENNReal.ofReal (exp (-(N * h / 4) ^ 2 / (2 * N))) := by
  have hinj : Set.InjOn (fun r => j * N + r) (range N : Set ℕ) := fun _ _ _ _ h => by simpa using h
  have hb := noiseOf_wsum_abs hnz ((range N).image fun r => j * N + r) (fun _ => 1) (r := N * h / 4) (by positivity)
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    one_mul, Finset.sum_image fun _ ha _ hb h => hinj ha hb h] at hb
  exact hb

/-! ### The selection misses with small probability -/

variable {hOK : MeasurableSet OK}

/-- **The selection misses `Good` with probability at most
`2^{-k} + k (2 exp(-(N h/4)²/(2 N (5Λ/2)²)) + 2 exp(-(N h/4)²/(2 N)))`.** -/
theorem selMachine_olawN_bad {nz : NoiseSeq} (hnz : nz ∈ noiseN3) (hf : f ∈ LossB D) {Good : Set (LinkFrame D)}
    (hG : MeasurableSet Good) {Λ : ℝ≥0}
    (hN : 0 < N) (hk : 0 < k) (hh : 0 ≤ h)
    (hcandOK : ∀ a : Fin (m + 1), frOf (i.2 a) ∈ OK)
    (hLip : ∀ a : Fin (m + 1), ‖(i.2 a).2.1‖ ≤ Λ)
    (hgood : ∀ a : Fin (m + 1), cloudF f i a ≤ c0 + 2 * h → frOf (i.2 a) ∈ Good)
    (hhalf : 2 * (univ.filter fun a : Fin (m + 1) => c0 + h < cloudF f i a).card ≤ m + 1) :
    (selMachine OK hOK dflt m N k).olawN nz (physOracle f) i Goodᶜ ≤
      2⁻¹ ^ k + k * (2 * ENNReal.ofReal (exp (-(N * h / 4) ^ 2 / (2 * (N * (((5 / 2 : ℝ≥0) * Λ : ℝ≥0) : ℝ) ^ 2)))) +
        2 * ENNReal.ofReal (exp (-(N * h / 4) ^ 2 / (2 * N)))) := by
  set A := 2 * ENNReal.ofReal (exp (-(N * h / 4) ^ 2 / (2 * (N * (((5 / 2 : ℝ≥0) * Λ : ℝ≥0) : ℝ) ^ 2))))
  set B := 2 * ENNReal.ofReal (exp (-(N * h / 4) ^ 2 / (2 * N)))
  have hmeasI : Measurable ((Goodᶜ).indicator (1 : LinkFrame D → ℝ≥0∞)) := measurable_one.indicator hG.compl
  have hE1 := measurableSet_selE1 (m := m) (f := f) (i := i) (c0 := c0) (h := h) (k := k)
  have hEW := fun j => measurableSet_selEW (m := m) (i := i) (N := N) (h := h) hf j
  have hEz := fun j => measurableSet_selEz (N := N) (h := h) j
  rw [← lintegral_indicator_one hG.compl]
  unfold selMachine
  rw [Machine.lintegral_olawN_fixedRead _ _ _ _ (LossB.measurable_physOracle hf) i hmeasI]
  calc ∫⁻ ω, ∫⁻ z, (Goodᶜ).indicator 1
        (selOut OK dflt N k (i, ω) (fixedHist (physOracle f) (selPt N) (k * N) (i, ω) z)) ∂noiseOf nz ∂selSeed D m
      ≤ ∫⁻ ω, ∫⁻ z, ((selE1 f i c0 h k).indicator (1 : SelSeed D m → ℝ≥0∞) ω +
          ∑ j ∈ range k, ((selEW f i N h j).indicator (1 : SelSeed D m → ℝ≥0∞) ω +
            (selEz N h j).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) z)) ∂noiseOf nz ∂selSeed D m :=
        lintegral_mono fun ω => lintegral_mono fun z => indicator_miss_le hN hk hcandOK hgood ω z
    _ = ∫⁻ ω, ((selE1 f i c0 h k).indicator (1 : SelSeed D m → ℝ≥0∞) ω +
          ∑ j ∈ range k, ((selEW f i N h j).indicator (1 : SelSeed D m → ℝ≥0∞) ω + noiseOf nz (selEz N h j)))
          ∂selSeed D m := by
        refine lintegral_congr fun ω => ?_
        rw [lintegral_add_left (f := fun _ => (selE1 f i c0 h k).indicator (1 : SelSeed D m → ℝ≥0∞) ω)
            measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_finsetSum (f := fun j z => (selEW f i N h j).indicator (1 : SelSeed D m → ℝ≥0∞) ω +
            (selEz N h j).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) z) _
            fun j _ => measurable_const.add (measurable_one.indicator (hEz j))]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_add_left (f := fun _ => (selEW f i N h j).indicator (1 : SelSeed D m → ℝ≥0∞) ω)
            measurable_const, lintegral_const, measure_univ, mul_one, lintegral_indicator_one (hEz j)]
    _ = selSeed D m (selE1 f i c0 h k) +
          ∑ j ∈ range k, (selSeed D m (selEW f i N h j) + noiseOf nz (selEz N h j)) := by
        rw [lintegral_add_left (measurable_one.indicator hE1), lintegral_indicator_one hE1,
          lintegral_finsetSum (f := fun j ω => (selEW f i N h j).indicator (1 : SelSeed D m → ℝ≥0∞) ω +
            noiseOf nz (selEz N h j)) _ fun j _ => (measurable_one.indicator (hEW j)).add measurable_const]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_add_right (g := fun _ => noiseOf nz (selEz N h j)) _ measurable_const,
          lintegral_indicator_one (hEW j), lintegral_const, measure_univ, mul_one]
    _ ≤ 2⁻¹ ^ k + ∑ _j ∈ range k, (A + B) :=
        add_le_add (selSeed_selE1_le hhalf) (Finset.sum_le_sum fun j _ =>
          add_le_add (selSeed_selEW_le hf hLip hN hh j) (noise_selEz_leN hnz hh j))
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Link1

end BcoDim
