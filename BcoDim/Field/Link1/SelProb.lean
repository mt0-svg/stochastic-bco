/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Link1.SelProb
public import BcoDim.Lib.Bandit.Field.Calculus
public import BcoDim.Lib.Bandit.Field.Class
public import BcoDim.Lib.Bandit.Field.Moments

@[expose] public section

/-!
# Link 1, field phase: the probability that the selection misses against a random oracle

`selMachine_olawF_bad` is the field version of `selMachine_olawN_bad` (BcoDim/Link1/SelProb.lean). The selection
machine reads a centred random oracle `O` (BcoDim/Lib/Bandit/Field/Run.lean) with parameters `θ ~ O.seqLaw` in place of a
noise sequence: the read at `x` in round `u` observes `O.ev (θ u) x`. The deterministic core of the N3 file is reused
unchanged. Only the noise changes: under `O.Centred (physOracle f) 1` the centred reads
`u ↦ O.ev (θ u) (selPt N u (i, ω)) - physOracle f (selPt N u (i, ω))` are `1`-subgaussian under `O.seqLaw`, and the
bound on the noise term of each candidate is the one of the N3 file.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim

open Anchor

namespace Link1

variable {D m N k : ℕ} {h : ℝ}

/-! ### The history of the reads under a random oracle -/

/-- The history of a fixed schedule against `O` is the history against `ℓ` on the noise `O.ev (θ u) - ℓ`. -/
lemma fixedHistF_eq {X κ : Type} [MeasurableSpace X] (O : ROracle X) (ℓ : X → ℝ) (pt : ℕ → κ → X) (n : ℕ) (p : κ)
    (θ : ℕ → O.Θ) :
    fixedHistF O pt n p θ = fixedHist ℓ pt n p (fun u => O.ev (θ u) (pt u p) - ℓ (pt u p)) := by
  funext u
  unfold fixedHistF fixedHist
  split_ifs <;> ring

/-! ### The noise of a candidate under a random oracle -/

/-- The parameter sequences whose centred reads on the clouds of `(i, ω)` lie in `selEz N h j`: a measurable set. -/
lemma measurableSet_noise_selEzF {O : ROracle (Euc D)} {f : Euc D → ℝ} (i : SelIn D) (ω : SelSeed D m) (j : ℕ) :
    MeasurableSet {θ : ℕ → O.Θ |
      (fun u => O.ev (θ u) (selPt N u (i, ω)) - physOracle f (selPt N u (i, ω))) ∈ selEz N h j} :=
  (measurableSet_selEz (N := N) (h := h) j).preimage
    (measurable_pi_iff.2 fun u => ROracle.measurable_seqLaw_noise O (physOracle f) (fun u => selPt N u (i, ω)) u)

/-- The noise term of a candidate under a centred random oracle: probability at most `2 exp(-(N h/4)²/(2 N))`. -/
lemma noise_selEz_leF {O : ROracle (Euc D)} {f : Euc D → ℝ} (hO : O.Centred (physOracle f) 1) (hh : 0 ≤ h)
    (i : SelIn D) (ω : SelSeed D m) (j : ℕ) :
    O.seqLaw {θ : ℕ → O.Θ |
      (fun u => O.ev (θ u) (selPt N u (i, ω)) - physOracle f (selPt N u (i, ω))) ∈ selEz N h j} ≤
      2 * ENNReal.ofReal (exp (-(N * h / 4) ^ 2 / (2 * N))) := by
  have hinj : Set.InjOn (fun r => j * N + r) (range N : Set ℕ) := fun _ _ _ _ h => by simpa using h
  have hb := ROracle.seqLaw_wsum_abs hO (fun u => selPt N u (i, ω)) ((range N).image fun r => j * N + r)
    (fun _ => 1) (r := N * h / 4) (by positivity)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, NNReal.coe_one,
    Finset.sum_image fun _ ha _ hb h => hinj ha hb h] at hb
  exact hb

/-! ### The selection misses with small probability under a random oracle -/

variable {OK : Set (LinkFrame D)} {hOK : MeasurableSet OK} {dflt : LinkFrame D} {f : Euc D → ℝ} {i : SelIn D}
  {c0 : ℝ}

/-- **The selection misses `Good` with probability at most
`2^{-k} + k (2 exp(-(N h/4)²/(2 N (5Λ/2)²)) + 2 exp(-(N h/4)²/(2 N)))`, against a centred random oracle.** -/
theorem selMachine_olawF_bad {O : ROracle (Euc D)} (hO : O.Centred (physOracle f) 1) (hf : f ∈ LossB D)
    {Good : Set (LinkFrame D)} (hG : MeasurableSet Good) {Λ : ℝ≥0}
    (hN : 0 < N) (hk : 0 < k) (hh : 0 ≤ h)
    (hcandOK : ∀ a : Fin (m + 1), frOf (i.2 a) ∈ OK)
    (hLip : ∀ a : Fin (m + 1), ‖(i.2 a).2.1‖ ≤ Λ)
    (hgood : ∀ a : Fin (m + 1), cloudF f i a ≤ c0 + 2 * h → frOf (i.2 a) ∈ Good)
    (hhalf : 2 * (univ.filter fun a : Fin (m + 1) => c0 + h < cloudF f i a).card ≤ m + 1) :
    (selMachine OK hOK dflt m N k).olawF O i Goodᶜ ≤
      2⁻¹ ^ k + k * (2 * ENNReal.ofReal (exp (-(N * h / 4) ^ 2 / (2 * (N * (((5 / 2 : ℝ≥0) * Λ : ℝ≥0) : ℝ) ^ 2)))) +
        2 * ENNReal.ofReal (exp (-(N * h / 4) ^ 2 / (2 * N)))) := by
  set A := 2 * ENNReal.ofReal (exp (-(N * h / 4) ^ 2 / (2 * (N * (((5 / 2 : ℝ≥0) * Λ : ℝ≥0) : ℝ) ^ 2))))
  set B := 2 * ENNReal.ofReal (exp (-(N * h / 4) ^ 2 / (2 * N)))
  have hmeasI : Measurable ((Goodᶜ).indicator (1 : LinkFrame D → ℝ≥0∞)) := measurable_one.indicator hG.compl
  have hE1 := measurableSet_selE1 (m := m) (f := f) (i := i) (c0 := c0) (h := h) (k := k)
  have hEW := fun j => measurableSet_selEW (m := m) (i := i) (N := N) (h := h) hf j
  rw [← lintegral_indicator_one hG.compl]
  unfold selMachine
  rw [Machine.lintegral_olawF_fixedRead _ _ _ _ i hmeasI]
  have hpt : ∀ ω : SelSeed D m,
      ∫⁻ θ, (Goodᶜ).indicator (1 : LinkFrame D → ℝ≥0∞)
          (selOut OK dflt N k (i, ω) (fixedHistF O (selPt N) (k * N) (i, ω) θ)) ∂O.seqLaw ≤
        (selE1 f i c0 h k).indicator (1 : SelSeed D m → ℝ≥0∞) ω +
          ∑ j ∈ range k, ((selEW f i N h j).indicator (1 : SelSeed D m → ℝ≥0∞) ω + B) := by
    intro ω
    calc ∫⁻ θ, (Goodᶜ).indicator (1 : LinkFrame D → ℝ≥0∞)
          (selOut OK dflt N k (i, ω) (fixedHistF O (selPt N) (k * N) (i, ω) θ)) ∂O.seqLaw
        ≤ ∫⁻ θ, ((selE1 f i c0 h k).indicator (1 : SelSeed D m → ℝ≥0∞) ω +
            ∑ j ∈ range k, ((selEW f i N h j).indicator (1 : SelSeed D m → ℝ≥0∞) ω +
              ({θ : ℕ → O.Θ |
                (fun u => O.ev (θ u) (selPt N u (i, ω)) - physOracle f (selPt N u (i, ω))) ∈
                  selEz N h j}).indicator (1 : (ℕ → O.Θ) → ℝ≥0∞) θ)) ∂O.seqLaw :=
          lintegral_mono fun θ => by
            rw [fixedHistF_eq O (physOracle f)]
            exact indicator_miss_le hN hk hcandOK hgood ω
              (fun u => O.ev (θ u) (selPt N u (i, ω)) - physOracle f (selPt N u (i, ω)))
      _ = (selE1 f i c0 h k).indicator (1 : SelSeed D m → ℝ≥0∞) ω +
            ∑ j ∈ range k, ((selEW f i N h j).indicator (1 : SelSeed D m → ℝ≥0∞) ω +
              O.seqLaw {θ : ℕ → O.Θ |
                (fun u => O.ev (θ u) (selPt N u (i, ω)) - physOracle f (selPt N u (i, ω))) ∈
                  selEz N h j}) := by
        rw [lintegral_add_left (f := fun _ => (selE1 f i c0 h k).indicator (1 : SelSeed D m → ℝ≥0∞) ω)
            measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_finsetSum (f := fun j θ => (selEW f i N h j).indicator (1 : SelSeed D m → ℝ≥0∞) ω +
            ({θ : ℕ → O.Θ |
              (fun u => O.ev (θ u) (selPt N u (i, ω)) - physOracle f (selPt N u (i, ω))) ∈
                selEz N h j}).indicator (1 : (ℕ → O.Θ) → ℝ≥0∞) θ) _
            fun j _ => measurable_const.add
              (measurable_one.indicator (measurableSet_noise_selEzF (O := O) (f := f) i ω j))]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_add_left (f := fun _ => (selEW f i N h j).indicator (1 : SelSeed D m → ℝ≥0∞) ω)
            measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_one (measurableSet_noise_selEzF (O := O) (f := f) i ω j)]
      _ ≤ (selE1 f i c0 h k).indicator (1 : SelSeed D m → ℝ≥0∞) ω +
            ∑ j ∈ range k, ((selEW f i N h j).indicator (1 : SelSeed D m → ℝ≥0∞) ω + B) :=
          add_le_add le_rfl (Finset.sum_le_sum fun j _ => add_le_add le_rfl (noise_selEz_leF hO hh i ω j))
  calc ∫⁻ ω, ∫⁻ θ, (Goodᶜ).indicator (1 : LinkFrame D → ℝ≥0∞)
        (selOut OK dflt N k (i, ω) (fixedHistF O (selPt N) (k * N) (i, ω) θ)) ∂O.seqLaw ∂selSeed D m
      ≤ ∫⁻ ω, ((selE1 f i c0 h k).indicator (1 : SelSeed D m → ℝ≥0∞) ω +
          ∑ j ∈ range k, ((selEW f i N h j).indicator (1 : SelSeed D m → ℝ≥0∞) ω + B)) ∂selSeed D m :=
        lintegral_mono hpt
    _ = selSeed D m (selE1 f i c0 h k) + ∑ j ∈ range k, (selSeed D m (selEW f i N h j) + B) := by
        rw [lintegral_add_left (measurable_one.indicator hE1), lintegral_indicator_one hE1,
          lintegral_finsetSum (f := fun j ω => (selEW f i N h j).indicator (1 : SelSeed D m → ℝ≥0∞) ω + B) _
            fun j _ => (measurable_one.indicator (hEW j)).add measurable_const]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_add_right (g := fun _ => B) _ measurable_const, lintegral_indicator_one (hEW j),
          lintegral_const, measure_univ, mul_one]
    _ ≤ 2⁻¹ ^ k + ∑ _j ∈ range k, (A + B) :=
        add_le_add (selSeed_selE1_le hhalf)
          (Finset.sum_le_sum fun j _ => add_le_add (selSeed_selEW_le hf hLip hN hh j) le_rfl)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Link1

end BcoDim
