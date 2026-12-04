/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Solve.SpecIter
public import BcoDim.Lib.Bandit.FixedReadLaw

/-!
# Fixed schedules of reads: the output law as an image, and the bills of a fixed schedule then machines

A fixed schedule of `n` reads has the output law of the image of its seed and noise (`olawN_fixedRead_eq_map`). Its
bill followed by a machine `M₂` is its own bill plus the mean bill of `M₂` from the output of the schedule, under the
laws shifted by `n` (`ecostN_andThen_fixedRead`, `payN_bind_exact` with the bill `b`). Iterated, `m` runs of one
fixed schedule cost the sum over the runs `k < m` of the mean bill of one run from the state the `k` earlier runs
reach (`ecostN_iter_fixedRead`).

Junk values: none; the bills are in `[0, ∞]` and every map is measurable.
-/

public section

open MeasureTheory BcoDim.Lib.Bandit BcoDim.Lib.Bandit.Machine BcoDim.Stage BcoDim.Stage.N3
open scoped ENNReal

namespace BcoDim.Solve

/-- The output law of a fixed schedule of reads is the image of the seed and the noise. -/
theorem olawN_fixedRead_eq_map : OlawNFixedReadMapSpec := by
  intro X ι α Ω _ _ _ _ ν _ n pt hpt g hg ℓ _ N i
  exact BcoDim.Lib.Bandit.Machine.olawN_fixedRead ν n hpt hg N ℓ i

/-- The bill of a fixed schedule then a machine: the bill of the schedule, plus the mean bill of the machine from
the output of the schedule under the laws shifted by `n`. -/
theorem ecostN_andThen_fixedRead : EcostNAndThenFixedReadSpec := by
  intro X ι β α Ω _ _ _ _ _ ν _ n pt hpt g hg M₂ ℓ b hℓ hb N i
  have h := payN_bind_exact (fixedRead ν n hpt hg) (M₂.comap Prod.snd measurable_snd)
    (fun s => n - s.1) (fun s => by show n ≤ s.1 ↔ n - s.1 = 0; omega)
    (fun s a hs => by
      have hs' : ¬ n ≤ s.1 := hs
      show n - (s.1 + 1) + 1 = n - s.1
      omega)
    (k₀ := n) (fun i ω => by show n - 0 = n; omega) le_rfl hℓ hb (G := fun _ => 0) measurable_const i N
  have e1 : (andThen (fixedRead ν n hpt hg) M₂).ecostN N ℓ b i =
      (andThen (fixedRead ν n hpt hg) M₂).payN N ℓ b (fun _ => 0) i :=
    (payN_zero_reward hℓ hb i).symm
  have e3 : ∀ y : β, (M₂.comap Prod.snd measurable_snd).payN (shiftN^[n] N) ℓ b (fun _ => 0) (i, y) =
      M₂.ecostN (shiftN^[n] N) ℓ b y := fun y => by
    simp only [payN_zero_reward hℓ hb, ecostN_comap]
  have hG : Measurable fun y : β =>
      (M₂.comap Prod.snd measurable_snd).payN (shiftN^[n] N) ℓ b (fun _ => 0) (i, y) := by
    simp only [e3]
    exact measurable_ecostN M₂ hℓ hb
  rw [e1, h, payN_eq hℓ hb hG i]
  congr 1
  exact lintegral_congr e3

/-! ### Iterated fixed schedules -/

section Iter

variable {X Y Ω : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]

/-- The mean bill of the `n` reads of a fixed schedule from the input `y`, the seed integrated. -/
private noncomputable def schedBill (ν : Measure Ω) (n : ℕ) (pt : ℕ -> Y × Ω -> X) (b : X -> ℝ≥0∞) (y : Y) :
    ℝ≥0∞ :=
  ∫⁻ ω₀, ∑ t ∈ Finset.range n, b (pt t (y, ω₀)) ∂ν

/-- The bill of the `k`-th block of runs: the mean bill of one run from the state `y` that the `k` earlier runs
reach, under the seeds and the noises of the blocks `k`. -/
private noncomputable def tailBill (ν : Measure Ω) (n : ℕ) (pt : ℕ -> Y × Ω -> X) (g : Y × Ω -> (ℕ -> ℝ) -> Y)
    (ℓ : X -> ℝ) (b : X -> ℝ≥0∞) (N : NoiseSeq) (k : ℕ) (y : Y) : ℝ≥0∞ :=
  ∫⁻ ω, schedBill ν n pt b (pathMap (fixedStep n pt g ℓ) k y ω) ∂(Measure.pi fun j : Fin k => runLaw ν n N j)

private lemma measurable_schedBill (ν : Measure Ω) [IsProbabilityMeasure ν] (n : ℕ) {pt : ℕ -> Y × Ω -> X}
    (hpt : ∀ t, Measurable (pt t)) {b : X -> ℝ≥0∞} (hb : Measurable b) : Measurable (schedBill ν n pt b) := by
  unfold schedBill
  exact Measurable.lintegral_prod_right' (f := fun q : Y × Ω => ∑ t ∈ Finset.range n, b (pt t q))
    (Finset.measurable_sum _ fun t _ => hb.comp (hpt t))

private lemma measurable_tailBill (ν : Measure Ω) [IsProbabilityMeasure ν] (n : ℕ) {pt : ℕ -> Y × Ω -> X}
    (hpt : ∀ t, Measurable (pt t)) {g : Y × Ω -> (ℕ -> ℝ) -> Y} {ℓ : X -> ℝ} {b : X -> ℝ≥0∞} (hb : Measurable b)
    (hS : Measurable fun q : Y × (Ω × (ℕ -> ℝ)) => fixedStep n pt g ℓ q.1 q.2) (N : NoiseSeq) (k : ℕ) :
    Measurable fun y : Y => tailBill ν n pt g ℓ b N k y := by
  unfold tailBill
  exact Measurable.lintegral_prod_right' (f := fun q : Y × (Fin k -> Ω × (ℕ -> ℝ)) =>
      schedBill ν n pt b (pathMap (fixedStep n pt g ℓ) k q.1 q.2))
    ((measurable_schedBill ν n hpt hb).comp (measurable_pathMap (fixedStep n pt g ℓ) hS k))

omit [MeasurableSpace X] in
/-- The law of the first run of a path, then the rest: the splitting of the product of the laws at the first run. -/
private lemma lintegral_pathMap_split (ν : Measure Ω) [IsProbabilityMeasure ν] (n : ℕ) {pt : ℕ -> Y × Ω -> X}
    {g : Y × Ω -> (ℕ -> ℝ) -> Y} {ℓ : X -> ℝ}
    (hS : Measurable fun q : Y × (Ω × (ℕ -> ℝ)) => fixedStep n pt g ℓ q.1 q.2) {F : Y -> ℝ≥0∞} (hF : Measurable F)
    (N : NoiseSeq) (y : Y) (k : ℕ) :
    ∫⁻ ω, F (pathMap (fixedStep n pt g ℓ) (k + 1) y ω) ∂(Measure.pi fun j : Fin (k + 1) => runLaw ν n N j) =
      ∫⁻ p, ∫⁻ ω, F (pathMap (fixedStep n pt g ℓ) k (fixedStep n pt g ℓ y p) ω)
        ∂(Measure.pi fun j : Fin k => runLaw ν n (shiftN^[n] N) j) ∂(ν.prod (noiseOf N)) := by
  have he := (measurePreserving_piFinSuccAbove (fun j : Fin (k + 1) => runLaw ν n N j) 0).symm
  rw [← he.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
    (fun ω => F (pathMap (fixedStep n pt g ℓ) (k + 1) y ω))]
  have hrest : (Measure.pi fun j : Fin k => runLaw ν n N ((0 : Fin (k + 1)).succAbove j)) =
      Measure.pi fun j : Fin k => runLaw ν n (shiftN^[n] N) j := by
    congr 1
    funext j
    rw [Fin.succAbove_zero, Fin.val_succ]
    exact runLaw_succ ν n N j
  have hK : Measurable fun q : (Ω × (ℕ -> ℝ)) × (Fin k -> Ω × (ℕ -> ℝ)) =>
      F (pathMap (fixedStep n pt g ℓ) k (fixedStep n pt g ℓ y q.1) q.2) :=
    hF.comp ((measurable_pathMap _ hS k).comp
      ((hS.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))
  have e : ∀ q : (Ω × (ℕ -> ℝ)) × (Fin k -> Ω × (ℕ -> ℝ)),
      F (pathMap (fixedStep n pt g ℓ) (k + 1) y
        ((MeasurableEquiv.piFinSuccAbove (fun _ => Ω × (ℕ -> ℝ)) 0).symm q)) =
      F (pathMap (fixedStep n pt g ℓ) k (fixedStep n pt g ℓ y q.1) q.2) := by
    intro q
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
      Fin.insertNth_zero']
    rw [pathMap_cons]
  simp_rw [e]
  rw [hrest, lintegral_prod _ hK.aemeasurable]
  have h0 : runLaw ν n N ((0 : Fin (k + 1)) : ℕ) = ν.prod (noiseOf N) := by
    simp only [runLaw, Fin.val_zero, mul_zero, Function.iterate_zero, id_eq]
  rw [h0]

omit [MeasurableSpace X] [MeasurableSpace Y] in
private lemma tailBill_zero (ν : Measure Ω) [IsProbabilityMeasure ν] (n : ℕ) (pt : ℕ -> Y × Ω -> X)
    (g : Y × Ω -> (ℕ -> ℝ) -> Y) (ℓ : X -> ℝ) (b : X -> ℝ≥0∞) (N : NoiseSeq) (y : Y) :
    tailBill ν n pt g ℓ b N 0 y = schedBill ν n pt b y := by
  unfold tailBill
  simp only [pathMap, lintegral_const, measure_univ, mul_one]

private lemma tailBill_succ (ν : Measure Ω) [IsProbabilityMeasure ν] (n : ℕ) {pt : ℕ -> Y × Ω -> X}
    (hpt : ∀ t, Measurable (pt t)) {g : Y × Ω -> (ℕ -> ℝ) -> Y} {ℓ : X -> ℝ} {b : X -> ℝ≥0∞} (hb : Measurable b)
    (hS : Measurable fun q : Y × (Ω × (ℕ -> ℝ)) => fixedStep n pt g ℓ q.1 q.2) (N : NoiseSeq) (k : ℕ) (y : Y) :
    tailBill ν n pt g ℓ b N (k + 1) y =
      ∫⁻ p, tailBill ν n pt g ℓ b (shiftN^[n] N) k (fixedStep n pt g ℓ y p) ∂(ν.prod (noiseOf N)) :=
  lintegral_pathMap_split ν n hS (measurable_schedBill ν n hpt hb) N y k

/-- `m` runs of a fixed schedule of `n` reads under `N`: the sum over the runs of the mean bill of one run from the
state the earlier runs reach. -/
theorem ecostN_iter_fixedRead : EcostNIterFixedReadSpec := by
  intro X Y Ω _ _ _ _ ν _ n pt hpt g hg ℓ b hℓ hb m
  induction m with
  | zero =>
    intro N y
    rw [ecostN_iter_zero, Finset.sum_range_zero]
  | succ m ih =>
    intro N y
    show (andThen (fixedRead ν n hpt hg) (iter (fixedRead ν n hpt hg) m)).ecostN N ℓ b y = _
    have hS : Measurable fun q : Y × (Ω × (ℕ -> ℝ)) => fixedStep n pt g ℓ q.1 q.2 :=
      measurable_fixedStep n hpt hg hℓ
    have hF : Measurable fun y' : Y => (iter (fixedRead ν n hpt hg) m).ecostN (shiftN^[n] N) ℓ b y' :=
      measurable_ecostN _ hℓ hb
    have hint : ∀ ω : Ω, ∫⁻ z, (iter (fixedRead ν n hpt hg) m).ecostN (shiftN^[n] N) ℓ b
        (g (y, ω) (fixedHist ℓ pt n (y, ω) z)) ∂(noiseOf N) =
        ∫⁻ z, ∑ k ∈ Finset.range m, tailBill ν n pt g ℓ b (shiftN^[n] N) k (fixedStep n pt g ℓ y (ω, z))
          ∂(noiseOf N) :=
      fun ω => lintegral_congr fun z => ih _ _
    have hTm : ∀ k : ℕ, Measurable fun p : Ω × (ℕ -> ℝ) =>
        tailBill ν n pt g ℓ b (shiftN^[n] N) k (fixedStep n pt g ℓ y p) :=
      fun k => (measurable_tailBill ν n hpt hb hS (shiftN^[n] N) k).comp
        (hS.comp (measurable_const.prodMk measurable_id))
    have hmain : ∫⁻ ω, ∫⁻ z, (∑ k ∈ Finset.range m, tailBill ν n pt g ℓ b (shiftN^[n] N) k
        (fixedStep n pt g ℓ y (ω, z))) ∂(noiseOf N) ∂ν =
        ∑ k ∈ Finset.range m, tailBill ν n pt g ℓ b N (k + 1) y := by
      calc _ = ∫⁻ p, ∑ k ∈ Finset.range m, tailBill ν n pt g ℓ b (shiftN^[n] N) k (fixedStep n pt g ℓ y p)
            ∂(ν.prod (noiseOf N)) :=
            (lintegral_prod _ (Finset.measurable_sum _ fun k _ => hTm k).aemeasurable).symm
        _ = ∑ k ∈ Finset.range m, ∫⁻ p, tailBill ν n pt g ℓ b (shiftN^[n] N) k (fixedStep n pt g ℓ y p)
            ∂(ν.prod (noiseOf N)) :=
            lintegral_finsetSum _ fun k _ => hTm k
        _ = ∑ k ∈ Finset.range m, tailBill ν n pt g ℓ b N (k + 1) y :=
            Finset.sum_congr rfl fun k _ => (tailBill_succ ν n hpt hb hS N k y).symm
    have hA : ∫⁻ ω, ∑ t ∈ Finset.range n, b (pt t (y, ω)) ∂ν =
        ∫⁻ ω, (∫⁻ ω₀, ∑ t ∈ Finset.range n, b (pt t (pathMap (fixedStep n pt g ℓ) 0 y ω, ω₀)) ∂ν)
          ∂(Measure.pi fun j : Fin 0 => runLaw ν n N j) := by
      simp only [pathMap, lintegral_const, measure_univ, mul_one]
    rw [ecostN_andThen_fixedRead X Y Y Y Ω ν n pt hpt g hg (iter (fixedRead ν n hpt hg) m) ℓ b hℓ hb N y,
      fixedRead_ecostN ν n hpt hg hb y, lintegral_olawN_fixedRead (N := N) ν n hpt hg hℓ y hF,
      lintegral_congr hint, hmain, Finset.sum_range_succ']
    exact (add_comm _ _).trans (congrArg₂ (· + ·) rfl hA)

end Iter

end BcoDim.Solve
