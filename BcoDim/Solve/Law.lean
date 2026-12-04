/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Solve.Machine
public import BcoDim.Solve.Iter
public import BcoDim.Lib.Bandit.FixedReadLaw
public import BcoDim.Lib.StochApprox.RtMeasure
public import BcoDim.Stage.N3.Law

/-!
# The laws and the bill of the solve machine

The level is drawn from `rtMeasure L` with no read, so the output law of `solveM` is the mixture of the output laws
of the machines `solveAt lv` with the weights `rtLaw L lv`, and its bill the same mixture of their bills (`caseM`
runs `M lv` on the inputs `(lv, i)`, `condM` by `condM`). The machine of a level is `callsAt lv` runs of one fixed
schedule from the start state, then a deterministic output: its output law is the image of the product of the laws
of the runs by the path of `fixedStep` (`lintegral_olawN_iter_fixedRead`), and its bill is the sum over the calls of
the mean bill of one call from the state the earlier calls reach (`ecostN_iter_fixedRead`).
-/

public section

open MeasureTheory BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Bandit.Machine BcoDim.Stage BcoDim.Stage.N3 BcoDim.Count
open scoped ENNReal

namespace BcoDim.Solve

/-- The bound of `m` runs of `R` is `m` times the bound of one run. -/
private lemma bound_iter_eq {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [Inhabited X]
    (R : Machine X Y Y) (m : ℕ) : (iter R m).bound = m * R.bound := by
  induction m with
  | zero =>
    show (0 : ℕ) = 0 * R.bound
    rw [zero_mul]
  | succ m ih =>
    show R.bound + (iter R m).bound = (m + 1) * R.bound
    rw [ih]
    ring

/-- A finite sum of measures, applied to a set. -/
private lemma finset_sum_measure_apply {E κ : Type} [MeasurableSpace E] (s : Finset κ)
    (μ : κ → Measure E) (A : Set E) : (∑ c ∈ s, μ c) A = ∑ c ∈ s, μ c A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

section Case

variable {X ι α : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace α]

/-- `caseM M L` runs `M lv` on the input `(lv, i)` for `lv ≤ L`. -/
theorem olawN_caseM (M : ℕ → Machine X ι α) {ℓ : X → ℝ} (hℓ : Measurable ℓ) (N : NoiseSeq) :
    ∀ (L lv : ℕ) (i : ι), lv ≤ L → (caseM M L).olawN N ℓ (lv, i) = (M lv).olawN N ℓ i := by
  intro L
  induction L with
  | zero =>
    intro lv i h
    obtain rfl : lv = 0 := by omega
    rw [show caseM M 0 = (M 0).comap Prod.snd measurable_snd from rfl, olawN_comap]
  | succ L ih =>
    intro lv i h
    have hA : MeasurableSet {p : ℕ × ι | p.1 = L + 1} :=
      measurable_fst (measurableSet_singleton (L + 1))
    rw [show caseM M (L + 1) = condM ((M (L + 1)).comap Prod.snd measurable_snd) (caseM M L) hA from rfl]
    by_cases hlv : lv = L + 1
    · subst hlv
      rw [olawN_condM_of_mem _ _ hA hℓ N
        (show ((L + 1, i) : ℕ × ι) ∈ {p : ℕ × ι | p.1 = L + 1} from rfl), olawN_comap]
    · rw [olawN_condM_of_not_mem _ _ hA hℓ N
        (show ((lv, i) : ℕ × ι) ∉ {p : ℕ × ι | p.1 = L + 1} from fun h' => hlv h')]
      exact ih lv i (by omega)

theorem ecostN_caseM (M : ℕ → Machine X ι α) {ℓ : X → ℝ} (hℓ : Measurable ℓ) {b : X → ℝ≥0∞} (hb : Measurable b)
    (N : NoiseSeq) :
    ∀ (L lv : ℕ) (i : ι), lv ≤ L → (caseM M L).ecostN N ℓ b (lv, i) = (M lv).ecostN N ℓ b i := by
  intro L
  induction L with
  | zero =>
    intro lv i h
    obtain rfl : lv = 0 := by omega
    rw [show caseM M 0 = (M 0).comap Prod.snd measurable_snd from rfl, ecostN_comap]
  | succ L ih =>
    intro lv i h
    have hA : MeasurableSet {p : ℕ × ι | p.1 = L + 1} :=
      measurable_fst (measurableSet_singleton (L + 1))
    rw [show caseM M (L + 1) = condM ((M (L + 1)).comap Prod.snd measurable_snd) (caseM M L) hA from rfl]
    by_cases hlv : lv = L + 1
    · subst hlv
      rw [ecostN_condM_of_mem _ _ hA hℓ hb N
        (show ((L + 1, i) : ℕ × ι) ∈ {p : ℕ × ι | p.1 = L + 1} from rfl), ecostN_comap]
    · rw [ecostN_condM_of_not_mem _ _ hA hℓ hb N
        (show ((lv, i) : ℕ × ι) ∉ {p : ℕ × ι | p.1 = L + 1} from fun h' => hlv h')]
      exact ih lv i (by omega)

theorem bound_caseM_le (M : ℕ → Machine X ι α) (B : ℕ) :
    ∀ L, (∀ lv, lv ≤ L → (M lv).bound ≤ B) → (caseM M L).bound ≤ B := by
  intro L
  induction L with
  | zero =>
    intro h
    exact h 0 le_rfl
  | succ L ih =>
    intro h
    show max (M (L + 1)).bound (caseM M L).bound ≤ B
    exact max_le (h (L + 1) le_rfl) (ih fun lv hlv => h lv (by omega))

end Case

section Draw

variable {X ι α : Type} [MeasurableSpace X] [Inhabited X] [MeasurableSpace ι] [MeasurableSpace α]

/-- The output of the draw is the level, paired with the input. -/
private lemma olawN_drawM (L : ℕ) (N : NoiseSeq) (φ : X → ℝ) (i : ι) :
    (drawM L : Machine X ι (ℕ × ι)).olawN N φ i = (rtMeasure L).map (fun l : ℕ => (l, i)) := by
  unfold drawM
  rw [olawN_fixedRead]
  show ((rtMeasure L).prod (noiseOf N)).map (fun p : ℕ × (ℕ → ℝ) => (p.1, i)) = _
  have hg : Measurable (fun l : ℕ => (l, i)) := measurable_id.prodMk measurable_const
  have e : (fun p : ℕ × (ℕ → ℝ) => (p.1, i)) = (fun l : ℕ => (l, i)) ∘ Prod.fst := rfl
  rw [e, ← Measure.map_map hg measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

/-- The integral against the output of a draw followed by `M₂` is the integral over the levels. -/
private lemma lintegral_olawN_andThen_draw (L : ℕ) (M₂ : Machine X (ℕ × ι) α) {φ : X → ℝ} (hφ : Measurable φ)
    {G : α → ℝ≥0∞} (hG : Measurable G) (N : NoiseSeq) (i : ι) :
    ∫⁻ y, G y ∂((andThen (drawM L) M₂).olawN N φ i) =
      ∫⁻ l, (∫⁻ y', G y' ∂(M₂.olawN N φ (l, i))) ∂(rtMeasure L) := by
  have h : ∫⁻ y, G y ∂((andThen (drawM L) M₂).olawN N φ i) =
      ∫⁻ y, (∫⁻ y', G y' ∂(M₂.olawN (shiftN^[0] N) φ y)) ∂((drawM L).olawN N φ i) :=
    lintegral_olawN_andThen_fixedRead (rtMeasure L) 0 (pt := fun _ _ => (default : X))
      (g := fun p _ => (p.2, p.1)) (fun _ => measurable_const)
      ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst)) M₂ hφ hG i N
  have hH : Measurable fun y : ℕ × ι => ∫⁻ y', G y' ∂(M₂.olawN N φ y) :=
    measurable_lintegral_olawN M₂ hφ hG
  have hl : Measurable fun l : ℕ => (l, i) := measurable_id.prodMk measurable_const
  rw [h, olawN_drawM, Function.iterate_zero_apply, lintegral_map hH hl]

/-- The bill of a draw followed by `M₂` is the mixture of the bills of `M₂` at the levels. -/
private lemma ecostN_andThen_draw (L : ℕ) (M₂ : Machine X (ℕ × ι) α) {φ : X → ℝ} {b : X → ℝ≥0∞}
    (hφ : Measurable φ) (hb : Measurable b) (N : NoiseSeq) (i : ι) :
    (andThen (drawM L) M₂).ecostN N φ b i =
      ∑ l ∈ Finset.range (L + 1), ENNReal.ofReal (rtLaw L l) * M₂.ecostN N φ b (l, i) := by
  have hgd : Measurable fun p : (ι × ℕ) × (ℕ → ℝ) => (p.1.2, p.1.1) :=
    (measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst)
  have h : (andThen (drawM L) M₂).ecostN N φ b i =
      (drawM L).ecostN N φ b i + ∫⁻ y, M₂.ecostN (shiftN^[0] N) φ b y ∂((drawM L).olawN N φ i) :=
    ecostN_andThen_fixedRead X ι (ℕ × ι) α ℕ (rtMeasure L) 0 (fun _ _ => (default : X))
      (fun _ => measurable_const) (fun p _ => (p.2, p.1)) hgd M₂ φ b hφ hb N i
  have h0 : (drawM L).ecostN N φ b i = 0 := by
    unfold drawM
    rw [fixedRead_ecostN _ _ _ _ hb]
    simp
  have hH : Measurable fun y : ℕ × ι => M₂.ecostN N φ b y := measurable_ecostN M₂ hφ hb
  have hl : Measurable fun l : ℕ => (l, i) := measurable_id.prodMk measurable_const
  rw [h, h0, zero_add, olawN_drawM, Function.iterate_zero_apply, lintegral_map hH hl]
  exact (rtMeasure_isProbability_and_integral L).2.2.2.1 (fun l => M₂.ecostN N φ b (l, i))

end Draw

section Solve

variable (V : SolveParams) {X ι E : Type} [MeasurableSpace X] [Inhabited X] [MeasurableSpace ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω₀ : Type} [MeasurableSpace Ω₀] (ν₀ : Measure Ω₀) [IsProbabilityMeasure ν₀]
  {pt : ℕ → (ι × E) × Ω₀ → X} (hpt : ∀ t, Measurable (pt t))
  {o : (ι × E) × Ω₀ → (ℕ → ℝ) → E} (ho : Measurable fun p : ((ι × E) × Ω₀) × (ℕ → ℝ) => o p.1 p.2)
  {a : ι → E} (ha : Measurable a)

/-- The output law of `solveM` is the mixture of the output laws of the levels. -/
theorem olawN_solveM {φ : X → ℝ} (hφ : Measurable φ) (N : NoiseSeq) (i : ι) :
    (solveM V ν₀ hpt ho ha).olawN N φ i =
      ∑ lv ∈ Finset.range (V.Lsv + 1), ENNReal.ofReal (rtLaw V.Lsv lv) • (solveAt V ν₀ hpt ho ha lv).olawN N φ i := by
  refine Measure.ext fun A hA => ?_
  have hG : Measurable (A.indicator (1 : E → ℝ≥0∞)) := measurable_one.indicator hA
  rw [finset_sum_measure_apply]
  simp only [smul_apply, smul_eq_mul]
  conv_lhs => rw [← lintegral_indicator_one hA]
  rw [solveM, lintegral_olawN_andThen_draw V.Lsv _ hφ hG N i]
  refine Eq.trans ((rtMeasure_isProbability_and_integral V.Lsv).2.2.2.1
    (fun l => ∫⁻ y', A.indicator (1 : E → ℝ≥0∞) y' ∂((caseM (solveAt V ν₀ hpt ho ha) V.Lsv).olawN N φ (l, i)))) ?_
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ V.Lsv := by
    have := Finset.mem_range.mp hl
    omega
  rw [olawN_caseM (solveAt V ν₀ hpt ho ha) hφ N V.Lsv l i hl', lintegral_indicator_one hA]

/-- The bill of `solveM` is the mixture of the bills of the levels. -/
theorem ecostN_solveM {φ : X → ℝ} (hφ : Measurable φ) {b : X → ℝ≥0∞} (hb : Measurable b) (N : NoiseSeq) (i : ι) :
    (solveM V ν₀ hpt ho ha).ecostN N φ b i =
      ∑ lv ∈ Finset.range (V.Lsv + 1), ENNReal.ofReal (rtLaw V.Lsv lv) * (solveAt V ν₀ hpt ho ha lv).ecostN N φ b i := by
  rw [solveM, ecostN_andThen_draw V.Lsv _ hφ hb N i]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ V.Lsv := by
    have := Finset.mem_range.mp hl
    omega
  rw [ecostN_caseM (solveAt V ν₀ hpt ho ha) hφ hb N V.Lsv l i hl']

/-- The output law of the level `lv`: the image of the product of the laws of the calls. -/
theorem olawN_solveAt {φ : X → ℝ} (hφ : Measurable φ) (N : NoiseSeq) (lv : ℕ) (i : ι) :
    (solveAt V ν₀ hpt ho ha lv).olawN N φ i =
      (Measure.pi fun k : Fin (callsAt V lv) => runLaw ν₀ 2 N k).map fun ω =>
        finalOut V lv (pathMap (fixedStep 2 (stepPt V pt) (stepOut V a o) φ) (callsAt V lv) (initS i) ω).2.2 := by
  have hfin : Measurable fun y : SState ι E => finalOut V lv y.2.2 :=
    (measurable_finalOut V lv).comp (measurable_snd.comp measurable_snd)
  have hS : Measurable fun q : SState ι E × (Ω₀ × (ℕ → ℝ)) =>
      fixedStep 2 (stepPt V pt) (stepOut V a o) φ q.1 q.2 :=
    measurable_fixedStep 2 (measurable_stepPt V hpt) (measurable_stepOut V ho ha) hφ
  have hP : Measurable fun ω : Fin (callsAt V lv) → Ω₀ × (ℕ → ℝ) =>
      pathMap (fixedStep 2 (stepPt V pt) (stepOut V a o) φ) (callsAt V lv) (initS i) ω :=
    (measurable_pathMap (fixedStep 2 (stepPt V pt) (stepOut V a o) φ) hS (callsAt V lv)).comp
      (measurable_const.prodMk measurable_id)
  have hf : Measurable fun ω : Fin (callsAt V lv) → Ω₀ × (ℕ → ℝ) =>
      finalOut V lv (pathMap (fixedStep 2 (stepPt V pt) (stepOut V a o) φ) (callsAt V lv) (initS i) ω).2.2 :=
    hfin.comp hP
  refine Measure.ext fun A hA => ?_
  have hBm : MeasurableSet ((fun y : SState ι E => finalOut V lv y.2.2) ⁻¹' A) := hfin hA
  have hF : Measurable (((fun y : SState ι E => finalOut V lv y.2.2) ⁻¹' A).indicator (1 : SState ι E → ℝ≥0∞)) :=
    measurable_one.indicator hBm
  have key := lintegral_olawN_iter_fixedRead ν₀ 2 (measurable_stepPt V hpt) (measurable_stepOut V ho ha) hφ hF
    (callsAt V lv) N (initS i)
  rw [Measure.map_apply hf hA, ← lintegral_indicator_one (hf hA), solveAt, olawN_comap,
    olawN_andThen_pure hφ _ hfin (initS i) hA, ← lintegral_indicator_one hBm, stepR, key]
  exact lintegral_congr fun ω => rfl

/-- The bill of the level `lv`: the sum over the calls of the mean bill of one call. -/
theorem ecostN_solveAt {φ : X → ℝ} (hφ : Measurable φ) {b : X → ℝ≥0∞} (hb : Measurable b) (N : NoiseSeq)
    (lv : ℕ) (i : ι) :
    (solveAt V ν₀ hpt ho ha lv).ecostN N φ b i =
      ∑ k ∈ Finset.range (callsAt V lv), ∫⁻ ω, (∫⁻ ω₀, ∑ t ∈ Finset.range 2,
        b (stepPt V pt t (pathMap (fixedStep 2 (stepPt V pt) (stepOut V a o) φ) k (initS i) ω, ω₀)) ∂ν₀)
          ∂(Measure.pi fun j : Fin k => runLaw ν₀ 2 N j) := by
  have hfin : Measurable fun y : SState ι E => finalOut V lv y.2.2 :=
    (measurable_finalOut V lv).comp (measurable_snd.comp measurable_snd)
  rw [solveAt, ecostN_comap, ecostN_andThen_pure hφ hb _ hfin (initS i)]
  exact ecostN_iter_fixedRead X (SState ι E) Ω₀ ν₀ 2 (stepPt V pt) (measurable_stepPt V hpt) (stepOut V a o)
    (measurable_stepOut V ho ha) φ b hφ hb (callsAt V lv) N (initS i)

/-- The plays of `solveM`: two per call, at most `m N₀ + N₀ 2^L` calls. -/
theorem bound_solveM_le : (solveM V ν₀ hpt ho ha).bound ≤ 2 * V.N0 * (V.msv + 2 ^ V.Lsv) := by
  show (drawM V.Lsv : Machine X ι (ℕ × ι)).bound + (caseM (solveAt V ν₀ hpt ho ha) V.Lsv).bound ≤
    2 * V.N0 * (V.msv + 2 ^ V.Lsv)
  rw [show (drawM V.Lsv : Machine X ι (ℕ × ι)).bound = 0 from rfl, zero_add]
  refine bound_caseM_le (solveAt V ν₀ hpt ho ha) _ V.Lsv fun lv hlv => ?_
  have hR : (stepR V ν₀ hpt ho ha).bound = 2 := rfl
  have hsA : (solveAt V ν₀ hpt ho ha lv).bound = callsAt V lv * 2 := by
    show (iter (stepR V ν₀ hpt ho ha) (callsAt V lv)).bound + 0 = _
    rw [bound_iter_eq, hR, add_zero]
  have hp : 2 ^ lv ≤ 2 ^ V.Lsv := Nat.pow_le_pow_right (by norm_num) hlv
  rw [hsA]
  show (V.msv * V.N0 + V.N0 * 2 ^ lv) * 2 ≤ 2 * V.N0 * (V.msv + 2 ^ V.Lsv)
  calc (V.msv * V.N0 + V.N0 * 2 ^ lv) * 2 = 2 * V.N0 * V.msv + 2 * V.N0 * 2 ^ lv := by ring
    _ ≤ 2 * V.N0 * V.msv + 2 * V.N0 * 2 ^ V.Lsv := by gcongr
    _ = 2 * V.N0 * (V.msv + 2 ^ V.Lsv) := by ring

end Solve

end BcoDim.Solve
