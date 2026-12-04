/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Solve.Law
public import BcoDim.Solve.BillSum
public import BcoDim.Solve.Couple
public import BcoDim.Solve.Runs
public import BcoDim.Solve.Consts
public import BcoDim.Lib.Probability.Pi.Prefix
public import BcoDim.Lib.StochApprox.LevelSum
public import BcoDim.Lib.StochApprox.SgdPi

/-!
# The bill of the solve

Call `k` of the level `λ` is one call of the oracle at the point the earlier calls reach: its mean bill is the
oracle's at that point, at most `β i` there (`OracleSpecN.cost`, `fixedRead_ecostN`). Moved to the product of the laws
of `T ≥ k` calls (`pi_map_castLE`, `pathMap_prefix`), the point is the iterate of a run, so the bill of the level is
at most the sum over its calls of the mean of `β i` at the iterates of the runs. In the loss's units,
`β i z = lev + s (ψ z - ψ Y)`, and a run of `n` steps adds at most `runBill n` (`LevelSumSpec` with the rate and the
regret of `run_sgd`).
-/

public section

open MeasureTheory BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Bandit.Machine BcoDim.Stage BcoDim.Stage.N3
open scoped ENNReal RealInnerProductSpace

namespace BcoDim.Solve

section Bill

variable (V : SolveParams) {X ι E : Type} [MeasurableSpace X] [Inhabited X] [MeasurableSpace ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω₀ : Type} [MeasurableSpace Ω₀] (ν₀ : Measure Ω₀) [IsProbabilityMeasure ν₀]
  {pt : ℕ → (ι × E) × Ω₀ → X} (hpt : ∀ t, Measurable (pt t))
  {o : (ι × E) × Ω₀ → (ℕ → ℝ) → E} (ho : Measurable fun p : ((ι × E) × Ω₀) × (ℕ → ℝ) => o p.1 p.2)
  {a : ι → E} (ha : Measurable a) {φ : X → ℝ} (hφ : Measurable φ) {b : X → ℝ≥0∞} (hb : Measurable b)
  {adm : Set ι} {g : ι → E → E} {β : ι → E → ℝ} {ν₂ : ℝ}
  (hOr : OracleSpecN ν₂ φ b (fixedRead ν₀ 2 hpt ho) adm g β) {N : NoiseSeq} (hN : N ∈ noiseN3)

omit [Inhabited X] in
include ha hφ hb hOr hN in
/-- The bill of call `k` from the start state, moved to the product of the laws of `T ≥ k` calls. -/
theorem call_bill_le (G : E → E) {i : ι} (hi : i ∈ adm) {k T : ℕ} (hk : k ≤ T) :
    ∫⁻ ω, (∫⁻ ω₀, ∑ t ∈ Finset.range 2,
        b (stepPt V pt t (pathMap (fixedStep 2 (stepPt V pt) (stepOut V a o) φ) k (initS i) ω, ω₀)) ∂ν₀)
          ∂(Measure.pi fun j : Fin k => runLaw ν₀ 2 N j) ≤
      ∫⁻ ω : Fin T → Ω₀ × (ℕ → ℝ), ENNReal.ofReal (β i (query V
        ((i, k, fun j => if j ≤ k then zAt V pt o φ G a i ω j else 0) : SState ι E)))
          ∂(Measure.pi fun j : Fin T => runLaw ν₀ 2 N j) := by
  have hH : Measurable fun s : SState ι E => ∫⁻ ω₀, ∑ t ∈ Finset.range 2, b (stepPt V pt t (s, ω₀)) ∂ν₀ :=
    Measurable.lintegral_prod_right' (Finset.measurable_sum _ fun t _ => hb.comp (measurable_stepPt V hpt t))
  have hS : Measurable fun q : SState ι E × (Ω₀ × (ℕ → ℝ)) =>
      fixedStep 2 (stepPt V pt) (stepOut V a o) φ q.1 q.2 :=
    measurable_fixedStep 2 (measurable_stepPt V hpt) (measurable_stepOut V ho ha) hφ
  have hP : Measurable fun ω : Fin k → Ω₀ × (ℕ → ℝ) =>
      pathMap (fixedStep 2 (stepPt V pt) (stepOut V a o) φ) k (initS i) ω :=
    (measurable_pathMap (fixedStep 2 (stepPt V pt) (stepOut V a o) φ) hS k).comp
      (measurable_const.prodMk measurable_id)
  have hpre := pi_map_castLE (Ω₀ × (ℕ → ℝ)) k T hk fun j : Fin T => runLaw ν₀ 2 N j
  simp only [Fin.val_castLE] at hpre
  have hr : Measurable fun ω : Fin T → Ω₀ × (ℕ → ℝ) => fun j : Fin k => ω (Fin.castLE hk j) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply _
  rw [← hpre, lintegral_map (f := fun ω : Fin k → Ω₀ × (ℕ → ℝ) => ∫⁻ ω₀, ∑ t ∈ Finset.range 2,
    b (stepPt V pt t (pathMap (fixedStep 2 (stepPt V pt) (stepOut V a o) φ) k (initS i) ω, ω₀)) ∂ν₀)
    (hH.comp hP) hr]
  refine lintegral_mono fun ω => ?_
  rw [pathMap_prefix V φ G i ω k hk]
  calc _ = (fixedRead ν₀ 2 hpt ho).ecostN N φ b
        (i, query V ((i, k, fun j => if j ≤ k then zAt V pt o φ G a i ω j else 0) : SState ι E)) :=
        (fixedRead_ecostN ν₀ 2 hpt ho hb _).symm
    _ ≤ _ := hOr.cost N hN i hi _

include ha hφ hb hOr hN in
/-- The bill of the level `lv`: at most the sum over its calls of the mean of `β i` at the points of the calls, on
the product of the laws of any `T ≥ T_lv` calls. -/
theorem ecostN_solveAt_le (G : E → E) {i : ι} (hi : i ∈ adm) {lv T : ℕ} (hT : callsAt V lv ≤ T)
    (hβ0 : ∀ z, 0 ≤ β i z)
    (hβi : ∀ k, k < callsAt V lv → Integrable (fun ω : Fin T → Ω₀ × (ℕ → ℝ) => β i (query V
      ((i, k, fun j => if j ≤ k then zAt V pt o φ G a i ω j else 0) : SState ι E)))
        (Measure.pi fun j : Fin T => runLaw ν₀ 2 N j)) :
    (solveAt V ν₀ hpt ho ha lv).ecostN N φ b i ≤ ENNReal.ofReal (∑ k ∈ Finset.range (callsAt V lv),
      ∫ ω, β i (query V ((i, k, fun j => if j ≤ k then zAt V pt o φ G a i ω j else 0) : SState ι E))
        ∂(Measure.pi fun j : Fin T => runLaw ν₀ 2 N j)) := by
  rw [ecostN_solveAt V ν₀ hpt ho ha hφ hb N lv i,
    ENNReal.ofReal_sum_of_nonneg fun k _ => integral_nonneg fun ω => hβ0 _]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkT : k ≤ T := ((Finset.mem_range.1 hk).le).trans hT
  refine (call_bill_le V ν₀ hpt ho ha hφ hb hOr hN G hi hkT).trans_eq ?_
  exact (ofReal_integral_eq_lintegral_ofReal (hβi k (Finset.mem_range.1 hk))
    (ae_of_all _ fun ω => hβ0 _)).symm

end Bill

section RunBill

variable (V : SolveParams) {X ι E : Type} [MeasurableSpace X] [MeasurableSpace ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω₀ : Type} [MeasurableSpace Ω₀] {ν₀ : Measure Ω₀} [IsProbabilityMeasure ν₀]
  {pt : ℕ → (ι × E) × Ω₀ → X} (hpt : ∀ t, Measurable (pt t))
  {o : (ι × E) × Ω₀ → (ℕ → ℝ) → E} (ho : Measurable fun p : ((ι × E) × Ω₀) × (ℕ → ℝ) => o p.1 p.2)
  {φ : X → ℝ} (hφ : Measurable φ) {b : X → ℝ≥0∞} {adm : Set ι} {g : ι → E → E} {β : ι → E → ℝ}
  (hOr : OracleSpecN (√2 * V.ν) φ b (fixedRead ν₀ 2 hpt ho) adm g β) {N : NoiseSeq} (hN : N ∈ noiseN3)
  {i : ι} (hi : i ∈ adm) {a : ι → E}

include hpt ho hφ hOr hN hi in
/-- A run of `n ≥ 1` steps adds at most `runBill n` to the bill, in the loss's units above the solution. -/
theorem run_bill_le (hV : V.Valid) {ψ : ι → E → ℝ} {Y : ι → E}
    (hψ : ∀ y z, ψ i y + ⟪g i y, z - y⟫ ≤ ψ i z) (hY : ∀ z, ψ i (Y i) + ⟪a i - Y i, z - Y i⟫ ≤ ψ i z)
    (ha' : ‖a i‖ ≤ V.amax) (hY' : ‖Y i‖ ≤ V.ρv) (T r n : ℕ) (hn : 1 ≤ n) :
    ∑ t ∈ Finset.Icc 1 n, (∫ ω, ψ i (runX V pt o φ (g i) a i ω r t)
        ∂(Measure.pi fun k : Fin T => runLaw ν₀ 2 N k) - ψ i (Y i)) ≤ runBill V ‖a i - Y i‖ n := by
  have hν0 : 0 ≤ √2 * V.ν := mul_nonneg (Real.sqrt_nonneg _) hV.ν_pos.le
  obtain ⟨hL2, hrate, hψi, hreg⟩ := run_sgd V hpt ho hφ hOr hN hi hν0 hψ hY T r
  obtain ⟨hA2, hB2⟩ := sq_le_G2sq hV ha' (norm_nonneg _) hY'
  have hQ : max ((2 * max ‖a i‖ (√2 * V.ν)) ^ 2) ((V.ts : ℝ) * ‖Y i‖ ^ 2) ≤ V.G2 ^ 2 := max_le hA2 hB2
  have hQ0 : 0 ≤ max ((2 * max ‖a i‖ (√2 * V.ν)) ^ 2) ((V.ts : ℝ) * ‖Y i‖ ^ 2) :=
    (sq_nonneg _).trans (le_max_left _ _)
  have h := sum_integral_sub_le_of_rate (Fin T → Ω₀ × (ℕ → ℝ)) (Measure.pi fun k : Fin T => runLaw ν₀ 2 N k) E
    (ψ i) (a i) (Y i) (fun t ω => runX V pt o φ (g i) a i ω r t) V.ts n _ _ hQ0 (fun _ => piRun_one) hL2 hψi
    hrate (hreg n (Y i))
  refine h.trans ?_
  unfold runBill
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ 1 + Real.log n := by linarith [Real.log_nonneg hn']
  have h1 : (V.ts : ℝ) / 2 * ‖Y i‖ ^ 2 ≤ V.ts * V.ρv ^ 2 / 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hY' 2
    have hts : (0 : ℝ) ≤ V.ts := Nat.cast_nonneg _
    nlinarith
  have h2 : (2 * max ‖a i‖ (√2 * V.ν)) ^ 2 / 2 * (1 + Real.log n) ≤ V.G2 ^ 2 / 2 * (1 + Real.log n) := by
    gcongr
  have h3 : ‖a i - Y i‖ * (‖Y i‖ + 2 * √(max ((2 * max ‖a i‖ (√2 * V.ν)) ^ 2) ((V.ts : ℝ) * ‖Y i‖ ^ 2) * n)) ≤
      ‖a i - Y i‖ * (V.ρv + 2 * √(V.G2 ^ 2 * n)) := by
    gcongr
  linarith

end RunBill

end BcoDim.Solve
