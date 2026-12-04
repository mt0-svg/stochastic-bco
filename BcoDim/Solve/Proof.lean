/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Solve.Spec
public import BcoDim.Solve.Machine
public import BcoDim.Solve.Output
public import BcoDim.Solve.Accuracy
public import BcoDim.Solve.Ends
public import BcoDim.Solve.Bill
public import BcoDim.Solve.Index
public import BcoDim.Solve.Runs
public import BcoDim.Solve.Consts
public import BcoDim.Lib.StochApprox.RtMeasure

/-!
# Proposition G.5 of the paper as a machine

The proof of `LemmaSolveN`: the machine `solveM` (Procedure SOLVE, BcoDim/Solve/Machine.lean) has at most
`2 N₀ (m + 2^L)` plays (`bound_solveM_le`); its output law is the image of `rtMeasure L ⊗ μ_L` (`olawN_solveM_eq`),
on which every run satisfies Lemma G.1 of the paper (`run_sgd`), the ends of the vote are independent
(`iIndepFun_ends`), so `solveOut_of_runs` gives `SolveOut`; its bill is the `rtLaw`-mixture of the levels' bills, each
at most the mean of `β i` at the calls' points (`ecostN_solveAt_le`), which the runs bound by `runBill` (`run_bill_le`),
and the mixture is at most `solveBill` (`sum_rtLaw_bill_le`).
-/

public section

open MeasureTheory ProbabilityTheory BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Bandit.Machine BcoDim.Stage BcoDim.Stage.N3
open scoped ENNReal RealInnerProductSpace

namespace BcoDim.Solve

section Proof

variable (V : SolveParams) {X ι E : Type} [MeasurableSpace X] [Inhabited X] [MeasurableSpace ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω₀ : Type} [MeasurableSpace Ω₀] (ν₀ : Measure Ω₀) [IsProbabilityMeasure ν₀]
  {pt : ℕ → (ι × E) × Ω₀ → X} (hpt : ∀ t, Measurable (pt t))
  {o : (ι × E) × Ω₀ → (ℕ → ℝ) → E} (ho : Measurable fun p : ((ι × E) × Ω₀) × (ℕ → ℝ) => o p.1 p.2)
  {a : ι → E} (ha : Measurable a) {φ : X → ℝ} (hφ : Measurable φ) {b : X → ℝ≥0∞} (hb : Measurable b)
  {adm : Set ι} {g : ι → E → E} {β : ι → E → ℝ}
  (hOr : OracleSpecN (√2 * V.ν) φ b (fixedRead ν₀ 2 hpt ho) adm g β) {N : NoiseSeq} (hN : N ∈ noiseN3)
  {i : ι} (hi : i ∈ adm) {ψ : ι → E → ℝ} {Y : ι → E}

include hφ hOr hN hi in
/-- Proposition G.5 (a) to (c) of the paper for the machine: its output law satisfies `SolveOut` about `Y i`. -/
theorem solveOut_solveM (hV : V.Valid) (h37 : 37 ≤ V.svA ^ 2) (hAB : 1 + V.svA ≤ V.svB)
    (hψ : ∀ y z, ψ i y + ⟪g i y, z - y⟫ ≤ ψ i z) (hY : ∀ z, ψ i (Y i) + ⟪a i - Y i, z - Y i⟫ ≤ ψ i z)
    (ha' : ‖a i‖ ≤ V.amax) (hY' : ‖Y i‖ ≤ V.ρv) :
    SolveOut V (Y i) ((solveM V ν₀ hpt ho ha).olawN N φ i) := by
  have hG := measurable_meanField hpt ho hφ hOr hN hi
  have hN0 := one_le_N0 hV
  have hν0 : 0 ≤ √2 * V.ν := mul_nonneg (Real.sqrt_nonneg _) hV.ν_pos.le
  rw [olawN_solveM_eq V ν₀ hpt ho ha hφ hG N i]
  refine solveOut_of_runs hV h37 hAB (measurable_zAt V hpt ho hφ hG i _) (Y i) hY'
    (iIndepFun_ends V ν₀ hpt ho hφ hG hN0 i N _) (fun j => ?_) (fun l hl => ?_)
  · obtain ⟨hL2, hrate, -, -⟩ := run_sgd V hpt ho hφ hOr hN hi hν0 hψ hY (callsAt V V.Lsv) j
    have e : ∀ ω : Fin (callsAt V V.Lsv) → Ω₀ × (ℕ → ℝ),
        zAt V pt o φ (g i) a i ω ((j + 1) * V.N0) = runX V pt o φ (g i) a i ω j (V.N0 + 1) :=
      fun ω => zAt_end V φ (g i) hN0 i ω j j.2
    have hm := (hL2 (V.N0 + 1) (by omega)).sub (memLp_const (Y i))
    simp only [e]
    refine ⟨(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm, (hrate V.N0 hN0).trans ?_⟩
    have h := rate_le hV ha' (norm_nonneg _) hY' 0 V.N0 (by simp)
    simpa using h
  · obtain ⟨hL2, hrate, -, -⟩ := run_sgd V hpt ho hφ hOr hN hi hν0 hψ hY (callsAt V V.Lsv) V.msv
    have e : ∀ ω : Fin (callsAt V V.Lsv) → Ω₀ × (ℕ → ℝ),
        level V (zAt V pt o φ (g i) a i ω) l = runX V pt o φ (g i) a i ω V.msv (V.N0 * 2 ^ l + 1) :=
      fun ω => zAt_level V φ (g i) hN0 i ω l
    have hpos : 1 ≤ V.N0 * 2 ^ l := Nat.mul_pos hN0 (Nat.two_pow_pos l)
    simp only [e]
    exact ⟨hL2 _ (by omega), (hrate _ hpos).trans (rate_le hV ha' (norm_nonneg _) hY' l _ le_rfl)⟩

include hφ hb hOr hN hi in
/-- Proposition G.5 (d) and (e) of the paper for the machine: its mean bill is at most `solveBill`. -/
theorem ecostN_solveM_le (hV : V.Valid) {lev s : ι → ℝ} (hβ : ∀ z, β i z = lev i + s i * (ψ i z - ψ i (Y i)))
    (hs : 0 ≤ s i) (hβ0 : ∀ z, 0 ≤ lev i + s i * (ψ i z - ψ i (Y i)))
    (hψ : ∀ y z, ψ i y + ⟪g i y, z - y⟫ ≤ ψ i z) (hY : ∀ z, ψ i (Y i) + ⟪a i - Y i, z - Y i⟫ ≤ ψ i z)
    (ha' : ‖a i‖ ≤ V.amax) (hY' : ‖Y i‖ ≤ V.ρv) :
    (solveM V ν₀ hpt ho ha).ecostN N φ b i ≤ ENNReal.ofReal (solveBill V (lev i) (s i) ‖a i - Y i‖) := by
  have hN0 := one_le_N0 hV
  have hν0 : 0 ≤ √2 * V.ν := mul_nonneg (Real.sqrt_nonneg _) hV.ν_pos.le
  have hsg := fun r => run_sgd V hpt ho hφ hOr hN hi hν0 hψ hY (callsAt V V.Lsv) r
  -- the point of call `k`, a run's iterate
  have hq : ∀ (k : ℕ) (ω : Fin (callsAt V V.Lsv) → Ω₀ × (ℕ → ℝ)),
      query V ((i, k, fun j => if j ≤ k then zAt V pt o φ (g i) a i ω j else 0) : SState ι E) =
        if k < V.msv * V.N0 then runX V pt o φ (g i) a i ω (k / V.N0) (k % V.N0 + 1)
        else runX V pt o φ (g i) a i ω V.msv (k - V.msv * V.N0 + 1) :=
    fun k ω => query_eq_runX V φ (g i) i ω k
  have hqψ : ∀ k, Integrable (fun ω : Fin (callsAt V V.Lsv) → Ω₀ × (ℕ → ℝ) => ψ i (query V
      ((i, k, fun j => if j ≤ k then zAt V pt o φ (g i) a i ω j else 0) : SState ι E)))
        (Measure.pi fun j : Fin (callsAt V V.Lsv) => runLaw ν₀ 2 N j) := by
    intro k
    by_cases hk : k < V.msv * V.N0
    · simp only [hq, hk, ↓reduceIte]
      exact (hsg _).2.2.1 _ (by omega)
    · simp only [hq, hk, ↓reduceIte]
      exact (hsg _).2.2.1 _ (by omega)
  have hβi : ∀ k, Integrable (fun ω : Fin (callsAt V V.Lsv) → Ω₀ × (ℕ → ℝ) => β i (query V
      ((i, k, fun j => if j ≤ k then zAt V pt o φ (g i) a i ω j else 0) : SState ι E)))
        (Measure.pi fun j : Fin (callsAt V V.Lsv) => runLaw ν₀ 2 N j) := by
    intro k
    simp only [hβ]
    exact (integrable_const _).add (((hqψ k).sub (integrable_const _)).const_mul _)
  have hβint : ∀ k, ∫ ω, β i (query V
      ((i, k, fun j => if j ≤ k then zAt V pt o φ (g i) a i ω j else 0) : SState ι E))
        ∂(Measure.pi fun j : Fin (callsAt V V.Lsv) => runLaw ν₀ 2 N j) =
      lev i + s i * ((∫ ω, ψ i (query V
        ((i, k, fun j => if j ≤ k then zAt V pt o φ (g i) a i ω j else 0) : SState ι E))
          ∂(Measure.pi fun j : Fin (callsAt V V.Lsv) => runLaw ν₀ 2 N j)) - ψ i (Y i)) := by
    intro k
    simp only [hβ]
    have h1 : Integrable (fun ω : Fin (callsAt V V.Lsv) → Ω₀ × (ℕ → ℝ) => s i * (ψ i (query V
        ((i, k, fun j => if j ≤ k then zAt V pt o φ (g i) a i ω j else 0) : SState ι E)) - ψ i (Y i)))
          (Measure.pi fun j : Fin (callsAt V V.Lsv) => runLaw ν₀ 2 N j) :=
      ((hqψ k).sub (integrable_const _)).const_mul _
    rw [integral_add (integrable_const _) h1, integral_const_mul, integral_sub (hqψ k) (integrable_const _),
      integral_const, integral_const, probReal_univ, one_smul, one_smul]
  -- the runs' sums
  let F : ℕ → ℕ → ℝ := fun r t => (∫ ω, ψ i (runX V pt o φ (g i) a i ω r t)
    ∂(Measure.pi fun j : Fin (callsAt V V.Lsv) => runLaw ν₀ 2 N j)) - ψ i (Y i)
  let R : ℕ → ℝ := fun lv => ∑ k ∈ Finset.range (callsAt V lv), ((∫ ω, ψ i (query V
      ((i, k, fun j => if j ≤ k then zAt V pt o φ (g i) a i ω j else 0) : SState ι E))
        ∂(Measure.pi fun j : Fin (callsAt V V.Lsv) => runLaw ν₀ 2 N j)) - ψ i (Y i))
  have hRF : ∀ lv, R lv = ∑ k ∈ Finset.range (V.msv * V.N0 + V.N0 * 2 ^ lv),
      (if k < V.msv * V.N0 then F (k / V.N0) (k % V.N0 + 1) else F V.msv (k - V.msv * V.N0 + 1)) := by
    intro lv
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k < V.msv * V.N0
    · simp only [F, hq, hk, ↓reduceIte]
    · simp only [F, hq, hk, ↓reduceIte]
  have hR : ∀ lv, lv ≤ V.Lsv → R lv ≤ V.msv * runBill V ‖a i - Y i‖ V.N0 +
      runBill V ‖a i - Y i‖ (V.N0 * 2 ^ lv) := by
    intro lv _
    rw [hRF, sum_range_runs _ _ _ hN0 F]
    have h1 : ∑ r ∈ Finset.range V.msv, ∑ t ∈ Finset.Icc 1 V.N0, F r t ≤
        ∑ r ∈ Finset.range V.msv, runBill V ‖a i - Y i‖ V.N0 :=
      Finset.sum_le_sum fun r _ =>
        run_bill_le V hpt ho hφ hOr hN hi hV hψ hY ha' hY' (callsAt V V.Lsv) r V.N0 hN0
    have h2 : ∑ t ∈ Finset.Icc 1 (V.N0 * 2 ^ lv), F V.msv t ≤ runBill V ‖a i - Y i‖ (V.N0 * 2 ^ lv) :=
      run_bill_le V hpt ho hφ hOr hN hi hV hψ hY ha' hY' (callsAt V V.Lsv) V.msv _
        (Nat.mul_pos hN0 (Nat.two_pow_pos lv))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    linarith
  -- the levels' bills
  have hx : ∀ lv, ∑ k ∈ Finset.range (callsAt V lv), ∫ ω, β i (query V
      ((i, k, fun j => if j ≤ k then zAt V pt o φ (g i) a i ω j else 0) : SState ι E))
        ∂(Measure.pi fun j : Fin (callsAt V V.Lsv) => runLaw ν₀ 2 N j) =
      ((callsAt V lv : ℕ) : ℝ) * lev i + s i * R lv := by
    intro lv
    simp only [hβint, R, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.mul_sum]
  have hlvb : ∀ lv ∈ Finset.range (V.Lsv + 1), (solveAt V ν₀ hpt ho ha lv).ecostN N φ b i ≤
      ENNReal.ofReal (((callsAt V lv : ℕ) : ℝ) * lev i + s i * R lv) := by
    intro lv hlv
    rw [← hx]
    exact ecostN_solveAt_le V ν₀ hpt ho ha hφ hb hOr hN (g i) hi
      (callsAt_mono V (Nat.lt_succ_iff.1 (Finset.mem_range.1 hlv))) (fun z => (hβ z).symm ▸ hβ0 z)
      fun k _ => hβi k
  have hx0 : ∀ lv, 0 ≤ ((callsAt V lv : ℕ) : ℝ) * lev i + s i * R lv := fun lv => by
    rw [← hx]
    exact Finset.sum_nonneg fun k _ => integral_nonneg fun ω => (hβ _).symm ▸ hβ0 _
  have hw : ∀ lv, 0 ≤ rtLaw V.Lsv lv := (rtMeasure_isProbability_and_integral V.Lsv).1
  rw [ecostN_solveM V ν₀ hpt ho ha hφ hb N i]
  calc ∑ lv ∈ Finset.range (V.Lsv + 1), ENNReal.ofReal (rtLaw V.Lsv lv) * (solveAt V ν₀ hpt ho ha lv).ecostN N φ b i
      ≤ ∑ lv ∈ Finset.range (V.Lsv + 1), ENNReal.ofReal (rtLaw V.Lsv lv) *
          ENNReal.ofReal (((callsAt V lv : ℕ) : ℝ) * lev i + s i * R lv) :=
        Finset.sum_le_sum fun lv hlv => by gcongr; exact hlvb lv hlv
    _ = ENNReal.ofReal (∑ lv ∈ Finset.range (V.Lsv + 1),
          rtLaw V.Lsv lv * (((callsAt V lv : ℕ) : ℝ) * lev i + s i * R lv)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun lv _ => mul_nonneg (hw lv) (hx0 lv)]
        exact Finset.sum_congr rfl fun lv _ => (ENNReal.ofReal_mul (hw lv)).symm
    _ ≤ ENNReal.ofReal (solveBill V (lev i) (s i) ‖a i - Y i‖) :=
        ENNReal.ofReal_le_ofReal (sum_rtLaw_bill_le hV hs (norm_nonneg _) R hR)

end Proof

/-- Proposition G.5 of the paper as a machine. -/
theorem lemmaSolveN : LemmaSolveN := by
  intro X ι E _ _ _ _ _ _ _ _ V hV h37 hAB Ω₀ _ ν₀ _ pt hpt o ho a ha
  refine ⟨solveM V ν₀ hpt ho ha, fun φ b adm ψ g Y lev s hφ hb hOr hψ hY hs hβ0 ha' hY' =>
    ⟨bound_solveM_le V ν₀ hpt ho ha, fun N hN i hi => ?_, fun N hN i hi => ?_⟩⟩
  · exact solveOut_solveM V ν₀ hpt ho ha hφ hOr hN hi hV h37 hAB (hψ i hi) (hY i hi) (ha' i hi) (hY' i hi)
  · exact ecostN_solveM_le V ν₀ hpt ho ha hφ hb hOr hN hi hV (fun _ => rfl) (hs i hi) (hβ0 i hi) (hψ i hi)
      (hY i hi) (ha' i hi) (hY' i hi)

end BcoDim.Solve
