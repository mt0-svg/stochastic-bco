/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Solve.Spec
public import BcoDim.Solve.Machine
public import BcoDim.Solve.Vote
public import BcoDim.Lib.StochApprox.RtProd
public import BcoDim.Lib.StochApprox.LevelSum
public import BcoDim.Lib.StochApprox.RandomTelescope
public import BcoDim.Lib.StochApprox.Sgd
public import BcoDim.Lib.Probability.Moments.Second
public import BcoDim.Lib.Convex.ClipErr

/-!
# The accuracy of the solve: the solve proposition, items (a) to (c)

On a probability space carrying the iterates `z` of the runs, with the `m` ends of the vote independent and within
`t₀` of `Y` in mean square and the level `l ≤ L` of the last run within `t₀ 2^{-l}` (the iteration of the solve), the
output `finalOut λ z = v + clip_{c_cl} (b_λ)` with the level `λ ~ rtLaw L` drawn independently satisfies `SolveOut`
about `Y`. The bracket is `b_λ = W_λ - v`, `W_λ` the randomised telescoping estimate of the top level (`rtEst`):
`E W_Λ = E ξ_L` (the telescoping of the solve, item (i)) and `(E ‖W_Λ - Y‖²)^{1/2} ≤ (1 + (1 + √2) L) t₀^{1/2}`
(the telescoping of the solve, item (ii)); with the vote's `(E ‖v - Y‖²)^{1/2} ≤ svA t₀^{1/2}` (the vote lemma),
`(E ‖b_Λ‖²)^{1/2} ≤ C_L t₀^{1/2}` when `1 + svA ≤ svB`. Then the bias is at most
`(t₀ 2^{-L})^{1/2} + E ‖b‖²/(4 c_cl) ≤ b_sv G/D`, the mean square error about `Y` at most
`((svA + C_L) t₀^{1/2})² = t_ς`, and the output leaves `r_dev` of its mean only where the vote leaves
`6 t₀^{1/2}` of `Y`.
-/

public section

open MeasureTheory ProbabilityTheory BcoDim.Lib
open scoped ENNReal

namespace BcoDim.Solve

section Helpers

variable {α Ω F : Type} [MeasurableSpace α] [MeasurableSpace Ω] (κ : Measure α) [IsProbabilityMeasure κ]
  (μ : Measure Ω) [IsProbabilityMeasure μ] [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma integral_comp_snd_eq (g : Ω → F) : ∫ p, g p.2 ∂(κ.prod μ) = ∫ ω, g ω ∂μ := by
  rw [integral_fun_snd, probReal_univ, one_smul]

private lemma measurePreserving_snd_prod : MeasurePreserving (Prod.snd : α × Ω → Ω) (κ.prod μ) μ :=
  ⟨measurable_snd, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩

omit [NormedSpace ℝ F] in
private lemma memLp_comp_snd {g : Ω → F} (hg : MemLp g 2 μ) : MemLp (fun p : α × Ω => g p.2) 2 (κ.prod μ) :=
  hg.comp_measurePreserving (measurePreserving_snd_prod κ μ)

end Helpers

/-- Minkowski's inequality in `L²` for two functions. -/
private lemma sqrt_integral_norm_add_sq_le {Ω E : Type} [MeasurableSpace Ω] (μ : Measure Ω) [NormedAddCommGroup E]
    {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    √(∫ ω, ‖f ω + g ω‖ ^ 2 ∂μ) ≤ √(∫ ω, ‖f ω‖ ^ 2 ∂μ) + √(∫ ω, ‖g ω‖ ^ 2 ∂μ) := by
  have h := sqrt_integral_norm_sum_sq_le Ω μ E (Fin 2) Finset.univ ![f, g]
    (by intro i _; fin_cases i <;> simpa)
  simpa [Fin.sum_univ_two] using h

private lemma sum_Icc_ite_le {M : Type} [AddCommMonoid M] (L k : ℕ) (hk : k ≤ L) (f : ℕ → M) :
    ∑ l ∈ Finset.Icc 1 L, (if l ≤ k then f l else 0) = ∑ l ∈ Finset.Icc 1 k, f l := by
  rw [← Finset.sum_filter]
  congr 1
  ext l
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

section Est

variable (V : SolveParams) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The randomised telescoping estimate of the top level at the level `lv`, on the iterates `h`. -/
noncomputable def rtEst (lv : ℕ) (h : ℕ → E) : E :=
  level V h 0 + ∑ l ∈ Finset.Icc 1 V.Lsv, if l ≤ lv then (2 : ℝ) ^ l • (level V h l - level V h (l - 1)) else 0

/-- The bracket is the estimate minus the vote. -/
theorem bracket_eq_rtEst_sub (lv : ℕ) (h : ℕ → E) : bracket V lv h = rtEst V lv h - voteOut V h := by
  unfold bracket rtEst
  abel

/-- The telescoping of the solve, item (i), on every path: the `rtLaw`-mean of the estimates is the top level. -/
theorem sum_rtLaw_smul_rtEst (h : ℕ → E) (Y : E) :
    ∑ k ∈ Finset.range (V.Lsv + 1), rtLaw V.Lsv k • (rtEst V k h - Y) = level V h V.Lsv - Y := by
  have hu := sum_rtLaw_smul_telescope E V.Lsv fun l => level V h l
  have h1 : ∑ k ∈ Finset.range (V.Lsv + 1), rtLaw V.Lsv k • rtEst V k h = level V h V.Lsv := by
    rw [← hu]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [rtEst, sum_Icc_ite_le _ _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
  simp only [smul_sub, Finset.sum_sub_distrib, h1, ← Finset.sum_smul, sum_rtLaw_eq_one, one_smul]

end Est


section Acc

variable {V : SolveParams} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {z : Ω → ℕ → E}

theorem measurable_rtEst (lv : ℕ) : Measurable fun h : ℕ → E => rtEst V lv h := by
  have e : (fun h : ℕ → E => rtEst V lv h) = fun h => bracket V lv h + voteOut V h := by
    funext h
    rw [bracket_eq_rtEst_sub]
    abel
  rw [e]
  exact (measurable_bracket V lv).add (measurable_voteOut V)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
/-- The estimate of every level is square integrable when the levels `l ≤ L` are. -/
theorem memLp_rtEst (Y : E) (hlev : ∀ l, l ≤ V.Lsv → MemLp (fun ω => level V (z ω) l) 2 μ ∧
      ∫ ω, ‖level V (z ω) l - Y‖ ^ 2 ∂μ ≤ V.t0 * (2 : ℝ)⁻¹ ^ l) (lv : ℕ) :
    MemLp (fun ω => rtEst V lv (z ω)) 2 μ := by
  unfold rtEst
  refine (hlev 0 (Nat.zero_le _)).1.add (memLp_finsetSum _ fun l hl => ?_)
  have hl' := (Finset.mem_Icc.1 hl).2
  by_cases hk : l ≤ lv
  · simp only [hk, ↓reduceIte]
    exact ((hlev l hl').1.sub (hlev (l - 1) (by omega)).1).const_smul _
  · simp only [hk, ↓reduceIte]
    exact MemLp.zero

/-- The telescoping of the solve, item (ii), on the product with the level: the estimate at the drawn level is square
integrable and within `(1 + (1 + √2) L) t₀^{1/2}` of `Y` in mean square. -/
theorem rtEst_prod (hV : V.Valid) (hz : Measurable z) (Y : E)
    (hlev : ∀ l, l ≤ V.Lsv → MemLp (fun ω => level V (z ω) l) 2 μ ∧
      ∫ ω, ‖level V (z ω) l - Y‖ ^ 2 ∂μ ≤ V.t0 * (2 : ℝ)⁻¹ ^ l) :
    MemLp (fun p : ℕ × Ω => rtEst V p.1 (z p.2)) 2 ((rtMeasure V.Lsv).prod μ) ∧
      √(∫ p, ‖rtEst V p.1 (z p.2) - Y‖ ^ 2 ∂((rtMeasure V.Lsv).prod μ)) ≤
        (1 + (1 + √2) * V.Lsv) * √V.t0 := by
  let ξ : ℕ → ℕ × Ω → E := fun l p => if l ≤ V.Lsv then level V (z p.2) l else 0
  have hzl : ∀ l, Measurable fun ω => level V (z ω) l := fun l => (measurable_level V l).comp hz
  have hξL : ∀ l, MemLp (ξ l) 2 ((rtMeasure V.Lsv).prod μ) := fun l => by
    by_cases hl : l ≤ V.Lsv
    · simp only [ξ, hl, ↓reduceIte]
      exact memLp_comp_snd _ μ (hlev l hl).1
    · simp only [ξ, hl, ↓reduceIte]
      exact MemLp.zero
  have hW : ∀ p : ℕ × Ω, rtEst V p.1 (z p.2) = ξ 0 p + ∑ l ∈ Finset.Icc 1 V.Lsv,
      (if l ≤ p.1 then (2 : ℝ) ^ l • (ξ l p - ξ (l - 1) p) else 0) := by
    intro p
    unfold rtEst
    simp only [ξ, Nat.zero_le, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := (Finset.mem_Icc.1 hl).2
    simp only [hl', show l - 1 ≤ V.Lsv by omega, ↓reduceIte]
  have hmem : MemLp (fun p : ℕ × Ω => rtEst V p.1 (z p.2)) 2 ((rtMeasure V.Lsv).prod μ) := by
    have e : (fun p : ℕ × Ω => rtEst V p.1 (z p.2)) = fun p => ξ 0 p + ∑ l ∈ Finset.Icc 1 V.Lsv,
        (if l ≤ p.1 then (2 : ℝ) ^ l • (ξ l p - ξ (l - 1) p) else 0) := funext hW
    rw [e]
    refine (hξL 0).add (memLp_finsetSum _ fun l _ => ?_)
    have hs : MeasurableSet {p : ℕ × Ω | l ≤ p.1} := measurable_fst measurableSet_Ici
    have e2 : (fun p : ℕ × Ω => if l ≤ p.1 then (2 : ℝ) ^ l • (ξ l p - ξ (l - 1) p) else 0) =
        {p : ℕ × Ω | l ≤ p.1}.indicator fun p => (2 : ℝ) ^ l • (ξ l p - ξ (l - 1) p) := by
      funext p
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [e2]
    exact (((hξL l).sub (hξL (l - 1))).const_smul _).indicator hs.nullMeasurableSet
  refine ⟨hmem, ?_⟩
  have hind : ∀ l, 1 ≤ l → l ≤ V.Lsv →
      IndepFun (fun p : ℕ × Ω => p.1) (fun p => ξ l p - ξ (l - 1) p) ((rtMeasure V.Lsv).prod μ) := by
    intro l _ hl
    have e : (fun p : ℕ × Ω => ξ l p - ξ (l - 1) p) =
        fun p => (fun ω => level V (z ω) l - level V (z ω) (l - 1)) p.2 := by
      funext p
      simp only [ξ, hl, show l - 1 ≤ V.Lsv by omega, ↓reduceIte]
    rw [e]
    exact indepFun_prod (X := fun k : ℕ => k) measurable_id ((hzl l).sub (hzl (l - 1)))
  have htail : ∀ l, 1 ≤ l → l ≤ V.Lsv →
      ((rtMeasure V.Lsv).prod μ).real {p : ℕ × Ω | l ≤ p.1} ≤ (2 : ℝ)⁻¹ ^ l :=
    fun l _ hl => le_of_eq ((rtMeasure_prod V.Lsv Ω μ).1 l hl)
  have hmom : ∀ l, l ≤ V.Lsv → ∫ p, ‖ξ l p - Y‖ ^ 2 ∂((rtMeasure V.Lsv).prod μ) ≤ V.t0 * (2 : ℝ)⁻¹ ^ l := by
    intro l hl
    simp only [ξ, hl, ↓reduceIte]
    rw [integral_comp_snd_eq (rtMeasure V.Lsv) μ fun ω => ‖level V (z ω) l - Y‖ ^ 2]
    exact (hlev l hl).2
  have h := sqrt_integral_rt_sub_sq_le (ℕ × Ω) ((rtMeasure V.Lsv).prod μ) E V.Lsv ξ (fun p => p.1) Y V.t0
    (t0_pos hV).le measurable_fst hξL hind htail hmom
  refine Eq.trans_le ?_ h
  congr 1
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [hW p]

/-- The telescoping of the solve, item (i), on the product with the level: the mean of the estimate at the drawn level
is the top level's. -/
theorem integral_rtEst_sub (hz : Measurable z) (Y : E)
    (hlev : ∀ l, l ≤ V.Lsv → MemLp (fun ω => level V (z ω) l) 2 μ ∧
      ∫ ω, ‖level V (z ω) l - Y‖ ^ 2 ∂μ ≤ V.t0 * (2 : ℝ)⁻¹ ^ l) :
    ∫ p, (rtEst V p.1 (z p.2) - Y) ∂((rtMeasure V.Lsv).prod μ) = ∫ ω, (level V (z ω) V.Lsv - Y) ∂μ := by
  have hF : Measurable fun p : ℕ × Ω => rtEst V p.1 (z p.2) - Y :=
    measurable_from_prod_countable_right fun lv => ((measurable_rtEst lv).comp hz).sub_const Y
  have hsl : ∀ k, k ≤ V.Lsv → Integrable (fun ω => rtEst V k (z ω) - Y) μ :=
    fun k _ => ((memLp_rtEst Y hlev k).integrable one_le_two).sub (integrable_const Y)
  rw [((rtMeasure_prod V.Lsv Ω μ).2.1 E _ hF.aestronglyMeasurable hsl).2]
  simp_rw [← integral_smul]
  rw [← integral_finsetSum (f := fun k ω => rtLaw V.Lsv k • (rtEst V k (z ω) - Y)) _
    fun k hk => (hsl k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).smul (rtLaw V.Lsv k)]
  exact integral_congr_ae (ae_of_all _ fun ω => sum_rtLaw_smul_rtEst V (z ω) Y)

/-- The solve proposition, items (a) to (c): with the level drawn from `rtMeasure L` independently of the runs,
the law of the output satisfies `SolveOut` about `Y`. -/
theorem solveOut_of_runs (hV : V.Valid) (h37 : 37 ≤ V.svA ^ 2) (hAB : 1 + V.svA ≤ V.svB) (hz : Measurable z)
    (Y : E) (hY : ‖Y‖ ≤ V.ρv) (hind : iIndepFun (fun (j : Fin V.msv) ω => z ω ((j + 1) * V.N0)) μ)
    (hend : ∀ j : Fin V.msv, Integrable (fun ω => ‖z ω ((j + 1) * V.N0) - Y‖ ^ 2) μ ∧
      ∫ ω, ‖z ω ((j + 1) * V.N0) - Y‖ ^ 2 ∂μ ≤ V.t0)
    (hlev : ∀ l, l ≤ V.Lsv → MemLp (fun ω => level V (z ω) l) 2 μ ∧
      ∫ ω, ‖level V (z ω) l - Y‖ ^ 2 ∂μ ≤ V.t0 * (2 : ℝ)⁻¹ ^ l) :
    SolveOut V Y (((rtMeasure V.Lsv).prod μ).map fun p => finalOut V p.1 (z p.2)) := by
  have ht0 := t0_pos hV
  have hccl := ccl_pos hV
  have hρ := hV.ρv_pos
  have hCL := CLv_pos hV
  have hD := hV.D_pos
  -- the vote
  obtain ⟨hvm, hv2, hvsq, hvtail⟩ := vote_facts hV h37 μ (fun j ω => z ω ((j + 1) * V.N0)) Y hY
    (fun j => (measurable_pi_apply _).comp hz) hind (fun j => (hend j).1) (fun j => (hend j).2)
    (fun ω => voteOut V (z ω)) fun _ => rfl
  have hvb : ∀ ω, ‖voteOut V (z ω)‖ ≤ V.ρv := fun ω => (norm_clipBall_le_and_sub_le E V.ρv _ hρ).2.1
  have hvL : MemLp (fun ω => voteOut V (z ω)) 2 μ :=
    MemLp.of_bound hvm.aestronglyMeasurable V.ρv (ae_of_all _ hvb)
  -- the functions on the product
  set P : Measure (ℕ × Ω) := (rtMeasure V.Lsv).prod μ with hP
  have hbm : Measurable fun p : ℕ × Ω => bracket V p.1 (z p.2) :=
    measurable_from_prod_countable_right fun lv => (measurable_bracket V lv).comp hz
  have hcm : Measurable fun p : ℕ × Ω => clipBall V.ccl (bracket V p.1 (z p.2)) :=
    (measurable_clipBall E V.ccl).comp hbm
  have hΦm : Measurable fun p : ℕ × Ω => finalOut V p.1 (z p.2) :=
    measurable_from_prod_countable_right fun lv => (measurable_finalOut V lv).comp hz
  have hcb : ∀ p : ℕ × Ω, ‖clipBall V.ccl (bracket V p.1 (z p.2))‖ ≤ V.ccl :=
    fun p => (norm_clipBall_le_and_sub_le E V.ccl _ hccl).2.1
  have hΦb : ∀ p : ℕ × Ω, ‖finalOut V p.1 (z p.2)‖ ≤ V.ρv + V.ccl := fun p =>
    (norm_add_le _ _).trans (add_le_add (hvb p.2) (hcb p))
  have hΦL : MemLp (fun p : ℕ × Ω => finalOut V p.1 (z p.2)) 2 P :=
    MemLp.of_bound hΦm.aestronglyMeasurable _ (ae_of_all _ hΦb)
  have hΦi : Integrable (fun p : ℕ × Ω => finalOut V p.1 (z p.2)) P := hΦL.integrable one_le_two
  have hsplit : ∀ p : ℕ × Ω, finalOut V p.1 (z p.2) - Y =
      (voteOut V (z p.2) - Y) + clipBall V.ccl (bracket V p.1 (z p.2)) := fun p => by
    simp only [finalOut]
    abel
  -- the estimate and the bracket
  obtain ⟨hWL, hWsq⟩ := rtEst_prod hV hz Y hlev
  have hvPL : MemLp (fun p : ℕ × Ω => voteOut V (z p.2)) 2 P := memLp_comp_snd _ μ hvL
  have hbL : MemLp (fun p : ℕ × Ω => bracket V p.1 (z p.2)) 2 P := by
    have e : (fun p : ℕ × Ω => bracket V p.1 (z p.2)) =
        fun p => rtEst V p.1 (z p.2) - voteOut V (z p.2) :=
      funext fun p => bracket_eq_rtEst_sub V p.1 (z p.2)
    rw [e]
    exact hWL.sub hvPL
  have hvPsq : ∫ p, ‖voteOut V (z p.2) - Y‖ ^ 2 ∂P ≤ V.svA ^ 2 * V.t0 := by
    rw [hP, integral_comp_snd_eq (rtMeasure V.Lsv) μ fun ω => ‖voteOut V (z ω) - Y‖ ^ 2]
    exact hvsq
  have hsqv : √(V.svA ^ 2 * V.t0) = V.svA * √V.t0 := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hV.svA_pos.le]
  have hC : 1 + (1 + √2) * V.Lsv + V.svA ≤ V.CLv := by
    unfold SolveParams.CLv
    linarith
  have hbsq : ∫ p, ‖bracket V p.1 (z p.2)‖ ^ 2 ∂P ≤ V.CLv ^ 2 * V.t0 := by
    have hm := sqrt_integral_norm_add_sq_le P (hWL.sub (memLp_const Y)) (hvPL.sub (memLp_const Y)).neg
    simp only [Pi.neg_apply, norm_neg] at hm
    have hint : ∫ p, ‖bracket V p.1 (z p.2)‖ ^ 2 ∂P =
        ∫ p, ‖(rtEst V p.1 (z p.2) - Y) + -(voteOut V (z p.2) - Y)‖ ^ 2 ∂P := by
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [bracket_eq_rtEst_sub]
      congr 2
      abel
    have hs : √(∫ p, ‖bracket V p.1 (z p.2)‖ ^ 2 ∂P) ≤ V.CLv * √V.t0 := by
      rw [hint]
      calc _ ≤ _ := hm
        _ ≤ (1 + (1 + √2) * V.Lsv) * √V.t0 + V.svA * √V.t0 :=
          add_le_add hWsq (by rw [← hsqv]; exact Real.sqrt_le_sqrt hvPsq)
        _ = (1 + (1 + √2) * V.Lsv + V.svA) * √V.t0 := by ring
        _ ≤ V.CLv * √V.t0 := mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)
    have h0 : 0 ≤ ∫ p, ‖bracket V p.1 (z p.2)‖ ^ 2 ∂P := integral_nonneg fun p => sq_nonneg _
    calc ∫ p, ‖bracket V p.1 (z p.2)‖ ^ 2 ∂P = (√(∫ p, ‖bracket V p.1 (z p.2)‖ ^ 2 ∂P)) ^ 2 :=
          (Real.sq_sqrt h0).symm
      _ ≤ (V.CLv * √V.t0) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
      _ = V.CLv ^ 2 * V.t0 := by rw [mul_pow, Real.sq_sqrt ht0.le]
  have hbsqi : Integrable (fun p : ℕ × Ω => ‖bracket V p.1 (z p.2)‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hbm.aestronglyMeasurable).1 hbL
  -- the bias
  have hclip : ∀ p : ℕ × Ω, ‖bracket V p.1 (z p.2) - clipBall V.ccl (bracket V p.1 (z p.2))‖ ≤
      ‖bracket V p.1 (z p.2)‖ ^ 2 / (4 * V.ccl) := fun p => by
    rw [norm_sub_rev]
    exact (norm_clipBall_le_and_sub_le E V.ccl _ hccl).2.2
  have hdi : Integrable (fun p : ℕ × Ω => bracket V p.1 (z p.2) - clipBall V.ccl (bracket V p.1 (z p.2))) P :=
    Integrable.mono' (hbsqi.div_const (4 * V.ccl)) (hbm.sub hcm).aestronglyMeasurable (ae_of_all _ hclip)
  have hWi : Integrable (fun p : ℕ × Ω => rtEst V p.1 (z p.2) - Y) P :=
    (hWL.integrable one_le_two).sub (integrable_const Y)
  have hmY : (∫ p, finalOut V p.1 (z p.2) ∂P) - Y = (∫ p, (rtEst V p.1 (z p.2) - Y) ∂P) -
      ∫ p, (bracket V p.1 (z p.2) - clipBall V.ccl (bracket V p.1 (z p.2))) ∂P := by
    rw [← integral_sub hWi hdi]
    have e : (∫ p, finalOut V p.1 (z p.2) ∂P) - Y = ∫ p, (finalOut V p.1 (z p.2) - Y) ∂P := by
      rw [integral_sub hΦi (integrable_const Y), integral_const, probReal_univ, one_smul]
    rw [e]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [finalOut, bracket_eq_rtEst_sub]
    abel
  have hT : ‖∫ p, (rtEst V p.1 (z p.2) - Y) ∂P‖ ≤ V.bsv * V.G / (2 * V.D) := by
    rw [hP, integral_rtEst_sub hz Y hlev]
    have e : ∫ ω, (level V (z ω) V.Lsv - Y) ∂μ = (∫ ω, level V (z ω) V.Lsv ∂μ) - Y := by
      rw [integral_sub ((hlev _ le_rfl).1.integrable one_le_two) (integrable_const Y), integral_const,
        probReal_univ, one_smul]
    rw [e]
    exact (norm_integral_sub_le_sqrt Ω μ E _ Y (hlev _ le_rfl).1).trans
      ((Real.sqrt_le_sqrt (hlev _ le_rfl).2).trans (sqrt_top_le hV))
  have hK : ‖∫ p, (bracket V p.1 (z p.2) - clipBall V.ccl (bracket V p.1 (z p.2))) ∂P‖ ≤
      V.bsv * V.G / (2 * V.D) := by
    calc _ ≤ ∫ p, ‖bracket V p.1 (z p.2) - clipBall V.ccl (bracket V p.1 (z p.2))‖ ∂P :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ p, ‖bracket V p.1 (z p.2)‖ ^ 2 / (4 * V.ccl) ∂P :=
          integral_mono hdi.norm (hbsqi.div_const _) hclip
      _ = (∫ p, ‖bracket V p.1 (z p.2)‖ ^ 2 ∂P) / (4 * V.ccl) := integral_div _ _
      _ ≤ V.CLv ^ 2 * V.t0 / (4 * V.ccl) := by gcongr
      _ = V.bsv * V.G / (2 * V.D) := clip_err_eq hV
  have hbias : ‖(∫ p, finalOut V p.1 (z p.2) ∂P) - Y‖ ≤ V.bsv * V.G / V.D := by
    rw [hmY]
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ V.bsv * V.G / (2 * V.D) + V.bsv * V.G / (2 * V.D) := add_le_add hT hK
      _ = V.bsv * V.G / V.D := by field_simp; ring
  -- the mean square error about `Y`
  have hΦsq : ∫ p, ‖finalOut V p.1 (z p.2) - Y‖ ^ 2 ∂P ≤ V.tς := by
    have hcL : MemLp (fun p : ℕ × Ω => clipBall V.ccl (bracket V p.1 (z p.2))) 2 P :=
      MemLp.of_bound hcm.aestronglyMeasurable _ (ae_of_all _ hcb)
    have hmk := sqrt_integral_norm_add_sq_le P (hvPL.sub (memLp_const Y)) hcL
    have hint : ∫ p, ‖finalOut V p.1 (z p.2) - Y‖ ^ 2 ∂P =
        ∫ p, ‖(voteOut V (z p.2) - Y) + clipBall V.ccl (bracket V p.1 (z p.2))‖ ^ 2 ∂P :=
      integral_congr_ae (ae_of_all _ fun p => by simp only [hsplit p])
    have hc2 : ∫ p, ‖clipBall V.ccl (bracket V p.1 (z p.2))‖ ^ 2 ∂P ≤ ∫ p, ‖bracket V p.1 (z p.2)‖ ^ 2 ∂P :=
      integral_mono ((memLp_two_iff_integrable_sq_norm hcm.aestronglyMeasurable).1 hcL) hbsqi fun p =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_clipBall_le_and_sub_le E V.ccl _ hccl).1 2
    have hsc : √(V.CLv ^ 2 * V.t0) = V.CLv * √V.t0 := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hCL.le]
    have hs : √(∫ p, ‖finalOut V p.1 (z p.2) - Y‖ ^ 2 ∂P) ≤ √V.tς := by
      rw [hint, sqrt_tς_eq hV]
      calc _ ≤ _ := hmk
        _ ≤ V.svA * √V.t0 + V.CLv * √V.t0 :=
          add_le_add (by rw [← hsqv]; exact Real.sqrt_le_sqrt hvPsq)
            (by rw [← hsc]; exact Real.sqrt_le_sqrt (hc2.trans hbsq))
        _ = (V.svA + V.CLv) * √V.t0 := by ring
    exact (Real.sqrt_le_sqrt_iff (tς_pos hV).le).1 hs
  -- the law of the output
  have hmap : ∫ x, x ∂(P.map fun p => finalOut V p.1 (z p.2)) = ∫ p, finalOut V p.1 (z p.2) ∂P :=
    integral_map hΦm.aemeasurable aestronglyMeasurable_id
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (memLp_map_measure_iff aestronglyMeasurable_id hΦm.aemeasurable).2 hΦL
  · unfold sbar
    rw [hmap]
    calc V.D * ‖(∫ p, finalOut V p.1 (z p.2) ∂P) - Y‖ ≤ V.D * (V.bsv * V.G / V.D) :=
          mul_le_mul_of_nonneg_left hbias hD.le
      _ = V.bsv * V.G := by field_simp
  · unfold scent
    rw [hmap]
    have hg : AEStronglyMeasurable (fun x : E => ‖x - ∫ p, finalOut V p.1 (z p.2) ∂P‖ ^ 2)
        (P.map fun p => finalOut V p.1 (z p.2)) :=
      ((continuous_id.sub continuous_const).norm.pow 2).aestronglyMeasurable
    rw [integral_map hΦm.aemeasurable hg]
    exact (integral_norm_sq_sub_integral_le (ℕ × Ω) P E _ Y hΦL).trans hΦsq
  · unfold scent
    rw [hmap]
    set m := ∫ p, finalOut V p.1 (z p.2) ∂P with hm
    have hS : MeasurableSet {x : E | devR V < ‖x - m‖} :=
      measurableSet_lt measurable_const (measurable_id.sub_const m).norm
    have hS2 : MeasurableSet {ω | 6 * √V.t0 < ‖voteOut V (z ω) - Y‖} :=
      measurableSet_lt measurable_const (hvm.sub_const Y).norm
    have hsub : (fun p : ℕ × Ω => finalOut V p.1 (z p.2)) ⁻¹' {x | devR V < ‖x - m‖} ⊆
        Prod.snd ⁻¹' {ω | 6 * √V.t0 < ‖voteOut V (z ω) - Y‖} := by
      intro p hp
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hp ⊢
      by_contra h
      have h' : ‖voteOut V (z p.2) - Y‖ ≤ 6 * √V.t0 := not_lt.mp h
      have h1 : ‖finalOut V p.1 (z p.2) - m‖ ≤
          ‖voteOut V (z p.2) - Y‖ + ‖clipBall V.ccl (bracket V p.1 (z p.2))‖ + ‖m - Y‖ := by
        have e : finalOut V p.1 (z p.2) - m =
            (voteOut V (z p.2) - Y) + clipBall V.ccl (bracket V p.1 (z p.2)) - (m - Y) := by
          rw [← hsplit p]
          abel
        rw [e]
        exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      unfold devR at hp
      linarith [hcb p]
    rw [Measure.map_apply hΦm hS]
    refine (measure_mono hsub).trans ?_
    rw [(measurePreserving_snd_prod _ μ).measure_preimage hS2.nullMeasurableSet,
      ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hvtail
  · have hS3 : MeasurableSet {x : E | ‖x - Y‖ ≤ 2 * V.ρv + V.ccl} :=
      measurableSet_le (measurable_id.sub_const Y).norm measurable_const
    rw [ae_map_iff hΦm.aemeasurable hS3]
    refine ae_of_all _ fun p => ?_
    rw [hsplit p]
    exact (norm_add_le _ _).trans (add_le_add (hv2 p.2) (hcb p))

end Acc

end BcoDim.Solve
