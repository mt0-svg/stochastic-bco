/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Solve.SpecHyp
public import BcoDim.Solve.HypMaps
public import BcoDim.Solve.HypProx
public import BcoDim.Solve.HypRadius
public import BcoDim.Solve.Proof
public import BcoDim.Solve.Out
public import BcoDim.Solve.Oracle
public import BcoDim.Solve.OracleGrad
public import BcoDim.Solve.SpecOracle
public import Mathlib.Tactic.Linter.HaveILetI

/-!
# The count's `SolveHyp` from the solve (the solve in the run at the count's inputs)

`solveHyp_of_solve : SolveHypSpec`. The machine is `lemmaSolveN`'s on the inputs `i = (o, v, a, ĉ)`, with the
antithetic oracle at the scale `1/2` on the frame `E` itself: the query `q₀ i + A_i z` with `q₀ i = o + λ' ĉ/ε` and
`A_i = peelA λ' ε v` (self-adjoint), the read-out `A_i`, the factor `c = κ_f/λ'²`, the input `a`. At an admissible input
(`OnFam v`, `a ∈ S^⊥`, `ĉ ∈ S`, the norms within `a_max`, `c_max`, `o` the origin) the solve's objective
`‖z - a‖²/2 + ψ_i z`, `ψ_i z = c M(q₀ i + A_i z)` (`solveObj`), has a minimiser `Y i` (`exists_isMin_solveObj`), at
which `a - Y i` is a subgradient of the convex `ψ_i` (`subgradient_of_isMinOn_prox`) and `‖Y i‖ ≤ ρ_v`
(`norm_le_of_isMin_solveObj` and item 4). The oracle is unbiased for the gradient field of `ψ_i` (`antiRead_moments`,
`oracleAnti_grad`), with second moment at most `c² (3 e Λ² + 2) λ'² (dim E - r + r/ε) ≤ 2 ν²` (`integral_norm_peelA_sq`
and item 2 at `r = nnz v ≤ m`); the bill is not read (`b = 0`). So the output law satisfies `SolveOut` about `Y i`, and
its image by `Π_{S^⊥}` satisfies `SolveOut` about `Π_{S^⊥} Y i = keptPoint` (`solveOut_map`, `keptPoint_eq`), hence
`SolveOutC` by items 1 and 3.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count BcoDim.Stage

namespace BcoDim.Solve

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}

omit [FiniteDimensional ℝ E] in
/-- A convex function composed with an affine map and scaled by `k ≥ 0` is convex. -/
private lemma convexOn_mul_comp_affine {M : E → ℝ} (hM : ConvexOn ℝ Set.univ M) (q₀ : E) (A : E →L[ℝ] E) {k : ℝ}
    (hk : 0 ≤ k) : ConvexOn ℝ Set.univ fun z => k * M (q₀ + A z) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h := hM.2 (Set.mem_univ (q₀ + A x)) (Set.mem_univ (q₀ + A y)) ha hb hab
  have e : q₀ + A (a • x + b • y) = a • (q₀ + A x) + b • (q₀ + A y) := by
    rw [map_add, map_smul, map_smul, smul_add, smul_add]
    calc q₀ + (a • A x + b • A y) = (a + b) • q₀ + (a • A x + b • A y) := by rw [hab, one_smul]
      _ = _ := by rw [add_smul]; abel
  simp only [smul_eq_mul] at h ⊢
  rw [e]
  calc k * M (a • (q₀ + A x) + b • (q₀ + A y)) ≤ k * (a * M (q₀ + A x) + b * M (q₀ + A y)) :=
        mul_le_mul_of_nonneg_left h hk
    _ = a * (k * M (q₀ + A x)) + b * (k * M (q₀ + A y)) := by ring

/-- The query of the solve at an admissible input, in the variables of `solveObj`. -/
lemma hyp_query_eq {v : Fin m → E} (hv : OnFam v) (o c : E) (lam ε : ℝ) (z : E) :
    o + lam • ε⁻¹ • c + peelA lam ε v z =
      o + lam • (ε⁻¹ • c + (z - (fspan v).starProjection z) + (√ε)⁻¹ • (fspan v).starProjection z) := by
  rw [peelA_apply, starProjection_fspan hv, add_assoc, ← smul_add, add_assoc]

section Machine

variable (C : CountParams) (m : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The solve's inputs at the count: the origin, the family, `a` and `ĉ`. -/
abbrev HypIn := E × (Fin m → E) × E × E

/-- The solve's query at the input `i = (o, v, a, ĉ)` and the variable `z`: `o + λ' ĉ/ε + peelA λ' ε v z`. -/
@[expose] noncomputable def hypQ (p : HypIn m E × E) : E :=
  p.1.1 + C.lam • C.ε⁻¹ • p.1.2.2.2 + peelA C.lam C.ε p.1.2.1 p.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma continuous_hypT : Continuous fun p : HypIn m E × E => peelA C.lam C.ε p.1.2.1 p.2 :=
  continuous_peelA_comp C.lam C.ε (f := fun p : HypIn m E × E => p.1.2.1) (g := fun p => p.2) (by fun_prop)
    (by fun_prop)

lemma measurable_hypT : Measurable fun p : HypIn m E × E => peelA C.lam C.ε p.1.2.1 p.2 :=
  (continuous_hypT C m E).measurable

lemma measurable_hypQ : Measurable (hypQ C m E) := by
  have hc0 : Continuous fun p : HypIn m E × E => p.1.1 + C.lam • C.ε⁻¹ • p.1.2.2.2 := by fun_prop
  exact (hc0.add (continuous_hypT C m E)).measurable

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma measurable_hypFr : Measurable fun p : HypIn m E × E => (fun (_ : HypIn m E) (x : E) => x) p.1 p.2 :=
  measurable_snd

/-- The solve's oracle at the count: the antithetic pair at the scale `1/2` on the query `hypQ`, read out by
`(κ_f/λ'²) peelA λ' ε v`. -/
@[expose] noncomputable def hypRead : Machine E (HypIn m E × E) E :=
  antiRead (fun (_ : HypIn m E) (x : E) => x) (measurable_hypFr m E) (hypQ C m E) (measurable_hypQ C m E) (1 / 2)
    (fun i : HypIn m E => peelA C.lam C.ε i.2.1) (measurable_hypT C m E) (C.κf / C.lam ^ 2)

/-- The solve's machine at the count: `lemmaSolveN`'s with the oracle `hypRead` and the input `a`, chosen. -/
noncomputable def hypSv (V : SolveParams) (hV : V.Valid) (h37 : 37 ≤ V.svA ^ 2) (hAB : 1 + V.svA ≤ V.svB) :
    Machine E (HypIn m E) E := by
  letI : Inhabited E := ⟨0⟩
  exact Classical.choose (lemmaSolveN E (HypIn m E) E V hV h37 hAB E (stdGaussian E)
    (measurable_antiPt (fr := fun (_ : HypIn m E) (x : E) => x) (measurable_hypFr m E) (measurable_hypQ C m E) (1 / 2))
    (measurable_antiOut (T := fun i : HypIn m E => peelA C.lam C.ε i.2.1) (measurable_hypT C m E)
      (C.κf / C.lam ^ 2)) (fun i => i.2.2.1) measurable_snd.snd.fst)

/-- `LemmaSolveN` for the machine `hypSv`. -/
theorem hypSv_spec (V : SolveParams) (hV : V.Valid) (h37 : 37 ≤ V.svA ^ 2) (hAB : 1 + V.svA ≤ V.svB)
    (φ : E → ℝ) (b : E → ℝ≥0∞) (adm : Set (HypIn m E)) (ψ : HypIn m E → E → ℝ) (g : HypIn m E → E → E)
    (Y : HypIn m E → E) (lev s : HypIn m E → ℝ) (hφ : Measurable φ) (hb : Measurable b)
    (hO : OracleSpecN (√2 * V.ν) φ b (hypRead C m E) adm g fun i z => lev i + s i * (ψ i z - ψ i (Y i)))
    (hg : ∀ i ∈ adm, ∀ y z, ψ i y + ⟪g i y, z - y⟫ ≤ ψ i z)
    (hY : ∀ i ∈ adm, ∀ z, ψ i (Y i) + ⟪i.2.2.1 - Y i, z - Y i⟫ ≤ ψ i z)
    (hs : ∀ i ∈ adm, 0 ≤ s i) (hlev : ∀ i ∈ adm, ∀ z, 0 ≤ lev i + s i * (ψ i z - ψ i (Y i)))
    (ha : ∀ i ∈ adm, ‖i.2.2.1‖ ≤ V.amax) (hρ : ∀ i ∈ adm, ‖Y i‖ ≤ V.ρv) :
    SolveSpecN V φ b (hypSv C m E V hV h37 hAB) adm Y fun i => solveBill V (lev i) (s i) ‖i.2.2.1 - Y i‖ := by
  let : Inhabited E := ⟨0⟩
  exact Classical.choose_spec (lemmaSolveN E (HypIn m E) E V hV h37 hAB E (stdGaussian E)
    (measurable_antiPt (fr := fun (_ : HypIn m E) (x : E) => x) (measurable_hypFr m E) (measurable_hypQ C m E) (1 / 2))
    (measurable_antiOut (T := fun i : HypIn m E => peelA C.lam C.ε i.2.1) (measurable_hypT C m E)
      (C.κf / C.lam ^ 2)) (fun i => i.2.2.1) measurable_snd.snd.fst) φ b adm ψ g Y lev s hφ hb hO hg hY hs hlev ha hρ

end Machine
section Bridge

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {m : ℕ}

/-- The solve's admissible inputs at the origin `o`: `OnFam v`, `a ∈ S^⊥`, `‖a‖ ≤ a_max`, `ĉ ∈ S`, `‖ĉ‖ ≤ c_max`. -/
@[expose] def hypAdm (C : CountParams) (o : E) : Set (HypIn m E) :=
  {i | i.1 = o ∧ OnFam i.2.1 ∧ i.2.2.1 ∈ (fspan i.2.1)ᗮ ∧ ‖i.2.2.1‖ ≤ C.amax ∧ i.2.2.2 ∈ fspan i.2.1 ∧
    ‖i.2.2.2‖ ≤ C.cmax}

/-- The solve's function at the input `i`: `ψ_i z = (κ_f/λ'²) F_{1/2}(hypQ (i, z))`. -/
@[expose] noncomputable def hypPsi (C : CountParams) (φ : E → ℝ) (i : HypIn m E) (z : E) : ℝ :=
  2 * (1 / 2) * (C.κf / C.lam ^ 2) * smoothed φ (1 / 2) (hypQ C m E (i, z))

/-- The exact solution at the input `i`: a minimiser of the solve's objective, chosen. -/
@[expose] noncomputable def solvePt (C : CountParams) (M : E → ℝ) (i : HypIn m E) : E :=
  Classical.epsilon fun y => ∀ z, solveObj (fspan i.2.1) M i.1 C.lam C.κf C.ε i.2.2.1 i.2.2.2 y ≤
    solveObj (fspan i.2.1) M i.1 C.lam C.κf C.ε i.2.2.1 i.2.2.2 z

omit [MeasurableSpace E] [BorelSpace E] in
/-- The exact solution minimises the solve's objective at an admissible input. -/
theorem solvePt_isMin {C : CountParams} (hε : 0 < C.ε) (hk : 0 ≤ C.κf / C.lam ^ 2) {M : E → ℝ}
    (hMc : ConvexOn ℝ Set.univ M) (hMd : Differentiable ℝ M) {o : E} {i : HypIn m E} (hi : i ∈ hypAdm C o) (z : E) :
    solveObj (fspan i.2.1) M i.1 C.lam C.κf C.ε i.2.2.1 i.2.2.2 (solvePt C M i) ≤
      solveObj (fspan i.2.1) M i.1 C.lam C.κf C.ε i.2.2.1 i.2.2.2 z := by
  obtain ⟨-, -, ha, -, hĉ, -⟩ := hi
  have hcvd := peelLevel_convex_differentiable i.1 hk hMc hMd
  exact Classical.epsilon_spec (exists_isMin_solveObj (fspan i.2.1) M i.1 C.lam C.κf hε ha hĉ hcvd.1 hcvd.2) z

/-- `LemmaSolveN` at the count for the machine `hypSv`: at the admissible inputs, the output law satisfies `SolveOut`
about the exact solution, and the mean bill is at most `solveBill` with the level `lev` and the slope `s` when the
oracle's bill is at most `lev + s (ψ_i z - ψ_i (Y i))`. -/
theorem hypSv_solveSpec (C : CountParams) (V : SolveParams) (hV : V.Valid) (h37 : 37 ≤ V.svA ^ 2)
    (hAB : 1 + V.svA ≤ V.svB) (hε : 0 < C.ε) (hlam : 0 < C.lam) (hκ : 0 < C.κf) (hamax : C.amax ≤ V.amax)
    (hρ : C.amax + √(C.amax ^ 2 + C.cmax ^ 2 / C.ε + 2 * (C.κf / C.lam ^ 2) * (C.lo * (C.C1 * C.h))) ≤ V.ρv)
    {φ : E → ℝ} {o : E} {Λ fs : ℝ} (hφ : Measurable φ) (hΛ : 0 ≤ Λ) (hlip : ∀ x y, |φ x - φ y| ≤ Λ * ‖x - y‖)
    (hconv : ConvexOn ℝ Set.univ φ) (hfs : ∀ x, fs ≤ smoothed φ (1 / 2) x)
    (hL : smoothed φ (1 / 2) o - fs ≤ C.lo * (C.C1 * C.h))
    (h2 : ∀ r : ℕ, r ≤ m → (C.κf / C.lam) ^ 2 * (3 * Real.exp 1 * Λ ^ 2 + 2) *
      ((Module.finrank ℝ E : ℝ) - r + r / C.ε) ≤ (√2 * V.ν) ^ 2)
    {b : E → ℝ≥0∞} {lev s : HypIn m E → ℝ} (hb : Measurable b)
    (hcost : ∀ N ∈ noiseN3, ∀ i ∈ hypAdm C o, ∀ z, (hypRead C m E).ecostN N φ b (i, z) ≤
      ENNReal.ofReal (lev i + s i * (hypPsi C φ i z - hypPsi C φ i (solvePt C (smoothed φ (1 / 2)) i))))
    (hs : ∀ i ∈ hypAdm C o, 0 ≤ s i)
    (hlev : ∀ i ∈ hypAdm C o, ∀ z, 0 ≤ lev i + s i * (hypPsi C φ i z - hypPsi C φ i (solvePt C (smoothed φ (1 / 2)) i))) :
    SolveSpecN V φ b (hypSv C m E V hV h37 hAB) (hypAdm C o) (solvePt C (smoothed φ (1 / 2))) fun i =>
      solveBill V (lev i) (s i) ‖i.2.2.1 - solvePt C (smoothed φ (1 / 2)) i‖ := by
  set c : ℝ := C.κf / C.lam ^ 2 with hc_def
  have hc : 0 < c := by positivity
  have hMc : ConvexOn ℝ Set.univ (smoothed φ (1 / 2)) := convexOn_smoothed hΛ hlip hconv (1 / 2)
  have hMd : Differentiable ℝ (smoothed φ (1 / 2)) := fun x =>
    (hasGradientAt_smoothed hΛ hlip (by norm_num) x).differentiableAt
  have hYmin : ∀ i : HypIn m E, i ∈ hypAdm C o → ∀ z, solveObj (fspan i.2.1) (smoothed φ (1 / 2)) i.1 C.lam C.κf C.ε i.2.2.1 i.2.2.2
      (solvePt C (smoothed φ (1 / 2)) i) ≤
      solveObj (fspan i.2.1) (smoothed φ (1 / 2)) i.1 C.lam C.κf C.ε i.2.2.1 i.2.2.2 z := fun i hi z =>
    solvePt_isMin hε hc.le hMc hMd hi z
  have hψobj : ∀ i : HypIn m E, i ∈ hypAdm C o → ∀ z,
      solveObj (fspan i.2.1) (smoothed φ (1 / 2)) i.1 C.lam C.κf C.ε i.2.2.1 i.2.2.2 z =
        1 / 2 * ‖z - i.2.2.1‖ ^ 2 + hypPsi C φ i z := by
    rintro ⟨o', v, a, ĉ⟩ ⟨-, hv, -⟩ z
    simp only at hv
    simp only [solveObj, hypPsi, hypQ, hyp_query_eq hv]
    ring
  have hψconv : ∀ i : HypIn m E, ConvexOn ℝ Set.univ (hypPsi C φ i) := fun i => by
    unfold hypPsi hypQ
    dsimp only
    rw [← hc_def]
    exact convexOn_mul_comp_affine (k := 2 * (1 / 2) * c) hMc _ (peelA C.lam C.ε i.2.1) (mul_nonneg (by norm_num) hc.le)
  have hprox : ∀ i : HypIn m E, i ∈ hypAdm C o → ∀ z, hypPsi C φ i (solvePt C (smoothed φ (1 / 2)) i) +
      ⟪i.2.2.1 - solvePt C (smoothed φ (1 / 2)) i, z - solvePt C (smoothed φ (1 / 2)) i⟫ ≤ hypPsi C φ i z :=
    fun i hi z => subgradient_of_isMinOn_prox E Set.univ (hypPsi C φ i) i.2.2.1 _ (hψconv i) trivial
      (fun x _ => by have h := hYmin i hi x; rwa [hψobj i hi, hψobj i hi] at h) z trivial
  set g : HypIn m E → E → E := fun i z => (2 * (1 / 2) * c) •
    peelA C.lam C.ε i.2.1 (steinGrad φ (1 / 2) (hypQ C m E (i, z))) with hg
  have hgrad : ∀ i : HypIn m E, i ∈ hypAdm C o → ∀ y z, hypPsi C φ i y + ⟪g i y, z - y⟫ ≤ hypPsi C φ i z := fun i _ y z =>
    oracleAnti_grad E E φ (i.1 + C.lam • C.ε⁻¹ • i.2.2.2) (peelA C.lam C.ε i.2.1) (peelA C.lam C.ε i.2.1) (1 / 2) c Λ
      (by norm_num) hc.le hΛ hlip hconv (inner_peelA_comm C.lam C.ε i.2.1) y z
  have hYρ : ∀ i : HypIn m E, i ∈ hypAdm C o → ‖solvePt C (smoothed φ (1 / 2)) i‖ ≤ V.ρv := by
    rintro ⟨o', v, a, ĉ⟩ hi
    have hmin := hYmin _ hi
    obtain ⟨ho, hv, ha, haM, hĉ, hĉM⟩ := hi
    simp only at ho hv ha haM hĉ hĉM hmin ⊢
    subst ho
    exact (norm_le_of_isMin_solveObj (fspan v) o' hε hc.le ha hĉ hfs haM hĉM hL hmin).trans hρ
  have horacle : OracleSpecN (√2 * V.ν) φ b (hypRead C m E) (hypAdm C o) g
      fun i z => lev i + s i * (hypPsi C φ i z - hypPsi C φ i (solvePt C (smoothed φ (1 / 2)) i)) := by
    refine ⟨fun N hN i _ z => (antiRead_moments (measurable_hypFr m E) (measurable_hypQ C m E) (by norm_num)
        (measurable_hypT C m E) c hφ hΛ hN hlip z).1,
      fun N hN i _ z => (antiRead_moments (measurable_hypFr m E) (measurable_hypQ C m E) (by norm_num)
        (measurable_hypT C m E) c hφ hΛ hN hlip z).2.1,
      fun N hN i hi z => ?_, hcost⟩
    refine (antiRead_moments (measurable_hypFr m E) (measurable_hypQ C m E) (by norm_num)
      (measurable_hypT C m E) c hφ hΛ hN hlip z).2.2.trans ?_
    obtain ⟨-, hv, -⟩ := hi
    rw [integral_norm_peelA_sq C.lam hε hv]
    have e : c ^ 2 * (12 * Real.exp 1 * (1 / 2) ^ 2 * Λ ^ 2 + 2) *
        (C.lam ^ 2 * ((Module.finrank ℝ E : ℝ) - (nnz i.2.1 : ℝ) + (nnz i.2.1 : ℝ) / C.ε)) =
        (C.κf / C.lam) ^ 2 * (3 * Real.exp 1 * Λ ^ 2 + 2) *
          ((Module.finrank ℝ E : ℝ) - (nnz i.2.1 : ℝ) + (nnz i.2.1 : ℝ) / C.ε) := by
      rw [hc_def]
      field_simp
      ring
    rw [e]
    exact h2 (nnz i.2.1) (nnz_le i.2.1)
  exact hypSv_spec C m E V hV h37 hAB φ b (hypAdm C o) (hypPsi C φ) g (solvePt C (smoothed φ (1 / 2))) lev s hφ hb
    horacle hgrad hprox hs hlev (fun i hi => hi.2.2.2.1.trans hamax) hYρ
/-- The count's `SolveHyp` for the machine `hypSv`. -/
theorem solveHyp_hypSv (C : CountParams) (V : SolveParams) (hV : V.Valid) (h37 : 37 ≤ V.svA ^ 2)
    (hAB : 1 + V.svA ≤ V.svB) (hε : 0 < C.ε) (hlam : 0 < C.lam) (hκ : 0 < C.κf) (hD : V.D = C.D) (hG : V.G = C.G)
    (hbsv : V.bsv = C.bsv) (htς : V.tς ≤ C.tς) (hamax : C.amax ≤ V.amax)
    (hpv : 1 / (V.K * (V.n : ℝ) ^ 5) ≤ C.pv) (hdev : devR V ≤ C.ℓB * C.σh * C.G / C.R0)
    (hρ : C.amax + √(C.amax ^ 2 + C.cmax ^ 2 / C.ε + 2 * (C.κf / C.lam ^ 2) * (C.lo * (C.C1 * C.h))) ≤ V.ρv)
    {φ M : E → ℝ} {o : E} {Λ fs : ℝ} (hφ : Measurable φ) (hΛ : 0 ≤ Λ) (hlip : ∀ x y, |φ x - φ y| ≤ Λ * ‖x - y‖)
    (hconv : ConvexOn ℝ Set.univ φ) (hM : ∀ x, M x = smoothed φ (1 / 2) x) (hfs : ∀ x, fs ≤ M x)
    (hL : M o - fs ≤ C.lo * (C.C1 * C.h))
    (h2 : ∀ r : ℕ, r ≤ m → (C.κf / C.lam) ^ 2 * (3 * Real.exp 1 * Λ ^ 2 + 2) *
      ((Module.finrank ℝ E : ℝ) - r + r / C.ε) ≤ (√2 * V.ν) ^ 2) :
    SolveHyp C φ M o (hypSv C m E V hV h37 hAB) := by
  have hMe : M = smoothed φ (1 / 2) := funext hM
  subst hMe
  have hk : 0 ≤ C.κf / C.lam ^ 2 := by positivity
  have hMc : ConvexOn ℝ Set.univ (smoothed φ (1 / 2)) := convexOn_smoothed hΛ hlip hconv (1 / 2)
  have hMd : Differentiable ℝ (smoothed φ (1 / 2)) := fun x =>
    (hasGradientAt_smoothed hΛ hlip (by norm_num) x).differentiableAt
  have hcvd := peelLevel_convex_differentiable o hk hMc hMd
  have hS := hypSv_solveSpec (m := m) C V hV h37 hAB hε hlam hκ hamax hρ hφ hΛ hlip hconv hfs hL h2
    (b := 0) (lev := fun _ => 0) (s := fun _ => 0) measurable_const
    (fun N _ i _ z => by simp [Machine.ecostN, Machine.cost]) (fun _ _ => le_rfl) (fun _ _ _ => by simp)
  intro N hN v a ĉ hv ha' haM hĉ hĉM
  have hi : ((o, v, a, ĉ) : HypIn m E) ∈ hypAdm C o := ⟨rfl, hv, ha', haM, hĉ, hĉM⟩
  have hmap := solveOut_map E V (solvePt C (smoothed φ (1 / 2)) (o, v, a, ĉ)) _ (fspan v)ᗮ.starProjection
    hV.D_pos.le (Submodule.starProjection_norm_le _) (hS.out N hN _ hi)
  have hkept : keptPoint C (smoothed φ (1 / 2)) o (fspan v) a ĉ =
      (fspan v)ᗮ.starProjection (solvePt C (smoothed φ (1 / 2)) (o, v, a, ĉ)) := by
    rw [keptPoint_eq C (fspan v) _ o hε ha' hĉ hcvd.1 hcvd.2 (solvePt_isMin hε hk hMc hMd hi),
      Submodule.starProjection_orthogonal_val]
  rw [hkept]
  have hbias := hmap.bias
  rw [hD, hbsv, hG] at hbias
  refine ⟨inferInstance, hmap.memLp, hbias, hmap.var.trans htς,
    le_trans (measure_mono ?_) (hmap.tail.trans (ENNReal.ofReal_le_ofReal hpv))⟩
  intro x hx
  exact hdev.trans_lt hx

/-- The count's `SolveHyp` from the solve with the antithetic oracle: the machine `hypSv`. -/
theorem solveHyp_of_solve : SolveHypSpec := by
  intro C V m E _ _ _ _ _ hV h37 hAB hε hlam hκ hD hG hbsv htς hamax hpv hdev hρ
  exact ⟨hypSv C m E V hV h37 hAB, fun φ M o Λ fs hφ hΛ hlip hconv hM hfs hL h2 =>
    solveHyp_hypSv C V hV h37 hAB hε hlam hκ hD hG hbsv htς hamax hpv hdev hρ hφ hΛ hlip hconv hM hfs hL h2⟩
/-- The smoothing of a Lipschitz function at least `f⋆` is at least `f⋆`. -/
lemma le_smoothed_of_le {φ : E → ℝ} {Λ fs : ℝ} (hΛ : 0 ≤ Λ) (hφ : ∀ x y, |φ x - φ y| ≤ Λ * ‖x - y‖)
    (hlow : ∀ x, fs ≤ φ x) (s : ℝ) (y : E) : fs ≤ smoothed φ s y := by
  have h := integral_mono (integrable_const fs) (integrable_comp_affine hΛ hφ y s) fun w => hlow (y + s • w)
  simpa [smoothed, integral_const, probReal_univ] using h

/-- The solve's bill at the count for the machine `hypSv` (the solve in the run, (e) with (d), at the count's inputs):
when a play at `x` is billed at most `G_b (φ(x) - f⋆)` and `φ ≥ f⋆`, the mean bill at an admissible input is at most
`solveBill` at the level `2 G_b (F_{1/2}(y*) - f⋆)` of the exact solution's query `y*`, the slope `2 G_b λ'²/κ_f` and
the discarded part `‖a - Y‖`. -/
theorem ecostN_hypSv_le (C : CountParams) (V : SolveParams) (hV : V.Valid) (h37 : 37 ≤ V.svA ^ 2)
    (hAB : 1 + V.svA ≤ V.svB) (hε : 0 < C.ε) (hlam : 0 < C.lam) (hκ : 0 < C.κf) (hamax : C.amax ≤ V.amax)
    (hρ : C.amax + √(C.amax ^ 2 + C.cmax ^ 2 / C.ε + 2 * (C.κf / C.lam ^ 2) * (C.lo * (C.C1 * C.h))) ≤ V.ρv)
    {φ : E → ℝ} {o : E} {Λ fs : ℝ} (hφ : Measurable φ) (hΛ : 0 ≤ Λ) (hlip : ∀ x y, |φ x - φ y| ≤ Λ * ‖x - y‖)
    (hconv : ConvexOn ℝ Set.univ φ) (hlow : ∀ x, fs ≤ φ x) (hL : smoothed φ (1 / 2) o - fs ≤ C.lo * (C.C1 * C.h))
    (h2 : ∀ r : ℕ, r ≤ m → (C.κf / C.lam) ^ 2 * (3 * Real.exp 1 * Λ ^ 2 + 2) *
      ((Module.finrank ℝ E : ℝ) - r + r / C.ε) ≤ (√2 * V.ν) ^ 2)
    {b : E → ℝ≥0∞} {Gb : ℝ} (hb : Measurable b) (hGb : 0 ≤ Gb) (hbill : ∀ x, b x ≤ ENNReal.ofReal (Gb * (φ x - fs)))
    {N : NoiseSeq} (hN : N ∈ noiseN3) {i : HypIn m E} (hi : i ∈ hypAdm C o) :
    (hypSv C m E V hV h37 hAB).ecostN N φ b i ≤
      ENNReal.ofReal (solveBill V (2 * Gb * (smoothed φ (1 / 2) (hypQ C m E (i, solvePt C (smoothed φ (1 / 2)) i)) - fs))
        (2 * Gb * C.lam ^ 2 / C.κf) ‖i.2.2.1 - solvePt C (smoothed φ (1 / 2)) i‖) := by
  have hfs : ∀ x, fs ≤ smoothed φ (1 / 2) x := le_smoothed_of_le hΛ hlip hlow _
  have hid : ∀ (j : HypIn m E) (z : E),
      2 * Gb * (smoothed φ (1 / 2) (hypQ C m E (j, solvePt C (smoothed φ (1 / 2)) j)) - fs) +
        2 * Gb * C.lam ^ 2 / C.κf * (hypPsi C φ j z - hypPsi C φ j (solvePt C (smoothed φ (1 / 2)) j)) =
      2 * Gb * (smoothed φ (1 / 2) (hypQ C m E (j, z)) - fs) := by
    intro j z
    unfold hypPsi
    field_simp
    ring
  have hS := hypSv_solveSpec (m := m) C V hV h37 hAB hε hlam hκ hamax hρ hφ hΛ hlip hconv hfs hL h2 (b := b)
    (lev := fun j => 2 * Gb * (smoothed φ (1 / 2) (hypQ C m E (j, solvePt C (smoothed φ (1 / 2)) j)) - fs))
    (s := fun _ => 2 * Gb * C.lam ^ 2 / C.κf) hb
    (fun N' _ j _ z => by
      rw [hid j z]
      exact ecostN_antiRead_le (measurable_hypFr m E) (measurable_hypQ C m E) (1 / 2) (measurable_hypT C m E)
        (C.κf / C.lam ^ 2) hΛ hGb hb N' j hlip hlow (fun x => hbill x) z)
    (fun _ _ => div_nonneg (mul_nonneg (mul_nonneg zero_le_two hGb) (sq_nonneg _)) hκ.le)
    (fun j _ z => by
      rw [hid j z]
      exact mul_nonneg (mul_nonneg zero_le_two hGb) (sub_nonneg.2 (hfs _)))
  exact hS.cost N hN i hi

end Bridge

end BcoDim.Solve
