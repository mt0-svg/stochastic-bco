/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Convex.PartialMin
public import BcoDim.Count.Spec.Run
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation

/-!
# The solve's prox point and the peel's kept point

On `E = S^⊥ ⊕ S` with `P = Π_S`, the solve's objective at the input `a ∈ S^⊥` in the variable `z`,
`solveObj z = ‖z - a‖²/2 + (κ_f/λ'²) M(o + λ' (ĉ/ε + (z - P z) + ε^{-1/2} P z))`, is the joint objective of Lemma G.6 of
the paper (`jointObj` with `ψ = peelLevel M o λ' κ_f` and the centre `ĉ/ε`) at `x = z - P z`, `w = ĉ/ε + ε^{-1/2} P z`,
plus the constant `(κ_f/λ'²) M(o)` (`solveObj_eq`), and every `(x, w) ∈ S^⊥ × S` is of that form, from
`z = x + ε^{1/2} (w - ĉ/ε)` (`joint_of_z`). So the minimisers correspond (`isMin_solveObj_iff`), a minimiser exists
(`exists_isMin_solveObj`, from `existsUnique_jointObj_min`), and the `S^⊥` part of any minimiser is the peel's kept
point (`keptPoint_eq`).
-/

public section

open scoped RealInnerProductSpace

open BcoDim.Lib BcoDim.Count

namespace BcoDim.Solve

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The solve's objective at `a` in the variable `z`. -/
@[expose] noncomputable def solveObj (S : Submodule ℝ E) (M : E → ℝ) (o : E) (lam κf ε : ℝ) (a c z : E) : ℝ :=
  1 / 2 * ‖z - a‖ ^ 2 +
    κf / lam ^ 2 * M (o + lam • (ε⁻¹ • c + (z - S.starProjection z) + (√ε)⁻¹ • S.starProjection z))

omit [FiniteDimensional ℝ E] in
/-- The map `z ↦ M (o + lam • z) - M o` is convex when `M` is. -/
private lemma convexOn_comp_affine_sub {M : E → ℝ} (hM : ConvexOn ℝ Set.univ M) (o : E) (lam : ℝ) :
    ConvexOn ℝ Set.univ (fun z => M (o + lam • z) - M o) := by
  refine ⟨convex_univ, fun x _ y _ p q hp hq hpq => ?_⟩
  show M (o + lam • (p • x + q • y)) - M o ≤ p • (M (o + lam • x) - M o) + q • (M (o + lam • y) - M o)
  have e : p • (o + lam • x) + q • (o + lam • y) = (p + q) • o + lam • (p • x + q • y) := by
    module
  rw [hpq, one_smul] at e
  rw [← e]
  have h := hM.2 (Set.mem_univ (o + lam • x)) (Set.mem_univ (o + lam • y)) hp hq hpq
  have hs : p * M o + q * M o = M o := by rw [← add_mul, hpq, one_mul]
  simp only [smul_eq_mul, mul_sub] at h ⊢
  linarith

omit [FiniteDimensional ℝ E] in
/-- The peel's kernel is convex and differentiable when `M` is, for `κ_f/λ'² ≥ 0`. -/
theorem peelLevel_convex_differentiable {M : E → ℝ} (o : E) {lam κf : ℝ} (hk : 0 ≤ κf / lam ^ 2)
    (hM : ConvexOn ℝ Set.univ M) (hd : Differentiable ℝ M) :
    ConvexOn ℝ Set.univ (peelLevel M o lam κf) ∧ Differentiable ℝ (peelLevel M o lam κf) := by
  have hA : ConvexOn ℝ Set.univ (fun z => M (o + lam • z) - M o) :=
    convexOn_comp_affine_sub hM o lam
  have hB : ConvexOn ℝ Set.univ (fun z => κf / lam ^ 2 * (M (o + lam • z) - M o)) := by
    simpa only [smul_eq_mul] using hA.smul hk
  refine ⟨hB, ?_⟩
  unfold peelLevel
  fun_prop

/-- The solve's objective is the joint objective in the variables `(z - P z, ĉ/ε + ε^{-1/2} P z)`, plus a constant. -/
theorem solveObj_eq (S : Submodule ℝ E) (M : E → ℝ) (o : E) (lam κf : ℝ) {ε : ℝ} (hε : 0 < ε) {a c : E}
    (ha : a ∈ Sᗮ) (z : E) :
    solveObj S M o lam κf ε a c z =
      jointObj (peelLevel M o lam κf) ε (ε⁻¹ • c) a (z - S.starProjection z)
          (ε⁻¹ • c + (√ε)⁻¹ • S.starProjection z) + κf / lam ^ 2 * M o := by
  have hx : z - S.starProjection z ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal z
  have hu : S.starProjection z ∈ S := Submodule.starProjection_apply_mem S z
  have hin : ⟪(z - S.starProjection z) - a, S.starProjection z⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hu (Submodule.sub_mem _ hx ha)
  have hε0 : ε ≠ 0 := hε.ne'
  have hsq : (√ε) ^ 2 = ε := Real.sq_sqrt hε.le
  have h1 : ‖z - a‖ ^ 2 = ‖(z - S.starProjection z) - a‖ ^ 2 + ‖S.starProjection z‖ ^ 2 := by
    have hz : z - a = ((z - S.starProjection z) - a) + S.starProjection z := by abel
    rw [hz, norm_add_sq_real, hin]
    ring
  have h2 : ε / 2 * ‖(ε⁻¹ • c + (√ε)⁻¹ • S.starProjection z) - ε⁻¹ • c‖ ^ 2
      = 1 / 2 * ‖S.starProjection z‖ ^ 2 := by
    have e : (ε⁻¹ • c + (√ε)⁻¹ • S.starProjection z) - ε⁻¹ • c = (√ε)⁻¹ • S.starProjection z := by
      abel
    rw [e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, hsq]
    field_simp
  have h3 : ε⁻¹ • c + (z - S.starProjection z) + (√ε)⁻¹ • S.starProjection z
      = (z - S.starProjection z) + (ε⁻¹ • c + (√ε)⁻¹ • S.starProjection z) := by
    abel
  unfold solveObj jointObj peelLevel
  rw [h3, h2, h1]
  ring

/-- Every `(x, w) ∈ S^⊥ × S` comes from `z = x + ε^{1/2} (w - ĉ/ε)`. -/
theorem joint_of_z (S : Submodule ℝ E) {ε : ℝ} (hε : 0 < ε) {c x w : E} (hc : c ∈ S) (hx : x ∈ Sᗮ)
    (hw : w ∈ S) :
    x + √ε • (w - ε⁻¹ • c) - S.starProjection (x + √ε • (w - ε⁻¹ • c)) = x ∧
      ε⁻¹ • c + (√ε)⁻¹ • S.starProjection (x + √ε • (w - ε⁻¹ • c)) = w := by
  have hε' : 0 < √ε := Real.sqrt_pos.2 hε
  have hv : √ε • (w - ε⁻¹ • c) ∈ S := S.smul_mem _ (S.sub_mem hw (S.smul_mem _ hc))
  have hPx : S.starProjection x = 0 :=
    Submodule.eq_starProjection_of_mem_orthogonal S.zero_mem (by rw [sub_zero]; exact hx)
  have hPv : S.starProjection (√ε • (w - ε⁻¹ • c)) = √ε • (w - ε⁻¹ • c) :=
    Submodule.starProjection_eq_self_iff.2 hv
  have hPxv : S.starProjection (x + √ε • (w - ε⁻¹ • c)) = √ε • (w - ε⁻¹ • c) := by
    rw [map_add, hPx, hPv, zero_add]
  refine ⟨?_, ?_⟩
  · rw [hPxv, add_sub_cancel_right]
  · rw [hPxv, inv_smul_smul₀ hε'.ne']
    abel

/-- The minimisers of the solve's objective are those of the joint objective. -/
theorem isMin_solveObj_iff (S : Submodule ℝ E) (M : E → ℝ) (o : E) (lam κf : ℝ) {ε : ℝ} (hε : 0 < ε) {a c : E}
    (ha : a ∈ Sᗮ) (hc : c ∈ S) (y : E) :
    (∀ z, solveObj S M o lam κf ε a c y ≤ solveObj S M o lam κf ε a c z) ↔
      ∀ x ∈ Sᗮ, ∀ w ∈ S,
        jointObj (peelLevel M o lam κf) ε (ε⁻¹ • c) a (y - S.starProjection y)
            (ε⁻¹ • c + (√ε)⁻¹ • S.starProjection y) ≤ jointObj (peelLevel M o lam κf) ε (ε⁻¹ • c) a x w := by
  constructor
  · intro hmin x hx w hw
    have hz := hmin (x + √ε • (w - ε⁻¹ • c))
    rw [solveObj_eq S M o lam κf hε ha, solveObj_eq S M o lam κf hε ha] at hz
    obtain ⟨h1, h2⟩ := joint_of_z S hε hc hx hw
    rw [h1, h2] at hz
    linarith
  · intro hJ z
    rw [solveObj_eq S M o lam κf hε ha y, solveObj_eq S M o lam κf hε ha z]
    have hzJ := hJ (z - S.starProjection z) (Submodule.sub_starProjection_mem_orthogonal z)
      (ε⁻¹ • c + (√ε)⁻¹ • S.starProjection z)
      (S.add_mem (S.smul_mem _ hc) (S.smul_mem _ (Submodule.starProjection_apply_mem S z)))
    linarith

/-- The solve's objective has a minimiser when the peel's kernel is convex and differentiable. -/
theorem exists_isMin_solveObj (S : Submodule ℝ E) (M : E → ℝ) (o : E) (lam κf : ℝ) {ε : ℝ} (hε : 0 < ε)
    {a c : E} (ha : a ∈ Sᗮ) (hc : c ∈ S) (hcv : ConvexOn ℝ Set.univ (peelLevel M o lam κf))
    (hd : Differentiable ℝ (peelLevel M o lam κf)) :
    ∃ y, ∀ z, solveObj S M o lam κf ε a c y ≤ solveObj S M o lam κf ε a c z := by
  obtain ⟨x', hx', w', hw', hmin, -⟩ :=
    existsUnique_jointObj_min E S (peelLevel M o lam κf) ε (ε⁻¹ • c) a hcv hd hε (S.smul_mem _ hc) ha
  refine ⟨x' + √ε • (w' - ε⁻¹ • c), (isMin_solveObj_iff S M o lam κf hε ha hc _).2 ?_⟩
  obtain ⟨h1, h2⟩ := joint_of_z S hε hc hx' hw'
  rw [h1, h2]
  exact hmin

/-- The `S^⊥` part of a minimiser of the solve's objective is the peel's kept point. -/
theorem keptPoint_eq (C : CountParams) (S : Submodule ℝ E) (M : E → ℝ) (o : E) (hε : 0 < C.ε) {a c : E}
    (ha : a ∈ Sᗮ) (hc : c ∈ S) (hcv : ConvexOn ℝ Set.univ (peelLevel M o C.lam C.κf))
    (hd : Differentiable ℝ (peelLevel M o C.lam C.κf)) {y : E}
    (hy : ∀ z, solveObj S M o C.lam C.κf C.ε a c y ≤ solveObj S M o C.lam C.κf C.ε a c z) :
    keptPoint C M o S a c = y - S.starProjection y := by
  unfold keptPoint
  obtain ⟨x', _hx', _w', _hw', _hmin, huniq⟩ :=
    existsUnique_jointObj_min E S (peelLevel M o C.lam C.κf) C.ε (C.ε⁻¹ • c) a hcv hd hε
      (S.smul_mem _ hc) ha
  have hm := (isMin_solveObj_iff S M o C.lam C.κf hε ha hc y).1 hy
  have hyw : C.ε⁻¹ • c + (√C.ε)⁻¹ • S.starProjection y ∈ S :=
    S.add_mem (S.smul_mem _ hc) (S.smul_mem _ (Submodule.starProjection_apply_mem S y))
  have hyx : y - S.starProjection y = x' :=
    (huniq _ (Submodule.sub_starProjection_mem_orthogonal y) _ hyw hm).1
  have hex : ∃ x₀ : E, x₀ ∈ Sᗮ ∧ ∃ w ∈ S, ∀ x₁ ∈ Sᗮ, ∀ w₁ ∈ S,
      jointObj (peelLevel M o C.lam C.κf) C.ε (C.ε⁻¹ • c) a x₀ w ≤
        jointObj (peelLevel M o C.lam C.κf) C.ε (C.ε⁻¹ • c) a x₁ w₁ :=
    ⟨y - S.starProjection y, Submodule.sub_starProjection_mem_orthogonal y,
      C.ε⁻¹ • c + (√C.ε)⁻¹ • S.starProjection y, hyw, hm⟩
  obtain ⟨hkx, w'', hw'', hkmin⟩ := Classical.epsilon_spec hex
  exact (huniq _ hkx w'' hw'' hkmin).1.trans hyx.symm

end BcoDim.Solve
