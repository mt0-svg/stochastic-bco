/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.Top
public import BcoDim.PRun.Spec.Run
public import BcoDim.PRun.VOp
public import BcoDim.Count.SmoothedFacts

@[expose] public section

/-!
# Bridges b and c: the count's solve and exact operation from the perspective solve

At a frame parameter `θ = (m, L, f_ref)` fixed before the loop, the count reads the solve `solvePS Sv` at the input
`(θ, (a, s))` and the exact operation `vOp a s = psV P φ (m, L, f_ref, a, s)` (the perspective operation `perspV` with
the held line `U = span s`, the cut `psCut P m L`, the kernel `M = psM P φ f_ref` and the penalty `q²/2 + q^ℓ`).

* `solveHypPS_of_spec`, `solveBillPS_of_spec` (bridge b): `SolveHypPS` and `SolveBillPS` at `θ` from the guarantees of
  Theorem "The solve" (`PSSolveSpec`) at every admissible input where (S1) to (S7) hold (`PSHyp`), with `c ≤ c_s`,
  `K_solve = K` and `rate · playsBound ≤ B_sv`.
* `perspData_ps`: the hypotheses `PerspData` of the perspective problem for the cut and the kernel of the solve, when
  the loss in the frame is convex and Lipschitz, `‖m‖ ≤ C_m < C_E` and `M(0) ≤ B`: the cut is convex and compact and
  holds `0`, `M` is convex and continuous, the penalty is `0` at `0`, nonnegative on `[0, 2]`, and `P(1) = 3/2`.
* `vOpHyp_of_persp` (bridge c): `VOpHyp` from `vOpBridge` on `S = {w ∈ cut : M(w) ≤ B + 1}`, for a comparator `ū` with
  `ū/2` in the cut at level at most `B` and `‖ū‖ ≤ K`, when `5/2 ≤ C`, `b_p ≤ b`, `β_lead ≥ bleadOf ...` and
  `v_max ≥ vmaxOf ...`; the sign's `ν` is nonnegative since `0 ∈ S`.

Junk values: `λ = 1/K` and `ρ = c_ρ/K²` with `K ≥ 8` under `Valid`; `psM` divides by `h > 0`; `c/K` with `K > 0`.
-/

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.PMain

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count BcoDim.Persp BcoDim.PRun

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The exact operation at the frame parameter `θ = (m, L, f_ref)`. -/
noncomputable def vOpPS (P : Persp.PSParams) (φ : E → ℝ) (θ : E × (E →L[ℝ] E) × ℝ) (a s : E) : E :=
  psV P φ (θ.1, θ.2.1, θ.2.2, a, s)

omit [BorelSpace E] in
/-- **Bridge b, the solve's moments**: `SolveHypPS` at `θ` from the guarantees of Theorem "The solve". -/
theorem solveHypPS_of_spec (P : Persp.PSParams) (C : PRun.PSParams) (Sv : Machine E (PSIn E E) E)
    {φ : E → ℝ} {b : E → ℝ≥0∞} {fs : ℝ}
    (hSv : ∀ i : PSIn E E, PSHyp P φ b fs i → ∀ N ∈ noiseN3,
      MemLp id 2 (Sv.olawN N φ i) ∧ ‖(∫ x, x ∂(Sv.olawN N φ i)) - psV P φ i‖ ≤ P.c / P.K ∧
        ∫ x, ‖x - psV P φ i‖ ^ 2 ∂(Sv.olawN N φ i) ≤ P.c / P.K ∧
        Sv.ecostN N φ b i ≤ ENNReal.ofReal (P.rate * P.playsBound))
    (θ : E × (E →L[ℝ] E) × ℝ) (hhyp : ∀ a s : E, ‖a‖ ≤ C.aAb → PSHyp P φ b fs (θ.1, θ.2.1, θ.2.2, a, s))
    (hK : (P.K : ℝ) = C.K) (hKpos : 0 < C.K) (hc : P.c ≤ C.cs) :
    SolveHypPS C φ (vOpPS P φ θ) (solvePS Sv) θ := by
  intro N hN a s ha _
  obtain ⟨h1, h2, h3, -⟩ := hSv _ (hhyp a s ha) N hN
  have hcK : P.c / P.K ≤ C.cs / C.K := by
    rw [hK]
    exact div_le_div_of_nonneg_right hc hKpos.le
  refine ⟨?_, ?_, ?_⟩
  · rw [solvePS, Machine.olawN_comap]
    exact h1
  · rw [solvePS, Machine.olawN_comap]
    exact h2.trans hcK
  · rw [solvePS, Machine.olawN_comap]
    exact h3.trans hcK

omit [BorelSpace E] in
/-- **Bridge b, the solve's bill**: `SolveBillPS` at `θ` from the guarantees of Theorem "The solve". -/
theorem solveBillPS_of_spec (P : Persp.PSParams) (C : PRun.PSParams) (Sv : Machine E (PSIn E E) E)
    {φ : E → ℝ} {b : E → ℝ≥0∞} {fs : ℝ}
    (hSv : ∀ i : PSIn E E, PSHyp P φ b fs i → ∀ N ∈ noiseN3,
      MemLp id 2 (Sv.olawN N φ i) ∧ ‖(∫ x, x ∂(Sv.olawN N φ i)) - psV P φ i‖ ≤ P.c / P.K ∧
        ∫ x, ‖x - psV P φ i‖ ^ 2 ∂(Sv.olawN N φ i) ≤ P.c / P.K ∧
        Sv.ecostN N φ b i ≤ ENNReal.ofReal (P.rate * P.playsBound))
    (θ : E × (E →L[ℝ] E) × ℝ) (hhyp : ∀ a s : E, ‖a‖ ≤ C.aAb → PSHyp P φ b fs (θ.1, θ.2.1, θ.2.2, a, s))
    (hB : P.rate * P.playsBound ≤ C.Bsv) :
    SolveBillPS C φ b (solvePS Sv) θ := by
  intro N hN a s ha _
  obtain ⟨-, -, -, h4⟩ := hSv _ (hhyp a s ha) N hN
  rw [solvePS, Machine.ecostN_comap]
  exact h4.trans (ENNReal.ofReal_le_ofReal hB)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The cut of the solve is convex. -/
theorem convex_psCut (P : Persp.PSParams) (m : E) (L : E →L[ℝ] E) : Convex ℝ (psCut P m L) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · calc ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (P.CK * P.K) + b * (P.CK * P.K) := by gcongr; exacts [hx.1, hy.1]
      _ = P.CK * P.K := by rw [← add_mul, hab, one_mul]
  · have hm' : m = a • m + b • m := by rw [← add_smul, hab, one_smul]
    have e : m + L (P.R • (a • x + b • y)) = a • (m + L (P.R • x)) + b • (m + L (P.R • y)) := by
      calc m + L (P.R • (a • x + b • y)) = m + (a • L (P.R • x) + b • L (P.R • y)) := by
            rw [smul_add, smul_comm P.R a x, smul_comm P.R b y, map_add, map_smul L a (P.R • x), map_smul L b (P.R • y)]
        _ = (a • m + b • m) + (a • L (P.R • x) + b • L (P.R • y)) := by rw [← hm']
        _ = _ := by module
    rw [e]
    calc ‖a • (m + L (P.R • x)) + b • (m + L (P.R • y))‖
        ≤ a * ‖m + L (P.R • x)‖ + b * ‖m + L (P.R • y)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * P.CE + b * P.CE := by gcongr; exacts [hx.2, hy.2]
      _ = P.CE := by rw [← add_mul, hab, one_mul]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The cut of the solve is compact. -/
theorem isCompact_psCut (P : Persp.PSParams) (m : E) (L : E →L[ℝ] E) : IsCompact (psCut P m L) := by
  have hc : IsClosed (psCut P m L) := by
    have h1 : IsClosed {w : E | ‖w‖ ≤ P.CK * P.K} := isClosed_le continuous_norm continuous_const
    have h2 : IsClosed {w : E | ‖m + L (P.R • w)‖ ≤ P.CE} :=
      isClosed_le (continuous_const.add (L.continuous.comp (continuous_const_smul P.R))).norm continuous_const
    exact h1.inter h2
  refine Metric.isCompact_of_isClosed_isBounded hc ?_
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := P.CK * P.K)).subset fun w hw => ?_
  rw [mem_closedBall_zero_iff]
  exact hw.1

/-- **The hypotheses of the perspective problem** for the cut and the kernel of the solve. -/
theorem perspData_ps (P : Persp.PSParams) (hP : P.Valid) {φ : E → ℝ} {Lφ : ℝ} (hL0 : 0 ≤ Lφ)
    (hlip : ∀ x y, |φ x - φ y| ≤ Lφ * ‖x - y‖) (hconv : ConvexOn ℝ Set.univ φ) (m : E) (L : E →L[ℝ] E) (fref : ℝ)
    (hm : ‖m‖ ≤ P.Cm) (hM0 : psM P φ fref 0 ≤ P.B) :
    PerspData (psCut P m L) (psM P φ fref) P.pen P.B P.b P.ρ P.ω P.lam (3 / 2) := by
  have hK : (0 : ℝ) < P.K := by have := hP.K_ge; exact_mod_cast (show 0 < P.K by omega)
  have hh := hP.h_pos
  have hsc := smoothed_convexOn hL0 hlip hconv (1 / 2)
  have hell : 2 ≤ P.ell := le_max_left _ _
  refine
    { cut_convex := convex_psCut P m L, cut_compact := isCompact_psCut P m L, zero_mem := ⟨?_, ?_⟩,
      M_convex := ?_, M_cont := ?_, M_zero := hM0, P_zero := ?_, P_nonneg := ?_, P_one := ?_,
      b_nonneg := hP.b_pos.le, ρ_pos := ?_, ω_pos := hP.ω_pos, lam_pos := ?_ }
  · rw [norm_zero]
    have := hP.CK_ge
    positivity
  · rw [smul_zero, map_zero, add_zero]
    exact hm.trans hP.Cm_lt.le
  · refine ⟨convex_psCut P m L, fun x _ y _ a b ha hb hab => ?_⟩
    unfold psM
    have e : P.R • (a • x + b • y) = a • (P.R • x) + b • (P.R • y) := by
      rw [smul_add, smul_comm P.R a x, smul_comm P.R b y]
    rw [e]
    have hc := hsc.2 (Set.mem_univ (P.R • x)) (Set.mem_univ (P.R • y)) ha hb hab
    simp only [smul_eq_mul] at hc ⊢
    rw [div_le_iff₀ hh]
    have e2 : (a * ((smoothed φ (1 / 2) (P.R • x) - fref) / P.h) +
        b * ((smoothed φ (1 / 2) (P.R • y) - fref) / P.h)) * P.h =
        a * smoothed φ (1 / 2) (P.R • x) + b * smoothed φ (1 / 2) (P.R • y) - (a + b) * fref := by
      field_simp
      ring
    rw [e2, hab]
    linarith
  · refine Continuous.continuousOn ?_
    have hcs : Continuous (smoothed φ (1 / 2)) := by
      refine LipschitzWith.continuous (K := ⟨Lφ, hL0⟩) (LipschitzWith.of_dist_le_mul fun x y => ?_)
      rw [Real.dist_eq, dist_eq_norm]
      exact smoothed_lip hL0 hlip (1 / 2) x y
    unfold psM
    exact ((hcs.comp (continuous_const_smul P.R)).sub continuous_const).div_const _
  · show (0 : ℝ) ^ 2 / 2 + (0 : ℝ) ^ P.ell = 0
    rw [zero_pow (show P.ell ≠ 0 by omega)]
    norm_num
  · intro q hq
    show 0 ≤ q ^ 2 / 2 + q ^ P.ell
    have := hq.1
    positivity
  · show (1 : ℝ) ^ 2 / 2 + (1 : ℝ) ^ P.ell ≤ 3 / 2
    norm_num
  · show 0 < P.cρ / (P.K : ℝ) ^ 2
    exact div_pos hP.cρ_pos (by positivity)
  · show 0 < 1 / (P.K : ℝ)
    positivity

omit [BorelSpace E] in
/-- **Bridge c**: `VOpHyp` for the exact operation of the solve at the frame parameter `θ = (m, L, f_ref)`, on
`S = {w ∈ cut : M(w) ≤ B + 1}`. -/
theorem vOpHyp_of_persp (P : Persp.PSParams) (C : PRun.PSParams) {φ : E → ℝ} (θ : E × (E →L[ℝ] E) × ℝ)
    (hD : PerspData (psCut P θ.1 θ.2.1) (psM P φ θ.2.2) P.pen P.B P.b P.ρ P.ω P.lam (3 / 2)) {ub : E}
    (hhalf : (1 / 2 : ℝ) • ub ∈ psCut P θ.1 θ.2.1) (hMhalf : psM P φ θ.2.2 ((1 / 2 : ℝ) • ub) ≤ P.B)
    (hub : ‖ub‖ ≤ C.K) (hK : (P.K : ℝ) = C.K) (hCsg : 5 / 2 ≤ C.Csg) (hbp : C.bp ≤ P.b)
    (hblead : bleadOf P.b P.ρ P.ω P.lam C.K C.aAb ≤ C.blead) (hvmax : vmaxOf P.b P.ω P.lam C.aAb ≤ C.vmax) :
    VOpHyp C {w | w ∈ psCut P θ.1 θ.2.1 ∧ psM P φ θ.2.2 w ≤ P.B + 1} ub (vOpPS P φ θ) := by
  obtain ⟨hlead, hsign, hsize⟩ := vOpBridge E (psCut P θ.1 θ.2.1) (psM P φ θ.2.2) P.pen P.B P.b P.ρ P.ω P.lam
    (3 / 2) C.K C.aAb ub hD hhalf hMhalf hub
  refine ⟨fun a s ha hs => ?_, fun a s g ν ha hs hν hCν => ?_, fun a s ha _ => (hsize a s ha).trans hvmax⟩
  · exact (hlead a s ha hs).trans (by linarith)
  · have h0 : (0 : E) ∈ {w | w ∈ psCut P θ.1 θ.2.1 ∧ psM P φ θ.2.2 w ≤ P.B + 1} :=
      ⟨hD.zero_mem, by linarith [hD.M_zero]⟩
    have hν0 : 0 ≤ ν := by
      have := hν 0 h0
      rwa [inner_zero_right] at this
    have hbmin : min C.bp 1 ≤ min P.b 1 := min_le_min_right 1 hbp
    have h52 : (1 + 3 / 2 : ℝ) * ν ≤ min P.b 1 := by
      have : (1 + 3 / 2 : ℝ) * ν ≤ C.Csg * ν := by nlinarith
      linarith
    have h := hsign a s g ν (fun w hw hMw => hν w ⟨hw, hMw⟩) h52
    have hKpos : 0 < C.K := by
      rw [← hK]
      have := hD.lam_pos
      unfold Persp.PSParams.lam at this
      exact (one_div_pos.1 this)
    have hlam : P.lam = 1 / C.K := by rw [Persp.PSParams.lam, hK]
    have hle : (1 + 3 / 2 : ℝ) * ν * P.lam ≤ C.Csg * ν / C.K := by
      rw [hlam, mul_one_div]
      exact div_le_div_of_nonneg_right (by nlinarith) hKpos.le
    show -(C.Csg * ν / C.K) - _ ≤ ⟪g - vOpPS P φ θ a s, vOpPS P φ θ a s⟫
    rw [show vOpPS P φ θ a s = vOpPersp (psCut P θ.1 θ.2.1) (psM P φ θ.2.2) P.pen P.B P.b P.ρ P.ω P.lam a s from rfl]
    linarith

end

end BcoDim.PMain
