/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Bill.Inv

/-!
# The run's bill from a failure potential (the bill of a run)

The run's expected bill (`runM_ecostN_le_of_fail`) from the bills of its three machines and a failure potential with
its values `F0` at a stage's start, `F1` after the tilt and `F2` after the stage (`BillHyp`): under every noise of the
class N3, each call's mean of the next value is at most the current one (`f0`, `f1`, `f2`), the value after the tilt
is at least `1` when the centre is not good (`c1`), and the value after the stage is at least `1` when the solve's
input is not good (`c2`: the stage's event, the tilt's event, the centre, or the sign term beyond its share).

The potential at the start of stage `k` is `(K - k)(c_T + c_G + c_Vg) + c_Vz (z_B - Σ_{j<k} (Z_j)₊) + (K - k)(c_B +
c_Vb) min(1, F0)`, `0` once the run has stopped, `⊤` off the reachable states (`Inv0` and `StepOK`). Within the stage,
the tilt pays `c_T` from the good share; the stage pays `c_G` from it at a good centre, and `c_B` from the bad share
otherwise, where `F1 ≥ 1` (a centre of the run lies within `K R₀ E_max^{1/2} ≤ ρ` of `x₀`); the solve pays
`c_Vg + c_Vz (Z_k)₊` from the good shares when its input is good, and `c_Vb` from the bad share otherwise, where
`F2 ≥ 1`. So the bill is at most `K (c_T + c_G + c_Vg) + c_Vz z_B + K (c_B + c_Vb) F0(start)`.
-/

public section

open MeasureTheory Finset
open scoped RealInnerProductSpace ENNReal
open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Count.Run

/-- The constants of the run's bill: per stage, the tilt `c_T`, the stage at a good centre `c_G` and within the path
ball `c_B`, the solve at a good input `c_Vg + c_Vz (Z)₊` and at an admissible input `c_Vb`; the budget `z_B` of the
sign terms. -/
structure BillK where
  cT : ℝ
  cG : ℝ
  cB : ℝ
  cVg : ℝ
  cVz : ℝ
  cVb : ℝ
  zB : ℝ

section Pot

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (C : CountParams) (B : BillK) (grad : E → E) (M : E → ℝ) (o x0 : E)

/-- The good share of the stages from `k` on. -/
@[expose] def gK (k : ℕ) : ℝ := ((C.K : ℝ) - k) * (B.cT + B.cG + B.cVg)

/-- The bad share of the stages from `k` on. -/
@[expose] def bK (k : ℕ) : ℝ := ((C.K : ℝ) - k) * (B.cB + B.cVb)

/-- What is left of the sign terms' budget before stage `k`. -/
@[expose] noncomputable def shareK (s : RS E) (k : ℕ) : ℝ := B.zB - zSum C grad M o (sh s) k

/-- The bill's potential at the start of stage `k`. -/
@[expose] noncomputable def pot0 (F0 : ℕ → RS E → ℝ≥0∞) (k : ℕ) (s : RS E) : ℝ≥0∞ := by
  classical
  exact if sdead s = true ∨ C.K ≤ sk s then 0
    else if Inv0 C x0 o s ∧ StepOK C x0 s ∧ sk s = k then
      ENNReal.ofReal (gK C B k) + ENNReal.ofReal (B.cVz * shareK C B grad M o s k) +
        ENNReal.ofReal (bK C B k) * min 1 (F0 k s)
    else ⊤

/-- The bill's potential after the tilt of stage `k`. -/
@[expose] noncomputable def pot1 (F1 : ℕ → RS E → ℝ≥0∞) (k : ℕ) (t : RS E) : ℝ≥0∞ := by
  classical
  exact if Inv1 C x0 o t ∧ StepOK C x0 t ∧ sk t = k then
      ENNReal.ofReal (gK C B k - B.cT) + ENNReal.ofReal (B.cVz * shareK C B grad M o t k) +
        ENNReal.ofReal (bK C B k) * min 1 (F1 k t)
    else ⊤

/-- The bill's potential after the stage of stage `k`, before the solve. -/
@[expose] noncomputable def pot2 (F2 : ℕ → RS E → ℝ≥0∞) (k : ℕ) (t : RS E) : ℝ≥0∞ := by
  classical
  exact if sdead t = true then 0
    else if Inv2 C x0 o t ∧ StepOK C x0 t ∧ sk t = k then
      ENNReal.ofReal (gK C B k - B.cT - B.cG) + ENNReal.ofReal (B.cVz * shareK C B grad M o t k) +
        ENNReal.ofReal (bK C B k - B.cB) * min 1 (F2 k t)
    else ⊤

end Pot

section Hyp

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The solve's input is good: the centre, the stage's event, the tilt's event, and the sign term within what is
left of its budget. -/
@[expose] def GoodPre (C : CountParams) (zB : ℝ) (Φ : E → ℝ) (grad : E → E) (M : E → ℝ) (gradM : E → E)
    (fs : ℝ) (o u : E) (t : RS E) : Prop :=
  Φ (center C t) - fs ≤ 2 * C.Emax * C.G ∧ StageOK C grad M o u (fspan (famOf t)) (center C t) (sg t) ∧
    ‖(C.lam / C.κf) • sc t - (fspan (famOf t)).starProjection (gradM o)‖ ≤ C.δt ∧
    zSum C grad M o (sh t) (sk t) + max (zPre C grad M o t) 0 ≤ zB

/-- The hypotheses of the run's bill: the parameters, the bills of the three machines, and the failure potential
`F0`, `F1`, `F2` with its steps under the noises of the class N3. -/
structure BillHyp (C : CountParams) (B : BillK) (St : Machine E E E) (Tm : Machine E (E × Fam E) E)
    (Sv : Machine E (E × Fam E × E × E) E) (φ Φ : E → ℝ) (grad : E → E) (M : E → ℝ) (gradM : E → E) (fs : ℝ)
    (o u x0 : E) (b : E → ℝ≥0∞) (ρ : ℝ) (F0 F1 F2 : ℕ → RS E → ℝ≥0∞) : Prop where
  γa_pos : 0 < C.γa
  R_nonneg : 0 ≤ C.R0 * √C.Emax
  ρ_ge : 2 * C.K * (C.R0 * √C.Emax) ≤ ρ
  clip : 0 ≤ C.κf / C.lam ∧ 0 ≤ C.clip * C.η ∧ C.κf / C.lam * (C.clip * C.η) ≤ C.cmax
  cT_nonneg : 0 ≤ B.cT
  cG_nonneg : 0 ≤ B.cG
  cB_nonneg : 0 ≤ B.cB
  cVg_nonneg : 0 ≤ B.cVg
  cVz_nonneg : 0 ≤ B.cVz
  cVb_nonneg : 0 ≤ B.cVb
  zB_nonneg : 0 ≤ B.zB
  tilt : ∀ N ∈ noiseN3, ∀ v : Fam E, OnFam v → Tm.ecostN N φ b (o, v) ≤ ENNReal.ofReal B.cT
  stageG : ∀ N ∈ noiseN3, ∀ y, Φ y - fs ≤ 2 * C.Emax * C.G → St.ecostN N φ b y ≤ ENNReal.ofReal B.cG
  stageB : ∀ N ∈ noiseN3, ∀ y, ‖y - x0‖ ≤ ρ → St.ecostN N φ b y ≤ ENNReal.ofReal B.cB
  solveG : ∀ N ∈ noiseN3, ∀ (v : Fam E) (c y gh : E), OnFam v → c ∈ fspan v → ‖c‖ ≤ C.cmax →
    Φ y - fs ≤ 2 * C.Emax * C.G → StageOK C grad M o u (fspan v) y gh →
    ‖(C.lam / C.κf) • c - (fspan v).starProjection (gradM o)‖ ≤ C.δt →
    Sv.ecostN N φ b (o, v, -(fspan v)ᗮ.starProjection gh, c) ≤
      ENNReal.ofReal (B.cVg + B.cVz * max ⟪-(fspan v)ᗮ.starProjection (grad y) -
        keptPoint C M o (fspan v) (-(fspan v)ᗮ.starProjection gh) c,
        keptPoint C M o (fspan v) (-(fspan v)ᗮ.starProjection gh) c⟫ 0)
  solveB : ∀ N ∈ noiseN3, ∀ (v : Fam E) (a c : E), OnFam v → a ∈ (fspan v)ᗮ → ‖a‖ ≤ C.amax → c ∈ fspan v →
    ‖c‖ ≤ C.cmax → Sv.ecostN N φ b (o, v, a, c) ≤ ENNReal.ofReal B.cVb
  f0 : ∀ k < C.K, ∀ N ∈ noiseN3, ∀ s, Inv0 C x0 o s → StepOK C x0 s → sdead s = false → sk s = k →
    ∫⁻ c, F1 k (setTilt C (s, c)) ∂(Tm.olawN N φ (tiltIn s)) ≤ F0 k s
  f1 : ∀ k < C.K, ∀ N ∈ noiseN3, ∀ t, Inv1 C x0 o t → StepOK C x0 t → sk t = k →
    ∫⁻ g, F2 k (setGh C (t, g)) ∂(St.olawN N φ (center C t)) ≤ F1 k t
  f2 : ∀ k < C.K, ∀ N ∈ noiseN3, ∀ t, Inv2 C x0 o t → StepOK C x0 t → sk t = k →
    ∫⁻ w, F0 (k + 1) (stepUpd C (t, w)) ∂(Sv.olawN N φ (solveIn t)) ≤ F2 k t
  c1 : ∀ k < C.K, ∀ t, Inv1 C x0 o t → StepOK C x0 t → sk t = k → ¬ Φ (center C t) - fs ≤ 2 * C.Emax * C.G →
    1 ≤ F1 k t
  c2 : ∀ k < C.K, ∀ t, Inv2 C x0 o t → StepOK C x0 t → sk t = k → ¬ GoodPre C B.zB Φ grad M gradM fs o u t →
    1 ≤ F2 k t

end Hyp

end BcoDim.Count.Run
