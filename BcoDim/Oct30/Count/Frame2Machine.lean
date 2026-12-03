/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.TopHyp
public import BcoDim.Oct30.Interfaces.Count.Frame2
public import BcoDim.Oct30.Model.PSimulate
public import BcoDim.Oct30.Model.N3.PSimulate
public import BcoDim.Oct30.Model.Near.Step

@[expose] public section

/-!
# Lemma 4.8 of the paper: the machine

`Frame2 k C a` of Frame2.lean from `Link1 k C a`. The machine is the
parametric simulation (`PMachine.simulate`) of the link-1 machine `M₁` at the input `w = 0`,
with parameter the first frame `fr₁ = (m₁, A₁, S₁)` and `R = (I/18 + S₁ᵀS₁/(2r²))^{1/2}` (`f2Equiv`, Frame2Sqrt.lean),
`T_E = R⁻¹`:

* the play `q` of `M₁` is played at `m₁ + T_E(retr q)` (`f2A`), its read `y` is fed to `M₁` as
  `(y + β(max(1, |m₁ + T_E retr q|)))/c_E + (1 - c_E⁻²)^{1/2} ξ` (`f2H`, `r = c_E⁻¹`), so that `M₁` runs against the
  loss `ε = e(m₁ + T_E ·)/c_E` of Frame2.lean (`physOracle_f2Loss`) with unit noise;
* the output `(m, A, S)` of `M₁` is sent to `(m₁ + T_E m, T_E A, S R)` (`f2G`), a homeomorphism of the frames
  (`f2GHomeo`), so that the law of the second frame is the image of that of link 1 on every set.

`simulate_traj`: along a run of a simulation, the simulated machine runs against `q ↦ r (ℓ(A q) + h q)` with the
noise `r z + σ ξ` (whence `Frame2PathOK` on every path from `LinkFrameOK`). `frame2Good_of`: the bounds of the lemma from the
bounds of Theorem 4.7 of the paper for `ε` at `w° = R(x° - m₁)` and `v = 0`. `frame2N`: the lemma.

`frame2N`: `Frame2N k C a` from `Link1N k C a`, the same machine. Under a noise `N` of the class N3 link 1 runs under
the completed laws `complSeq c_E⁻¹ (1 - c_E⁻²)^{1/2} N` (`f2Mach_ecostN`, `f2Mach_olawN`), which lie in N3
(`complSeq_mem_noiseN3`).
-/

open MeasureTheory ProbabilityTheory Real Set Metric
open scoped RealInnerProductSpace

namespace BcoDim.Oct30.Count

open Anchor

/-! ### The trajectory of a simulation -/

section SimTraj

variable {X Y ι α β : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace ι] [MeasurableSpace α]
  [MeasurableSpace β] (M : Machine Y ι α) {A : Y → X} (hA : Measurable A) {h : Y → ℝ} (hh : Measurable h)
  (r σ : ℝ) {g : α → β} (hg : Measurable g)

/-- Along a run of `simulate`, the simulated machine runs against `q ↦ r (ℓ(A q) + h q)` with the noise
`r z + σ ξ`; before the halt, the fresh Gaussians have moved by the number of rounds. -/
lemma simulate_traj (ℓ : X → ℝ) (s : M.S) (ξ z : ℕ → ℝ) : ∀ t,
    ((Machine.simulate M hA hh r σ hg).traj ℓ (s, ξ) z t).1 =
        M.traj (fun q => r * (ℓ (A q) + h q)) s (fun n => r * z n + σ * ξ n) t ∧
      (((Machine.simulate M hA hh r σ hg).traj ℓ (s, ξ) z t).1 ∉ M.halt →
        ((Machine.simulate M hA hh r σ hg).traj ℓ (s, ξ) z t).2 = fun n => ξ (n + t))
  | 0 => ⟨rfl, fun _ => rfl⟩
  | t + 1 => by
    obtain ⟨ih1, ih2⟩ := simulate_traj ℓ s ξ z t
    by_cases hm : ((Machine.simulate M hA hh r σ hg).traj ℓ (s, ξ) z t).1 ∈ M.halt
    · have hm' : (Machine.simulate M hA hh r σ hg).traj ℓ (s, ξ) z t ∈ (Machine.simulate M hA hh r σ hg).halt :=
        hm
      rw [Machine.traj_succ_of_mem hm']
      refine ⟨?_, fun h' => absurd hm h'⟩
      rw [ih1] at hm ⊢
      rw [Machine.traj_succ_of_mem hm]
    · have hm' : (Machine.simulate M hA hh r σ hg).traj ℓ (s, ξ) z t ∉ (Machine.simulate M hA hh r σ hg).halt :=
        hm
      have h2 := ih2 hm
      rw [ih1] at hm
      rw [Machine.traj_succ_of_not_mem hm', Machine.traj_succ_of_not_mem hm]
      refine ⟨?_, fun _ => ?_⟩
      · show M.step ((Machine.simulate M hA hh r σ hg).traj ℓ (s, ξ) z t).1
            (r * (ℓ (A (M.act ((Machine.simulate M hA hh r σ hg).traj ℓ (s, ξ) z t).1)) + z t +
              h (M.act ((Machine.simulate M hA hh r σ hg).traj ℓ (s, ξ) z t).1)) +
              σ * ((Machine.simulate M hA hh r σ hg).traj ℓ (s, ξ) z t).2 0) = _
        rw [h2, ih1]
        congr 1
        simp only [zero_add]
        ring
      · show tailSeq ((Machine.simulate M hA hh r σ hg).traj ℓ (s, ξ) z t).2 = _
        rw [h2]
        funext n
        simp only [tailSeq]
        congr 1
        omega

end SimTraj

/-! ### The maps of the simulation -/

variable {d : ℕ}

/-- The point played for the play `q` of link 1: `m₁ + T_E(retr q)`. -/
noncomputable def f2A (rz : ℝ) (θ : LinkFrame d) (q : Euc d) : Euc d := θ.1 + f2SqrtInv θ.2.2 rz (retr q)

/-- The correction added to a read at `f2A`: `β(max(1, |m₁ + T_E(retr q)|))`. -/
noncomputable def f2H (rz : ℝ) (θ : LinkFrame d) (q : Euc d) : ℝ := corr (f2A rz θ q)

/-- The second frame from the frame `(m, A, S)` of link 1: `(m₁ + T_E m, T_E A, S R)`. -/
noncomputable def f2G (rz : ℝ) (θ : LinkFrame d) (fr : LinkFrame d) : LinkFrame d :=
  (θ.1 + f2SqrtInv θ.2.2 rz fr.1, (f2SqrtInv θ.2.2 rz).comp fr.2.1, fr.2.2.comp (f2Sqrt θ.2.2 rz))

/-- The inverse of `f2G rz θ`. -/
noncomputable def f2Ginv (rz : ℝ) (θ : LinkFrame d) (fr : LinkFrame d) : LinkFrame d :=
  (f2Sqrt θ.2.2 rz (fr.1 - θ.1), (f2Sqrt θ.2.2 rz).comp fr.2.1, fr.2.2.comp (f2SqrtInv θ.2.2 rz))

lemma f2SqrtInv_apply_eq (S1 : L d) (rz : ℝ) (z : Euc d) : f2SqrtInv S1 rz z = (f2Equiv S1 rz).symm z := rfl

lemma f2Sqrt_apply_eq (S1 : L d) (rz : ℝ) (z : Euc d) : f2Sqrt S1 rz z = f2Equiv S1 rz z := rfl

lemma f2A_eq (rz : ℝ) (θ : LinkFrame d) (q : Euc d) : f2A rz θ q = θ.1 + (f2Equiv θ.2.2 rz).symm (retr q) := rfl

lemma measurable_f2A (rz : ℝ) : Measurable fun p : LinkFrame d × Euc d => f2A rz p.1 p.2 := by
  have h := measurable_f2Play (d := d) rz
  exact h

lemma measurable_f2H (rz : ℝ) : Measurable fun p : LinkFrame d × Euc d => f2H rz p.1 p.2 := by
  have h := (measurable_corr (D := d)).comp (measurable_f2A (d := d) rz)
  exact h

lemma measurable_clm_comp : Measurable fun q : L d × L d => q.1.comp q.2 :=
  (continuous_fst.clm_comp continuous_snd).measurable

lemma measurable_f2G (rz : ℝ) : Measurable fun p : LinkFrame d × LinkFrame d => f2G rz p.1 p.2 := by
  have h1 : Measurable fun p : LinkFrame d × LinkFrame d => (p.1.2.2, p.2.1) :=
    ((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have h1' := (measurable_f2SqrtInv_apply (d := d) rz).comp h1
  have hm : Measurable fun p : LinkFrame d × LinkFrame d => p.1.1 := measurable_fst.comp measurable_fst
  have hc1 := hm.add h1'
  have hS1 : Measurable fun p : LinkFrame d × LinkFrame d => p.1.2.2 :=
    (measurable_snd.comp measurable_snd).comp measurable_fst
  have hT := (measurable_f2SqrtInv (d := d) rz).comp hS1
  have hA : Measurable fun p : LinkFrame d × LinkFrame d => p.2.2.1 :=
    (measurable_fst.comp measurable_snd).comp measurable_snd
  have hc2 := (measurable_clm_comp (d := d)).comp (hT.prodMk hA)
  have hR := (measurable_f2Sqrt (d := d) rz).comp hS1
  have hS : Measurable fun p : LinkFrame d × LinkFrame d => p.2.2.2 :=
    (measurable_snd.comp measurable_snd).comp measurable_snd
  have hc3 := (measurable_clm_comp (d := d)).comp (hS.prodMk hR)
  have h := hc1.prodMk (hc2.prodMk hc3)
  exact h

lemma f2Ginv_f2G (rz : ℝ) (θ fr : LinkFrame d) : f2Ginv rz θ (f2G rz θ fr) = fr := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show f2Sqrt θ.2.2 rz (θ.1 + f2SqrtInv θ.2.2 rz fr.1 - θ.1) = fr.1
    rw [add_sub_cancel_left, f2Sqrt_apply_eq, f2SqrtInv_apply_eq, ContinuousLinearEquiv.apply_symm_apply]
  · refine ContinuousLinearMap.ext fun y => ?_
    show f2Sqrt θ.2.2 rz (f2SqrtInv θ.2.2 rz (fr.2.1 y)) = fr.2.1 y
    rw [f2Sqrt_apply_eq, f2SqrtInv_apply_eq, ContinuousLinearEquiv.apply_symm_apply]
  · refine ContinuousLinearMap.ext fun y => ?_
    show fr.2.2 (f2Sqrt θ.2.2 rz (f2SqrtInv θ.2.2 rz y)) = fr.2.2 y
    rw [f2Sqrt_apply_eq, f2SqrtInv_apply_eq, ContinuousLinearEquiv.apply_symm_apply]

lemma f2G_f2Ginv (rz : ℝ) (θ fr : LinkFrame d) : f2G rz θ (f2Ginv rz θ fr) = fr := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show θ.1 + f2SqrtInv θ.2.2 rz (f2Sqrt θ.2.2 rz (fr.1 - θ.1)) = fr.1
    rw [f2Sqrt_apply_eq, f2SqrtInv_apply_eq, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]
  · refine ContinuousLinearMap.ext fun y => ?_
    show f2SqrtInv θ.2.2 rz (f2Sqrt θ.2.2 rz (fr.2.1 y)) = fr.2.1 y
    rw [f2Sqrt_apply_eq, f2SqrtInv_apply_eq, ContinuousLinearEquiv.symm_apply_apply]
  · refine ContinuousLinearMap.ext fun y => ?_
    show fr.2.2 (f2SqrtInv θ.2.2 rz (f2Sqrt θ.2.2 rz y)) = fr.2.2 y
    rw [f2Sqrt_apply_eq, f2SqrtInv_apply_eq, ContinuousLinearEquiv.symm_apply_apply]

lemma continuous_f2G (rz : ℝ) (θ : LinkFrame d) : Continuous (f2G rz θ) := by
  have h1 : Continuous fun fr : LinkFrame d => θ.1 + f2SqrtInv θ.2.2 rz fr.1 :=
    continuous_const.add ((f2SqrtInv θ.2.2 rz).continuous.comp continuous_fst)
  have h2 : Continuous fun fr : LinkFrame d => (f2SqrtInv θ.2.2 rz).comp fr.2.1 :=
    continuous_const.clm_comp (continuous_fst.comp continuous_snd)
  have h3 : Continuous fun fr : LinkFrame d => fr.2.2.comp (f2Sqrt θ.2.2 rz) :=
    (continuous_snd.comp continuous_snd).clm_comp continuous_const
  exact h1.prodMk (h2.prodMk h3)

lemma continuous_f2Ginv (rz : ℝ) (θ : LinkFrame d) : Continuous (f2Ginv rz θ) := by
  have h1 : Continuous fun fr : LinkFrame d => f2Sqrt θ.2.2 rz (fr.1 - θ.1) :=
    (f2Sqrt θ.2.2 rz).continuous.comp (continuous_fst.sub continuous_const)
  have h2 : Continuous fun fr : LinkFrame d => (f2Sqrt θ.2.2 rz).comp fr.2.1 :=
    continuous_const.clm_comp (continuous_fst.comp continuous_snd)
  have h3 : Continuous fun fr : LinkFrame d => fr.2.2.comp (f2SqrtInv θ.2.2 rz) :=
    (continuous_snd.comp continuous_snd).clm_comp continuous_const
  exact h1.prodMk (h2.prodMk h3)

/-- `f2G rz θ` as a homeomorphism of the frames. -/
noncomputable def f2GHomeo (rz : ℝ) (θ : LinkFrame d) : LinkFrame d ≃ₜ LinkFrame d where
  toFun := f2G rz θ
  invFun := f2Ginv rz θ
  left_inv := f2Ginv_f2G rz θ
  right_inv := f2G_f2Ginv rz θ
  continuous_toFun := continuous_f2G rz θ
  continuous_invFun := continuous_f2Ginv rz θ

/-! ### The machine -/

lemma one_le_f2cE : 1 ≤ f2cE := by
  have h := Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)
  rw [Real.sqrt_one] at h
  unfold f2cE
  linarith

lemma f2_hmix : f2cE⁻¹ ^ 2 + √(1 - f2cE⁻¹ ^ 2) ^ 2 = 1 := by
  have h1 : f2cE⁻¹ ≤ 1 := inv_le_one_of_one_le₀ one_le_f2cE
  have h0 : 0 ≤ f2cE⁻¹ := inv_nonneg.2 f2cE_pos.le
  have h2 : f2cE⁻¹ ^ 2 ≤ 1 := by nlinarith
  rw [Real.sq_sqrt (by linarith)]
  ring

/-- The parametric simulation of the link-1 machine `M₁`, parameter the first frame. -/
@[reducible] noncomputable def f2Sim (M1 : Machine (Euc d) (Euc d) (LinkFrame d)) (rz : ℝ) :
    PMachine (LinkFrame d) (Euc d) (Euc d) (LinkFrame d) :=
  PMachine.simulate (PMachine.const (Θ := LinkFrame d) M1) (A := f2A rz) (h := f2H rz) (r := fun _ => f2cE⁻¹)
    (σ := fun _ => √(1 - f2cE⁻¹ ^ 2)) (g := f2G rz) (measurable_f2A rz) (measurable_f2H rz) measurable_const
    measurable_const (measurable_f2G rz)

/-- The machine of Lemma 4.8 of the paper: `f2Sim` at the input `w = 0`, from the first frame. -/
@[reducible] noncomputable def f2Mach (M1 : Machine (Euc d) (Euc d) (LinkFrame d)) (rz : ℝ) :
    Machine (Euc d) (LinkFrame d) (LinkFrame d) :=
  (f2Sim M1 rz).toMachine.comap (fun fr₁ : LinkFrame d => (fr₁, (0 : Euc d))) (measurable_id.prodMk measurable_const)

variable (M1 : Machine (Euc d) (Euc d) (LinkFrame d)) (rz : ℝ)

/-- The output of a run of `f2Mach`: `f2G` of the output of a run of `M₁` from `0`. -/
lemma f2Mach_out (ℓ : Euc d → ℝ) (fr₁ : LinkFrame d) (ω : M1.Ω × (ℕ → ℝ)) (z : ℕ → ℝ) :
    (f2Mach M1 rz).out ((f2Mach M1 rz).final ℓ ((f2Mach M1 rz).init fr₁ ω) z) =
      f2G rz fr₁ (M1.out (M1.final (fun q => f2cE⁻¹ * (ℓ (f2A rz fr₁ q) + f2H rz fr₁ q)) (M1.init 0 ω.1)
        (fun n => f2cE⁻¹ * z n + √(1 - f2cE⁻¹ ^ 2) * ω.2 n))) := by
  have h3 := (simulate_traj ((PMachine.const (Θ := LinkFrame d) M1).freeze fr₁)
    (PMachine.measurable_slice (measurable_f2A rz) fr₁) (PMachine.measurable_slice (measurable_f2H rz) fr₁)
    f2cE⁻¹ (√(1 - f2cE⁻¹ ^ 2)) (PMachine.measurable_slice (measurable_f2G rz) fr₁) ℓ (M1.init 0 ω.1) ω.2 z
    M1.bound).1
  show f2G rz ((((f2Sim M1 rz).toMachine.comap (fun fr₁ : LinkFrame d => (fr₁, (0 : Euc d)))
      (measurable_id.prodMk measurable_const)).traj ℓ (fr₁, (M1.init 0 ω.1, ω.2)) z M1.bound).1)
      (M1.out ((((f2Sim M1 rz).toMachine.comap (fun fr₁ : LinkFrame d => (fr₁, (0 : Euc d)))
        (measurable_id.prodMk measurable_const)).traj ℓ (fr₁, (M1.init 0 ω.1, ω.2)) z M1.bound).2.1)) = _
  rw [Machine.traj_comap, PMachine.traj_toMachine]
  exact congrArg (fun s => f2G rz fr₁ (M1.out s)) h3

/-- The bill of `f2Mach` from `fr₁` under a noise `N` is that of `M₁` from `0` against the simulated loss, under the
completed laws `complSeq c_E⁻¹ (1 - c_E⁻²)^{1/2} N`. -/
lemma f2Mach_ecostN {ℓ : Euc d → ℝ} (hℓ : Measurable ℓ) {b : Euc d → ENNReal} (hb : Measurable b) (N : NoiseSeq)
    (fr₁ : LinkFrame d) :
    (f2Mach M1 rz).ecostN N ℓ b fr₁ =
      M1.ecostN (complSeq f2cE⁻¹ √(1 - f2cE⁻¹ ^ 2) N) (fun q => f2cE⁻¹ * (ℓ (f2A rz fr₁ q) + f2H rz fr₁ q))
        (fun q => b (f2A rz fr₁ q)) 0 := by
  unfold f2Mach
  rw [Machine.ecostN_comap]
  exact PMachine.ecostN_simulate (PMachine.const (Θ := LinkFrame d) M1) (measurable_f2A rz) (measurable_f2H rz)
    measurable_const measurable_const (measurable_f2G rz) hℓ hb N fr₁ 0

/-- The law of the output of `f2Mach` from `fr₁` under a noise `N` is the image by `f2G` of that of `M₁` from `0`
under the completed laws. -/
lemma f2Mach_olawN {ℓ : Euc d → ℝ} (hℓ : Measurable ℓ) (N : NoiseSeq) (fr₁ : LinkFrame d) :
    (f2Mach M1 rz).olawN N ℓ fr₁ =
      (M1.olawN (complSeq f2cE⁻¹ √(1 - f2cE⁻¹ ^ 2) N) (fun q => f2cE⁻¹ * (ℓ (f2A rz fr₁ q) + f2H rz fr₁ q))
        0).map (f2G rz fr₁) := by
  unfold f2Mach
  rw [Machine.olawN_comap]
  exact PMachine.olawN_simulate (PMachine.const (Θ := LinkFrame d) M1) (measurable_f2A rz) (measurable_f2H rz)
    measurable_const measurable_const (measurable_f2G rz) hℓ N fr₁ 0

/-! ### The second frame from the first -/

section Good

variable {k : LGConst} {C : ℝ} {a : ℕ} {h r : ℝ} {f : Euc d → ℝ} {xo : Euc d} {fr₁ frw fr : LinkFrame d}
  {R : Euc d ≃L[ℝ] Euc d}

/-- The cut level set of `E₂` in the second frame is that of `e₂` in the frame of link 1, at the level `ℓ₀/c_E`. -/
lemma cutFrame_f2 (hN : ∀ y, ellGauge r fr₁.2.2 y = ‖R y‖) (h1 : fr.1 = fr₁.1 + R.symm frw.1)
    (h3 : ∀ y, fr.2.2 y = frw.2.2 (R y)) (p : LGPar d) (l0 : ℝ) :
    cutFrame p (ellExt r fr₁ f) l0 ⟨fr.1, fr.2.1, fr.2.2, 0⟩ =
      cutFrame p (ext (f2Loss f fr₁.1 R)) (l0 / f2cE) ⟨frw.1, frw.2.1, frw.2.2, 0⟩ := by
  have key : ∀ y, fr.2.2 (y - fr.1) = frw.2.2 (R (y - fr₁.1) - frw.1) := fun y => by
    rw [h3, h1, show y - (fr₁.1 + R.symm frw.1) = (y - fr₁.1) - R.symm frw.1 by abel, map_sub,
      ContinuousLinearEquiv.apply_symm_apply]
  have hE : ∀ y, ellExt r fr₁ f y ≤ l0 ↔ ext (f2Loss f fr₁.1 R) (R (y - fr₁.1)) ≤ l0 / f2cE := fun y => by
    rw [ellExt_eq hN, le_div_iff₀ f2cE_pos, mul_comm]
  ext z
  constructor
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    change ellExt r fr₁ f y ≤ l0 at hy1
    change ‖fr.2.2 (y - fr.1)‖ ≤ p.D1 at hy2
    refine ⟨R (y - fr₁.1), ⟨?_, ?_⟩, ?_⟩
    · change ext (f2Loss f fr₁.1 R) (R (y - fr₁.1)) ≤ l0 / f2cE
      exact (hE y).1 hy1
    · change ‖frw.2.2 (R (y - fr₁.1) - frw.1)‖ ≤ p.D1
      rw [← key]
      exact hy2
    · change frw.2.2 (R (y - fr₁.1) - frw.1) = fr.2.2 (y - fr.1)
      rw [key]
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
    change ext (f2Loss f fr₁.1 R) u ≤ l0 / f2cE at hu1
    change ‖frw.2.2 (u - frw.1)‖ ≤ p.D1 at hu2
    have hu : R (fr₁.1 + R.symm u - fr₁.1) = u := by
      rw [add_sub_cancel_left, ContinuousLinearEquiv.apply_symm_apply]
    refine ⟨fr₁.1 + R.symm u, ⟨?_, ?_⟩, ?_⟩
    · change ellExt r fr₁ f (fr₁.1 + R.symm u) ≤ l0
      rw [hE, hu]
      exact hu1
    · change ‖fr.2.2 (fr₁.1 + R.symm u - fr.1)‖ ≤ p.D1
      rw [key, hu]
      exact hu2
    · change fr.2.2 (fr₁.1 + R.symm u - fr.1) = frw.2.2 (u - frw.1)
      rw [key, hu]

/-- On every path: `Frame2PathOK` from `LinkFrameOK` of link 1. -/
theorem frame2PathOK_of (hN : ∀ y, ellGauge r fr₁.2.2 y = ‖R y‖) (h2 : ∀ y, fr.2.1 y = R.symm (frw.2.1 y))
    (h3 : ∀ y, fr.2.2 y = frw.2.2 (R y)) {h : ℝ} (hok : LinkFrameOK k h frw) : Frame2PathOK r fr₁ fr := by
  refine ⟨ContinuousLinearMap.ext fun y => ?_, ContinuousLinearMap.ext fun y => ?_, fun y => ?_⟩
  · show fr.2.2 (fr.2.1 y) = y
    rw [h2, h3, ContinuousLinearEquiv.apply_symm_apply]
    exact DFunLike.congr_fun hok.2.1 y
  · show fr.2.1 (fr.2.2 y) = y
    have e : frw.2.1 (frw.2.2 (R y)) = R y := DFunLike.congr_fun hok.2.2 (R y)
    rw [h2, h3, e]
    exact ContinuousLinearEquiv.symm_apply_apply R y
  · rw [hN, h2, ContinuousLinearEquiv.apply_symm_apply]
    exact linkFrameOK_norm_A_le hok y

/-- (2a) to (2c) of the second frame from (1a) to (1c) of link 1 for `ε` at `w° = R(x° - m₁)` and `v = 0`. -/
theorem frame2Good_of (hf : f ∈ LossB d) (hR : ∀ z, ‖R z‖ ^ 2 = ‖z‖ ^ 2 / 18 + ‖fr₁.2.2 z‖ ^ 2 / (2 * r ^ 2))
    (hN : ∀ y, ellGauge r fr₁.2.2 y = ‖R y‖) (hh1 : h ≤ 1 / 10) (hxo : xo ∈ closedBall (0 : Euc d) 1)
    (hmin : ∀ x ∈ closedBall (0 : Euc d) 1, f xo ≤ f x) (hw : ‖R (xo - fr₁.1)‖ ≤ 1)
    (h1 : fr.1 = fr₁.1 + R.symm frw.1) (h2 : ∀ y, fr.2.1 y = R.symm (frw.2.1 y))
    (h3 : ∀ y, fr.2.2 y = frw.2.2 (R y))
    (hg : Link1Good k C a h (f2Loss f fr₁.1 R) (R (xo - fr₁.1)) 0 frw) :
    Frame2Good k C a h r fr₁ f xo fr := by
  have key : ∀ y, fr.2.2 (y - fr.1) = frw.2.2 (R (y - fr₁.1) - frw.1) := fun y => by
    rw [h3, h1, show y - (fr₁.1 + R.symm frw.1) = (y - fr₁.1) - R.symm frw.1 by abel, map_sub,
      ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hint : (fun w => ellExt r fr₁ f (fr.1 + fr.2.1 w)) = f2F f fr₁.1 R frw := by
      funext w
      rw [ellExt_eq hN, h1, h2, show fr₁.1 + R.symm frw.1 + R.symm (frw.2.1 w) - fr₁.1 =
        R.symm (frw.1 + frw.2.1 w) by rw [map_add]; abel, ContinuousLinearEquiv.apply_symm_apply]
      rfl
    rw [hint, frameCE_eq]
    have := f2_cloud_le hxo hg
    linarith
  · rw [hN, h1, add_sub_cancel_left, ContinuousLinearEquiv.apply_symm_apply]
    have := f2_centre_le hf hR hxo hmin hg
    linarith
  · rw [key]
    exact hg.2.1
  · rw [key, sub_self, map_zero]
    have := hg.2.2.1
    rw [f2_linkRho_zero hxo hw] at this
    rw [frame2Rho, frameCE_eq]
    exact this
  · intro l0 hl0
    rw [cutFrame_f2 hN h1 h3]
    have hle : f2Loss f fr₁.1 R (R (xo - fr₁.1)) ≤ l0 / f2cE := by
      rw [f2Loss_at hxo]
      exact div_le_div_of_nonneg_right hl0 f2cE_pos.le
    have := hg.2.2.2 (l0 / f2cE) hle
    rw [f2Loss_at hxo, ← sub_div, div_div] at this
    rw [frameCE_eq]
    exact this

end Good

/-! ### Lemma 4.8 of the paper -/

/-- **Lemma 4.8 of the paper** under every noise of the noise class of Lemma 2.1 of the paper, from Theorem 4.7 of
the paper under every noise of that class, with the same constants: under `N`, the first frame runs under the
completed laws `complSeq c_E⁻¹ (1 - c_E⁻²)^{1/2} N`, which lie in N3. -/
theorem frame2N {k : LGConst} {C : ℝ} {a : ℕ} (hL : Link1N k C a) : Frame2N k C a := by
  intro D hD r hr h₂ hh0 hh1 δ hδ0 hδ1
  obtain ⟨M1, hpath, hbound, hgood⟩ := hL D hD h₂ hh0 (by linarith) δ hδ0 hδ1
  refine ⟨f2Mach M1 r, fun ℓ fr₁ ω z => ?_, hbound, ?_⟩
  · rw [f2Mach_out M1 r ℓ fr₁ ω z]
    exact frame2PathOK_of (R := f2Equiv fr₁.2.2 r) (ellGauge_eq r fr₁.2.2) (fun _ => rfl) (fun _ => rfl)
      (hpath _ _ _ _)
  · intro f hf xo hxo hmin N hN fr₁ hE
    have hR := f2Equiv_norm_sq (d := D) fr₁.2.2 r
    have hN' := ellGauge_eq (d := D) r fr₁.2.2
    have hw : ‖f2Equiv fr₁.2.2 r (xo - fr₁.1)‖ ≤ 1 := by rw [← hN']; exact hE
    have hε := f2Loss_mem (m1 := fr₁.1) hf hR
    have hxw : f2Equiv fr₁.2.2 r (xo - fr₁.1) ∈ closedBall (0 : Euc D) 1 := mem_closedBall_zero_iff.2 hw
    have hminw : ∀ x ∈ closedBall (0 : Euc D) 1,
        f2Loss f fr₁.1 (f2Equiv fr₁.2.2 r) (f2Equiv fr₁.2.2 r (xo - fr₁.1)) ≤ f2Loss f fr₁.1 (f2Equiv fr₁.2.2 r) x :=
      fun x _ => by rw [f2Loss_at hxo]; exact f2Loss_ge hmin x
    have hNc : complSeq f2cE⁻¹ √(1 - f2cE⁻¹ ^ 2) N ∈ noiseN3 := complSeq_mem_noiseN3 hN f2_hmix.le
    obtain ⟨hbill, hlaw⟩ := hgood _ hε _ hxw hminw _ hNc
    have hℓ := LossB.measurable_physOracle hf
    have hloss : (fun q => f2cE⁻¹ * (physOracle f (f2A r fr₁ q) + f2H r fr₁ q)) =
        physOracle (f2Loss f fr₁.1 (f2Equiv fr₁.2.2 r)) := by
      funext q
      rw [physOracle_f2Loss, div_eq_inv_mul, f2H, corr, f2A_eq]
    refine ⟨?_, fun hρ => ?_⟩
    · rw [f2Mach_ecostN M1 r hℓ (LossB.measurable_physBill hf) N fr₁, hloss]
      have hb : ∀ q, physBill f (f2A r fr₁ q) ≤
          ENNReal.ofReal f2cE * physBill (f2Loss f fr₁.1 (f2Equiv fr₁.2.2 r)) q := fun q => by
        unfold physBill
        rw [← ENNReal.ofReal_mul f2cE_pos.le, f2A_eq]
        exact ENNReal.ofReal_le_ofReal (excess_f2_le hxo hmin hw q)
      calc _ ≤ M1.ecostN (complSeq f2cE⁻¹ √(1 - f2cE⁻¹ ^ 2) N) (physOracle (f2Loss f fr₁.1 (f2Equiv fr₁.2.2 r)))
            (fun q => ENNReal.ofReal f2cE * physBill (f2Loss f fr₁.1 (f2Equiv fr₁.2.2 r)) q) 0 :=
          Machine.ecostN_mono_bill hb 0
        _ = ENNReal.ofReal f2cE * M1.ecostN (complSeq f2cE⁻¹ √(1 - f2cE⁻¹ ^ 2) N)
            (physOracle (f2Loss f fr₁.1 (f2Equiv fr₁.2.2 r))) (physBill (f2Loss f fr₁.1 (f2Equiv fr₁.2.2 r))) 0 :=
          Machine.ecostN_const_mul_bill ENNReal.ofReal_ne_top 0
        _ ≤ ENNReal.ofReal f2cE * ENNReal.ofReal ((1 + C * log (2 / δ) ^ 2 / (h₂ ^ 2 * anchorHorizon k D h₂)) *
            (h₂ * anchorHorizon k D h₂ / 2 + 12)) := mul_le_mul' le_rfl (hbill 0)
        _ = _ := by rw [← ENNReal.ofReal_mul f2cE_pos.le, frameCE_eq]
    · rw [f2Mach_olawN M1 r hℓ N fr₁, hloss]
      have hρ' : linkRho k h₂ (f2Loss f fr₁.1 (f2Equiv fr₁.2.2 r)) (f2Equiv fr₁.2.2 r (xo - fr₁.1)) 0 ≤ 9.9 := by
        rw [f2_linkRho_zero hxo hw]
        rw [frame2Rho, frameCE_eq] at hρ
        exact hρ
      have hcoe : ⇑(f2GHomeo r fr₁).toMeasurableEquiv = f2G r fr₁ := rfl
      have hpre : ∀ frw, ¬ Frame2Good k C a h₂ r fr₁ f xo (f2G r fr₁ frw) →
          ¬ Link1Good k C a h₂ (f2Loss f fr₁.1 (f2Equiv fr₁.2.2 r)) (f2Equiv fr₁.2.2 r (xo - fr₁.1)) 0 frw :=
        fun frw hbad hg => hbad (frame2Good_of hf hR hN' hh1 hxo hmin hw rfl (fun _ => rfl) (fun _ => rfl) hg)
      rw [← hcoe, MeasurableEquiv.map_apply]
      refine le_trans (measure_mono fun frw hfrw => hpre frw hfrw) (hlaw 0 ?_ hρ')
      rw [norm_zero]
      exact Real.sqrt_nonneg _

end BcoDim.Oct30.Count
