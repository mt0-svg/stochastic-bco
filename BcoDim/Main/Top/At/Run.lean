/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Top.At.Frame
public import BcoDim.Main.StageHyp
public import BcoDim.Main.Currency
public import BcoDim.Count.Spec.RunBill
public import BcoDim.Main.Top.BillDef

@[expose] public section

/-!
# The run of the count at a good frame: its failure and its bill

At a point `P` of the inputs `inputs18 k C a`, on a frame that passes link 1's checks and its good event at the input
`retr c` (`f(retr c) ≤ f(x°) + G`, `ρ ≤ 1`) and at an origin of the origin's event, the run of the count
`Run.runM P.count (stageGrad γ St) Tm Sv` meets the four hypotheses of `RunSpec` (`run_hyps_frame`): the frame
(`runFrame_at`), the stage's hypothesis (`stageHyp_of_spec` on the far body `runKout`), the tilt's and the solve's.
Hence (`run_fail_frame`) it ends with `Φ(x_K) - f(x°) > c_out G` with probability at most
`p_A = K p_st + 2δ + K p_v + δ_T` (`runFail`), and (`run_bill_frame`) its bill in the frame's currency is at most
`runBill`: `K (c_T + c_G + c_Vg) + c_Vz (c_Z^B + c_sign) G/γ_a + K (c_B + c_Vb) p_A`, with

* `c_T = 2 J_t N_t lo C₁ h` (the tilt's bill at the origin's level `M(o) - f(x°) ≤ lo C₁ h`),
* `c_G = T_st (22/5 E_max G + G/C₀)` (`stage_cost_good`), `c_B = T_st ((41/40 + (6/5) K² E_max) G + G/C₀)`
  (`stage_cost_far`, within `2 K R₀ E_max^{1/2}` of the start),
* `c_Vg`, `c_Vz`, `c_Vb` the solve's bills (`SolveBillGood`, `SolveBillAdm`, the two rows of the solve in
  `RunBillSpec`).
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Main

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count BcoDim.Stage BcoDim.Origin Anchor

section Defs

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The solve's bill at an input from a good stage (the centre good, `StageOK`, the tilt's event): at most
`c_Vg + c_Vz (Z)₊` with the sign term `Z = ⟪θ* - x*, x*⟫`. -/
def SolveBillGood (C : CountParams) (φ Φ M : E → ℝ) (grad gradM : E → E) (fs : ℝ) (o u : E) (b : E → ℝ≥0∞)
    (Sv : Machine E (E × Run.Fam E × E × E) E) (cVg cVz : ℝ) : Prop :=
  ∀ N ∈ noiseN3, ∀ (v : Run.Fam E) (c y gh : E), OnFam v → c ∈ fspan v → ‖c‖ ≤ C.cmax →
    Φ y - fs ≤ 2 * C.Emax * C.G → StageOK C grad M o u (fspan v) y gh →
    ‖(C.lam / C.κf) • c - (fspan v).starProjection (gradM o)‖ ≤ C.δt →
    Sv.ecostN N φ b (o, v, -(fspan v)ᗮ.starProjection gh, c) ≤
      ENNReal.ofReal (cVg + cVz * max ⟪-(fspan v)ᗮ.starProjection (grad y) -
        keptPoint C M o (fspan v) (-(fspan v)ᗮ.starProjection gh) c,
        keptPoint C M o (fspan v) (-(fspan v)ᗮ.starProjection gh) c⟫ 0)

/-- The solve's bill at every admissible input: at most `c_Vb`. -/
def SolveBillAdm (C : CountParams) (φ : E → ℝ) (o : E) (b : E → ℝ≥0∞) (Sv : Machine E (E × Run.Fam E × E × E) E)
    (cVb : ℝ) : Prop :=
  ∀ N ∈ noiseN3, ∀ (v : Run.Fam E) (a c : E), OnFam v → a ∈ (fspan v)ᗮ → ‖a‖ ≤ C.amax → c ∈ fspan v →
    ‖c‖ ≤ C.cmax → Sv.ecostN N φ b (o, v, a, c) ≤ ENNReal.ofReal cVb

end Defs

section Run

attribute [local instance] Run.inhab

variable (P : Point) (hV : P.Valid) (hp : P.Pos) (hI : P.toInputs.Valid) {k : LGConst} {C : ℝ} {a : ℕ}
  (hP : P.toInputs = inputs18 k C a)
  {St : Machine (Euc P.n) (Euc P.n) (Euc P.n)}
  (hSt : ∀ (φ : Euc P.n → ℝ) (ψs : ℝ) (Kout : Set (Euc P.n)), StageFrame' P.stage φ ψs Kout →
    StageSpec' P.stage φ ψs Kout St)
  {Tm : Machine (Euc P.n) (Euc P.n × Run.Fam (Euc P.n)) (Euc P.n)}
  (hTm : ∀ (φ : Euc P.n → ℝ) (b : Euc P.n → ℝ≥0∞) (fs : ℝ) (o : Euc P.n), Measurable φ → Measurable b →
    (∀ x y, |φ x - φ y| ≤ P.origin.Λ * ‖x - y‖) → (∀ x, fs ≤ φ x) →
    (∀ x, b x ≤ ENNReal.ofReal (P.origin.G * (φ x - fs))) →
    TiltHyp P.count φ (steinGrad φ (1 / 2)) o Tm ∧
    ∀ N ∈ noiseN3, ∀ v : Run.Fam (Euc P.n), OnFam v →
      Tm.ecostN N φ b (o, v) ≤ ENNReal.ofReal (2 * P.tilt.Jt * P.tilt.Nt * (P.origin.G * (smoothed φ (1 / 2) o - fs))))
  {Sv : Machine (Euc P.n) (Euc P.n × Run.Fam (Euc P.n) × Euc P.n × Euc P.n) (Euc P.n)}
  (hSv : ∀ (φ M : Euc P.n → ℝ) (o : Euc P.n) (fs : ℝ), Measurable φ → (∀ x y, |φ x - φ y| ≤ P.Λ * ‖x - y‖) →
    ConvexOn ℝ Set.univ φ → (∀ x, M x = smoothed φ (1 / 2) x) → (∀ x, fs ≤ M x) →
    M o - fs ≤ P.count.lo * (P.count.C1 * P.count.h) → SolveHyp P.count φ M o Sv)
  {f : Euc P.n → ℝ} (hf : f ∈ LossB P.n) {xo : Euc P.n} (hxo : xo ∈ Metric.closedBall 0 1)
  (hmin : ∀ x ∈ Metric.closedBall (0 : Euc P.n) 1, f xo ≤ f x)
  {fr : LinkFrame P.n} {c : Euc P.n} (hok : LinkFrameOK k P.h1 fr)
  (hgood : Link1Good k C a P.h1 f xo (retr c) fr) (hc : f (retr c) ≤ f xo + P.G)
  (hρ : linkRho k P.h1 f xo (retr c) ≤ 1) {o : Euc P.n}
  (ho : OriginEvent P.origin P.A (frameLoss f fr) (f xo) (o, false))

include hV hp hI hP hSt hTm hSv hf hxo hmin hok hgood hc hρ ho

/-- **The four hypotheses of the run** at a good frame and a good origin. -/
theorem run_hyps_frame :
    RunFrame P.count (freeEnergy (smoothed (frameLoss f fr) P.stage.s) P.stage.ν P.stage.γ)
      (fun y => (-P.stage.γ⁻¹) • gibbsMean (smoothed (frameLoss f fr) P.stage.s) P.stage.ν P.stage.γ y)
      (smoothed (frameLoss f fr) (1 / 2)) (steinGrad (frameLoss f fr) (1 / 2)) (f xo) o
      (frameComp P fr xo) (frameX0 P fr c) ∧
    StageHyp P.count (frameLoss f fr) (freeEnergy (smoothed (frameLoss f fr) P.stage.s) P.stage.ν P.stage.γ) (f xo)
      (fun y => (-P.stage.γ⁻¹) • gibbsMean (smoothed (frameLoss f fr) P.stage.s) P.stage.ν P.stage.γ y)
      (smoothed (frameLoss f fr) (1 / 2)) o (frameComp P fr xo) (stageGrad P.stage.γ St) ∧
    TiltHyp P.count (frameLoss f fr) (steinGrad (frameLoss f fr) (1 / 2)) o Tm ∧
    SolveHyp P.count (frameLoss f fr) (smoothed (frameLoss f fr) (1 / 2)) o Sv := by
  have hA := Point.A_eq hP
  have hRF := runFrame_at P hV hp hI hP hf hxo hmin hok hgood hc hρ ho
  have hxm : f xo = minB f :=
    le_antisymm (le_csInf ⟨f xo, Set.mem_image_of_mem f hxo⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hmin x hx))
      (LossB.minB_le hf hxo)
  have hΛ : (0 : ℝ) ≤ 5 / 2 * √(2 / (P.n : ℝ)) := by positivity
  have hlip := frameLoss_lip hf hok
  have hconv := frameLoss_convex (fr := fr) hf
  have hlow : ∀ z, f xo ≤ frameLoss f fr z := frameLoss_ge hf hxm
  have hφ : Measurable (frameLoss f fr) := (continuous_of_lip hlip).measurable
  have hG : 0 < P.G := hp.G_pos
  refine ⟨hRF, ?_, ?_, ?_⟩
  · -- the stage
    obtain ⟨hSF, hoK, huK, hcut⟩ := runKout_spec P hV hp hP hf hxm hok hgood ho hRF.u_le hRF.o_le
    have hγ : 0 < P.stage.γ := by
      show 0 < P.R0 ^ 2 / P.G
      exact div_pos (pow_pos hp.R0_pos 2) hG
    refine stageHyp_of_spec (hSt _ _ _ hSF) hφ hγ (fun _ => rfl) (fun _ => rfl) hoK huK hcut rfl rfl rfl rfl rfl rfl
      ?_ ?_ ?_
    · show 5 ≤ P.A.dS
      rw [hA]
      decide
    · have := hV.count.Emax_le
      show 2 * P.count.Emax * P.G ≤ 4 * P.G
      nlinarith
    · have h12 : P.A.abortS = 12 := by rw [hA]; rfl
      show 12 * P.R0 / (P.R0 ^ 2 / P.G) ≤ P.A.abortS * P.G / P.R0
      rw [h12]
      have hR := hp.R0_pos
      refine le_of_eq ?_
      field_simp
  · -- the tilt
    have hb : Measurable fun x => ENNReal.ofReal (P.origin.G * (frameLoss f fr x - f xo)) :=
      ENNReal.measurable_ofReal.comp ((hφ.sub_const _).const_mul _)
    exact (hTm (frameLoss f fr) _ (f xo) o hφ hb hlip hlow fun _ => le_rfl).1
  · -- the solve
    exact hSv (frameLoss f fr) _ o (f xo) hφ hlip hconv (fun _ => rfl) hRF.M_ge hRF.Mo_le

/-- **The failure of the run** at a good frame and a good origin: `Φ(x_K) - f(x°) > c_out G` with probability at most
`p_A`, under every noise of the class N3. -/
theorem run_fail_frame (hRun : RunSpec) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (Run.runM P.count (stageGrad P.stage.γ St) Tm Sv).olawN N (frameLoss f fr) (frameX0 P fr c, o)
      {x | P.count.cout * P.count.G <
        freeEnergy (smoothed (frameLoss f fr) P.stage.s) P.stage.ν P.stage.γ x - f xo} ≤
      ENNReal.ofReal (runFail P) := by
  obtain ⟨hRF, hSH, hTH, hSVH⟩ := run_hyps_frame P hV hp hI hP hSt hTm hSv hf hxo hmin hok hgood hc hρ ho
  have hφ : Measurable (frameLoss f fr) := (continuous_of_lip (frameLoss_lip hf hok)).measurable
  exact hRun P.count (Euc P.n) hV.peel hV.count _ Tm Sv (frameLoss f fr) _ _ _ _ (f xo) o _ _ hφ hRF hSH hTH hSVH
    N hN

/-- **The bill of the run** at a good frame and a good origin, in the frame's currency: at most `runBill`, under
every noise of the class N3, when the solve's bills are `c_Vg`, `c_Vz`, `c_Vb`. -/
theorem run_bill_frame (hRunBill : RunBillSpec) {cVg cVz cVb : ℝ} (hVg : 0 ≤ cVg) (hVz : 0 ≤ cVz) (hVb : 0 ≤ cVb)
    (hSvG : SolveBillGood P.count (frameLoss f fr)
      (freeEnergy (smoothed (frameLoss f fr) P.stage.s) P.stage.ν P.stage.γ)
      (smoothed (frameLoss f fr) (1 / 2))
      (fun y => (-P.stage.γ⁻¹) • gibbsMean (smoothed (frameLoss f fr) P.stage.s) P.stage.ν P.stage.γ y)
      (steinGrad (frameLoss f fr) (1 / 2)) (f xo) o (frameComp P fr xo) (octBill (frameLoss f fr) (f xo)) Sv
      cVg cVz)
    (hSvA : SolveBillAdm P.count (frameLoss f fr) o (octBill (frameLoss f fr) (f xo)) Sv cVb)
    {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (Run.runM P.count (stageGrad P.stage.γ St) Tm Sv).ecostN N (frameLoss f fr) (octBill (frameLoss f fr) (f xo))
      (frameX0 P fr c, o) ≤ ENNReal.ofReal (runBill P cVg cVz cVb) := by
  obtain ⟨hRF, hSH, hTH, hSVH⟩ := run_hyps_frame P hV hp hI hP hSt hTm hSv hf hxo hmin hok hgood hc hρ ho
  have hxm : f xo = minB f :=
    le_antisymm (le_csInf ⟨f xo, Set.mem_image_of_mem f hxo⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hmin x hx))
      (LossB.minB_le hf hxo)
  have hΛ : (0 : ℝ) ≤ 5 / 2 * √(2 / (P.n : ℝ)) := by positivity
  have hlip := frameLoss_lip hf hok
  have hlow : ∀ z, f xo ≤ frameLoss f fr z := frameLoss_ge hf hxm
  have hφ : Measurable (frameLoss f fr) := (continuous_of_lip hlip).measurable
  have hb : Measurable (octBill (frameLoss f fr) (f xo)) := ENNReal.measurable_ofReal.comp (hφ.sub_const _)
  have hG : 0 < P.G := hp.G_pos
  have hS := hSt _ _ _ (runKout_spec P hV hp hP hf hxm hok hgood ho hRF.u_le hRF.o_le).1
  have hlo : 0 ≤ P.A.lo := hV.count.lo_nonneg
  have hC1 : 0 ≤ P.A.C1 := hV.count.C1_nonneg
  have hE : 0 < P.A.Emax := hV.count.Emax_pos
  have hC0 : 0 < P.C0 := by linarith [hp.C0_ge]
  have hcT : 0 ≤ runCT P := by unfold runCT; have := hp.h_pos; positivity
  have hcG : 0 ≤ runCG P := by unfold runCG; positivity
  have hcB : 0 ≤ runCB P := by unfold runCB; positivity
  -- the tilt's bill in the frame's currency
  have hT : ∀ N ∈ noiseN3, ∀ v : Run.Fam (Euc P.n), OnFam v →
      Tm.ecostN N (frameLoss f fr) (octBill (frameLoss f fr) (f xo)) (o, v) ≤ ENNReal.ofReal (runCT P) := by
    intro N' hN' v hv
    have hbp : Measurable fun x => ENNReal.ofReal (P.origin.G * (frameLoss f fr x - f xo)) :=
      ENNReal.measurable_ofReal.comp ((hφ.sub_const _).const_mul _)
    have h := (hTm (frameLoss f fr) _ (f xo) o hφ hbp hlip hlow fun _ => le_rfl).2 N' hN' v hv
    have h' : Tm.ecostN N' (frameLoss f fr) (fun x => ENNReal.ofReal (P.G * (frameLoss f fr x - f xo))) (o, v) ≤
        ENNReal.ofReal (P.G * (2 * P.tilt.Jt * P.tilt.Nt *
          (smoothed (frameLoss f fr) (1 / 2) o - f xo))) := by
      refine h.trans (le_of_eq ?_)
      show ENNReal.ofReal (2 * P.tilt.Jt * P.tilt.Nt * (P.G * _)) = _
      ring_nf
    refine (ecostN_octBill_le_of_price Tm hG (o, v) h').trans (ENNReal.ofReal_le_ofReal ?_)
    unfold runCT
    have hMo : smoothed (frameLoss f fr) (1 / 2) o - f xo ≤ P.A.lo * (P.A.C1 * P.h) := hRF.Mo_le
    exact mul_le_mul_of_nonneg_left hMo (by positivity)
  -- the stage's bills
  have hSG : ∀ N ∈ noiseN3, ∀ y,
      freeEnergy (smoothed (frameLoss f fr) P.stage.s) P.stage.ν P.stage.γ y - f xo ≤
        2 * P.count.Emax * P.count.G →
      (stageGrad P.stage.γ St).ecostN N (frameLoss f fr) (octBill (frameLoss f fr) (f xo)) y ≤
        ENNReal.ofReal (runCG P) := by
    intro N' hN' y hy
    refine (le_of_eq (Machine.ecostN_andThen_pure (N := N') hφ hb St
      (measurable_stageGradMap P.stage.γ) y)).trans ?_
    exact stage_cost_good P hV hp hf hxm hok hS hN' hy
  have hSB : ∀ N ∈ noiseN3, ∀ y, ‖y - frameX0 P fr c‖ ≤ 2 * P.count.K * (P.count.R0 * √P.count.Emax) →
      (stageGrad P.stage.γ St).ecostN N (frameLoss f fr) (octBill (frameLoss f fr) (f xo)) y ≤
        ENNReal.ofReal (runCB P) := by
    intro N' hN' y hy
    refine (le_of_eq (Machine.ecostN_andThen_pure (N := N') hφ hb St
      (measurable_stageGradMap P.stage.γ) y)).trans ?_
    exact stage_cost_far P hV hp hS hN' (smoothed_frameX0_le P hp hP hf hok hgood hc) hy
  exact hRunBill P.count (Euc P.n) hV.peel hV.count _ Tm Sv (frameLoss f fr) _ _ _ _ (f xo) o _ _ _ (runCT P)
    (runCG P) (runCB P) cVg cVz cVb _ hφ hb hRF hSH hTH hSVH le_rfl hcT hcG hcB hVg hVz hVb hT hSG hSB hSvG
    hSvA N hN

end Run

end BcoDim.Main
