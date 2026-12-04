/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Solve.HypBill
public import BcoDim.Count.RunEvents
public import BcoDim.Solve.HypRadius
public import BcoDim.Count.Bill.Level
public import BcoDim.Count.StageKept

/-!
# The solve's bill at the input of a good stage (the solve in the run, item (e), with the levels lemma)

At the input `(o, v, -Π_{S^⊥} ĝ, ĉ)` of a stage whose estimate meets `StageOK`, the exact solution `Y` of the solve
has the kept part `x* = Y - Π_S Y` (`keptPoint_eq`) and the partner `w = ĉ/ε + ε^{-1/2} Π_S Y`, at which the partial
minimum of the peel is attained (`partialMin_eq_of_isMin_solveObj`). The levels lemma per stage
(`peel_level_le_of_sign`) then bounds the level of the query `o + λ'(x* + w)` by `levGood + λ'²/(κ_f (1 - ρ)) (Z)₊`,
`Z = ⟪θ* - x*, x*⟫`, with its hypotheses from the stage's event (the cut's noise at most `2 b_F G`,
`‖Π_S e‖ ≤ b_S G/D`), the peel's facts at a record of the run (`rec_peel`: the proximal points at `θ'` and at `0`,
the range of the partial minimum), the kept size lemma (`norm_prox_le_add`, `λ'(a_max + t₀⋆) ≤ R`), and the ratio
`2 b_F G λ'/(κ_f b₀) ≤ ρ ≤ 1/2` (`noise_ratio_le`). So the solve's bill there is at most `cVgOf + cVzOf (Z)₊`
(`ecostN_hypSv_good_le`).
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Count BcoDim.Stage

namespace BcoDim.Solve

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- At a minimiser `y` of the solve's objective, the partial minimum of the peel at the kept part `y - Π_S y` is
attained at the partner `ĉ/ε + ε^{-1/2} Π_S y`. -/
theorem partialMin_eq_of_isMin_solveObj (S : Submodule ℝ E) (M : E → ℝ) (o : E) {lam κf ε : ℝ} (hε : 0 < ε)
    {a c : E} (ha : a ∈ Sᗮ) (hc : c ∈ S) {y : E}
    (hy : ∀ z, solveObj S M o lam κf ε a c y ≤ solveObj S M o lam κf ε a c z) :
    partialMin S (peelLevel M o lam κf) ε (ε⁻¹ • c) (y - S.starProjection y) =
      peelLevel M o lam κf ((y - S.starProjection y) + (ε⁻¹ • c + (√ε)⁻¹ • S.starProjection y)) +
        ε / 2 * ‖(ε⁻¹ • c + (√ε)⁻¹ • S.starProjection y) - ε⁻¹ • c‖ ^ 2 := by
  have hj := (isMin_solveObj_iff S M o lam κf hε ha hc y).1 hy
  have hx : y - S.starProjection y ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal y
  have hwY : ε⁻¹ • c + (√ε)⁻¹ • S.starProjection y ∈ S :=
    S.add_mem (S.smul_mem _ hc) (S.smul_mem _ (S.starProjection_apply_mem y))
  have hmin : ∀ w : S, peelLevel M o lam κf ((y - S.starProjection y) + (ε⁻¹ • c + (√ε)⁻¹ • S.starProjection y)) +
      ε / 2 * ‖(ε⁻¹ • c + (√ε)⁻¹ • S.starProjection y) - ε⁻¹ • c‖ ^ 2 ≤
      peelLevel M o lam κf ((y - S.starProjection y) + w) + ε / 2 * ‖(w : E) - ε⁻¹ • c‖ ^ 2 := fun w => by
    have h := hj _ hx w w.2
    unfold jointObj at h
    linarith
  unfold partialMin
  apply le_antisymm
  · exact ciInf_le ⟨_, by rintro _ ⟨w, rfl⟩; exact hmin w⟩ (⟨_, hwY⟩ : S)
  · exact le_ciInf hmin
section Nonneg

open Run

variable {C : CountParams}

lemma levGood_nonneg (hP : C.toPeelParams.Valid) (hC : C.Valid) : 0 ≤ levGood C := by
  have hlam := lam_pos hP; have hκ := κf_pos hP; have hε := ε_pos hP
  have hρ : C.ρ ≤ 1 / 2 := hP.ρ_le
  have h1ρ : 0 < 1 - C.ρ := by linarith
  have hbF := hP.bF_pos; have hG := hP.pos_G; have hh := hP.h_pos
  have hB : 0 ≤ C.lam ^ 2 / (C.κf * (1 - C.ρ)) := div_nonneg (sq_nonneg _) (mul_pos hκ h1ρ).le
  have hQ : 0 ≤ 2 * C.bF * C.G / C.lam + (C.cmax + (2 * C.bF * C.G / C.R + C.bS * C.G / C.D)) ^ 2 / (2 * C.ε) := by
    positivity
  exact add_nonneg (mul_nonneg hC.lo_nonneg (mul_nonneg hC.C1_nonneg hh.le)) (mul_nonneg hB hQ)

lemma levAdm_nonneg (hP : C.toPeelParams.Valid) (hC : C.Valid) : 0 ≤ levAdm C := by
  have hκ := κf_pos hP; have hε := ε_pos hP; have hh := hP.h_pos
  have hQ : 0 ≤ C.amax ^ 2 / 2 + C.cmax ^ 2 / (2 * C.ε) := by positivity
  exact add_nonneg (mul_nonneg hC.lo_nonneg (mul_nonneg hC.C1_nonneg hh.le))
    (mul_nonneg (div_nonneg (sq_nonneg _) hκ.le) hQ)

lemma slopeSv_nonneg (hP : C.toPeelParams.Valid) {Gb : ℝ} (hGb : 0 ≤ Gb) : 0 ≤ slopeSv C Gb :=
  div_nonneg (mul_nonneg (mul_nonneg zero_le_two hGb) (sq_nonneg _)) (κf_pos hP).le

lemma cVgOf_nonneg {V : SolveParams} (hV : V.Valid) (hP : C.toPeelParams.Valid) (hC : C.Valid) {Gb : ℝ}
    (hGb : 0 ≤ Gb) : 0 ≤ cVgOf C V Gb :=
  solveBill_nonneg hV (mul_nonneg (mul_nonneg zero_le_two hGb) (levGood_nonneg hP hC)) (slopeSv_nonneg hP hGb)
    (Real.sqrt_nonneg _)

lemma cVbOf_nonneg {V : SolveParams} (hV : V.Valid) (hP : C.toPeelParams.Valid) (hC : C.Valid) {Gb : ℝ}
    (hGb : 0 ≤ Gb) : 0 ≤ cVbOf C V Gb :=
  solveBill_nonneg hV (mul_nonneg (mul_nonneg zero_le_two hGb) (levAdm_nonneg hP hC)) (slopeSv_nonneg hP hGb)
    (Real.sqrt_nonneg _)

lemma cVzOf_nonneg (V : SolveParams) (hP : C.toPeelParams.Valid) {Gb : ℝ} (hGb : 0 ≤ Gb) : 0 ≤ cVzOf C V Gb := by
  have hκ := κf_pos hP
  have hρ : C.ρ ≤ 1 / 2 := hP.ρ_le
  have h1ρ : 0 < 1 - C.ρ := by linarith
  exact mul_nonneg (mul_nonneg (by positivity) (mul_nonneg zero_le_two hGb))
    (div_nonneg (sq_nonneg _) (mul_pos hκ h1ρ).le)

end Nonneg

section Good

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

open Run in
/-- The solve's bill at the input of a good stage (the solve in the run, item (e), with the levels lemma per stage): at
the input `(o, v, -Π_{S^⊥} ĝ, ĉ)` of a stage whose estimate meets `StageOK`, at most `cVgOf + cVzOf (Z)₊`, with the
stage's sign term `Z = ⟪-Π_{S^⊥} ∇Φ(y) - x*, x*⟫` at the kept point `x*`. The hypotheses are the bridge's (as in
`ecostN_hypSv_le`), the parameters' (`PeelParams.Valid`, `CountParams.Valid`) and the frame's (`RunFrame` with
`M = F_{1/2}`). -/
theorem ecostN_hypSv_good_le (C : CountParams) (V : SolveParams) (hV : V.Valid) (h37 : 37 ≤ V.svA ^ 2)
    (hAB : 1 + V.svA ≤ V.svB) (hP : C.toPeelParams.Valid) (hC : C.Valid) (hamax : C.amax ≤ V.amax)
    (hρ : C.amax + √(C.amax ^ 2 + C.cmax ^ 2 / C.ε + 2 * (C.κf / C.lam ^ 2) * (C.lo * (C.C1 * C.h))) ≤ V.ρv)
    {φ Φ M : E → ℝ} {grad gradM : E → E} {fs : ℝ} {o u x0 : E} (hFr : RunFrame C Φ grad M gradM fs o u x0)
    (hM : ∀ x, M x = smoothed φ (1 / 2) x) {Λ : ℝ} (hφ : Measurable φ) (hΛ : 0 ≤ Λ)
    (hlip : ∀ x y, |φ x - φ y| ≤ Λ * ‖x - y‖) (hconv : ConvexOn ℝ Set.univ φ) (hlow : ∀ x, fs ≤ φ x)
    (h2 : ∀ r : ℕ, r ≤ 5 → (C.κf / C.lam) ^ 2 * (3 * Real.exp 1 * Λ ^ 2 + 2) *
      ((Module.finrank ℝ E : ℝ) - r + r / C.ε) ≤ (√2 * V.ν) ^ 2)
    {b : E → ℝ≥0∞} {Gb : ℝ} (hb : Measurable b) (hGb : 0 ≤ Gb) (hbill : ∀ x, b x ≤ ENNReal.ofReal (Gb * (φ x - fs)))
    {N : NoiseSeq} (hN : N ∈ noiseN3) {v : Fam E} {c y gh : E} (hv : OnFam v) (hc : c ∈ fspan v)
    (hcM : ‖c‖ ≤ C.cmax) (hok : StageOK C grad M o u (fspan v) y gh) :
    (hypSv C 5 E V hV h37 hAB).ecostN N φ b (o, v, -(fspan v)ᗮ.starProjection gh, c) ≤
      ENNReal.ofReal (cVgOf C V Gb + cVzOf C V Gb *
        max ⟪-(fspan v)ᗮ.starProjection (grad y) - keptPoint C M o (fspan v) (-(fspan v)ᗮ.starProjection gh) c,
          keptPoint C M o (fspan v) (-(fspan v)ᗮ.starProjection gh) c⟫ 0) := by
  obtain rfl : M = smoothed φ (1 / 2) := funext hM
  have hε := ε_pos hP
  have hlam := lam_pos hP
  have hκ := κf_pos hP
  have hk : 0 < C.κf / C.lam ^ 2 := by positivity
  have ha : -(fspan v)ᗮ.starProjection gh ∈ (fspan v)ᗮ :=
    Submodule.neg_mem _ (Submodule.starProjection_apply_mem _ _)
  have haM : ‖-(fspan v)ᗮ.starProjection gh‖ ≤ C.amax := by
    rw [norm_neg]; exact (Submodule.norm_starProjection_apply_le _ _).trans hok.2.2.2.2
  have hi : ((o, v, -(fspan v)ᗮ.starProjection gh, c) : HypIn 5 E) ∈ hypAdm C o := ⟨rfl, hv, ha, haM, hc, hcM⟩
  refine (ecostN_hypSv_le C V hV h37 hAB hε hlam hκ hamax hρ hφ hΛ hlip hconv hlow hFr.Mo_le h2 hb hGb hbill hN
    hi).trans (ENNReal.ofReal_le_ofReal ?_)
  have hMd : Differentiable ℝ (smoothed φ (1 / 2)) := fun x => (hFr.M_grad x).differentiableAt
  have hY := solvePt_isMin hε hk.le hFr.M_convex hMd hi
  have hd := norm_sub_le_of_isMin_solveObj (fspan v) o hε hk.le ha hc hFr.M_ge haM hcM hFr.Mo_le hY
  have hcvd := peelLevel_convex_differentiable o hk.le hFr.M_convex hMd
  have hxk := keptPoint_eq C (fspan v) (smoothed φ (1 / 2)) o hε ha hc hcvd.1 hcvd.2 hY
  have hΨx := partialMin_eq_of_isMin_solveObj (fspan v) (smoothed φ (1 / 2)) o hε ha hc hY
  generalize solvePt C (smoothed φ (1 / 2)) ((o, v, -(fspan v)ᗮ.starProjection gh, c) : HypIn 5 E) = Y
    at hY hd hxk hΨx ⊢
  -- the peel's facts at the stage's record
  have hX := peel_rec hP hFr ((0, 0, 0, y, v, c, gh, 0) : Rec E) hc ha
  have hR := rec_peel hP hFr ((0, 0, 0, y, v, c, gh, 0) : Rec E) hv hc hcM
  have hkp : keptPoint C (smoothed φ (1 / 2)) o (fspan v) (-(fspan v)ᗮ.starProjection gh) c ∈ (fspan v)ᗮ := hX.1
  have hp0 : keptPoint C (smoothed φ (1 / 2)) o (fspan v) 0 c ∈ (fspan v)ᗮ := hR.2.2.2.2.1
  have hproxX : ∀ z ∈ (fspan v)ᗮ,
      partialMin (fspan v) (peelLevel (smoothed φ (1 / 2)) o C.lam C.κf) C.ε (C.ε⁻¹ • c)
          (keptPoint C (smoothed φ (1 / 2)) o (fspan v) (-(fspan v)ᗮ.starProjection gh) c) +
        ⟪-(fspan v)ᗮ.starProjection gh -
            keptPoint C (smoothed φ (1 / 2)) o (fspan v) (-(fspan v)ᗮ.starProjection gh) c,
          z - keptPoint C (smoothed φ (1 / 2)) o (fspan v) (-(fspan v)ᗮ.starProjection gh) c⟫ ≤
        partialMin (fspan v) (peelLevel (smoothed φ (1 / 2)) o C.lam C.κf) C.ε (C.ε⁻¹ • c) z := hX.2.1
  have hprox0 : ∀ z ∈ (fspan v)ᗮ,
      partialMin (fspan v) (peelLevel (smoothed φ (1 / 2)) o C.lam C.κf) C.ε (C.ε⁻¹ • c)
          (keptPoint C (smoothed φ (1 / 2)) o (fspan v) 0 c) +
        ⟪-keptPoint C (smoothed φ (1 / 2)) o (fspan v) 0 c, z - keptPoint C (smoothed φ (1 / 2)) o (fspan v) 0 c⟫ ≤
        partialMin (fspan v) (peelLevel (smoothed φ (1 / 2)) o C.lam C.κf) C.ε (C.ε⁻¹ • c) z := hR.2.2.2.2.2.1
  have hΨ0 : partialMin (fspan v) (peelLevel (smoothed φ (1 / 2)) o C.lam C.κf) C.ε (C.ε⁻¹ • c) 0 ≤
      C.ε / 2 * ‖C.ε⁻¹ • c‖ ^ 2 := hR.2.2.2.2.2.2.2.2.2.1
  have hrange : ∀ z ∈ (fspan v)ᗮ,
      partialMin (fspan v) (peelLevel (smoothed φ (1 / 2)) o C.lam C.κf) C.ε (C.ε⁻¹ • c) 0 ≤
        partialMin (fspan v) (peelLevel (smoothed φ (1 / 2)) o C.lam C.κf) C.ε (C.ε⁻¹ • c) z + C.t0star ^ 2 / 2 :=
    fun z _ => hR.2.2.2.2.2.2.2.2.2.2 z
  -- the query at the kept point and its partner
  have hw : C.ε⁻¹ • c + (√C.ε)⁻¹ • (fspan v).starProjection Y ∈ fspan v :=
    (fspan v).add_mem ((fspan v).smul_mem _ hc) ((fspan v).smul_mem _ ((fspan v).starProjection_apply_mem Y))
  show solveBill V (2 * Gb * (smoothed φ (1 / 2) (o + C.lam • C.ε⁻¹ • c + peelA C.lam C.ε v Y) - fs))
    (2 * Gb * C.lam ^ 2 / C.κf) ‖-(fspan v)ᗮ.starProjection gh - Y‖ ≤ _
  rw [hyp_query_eq hv, ← hxk, show C.ε⁻¹ • c + keptPoint C (smoothed φ (1 / 2)) o (fspan v)
      (-(fspan v)ᗮ.starProjection gh) c + (√C.ε)⁻¹ • (fspan v).starProjection Y =
      keptPoint C (smoothed φ (1 / 2)) o (fspan v) (-(fspan v)ᗮ.starProjection gh) c +
        (C.ε⁻¹ • c + (√C.ε)⁻¹ • (fspan v).starProjection Y) by abel]
  rw [← hxk] at hΨx
  generalize C.ε⁻¹ • c + (√C.ε)⁻¹ • (fspan v).starProjection Y = w at hw hΨx ⊢
  generalize keptPoint C (smoothed φ (1 / 2)) o (fspan v) (-(fspan v)ᗮ.starProjection gh) c = x
    at hkp hproxX hΨx ⊢
  generalize partialMin (fspan v) (peelLevel (smoothed φ (1 / 2)) o C.lam C.κf) C.ε (C.ε⁻¹ • c) = Ψ
    at hproxX hprox0 hΨ0 hrange hΨx
  -- the parameters
  have hb0 : 0 < C.b0 := by
    have := hP.Cb_pos; have := hP.h_pos
    unfold PeelParams.b0; positivity
  have hR0 : 0 < C.R := by
    have := hP.D_pos
    unfold PeelParams.R; positivity
  have hcut := hok.2.1
  have hNe : 0 ≤ 2 * C.bF * C.G := by
    have h := hcut o (le_add_of_nonneg_right hb0.le) (by rw [sub_self, norm_zero]; exact hR0.le)
    simpa using h
  have hρ'0 : 0 ≤ 2 * C.bF * C.G * C.lam / (C.κf * C.b0) :=
    div_nonneg (mul_nonneg hNe hlam.le) (mul_pos hκ hb0).le
  have hρ'C : 2 * C.bF * C.G * C.lam / (C.κf * C.b0) ≤ C.ρ := noise_ratio_le hP hC
  have hρC : C.ρ ≤ 1 / 2 := hP.ρ_le
  have hρ'1 : 2 * C.bF * C.G * C.lam / (C.κf * C.b0) < 1 := by linarith
  have hρeq : 2 * C.bF * C.G / (C.lam * C.b0) =
      2 * C.bF * C.G * C.lam / (C.κf * C.b0) * (C.κf / C.lam ^ 2) := by
    have := hlam.ne'; have := hκ.ne'; have := hb0.ne'
    field_simp
  have ht : 0 ≤ C.t0star := Real.sqrt_nonneg _
  have hxn := norm_prox_le_add (fspan v) Ψ _ x _ C.t0star ht hkp hp0 hproxX hprox0 hrange
  have hxR : C.lam * ‖x‖ ≤ C.R :=
    (mul_le_mul_of_nonneg_left (hxn.trans (by linarith)) hlam.le).trans hP.kept
  have hq₀ : ∀ z, smoothed φ (1 / 2) o + ⟪gradM o, z - o⟫ ≤ smoothed φ (1 / 2) z :=
    fun z => convex_ineq hFr.M_convex hFr.M_grad o z
  have hθ : -(fspan v)ᗮ.starProjection (grad y) - (fspan v)ᗮ.starProjection (gh - grad y) =
      -(fspan v)ᗮ.starProjection gh := by
    rw [map_sub]; abel
  have hprox : ∀ z ∈ (fspan v)ᗮ, Ψ x + ⟪(-(fspan v)ᗮ.starProjection (grad y) -
      (fspan v)ᗮ.starProjection (gh - grad y)) - x, z - x⟫ ≤ Ψ z := by
    rw [hθ]; exact hproxX
  have hlev := peel_level_le_of_sign (fspan v) (smoothed φ (1 / 2)) Ψ o (gh - grad y) (gradM o) c
    (-(fspan v)ᗮ.starProjection (grad y)) x w C.lam C.κf C.ε C.b0 C.R (2 * C.bF * C.G)
    (2 * C.bF * C.G * C.lam / (C.κf * C.b0)) hFr.M_convex hlam hκ hε hb0 hR0 hρ'0 hρ'1 hcut hρeq hc hkp hw hxR
    hq₀ hprox hΨx hΨ0
  -- the bounds of the stage's event
  have hPe : ‖(fspan v).starProjection (gh - grad y)‖ ≤ C.bS * C.G / C.D := by
    rw [le_div_iff₀ hP.D_pos, mul_comm]; exact hok.1
  have hA0 : 0 ≤ 2 * C.bF * C.G / C.R := div_nonneg hNe hR0.le
  have hsq : (‖c‖ + (2 * C.bF * C.G / C.R + ‖(fspan v).starProjection (gh - grad y)‖)) ^ 2 ≤
      (C.cmax + (2 * C.bF * C.G / C.R + C.bS * C.G / C.D)) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (add_nonneg hA0 (norm_nonneg _))) (by linarith) 2
  have hsq' := div_le_div_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 2 * C.ε)
  have hZ0 := le_max_right ⟪-(fspan v)ᗮ.starProjection (grad y) - x, x⟫ 0
  have hB0 : 0 ≤ max ⟪-(fspan v)ᗮ.starProjection (grad y) - x, x⟫ 0 + 2 * C.bF * C.G / C.lam +
      (‖c‖ + (2 * C.bF * C.G / C.R + ‖(fspan v).starProjection (gh - grad y)‖)) ^ 2 / (2 * C.ε) := by
    have := div_nonneg hNe hlam.le
    have : 0 ≤ (‖c‖ + (2 * C.bF * C.G / C.R + ‖(fspan v).starProjection (gh - grad y)‖)) ^ 2 / (2 * C.ε) := by
      positivity
    linarith
  have h1ρ : 0 < 1 - C.ρ := by linarith
  have hK : 0 ≤ C.lam ^ 2 / (C.κf * (1 - C.ρ)) := by positivity
  have hK' : C.lam ^ 2 / (C.κf * (1 - 2 * C.bF * C.G * C.lam / (C.κf * C.b0))) ≤
      C.lam ^ 2 / (C.κf * (1 - C.ρ)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hκ h1ρ) (mul_le_mul_of_nonneg_left (by linarith) hκ.le)
  have hchain := (hlev.trans (mul_le_mul_of_nonneg_right hK' hB0)).trans (mul_le_mul_of_nonneg_left
    (show max ⟪-(fspan v)ᗮ.starProjection (grad y) - x, x⟫ 0 + 2 * C.bF * C.G / C.lam +
      (‖c‖ + (2 * C.bF * C.G / C.R + ‖(fspan v).starProjection (gh - grad y)‖)) ^ 2 / (2 * C.ε) ≤
      max ⟪-(fspan v)ᗮ.starProjection (grad y) - x, x⟫ 0 + (2 * C.bF * C.G / C.lam +
        (C.cmax + (2 * C.bF * C.G / C.R + C.bS * C.G / C.D)) ^ 2 / (2 * C.ε)) by linarith) hK)
  have hsplit : C.lam ^ 2 / (C.κf * (1 - C.ρ)) * (max ⟪-(fspan v)ᗮ.starProjection (grad y) - x, x⟫ 0 +
      (2 * C.bF * C.G / C.lam + (C.cmax + (2 * C.bF * C.G / C.R + C.bS * C.G / C.D)) ^ 2 / (2 * C.ε))) =
      C.lam ^ 2 / (C.κf * (1 - C.ρ)) * (2 * C.bF * C.G / C.lam +
        (C.cmax + (2 * C.bF * C.G / C.R + C.bS * C.G / C.D)) ^ 2 / (2 * C.ε)) +
      C.lam ^ 2 / (C.κf * (1 - C.ρ)) * max ⟪-(fspan v)ᗮ.starProjection (grad y) - x, x⟫ 0 := by ring
  -- the bill
  have hlevel : smoothed φ (1 / 2) (o + C.lam • (x + w)) - fs ≤
      levGood C + C.lam ^ 2 / (C.κf * (1 - C.ρ)) * max ⟪-(fspan v)ᗮ.starProjection (grad y) - x, x⟫ 0 := by
    unfold levGood
    linarith [hFr.Mo_le]
  have hcV : cVgOf C V Gb + cVzOf C V Gb * max ⟪-(fspan v)ᗮ.starProjection (grad y) - x, x⟫ 0 =
      solveBill V (2 * Gb * levGood C + 2 * Gb * (C.lam ^ 2 / (C.κf * (1 - C.ρ))) *
        max ⟪-(fspan v)ᗮ.starProjection (grad y) - x, x⟫ 0) (slopeSv C Gb) (dGood C) := by
    rw [mul_assoc (2 * Gb), solveBill_add_level]
    unfold cVgOf cVzOf
    ring
  rw [hcV]
  refine solveBill_mono hV (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hGb) (sq_nonneg _)) hκ.le) ?_ hd
  have h2G := mul_le_mul_of_nonneg_left hlevel (mul_nonneg zero_le_two hGb)
  have e1 : 2 * Gb * (levGood C + C.lam ^ 2 / (C.κf * (1 - C.ρ)) *
      max ⟪-(fspan v)ᗮ.starProjection (grad y) - x, x⟫ 0) = 2 * Gb * levGood C + 2 * Gb *
        (C.lam ^ 2 / (C.κf * (1 - C.ρ))) * max ⟪-(fspan v)ᗮ.starProjection (grad y) - x, x⟫ 0 := by ring
  linarith

end Good

end BcoDim.Solve
