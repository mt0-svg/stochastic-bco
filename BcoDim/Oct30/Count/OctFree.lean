/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.CostFree

@[expose] public section

/-!
# The price of an octave whether or not a comparator exists

The machine of Theorem 6.3 of the paper, `octM P (finParOct P) St O hτ` (OctF.lean), under hypotheses that name no
comparator: the regime (R), the loss of the octave (convex, `(5/2) C_L n^{-1/2}`-Lipschitz, at least `ψ⋆`), a start of
smoothed value at most `ψ⋆ + 1.2 G` (item (a) of Lemma 7.7 of the paper), Lemma 5.2 of the paper at `f̂`, a stage
(H5), a threshold oracle (F5) at the comparator `0` (its stop certification is then void: only its returned points
are asked to lie in `K_out`), and the directions of the oracle. The comparator of Theorem 6.2 of the paper is
replaced by the start where the bill of a play off the good event is asked, and the energy alone is carried
(RunFree.lean).

* `OctHyp0.freeHyp`: the hypotheses of the run (`FreeHyp`, start at most `1.22 G` above `f⋆`).
* The bills: a stage at a good state (`RCore0`) at most `6 G` per play, a stage whose centre is within `53 D` of the
  start at most `G (1.22 + 843 (D/R)²)` per play; the final stage at most `2.8 G T` at the end of a good run and
  `G T (2.42 + 82 (D/R)²)` from a last iterate within `52.25 D` of the start, `T = finT P`.
* the run is dead or ends good (stage `K` with `EInv`) off an event of probability at most
  `K p_st + N_tot δ_L`; at most `N_tot` oracle calls on almost every path; the expected bill is at most
  `K c_g + K c_b m + N_tot c_o + 2.8 G T + G T (2.42 + 82 (D/R)²) m`, `m = min(1, K p_st + N_tot δ_L)`.
* `octFreeN`: the same three items under every noise of the class N3, under `OctHyp0N` (the stage `StageSpecN`, the
  oracle `ThresholdOracleN`) with `stagePlaysN` plays per stage. The hypotheses that do not read the noise
  (`OctBase0`) serve both forms.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Oct30.Count

open BcoDim.Oct30

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

attribute [local instance] inhabE

/-- The hypotheses under every noise of the class N3: the stage `StageSpecN` and the oracle `ThresholdOracleN`. -/
structure OctHyp0N (P : OctParams) (φ : E → ℝ) (ψs : ℝ) (x0 w0 : E) (Kout Dir : Set E) (pst δL : ℝ)
    (St : Machine E E E) (O : Machine E E (Bool × E)) : Prop where
  regime : Regime P
  dim : Module.finrank ℝ E = P.n
  convex : ConvexOn ℝ Set.univ φ
  lip : ∀ x y, |φ x - φ y| ≤ 5 / 2 * P.CL / Real.sqrt P.n * ‖x - y‖
  lower : ∀ y, ψs ≤ φ y
  start_val : smoothed φ P.s x0 ≤ ψs + 1.2 * P.G
  smooth : SmoothPhiAt P (smoothed φ P.s) ψs
  stage : StageSpecN P pst φ ψs Kout St
  oracle : ThresholdOracleN P 2 δL φ 0 Kout Dir O
  dir : ∀ g : E, ⟪x0, g⟫ = 0 → ⟪w0, g⟫ = 0 → g ∈ Dir

/-- The hypotheses that do not read the noise. -/
structure OctBase0 (P : OctParams) (φ : E → ℝ) (ψs : ℝ) (x0 : E) : Prop where
  regime : Regime P
  dim : Module.finrank ℝ E = P.n
  convex : ConvexOn ℝ Set.univ φ
  lip : ∀ x y, |φ x - φ y| ≤ 5 / 2 * P.CL / Real.sqrt P.n * ‖x - y‖
  lower : ∀ y, ψs ≤ φ y
  start_val : smoothed φ P.s x0 ≤ ψs + 1.2 * P.G
  smooth : SmoothPhiAt P (smoothed φ P.s) ψs

section Glue

variable {P : OctParams} {φ : E → ℝ} {ψs : ℝ} {x0 w0 : E} {Kout Dir : Set E} {pst δL : ℝ}
  {St : Machine E E E} {O : Machine E E (Bool × E)}

omit [BorelSpace E] in
lemma OctHyp0N.base (H : OctHyp0N P φ ψs x0 w0 Kout Dir pst δL St O) : OctBase0 P φ ψs x0 :=
  ⟨H.regime, H.dim, H.convex, H.lip, H.lower, H.start_val, H.smooth⟩

omit [BorelSpace E] in
/-- The hypotheses of the run, from those of the octave: the start is at most `1.2 G + G/50 = 1.22 G` above `f⋆`
(item 3 of Lemma 5.2 of the paper). -/
lemma OctBase0.freeHyp (H : OctBase0 P φ ψs x0) :
    FreeHyp P (octΦ P φ) (octGrad P φ) ψs x0 := by
  have hG := H.regime.pos_G
  have hRp := H.regime.pos_R
  have hRD := H.regime.R_le_D
  have hD : 0 < P.D := hRp.trans_le hRD
  have hγ : P.γ = P.R ^ 2 / P.G := rfl
  have hγa : P.γa = P.γ / 2 := rfl
  have hK2 : (P.K : ℝ) < 8 * √2 * P.D / P.R + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨?_, H.smooth.lower, hG, hRp, hRD, ?_, ?_, ?_⟩
  · have e : 1 / (2 * P.γa) = 1 / P.γ := by rw [hγa]; ring
    rw [e]
    exact H.smooth.firstOrder
  · rw [hγa, hγ]; ring
  · have h := mul_lt_mul_of_pos_right hK2 hRp
    rw [add_mul, div_mul_cancel₀ _ hRp.ne', one_mul] at h
    linarith
  · have h1 := H.smooth.le_add x0
    have h2 := H.start_val
    linarith

lemma OctBase0.measurable_φ (H : OctBase0 P φ ψs x0) : Measurable φ :=
  (Stage.continuous_of_lip H.lip).measurable

lemma OctBase0.measurable_Φ (H : OctBase0 P φ ψs x0) : Measurable (octΦ P φ) :=
  (FirstOrder.continuous H.smooth.firstOrder).measurable

omit [BorelSpace E] in
/-- The oracle's returned points lie in `K_out` except with probability at most `δL`, under any noise of N3. -/
lemma OctHyp0N.oracle_koutN (H : OctHyp0N P φ ψs x0 w0 Kout Dir pst δL St O) :
    ∀ Nz ∈ noiseN3, ∀ g ∈ Dir, O.olawN Nz φ g {o | ¬ (o.1 = true → o.2 ∈ Kout)} ≤ ENNReal.ofReal δL := by
  intro Nz hNz g hg
  refine (measure_mono fun o ho => ?_).trans (H.oracle.good Nz hNz g hg)
  simp only [Set.mem_ofPred_eq] at ho ⊢
  exact fun h => ho h.1

variable {m : ℕ}

omit [BorelSpace E] in
/-- The stage bound under every noise of N3. -/
lemma OctHyp0N.stage_olawN (H : OctHyp0N P φ ψs x0 w0 Kout Dir pst δL St O) {Nz : NoiseSeq} (hNz : Nz ∈ noiseN3)
    {r : RunSt E m} (h : RCore0 P (octΦ P φ) ψs x0 w0 r) (hk : rk r < P.K) :
    St.olawN Nz φ (center P r) {xb | ¬ SGood P (octGrad P φ) Kout (center P r) (fspan (re r)) xb} ≤
      ENNReal.ofReal pst := by
  have hp := H.base.freeHyp
  have hdim : Module.finrank ℝ (fspan (re r)) ≤ P.K + 1 :=
    finrank_fspan_le_of_zero fun i hi => h.slots i (by omega)
  have hval : octΦ P φ (center P r) - ψs ≤ 4 * P.G := by
    have := hp.center_le (center_sub_x hp.pos_γa h.mom) (abs_wβ_le hp.pos_γa _) (hp.energy_le h.k_le h.einv)
    linarith [H.regime.pos_G]
  have hset : {xb | ¬ SGood P (octGrad P φ) Kout (center P r) (fspan (re r)) xb} =
      {xb | ¬ StageGood P 0.0085 0.001 Kout (gibbsMean (smoothed φ P.s) P.ν P.γ (center P r)) (fspan (re r)) xb} := by
    ext xb
    have e : -(P.γ⁻¹ • xb) - octGrad P φ (center P r) =
        P.γ⁻¹ • (gibbsMean (smoothed φ P.s) P.ν P.γ (center P r) - xb) := by
      simp only [octGrad, one_div, smul_sub, neg_smul, sub_neg_eq_add]
      abel
    simp only [Set.mem_ofPred_eq, SGood, StageGood, e]
  rw [hset]
  exact H.stage.good Nz hNz _ _ hdim hval

omit [BorelSpace E] in
/-- The bill of a stage on the good event under every noise of N3, with `stagePlaysN` plays. -/
lemma OctHyp0N.stage_cost_goodN (H : OctHyp0N P φ ψs x0 w0 Kout Dir pst δL St O) {Nz : NoiseSeq}
    (hNz : Nz ∈ noiseN3) {r : RunSt E m} (h : RCore0 P (octΦ P φ) ψs x0 w0 r) :
    St.ecostN Nz φ (octBill φ ψs) (center P r) ≤ (stagePlaysN P : ℝ≥0∞) * ENNReal.ofReal (6 * P.G) := by
  have hp := H.base.freeHyp
  set y := center P r
  set my := gibbsMean (smoothed φ P.s) P.ν P.γ y
  refine (H.stage.cost Nz hNz y my).trans ?_
  gcongr
  have hG := H.regime.pos_G
  have hRp := H.regime.pos_R
  have hC := H.regime.C0_ge.2
  have hγpos : 0 < P.γ := div_pos (pow_pos hRp 2) hG
  have h1 := H.smooth.mean_le y
  have h2 := H.smooth.mean_sq y
  have h3 : octΦ P φ y - ψs ≤ 2.6 * P.G :=
    hp.center_le (center_sub_x hp.pos_γa h.mom) (abs_wβ_le hp.pos_γa _) (hp.energy_le h.k_le h.einv)
  have e1 : (P.R ^ 2 / (2 * P.C0) + 4 * P.γ * (octΦ P φ y - ψs)) / P.γ =
      P.G / (2 * P.C0) + 4 * (octΦ P φ y - ψs) := by
    have : P.γ = P.R ^ 2 / P.G := rfl
    rw [this]; field_simp
  have k1 : ‖my‖ ^ 2 / P.γ ≤ P.G / (2 * P.C0) + 4 * (octΦ P φ y - ψs) := by
    rw [← e1]; exact div_le_div_of_nonneg_right h2 hγpos.le
  have k2 : P.G / (2 * P.C0) ≤ P.G / 50 := div_le_div_of_nonneg_left hG.le (by norm_num) (by linarith)
  have k3 : P.G / (3 * P.C0) ≤ P.G / 75 := div_le_div_of_nonneg_left hG.le (by norm_num) (by linarith)
  have e2 : 3 / 10 * ‖my‖ ^ 2 / P.γ = 3 / 10 * (‖my‖ ^ 2 / P.γ) := by ring
  rw [e2]
  linarith

omit [BorelSpace E] in
/-- The bill of a stage far from the comparator under every noise of N3, with `stagePlaysN` plays. -/
lemma OctHyp0N.stage_cost_farN (H : OctHyp0N P φ ψs x0 w0 Kout Dir pst δL St O) {Nz : NoiseSeq}
    (hNz : Nz ∈ noiseN3) {y : E} (hy : ‖x0 - y‖ ≤ 53 * P.D) :
    St.ecostN Nz φ (octBill φ ψs) y ≤
      (stagePlaysN P : ℝ≥0∞) * ENNReal.ofReal (P.G * (1.22 + 843 * (P.D / P.R) ^ 2)) := by
  refine (H.stage.cost Nz hNz y (x0 - y)).trans ?_
  gcongr
  have hG := H.regime.pos_G
  have hRp := H.regime.pos_R
  have hC := H.regime.C0_ge.2
  have hγpos : 0 < P.γ := div_pos (pow_pos hRp 2) hG
  have e : y + (x0 - y) = x0 := by abel
  rw [e]
  have h1 := H.start_val
  have h2 : ‖x0 - y‖ ^ 2 ≤ (53 * P.D) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have e3 : 2809 * P.G * (P.D / P.R) ^ 2 * P.γ = 2809 * P.D ^ 2 := by
    have : P.γ = P.R ^ 2 / P.G := rfl
    rw [this]; field_simp
  have k1 : ‖x0 - y‖ ^ 2 / P.γ ≤ 2809 * P.G * (P.D / P.R) ^ 2 := by
    rw [div_le_iff₀ hγpos, e3]; nlinarith [h2]
  have k3 : P.G / (3 * P.C0) ≤ P.G / 75 := div_le_div_of_nonneg_left hG.le (by norm_num) (by linarith)
  have e2 : 3 / 10 * ‖x0 - y‖ ^ 2 / P.γ = 3 / 10 * (‖x0 - y‖ ^ 2 / P.γ) := by ring
  rw [e2]
  have hr : 0 ≤ P.G * (P.D / P.R) ^ 2 := by positivity
  nlinarith

omit [BorelSpace E] in
/-- The hypotheses of the final stage, from those of the octave. -/
lemma OctBase0.finHyp (H : OctBase0 P φ ψs x0) {F : FinPar} (hF : FinOK E P F) :
    FinHyp P F φ ψs (octL P) where
  lip := H.lip
  L_pos := by
    have := H.regime.CL_pos
    have : (0 : ℝ) < P.n := by exact_mod_cast H.regime.pos_n
    unfold octL
    positivity
  convex := H.convex
  lower := H.lower
  s_pos := H.regime.pos_s
  dim := by rw [H.dim]; exact H.regime.pos_n
  η_pos := hF.η_pos
  lam_nonneg := by
    rw [hF.lam_eq]
    have := H.regime.pos_G
    positivity
  ρ_pos := by
    have := H.regime.pos_R.trans_le H.regime.R_le_D
    linarith [hF.ρ_ge]

/-- The bill of the final stage under any noise of N3 from a last iterate of free energy at most `1.3 G` above
`f⋆` (`finalM_costN` at `w = c + m(c)`, `‖m(c)‖² ≤ 5.22 R²`). -/
lemma OctBase0.final_cost_goodN (H : OctBase0 P φ ψs x0) {F : FinPar} (hF : FinOK E P F) {Nz : NoiseSeq}
    (hNz : Nz ∈ noiseN3) {c : E} (hc : octΦ P φ c - ψs ≤ 1.3 * P.G) :
    (finalM F P).ecostN Nz φ (octBill φ ψs) c ≤
      ENNReal.ofReal (5.22 * P.R ^ 2 / F.η + F.T * (2.6522 * P.G + F.η * finV E P (octL P))) := by
  have hG := H.regime.pos_G
  have hRp := H.regime.pos_R
  have hRD := H.regime.R_le_D
  have hC := H.regime.C0_ge.2
  have hη := hF.η_pos
  have hfin := H.finHyp hF
  set mc := gibbsMean (smoothed φ P.s) P.ν P.γ c
  have hγ : P.γ * P.G = P.R ^ 2 := by
    have : P.γ = P.R ^ 2 / P.G := rfl
    rw [this]; field_simp
  have hγpos : 0 < P.γ := div_pos (pow_pos hRp 2) hG
  have hm2 : ‖mc‖ ^ 2 ≤ 5.22 * P.R ^ 2 := by
    have h1 : ‖mc‖ ^ 2 ≤ P.R ^ 2 / (2 * P.C0) + 4 * P.γ * (octΦ P φ c - ψs) := H.smooth.mean_sq c
    have h2 : P.R ^ 2 / (2 * P.C0) ≤ P.R ^ 2 / 50 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have h3 : 4 * P.γ * (octΦ P φ c - ψs) ≤ 4 * P.γ * (1.3 * P.G) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    have h4 : 4 * P.γ * (1.3 * P.G) = 5.2 * P.R ^ 2 := by rw [← hγ]; ring
    have h6 : 0 ≤ P.R ^ 2 := by positivity
    linarith
  have hmR : ‖mc‖ ≤ 3 * P.R := by nlinarith [norm_nonneg mc]
  have hw : ‖(c + mc) - c‖ ≤ F.ρ := by
    rw [add_sub_cancel_left]
    linarith [hF.ρ_ge]
  refine (finalM_costN hfin hw hNz).trans (ENNReal.ofReal_le_ofReal ?_)
  have e1 : Fobj P φ F.lam c (c + mc) = smoothed φ P.s (c + mc) + F.lam / 2 * ‖mc‖ ^ 2 := by
    unfold Fobj; rw [add_sub_cancel_left]
  have e2 : ‖c - (c + mc)‖ = ‖mc‖ := by rw [sub_add_cancel_left, norm_neg]
  rw [e1, e2]
  have h1 := H.smooth.mean_le c
  have h2 : F.lam / 2 * ‖mc‖ ^ 2 ≤ 0.0261 * P.G := by
    rw [hF.lam_eq]
    have e : P.G / (100 * P.R ^ 2) / 2 * ‖mc‖ ^ 2 = P.G * ‖mc‖ ^ 2 / (200 * P.R ^ 2) := by ring
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hm2 hG.le]
  have k1 : ‖mc‖ ^ 2 / F.η ≤ 5.22 * P.R ^ 2 / F.η := div_le_div_of_nonneg_right hm2 hη.le
  have k2 : (F.T : ℝ) * (2 * (smoothed φ P.s (c + mc) + F.lam / 2 * ‖mc‖ ^ 2 - ψs) + F.η * finV E P (octL P)) ≤
      F.T * (2.6522 * P.G + F.η * finV E P (octL P)) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  linarith

/-- The bill of the final stage under any noise of N3 from a last iterate within `52.25 D` of the start
(`finalM_costN` at `w = x₀`). -/
lemma OctBase0.final_cost_farN (H : OctBase0 P φ ψs x0) {F : FinPar} (hF : FinOK E P F) {Nz : NoiseSeq}
    (hNz : Nz ∈ noiseN3) {c : E} (hc : ‖x0 - c‖ ≤ 52.25 * P.D) :
    (finalM F P).ecostN Nz φ (octBill φ ψs) c ≤
      ENNReal.ofReal (2730.0625 * P.D ^ 2 / F.η +
        F.T * (P.G * (2.4 + 27.300625 * (P.D / P.R) ^ 2) + F.η * finV E P (octL P))) := by
  have hG := H.regime.pos_G
  have hRp := H.regime.pos_R
  have hD : 0 < P.D := hRp.trans_le H.regime.R_le_D
  have hη := hF.η_pos
  have hfin := H.finHyp hF
  have hw : ‖x0 - c‖ ≤ F.ρ := hc.trans (by linarith [hF.ρ_ge])
  refine (finalM_costN hfin hw hNz).trans (ENNReal.ofReal_le_ofReal ?_)
  have h2 : ‖x0 - c‖ ^ 2 ≤ 2730.0625 * P.D ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hc 2
    nlinarith
  have e2 : ‖c - x0‖ = ‖x0 - c‖ := norm_sub_rev _ _
  rw [e2]
  have h1 := H.start_val
  have h3 : F.lam / 2 * ‖x0 - c‖ ^ 2 ≤ 13.6503125 * (P.G * (P.D / P.R) ^ 2) := by
    rw [hF.lam_eq, div_pow,
      show P.G / (100 * P.R ^ 2) / 2 * ‖x0 - c‖ ^ 2 = P.G * ‖x0 - c‖ ^ 2 / (200 * P.R ^ 2) by ring,
      show 13.6503125 * (P.G * (P.D ^ 2 / P.R ^ 2)) = P.G * (2730.0625 * P.D ^ 2) / (200 * P.R ^ 2) by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hG.le) (by positivity)
  have k1 : ‖x0 - c‖ ^ 2 / F.η ≤ 2730.0625 * P.D ^ 2 / F.η := div_le_div_of_nonneg_right h2 hη.le
  have k2 : (F.T : ℝ) * (2 * (Fobj P φ F.lam c x0 - ψs) + F.η * finV E P (octL P)) ≤
      F.T * (P.G * (2.4 + 27.300625 * (P.D / P.R) ^ 2) + F.η * finV E P (octL P)) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    unfold Fobj
    nlinarith
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A live run within the path bounds ends within `52.25 D` of the start: `3√2 K R ≤ (48 + 3√2) D`. -/
lemma dist_last_le0 {Φ : E → ℝ} {grad : E → E} {fs : ℝ} (hp : FreeHyp P Φ grad fs x0) {r : RunSt E m}
    (hk : rk r ≤ P.K) (hx : ‖rx r - x0‖ ≤ rk r * (3 * √2 * P.R)) : ‖x0 - rx r‖ ≤ 52.25 * P.D := by
  have hR := hp.pos_R
  have hD := hp.pos_D
  have hk' : (rk r : ℝ) ≤ P.K := by exact_mod_cast hk
  have h2 : ‖rx r - x0‖ ≤ 3 * √2 * (P.K * P.R) :=
    hx.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_right hk' (by positivity)) (by ring))
  have h3 : 3 * √2 * (P.K * P.R) ≤ 3 * √2 * ((8 * √2 + 1) * P.D) :=
    mul_le_mul_of_nonneg_left hp.K_le (by positivity)
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2 := sqrt_two_le
  have e : 3 * √2 * ((8 * √2 + 1) * P.D) = (48 + 3 * √2) * P.D := by
    have : 3 * √2 * ((8 * √2 + 1) * P.D) = (24 * (√2 * √2) + 3 * √2) * P.D := by ring
    rw [this, hs]; ring
  rw [norm_sub_rev]
  nlinarith

end Glue

/-! ### The theorem -/

section Main

variable {P : OctParams} {φ : E → ℝ} {ψs : ℝ} {x0 w0 : E} {Kout Dir : Set E} {pst δL : ℝ}
  {St : Machine E E E} {O : Machine E E (Bool × E)}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The bills of the final stage of the octave whether or not a comparator exists: at most `2.8 G T` at the end of a
good run and `G T (2.42 + 82 (D/R)²)` from a last iterate within `52.25 D` of the start. -/
lemma finParOct_bills0 (hR : Regime P) (hdim : Module.finrank ℝ E = P.n) :
    5.22 * P.R ^ 2 / (finParOct P).η + (finParOct P).T * (2.6522 * P.G + (finParOct P).η * finV E P (octL P)) ≤
        2.8 * P.G * finT P ∧
      2730.0625 * P.D ^ 2 / (finParOct P).η + (finParOct P).T * (P.G * (2.4 + 27.300625 * (P.D / P.R) ^ 2) +
          (finParOct P).η * finV E P (octL P)) ≤ P.G * finT P * (2.42 + 82 * (P.D / P.R) ^ 2) := by
  obtain ⟨hT1, hη, ha, hb⟩ := finParOct_key hR hdim
  have hG := hR.pos_G
  have hRp := hR.pos_R
  have hTr : (0 : ℝ) < (finT P : ℝ) := by
    have : (1 : ℝ) ≤ (finT P : ℝ) := by exact_mod_cast hT1
    linarith
  have hT' : ((finParOct P).T : ℝ) = finT P := rfl
  rw [hT']
  have k := mul_le_mul_of_nonneg_left hb hTr.le
  have hGT : 0 ≤ P.G * (finT P : ℝ) := by positivity
  constructor
  · have e : 5.22 * P.R ^ 2 / (finParOct P).η = 5.22 * (P.R ^ 2 / (finParOct P).η) := by ring
    rw [e]
    nlinarith
  · have e : 2730.0625 * P.D ^ 2 / (finParOct P).η =
        2730.0625 * (P.D / P.R) ^ 2 * (P.R ^ 2 / (finParOct P).η) := by
      field_simp
    rw [e]
    have hr : 0 ≤ (P.D / P.R) ^ 2 := sq_nonneg _
    have k1 := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ 2730.0625 * (P.D / P.R) ^ 2)
    have hGTr : 0 ≤ P.G * (finT P : ℝ) * (P.D / P.R) ^ 2 := by positivity
    nlinarith

/-- **The price of an octave whether or not a comparator exists**, under every noise of the class N3
(`OctHyp0N`: the stage `StageSpecN`, the oracle `ThresholdOracleN`, the bill of an oracle call at most `c_o` under
every `N ∈ noiseN3`): the three items of the run without comparator under each `N ∈ noiseN3`,
with `stagePlaysN` plays per stage. -/
theorem octFreeN (H : OctHyp0N P φ ψs x0 w0 Kout Dir pst δL St O) (hτ : 0 < P.τ0) {co : ℝ≥0∞}
    (hOc : ∀ Nz ∈ noiseN3, ∀ g, O.ecostN Nz φ (octBill φ ψs) g ≤ co) {Nz : NoiseSeq} (hNz : Nz ∈ noiseN3) :
    (octM P (finParOct P) St O hτ).olawN Nz φ (initRun w0 x0)
        {o | rdead o.1 = false ∧ ¬ EndFree P (octΦ P φ) ψs x0 o.1} ≤
        min 1 (P.K * ENNReal.ofReal pst + P.Ntot * ENNReal.ofReal δL) ∧
      (octM P (finParOct P) St O hτ).olawN Nz φ (initRun w0 x0) {o | P.Ntot < rcalls o.1} = 0 ∧
      (octM P (finParOct P) St O hτ).ecostN Nz φ (octBill φ ψs) (initRun w0 x0) ≤
        P.K * ((stagePlaysN P : ℝ≥0∞) * ENNReal.ofReal (6 * P.G)) +
          P.K * ((stagePlaysN P : ℝ≥0∞) * ENNReal.ofReal (P.G * (1.22 + 843 * (P.D / P.R) ^ 2))) *
            min 1 (P.K * ENNReal.ofReal pst + P.Ntot * ENNReal.ofReal δL) +
          P.Ntot * co + ENNReal.ofReal (2.8 * P.G * finT P) +
          ENNReal.ofReal (P.G * finT P * (2.42 + 82 * (P.D / P.R) ^ 2)) *
            min 1 (P.K * ENNReal.ofReal pst + P.Ntot * ENNReal.ofReal δL) := by
  have hφ := H.base.measurable_φ
  have hΦ := H.base.measurable_Φ
  have hb : Measurable (octBill φ ψs) := ENNReal.measurable_ofReal.comp (hφ.sub_const _)
  have hp := H.base.freeHyp
  have hF := finOK_finParOct H.regime H.dim
  have hB := finParOct_bills0 H.regime H.dim
  set B := {r : RunSt E (P.K + 2) | rdead r = false ∧ ¬ EndFree P (octΦ P φ) ψs x0 r} with hBdef
  have hBm : MeasurableSet B := measurableSet_endFree hΦ
  set mm := min 1 (P.K * ENNReal.ofReal pst + P.Ntot * ENNReal.ofReal δL)
  have hSt : ∀ Nz ∈ noiseN3, ∀ r : RunSt E (P.K + 2), RCore0 P (octΦ P φ) ψs x0 w0 r → rk r < P.K →
      St.olawN Nz φ (center P r) {xb | ¬ SGood P (octGrad P φ) Kout (center P r) (fspan (re r)) xb} ≤
        ENNReal.ofReal pst :=
    fun Nz' hNz' r h hk => H.stage_olawN hNz' h hk
  have hOb := fun Nz' (_ : Nz' ∈ noiseN3) g => H.oracle.olawN_bad hφ Nz' g
  have hbad : (runM P St O hτ).olawN Nz φ (initRun w0 x0) B ≤ mm :=
    runM_free_badN hp hΦ hφ St O hτ hSt H.oracle_koutN hOb H.dir hNz
  have hae := runM_pathBd_freeN hp hφ St O hτ hSt H.oracle_koutN hOb H.dir hNz
  refine ⟨?_, ?_, ?_⟩
  · -- 1. the bad event
    have e : {o : RunSt E (P.K + 2) × E | rdead o.1 = false ∧ ¬ EndFree P (octΦ P φ) ψs x0 o.1} =
        {o | o.1 ∈ B} := rfl
    rw [e, octM_marginalN hτ hφ _ _ hBm]
    exact hbad
  · -- 2. the calls
    have hC : MeasurableSet {r : RunSt E (P.K + 2) | P.Ntot < rcalls r} := measurable_rcalls measurableSet_Ioi
    have e : {o : RunSt E (P.K + 2) × E | P.Ntot < rcalls o.1} = {o | o.1 ∈ {r | P.Ntot < rcalls r}} := rfl
    rw [e, octM_marginalN hτ hφ _ _ hC]
    rw [ae_iff] at hae
    refine measure_mono_null (fun r hr => ?_) hae
    simp only [Set.mem_ofPred_eq] at hr ⊢
    exact fun hQ => absurd hQ.2.1 (not_le.mpr hr)
  · -- 3. the bill
    set cfg := ENNReal.ofReal (2.8 * P.G * finT P)
    set cfb := ENNReal.ofReal (P.G * finT P * (2.42 + 82 * (P.D / P.R) ^ 2))
    set Q := {r : RunSt E (P.K + 2) | rk r ≤ P.K ∧ rcalls r ≤ P.Ntot ∧
        (rdead r = false → ‖rx r - x0‖ ≤ rk r * (3 * √2 * P.R))} with hQdef
    have hQ : MeasurableSet Q := measurableSet_pathBd (P := P) x0
    set μ := (runM P St O hτ).olawN Nz φ (initRun w0 x0) with hμ
    have hQc : μ Qᶜ = 0 := by
      rw [ae_iff] at hae
      exact hae
    have hcb : (stagePlaysN P : ℝ≥0∞) * ENNReal.ofReal (P.G * (1.22 + 843 * (P.D / P.R) ^ 2)) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
    have hrun := runM_cost_freeN hp hφ hb St O hτ hSt H.oracle_koutN hOb H.dir
      (fun Nz' hNz' r h _ => H.stage_cost_goodN hNz' h) (fun Nz' hNz' r hd => H.stage_cost_farN hNz' hd) hOc hcb
      hNz
    have hgb : Measurable fun r : RunSt E (P.K + 2) => Bᶜ.indicator (fun _ => cfg) r +
        B.indicator (fun _ => cfb) r + Qᶜ.indicator (fun _ => (⊤ : ℝ≥0∞)) r :=
      ((measurable_const.indicator hBm.compl).add (measurable_const.indicator hBm)).add
        (measurable_const.indicator hQ.compl)
    have hpt : ∀ N' ∈ noiseN3, ∀ r : RunSt E (P.K + 2),
        (condM (carryFin P (finParOct P)) carryPure measurableSet_alive).ecostN N' φ (octBill φ ψs) r ≤
          Bᶜ.indicator (fun _ => cfg) r + B.indicator (fun _ => cfb) r + Qᶜ.indicator (fun _ => (⊤ : ℝ≥0∞)) r := by
      intro N' hN' r
      by_cases hrQ : r ∈ Q
      · refine le_trans ?_ le_self_add
        by_cases ha : r ∈ {r : RunSt E (P.K + 2) | rdead r = false}
        · have ha' : rdead r = false := ha
          rw [ecostN_condM_of_mem _ _ _ hφ hb N' ha]
          have hcf : (carryFin P (finParOct P)).ecostN N' φ (octBill φ ψs) r ≤
              (finalM (finParOct P) P).ecostN N' φ (octBill φ ψs) (rx r) := by
            rw [carryFin]
            have := Machine.ecostN_bind_le ((finalM (finParOct P) P).comap rx measurable_rx)
              (Machine.pure (X := E) (id : RunSt E (P.K + 2) × E → RunSt E (P.K + 2) × E) measurable_id)
              shiftClosed_univ hφ hb r (g := fun _ => 0) measurable_const
              (fun N'' _ x => (Machine.ecostN_pure _ _).le) (Set.mem_univ N')
            rwa [lintegral_zero, add_zero, Machine.ecostN_comap] at this
          refine hcf.trans ?_
          by_cases hg : r ∈ B
          · rw [Set.indicator_of_notMem (fun h : r ∈ Bᶜ => h hg), Set.indicator_of_mem hg, zero_add]
            refine (H.base.final_cost_farN hF hN' (dist_last_le0 hp hrQ.1 (hrQ.2.2 ha'))).trans ?_
            exact ENNReal.ofReal_le_ofReal hB.2
          · rw [Set.indicator_of_mem (show r ∈ Bᶜ from hg), Set.indicator_of_notMem hg, add_zero]
            have hend : EndFree P (octΦ P φ) ψs x0 r := by
              by_contra hn
              exact hg ⟨ha', hn⟩
            have hE := hp.energy_le le_rfl hend.2
            have hc : octΦ P φ (rx r) - ψs ≤ 1.3 * P.G := by
              simp only [en] at hE
              have : 0 ≤ ‖rx r - rxm r‖ ^ 2 / (2 * P.γa) := by have := hp.pos_γa; positivity
              linarith
            exact (H.base.final_cost_goodN hF hN' hc).trans (ENNReal.ofReal_le_ofReal hB.1)
        · rw [ecostN_condM_of_not_mem _ _ _ hφ hb N' ha, carryPure, Machine.ecostN_pure]
          exact zero_le
      · rw [Set.indicator_of_mem (show r ∈ Qᶜ from hrQ), add_top]
        exact le_top
    have hfin : ∫⁻ r, (Bᶜ.indicator (fun _ => cfg) r + B.indicator (fun _ => cfb) r +
        Qᶜ.indicator (fun _ => (⊤ : ℝ≥0∞)) r) ∂μ ≤ cfg + cfb * mm := by
      calc _ = cfg * μ Bᶜ + cfb * μ B + ⊤ * μ Qᶜ := by
            rw [lintegral_add_right _ (measurable_const.indicator hQ.compl),
              lintegral_add_left (measurable_const.indicator hBm.compl), lintegral_indicator_const hBm.compl,
              lintegral_indicator_const hBm, lintegral_indicator_const hQ.compl]
        _ = cfg * μ Bᶜ + cfb * μ B := by rw [hQc, mul_zero, add_zero]
        _ ≤ cfg * 1 + cfb * mm := by
            gcongr
            exact prob_le_one
        _ = cfg + cfb * mm := by rw [mul_one]
    rw [octM]
    calc _ ≤ (runM P St O hτ).ecostN Nz φ (octBill φ ψs) (initRun w0 x0) +
          ∫⁻ r, (Bᶜ.indicator (fun _ => cfg) r + B.indicator (fun _ => cfb) r +
            Qᶜ.indicator (fun _ => (⊤ : ℝ≥0∞)) r) ∂μ :=
          Machine.ecostN_andThen_le _ _ shiftClosed_noiseN3 hφ hb _ hgb hpt hNz
      _ ≤ (P.K * ((stagePlaysN P : ℝ≥0∞) * ENNReal.ofReal (6 * P.G)) +
            P.K * ((stagePlaysN P : ℝ≥0∞) * ENNReal.ofReal (P.G * (1.22 + 843 * (P.D / P.R) ^ 2))) * mm +
            P.Ntot * co) + (cfg + cfb * mm) := add_le_add hrun hfin
      _ = _ := by ring

end Main

end BcoDim.Oct30.Count
