/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PRun.FailInv
public import BcoDim.PRun.GoodInd
public import BcoDim.PRun.LoopLevel

/-!
# Theorem "The count" (d), (e) on the loop: the failure count

The failure potential at stage `j` (`phiF`): at a live reachable state on the good event up to `j` (`GoodUpTo`),
`(max(Y_j, 0)² + (N - j) w)/a_Y² + (Z_j + (N - j) q̄)/a_Y + (N - j)(p_st + p_ch)`: the one-sided Kolmogorov potential
of the centred solve terms, the Markov potential of the squares, and the stages' and the solves' events still to
come (`w = c̄² K³ c_s (1 + 3 c_s/K)`, `q̄ = (3/4) a_max K c_s`, `p_ch = c_s/(K δ²)`); `1` off the good event or after an
abort; `⊤` off the invariant `InvF`. After the stage's answer (`phiF1`), on the stage's good event, one `p_st` fewer.

* The stage's step (`stage_fail`): the stage's good event fails with probability at most `p_st`, and on it
  `‖a‖ ≤ a_ab` (`good_a_le`), so the stage does not abort.
* The solve's step (`solveQ_fail`): `failMom`, with the Chebyshev bound of `‖ε‖ > δ` (which contains the solve's
  abort, `‖v̂‖ ≤ v_max + ‖ε‖`).
* One stage keeps the mean of the potential from increasing (`stageM_fail`). At the end it bounds the indicator of the
  failure (`J(ξ_N) ≤ c_out` on the good event, `good_state`); at the start it is `ε_run`.

`loopFail : LoopFailSpec`, and with Theorem "The count" (a) to (c) and PATH, `runSpecPS : RunSpecPS`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.PRun

variable {Θ E X : Type} [MeasurableSpace Θ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [Inhabited X] {P : PSParams} {St : Machine X E E}
  {Sv : Machine X (Θ × (E × E)) E} {ℓ : X → ℝ} {J : E → ℝ} {gJ : E → E} {S : Set E} {ub xi0 : E}
  {vOp : E → E → E} {θ : Θ}

section Defs

/-- The failure potential's value with running sums `Y`, `Z` and `n` stages to go, without the events. -/
noncomputable def failR (P : PSParams) (Y Z : ℝ) (n : ℕ) : ℝ :=
  (max Y 0 ^ 2 + n * P.kolW) / P.aY ^ 2 + (Z + n * P.mrkQ) / P.aY

/-- The failure potential at stage `j`. -/
noncomputable def phiF (P : PSParams) (θ : Θ) (J : E → ℝ) (gJ : E → E) (S : Set E) (ub : E) (vOp : E → E → E)
    (j : ℕ) (s : PState Θ E) : ℝ≥0∞ := by
  classical
  exact if InvF P θ J gJ S ub vOp s ∧ (sdead s = false → sk s = j) then
    (if sdead s = false ∧ GoodUpTo P gJ S ub vOp (sh s) j then
      ENNReal.ofReal (failR P (sumY P gJ ub vOp (sh s) j) (sumQ P vOp (sh s) j) (P.N - j) +
        ((P.N - j : ℕ) : ℝ) * (P.pst + P.pcheb))
    else 1)
  else ⊤

/-- The failure potential after the stage's answer at stage `j`. -/
noncomputable def phiF1 (P : PSParams) (θ : Θ) (J : E → ℝ) (gJ : E → E) (S : Set E) (ub : E) (vOp : E → E → E)
    (j : ℕ) (s : PState Θ E) : ℝ≥0∞ := by
  classical
  exact if InvF P θ J gJ S ub vOp s ∧ (sdead s = false → sk s = j) then
    (if sdead s = false ∧ GoodUpTo P gJ S ub vOp (sh s) j ∧ StageGood P gJ S (cen P s) (ss s) (sa s) then
      ENNReal.ofReal (failR P (sumY P gJ ub vOp (sh s) j) (sumQ P vOp (sh s) j) (P.N - j) +
        (((P.N - (j + 1) : ℕ) : ℝ) * (P.pst + P.pcheb) + P.pcheb))
    else 1)
  else ⊤

end Defs

section Values

lemma PSParams.Valid.kolW_nonneg (hv : P.Valid) : 0 ≤ P.kolW := by
  unfold PSParams.kolW; have := hv.K_pos; have := hv.cs_nonneg; positivity

lemma PSParams.Valid.mrkQ_nonneg (hv : P.Valid) : 0 ≤ P.mrkQ := by
  unfold PSParams.mrkQ; have := hv.amax_pos; have := hv.K_pos; have := hv.cs_nonneg; positivity

lemma PSParams.Valid.pcheb_nonneg (hv : P.Valid) : 0 ≤ P.pcheb := by
  unfold PSParams.pcheb; have := hv.K_pos; have := hv.cs_nonneg; positivity

lemma failR_nonneg (hv : P.Valid) {Y Z : ℝ} (hZ : 0 ≤ Z) (n : ℕ) : 0 ≤ failR P Y Z n := by
  unfold failR; have := hv.kolW_nonneg; have := hv.mrkQ_nonneg; have := hv.aY_pos; positivity

omit [MeasurableSpace Θ] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma phiF_top {j : ℕ} {s : PState Θ E} (h : ¬ (InvF P θ J gJ S ub vOp s ∧ (sdead s = false → sk s = j))) :
    phiF P θ J gJ S ub vOp j s = ⊤ := by
  unfold phiF; exact ite_eq_right h

omit [MeasurableSpace Θ] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma phiF_good {j : ℕ} {s : PState Θ E} (hI : InvF P θ J gJ S ub vOp s) (hal : sdead s = false) (hk : sk s = j)
    (hg : GoodUpTo P gJ S ub vOp (sh s) j) :
    phiF P θ J gJ S ub vOp j s = ENNReal.ofReal (failR P (sumY P gJ ub vOp (sh s) j) (sumQ P vOp (sh s) j)
      (P.N - j) + ((P.N - j : ℕ) : ℝ) * (P.pst + P.pcheb)) := by
  unfold phiF; rw [ite_eq_left ⟨hI, fun _ => hk⟩, ite_eq_left ⟨hal, hg⟩]

omit [MeasurableSpace Θ] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma phiF_one {j : ℕ} {s : PState Θ E} (hI : InvF P θ J gJ S ub vOp s) (hk : sdead s = false → sk s = j)
    (hb : ¬ (sdead s = false ∧ GoodUpTo P gJ S ub vOp (sh s) j)) : phiF P θ J gJ S ub vOp j s = 1 := by
  unfold phiF; rw [ite_eq_left ⟨hI, hk⟩, ite_eq_right hb]

omit [MeasurableSpace Θ] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma phiF1_top {j : ℕ} {s : PState Θ E} (h : ¬ (InvF P θ J gJ S ub vOp s ∧ (sdead s = false → sk s = j))) :
    phiF1 P θ J gJ S ub vOp j s = ⊤ := by
  unfold phiF1; exact ite_eq_right h

omit [MeasurableSpace Θ] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma phiF1_good {j : ℕ} {s : PState Θ E} (hI : InvF P θ J gJ S ub vOp s) (hal : sdead s = false) (hk : sk s = j)
    (hg : GoodUpTo P gJ S ub vOp (sh s) j) (hG : StageGood P gJ S (cen P s) (ss s) (sa s)) :
    phiF1 P θ J gJ S ub vOp j s = ENNReal.ofReal (failR P (sumY P gJ ub vOp (sh s) j) (sumQ P vOp (sh s) j)
      (P.N - j) + (((P.N - (j + 1) : ℕ) : ℝ) * (P.pst + P.pcheb) + P.pcheb)) := by
  unfold phiF1; rw [ite_eq_left ⟨hI, fun _ => hk⟩, ite_eq_left ⟨hal, hg, hG⟩]

omit [MeasurableSpace Θ] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma phiF1_one {j : ℕ} {s : PState Θ E} (hI : InvF P θ J gJ S ub vOp s) (hk : sdead s = false → sk s = j)
    (hb : ¬ (sdead s = false ∧ GoodUpTo P gJ S ub vOp (sh s) j ∧ StageGood P gJ S (cen P s) (ss s) (sa s))) :
    phiF1 P θ J gJ S ub vOp j s = 1 := by
  unfold phiF1; rw [ite_eq_left ⟨hI, hk⟩, ite_eq_right hb]

omit [MeasurableSpace Θ] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma sk_stepUpd {t : PState Θ E} {v : E} (hd : sdead (stepUpd P (t, v)) = false) :
    sk (stepUpd P (t, v)) = sk t + 1 := by
  rcases le_or_gt ‖v‖ P.Cv with h | h
  · rw [stepUpd_of_le h]; rfl
  · rw [stepUpd_of_lt h] at hd
    have hd' : sdead (abortRec t (recOf (t, v))) = true := rfl
    rw [hd'] at hd; exact absurd hd (by decide)

omit [MeasurableSpace Θ] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma goodUpTo_stepUpd {t : PState Θ E} {v : E} (hd : sdead (stepUpd P (t, v)) = false)
    (hg : GoodUpTo P gJ S ub vOp (sh (stepUpd P (t, v))) (sk t + 1)) :
    ‖v‖ ≤ P.Cv ∧ GoodUpTo P gJ S ub vOp (sh t) (sk t) ∧ RecOK P gJ S vOp (sk t) (recOf (t, v)) ∧
      sumY P gJ ub vOp (sh t) (sk t) + recY P gJ ub vOp (sk t) (recOf (t, v)) < P.aY ∧
      sumQ P vOp (sh t) (sk t) + recQ P vOp (sk t) (recOf (t, v)) < P.aY := by
  rcases le_or_gt ‖v‖ P.Cv with h | h
  · rw [stepUpd_of_le h, sh_advance] at hg
    obtain ⟨hg0, hrec, hY, hQ⟩ := goodUpTo_succ.1 hg
    rw [putRec_self] at hrec
    rw [sumY_putRec] at hY
    rw [sumQ_putRec] at hQ
    exact ⟨h, goodUpTo_putRec.1 hg0, hrec, hY, hQ⟩
  · rw [stepUpd_of_lt h] at hd
    have hd' : sdead (abortRec t (recOf (t, v))) = true := rfl
    rw [hd'] at hd; exact absurd hd (by decide)

/-- The direction's constants: `‖c‖ c_s/K ≤ K c̄ c_s` and `‖c‖² c_s/K + 3 (K c̄ c_s)² ≤ w`. -/
lemma fail_dir {K cs c cb : ℝ} (hK : 0 < K) (hcs : 0 ≤ cs) (hc0 : 0 ≤ c) (hc : c ≤ cb * K ^ 2) :
    c * (cs / K) ≤ K * (cb * cs) ∧
      c ^ 2 * (cs / K) + 3 * (K * (cb * cs)) ^ 2 ≤ cb ^ 2 * K ^ 3 * cs * (1 + 3 * cs / K) := by
  have hβ : 0 ≤ cs / K := div_nonneg hcs hK.le
  constructor
  · calc c * (cs / K) ≤ cb * K ^ 2 * (cs / K) := mul_le_mul_of_nonneg_right hc hβ
      _ = K * (cb * cs) := by field_simp
  · have h2 : c ^ 2 ≤ (cb * K ^ 2) ^ 2 := pow_le_pow_left₀ hc0 hc 2
    calc c ^ 2 * (cs / K) + 3 * (K * (cb * cs)) ^ 2 ≤ (cb * K ^ 2) ^ 2 * (cs / K) + 3 * (K * (cb * cs)) ^ 2 := by
          gcongr
      _ = cb ^ 2 * K ^ 3 * cs * (1 + 3 * cs / K) := by field_simp

lemma ofReal_add3_le (a b c : ℝ) :
    ENNReal.ofReal (a + b + c) ≤ ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal c :=
  ENNReal.ofReal_add_le.trans (by gcongr; exact ENNReal.ofReal_add_le)

lemma ofReal_add4_le {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (h : a + b + c + d ≤ e) :
    ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal c + ENNReal.ofReal d ≤ ENNReal.ofReal e := by
  rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (add_nonneg ha hb) hc,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg ha hb) hc) hd]
  exact ENNReal.ofReal_le_ofReal h

end Values

section Steps

/-- The solve's step of the failure count: from the potential after the stage's answer to the potential at the next
stage. -/
lemma solveQ_fail (hv : P.Valid) (hF : PSFrame P J gJ S ub xi0) (hV : VOpHyp P S ub vOp)
    (hSv : SolveHypPS P ℓ vOp Sv θ) (hℓ : Measurable ℓ) {j : ℕ} (hj : j < P.N) {N' : NoiseSeq}
    (hN' : N' ∈ noiseN3) (t : PState Θ E) :
    (solveQ P Sv).ecostN N' ℓ (fun _ => 0) t +
        ∫⁻ s', phiF P θ J gJ S ub vOp (j + 1) s' ∂((solveQ P Sv).olawN N' ℓ t) ≤
      phiF1 P θ J gJ S ub vOp j t := by
  classical
  have hb : Measurable (fun _ : X => (0 : ℝ≥0∞)) := measurable_const
  by_cases hc : InvF P θ J gJ S ub vOp t ∧ (sdead t = false → sk t = j)
  swap
  · rw [phiF1_top hc]; exact le_top
  obtain ⟨hI, hkj⟩ := hc
  by_cases htd : sdead t = true
  · refine (solveQ_pot_dead P Sv hℓ hb _ N' htd).trans (le_of_eq ?_)
    have hn : ¬ sdead t = false := by rw [htd]; decide
    rw [phiF_one hI (fun h => absurd h hn) (fun h => hn h.1),
      phiF1_one hI (fun h => absurd h hn) (fun h => hn h.1)]
  have hal : sdead t = false := by simpa using htd
  have hk := hkj hal
  subst hk
  have hkN : sk t < P.N := hj
  refine (solveQ_pot_live P Sv hℓ hb _ N' hal).trans ?_
  rw [ecostN_zero_bill', zero_add]
  have hθ : solveIn t = (θ, (sa t, ss t)) := by rw [← hI.b.θ_eq]; rfl
  rw [hθ]
  set μ := Sv.olawN N' ℓ (θ, (sa t, ss t))
  have hI' : ∀ v, InvF P θ J gJ S ub vOp (stepUpd P (t, v)) := fun v => invF_stepUpd hv hF hV hI hal hkN v
  have hk' : ∀ v, sdead (stepUpd P (t, v)) = false → sk (stepUpd P (t, v)) = sk t + 1 := fun _ hd => sk_stepUpd hd
  have hone : ∀ v, (¬ GoodUpTo P gJ S ub vOp (sh t) (sk t) ∨ ¬ RecOK P gJ S vOp (sk t) (recOf (t, v))) →
      phiF P θ J gJ S ub vOp (sk t + 1) (stepUpd P (t, v)) = 1 := by
    intro v hbad
    refine phiF_one (hI' v) (hk' v) ?_
    rintro ⟨hd, hg⟩
    obtain ⟨-, hg0, hrec, -, -⟩ := goodUpTo_stepUpd hd hg
    rcases hbad with h | h
    · exact h hg0
    · exact h hrec
  by_cases hGd : GoodUpTo P gJ S ub vOp (sh t) (sk t) ∧ StageGood P gJ S (cen P t) (ss t) (sa t)
  swap
  · rw [phiF1_one hI (fun _ => rfl) (fun h => hGd ⟨h.2.1, h.2.2⟩)]
    calc ∫⁻ v, phiF P θ J gJ S ub vOp (sk t + 1) (stepUpd P (t, v)) ∂μ ≤ ∫⁻ _, 1 ∂μ := by
          refine lintegral_mono fun v => le_of_eq (hone v ?_)
          by_contra hn
          push Not at hn
          exact hGd ⟨hn.1, hn.2.1⟩
      _ = 1 := by rw [lintegral_const, measure_univ, mul_one]
  obtain ⟨hg, hG⟩ := hGd
  have ha := hI.a_le hal
  rw [phiF1_good hI hal rfl hg hG]
  obtain ⟨hL2, hmean, hsq⟩ := hSv N' hN' (sa t) (ss t) ha hI.b.s_le
  have hsize := hV.size (sa t) (ss t) ha hI.b.s_le
  have hcv := cvec_le hv hF hI.b hkN ha hG
  obtain ⟨hcβ, hw⟩ := fail_dir hv.K_pos hv.cs_nonneg (norm_nonneg _) hcv
  have hq : 0 ≤ 3 * P.wA (sk t + 1) / 4 := by have := hv.wA_pos (sk t + 1); positivity
  have hZ : 0 ≤ sumQ P vOp (sh t) (sk t) := sumQ_nonneg hv _ _
  have hn : P.N - sk t = (P.N - (sk t + 1)) + 1 := by omega
  have hkol := hv.kolW_nonneg
  have hmrk := hv.mrkQ_nonneg
  have hpch := hv.pcheb_nonneg
  have hpst := hv.pst_nonneg
  have haY := hv.aY_pos
  have hr : 0 ≤ ((P.N - (sk t + 1) : ℕ) : ℝ) * P.kolW / P.aY ^ 2 +
      (sumQ P vOp (sh t) (sk t) + ((P.N - (sk t + 1) : ℕ) : ℝ) * P.mrkQ) / P.aY +
      ((P.N - (sk t + 1) : ℕ) : ℝ) * (P.pst + P.pcheb) := by positivity
  have h := failMom E μ (vOp (sa t) (ss t)) (cvec P gJ ub t) (P.cs / P.K) P.dv (sumY P gJ ub vOp (sh t) (sk t))
    (P.K * (P.cbar * P.cs)) P.kolW (3 * P.wA (sk t + 1) / 4) P.aY P.aY
    (ENNReal.ofReal (((P.N - (sk t + 1) : ℕ) : ℝ) * P.kolW / P.aY ^ 2 +
      (sumQ P vOp (sh t) (sk t) + ((P.N - (sk t + 1) : ℕ) : ℝ) * P.mrkQ) / P.aY +
      ((P.N - (sk t + 1) : ℕ) : ℝ) * (P.pst + P.pcheb)))
    (fun v => phiF P θ J gJ S ub vOp (sk t + 1) (stepUpd P (t, v))) hL2 hmean hsq hv.dv_pos haY haY hcβ hw hq ?_
  · -- the bound of `failMom` is the potential after the stage's answer
    have := hv.cs_nonneg; have := hv.K_pos; have := hv.wA_pos (sk t + 1)
    refine h.trans (ofReal_add4_le hr (by positivity) (by positivity) (by positivity) ?_)
    have hqβ : 3 * P.wA (sk t + 1) / 4 * (P.cs / P.K) ≤ P.mrkQ := by
      have hA := hv.wA_le hkN
      have hK := hv.K_pos
      unfold PSParams.mrkQ
      have hcs := hv.cs_nonneg
      calc 3 * P.wA (sk t + 1) / 4 * (P.cs / P.K) ≤ 3 * (P.amax * P.K ^ 2) / 4 * (P.cs / P.K) := by gcongr
        _ = 3 / 4 * P.amax * P.K * P.cs := by field_simp
    have e1 : P.cs / P.K / P.dv ^ 2 = P.pcheb := by unfold PSParams.pcheb; rw [div_div]
    have e2 := div_le_div_of_nonneg_right hqβ haY.le
    unfold failR
    rw [hn]
    push_cast
    rw [e1]
    have e3 : (max (sumY P gJ ub vOp (sh t) (sk t)) 0 ^ 2 + (((P.N - (sk t + 1) : ℕ) : ℝ) + 1) * P.kolW) / P.aY ^ 2 =
        ((P.N - (sk t + 1) : ℕ) : ℝ) * P.kolW / P.aY ^ 2 +
          (max (sumY P gJ ub vOp (sh t) (sk t)) 0 ^ 2 + P.kolW) / P.aY ^ 2 := by ring
    have e4 : (sumQ P vOp (sh t) (sk t) + (((P.N - (sk t + 1) : ℕ) : ℝ) + 1) * P.mrkQ) / P.aY =
        (sumQ P vOp (sh t) (sk t) + ((P.N - (sk t + 1) : ℕ) : ℝ) * P.mrkQ) / P.aY + P.mrkQ / P.aY := by ring
    rw [e3, e4]
    linarith
  · -- the potential after the step, answer by answer
    intro v
    set Y := sumY P gJ ub vOp (sh t) (sk t)
    set Z := sumQ P vOp (sh t) (sk t)
    set n : ℕ := P.N - (sk t + 1)
    by_cases hε : P.dv < ‖v - vOp (sa t) (ss t)‖
    · rw [ite_eq_left hε, hone v (Or.inr fun hrec => not_le.2 hε hrec.2)]
      calc (1 : ℝ≥0∞) ≤ ENNReal.ofReal (n * P.kolW / P.aY ^ 2 + (Z + n * P.mrkQ) / P.aY + n * (P.pst + P.pcheb)) + 1 :=
            le_add_self
        _ ≤ _ := le_self_add.trans le_self_add
    rw [ite_eq_right hε, add_zero]
    have hε' : ‖v - vOp (sa t) (ss t)‖ ≤ P.dv := not_lt.1 hε
    have hvC : ‖v‖ ≤ P.Cv := by
      have h1 : ‖v‖ ≤ ‖vOp (sa t) (ss t)‖ + ‖v - vOp (sa t) (ss t)‖ := by
        calc ‖v‖ = ‖vOp (sa t) (ss t) + (v - vOp (sa t) (ss t))‖ := by rw [add_sub_cancel]
          _ ≤ _ := norm_add_le _ _
      unfold PSParams.dv at hε'
      linarith
    have hd : sdead (stepUpd P (t, v)) = false := by rw [stepUpd_of_le hvC]; rfl
    have eY : recY P gJ ub vOp (sk t) (recOf (t, v)) =
        ⟪v - vOp (sa t) (ss t), cvec P gJ ub t⟫ - P.K * (P.cbar * P.cs) := rfl
    have eQ : recQ P vOp (sk t) (recOf (t, v)) = 3 * P.wA (sk t + 1) / 4 * ‖v - vOp (sa t) (ss t)‖ ^ 2 := rfl
    have eY' : Y + (⟪v - vOp (sa t) (ss t), cvec P gJ ub t⟫ - P.K * (P.cbar * P.cs)) =
        Y + ⟪v - vOp (sa t) (ss t), cvec P gJ ub t⟫ - P.K * (P.cbar * P.cs) := by ring
    refine le_trans ?_ (ofReal_add3_le _ _ _)
    have hsh : sh (stepUpd P (t, v)) = putRec t (recOf (t, v)) := by rw [stepUpd_of_le hvC]; rfl
    by_cases hgood : GoodUpTo P gJ S ub vOp (sh (stepUpd P (t, v))) (sk t + 1)
    · rw [phiF_good (hI' v) hd (hk' v hd) hgood, hsh, sumY_putRec, sumQ_putRec, eY, eQ, eY']
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      unfold failR
      ring
    · rw [phiF_one (hI' v) (hk' v) (fun h => hgood h.2)]
      refine ENNReal.one_le_ofReal.2 ?_
      have hrec : RecOK P gJ S vOp (sk t) (recOf (t, v)) := ⟨hG, hε'⟩
      rw [hsh] at hgood
      have hsum : ¬ (Y + recY P gJ ub vOp (sk t) (recOf (t, v)) < P.aY ∧
          Z + recQ P vOp (sk t) (recOf (t, v)) < P.aY) := by
        rintro ⟨h1, h2⟩
        refine hgood (goodUpTo_succ.2 ⟨goodUpTo_putRec.2 hg, ?_, ?_, ?_⟩)
        · rw [putRec_self]; exact hrec
        · rw [sumY_putRec]; exact h1
        · rw [sumQ_putRec]; exact h2
      rw [eY, eQ, eY'] at hsum
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h0 : 0 ≤ n * P.kolW / P.aY ^ 2 + n * (P.pst + P.pcheb) := by positivity
      have hM : 0 ≤ max (Y + ⟪v - vOp (sa t) (ss t), cvec P gJ ub t⟫ - P.K * (P.cbar * P.cs)) 0 ^ 2 / P.aY ^ 2 := by
        positivity
      have hQ' : 0 ≤ (Z + n * P.mrkQ) / P.aY + 3 * P.wA (sk t + 1) / 4 * ‖v - vOp (sa t) (ss t)‖ ^ 2 / P.aY := by
        positivity
      rcases not_and_or.1 hsum with h1 | h1
      · -- the centred sum reaches `a_Y`
        have h2 : P.aY ≤ max (Y + ⟪v - vOp (sa t) (ss t), cvec P gJ ub t⟫ - P.K * (P.cbar * P.cs)) 0 :=
          (not_lt.1 h1).trans (le_max_left _ _)
        have h3 : 1 ≤ max (Y + ⟪v - vOp (sa t) (ss t), cvec P gJ ub t⟫ - P.K * (P.cbar * P.cs)) 0 ^ 2 / P.aY ^ 2 := by
          rw [le_div_iff₀ (by positivity), one_mul]
          exact pow_le_pow_left₀ haY.le h2 2
        linarith
      · -- the sum of the squares reaches `a_Y`
        have h2 : 1 ≤ (Z + n * P.mrkQ) / P.aY + 3 * P.wA (sk t + 1) / 4 * ‖v - vOp (sa t) (ss t)‖ ^ 2 / P.aY := by
          rw [← add_div, le_div_iff₀ haY, one_mul]
          have := mul_nonneg hn0 hmrk
          linarith [not_lt.1 h1]
        linarith
omit [MeasurableSpace Θ] [FiniteDimensional ℝ E] [BorelSpace E] [Inhabited X] in
omit [Inhabited X] in
/-- The stage's step of the failure count: the stage's good event fails with probability at most `p_st`. -/
lemma stage_fail (hGI : GoodIndSpec) (hv : P.Valid) (hF : PSFrame P J gJ S ub xi0) (hSt : StageHypPS P ℓ J gJ S St)
    {N' : NoiseSeq} (hN' : N' ∈ noiseN3) {s : PState Θ E} (hI : InvF P θ J gJ S ub vOp s) (hal : sdead s = false)
    (hkN : sk s < P.N) :
    ∫⁻ a, phiF1 P θ J gJ S ub vOp (sk s) (setA P (s, a)) ∂(St.olawN N' ℓ (cen P s)) ≤
      phiF P θ J gJ S ub vOp (sk s) s := by
  classical
  have hI' : ∀ a, InvF P θ J gJ S ub vOp (setA P (s, a)) := fun a => invF_setA hI a
  have hk' : ∀ a, sdead (setA P (s, a)) = false → sk (setA P (s, a)) = sk s := fun a _ => sk_setA s a
  by_cases hg : GoodUpTo P gJ S ub vOp (sh s) (sk s)
  swap
  · rw [phiF_one hI (fun _ => rfl) (fun h => hg h.2)]
    calc ∫⁻ a, phiF1 P θ J gJ S ub vOp (sk s) (setA P (s, a)) ∂(St.olawN N' ℓ (cen P s))
        ≤ ∫⁻ _, 1 ∂(St.olawN N' ℓ (cen P s)) := by
          refine lintegral_mono fun a => le_of_eq (phiF1_one (hI' a) (hk' a) ?_)
          rintro ⟨hd, hg', -⟩
          rcases le_or_gt ‖a‖ P.aAb with h | h
          · rw [setA_of_le h] at hg'; exact hg hg'
          · rw [setA_of_lt h] at hd
            have hd' : sdead (abortRec s (sξ s, ss s, a, 0)) = true := rfl
            rw [hd'] at hd; exact absurd hd (by decide)
      _ = 1 := by rw [lintegral_const, measure_univ, mul_one]
  rw [phiF_good hI hal rfl hg]
  set A : Set E := {a | ¬ StageGood P gJ S (cen P s) (ss s) a} with hA
  set B : ℝ := failR P (sumY P gJ ub vOp (sh s) (sk s)) (sumQ P vOp (sh s) (sk s)) (P.N - sk s) +
    (((P.N - (sk s + 1) : ℕ) : ℝ) * (P.pst + P.pcheb) + P.pcheb) with hB
  have hpt : ∀ a, phiF1 P θ J gJ S ub vOp (sk s) (setA P (s, a)) ≤ ENNReal.ofReal B + A.indicator 1 a := by
    intro a
    by_cases hG : StageGood P gJ S (cen P s) (ss s) a
    · have ha : ‖a‖ ≤ P.aAb := good_a_le hGI hv hF hI hal hg hG
      rw [setA_of_le ha]
      have e := phiF1_good (P := P) (θ := θ) (J := J) (gJ := gJ) (S := S) (ub := ub) (vOp := vOp)
        (s := ((sξ s, ss s, a, sk s, sdead s, sh s, sθ s) : PState Θ E)) (j := sk s)
        (by have := hI' a; rwa [setA_of_le ha] at this) hal rfl hg hG
      rw [e]
      exact le_self_add
    · have h1 : phiF1 P θ J gJ S ub vOp (sk s) (setA P (s, a)) ≤ 1 := by
        refine le_of_eq (phiF1_one (hI' a) (hk' a) ?_)
        rintro ⟨hd, -, hG'⟩
        rcases le_or_gt ‖a‖ P.aAb with h | h
        · rw [setA_of_le h] at hG'; exact hG hG'
        · rw [setA_of_lt h] at hd
          have hd' : sdead (abortRec s (sξ s, ss s, a, 0)) = true := rfl
          rw [hd'] at hd; exact absurd hd (by decide)
      rw [Set.indicator_of_mem (show a ∈ A from hG), Pi.one_apply]
      exact h1.trans le_add_self
  have hpst := hSt N' hN' (cen P s) (ss s) (invB_J_cen hv hF hI.b) hI.b.s_le
  have hZ : 0 ≤ sumQ P vOp (sh s) (sk s) := sumQ_nonneg hv _ _
  have hB0 : 0 ≤ B := by
    have := failR_nonneg hv (Y := sumY P gJ ub vOp (sh s) (sk s)) hZ (P.N - sk s)
    have := hv.pst_nonneg; have := hv.pcheb_nonneg
    positivity
  calc ∫⁻ a, phiF1 P θ J gJ S ub vOp (sk s) (setA P (s, a)) ∂(St.olawN N' ℓ (cen P s))
      ≤ ∫⁻ a, (ENNReal.ofReal B + A.indicator 1 a) ∂(St.olawN N' ℓ (cen P s)) := lintegral_mono hpt
    _ = ENNReal.ofReal B + ∫⁻ a, A.indicator 1 a ∂(St.olawN N' ℓ (cen P s)) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal B + ENNReal.ofReal P.pst := by
        gcongr
        exact (lintegral_indicator_one_le'' _ A).trans hpst
    _ = _ := by
        rw [← ENNReal.ofReal_add hB0 hv.pst_nonneg]
        congr 1
        have hn : P.N - sk s = (P.N - (sk s + 1)) + 1 := by omega
        rw [hB, hn]
        push_cast
        ring

/-- One stage of the failure count: the mean of the potential does not increase. -/
theorem stageM_fail (hGI : GoodIndSpec) (hv : P.Valid) (hF : PSFrame P J gJ S ub xi0) (hV : VOpHyp P S ub vOp)
    (hSt : StageHypPS P ℓ J gJ S St) (hSv : SolveHypPS P ℓ vOp Sv θ) (hℓ : Measurable ℓ) {j : ℕ} (hj : j < P.N)
    {N' : NoiseSeq} (hN' : N' ∈ noiseN3) (s : PState Θ E) :
    (stageM P St Sv).ecostN N' ℓ (fun _ => 0) s +
        ∫⁻ s', phiF P θ J gJ S ub vOp (j + 1) s' ∂((stageM P St Sv).olawN N' ℓ s) ≤
      phiF P θ J gJ S ub vOp j s := by
  classical
  have hb : Measurable (fun _ : X => (0 : ℝ≥0∞)) := measurable_const
  by_cases hc : InvF P θ J gJ S ub vOp s ∧ (sdead s = false → sk s = j)
  swap
  · rw [phiF_top hc]; exact le_top
  obtain ⟨hI, hkj⟩ := hc
  by_cases hd : sdead s = true
  · refine (stageM_pot_skip P St Sv hℓ hb _ N' (Or.inl hd)).trans (le_of_eq ?_)
    have hn : ¬ sdead s = false := by rw [hd]; decide
    rw [phiF_one hI (fun h => absurd h hn) (fun h => hn h.1), phiF_one hI (fun h => absurd h hn) (fun h => hn h.1)]
  have hal : sdead s = false := by simpa using hd
  have hk := hkj hal
  subst hk
  have hlive : ¬ (sdead s = true ∨ P.N ≤ sk s) := by
    rintro (h | h)
    · exact hd h
    · omega
  rw [stageM_pot_live P St Sv hℓ hb _ N' hlive]
  refine (liveM_pot_le P St Sv hℓ hb (Ψ₁ := phiF1 P θ J gJ S ub vOp (sk s))
    (fun N'' hN'' t => solveQ_fail hv hF hV hSv hℓ hj hN'' t) hN' s).trans ?_
  rw [ecostN_zero_bill', zero_add]
  exact stage_fail hGI hv hF hSt hN' hI hal hj

end Steps

section Final

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The frame's `J` is continuous (between its two first-order bounds at each point). -/
lemma PSFrame.continuous (hF : PSFrame P J gJ S ub xi0) : Continuous J := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h1 : Continuous fun x' => J x + ⟪gJ x, x' - x⟫ := by fun_prop
  have h2 : Continuous fun x' => J x + ⟪gJ x, x' - x⟫ + 1 / 2 * ‖x' - x‖ ^ 2 := by fun_prop
  have t1 : Tendsto (fun x' => J x + ⟪gJ x, x' - x⟫) (𝓝 x) (𝓝 (J x)) := by
    convert h1.tendsto x using 2; simp
  have t2 : Tendsto (fun x' => J x + ⟪gJ x, x' - x⟫ + 1 / 2 * ‖x' - x‖ ^ 2) (𝓝 x) (𝓝 (J x)) := by
    convert h2.tendsto x using 2; simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le t1 t2 (fun x' => hF.lower x x') (fun x' => hF.upper x x')
omit [MeasurableSpace Θ] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in

/-- At the end the potential bounds the indicator of the failure. -/
lemma fail_ind_le (hGI : GoodIndSpec) (hv : P.Valid) (hF : PSFrame P J gJ S ub xi0) (s : PState Θ E) :
    (outS ⁻¹' {o : E × Bool | o.2 = true ∨ P.cout < J o.1}).indicator 1 s ≤ phiF P θ J gJ S ub vOp P.N s := by
  classical
  by_cases hc : InvF P θ J gJ S ub vOp s ∧ (sdead s = false → sk s = P.N)
  swap
  · rw [phiF_top hc]; exact le_top
  obtain ⟨hI, hk⟩ := hc
  by_cases hgd : sdead s = false ∧ GoodUpTo P gJ S ub vOp (sh s) P.N
  · obtain ⟨hal, hg⟩ := hgd
    have hkN := hk hal
    have hJ := (good_state hGI hv hF hI hal (hkN ▸ hg)).2.2 hkN
    have hnot : s ∉ outS ⁻¹' {o : E × Bool | o.2 = true ∨ P.cout < J o.1} := by
      rintro (h | h)
      · change sdead s = true at h; rw [hal] at h; exact absurd h (by decide)
      · change P.cout < J (sξ s) at h; linarith
    rw [Set.indicator_of_notMem hnot]
    exact zero_le
  · rw [phiF_one hI hk hgd]
    by_cases hm : s ∈ outS ⁻¹' {o : E × Bool | o.2 = true ∨ P.cout < J o.1}
    · rw [Set.indicator_of_mem hm, Pi.one_apply]
    · rw [Set.indicator_of_notMem hm]; exact zero_le
omit [MeasurableSpace Θ] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in

/-- At the start the potential is `ε_run`. -/
lemma phiF_initS (hv : P.Valid) (hF : PSFrame P J gJ S ub xi0) :
    phiF P θ J gJ S ub vOp 0 (initS (θ, xi0)) = ENNReal.ofReal P.epsRun := by
  have hg : GoodUpTo P gJ S ub vOp (sh (initS (θ, xi0))) 0 := fun i hi => absurd hi (Nat.not_lt_zero i)
  rw [phiF_good (j := 0) (invF_initS hv hF θ) rfl rfl hg]
  congr 1
  simp only [failR, sumY, sumQ, Finset.range_zero, Finset.sum_empty, Nat.sub_zero, max_self]
  unfold PSParams.epsRun
  ring

/-- Theorem "The count" (d), (e) on the loop. -/
theorem loopFail : LoopFailSpec := by
  intro P X Θ E _ _ _ _ _ _ _ _ hv St Sv θ ℓ J gJ S ub xi0 vOp hℓ hF hV hSt hSv N hN
  have hb : Measurable (fun _ : X => (0 : ℝ≥0∞)) := measurable_const
  have hpot := loopM_pot_le P St Sv hℓ hb (Ψ := phiF P θ J gJ S ub vOp)
    (fun j hj N' hN' s => stageM_fail goodInd hv hF hV hSt hSv hℓ hj hN' s) hN (θ, xi0)
  rw [ecostN_zero_bill', zero_add, phiF_initS hv hF] at hpot
  have hJ : Measurable J := hF.continuous.measurable
  have hA : MeasurableSet {o : E × Bool | o.2 = true ∨ P.cout < J o.1} :=
    (measurable_snd (measurableSet_singleton true)).union (measurableSet_lt measurable_const (hJ.comp measurable_fst))
  rw [olawN_loopM P St Sv hℓ N (θ, xi0), Measure.map_apply measurable_outS hA,
    ← lintegral_indicator_one (measurable_outS hA)]
  exact (lintegral_mono fun s => fail_ind_le goodInd hv hF s).trans hpot

/-- The count of the perspective run: Theorem "The count" (a) to (e) on the loop, and PATH (b) at its end. -/
theorem runSpecPS : RunSpecPS := ⟨loopFail, loopLevel, loopBill, loopPath⟩

end Final

end BcoDim.PRun
