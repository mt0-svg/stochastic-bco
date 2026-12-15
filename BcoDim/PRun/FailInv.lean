/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PRun.LoopStep
public import BcoDim.PRun.Spec.GoodInd

/-!
# Theorem "The count" (d), (e): the good event along the records

Each stage that ends without abort writes its record `(ξ_i, s_i, a_i, v̂_i)` at slot `i` (`advance`). From a record:
the solve's error `ε_i = v̂_i - vOp(a_i, s_i)` (`rerr`), the direction `c_i = (A_{i+1}/2) ∇J(y_i) - k (ū - s_i)` at
the slot's centre `y_i` (`rdir`), the centred solve term `⟪ε_i, c_i⟫ - K c̄ c_s` (`recY`) and the square term
`(3 A_{i+1}/4) ‖ε_i‖²` (`recQ`), with their running sums `Y_t` and `Z_t` (`sumY`, `sumQ`). The good event up to `t`
(`GoodUpTo`): every record before `t` is good (the stage's good event at its centre, `‖ε_i‖ ≤ δ`) and both running
sums stay below `a_Y` at every slot.

On it the potential telescopes (`TeleB`: `Ψ̂_t ≤ Ψ̂_0 + Σ_{i<t} (D_i + k J_ū + q_i ‖ε_i‖² - (A_{i+1}/8) ‖v_i‖²)
+ Y_t + t K c̄ c_s` with `v_i = vOp(a_i, s_i)`) and the iterate moves by at most half the answers (`PathB`). The
invariant `InvF` holds at every state the loop reaches (`invF_initS`, `invF_setA`, `invF_stepUpd`). With
`GoodIndSpec`, on the good event: `J(ξ_t) ≤ J_good` and `J(ξ_N) ≤ c_out` (`good_state`), `‖∇J(y_t)‖ ≤ a_ab - 1`
(`good_grad`), so the stage's good event keeps `‖a_t‖ ≤ a_ab` (`good_a_le`).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace BcoDim.PRun

variable {Θ E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Defs

/-- The solve's error in a record: `ε = v̂ - vOp(a, s)`. -/
def rerr (vOp : E → E → E) (r : PRec E) : E := rv r - vOp (ra r) (rs r)

/-- The direction of the record at slot `i`: `c = (A_{i+1}/2) ∇J(y) - k (ū - s)` at the slot's centre `y`. -/
noncomputable def rdir (P : PSParams) (gJ : E → E) (ub : E) (i : ℕ) (r : PRec E) : E :=
  (P.wA (i + 1) / 2) • gJ (yAt P i (rξ r) (rs r)) - P.kk • (ub - rs r)

/-- The centred solve term of the record at slot `i`: `⟪ε, c⟫ - K c̄ c_s`. -/
noncomputable def recY (P : PSParams) (gJ : E → E) (ub : E) (vOp : E → E → E) (i : ℕ) (r : PRec E) : ℝ :=
  ⟪rerr vOp r, rdir P gJ ub i r⟫ - P.K * (P.cbar * P.cs)

/-- The square term of the record at slot `i`: `(3 A_{i+1}/4) ‖ε‖²`. -/
noncomputable def recQ (P : PSParams) (vOp : E → E → E) (i : ℕ) (r : PRec E) : ℝ :=
  3 * P.wA (i + 1) / 4 * ‖rerr vOp r‖ ^ 2

/-- The running sum `Y_t` of the centred solve terms. -/
noncomputable def sumY (P : PSParams) (gJ : E → E) (ub : E) (vOp : E → E → E) (h : ℕ → PRec E) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.range t, recY P gJ ub vOp i (h i)

/-- The running sum `Z_t` of the square terms. -/
noncomputable def sumQ (P : PSParams) (vOp : E → E → E) (h : ℕ → PRec E) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.range t, recQ P vOp i (h i)

/-- A good record at slot `i`: the stage's good event at the slot's centre and the solve's error at most `δ`. -/
def RecOK (P : PSParams) (gJ : E → E) (S : Set E) (vOp : E → E → E) (i : ℕ) (r : PRec E) : Prop :=
  StageGood P gJ S (yAt P i (rξ r) (rs r)) (rs r) (ra r) ∧ ‖rerr vOp r‖ ≤ P.dv

/-- The good event up to slot `t`: every record before `t` good and both running sums below `a_Y` at every slot. -/
def GoodUpTo (P : PSParams) (gJ : E → E) (S : Set E) (ub : E) (vOp : E → E → E) (h : ℕ → PRec E) (t : ℕ) :
    Prop :=
  ∀ i < t, RecOK P gJ S vOp i (h i) ∧ sumY P gJ ub vOp h (i + 1) < P.aY ∧ sumQ P vOp h (i + 1) < P.aY

/-- The telescoped bound of the potential on the good event. -/
def TeleB (P : PSParams) (J : E → ℝ) (gJ : E → E) (ub : E) (vOp : E → E → E) (s : PState Θ E) : Prop :=
  psiH P J ub s ≤ (P.cA * P.Jxi0 + 1 / 2) * P.K ^ 2 +
    ∑ i ∈ Finset.range (sk s), (Dst P i + P.kk * P.Jub + recQ P vOp i (sh s i) -
      P.wA (i + 1) / 8 * ‖vOp (ra (sh s i)) (rs (sh s i))‖ ^ 2) +
    sumY P gJ ub vOp (sh s) (sk s) + sk s * (P.K * (P.cbar * P.cs))

/-- The travel of the iterate on the good event: `‖ξ_t - ū‖ ≤ c_{ξ₀} K + (1/2) Σ_{i<t} ‖v̂_i‖`. -/
def PathB (P : PSParams) (ub : E) (s : PState Θ E) : Prop :=
  ‖sξ s - ub‖ ≤ P.cxi0 * P.K + 1 / 2 * ∑ i ∈ Finset.range (sk s), ‖rv (sh s i)‖

/-- The invariant of the failure count: the bounds of a reachable state, the stage's output within `a_ab` while
alive, and on the good event the telescoped potential and the travel. -/
structure InvF (P : PSParams) (θ : Θ) (J : E → ℝ) (gJ : E → E) (S : Set E) (ub : E) (vOp : E → E → E)
    (s : PState Θ E) : Prop where
  b : InvB P θ ub s
  a_le : sdead s = false → ‖sa s‖ ≤ P.aAb
  good : sdead s = false → GoodUpTo P gJ S ub vOp (sh s) (sk s) → TeleB P J gJ ub vOp s ∧ PathB P ub s

end Defs

variable {P : PSParams} {J : E → ℝ} {gJ : E → E} {S : Set E} {ub xi0 : E} {vOp : E → E → E} {θ : Θ}

section Records

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma fail_sum_congr {f : ℕ → PRec E → ℝ} {h h' : ℕ → PRec E} {t : ℕ} (hh : ∀ i < t, h' i = h i) :
    ∑ i ∈ Finset.range t, f i (h' i) = ∑ i ∈ Finset.range t, f i (h i) :=
  Finset.sum_congr rfl fun i hi => by rw [hh i (Finset.mem_range.1 hi)]

lemma goodUpTo_congr {h h' : ℕ → PRec E} {t : ℕ} (hh : ∀ i < t, h' i = h i) :
    GoodUpTo P gJ S ub vOp h' t ↔ GoodUpTo P gJ S ub vOp h t := by
  unfold GoodUpTo sumY sumQ
  refine forall₂_congr fun i hi => ?_
  have hh' : ∀ j < i + 1, h' j = h j := fun j hj => hh j (by omega)
  rw [hh i hi, fail_sum_congr (f := recY P gJ ub vOp) hh', fail_sum_congr (f := recQ P vOp) hh']

lemma goodUpTo_succ {h : ℕ → PRec E} {t : ℕ} :
    GoodUpTo P gJ S ub vOp h (t + 1) ↔ GoodUpTo P gJ S ub vOp h t ∧
      (RecOK P gJ S vOp t (h t) ∧ sumY P gJ ub vOp h (t + 1) < P.aY ∧ sumQ P vOp h (t + 1) < P.aY) := by
  constructor
  · intro hg
    exact ⟨fun i hi => hg i (by omega), hg t (by omega)⟩
  · rintro ⟨hg, ht⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
    · exact hg i h1
    · subst h1; exact ht

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma putRec_lt {s : PState Θ E} {r : PRec E} {i : ℕ} (hi : i < sk s) : putRec s r i = sh s i := by
  simp [putRec, hi.ne]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma putRec_self (s : PState Θ E) (r : PRec E) : putRec s r (sk s) = r := by
  simp [putRec]
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
omit [InnerProductSpace ℝ E] in
lemma sum_putRec (f : ℕ → PRec E → ℝ) (s : PState Θ E) (r : PRec E) :
    ∑ i ∈ Finset.range (sk s + 1), f i (putRec s r i) = ∑ i ∈ Finset.range (sk s), f i (sh s i) + f (sk s) r := by
  rw [Finset.sum_range_succ, putRec_self]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [putRec_lt (Finset.mem_range.1 hi)]

lemma sumY_putRec (s : PState Θ E) (r : PRec E) :
    sumY P gJ ub vOp (putRec s r) (sk s + 1) = sumY P gJ ub vOp (sh s) (sk s) + recY P gJ ub vOp (sk s) r :=
  sum_putRec (recY P gJ ub vOp) s r

omit [InnerProductSpace ℝ E] in
lemma sumQ_putRec (s : PState Θ E) (r : PRec E) :
    sumQ P vOp (putRec s r) (sk s + 1) = sumQ P vOp (sh s) (sk s) + recQ P vOp (sk s) r :=
  sum_putRec (recQ P vOp) s r

lemma goodUpTo_putRec {s : PState Θ E} {r : PRec E} :
    GoodUpTo P gJ S ub vOp (putRec s r) (sk s) ↔ GoodUpTo P gJ S ub vOp (sh s) (sk s) :=
  goodUpTo_congr fun _ hi => putRec_lt hi

omit [InnerProductSpace ℝ E] in
lemma sumQ_nonneg (hv : P.Valid) (h : ℕ → PRec E) (t : ℕ) : 0 ≤ sumQ P vOp h t :=
  Finset.sum_nonneg fun i _ => by unfold recQ; have := hv.wA_pos (i + 1); positivity

lemma sk_advance (s : PState Θ E) (v : E) : sk (advance P (s, v)) = sk s + 1 := rfl

lemma sh_advance (s : PState Θ E) (v : E) : sh (advance P (s, v)) = putRec s (recOf (s, v)) := rfl

end Records

section Steps

/-- Lemma "One step" (ii) pathwise at a reachable state on the stage's good event, keeping the term `-(A₊/8) ‖v‖²`. -/
lemma psiH_advance_good' (hv : P.Valid) (hF : PSFrame P J gJ S ub xi0) (hV : VOpHyp P S ub vOp)
    {t : PState Θ E} (hI : InvB P θ ub t) (ha : ‖sa t‖ ≤ P.aAb)
    (hG : StageGood P gJ S (cen P t) (ss t) (sa t)) (v : E) :
    psiH P J ub (advance P (t, v)) ≤ psiH P J ub t + (Dst P (sk t) + P.kk * P.Jub) +
      ⟪v - vOp (sa t) (ss t), cvec P gJ ub t⟫ + 3 * P.wA (sk t + 1) / 4 * ‖v - vOp (sa t) (ss t)‖ ^ 2 -
      P.wA (sk t + 1) / 8 * ‖vOp (sa t) (ss t)‖ ^ 2 := by
  obtain ⟨hA, hkk, hk2, he⟩ := step_weights hv (sk t)
  have hy := yAt_mul (sk t) (sξ t) (ss t) hv
  have h := stepGood E P J gJ S ub xi0 vOp hv hF hV (P.wA (sk t)) P.kk (sξ t) (ss t) (cen P t) (sa t) v hA hkk hk2 hy
    hI.s_le ha hG
  rw [psiH_advance]
  unfold psiH cvec Dst
  rw [he]
  have hJ := mul_le_mul_of_nonneg_left hF.Jub hkk.le
  linarith

/-- The pathwise terms of a good stage before `N`: `D_i ≤ K D`. -/
lemma Dst_le (hv : P.Valid) {i : ℕ} (hi : i < P.N) : Dst P i ≤ P.K * P.Dc := by
  have hK := hv.K_pos
  have hAk : P.wA (i + 1) ≤ P.amax * P.K ^ 2 := hv.wA_le hi
  unfold Dst PSParams.Dc PSParams.kk
  have hX : 0 ≤ (P.Csg * (P.bSF + 2 * P.bU) + 2 * P.aAb * P.bU) / P.K := by
    have := hv.Csg_nonneg; have := hv.bSF_nonneg; have := hv.bU_nonneg; have := hv.aAb_ge; positivity
  have h1 : P.wA (i + 1) / 2 * ((P.Csg * (P.bSF + 2 * P.bU) + 2 * P.aAb * P.bU) / P.K) ≤
      P.amax * P.K ^ 2 / 2 * ((P.Csg * (P.bSF + 2 * P.bU) + 2 * P.aAb * P.bU) / P.K) :=
    mul_le_mul_of_nonneg_right (by linarith) hX
  have h2 : P.amax * P.K ^ 2 / 2 * ((P.Csg * (P.bSF + 2 * P.bU) + 2 * P.aAb * P.bU) / P.K) =
      P.K * (P.amax * P.Csg * (P.bSF + 2 * P.bU) / 2 + P.amax * P.aAb * P.bU) := by
    field_simp
  nlinarith

/-- The direction of a good stage: `‖c‖ ≤ c̄ K²`. -/
lemma cvec_le (hv : P.Valid) (hF : PSFrame P J gJ S ub xi0) {t : PState Θ E} (hI : InvB P θ ub t)
    (hk : sk t < P.N) (ha : ‖sa t‖ ≤ P.aAb) (hG : StageGood P gJ S (cen P t) (ss t) (sa t)) :
    ‖cvec P gJ ub t‖ ≤ P.cbar * P.K ^ 2 := by
  have hAk : P.wA (sk t + 1) ≤ P.amax * P.K ^ 2 := hv.wA_le hk
  have hA0 := hv.wA_pos (sk t + 1)
  have hg : ‖gJ (cen P t)‖ ≤ P.aAb + 1 := by
    have h3 := hG.2.2
    have : ‖gJ (cen P t)‖ ≤ ‖sa t + gJ (cen P t)‖ + ‖sa t‖ := by
      calc ‖gJ (cen P t)‖ = ‖(sa t + gJ (cen P t)) - sa t‖ := by rw [add_sub_cancel_left]
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hus : ‖ub - ss t‖ ≤ 2 * P.K := (norm_sub_le _ _).trans (by linarith [hI.s_le, hF.ub_le])
  unfold cvec PSParams.cbar
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hA0.le (by norm_num)),
    Real.norm_of_nonneg hv.kk_pos.le]
  have e1 : P.wA (sk t + 1) / 2 * ‖gJ (cen P t)‖ ≤ P.amax * P.K ^ 2 / 2 * (P.aAb + 1) := by
    have hm : 0 ≤ P.amax * P.K ^ 2 / 2 := div_nonneg (mul_nonneg hv.amax_pos.le (sq_nonneg _)) (by norm_num)
    exact mul_le_mul (div_le_div_of_nonneg_right hAk (by norm_num : (0 : ℝ) ≤ 2)) hg (norm_nonneg _) hm
  have e2 : P.kk * ‖ub - ss t‖ ≤ P.kk * (2 * P.K) := mul_le_mul_of_nonneg_left hus hv.kk_pos.le
  have e3 : P.kk * (2 * P.K) = 2 * P.ck * P.K ^ 2 := by unfold PSParams.kk; ring
  have e4 : P.amax * P.K ^ 2 / 2 * (P.aAb + 1) = P.amax * (P.aAb + 1) / 2 * P.K ^ 2 := by ring
  have e5 : (2 * P.ck + P.amax * (P.aAb + 1) / 2) * P.K ^ 2 =
      2 * P.ck * P.K ^ 2 + P.amax * (P.aAb + 1) / 2 * P.K ^ 2 := by ring
  linarith

end Steps

section Inv

lemma invF_initS (hv : P.Valid) (hF : PSFrame P J gJ S ub xi0) (θ : Θ) :
    InvF P θ J gJ S ub vOp (initS (θ, xi0)) := by
  have hk : sk (initS (θ, xi0) : PState Θ E) = 0 := rfl
  refine ⟨invB_initS hv hF θ, fun _ => ?_, fun _ _ => ⟨?_, ?_⟩⟩
  · show ‖(0 : E)‖ ≤ P.aAb
    rw [norm_zero]; linarith [hv.aAb_ge]
  · unfold TeleB
    have h0 : psiH P J ub (initS (θ, xi0)) = P.cA * P.K ^ 2 * J xi0 + 1 / 2 * ‖(0 : E) - ub‖ ^ 2 := by
      simp [psiH, initS, sk, sξ, ss, PSParams.wA]
    rw [h0, hk, zero_sub, norm_neg]
    simp only [sumY, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, add_zero]
    have h1 : ‖ub‖ ^ 2 ≤ P.K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hF.ub_le 2
    have h2 := mul_le_mul_of_nonneg_left hF.Jxi0 hv.cAK_pos.le
    nlinarith
  · unfold PathB
    rw [hk, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    exact hF.xi0_ub

lemma invF_setA {s : PState Θ E} (hI : InvF P θ J gJ S ub vOp s) (a : E) :
    InvF P θ J gJ S ub vOp (setA P (s, a)) := by
  rcases le_or_gt ‖a‖ P.aAb with h | h
  · rw [setA_of_le h]
    exact ⟨⟨hI.b.θ_eq, hI.b.k_le, hI.b.s_le, hI.b.ξ_le⟩, fun _ => h, fun hd hg => hI.good hd hg⟩
  · rw [setA_of_lt h]
    have hd : sdead (abortRec s (sξ s, ss s, a, 0)) = true := rfl
    exact ⟨⟨hI.b.θ_eq, hI.b.k_le, hI.b.s_le, hI.b.ξ_le⟩, fun h' => by rw [hd] at h'; exact absurd h' (by decide),
      fun h' => by rw [hd] at h'; exact absurd h' (by decide)⟩

lemma invF_stepUpd (hv : P.Valid) (hF : PSFrame P J gJ S ub xi0) (hV : VOpHyp P S ub vOp) {s : PState Θ E}
    (hI : InvF P θ J gJ S ub vOp s) (hal : sdead s = false) (hk : sk s < P.N) (v : E) :
    InvF P θ J gJ S ub vOp (stepUpd P (s, v)) := by
  have hB := invB_stepUpd hv hF hI.b hk v
  rcases le_or_gt ‖v‖ P.Cv with h | h
  · rw [stepUpd_of_le h] at hB ⊢
    refine ⟨hB, fun _ => hI.a_le hal, fun _ hg => ?_⟩
    have hg' : GoodUpTo P gJ S ub vOp (putRec s (recOf (s, v))) (sk s + 1) := hg
    obtain ⟨hg0, hrec, -, -⟩ := goodUpTo_succ.1 hg'
    have hg1 : GoodUpTo P gJ S ub vOp (sh s) (sk s) := goodUpTo_putRec.1 hg0
    rw [putRec_self] at hrec
    obtain ⟨hT, hPa⟩ := hI.good hal hg1
    have hG : StageGood P gJ S (cen P s) (ss s) (sa s) := hrec.1
    have ha := hI.a_le hal
    refine ⟨?_, ?_⟩
    · have hstep := psiH_advance_good' hv hF hV hI.b ha hG v
      unfold TeleB at hT ⊢
      rw [sk_advance, sh_advance, sumY_putRec]
      have hs := sum_putRec (fun i r => Dst P i + P.kk * P.Jub + recQ P vOp i r -
        P.wA (i + 1) / 8 * ‖vOp (ra r) (rs r)‖ ^ 2) s (recOf (s, v))
      rw [hs]
      have e1 : recQ P vOp (sk s) (recOf (s, v)) = 3 * P.wA (sk s + 1) / 4 * ‖v - vOp (sa s) (ss s)‖ ^ 2 := rfl
      have e2 : recY P gJ ub vOp (sk s) (recOf (s, v)) =
          ⟪v - vOp (sa s) (ss s), cvec P gJ ub s⟫ - P.K * (P.cbar * P.cs) := rfl
      have e3 : vOp (ra (recOf (s, v))) (rs (recOf (s, v))) = vOp (sa s) (ss s) := rfl
      rw [e1, e2, e3]
      push_cast
      linarith
    · unfold PathB at hPa ⊢
      rw [sk_advance, sh_advance]
      have hs := sum_putRec (fun _ r => ‖rv r‖) s (recOf (s, v))
      rw [hs]
      have hrv : rv (recOf (s, v)) = v := rfl
      rw [hrv]
      have hsum : 0 ≤ ∑ i ∈ Finset.range (sk s), ‖rv (sh s i)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have h1 : ‖cen P s - ub‖ ≤ P.cxi0 * P.K + 1 / 2 * ∑ i ∈ Finset.range (sk s), ‖rv (sh s i)‖ := by
        refine (norm_yAt_sub_ub_le hv _ _ _ _).trans (max_le hPa ?_)
        have h2 : ‖ss s - ub‖ ≤ 2 * P.K := (norm_sub_le _ _).trans (by linarith [hI.b.s_le, hF.ub_le])
        have := hv.cxi0_ge; have := hv.K_pos
        nlinarith
      have h3 : ‖cen P s + (1 / 2 : ℝ) • v - ub‖ ≤ ‖cen P s - ub‖ + 1 / 2 * ‖v‖ := by
        rw [show cen P s + (1 / 2 : ℝ) • v - ub = (cen P s - ub) + (1 / 2 : ℝ) • v by abel]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      show ‖cen P s + (1 / 2 : ℝ) • v - ub‖ ≤ _
      linarith
  · rw [stepUpd_of_lt h] at hB ⊢
    have hd : sdead (abortRec s (recOf (s, v))) = true := rfl
    exact ⟨hB, fun h' => by rw [hd] at h'; exact absurd h' (by decide),
      fun h' => by rw [hd] at h'; exact absurd h' (by decide)⟩

end Inv

section Good

lemma PSParams.Valid.aY_pos (hv : P.Valid) : 0 < P.aY := by
  unfold PSParams.aY; have := hv.x_pos; have := hv.K_pos; positivity

/-- The induction on the good event at a reachable live state. -/
theorem good_state (hGI : GoodIndSpec) (hv : P.Valid) (hF : PSFrame P J gJ S ub xi0) {s : PState Θ E}
    (hI : InvF P θ J gJ S ub vOp s) (hal : sdead s = false) (hg : GoodUpTo P gJ S ub vOp (sh s) (sk s)) :
    J (sξ s) ≤ P.Jgood ∧
      ∑ i ∈ Finset.range (sk s), ‖rv (sh s i)‖ ≤
        Real.sqrt P.N * (Real.sqrt P.Vsq + Real.sqrt (4 * P.x / (9 * P.cA))) ∧
      (sk s = P.N → J (sξ s) ≤ P.cout) := by
  obtain ⟨hT, -⟩ := hI.good hal hg
  have haY := hv.aY_pos
  have hY : sumY P gJ ub vOp (sh s) (sk s) < P.aY := by
    rcases Nat.eq_zero_or_pos (sk s) with h0 | h0
    · rw [h0]; simpa [sumY] using haY
    · obtain ⟨-, h1, -⟩ := hg (sk s - 1) (by omega)
      rwa [Nat.sub_add_cancel h0] at h1
  have hQ : sumQ P vOp (sh s) (sk s) < P.aY := by
    rcases Nat.eq_zero_or_pos (sk s) with h0 | h0
    · rw [h0]; simpa [sumQ] using haY
    · obtain ⟨-, -, h1⟩ := hg (sk s - 1) (by omega)
      rwa [Nat.sub_add_cancel h0] at h1
  have hpsi : P.wA (sk s) * J (sξ s) ≤ psiH P J ub s := by
    unfold psiH; nlinarith [sq_nonneg ‖ss s - ub‖]
  refine hGI P (sk s) (psiH P J ub s) ((P.cA * P.Jxi0 + 1 / 2) * P.K ^ 2) (sumY P gJ ub vOp (sh s) (sk s))
    (J (sξ s)) (fun i => ‖vOp (ra (sh s i)) (rs (sh s i))‖ ^ 2) (fun i => ‖rerr vOp (sh s i)‖ ^ 2)
    (fun i => ‖rv (sh s i)‖) (fun i => Dst P i) hv hI.b.k_le (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (fun _ => norm_nonneg _) (fun i => ?_) (fun i hi => Dst_le hv (lt_of_lt_of_le hi hI.b.k_le)) le_rfl hY hQ hT
    (hF.nonneg _) hpsi
  show ‖rv (sh s i)‖ ≤ Real.sqrt (‖vOp (ra (sh s i)) (rs (sh s i))‖ ^ 2) + Real.sqrt (‖rerr vOp (sh s i)‖ ^ 2)
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  calc ‖rv (sh s i)‖ = ‖vOp (ra (sh s i)) (rs (sh s i)) + rerr vOp (sh s i)‖ := by
        unfold rerr; rw [add_sub_cancel]
    _ ≤ _ := norm_add_le _ _

/-- The force at the centre on the good event: `‖∇J(y_t)‖ ≤ a_ab - 1`. -/
theorem good_grad (hGI : GoodIndSpec) (hv : P.Valid) (hF : PSFrame P J gJ S ub xi0) {s : PState Θ E}
    (hI : InvF P θ J gJ S ub vOp s) (hal : sdead s = false) (hg : GoodUpTo P gJ S ub vOp (sh s) (sk s)) :
    ‖gJ (cen P s)‖ ≤ P.aAb - 1 := by
  obtain ⟨hJ, hsum, -⟩ := good_state hGI hv hF hI hal hg
  obtain ⟨-, hPa⟩ := hI.good hal hg
  have hK := hv.K_pos
  have hW : 0 ≤ Real.sqrt P.Vsq + Real.sqrt (4 * P.x / (9 * P.cA)) := by positivity
  have hC1 : 0 ≤ P.Crun + 1 := by linarith [hv.Crun_nonneg]
  have hN : Real.sqrt P.N ≤ Real.sqrt (P.Crun + 1) * P.K := by
    rw [← Real.sqrt_sq hK.le, ← Real.sqrt_mul hC1]
    refine Real.sqrt_le_sqrt ?_
    have h1 := hv.N_le'
    have h2 : (P.Crun + 1) * P.K ≤ (P.Crun + 1) * P.K ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [hv.K_ge]) hC1
    linarith
  have hξ : ‖sξ s - ub‖ ≤ P.cxi0 * P.K +
      1 / 2 * (Real.sqrt (P.Crun + 1) * P.K * (Real.sqrt P.Vsq + Real.sqrt (4 * P.x / (9 * P.cA)))) := by
    refine hPa.trans ?_
    have := hsum.trans (mul_le_mul_of_nonneg_right hN hW)
    linarith
  have h1 : ‖ss s - sξ s‖ ≤
      (2 + P.cxi0 + Real.sqrt (P.Crun + 1) * (Real.sqrt P.Vsq + Real.sqrt (4 * P.x / (9 * P.cA))) / 2) * P.K := by
    have h2 : ‖ss s - sξ s‖ ≤ ‖ss s - ub‖ + ‖sξ s - ub‖ := by
      rw [show ss s - sξ s = (ss s - ub) - (sξ s - ub) by abel]; exact norm_sub_le _ _
    have h3 : ‖ss s - ub‖ ≤ 2 * P.K := (norm_sub_le _ _).trans (by linarith [hI.b.s_le, hF.ub_le])
    have e : (2 + P.cxi0 + Real.sqrt (P.Crun + 1) * (Real.sqrt P.Vsq + Real.sqrt (4 * P.x / (9 * P.cA))) / 2) *
        P.K = 2 * P.K + (P.cxi0 * P.K +
          1 / 2 * (Real.sqrt (P.Crun + 1) * P.K * (Real.sqrt P.Vsq + Real.sqrt (4 * P.x / (9 * P.cA))))) := by
      ring
    rw [e]
    linarith
  have h4 : P.kk / P.wA (sk s + 1) ≤ P.ck / (P.cA * P.K) := by
    rw [div_le_div_iff₀ (hv.wA_pos _) (mul_pos hv.cA_pos hK)]
    have := hv.wA_ge (sk s + 1)
    unfold PSParams.kk
    have := hv.ck_pos
    nlinarith
  have hy : ‖cen P s - sξ s‖ ≤ P.Ygood := by
    unfold cen
    rw [yAt_sub hv, norm_smul, Real.norm_of_nonneg (div_nonneg hv.kk_pos.le (hv.wA_pos _).le)]
    calc P.kk / P.wA (sk s + 1) * ‖ss s - sξ s‖ ≤ P.ck / (P.cA * P.K) *
          ((2 + P.cxi0 + Real.sqrt (P.Crun + 1) * (Real.sqrt P.Vsq + Real.sqrt (4 * P.x / (9 * P.cA))) / 2) *
            P.K) :=
          mul_le_mul h4 h1 (norm_nonneg _) (div_nonneg hv.ck_pos.le (mul_pos hv.cA_pos hK).le)
      _ = P.Ygood := by
          unfold PSParams.Ygood
          field_simp
  have hJy : J (cen P s) ≤ 2 * P.Jgood + P.Ygood ^ 2 := by
    have h5 := hF.J_le_two (sξ s) (cen P s)
    have h6 : ‖cen P s - sξ s‖ ^ 2 ≤ P.Ygood ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
    linarith
  have hg2 := hF.grad_sq (cen P s)
  have hgr := hv.grad
  have hab : 0 ≤ P.aAb - 1 := by linarith [hv.aAb_ge]
  exact (sq_le_sq₀ (norm_nonneg _) hab).1 (by linarith)

/-- On the good event the stage's good event keeps its output within `a_ab`. -/
lemma good_a_le (hGI : GoodIndSpec) (hv : P.Valid) (hF : PSFrame P J gJ S ub xi0) {s : PState Θ E}
    (hI : InvF P θ J gJ S ub vOp s) (hal : sdead s = false) (hg : GoodUpTo P gJ S ub vOp (sh s) (sk s)) {a : E}
    (hG : StageGood P gJ S (cen P s) (ss s) a) : ‖a‖ ≤ P.aAb := by
  have h1 := good_grad hGI hv hF hI hal hg
  have h2 := hG.2.2
  have : ‖a‖ ≤ ‖a + gJ (cen P s)‖ + ‖gJ (cen P s)‖ := by
    calc ‖a‖ = ‖(a + gJ (cen P s)) - gJ (cen P s)‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
  linarith

end Good

end BcoDim.PRun
