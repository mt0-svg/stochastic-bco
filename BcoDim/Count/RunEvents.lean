/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.RunTrace
public import BcoDim.Count.KeptPoint
public import BcoDim.Count.PeelLevel
public import BcoDim.Count.GradUnique
public import BcoDim.Count.KeptSize
public import BcoDim.Count.Induction

@[expose] public section

/-!
# The events of the run's records and the bridge to Proposition 7.17 of the paper

For a record of the run (RunDefs.lean): its span `S`, its kept point `x*` (the peel's at `θ' = -Π_{S^⊥} ĝ` and `ĉ`,
`keptPoint`) and the partner `w* ∈ S` of Lemma G.6 of the paper (`rWs`, chosen); its events, the stage's
(`StageOK`), the tilt's (`‖(λ'/κ_f) ĉ - Π_S ∇M(o)‖ ≤ δ_t`) and the solve's (`‖T - x*‖ ≤ r`); the increments of the four
ledgers, set to `0` at a stage's abort (`‖ĝ‖ > a_max`), and the ledgers below their levels (`LedOK`). `AllOK h k`:
every record before `k` meets its events and the ledgers after it are below their levels.

`pathFacts_of_run`: on the records of the run before `k`, `AllOK h k` gives `PathFacts` at `k` with the trace of
RunTrace.lean, so Proposition 7.17 of the paper (`path_induction`) applies: the centre of stage `k` is good, no step
before `k` aborts, and at `k = K` the output obeys Lemma 7.16 of the paper (`run_good`).
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace
open BcoDim.Lib

namespace BcoDim.Count.Run

section Events

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (C : CountParams) (grad : E → E) (M : E → ℝ) (gradM : E → E) (o u : E)

/-- The span of a record. -/
def rS (r : Rec E) : Submodule ℝ E := fspan (re r)

/-- The kept point of a record: the peel's at `θ' = -Π_{S^⊥} ĝ` and `ĉ`. -/
noncomputable def rXs (r : Rec E) : E := keptPoint C M o (rS r) (-perp (re r) (rg r)) (rc r)

/-- The partner in the span of the kept point (Lemma G.6 of the paper), chosen. -/
noncomputable def rWs (r : Rec E) : E := Classical.epsilon fun w => w ∈ rS r ∧
  (partialMin (rS r) (peelLevel M o C.lam C.κf) C.ε (C.ε⁻¹ • rc r) (rXs C M o r) =
    peelLevel M o C.lam C.κf (rXs C M o r + w) + C.ε / 2 * ‖w - C.ε⁻¹ • rc r‖ ^ 2 ∧
  ∀ y, peelLevel M o C.lam C.κf (rXs C M o r + w) +
    ⟪(-perp (re r) (rg r) - rXs C M o r) + (rc r - C.ε • w), y - (rXs C M o r + w)⟫ ≤ peelLevel M o C.lam C.κf y)

/-- The stage's, the tilt's and the solve's events of a record. -/
def EvRec (r : Rec E) : Prop :=
  StageOK C grad M o u (rS r) (ry r) (rg r) ∧
    ‖(C.lam / C.κf) • rc r - (rS r).starProjection (gradM o)‖ ≤ C.δt ∧ ‖rT r - rXs C M o r‖ ≤ C.rς

/-- The weight of (M-ς) at a record. -/
noncomputable def rW (r : Rec E) : E :=
  clipWeight C.wB (-(rS r)ᗮ.starProjection (grad (ry r)) - (2 : ℝ) • rXs C M o r)

/-- The increment of the ledger (M-ς), `0` at a stage's abort. -/
noncomputable def incSign (r : Rec E) : ℝ :=
  if ‖rg r‖ ≤ C.amax then -(C.γa * truncDot C.rς (rW C grad M o r) (rT r - rXs C M o r)) else 0

/-- The increment of the weighted ledger (M-ς) at stage `i`, `0` at a stage's abort. -/
noncomputable def incPot (r : Rec E) (i : ℕ) : ℝ :=
  if ‖rg r‖ ≤ C.amax then -(C.γa * (wA C.γa (i + 1) * truncDot C.rς (rW C grad M o r) (rT r - rXs C M o r)))
  else 0

/-- The increment of the ledger (B-ς), `0` at a stage's abort. -/
noncomputable def incSq (r : Rec E) : ℝ :=
  if ‖rg r‖ ≤ C.amax then C.γa * truncSqNorm C.rς (rT r - rXs C M o r) else 0

/-- The increment of the ledger (M-u) at stage `i`, `0` at a stage's abort. -/
noncomputable def incU (r : Rec E) (i : ℕ) : ℝ :=
  if ‖rg r‖ ≤ C.amax then -(wa C.γa (i + 1) * truncDot C.rς u (rT r - rXs C M o r)) else 0

/-- The four ledgers below their levels after the record `j`. -/
def LedOK (h : ℕ → Rec E) (j : ℕ) : Prop :=
  ∑ i ∈ range (j + 1), incSign C grad M o (h i) ≤ C.mς * C.G ∧
    ∑ i ∈ range (j + 1), incPot C grad M o (h i) i ≤ wA C.γa C.K * C.mς * C.G ∧
    ∑ i ∈ range (j + 1), incSq C M o (h i) ≤ C.bς * C.G ∧
    ∑ i ∈ range (j + 1), incU C M o u (h i) i ≤
      (∑ i ∈ range (j + 1), wa C.γa (i + 1)) * C.bu * C.G + C.mu * C.D ^ 2

/-- Every record before `k` meets its events, and the ledgers after it are below their levels. -/
def AllOK (h : ℕ → Rec E) (k : ℕ) : Prop :=
  ∀ i < k, EvRec C grad M gradM o u (h i) ∧ LedOK C grad M o u h i

/-- Some record before `n` fails its events while every record before it meets its events and the ledgers. -/
def Failed (h : ℕ → Rec E) (n : ℕ) : Prop :=
  ∃ j < n, AllOK C grad M gradM o u h j ∧ ¬ EvRec C grad M gradM o u (h j)

end Events

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The state whose family is `famAt x₀ o x x₋ z`. -/
def stAt (x0 o x xm z : E) : RS E := ((x, xm, z), fun _ => 0, (0, 0), (x0, o, 0, false))

lemma famAt_spec (x0 o x xm z : E) :
    OnFam (famAt x0 o x xm z) ∧ x0 ∈ fspan (famAt x0 o x xm z) ∧ o ∈ fspan (famAt x0 o x xm z) ∧
      x ∈ fspan (famAt x0 o x xm z) ∧ xm ∈ fspan (famAt x0 o x xm z) ∧ z ∈ fspan (famAt x0 o x xm z) :=
  let h := (famOf_spec E).2 (stAt x0 o x xm z)
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

lemma perp_eq {m : ℕ} {e : Fin m → E} (he : OnFam e) (w : E) : perp e w = (fspan e)ᗮ.starProjection w :=
  (famOf_spec E).1 m e he w

end Fam
section Bridge

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {C : CountParams} {Φ : E → ℝ} {grad : E → E} {M : E → ℝ} {gradM : E → E} {fs : ℝ} {o u x0 : E}

/-- The partial minimum of a record's peel. -/
noncomputable def Ψr (C : CountParams) (M : E → ℝ) (o : E) (r : Rec E) : E → ℝ :=
  partialMin (rS r) (peelLevel M o C.lam C.κf) C.ε (C.ε⁻¹ • rc r)

omit [FiniteDimensional ℝ E] in
lemma lam_pos (hP : C.toPeelParams.Valid) : 0 < C.lam := by
  have hn : (0 : ℝ) < C.n := by exact_mod_cast hP.pos_n
  show 0 < C.Ap * C.n * C.CB / C.τ0
  have := hP.Ap_pos; have := hP.CB_pos; have := hP.τ0_pos
  positivity

omit [FiniteDimensional ℝ E] in
lemma κf_pos (hP : C.toPeelParams.Valid) : 0 < C.κf := by
  have hn : (0 : ℝ) < C.n := by exact_mod_cast hP.pos_n
  show 0 < C.Ap * C.n / C.h
  have := hP.Ap_pos; have := hP.h_pos
  positivity

omit [FiniteDimensional ℝ E] in
lemma ε_pos (hP : C.toPeelParams.Valid) : 0 < C.ε :=
  lt_of_lt_of_le (by positivity) hP.ε_ge

/-- The peeled level of the frame: convex, with its gradient, bounded below. -/
lemma peel_level (hP : C.toPeelParams.Valid) (hF : RunFrame C Φ grad M gradM fs o u x0) :
    ConvexOn ℝ Set.univ (peelLevel M o C.lam C.κf) ∧
    (∀ z, HasGradientAt (peelLevel M o C.lam C.κf) ((C.κf / C.lam) • gradM (o + C.lam • z)) z) ∧
    ∀ z, C.κf / C.lam ^ 2 * (fs - M o) ≤ peelLevel M o C.lam C.κf z :=
  peelLevel_spec E M gradM o C.lam C.κf fs (lam_pos hP).ne' (κf_pos hP).le hF.M_convex hF.M_grad hF.M_ge

/-- The peel at a record, at any `a ∈ S^⊥` (Lemma G.6 of the paper at the kept point). -/
lemma peel_rec (hP : C.toPeelParams.Valid) (hF : RunFrame C Φ grad M gradM fs o u x0) (r : Rec E)
    (hc : rc r ∈ rS r) {a : E} (ha : a ∈ (rS r)ᗮ) :
    keptPoint C M o (rS r) a (rc r) ∈ (rS r)ᗮ ∧
    (∀ v ∈ (rS r)ᗮ, Ψr C M o r (keptPoint C M o (rS r) a (rc r)) +
        ⟪a - keptPoint C M o (rS r) a (rc r), v - keptPoint C M o (rS r) a (rc r)⟫ ≤ Ψr C M o r v) ∧
    ∃ ws ∈ rS r,
      Ψr C M o r (keptPoint C M o (rS r) a (rc r)) =
        peelLevel M o C.lam C.κf (keptPoint C M o (rS r) a (rc r) + ws) + C.ε / 2 * ‖ws - C.ε⁻¹ • rc r‖ ^ 2 ∧
      ∀ y, peelLevel M o C.lam C.κf (keptPoint C M o (rS r) a (rc r) + ws) +
          ⟪(a - keptPoint C M o (rS r) a (rc r)) + (rc r - C.ε • ws), y - (keptPoint C M o (rS r) a (rc r) + ws)⟫ ≤
        peelLevel M o C.lam C.κf y := by
  obtain ⟨hcv, hg, hlow⟩ := peel_level hP hF
  exact keptPoint_spec C E M o _ (rS r) a (rc r) (ε_pos hP) hcv (fun z => (hg z).differentiableAt) hlow ha hc

/-- The partner of a record's kept point. -/
lemma rWs_spec (hP : C.toPeelParams.Valid) (hF : RunFrame C Φ grad M gradM fs o u x0) (r : Rec E)
    (hfam : OnFam (re r)) (hc : rc r ∈ rS r) :
    rWs C M o r ∈ rS r ∧
    (Ψr C M o r (rXs C M o r) =
      peelLevel M o C.lam C.κf (rXs C M o r + rWs C M o r) + C.ε / 2 * ‖rWs C M o r - C.ε⁻¹ • rc r‖ ^ 2 ∧
    ∀ y, peelLevel M o C.lam C.κf (rXs C M o r + rWs C M o r) +
      ⟪(-perp (re r) (rg r) - rXs C M o r) + (rc r - C.ε • rWs C M o r), y - (rXs C M o r + rWs C M o r)⟫ ≤
        peelLevel M o C.lam C.κf y) := by
  have ha : -perp (re r) (rg r) ∈ (rS r)ᗮ := by
    rw [perp_eq hfam]; exact Submodule.neg_mem _ (Submodule.starProjection_apply_mem _ _)
  exact Classical.epsilon_spec (peel_rec hP hF r hc ha).2.2

/-- The facts of the peel at a record of the run: the kept point and the two others of Lemma G.6 of the paper
(at `-Π_{S^⊥}(ĝ - ∇Φ(y))` and at `0`), the partner, the subgradient identity, and the range of the partial minimum. -/
lemma rec_peel (hP : C.toPeelParams.Valid) (hF : RunFrame C Φ grad M gradM fs o u x0) (r : Rec E)
    (hfam : OnFam (re r)) (hc : rc r ∈ rS r) (hcl : ‖rc r‖ ≤ C.cmax) :
    rXs C M o r ∈ (rS r)ᗮ ∧
    (∀ v ∈ (rS r)ᗮ, Ψr C M o r (rXs C M o r) +
      ⟪-(rS r)ᗮ.starProjection (rg r) - rXs C M o r, v - rXs C M o r⟫ ≤ Ψr C M o r v) ∧
    keptPoint C M o (rS r) (-(rS r)ᗮ.starProjection (rg r - grad (ry r))) (rc r) ∈ (rS r)ᗮ ∧
    (∀ v ∈ (rS r)ᗮ,
      Ψr C M o r (keptPoint C M o (rS r) (-(rS r)ᗮ.starProjection (rg r - grad (ry r))) (rc r)) +
        ⟪-(rS r)ᗮ.starProjection (rg r - grad (ry r)) -
          keptPoint C M o (rS r) (-(rS r)ᗮ.starProjection (rg r - grad (ry r))) (rc r),
          v - keptPoint C M o (rS r) (-(rS r)ᗮ.starProjection (rg r - grad (ry r))) (rc r)⟫ ≤ Ψr C M o r v) ∧
    keptPoint C M o (rS r) 0 (rc r) ∈ (rS r)ᗮ ∧
    (∀ v ∈ (rS r)ᗮ, Ψr C M o r (keptPoint C M o (rS r) 0 (rc r)) +
      ⟪-keptPoint C M o (rS r) 0 (rc r), v - keptPoint C M o (rS r) 0 (rc r)⟫ ≤ Ψr C M o r v) ∧
    rWs C M o r ∈ rS r ∧
    Ψr C M o r (rXs C M o r) =
      peelLevel M o C.lam C.κf (rXs C M o r + rWs C M o r) + C.ε / 2 * ‖rWs C M o r - C.ε⁻¹ • rc r‖ ^ 2 ∧
    (C.κf / C.lam) • gradM (o + C.lam • (rXs C M o r + rWs C M o r)) =
      (-(rS r)ᗮ.starProjection (rg r) - rXs C M o r) + (rc r - C.ε • rWs C M o r) ∧
    Ψr C M o r 0 ≤ C.ε / 2 * ‖C.ε⁻¹ • rc r‖ ^ 2 ∧
    ∀ v, Ψr C M o r 0 ≤ Ψr C M o r v + C.t0star ^ 2 / 2 := by
  obtain ⟨hcv, hg, hlow⟩ := peel_level hP hF
  have hpe : perp (re r) (rg r) = (rS r)ᗮ.starProjection (rg r) := perp_eq hfam _
  have ha : -perp (re r) (rg r) ∈ (rS r)ᗮ := by
    rw [hpe]; exact Submodule.neg_mem _ (Submodule.starProjection_apply_mem _ _)
  have hX := peel_rec hP hF r hc ha
  have hpq := peel_rec hP hF r hc
    (Submodule.neg_mem _ (Submodule.starProjection_apply_mem (rS r)ᗮ (rg r - grad (ry r))))
  have hp0 := peel_rec hP hF r hc (Submodule.zero_mem (rS r)ᗮ)
  obtain ⟨hW, hWs, hWsub⟩ := rWs_spec hP hF r hfam hc
  have hprox : ∀ v ∈ (rS r)ᗮ, Ψr C M o r (rXs C M o r) +
      ⟪-perp (re r) (rg r) - rXs C M o r, v - rXs C M o r⟫ ≤ Ψr C M o r v := hX.2.1
  rw [hpe] at hprox hWsub
  have hq := gradUnique_spec E (peelLevel M o C.lam C.κf) _ _ _ (hg (rXs C M o r + rWs C M o r)) hWsub
  have hε := ε_pos hP
  have hR := partialMin_range E (rS r) (peelLevel M o C.lam C.κf) C.ε _ (C.ε⁻¹ • rc r) hε.le hlow
  have h0 : peelLevel M o C.lam C.κf 0 = 0 := by simp [peelLevel]
  have hz : Ψr C M o r 0 ≤ C.ε / 2 * ‖C.ε⁻¹ • rc r‖ ^ 2 := by
    have := hR.1; rw [h0, zero_add] at this; exact this
  refine ⟨hX.1, hprox, hpq.1, hpq.2.1, hp0.1, fun v hv => by simpa using hp0.2.1 v hv, hW, hWs, hq.symm, hz,
    fun v => ?_⟩
  have hn : C.ε / 2 * ‖C.ε⁻¹ • rc r‖ ^ 2 ≤ C.cmax ^ 2 / C.ε / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε, mul_pow, inv_pow]
    have h2 : ‖rc r‖ ^ 2 ≤ C.cmax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcl 2
    have h3 : C.ε / 2 * ((C.ε ^ 2)⁻¹ * ‖rc r‖ ^ 2) = ‖rc r‖ ^ 2 / C.ε / 2 := by
      field_simp
    rw [h3]
    gcongr
  have hlo : 0 ≤ C.lo * (C.C1 * C.h) := (sub_nonneg.2 (hF.M_ge o)).trans hF.Mo_le
  have hk : 0 ≤ C.κf / C.lam ^ 2 := div_nonneg (κf_pos hP).le (sq_nonneg _)
  have ht : C.t0star ^ 2 = 2 * (C.κf / C.lam ^ 2) * (C.lo * C.C1 * C.h) + C.cmax ^ 2 / C.ε := by
    unfold PeelParams.t0star
    rw [Real.sq_sqrt]
    rw [mul_assoc C.lo]
    have : 0 ≤ C.cmax ^ 2 / C.ε := div_nonneg (sq_nonneg _) hε.le
    positivity
  rw [mul_assoc C.lo] at ht
  have hm := mul_le_mul_of_nonneg_left (show -(C.lo * (C.C1 * C.h)) ≤ fs - M o by linarith [hF.Mo_le]) hk
  have hv : C.κf / C.lam ^ 2 * (fs - M o) ≤ Ψr C M o r v := hR.2 v
  have := hlow 0
  linarith [hz, hn, hm, hv, ht]

/-- The facts of a record of the run that `RecOK` gives: its family, and `o` and the stage's points in its span. -/
lemma RecOK.fam {h : ℕ → Rec E} {j : ℕ} (hr : RecOK C x0 o h j) :
    OnFam (re (h j)) ∧ o ∈ rS (h j) ∧ xOf C x0 h j ∈ rS (h j) ∧ xmOf C x0 h j ∈ rS (h j) ∧
      zOf C x0 h j ∈ rS (h j) := by
  have hs := famAt_spec x0 o (rx (h j)) (rxm (h j)) (rz (h j))
  rw [rS, hr.e, ← hr.x, ← hr.xm, ← hr.z]
  exact ⟨hs.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩

/-- The bridge to Proposition 7.17 of the paper: on records of the run before `k` that meet their events and the
ledgers, the trace (RunTrace.lean) with the peel's points of each record satisfies `PathFacts` at `k`. -/
theorem pathFacts_of_run (hP : C.toPeelParams.Valid) (hF : RunFrame C Φ grad M gradM fs o u x0)
    {h : ℕ → Rec E} {k : ℕ} (hrec : ∀ j < k, RecOK C x0 o h j) (hok : AllOK C grad M gradM o u h k) :
    PathFacts C Φ grad M (fun j => Ψr C M o (h j)) fs o (gradM o) u (fun j => rS (h j))
      (xOf C x0 h) (xmOf C x0 h) (zOf C x0 h) (fun j => ry (h j)) (fun j => rg (h j)) (fun j => rT (h j))
      (fun j => rXs C M o (h j)) (fun j => rWs C M o (h j)) (fun j => rc (h j))
      (fun j => gradM (o + C.lam • (rXs C M o (h j) + rWs C M o (h j))))
      (fun j => keptPoint C M o (rS (h j)) (-(rS (h j))ᗮ.starProjection (rg (h j) - grad (ry (h j)))) (rc (h j)))
      (fun j => keptPoint C M o (rS (h j)) 0 (rc (h j))) k := by
  have hγ := γa_pos_of_valid hP
  have hfam : ∀ j < k, OnFam (re (h j)) ∧ o ∈ rS (h j) ∧ xOf C x0 h j ∈ rS (h j) ∧ xmOf C x0 h j ∈ rS (h j) ∧
      zOf C x0 h j ∈ rS (h j) := fun j hj => (hrec j hj).fam
  have hpe : ∀ j < k, _ := fun j hj =>
    rec_peel hP hF (h j) (hfam j hj).1 (hrec j hj).c_mem (hrec j hj).c_le
  have hev : ∀ j < k, EvRec C grad M gradM o u (h j) := fun j hj => (hok j hj).1
  have hg : ∀ i < k, ‖rg (h i)‖ ≤ C.amax := fun i hi => (hev i hi).1.2.2.2.2
  have hlt : ∀ {i j : ℕ}, j < k → i ∈ range (j + 1) → i < k := fun hj hi => by
    simp only [mem_range] at hi; omega
  have hsp : ∀ j < k, ∀ w : E, fproj (re (h j)) w = (rS (h j)).starProjection w := fun j hj w =>
    (starProjection_fspan (hfam j hj).1 w).symm
  exact {
    smooth := hF.smooth
    Φ_ge := hF.Φ_ge
    M_convex := hF.M_convex
    M_ge := hF.M_ge
    q₀_sub := fun v => convex_ineq hF.M_convex hF.M_grad o v
    q₀_le := hF.q₀_le
    Mo_le := hF.Mo_le
    o_le := hF.o_le
    u_le := hF.u_le
    Φu_le := hF.Φu_le
    start := hF.start
    start_u := hF.start_u
    xm_zero := rfl
    z_zero := rfl
    xm_succ := fun j _ => rfl
    center := fun j hj => by
      have hA : wA C.γa (j + 1) ≠ 0 := (wA_pos hγ j).ne'
      rw [(hrec j hj).y, cenAt, smul_smul, mul_inv_cancel₀ hA, one_smul, (hrec j hj).x, (hrec j hj).z]
    x_succ := fun j hj => by
      show ry (h j) - C.γa • (fproj (re (h j)) (rg (h j)) - rT (h j)) = _
      rw [hsp j hj]
    z_succ := fun j hj => by
      show zOf C x0 h j - wa C.γa (j + 1) • (fproj (re (h j)) (rg (h j)) - rT (h j)) = _
      rw [hsp j hj]
    step_mem := fun j hj => Submodule.sub_mem _ (hfam j hj).2.2.1 (hfam j hj).2.2.2.1
    z_mem := fun j hj => (hfam j hj).2.2.2.2
    o_mem := fun j hj => (hfam j hj).2.1
    T_mem := fun j hj => (hrec j hj).T_mem
    gh_le := hg
    xs_mem := fun j hj => (hpe j hj).1
    ws_mem := fun j hj => (hpe j hj).2.2.2.2.2.2.1
    c_mem := fun j hj => (hrec j hj).c_mem
    Ψ_xs := fun j hj => (hpe j hj).2.2.2.2.2.2.2.1
    Ψ_zero := fun j hj => (hpe j hj).2.2.2.2.2.2.2.2.2.1
    Ψ_range := fun j hj v _ => (hpe j hj).2.2.2.2.2.2.2.2.2.2 v
    prox_xs := fun j hj => (hpe j hj).2.1
    pq_mem := fun j hj => (hpe j hj).2.2.1
    prox_pq := fun j hj => (hpe j hj).2.2.2.1
    p₀_mem := fun j hj => (hpe j hj).2.2.2.2.1
    prox_p₀ := fun j hj => (hpe j hj).2.2.2.2.2.1
    q_sub := fun j _ v => convex_ineq hF.M_convex hF.M_grad _ v
    q_split := fun j hj => (hpe j hj).2.2.2.2.2.2.2.2.1
    lead := fun j _ => hF.lead _
    span := fun j hj => (hev j hj).1.1
    far := fun j hj => (hev j hj).1.2.1
    far_u := fun j hj => (hev j hj).1.2.2.1
    err := fun j hj => (hev j hj).1.2.2.2.1
    tilt := fun j hj => (hev j hj).2.1
    tilt_le := fun j hj => (hrec j hj).c_le
    solve := fun j hj => (hev j hj).2.2
    ledger_sign := fun j hj => by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine (Finset.sum_congr rfl fun i hi => ?_).trans_le (hok j hj).2.1
      rw [incSign, ite_eq_left (hg i (hlt hj hi))]; rfl
    ledger_pot := fun j hj => by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine (Finset.sum_congr rfl fun i hi => ?_).trans_le (hok j hj).2.2.1
      rw [incPot, ite_eq_left (hg i (hlt hj hi))]; rfl
    ledger_sq := fun j hj => by
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun i hi => ?_).trans_le (hok j hj).2.2.2.1
      rw [incSq, ite_eq_left (hg i (hlt hj hi))]
    ledger_u := fun j hj => by
      rw [← Finset.sum_neg_distrib]
      refine (Finset.sum_congr rfl fun i hi => ?_).trans_le (hok j hj).2.2.2.2
      rw [incU, ite_eq_left (hg i (hlt hj hi))] }

end Bridge

end BcoDim.Count.Run
