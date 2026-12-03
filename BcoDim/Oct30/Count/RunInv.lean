/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Count.RunM
public import BcoDim.Oct30.Count.CountPath
public import BcoDim.Oct30.Count.PeelFacts

@[expose] public section

/-!
# The invariants of the run of Theorem 6.2 of the paper, transition by transition

Deterministic: what each transition of the machine of RunM.lean does to the invariant of Step 3 of
Theorem 6.2 of the paper, when the stage and the oracle answer well.

* `RCore`, `RGood`: the invariant between two stages (alive, the span as an orthogonal family holding `x₀`, `w₀`,
  `x_k - x_{k-1}` and `z_k`, the free slots, the momentum identity, `NInv` of CountPath.lean, and the count of the calls
  `c δ² ≤ k δ² + Σ |g_j|²`, `δ = 3G/(640 D)`); `rgood_init`.
* `SGood`: the good answer of a stage at a centre `y` with the span `S` (`StageGood` of the stage's interface, written
  with the gradient `grad`).
* `PGood`: the invariant inside a peel: the run part, the stage's accuracy, the listed normals in `S^⊥` cut at `τ₀`
  by `-Π_V e` (the sign lemma, Step 2 (c)), the count of the listed points (Step 2 (a)), the calls, the residual at a
  stop (Step 2 (b)).
* On a state: `center_sub_x` (item (1) from the momentum identity), `center_eq`; in a good peel: `perp_eq` (the
  projection on `S^⊥`), `sign_of_pgood` (the sign lemma at the point of the peel), `peelPoint_mem`, `count_le_g`
  (`j δ² ≤ |ĝ + ξ|²`).

The transitions, under `PathHyp` at `b_S = 0.001`, `b_F = 0.0085`: a good stage starts a good peel (`pgood_init`); a
stop at a small point keeps it good (`pgood_setDone`); the cap does not fire in a good peel (`calls_lt_of_pgood`:
`c ≤ k + 389939.2 (D/R)² < N_tot`); a good answer of the oracle keeps the peel good (`pgood_callUpd`); a stopped good
peel gives a good state at stage `k + 1`, with no abort (`rgood_finish`); the state at the start is good
(`rgood_init`).
-/

open MeasureTheory RealInnerProductSpace Submodule

namespace BcoDim.Oct30.Count

open BcoDim.Oct30

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {m N : ℕ}

/-- The step of the count, `δ = (τ₁ - 9τ₀/8)/(2D) = 3G/(640 D)`. -/
noncomputable def δp (P : OctParams) : ℝ := 3 * P.G / (640 * P.D)

section Defs

variable (P : OctParams) (Φ : E → ℝ) (grad : E → E) (fs : ℝ) (x0 u w0 : E) (Kout : Set E)

/-- The invariant of a state between two stages, without the count of the calls. -/
structure RCore (r : RunSt E m) : Prop where
  alive : rdead r = false
  k_le : rk r ≤ P.K
  onfam : OnFam (re r)
  slots : ∀ i : Fin m, rk r + 2 ≤ (i : ℕ) → re r i = 0
  x0_mem : x0 ∈ fspan (re r)
  w0_mem : w0 ∈ fspan (re r)
  dx_mem : rx r - rxm r ∈ fspan (re r)
  z_mem : rz r ∈ fspan (re r)
  mom : P.γa • (rz r - rx r) = (wa P.γa (rk r) - P.γa) • (rx r - rxm r)
  ninv : NInv Φ fs P.γa P.G P.D P.R x0 u (rk r) (rx r) (rxm r) (rz r) (rs r)

/-- The invariant of a state between two stages. -/
structure RGood (r : RunSt E m) : Prop extends RCore P Φ fs x0 u w0 r where
  calls : (rcalls r : ℝ) * δp P ^ 2 ≤ rk r * δp P ^ 2 + rs r

/-- The good answer `x̄` of a stage at the centre `y` with the span `S`. -/
def SGood (y : E) (S : Submodule ℝ E) (xb : E) : Prop :=
  (∀ q ∈ Kout, |⟪-(P.γ⁻¹ • xb) - grad y, q⟫| ≤ 0.0085 * P.G) ∧
    P.D * ‖S.starProjection (-(P.γ⁻¹ • xb) - grad y)‖ ≤ 0.001 * P.G ∧ ‖xb‖ ≤ 12 * P.R

/-- The invariant inside a peel. -/
structure PGood (p : PeelSt E m N) : Prop where
  core : RCore P Φ fs x0 u w0 (pr p)
  k_lt : rk (pr p) < P.K
  y_eq : py p = center P (pr p)
  lead : ∀ q ∈ Kout, -⟪pgh p - grad (py p), q⟫ ≤ 0.0085 * P.G
  comp : ⟪pgh p - grad (py p), u⟫ ≤ 0.0085 * P.G
  span : P.D * ‖(fspan (re (pr p))).starProjection (pgh p - grad (py p))‖ ≤ 0.001 * P.G
  q_mem : ∀ i, pq p i ∈ (fspan (re (pr p)))ᗮ
  q_cut : ∀ i, ⟪-(fspan (re (pr p)))ᗮ.starProjection (pgh p - grad (py p)), pq p i⟫ ≤ P.τ0
  q_zero : ∀ i : Fin N, pj p ≤ (i : ℕ) → pq p i = 0
  count : (pj p : ℝ) * δp P ^ 2 ≤ ‖theta p - peelPoint P p‖ ^ 2
  calls : (rcalls (pr p) : ℝ) * δp P ^ 2 ≤
    (rk (pr p) + (if pdone p = true then (1 : ℝ) else 0)) * δp P ^ 2 + rs (pr p) + pj p * δp P ^ 2
  res : pdone p = true → ⟪peelPoint P p, u⟫ ≤ P.τ1
  j_le : pj p ≤ rcalls (pr p)

end Defs

section Geometry

variable {e : Fin m → E}

omit [MeasurableSpace E] [BorelSpace E] in
/-- On an orthogonal family, `perp e w` is the projection of `w` on `S^⊥`. -/
lemma perp_eq (h : OnFam e) (w : E) : perp e w = (fspan e)ᗮ.starProjection w := by
  rw [perp, ← starProjection_fspan h w]
  exact (eq_sub_of_add_eq' (starProjection_add_starProjection_orthogonal (K := fspan e) w)).symm

omit [MeasurableSpace E] [BorelSpace E] in
lemma perp_mem (h : OnFam e) (w : E) : perp e w ∈ (fspan e)ᗮ := by
  rw [perp_eq h]; exact starProjection_apply_mem _ _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `w = Π_S w + perp e w` with `Π_S w ∈ S`. -/
lemma fproj_add_perp (w : E) : fproj e w + perp e w = w := by rw [perp]; abel

end Geometry

section Path

variable {P : OctParams} {Φ : E → ℝ} {grad : E → E} {fs : ℝ} {x0 u w0 : E} {Kout : Set E}

lemma δp_pos (hG : 0 < P.G) (hD : 0 < P.D) : 0 < δp P := by unfold δp; positivity

lemma τ0_pos (hG : 0 < P.G) : 0 < P.τ0 := by unfold OctParams.τ0; positivity

lemma δp_eq (hD : 0 < P.D) : (P.τ1 - 9 * P.τ0 / 8) / (2 * P.D) = δp P := by
  unfold OctParams.τ1 OctParams.τ0 δp; field_simp; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Item (1) on a state: `y - x_k = β_{k+1} (x_k - x_{k-1})` from the momentum identity. -/
lemma center_sub_x (hγ : 0 < P.γa) {r : RunSt E m}
    (hmom : P.γa • (rz r - rx r) = (wa P.γa (rk r) - P.γa) • (rx r - rxm r)) :
    center P r - rx r = wβ P.γa (rk r + 1) • (rx r - rxm r) := by
  have hA := wA_pos hγ (rk r)
  have ha := wa_succ_pos hγ (rk r)
  have hsq := wa_sq hγ (rk r)
  have hAs : wA P.γa (rk r) = wA P.γa (rk r + 1) - wa P.γa (rk r + 1) := by rw [wA_succ]; ring
  have e1 : center P r - rx r = ((wA P.γa (rk r + 1))⁻¹ * wa P.γa (rk r + 1)) • (rz r - rx r) := by
    rw [center, hAs, sub_smul, smul_add, smul_sub, smul_smul, smul_smul, smul_smul,
      inv_mul_cancel₀ hA.ne', one_smul, smul_sub]
    abel
  have e2 : (wA P.γa (rk r + 1))⁻¹ * wa P.γa (rk r + 1) = (wa P.γa (rk r + 1))⁻¹ * P.γa := by
    field_simp
    nlinarith [hsq]
  rw [e1, e2, mul_smul, hmom, smul_smul, wβ_succ, div_eq_inv_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma center_eq (hγ : 0 < P.γa) (r : RunSt E m) :
    wA P.γa (rk r + 1) • center P r = wA P.γa (rk r) • rx r + wa P.γa (rk r + 1) • rz r := by
  rw [center, smul_smul, mul_inv_cancel₀ (wA_pos hγ (rk r)).ne', one_smul]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The sign lemma at the point of a good peel, in the form of `StepOK.sign`. -/
lemma sign_of_pgood (hG : 0 < P.G) {p : PeelSt E m N} (h : PGood P Φ grad fs x0 u w0 Kout p) :
    ⟪(fspan (re (pr p)))ᗮ.starProjection (pgh p - grad (py p)) + peelPoint P p,
      (fspan (re (pr p)))ᗮ.starProjection (pgh p) + peelPoint P p⟫ ≤ 0 := by
  set S := fspan (re (pr p))
  have hc : -Sᗮ.starProjection (pgh p - grad (py p)) ∈ polyh (pq p) P.τ0 := fun i => h.q_cut i
  have hθ : theta p = -Sᗮ.starProjection (pgh p) := by rw [theta, perp_eq h.core.onfam]
  have hv := inner_sub_cproj_le (projOK_polyh (pq p) (τ0_pos hG).le) (theta p) hc
  rw [← peelPoint, hθ] at hv
  have e1 : Sᗮ.starProjection (pgh p - grad (py p)) + peelPoint P p =
      -(-Sᗮ.starProjection (pgh p - grad (py p)) - peelPoint P p) := by abel
  have e2 : Sᗮ.starProjection (pgh p) + peelPoint P p = -(-Sᗮ.starProjection (pgh p) - peelPoint P p) := by abel
  rw [e1, e2, inner_neg_neg]
  exact hv

omit [MeasurableSpace E] [BorelSpace E] in
lemma theta_mem {p : PeelSt E m N} (h : OnFam (re (pr p))) : theta p ∈ (fspan (re (pr p)))ᗮ :=
  neg_mem (perp_mem h _)

omit [MeasurableSpace E] [BorelSpace E] in
lemma peelPoint_mem (hG : 0 < P.G) {p : PeelSt E m N} (h : PGood P Φ grad fs x0 u w0 Kout p) :
    peelPoint P p ∈ (fspan (re (pr p)))ᗮ :=
  cproj_polyh_mem _ h.q_mem (τ0_pos hG).le (theta_mem h.core.onfam)

omit [MeasurableSpace E] [BorelSpace E] in
/-- `j δ² ≤ |v|² ≤ |ĝ + ξ|²`: the listed points are counted by the step. -/
lemma count_le_g (hG : 0 < P.G) {p : PeelSt E m N} (h : PGood P Φ grad fs x0 u w0 Kout p) :
    (pj p : ℝ) * δp P ^ 2 ≤ ‖pgh p + peelPoint P p‖ ^ 2 := by
  have hξ := peelPoint_mem hG h
  have h1 := norm_v_le (fspan (re (pr p))) (pgh p) hξ
  have h2 := norm_v_eq (fspan (re (pr p))) (pgh p) (peelPoint P p)
  have hθ : theta p = -(fspan (re (pr p)))ᗮ.starProjection (pgh p) := by rw [theta, perp_eq h.core.onfam]
  have := h.count
  rw [hθ, ← h2] at this
  linarith

/-! ### The transitions -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The calls do not enter `RCore`. -/
lemma RCore.setCalls {r : RunSt E m} (h : RCore P Φ fs x0 u w0 r) (c : ℕ) :
    RCore P Φ fs x0 u w0 (((r.1, (rk r, c, rdead r)) : RunSt E m)) :=
  ⟨h.alive, h.k_le, h.onfam, h.slots, h.x0_mem, h.w0_mem, h.dx_mem, h.z_mem, h.mom, h.ninv⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A live state and a stage answer of norm at most `12 R` start a live peel at that state. -/
lemma pr_peelInit {r : RunSt E m} {xb : E} (hr : rdead r = false) (hx : ‖xb‖ ≤ 12 * P.R) :
    pr (peelInit (N := N) P (r, xb)) = r := by
  obtain ⟨c, k, calls, dead⟩ := r
  simp only [rdead] at hr
  subst hr
  simp [peelInit, pr, rk, rcalls, rdead, not_lt.mpr hx]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A good stage starts a good peel. -/
lemma pgood_init (hG : 0 < P.G) (hu : u ∈ Kout) {r : RunSt E m} {xb : E} (hr : RGood P Φ fs x0 u w0 r)
    (hk : rk r < P.K) (hs : SGood P grad Kout (center P r) (fspan (re r)) xb) :
    PGood P Φ grad fs x0 u w0 Kout (peelInit (N := N) P (r, xb)) := by
  have hpr : pr (peelInit (N := N) P (r, xb)) = r := pr_peelInit hr.alive hs.2.2
  have hpy : py (peelInit (N := N) P (r, xb)) = center P r := rfl
  have hgh : pgh (peelInit (N := N) P (r, xb)) = -(P.γ⁻¹ • xb) := rfl
  have hq : pq (peelInit (N := N) P (r, xb)) = fun _ => 0 := rfl
  have hj : pj (peelInit (N := N) P (r, xb)) = 0 := rfl
  have hd : pdone (peelInit (N := N) P (r, xb)) = false := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpr]; exact hr.toRCore
  · rw [hpr]; exact hk
  · rw [hpy, hpr]
  · intro q hq'
    rw [hgh, hpy]
    exact (neg_le_abs _).trans (hs.1 q hq')
  · rw [hgh, hpy]
    exact (le_abs_self _).trans (hs.1 u hu)
  · rw [hgh, hpy, hpr]; exact hs.2.1
  · intro i; rw [hq]; exact zero_mem _
  · intro i; rw [hq]; simp only [inner_zero_right]; exact (τ0_pos hG).le
  · intro i _; rw [hq]
  · rw [hj]; simp only [CharP.cast_eq_zero, zero_mul]; positivity
  · rw [hpr, hd, hj]
    have := hr.calls
    simp only [Bool.false_eq_true, ite_false, add_zero, CharP.cast_eq_zero, zero_mul]
    exact this
  · intro h; rw [hd] at h; exact absurd h Bool.false_ne_true
  · rw [hj]; exact Nat.zero_le _

omit [MeasurableSpace E] [BorelSpace E] in
/-- A stop at a small point keeps the peel good: the residual `⟪ξ, u⟫ ≤ D |ξ| ≤ τ₀/8 ≤ τ₁`. -/
lemma pgood_setDone (hG : 0 < P.G) (hu : ‖u‖ ≤ P.D) {p : PeelSt E m N}
    (h : PGood P Φ grad fs x0 u w0 Kout p) (hdn : pdone p = false)
    (hsmall : P.D * ‖peelPoint P p‖ ≤ P.τ0 / 8) :
    PGood P Φ grad fs x0 u w0 Kout (setDone p) := by
  refine ⟨h.core, h.k_lt, h.y_eq, h.lead, h.comp, h.span, h.q_mem, h.q_cut, h.q_zero, h.count, ?_, ?_, h.j_le⟩
  · have hc := h.calls
    rw [hdn] at hc
    show (rcalls (pr p) : ℝ) * δp P ^ 2 ≤
      (rk (pr p) + if true = true then (1 : ℝ) else 0) * δp P ^ 2 + rs (pr p) + pj p * δp P ^ 2
    simp only [Bool.false_eq_true, ite_false, add_zero, ite_true] at hc ⊢
    have := sq_nonneg (δp P)
    linarith
  · intro _
    show ⟪peelPoint P p, u⟫ ≤ P.τ1
    have h1 : ⟪peelPoint P p, u⟫ ≤ ‖peelPoint P p‖ * ‖u‖ := real_inner_le_norm _ _
    have h2 : ‖peelPoint P p‖ * ‖u‖ ≤ ‖peelPoint P p‖ * P.D := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
    unfold OctParams.τ1
    unfold OctParams.τ0 at hsmall
    linarith

section Hyp

variable (hp : PathHyp Φ grad fs P.γa P.G P.D P.R 0.001 0.0085 P.K x0 u)
include hp

omit [MeasurableSpace E] [BorelSpace E] in
/-- The cap does not fire in a good peel: `c ≤ k + 389939.2 (D/R)² < N_tot` (from `mid_le` and `count_le_g`). -/
lemma calls_lt_of_pgood {p : PeelSt E m N} (h : PGood P Φ grad fs x0 u w0 Kout p) (hdn : pdone p = false) :
    rcalls (pr p) < P.Ntot := by
  have hG := hp.pos_G
  have hD := hp.pos_D
  have hR := hp.pos_R
  have hγ := hp.pos_γa
  have hy : py p - rx (pr p) = wβ P.γa (rk (pr p) + 1) • (rx (pr p) - rxm (pr p)) := by
    rw [h.y_eq]; exact center_sub_x hγ h.core.mom
  have hmid := hp.mid_le h.k_lt (fspan (re (pr p))) h.core.ninv hy h.core.dx_mem (peelPoint_mem hG h)
    (sign_of_pgood hG h) h.span
  have hcnt := count_le_g hG h
  have hc := h.calls
  rw [hdn] at hc
  simp only [Bool.false_eq_true, ite_false, add_zero] at hc
  set X := (P.D / P.R) ^ 2 with hX
  set S := rs (pr p) + ‖pgh p + peelPoint P p‖ ^ 2 with hS
  have hX0 : 0 ≤ X := sq_nonneg _
  -- `S R² ≤ 8.568 G²`
  have hSR : S * P.R ^ 2 ≤ 8.568 * P.G ^ 2 := by
    have e : P.γa / 4 * S * (8 * P.G) = S * P.R ^ 2 := by rw [hp.γa_eq]; field_simp; ring
    have := mul_le_mul_of_nonneg_right hmid (by positivity : (0 : ℝ) ≤ 8 * P.G)
    nlinarith
  have hS' : S ≤ 8.568 * P.G ^ 2 / P.R ^ 2 := by rw [le_div_iff₀ (by positivity)]; exact hSR
  have hδ : 389939.2 * X * δp P ^ 2 = 8.568 * P.G ^ 2 / P.R ^ 2 := by
    rw [hX]; unfold δp; field_simp; ring
  have hδ0 := δp_pos hG hD
  have ht : ((rcalls (pr p) : ℝ) - rk (pr p)) * δp P ^ 2 ≤ 389939.2 * X * δp P ^ 2 := by
    rw [hδ]; nlinarith
  have ht' : (rcalls (pr p) : ℝ) - rk (pr p) ≤ 389939.2 * X := le_of_mul_le_mul_right ht (by positivity)
  have hk : (rk (pr p) : ℝ) + 1 ≤ P.K := by exact_mod_cast h.k_lt
  have hceil := Nat.le_ceil (391000 * X)
  have hN : (P.Ntot : ℝ) = P.K + ⌈391000 * X⌉₊ := by rw [OctParams.Ntot]; push_cast; rfl
  have : (rcalls (pr p) : ℝ) < P.Ntot := by rw [hN]; nlinarith
  exact_mod_cast this

omit [MeasurableSpace E] [BorelSpace E] in
/-- A good answer of the oracle keeps the peel good: a listed point moves the point of the peel by more than `δ`
(`cproj_pythag`, `peel_step_gt`), its normal is cut at `τ₀` (`lead_err_le`, `0.0105 G ≤ τ₀`); a stop has the
residual. -/
lemma pgood_callUpd (hNt : P.Ntot ≤ N) {p : PeelSt E m N} (h : PGood P Φ grad fs x0 u w0 Kout p)
    (hdn : pdone p = false) {o : Bool × E} (ho : OracleGood P u Kout (peelPoint P p) o)
    (hb : o.1 = true → ‖o.2‖ ≤ 2 * P.D ∧ P.τ1 - P.τ0 / 8 < ⟪peelPoint P p, o.2⟫) :
    PGood P Φ grad fs x0 u w0 Kout (callUpd (p, o)) := by
  have hG := hp.pos_G
  have hD := hp.pos_D
  have hτ := τ0_pos hG
  have hc := h.calls
  rw [hdn] at hc
  simp only [Bool.false_eq_true, ite_false, add_zero] at hc
  obtain ⟨b, x⟩ := o
  cases b with
  | false =>
    refine ⟨h.core.setCalls _, h.k_lt, h.y_eq, h.lead, h.comp, h.span, h.q_mem, h.q_cut, h.q_zero, h.count,
      ?_, fun _ => ho.2 rfl, h.j_le.trans (Nat.le_succ _)⟩
    show ((rcalls (pr p) + 1 : ℕ) : ℝ) * δp P ^ 2 ≤
      (rk (pr p) + if true = true then (1 : ℝ) else 0) * δp P ^ 2 + rs (pr p) + pj p * δp P ^ 2
    simp only [ite_true]
    push_cast
    linarith
  | true =>
    obtain ⟨hxn, hxl⟩ := hb rfl
    have hxK : x ∈ Kout := ho.1 rfl
    set S := fspan (re (pr p)) with hSdef
    set e := pgh p - grad (py p) with hedef
    set n := perp (re (pr p)) x with hndef
    set q' : Fin N → E := fun i => if pj p = (i : ℕ) then n else pq p i with hq'def
    have hjN : pj p < N := (h.j_le.trans_lt (calls_lt_of_pgood hp h hdn)).trans_le hNt
    have hn : n = Sᗮ.starProjection x := perp_eq h.core.onfam x
    have hnS : n ∈ Sᗮ := perp_mem h.core.onfam x
    have hnn : ‖n‖ ≤ 2 * P.D := by rw [hn]; exact (norm_starProjection_apply_le _ x).trans hxn
    -- the cut of the new normal
    have hcut_new : ⟪-Sᗮ.starProjection e, n⟫ ≤ P.τ0 := by
      have hm : -Sᗮ.starProjection e ∈ Sᗮ := neg_mem (starProjection_apply_mem _ _)
      rw [hn, inner_starProjection_of_mem Sᗮ hm x]
      have := lead_err_le S (cp := 2) hD (h.lead x hxK) h.span hxn
      unfold OctParams.τ0
      linarith
    -- the step of the point of the peel
    set θ := theta p with hθdef
    set ξ := peelPoint P p with hξdef
    set ξ' := cproj (polyh q' P.τ0) θ with hξ'def
    have hsub : polyh q' P.τ0 ⊆ polyh (pq p) P.τ0 := by
      refine polyh_subset hτ.le fun i => ?_
      by_cases hi : pj p = (i : ℕ)
      · exact Or.inl (h.q_zero i hi.le)
      · exact Or.inr ⟨i, by rw [hq'def]; simp only [ite_eq_right hi]⟩
    have hpy : ‖θ - ξ‖ ^ 2 + ‖ξ' - ξ‖ ^ 2 ≤ ‖θ - ξ'‖ ^ 2 :=
      cproj_pythag (projOK_polyh (pq p) hτ.le) (projOK_polyh q' hτ.le) hsub θ
    have hξ'mem : ξ' ∈ polyh q' P.τ0 := cproj_mem (projOK_polyh q' hτ.le) θ
    have hcut : ⟪ξ', n⟫ ≤ P.τ0 := by
      have := hξ'mem ⟨pj p, hjN⟩
      simpa [hq'def] using this
    have hlead : P.τ1 - P.τ0 / 8 < ⟪ξ, n⟫ := by
      rw [hn, inner_starProjection_of_mem Sᗮ (peelPoint_mem hG h) x]; exact hxl
    have hstep := peel_step_gt (by positivity : (0 : ℝ) < 2 * P.D) hlead hcut hnn
    rw [δp_eq hD] at hstep
    have hδ0 := δp_pos hG hD
    have hsq : δp P ^ 2 ≤ ‖ξ' - ξ‖ ^ 2 := pow_le_pow_left₀ hδ0.le hstep.le 2
    have hcount : (pj p : ℝ) * δp P ^ 2 ≤ ‖θ - ξ‖ ^ 2 := h.count
    refine ⟨h.core.setCalls _, h.k_lt, h.y_eq, h.lead, h.comp, h.span, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      show (if pj p = (i : ℕ) then n else pq p i) ∈ Sᗮ
      split_ifs
      · exact hnS
      · exact h.q_mem i
    · intro i
      show ⟪-Sᗮ.starProjection e, if pj p = (i : ℕ) then n else pq p i⟫ ≤ P.τ0
      split_ifs
      · exact hcut_new
      · exact h.q_cut i
    · intro i hi
      show (if pj p = (i : ℕ) then n else pq p i) = 0
      have hi' : pj p + 1 ≤ (i : ℕ) := hi
      rw [ite_eq_right (by omega)]
      exact h.q_zero i (by omega)
    · show ((pj p + 1 : ℕ) : ℝ) * δp P ^ 2 ≤ ‖θ - ξ'‖ ^ 2
      push_cast
      linarith
    · show ((rcalls (pr p) + 1 : ℕ) : ℝ) * δp P ^ 2 ≤
        (rk (pr p) + if pdone p = true then (1 : ℝ) else 0) * δp P ^ 2 + rs (pr p) + ((pj p + 1 : ℕ) : ℝ) * δp P ^ 2
      rw [hdn]
      simp only [Bool.false_eq_true, ite_false, add_zero]
      push_cast
      linarith
    · intro hd
      have hd' : pdone p = true := hd
      rw [hdn] at hd'
      exact absurd hd' Bool.false_ne_true
    · exact Nat.succ_le_succ h.j_le

omit [MeasurableSpace E] [BorelSpace E] in
/-- A stopped good peel gives a good state at stage `k + 1`, with no abort (`ninv_succ`, `step_norm_le`). -/
lemma rgood_finish (hm : P.K + 2 ≤ m) {p : PeelSt E m N} (h : PGood P Φ grad fs x0 u w0 Kout p)
    (hdn : pdone p = true) :
    RGood P Φ fs x0 u w0 (finish P p) ∧ rk (finish P p) = rk (pr p) + 1 := by
  have hG := hp.pos_G
  have hD := hp.pos_D
  have hR := hp.pos_R
  have hγ := hp.pos_γa
  set r := pr p with hrdef
  set k := rk r with hkdef
  set S := fspan (re r) with hSdef
  set ξ := peelPoint P p with hξdef
  set g := pgh p + ξ with hgdef
  set v := perp (re r) (pgh p) + ξ with hvdef
  have hy : py p - rx r = wβ P.γa (k + 1) • (rx r - rxm r) := by
    rw [h.y_eq]; exact center_sub_x hγ h.core.mom
  have hyeq : wA P.γa (k + 1) • py p = wA P.γa k • rx r + wa P.γa (k + 1) • rz r := by
    rw [h.y_eq]; exact center_eq hγ r
  have hξmem : ξ ∈ Sᗮ := peelPoint_mem hG h
  have hok : StepOK grad P.G P.D 0.001 0.0085 u S (py p) (pgh p) ξ :=
    ⟨sign_of_pgood hG h, h.span, h.comp, h.res hdn⟩
  have hI := hp.ninv_succ h.k_lt S h.core.ninv hy hyeq h.core.dx_mem h.core.z_mem hξmem hok
  have hE := hp.energy_le (Nat.succ_le_of_lt h.k_lt) hI
  have hstepn := hp.step_norm_le hE
  have hs2 : (1 : ℝ) ≤ √2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hfin : finish P p = stepNext P p := by
    rw [finish, ite_eq_right (by rw [h.core.alive]; exact Bool.false_ne_true), ite_eq_right]
    show ¬ 3 * √2 * P.R < ‖py p - P.γa • g - rx r‖
    exact not_lt.mpr (hstepn.trans (by nlinarith))
  rw [hfin]
  refine ⟨?_, rfl⟩
  have hkK : k < P.K := h.k_lt
  have hk2 : k + 2 < m := by omega
  have hslot : re r ⟨k + 2, hk2⟩ = 0 := h.core.slots ⟨k + 2, hk2⟩ le_rfl
  have hre : re (stepNext P p) = gsAdd (re r) ⟨k + 2, hk2⟩ v := gsAddN_eq (re r) hk2 v
  have hspan : fspan (re (stepNext P p)) = S ⊔ (ℝ ∙ v) := by rw [hre, fspan_gsAdd hslot]
  have hg : g ∈ S ⊔ (ℝ ∙ v) := by
    have e1 : g = fproj (re r) (pgh p) + v := by
      rw [hgdef, hvdef, ← add_assoc, fproj_add_perp]
    rw [e1]
    exact add_mem (mem_sup_left (fproj_mem _ _)) (mem_sup_right (mem_span_singleton_self v))
  have hSle : S ≤ S ⊔ (ℝ ∙ v) := le_sup_left
  have hcnt := count_le_g hG h
  have hc := h.calls
  rw [hdn] at hc
  simp only [ite_true] at hc
  refine ⟨⟨rfl, Nat.succ_le_of_lt h.k_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hre]; exact h.core.onfam.gsAdd _ v
  · intro i hi
    show gsAddN (re r) (k + 2) v i = 0
    have hi' : k + 1 + 2 ≤ (i : ℕ) := hi
    simp only [gsAddN]
    rw [ite_eq_right (by omega)]
    exact h.core.slots i (show k + 2 ≤ (i : ℕ) by omega)
  · rw [hspan]; exact hSle h.core.x0_mem
  · rw [hspan]; exact hSle h.core.w0_mem
  · rw [hspan]
    show py p - P.γa • g - rx r ∈ S ⊔ (ℝ ∙ v)
    have e1 : py p - P.γa • g - rx r = (py p - rx r) - P.γa • g := by abel
    rw [e1, hy]
    exact sub_mem (hSle (smul_mem _ _ h.core.dx_mem)) (smul_mem _ _ hg)
  · rw [hspan]
    show rz r - wa P.γa (k + 1) • g ∈ S ⊔ (ℝ ∙ v)
    exact sub_mem (hSle h.core.z_mem) (smul_mem _ _ hg)
  · show P.γa • (rz r - wa P.γa (k + 1) • g - (py p - P.γa • g)) =
      (wa P.γa (k + 1) - P.γa) • (py p - P.γa • g - rx r)
    exact momentum (wa_succ_pos hγ k).ne' (wA_succ k) (by rw [wa_sq hγ k]) hyeq
  · exact hI
  · show (rcalls r : ℝ) * δp P ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * δp P ^ 2 + (rs r + ‖g‖ ^ 2)
    push_cast
    linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The state at the start is good: the span of `x₀` and `w₀` in the slots `0` and `1`. -/
lemma rgood_init (hm : 2 ≤ m) : RGood P Φ fs x0 u w0 (initRun (m := m) w0 x0) := by
  have h0 : (0 : ℕ) < m := by omega
  have h1 : (1 : ℕ) < m := by omega
  have hz : OnFam (fun _ : Fin m => (0 : E)) := ⟨fun _ _ _ => inner_zero_left _, fun _ => Or.inl rfl⟩
  set e1 : Fin m → E := gsAddN (fun _ => 0) 0 x0 with he1
  have he1' : e1 = gsAdd (fun _ => 0) ⟨0, h0⟩ x0 := gsAddN_eq _ h0 x0
  have hspan0 : span0 (m := m) x0 w0 = gsAdd e1 ⟨1, h1⟩ w0 := gsAddN_eq _ h1 w0
  have he1z : e1 ⟨1, h1⟩ = 0 := by rw [he1]; simp [gsAddN]
  have hS : fspan (span0 (m := m) x0 w0) = (fspan (fun _ : Fin m => (0 : E)) ⊔ (ℝ ∙ x0)) ⊔ (ℝ ∙ w0) := by
    rw [hspan0, fspan_gsAdd he1z, he1', fspan_gsAdd rfl]
  have hx0 : x0 ∈ fspan (span0 (m := m) x0 w0) := by
    rw [hS]; exact mem_sup_left (mem_sup_right (mem_span_singleton_self x0))
  refine ⟨⟨rfl, Nat.zero_le _, ?_, ?_, hx0, ?_, ?_, hx0, ?_, hp.ninv_zero⟩, ?_⟩
  · show OnFam (span0 x0 w0)
    rw [hspan0, he1']
    exact (hz.gsAdd _ x0).gsAdd _ w0
  · intro i hi
    have hi' : 2 ≤ (i : ℕ) := hi
    show span0 x0 w0 i = 0
    simp only [span0, gsAddN]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · show w0 ∈ fspan (span0 (m := m) x0 w0)
    rw [hS]; exact mem_sup_right (mem_span_singleton_self w0)
  · show x0 - x0 ∈ fspan (span0 (m := m) x0 w0)
    rw [sub_self]; exact zero_mem _
  · show P.γa • (x0 - x0) = (wa P.γa 0 - P.γa) • (x0 - x0)
    simp only [sub_self, smul_zero]
  · show ((0 : ℕ) : ℝ) * δp P ^ 2 ≤ ((0 : ℕ) : ℝ) * δp P ^ 2 + 0
    simp

end Hyp

end Path

end BcoDim.Oct30.Count
