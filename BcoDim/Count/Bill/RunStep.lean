/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Bill.Run
public import BcoDim.Count.Bill.Stage

/-!
# The run's bill from a failure potential: the steps of a stage and the run

`pot2_solve_le` (the solve), `pot1_stage_le` (the stage's call), `pot0_tilt_le` (the tilt), `pot0_stage_le` (a whole
stage through `liveM_pot_le`), and `runM_ecostN_le_of_fail`: the run's expected bill under every noise of the class
N3 is at most `K (c_T + c_G + c_Vg) + c_Vz z_B + K (c_B + c_Vb) p` when the failure potential starts below `p`.
-/

public section

open MeasureTheory Finset
open scoped RealInnerProductSpace ENNReal
open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Count.Run

/-- The mean of `A + c min(1, f)` under a probability is at most `A + c min(1, ∫ f)`; `f` need not be measurable. -/
private lemma lintegral_add_mul_min_le {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (A c : ℝ≥0∞) (hc : c ≠ ⊤) (f : α → ℝ≥0∞) :
    ∫⁻ x, (A + c * min 1 (f x)) ∂μ ≤ A + c * min 1 (∫⁻ x, f x ∂μ) := by
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul' _ _ hc]
  refine add_le_add le_rfl ?_
  gcongr
  refine le_min ?_ (lintegral_mono fun x => min_le_right _ _)
  calc ∫⁻ x, min 1 (f x) ∂μ ≤ ∫⁻ _, 1 ∂μ := lintegral_mono fun x => min_le_left _ _
    _ = 1 := by rw [lintegral_const, measure_univ, mul_one]

private lemma min_one_eq_one {a : ℝ≥0∞} (h : 1 ≤ a) : min 1 a = 1 := min_eq_left h

section Steps

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {C : CountParams} {B : BillK} {St : Machine E E E} {Tm : Machine E (E × Fam E) E}
  {Sv : Machine E (E × Fam E × E × E) E} {φ Φ : E → ℝ} {grad : E → E} {M : E → ℝ} {gradM : E → E} {fs : ℝ}
  {o u x0 : E} {b : E → ℝ≥0∞} {ρ : ℝ} {F0 F1 F2 : ℕ → RS E → ℝ≥0∞}

attribute [local instance] inhab

omit [BorelSpace E] in
lemma gK_nonneg (H : BillHyp C B St Tm Sv φ Φ grad M gradM fs o u x0 b ρ F0 F1 F2) {k : ℕ} (hk : k ≤ C.K) :
    0 ≤ gK C B k := by
  unfold gK
  have : (k : ℝ) ≤ C.K := by exact_mod_cast hk
  have := H.cT_nonneg; have := H.cG_nonneg; have := H.cVg_nonneg
  exact mul_nonneg (by linarith) (by linarith)

omit [BorelSpace E] in
lemma bK_nonneg (H : BillHyp C B St Tm Sv φ Φ grad M gradM fs o u x0 b ρ F0 F1 F2) {k : ℕ} (hk : k ≤ C.K) :
    0 ≤ bK C B k := by
  unfold bK
  have : (k : ℝ) ≤ C.K := by exact_mod_cast hk
  have := H.cB_nonneg; have := H.cVb_nonneg
  exact mul_nonneg (by linarith) (by linarith)

lemma gK_succ (k : ℕ) : gK C B k = gK C B (k + 1) + (B.cT + B.cG + B.cVg) := by
  unfold gK; push_cast; ring

lemma bK_succ (k : ℕ) : bK C B k = bK C B (k + 1) + (B.cB + B.cVb) := by
  unfold bK; push_cast; ring
omit [MeasurableSpace E] [BorelSpace E] in
lemma pot0_eq {k : ℕ} {s : RS E} (hal : sdead s = false) (hk : sk s < C.K) (h0 : Inv0 C x0 o s)
    (hst : StepOK C x0 s) (hsk : sk s = k) :
    pot0 C B grad M o x0 F0 k s = ENNReal.ofReal (gK C B k) + ENNReal.ofReal (B.cVz * shareK C B grad M o s k) +
      ENNReal.ofReal (bK C B k) * min 1 (F0 k s) := by
  unfold pot0
  rw [ite_eq_right (by simp [hal]; omega), ite_eq_left ⟨h0, hst, hsk⟩]

omit [MeasurableSpace E] [BorelSpace E] in
lemma pot1_eq {k : ℕ} {t : RS E} (h1 : Inv1 C x0 o t) (hst : StepOK C x0 t) (hsk : sk t = k) :
    pot1 C B grad M o x0 F1 k t = ENNReal.ofReal (gK C B k - B.cT) +
      ENNReal.ofReal (B.cVz * shareK C B grad M o t k) + ENNReal.ofReal (bK C B k) * min 1 (F1 k t) := by
  unfold pot1
  rw [ite_eq_left ⟨h1, hst, hsk⟩]

omit [MeasurableSpace E] [BorelSpace E] in
lemma pot2_eq {k : ℕ} {t : RS E} (h2 : Inv2 C x0 o t) (hst : StepOK C x0 t) (hsk : sk t = k) :
    pot2 C B grad M o x0 F2 k t = ENNReal.ofReal (gK C B k - B.cT - B.cG) +
      ENNReal.ofReal (B.cVz * shareK C B grad M o t k) + ENNReal.ofReal (bK C B k - B.cB) * min 1 (F2 k t) := by
  unfold pot2
  rw [ite_eq_right (by simp [h2.inv1.alive]), ite_eq_left ⟨h2, hst, hsk⟩]

omit [BorelSpace E] in
/-- The tilt's call from the start of a live stage. -/
theorem pot0_tilt_le (H : BillHyp C B St Tm Sv φ Φ grad M gradM fs o u x0 b ρ F0 F1 F2) {k : ℕ} (hk : k < C.K)
    {N : NoiseSeq} (hN : N ∈ noiseN3) {s : RS E} (h0 : Inv0 C x0 o s) (hst : StepOK C x0 s)
    (hal : sdead s = false) (hsk : sk s = k) :
    Tm.ecostN N φ b (tiltIn s) + ∫⁻ c, pot1 C B grad M o x0 F1 k (setTilt C (s, c)) ∂(Tm.olawN N φ (tiltIn s)) ≤
      pot0 C B grad M o x0 F0 k s := by
  have hpt : ∀ c, pot1 C B grad M o x0 F1 k (setTilt C (s, c)) =
      (ENNReal.ofReal (gK C B k - B.cT) + ENNReal.ofReal (B.cVz * shareK C B grad M o s k)) +
        ENNReal.ofReal (bK C B k) * min 1 (F1 k (setTilt C (s, c))) := fun c =>
    pot1_eq (inv1_setTilt H.clip h0 hal (hsk ▸ hk) c) (stepOK_setTilt hst c) hsk
  simp_rw [hpt]
  have hint := lintegral_add_mul_min_le (Tm.olawN N φ (tiltIn s))
    (ENNReal.ofReal (gK C B k - B.cT) + ENNReal.ofReal (B.cVz * shareK C B grad M o s k))
    (ENNReal.ofReal (bK C B k)) ENNReal.ofReal_ne_top fun c => F1 k (setTilt C (s, c))
  have hf0 := H.f0 k hk N hN s h0 hst hal hsk
  have htilt : Tm.ecostN N φ b (tiltIn s) ≤ ENNReal.ofReal B.cT := by
    have he : tiltIn s = (o, famOf s) := by rw [tiltIn, h0.o_eq]
    rw [he]
    exact H.tilt N hN (famOf s) ((famOf_spec E).2 s).1
  have hg : 0 ≤ gK C B k - B.cT := by
    have := gK_nonneg H (k := k + 1) hk; rw [gK_succ (k := k)]; have := H.cG_nonneg; have := H.cVg_nonneg
    linarith
  rw [pot0_eq hal (hsk ▸ hk) h0 hst hsk]
  calc Tm.ecostN N φ b (tiltIn s) + ∫⁻ c, ((ENNReal.ofReal (gK C B k - B.cT) +
        ENNReal.ofReal (B.cVz * shareK C B grad M o s k)) + ENNReal.ofReal (bK C B k) * min 1 (F1 k (setTilt C (s, c))))
        ∂(Tm.olawN N φ (tiltIn s))
      ≤ ENNReal.ofReal B.cT + ((ENNReal.ofReal (gK C B k - B.cT) +
        ENNReal.ofReal (B.cVz * shareK C B grad M o s k)) + ENNReal.ofReal (bK C B k) * min 1 (F0 k s)) := by
        gcongr
        exact hint.trans (by gcongr)
    _ = ENNReal.ofReal (gK C B k) + ENNReal.ofReal (B.cVz * shareK C B grad M o s k) +
        ENNReal.ofReal (bK C B k) * min 1 (F0 k s) := by
        rw [← add_assoc, ← add_assoc, ← ENNReal.ofReal_add H.cT_nonneg hg, add_sub_cancel]
omit [BorelSpace E] in
/-- The stage's call after the tilt: `c_G` from the good share at a good centre, `c_B` from the bad share
otherwise, where the failure potential is at least `1`. -/
theorem pot1_stage_le (H : BillHyp C B St Tm Sv φ Φ grad M gradM fs o u x0 b ρ F0 F1 F2) {k : ℕ} (hk : k < C.K)
    {N : NoiseSeq} (hN : N ∈ noiseN3) (t : RS E) :
    St.ecostN N φ b (center C t) +
        ∫⁻ g, pot2 C B grad M o x0 F2 k (setGh C (t, g)) ∂(St.olawN N φ (center C t)) ≤
      pot1 C B grad M o x0 F1 k t := by
  by_cases hI : Inv1 C x0 o t ∧ StepOK C x0 t ∧ sk t = k
  swap
  · have h : pot1 C B grad M o x0 F1 k t = ⊤ := by unfold pot1; rw [ite_eq_right hI]
    rw [h]; exact le_top
  obtain ⟨h1, hst, hsk⟩ := hI
  have hpt : ∀ g, pot2 C B grad M o x0 F2 k (setGh C (t, g)) ≤
      (ENNReal.ofReal (gK C B k - B.cT - B.cG) + ENNReal.ofReal (B.cVz * shareK C B grad M o t k)) +
        ENNReal.ofReal (bK C B k - B.cB) * min 1 (F2 k (setGh C (t, g))) := by
    intro g
    by_cases hg : ‖g‖ ≤ C.amax
    · have hsk' : sk (setGh C (t, g)) = k := by simpa [setGh, hg, sk] using hsk
      have hsh : shareK C B grad M o (setGh C (t, g)) k = shareK C B grad M o t k := by
        simp [shareK, setGh, hg, sh]
      rw [pot2_eq (inv2_setGh h1 hg) (stepOK_setGh hst g) hsk', hsh]
    · have hd : sdead (setGh C (t, g)) = true := (inv0_setGh_abort h1 (not_le.mp hg)).2
      have h0 : pot2 C B grad M o x0 F2 k (setGh C (t, g)) = 0 := by unfold pot2; rw [ite_eq_left hd]
      rw [h0]; exact bot_le
  have hint := (lintegral_mono hpt).trans (lintegral_add_mul_min_le (St.olawN N φ (center C t)) _ _
    ENNReal.ofReal_ne_top fun g => F2 k (setGh C (t, g)))
  have hf1 := H.f1 k hk N hN t h1 hst hsk
  rw [pot1_eq h1 hst hsk]
  have hgk : gK C B k - B.cT - B.cG = gK C B (k + 1) + B.cVg := by rw [gK_succ (k := k)]; ring
  have hbk : bK C B k - B.cB = bK C B (k + 1) + B.cVb := by rw [bK_succ (k := k)]; ring
  have hg1 := gK_nonneg H (k := k + 1) hk
  have hb1 := bK_nonneg H (k := k + 1) hk
  have hgk0 : 0 ≤ gK C B k - B.cT - B.cG := by rw [hgk]; linarith [H.cVg_nonneg]
  have hbk0 : 0 ≤ bK C B k - B.cB := by rw [hbk]; linarith [H.cVb_nonneg]
  by_cases hc : Φ (center C t) - fs ≤ 2 * C.Emax * C.G
  · have hbill := H.stageG N hN (center C t) hc
    calc St.ecostN N φ b (center C t) +
          ∫⁻ g, pot2 C B grad M o x0 F2 k (setGh C (t, g)) ∂(St.olawN N φ (center C t))
        ≤ ENNReal.ofReal B.cG + ((ENNReal.ofReal (gK C B k - B.cT - B.cG) +
            ENNReal.ofReal (B.cVz * shareK C B grad M o t k)) +
            ENNReal.ofReal (bK C B k - B.cB) * min 1 (F1 k t)) := add_le_add hbill (hint.trans (by gcongr))
      _ = (ENNReal.ofReal B.cG + ENNReal.ofReal (gK C B k - B.cT - B.cG)) +
            ENNReal.ofReal (B.cVz * shareK C B grad M o t k) +
            ENNReal.ofReal (bK C B k - B.cB) * min 1 (F1 k t) := by ring
      _ ≤ ENNReal.ofReal (gK C B k - B.cT) + ENNReal.ofReal (B.cVz * shareK C B grad M o t k) +
            ENNReal.ofReal (bK C B k) * min 1 (F1 k t) := by
          rw [← ENNReal.ofReal_add H.cG_nonneg hgk0]
          gcongr
          · exact le_of_eq (by ring)
          · linarith [H.cB_nonneg]
  · have h1F := H.c1 k hk t h1 hst hsk hc
    have hball : ‖center C t - x0‖ ≤ ρ := by
      have hc0 := norm_center_sub_x0_le H.γa_pos h1.inv0 h1.alive hst H.R_nonneg
      have hk1 : ((sk t : ℝ) + 1) ≤ C.K := by rw [hsk]; exact_mod_cast hk
      have hK : (0 : ℝ) ≤ C.K := Nat.cast_nonneg _
      nlinarith [H.R_nonneg, H.ρ_ge]
    have hbill := H.stageB N hN (center C t) hball
    rw [min_one_eq_one h1F]
    calc St.ecostN N φ b (center C t) +
          ∫⁻ g, pot2 C B grad M o x0 F2 k (setGh C (t, g)) ∂(St.olawN N φ (center C t))
        ≤ ENNReal.ofReal B.cB + ((ENNReal.ofReal (gK C B k - B.cT - B.cG) +
            ENNReal.ofReal (B.cVz * shareK C B grad M o t k)) +
            ENNReal.ofReal (bK C B k - B.cB) * min 1 (∫⁻ g, F2 k (setGh C (t, g)) ∂(St.olawN N φ (center C t)))) :=
          add_le_add hbill hint
      _ ≤ ENNReal.ofReal B.cB + ((ENNReal.ofReal (gK C B k - B.cT - B.cG) +
            ENNReal.ofReal (B.cVz * shareK C B grad M o t k)) + ENNReal.ofReal (bK C B k - B.cB) * 1) := by
          gcongr; exact min_le_left _ _
      _ = (ENNReal.ofReal (gK C B k - B.cT - B.cG) + ENNReal.ofReal (B.cVz * shareK C B grad M o t k)) +
            (ENNReal.ofReal B.cB + ENNReal.ofReal (bK C B k - B.cB)) * 1 := by ring
      _ ≤ ENNReal.ofReal (gK C B k - B.cT) + ENNReal.ofReal (B.cVz * shareK C B grad M o t k) +
            ENNReal.ofReal (bK C B k) * 1 := by
          rw [← ENNReal.ofReal_add H.cB_nonneg hbk0, add_sub_cancel]
          exact add_le_add (add_le_add (ENNReal.ofReal_le_ofReal (by linarith [H.cG_nonneg])) le_rfl) le_rfl
omit [MeasurableSpace E] [BorelSpace E] in
/-- The potential at the start of the next stage after the solve's step: `0` once the run stops; otherwise the step
did not abort, the index is `k + 1`, and the sign terms' sum has grown by `(Z_k)₊`. -/
lemma pot0_stepUpd_le {k : ℕ} {t : RS E} (h2 : Inv2 C x0 o t) (hst : StepOK C x0 t) (hsk : sk t = k) (w : E) :
    pot0 C B grad M o x0 F0 (k + 1) (stepUpd C (t, w)) ≤
      (ENNReal.ofReal (gK C B (k + 1)) +
        ENNReal.ofReal (B.cVz * (shareK C B grad M o t k - max (zPre C grad M o t) 0))) +
      ENNReal.ofReal (bK C B (k + 1)) * min 1 (F0 (k + 1) (stepUpd C (t, w))) := by
  have h0' := inv0_stepUpd h2 w
  have hst' := stepOK_stepUpd h2.inv1.inv0 hst w
  by_cases hs : sdead (stepUpd C (t, w)) = true ∨ C.K ≤ sk (stepUpd C (t, w))
  · have h : pot0 C B grad M o x0 F0 (k + 1) (stepUpd C (t, w)) = 0 := by unfold pot0; rw [ite_eq_left hs]
    rw [h]; exact bot_le
  · have hal' : sdead (stepUpd C (t, w)) = false := by simpa using (not_or.mp hs).1
    have hlt : sk (stepUpd C (t, w)) < C.K := Nat.lt_of_not_le (not_or.mp hs).2
    have hadv : ‖stepX C (t, w) - sx t‖ ≤ C.R0 * √C.Emax := by
      by_contra hne
      have he : stepUpd C (t, w) = abortRec t (recOf C (t, w)) := by simp [stepUpd, hne]
      rw [he] at hal'
      simp [abortRec, sdead] at hal'
    have hsk' : sk (stepUpd C (t, w)) = k + 1 := by
      have he : stepUpd C (t, w) = advance C (t, w) := by simp [stepUpd, hadv]
      rw [he, ← hsk]; rfl
    have hshare : shareK C B grad M o (stepUpd C (t, w)) (k + 1) =
        shareK C B grad M o t k - max (zPre C grad M o t) 0 := by
      unfold shareK
      rw [← hsk', zSum_stepUpd_advance hadv, hsk]
      ring
    rw [pot0_eq hal' hlt h0' hst' hsk', hshare]

omit [MeasurableSpace E] [BorelSpace E] in
lemma solveIn_eq {t : RS E} (h0 : Inv0 C x0 o t) :
    solveIn t = (o, famOf t, -(fspan (famOf t))ᗮ.starProjection (sg t), sc t) := by
  rw [solveIn, h0.o_eq, (famOf_spec E).1 5 (famOf t) ((famOf_spec E).2 t).1 (sg t)]

/-- The solve after the stage: `c_Vg + c_Vz (Z_k)₊` from the good shares when its input is good, `c_Vb` from the bad
share otherwise, where the failure potential is at least `1`. -/
theorem pot2_solve_le (H : BillHyp C B St Tm Sv φ Φ grad M gradM fs o u x0 b ρ F0 F1 F2) (hφ : Measurable φ)
    (hb : Measurable b) {k : ℕ} (hk : k < C.K) {N : NoiseSeq} (hN : N ∈ noiseN3) (t : RS E) :
    (solveQ C Sv).ecostN N φ b t +
        ∫⁻ s', pot0 C B grad M o x0 F0 (k + 1) s' ∂((solveQ C Sv).olawN N φ t) ≤
      pot2 C B grad M o x0 F2 k t := by
  by_cases hd : sdead t = true
  · have h0 : pot0 C B grad M o x0 F0 (k + 1) t = 0 := by unfold pot0; rw [ite_eq_left (Or.inl hd)]
    have h2 : pot2 C B grad M o x0 F2 k t = 0 := by unfold pot2; rw [ite_eq_left hd]
    rw [h2]
    exact (solveQ_pot_dead C Sv hφ hb _ N hd).trans h0.le
  have hal : sdead t = false := by simpa using hd
  by_cases hI : Inv2 C x0 o t ∧ StepOK C x0 t ∧ sk t = k
  swap
  · have h : pot2 C B grad M o x0 F2 k t = ⊤ := by unfold pot2; rw [ite_eq_right hd, ite_eq_right hI]
    rw [h]; exact le_top
  obtain ⟨h2, hst, hsk⟩ := hI
  refine (solveQ_pot_live C Sv hφ hb _ N hal).trans ?_
  have hint := (lintegral_mono fun w => pot0_stepUpd_le (B := B) (grad := grad) (M := M) (F0 := F0) h2 hst hsk w).trans
    (lintegral_add_mul_min_le (Sv.olawN N φ (solveIn t)) _ _ ENNReal.ofReal_ne_top
      fun w => F0 (k + 1) (stepUpd C (t, w)))
  have hf2 := H.f2 k hk N hN t h2 hst hsk
  rw [pot2_eq h2 hst hsk]
  have hfam : OnFam (famOf t) := ((famOf_spec E).2 t).1
  have hin := solveIn_eq h2.inv1.inv0
  have hgk : gK C B k - B.cT - B.cG = gK C B (k + 1) + B.cVg := by rw [gK_succ (k := k)]; ring
  have hbk : bK C B k - B.cB = bK C B (k + 1) + B.cVb := by rw [bK_succ (k := k)]; ring
  have hg1 := gK_nonneg H (k := k + 1) hk
  have hb1 := bK_nonneg H (k := k + 1) hk
  have hZp : 0 ≤ max (zPre C grad M o t) 0 := le_max_right _ _
  rw [hgk, hbk]
  by_cases hgood : GoodPre C B.zB Φ grad M gradM fs o u t
  · obtain ⟨hcen, hok, htilt, hfit⟩ := hgood
    have hbill : Sv.ecostN N φ b (solveIn t) ≤
        ENNReal.ofReal (B.cVg + B.cVz * max (zPre C grad M o t) 0) := by
      rw [hin]
      exact H.solveG N hN (famOf t) (sc t) (center C t) (sg t) hfam h2.inv1.c_mem h2.inv1.c_le hcen hok htilt
    have hsh : 0 ≤ shareK C B grad M o t k - max (zPre C grad M o t) 0 := by
      unfold shareK; rw [← hsk]; linarith
    have hz1 : 0 ≤ B.cVz * max (zPre C grad M o t) 0 := mul_nonneg H.cVz_nonneg hZp
    have hz2 : 0 ≤ B.cVz * (shareK C B grad M o t k - max (zPre C grad M o t) 0) := mul_nonneg H.cVz_nonneg hsh
    calc Sv.ecostN N φ b (solveIn t) +
          ∫⁻ w, pot0 C B grad M o x0 F0 (k + 1) (stepUpd C (t, w)) ∂(Sv.olawN N φ (solveIn t))
        ≤ ENNReal.ofReal (B.cVg + B.cVz * max (zPre C grad M o t) 0) +
          ((ENNReal.ofReal (gK C B (k + 1)) +
            ENNReal.ofReal (B.cVz * (shareK C B grad M o t k - max (zPre C grad M o t) 0))) +
            ENNReal.ofReal (bK C B (k + 1)) * min 1 (F2 k t)) := add_le_add hbill (hint.trans (by gcongr))
      _ = (ENNReal.ofReal (B.cVg + B.cVz * max (zPre C grad M o t) 0) + ENNReal.ofReal (gK C B (k + 1)) +
            ENNReal.ofReal (B.cVz * (shareK C B grad M o t k - max (zPre C grad M o t) 0))) +
            ENNReal.ofReal (bK C B (k + 1)) * min 1 (F2 k t) := by ring
      _ ≤ (ENNReal.ofReal (gK C B (k + 1) + B.cVg) + ENNReal.ofReal (B.cVz * shareK C B grad M o t k)) +
            ENNReal.ofReal (bK C B (k + 1) + B.cVb) * min 1 (F2 k t) := by
          refine add_le_add ?_ (by gcongr; linarith [H.cVb_nonneg])
          rw [← ENNReal.ofReal_add (add_nonneg H.cVg_nonneg hz1) hg1,
            ← ENNReal.ofReal_add (add_nonneg (add_nonneg H.cVg_nonneg hz1) hg1) hz2]
          refine (ENNReal.ofReal_le_ofReal (le_of_eq ?_)).trans ENNReal.ofReal_add_le
          ring
  · have h2F := H.c2 k hk t h2 hst hsk hgood
    have hadm : -(fspan (famOf t))ᗮ.starProjection (sg t) ∈ (fspan (famOf t))ᗮ :=
      Submodule.neg_mem _ (Submodule.starProjection_apply_mem _ _)
    have hnorm : ‖-(fspan (famOf t))ᗮ.starProjection (sg t)‖ ≤ C.amax := by
      rw [norm_neg]; exact (Submodule.norm_starProjection_apply_le _ _).trans h2.g_le
    have hbill : Sv.ecostN N φ b (solveIn t) ≤ ENNReal.ofReal B.cVb := by
      rw [hin]
      exact H.solveB N hN (famOf t) _ (sc t) hfam hadm hnorm h2.inv1.c_mem h2.inv1.c_le
    rw [min_one_eq_one h2F]
    have hsh : B.cVz * (shareK C B grad M o t k - max (zPre C grad M o t) 0) ≤
        B.cVz * shareK C B grad M o t k := mul_le_mul_of_nonneg_left (by linarith) H.cVz_nonneg
    calc Sv.ecostN N φ b (solveIn t) +
          ∫⁻ w, pot0 C B grad M o x0 F0 (k + 1) (stepUpd C (t, w)) ∂(Sv.olawN N φ (solveIn t))
        ≤ ENNReal.ofReal B.cVb +
          ((ENNReal.ofReal (gK C B (k + 1)) +
            ENNReal.ofReal (B.cVz * (shareK C B grad M o t k - max (zPre C grad M o t) 0))) +
            ENNReal.ofReal (bK C B (k + 1)) * 1) := add_le_add hbill (hint.trans (by gcongr; exact min_le_left _ _))
      _ = (ENNReal.ofReal (gK C B (k + 1)) +
            ENNReal.ofReal (B.cVz * (shareK C B grad M o t k - max (zPre C grad M o t) 0))) +
            (ENNReal.ofReal (bK C B (k + 1)) + ENNReal.ofReal B.cVb) * 1 := by ring
      _ ≤ (ENNReal.ofReal (gK C B (k + 1) + B.cVg) + ENNReal.ofReal (B.cVz * shareK C B grad M o t k)) +
            ENNReal.ofReal (bK C B (k + 1) + B.cVb) * 1 := by
          rw [← ENNReal.ofReal_add hb1 H.cVb_nonneg]
          exact add_le_add (add_le_add (ENNReal.ofReal_le_ofReal (by linarith [H.cVg_nonneg]))
            (ENNReal.ofReal_le_ofReal hsh)) le_rfl
/-- A whole stage: skipped once the run has stopped, otherwise the tilt, the stage and the solve through `pot1` and
`pot2`. -/
theorem pot0_stage_le (H : BillHyp C B St Tm Sv φ Φ grad M gradM fs o u x0 b ρ F0 F1 F2) (hφ : Measurable φ)
    (hb : Measurable b) {j : ℕ} (hj : j < C.K) {N : NoiseSeq} (hN : N ∈ noiseN3) (s : RS E) :
    (stageM C St Tm Sv).ecostN N φ b s +
        ∫⁻ s', pot0 C B grad M o x0 F0 (j + 1) s' ∂((stageM C St Tm Sv).olawN N φ s) ≤
      pot0 C B grad M o x0 F0 j s := by
  by_cases hs : sdead s = true ∨ C.K ≤ sk s
  · have h1 : pot0 C B grad M o x0 F0 (j + 1) s = 0 := by unfold pot0; rw [ite_eq_left hs]
    have h0 : pot0 C B grad M o x0 F0 j s = 0 := by unfold pot0; rw [ite_eq_left hs]
    rw [h0]
    exact (stageM_pot_skip C St Tm Sv hφ hb _ N hs).trans h1.le
  by_cases hI : Inv0 C x0 o s ∧ StepOK C x0 s ∧ sk s = j
  swap
  · have h : pot0 C B grad M o x0 F0 j s = ⊤ := by unfold pot0; rw [ite_eq_right hs, ite_eq_right hI]
    rw [h]; exact le_top
  obtain ⟨h0, hst, hsk⟩ := hI
  have hal : sdead s = false := by simpa using (not_or.mp hs).1
  rw [stageM_pot_live C St Tm Sv hφ hb _ N hs]
  exact (liveM_pot_le C St Tm Sv hφ hb (Ψ₁ := pot1 C B grad M o x0 F1 j) (Ψ₂ := pot2 C B grad M o x0 F2 j)
    (fun N' hN' t => pot2_solve_le H hφ hb hj hN' t) (fun N' hN' t => pot1_stage_le H hj hN' t) hN s).trans
    (pot0_tilt_le H hj hN h0 hst hal hsk)

/-- The run's expected bill from a failure potential that starts below `p`: at most
`K (c_T + c_G + c_Vg) + c_Vz z_B + K (c_B + c_Vb) p` under every noise of the class N3. -/
theorem runM_ecostN_le_of_fail (H : BillHyp C B St Tm Sv φ Φ grad M gradM fs o u x0 b ρ F0 F1 F2)
    (hφ : Measurable φ) (hb : Measurable b) {p : ℝ} (hp : 0 ≤ p) (hinit : F0 0 (init (x0, o)) ≤ ENNReal.ofReal p)
    {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (runM C St Tm Sv).ecostN N φ b (x0, o) ≤
      ENNReal.ofReal (C.K * (B.cT + B.cG + B.cVg) + B.cVz * B.zB + C.K * (B.cB + B.cVb) * p) := by
  refine (runM_ecostN_le C St Tm Sv hφ hb (Ψ := pot0 C B grad M o x0 F0)
    (fun j hj N' hN' s => pot0_stage_le H hφ hb hj hN' s) hN x0 o).trans ?_
  have hsk0 : sk (init (x0, o)) = 0 := rfl
  have hT := H.cT_nonneg; have hG := H.cG_nonneg; have hVg := H.cVg_nonneg
  have hBb := H.cB_nonneg; have hVb := H.cVb_nonneg
  have hK : (0 : ℝ) ≤ C.K := Nat.cast_nonneg _
  have hg : 0 ≤ (C.K : ℝ) * (B.cT + B.cG + B.cVg) := mul_nonneg hK (by linarith)
  have hz : 0 ≤ B.cVz * B.zB := mul_nonneg H.cVz_nonneg H.zB_nonneg
  have hbp : 0 ≤ (C.K : ℝ) * (B.cB + B.cVb) * p := mul_nonneg (mul_nonneg hK (by linarith)) hp
  by_cases hs : sdead (init (x0, o)) = true ∨ C.K ≤ sk (init (x0, o))
  · have h : pot0 C B grad M o x0 F0 0 (init (x0, o)) = 0 := by unfold pot0; rw [ite_eq_left hs]
    rw [h]; exact bot_le
  have hlt : sk (init (x0, o)) < C.K := Nat.lt_of_not_le (not_or.mp hs).2
  have hst : StepOK C x0 (init (x0, o)) := fun j hj => absurd hj (by rw [hsk0]; exact Nat.not_lt_zero j)
  rw [pot0_eq (by rfl) hlt (inv0_init x0 o) hst hsk0]
  have hsh : shareK C B grad M o (init (x0, o)) 0 = B.zB := by simp [shareK, zSum]
  have hg0 : gK C B 0 = C.K * (B.cT + B.cG + B.cVg) := by simp [gK]
  have hb0 : bK C B 0 = C.K * (B.cB + B.cVb) := by simp [bK]
  rw [hsh, hg0, hb0, ENNReal.ofReal_add (add_nonneg hg hz) hbp, ENNReal.ofReal_add hg hz,
    ENNReal.ofReal_mul (mul_nonneg hK (by linarith))]
  gcongr
  exact (min_le_right _ _).trans hinit

end Steps

end BcoDim.Count.Run
