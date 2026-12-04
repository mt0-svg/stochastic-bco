/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.StochApprox.DescentPot
public import BcoDim.Lib.StochApprox.DescentArith
public import BcoDim.Lib.StochApprox.LowerIntegral
public import BcoDim.Lib.StochApprox.Recur
public import BcoDim.Lib.StochApprox.SpecDescentN
public import BcoDim.Lib.StochApprox.StrongMin

/-!
# Theorem F.5 of the paper as a machine

`descentSpecN : DescentSpecN`. On one admissible input, the chains of `DescentPot.lean` bound, under the law `L m` of
the state after `m` steps, the mean excess `E_u = E e_{u+1}` of each round after it and the mean squared start distance
`D_u = E ‖c u - x*_u‖²` before it: `T E_u ≤ μ t₀ D_u + σ² ∑ τ` (the excess chain), `D_0 ≤ 2Δ/λ` and
`D_u ≤ 2 E_{u-1}/(λ (2^u - 1))` (Lemma F.4 of the paper on every path of the run, `BcoDim.Lib.RecurSpec`). These are the
hypotheses of `DescentRateSpec`; the output's gradient, level and distance are bounded on every path by Lemma F.4 of the
paper in the errors `e_t`, whose means under the final law are at most `E_{t-1}` (the later rounds keep the centres),
and Jensen for the square root gives items 1 to 3 of `DescentItemsSpec`; the bill chain gives item 4. The potentials are
`⊤` off the run's states; a measurable function gated by them has the same mean as the function itself, since the mean
of the gate alone is `0` under every `L m`.
-/

@[expose] public section

open MeasureTheory BcoDim.Lib.Bandit BcoDim.Lib.Bandit.Machine
open scoped RealInnerProductSpace ENNReal

namespace BcoDim.Lib.Descent

lemma le_gate (p : Prop) (r : ℝ≥0∞) : r ≤ gate p r := by
  classical
  unfold gate
  split_ifs
  · exact le_rfl
  · exact le_top

lemma lintegral_dirac_le' {α : Type*} [MeasurableSpace α] (a : α) (f : α → ℝ≥0∞) :
    ∫⁻ y, f y ∂(Measure.dirac a) ≤ f a := by
  obtain ⟨h, hm, hle, heq⟩ := exists_measurable_le_lintegral_eq (Measure.dirac a) f
  rw [heq, lintegral_dirac' a hm]
  exact hle a

lemma measurable_cen {ι E : Type} [MeasurableSpace ι] [MeasurableSpace E] :
    Measurable fun y : DState ι E => y.2.2.2 :=
  measurable_snd.comp (measurable_snd.comp measurable_snd)

variable {X ι E : Type} [MeasurableSpace X] [Inhabited X] [MeasurableSpace ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Setting

variable (K : Setting X ι E) {N : NoiseSeq}

lemma continuous_Φ (u : ℕ) : Continuous fun p : (ℕ → E) × E => K.Φ u p.1 p.2 :=
  (recurReg_continuous E K.F K.lam u K.F_cont).1

lemma continuous_Φs (u : ℕ) : Continuous (K.Φs u) :=
  (K.continuous_Φ u).comp (continuous_id.prodMk (K.xs_cont u).1)

lemma continuous_e (u : ℕ) : Continuous (K.e u) :=
  ((K.continuous_Φ u).comp (continuous_id.prodMk (continuous_apply (u + 1)))).sub (K.continuous_Φs u)

lemma continuous_D (u : ℕ) : Continuous (K.D u) :=
  (((continuous_apply u).sub (K.xs_cont u).1).norm).pow 2

lemma L_zero : K.L N 0 = Measure.dirac K.y0 := by
  unfold L
  exact olawN_pure _ _

/-- The mean of the gate alone is `0` under the law after every number of steps. -/
lemma lintegral_gate_zero (hN : N ∈ K.C) (m : ℕ) : ∫⁻ y, K.Pfz (fun _ => 0) y ∂(K.L N m) = 0 := by
  have h := K.pfz_chain hN (fun _ => 0) (t := 0) (fun _ _ _ => rfl) (a := 0) (by simp) m
  rw [zero_add, K.L_zero] at h
  refine le_antisymm (h.trans ((lintegral_dirac_le' _ _).trans ?_)) zero_le
  unfold Pfz
  rw [gate_of_pos K.good_y0]

/-- A measurable function gated by the run's states has the mean of the function. -/
lemma lintegral_gate (hN : N ∈ K.C) (m : ℕ) {h : DState ι E → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y, gate (K.good y) (h y) ∂(K.L N m) = ∫⁻ y, h y ∂(K.L N m) := by
  refine le_antisymm ?_ (lintegral_mono fun y => le_gate _ _)
  calc ∫⁻ y, gate (K.good y) (h y) ∂(K.L N m)
      ≤ ∫⁻ y, (K.Pfz (fun _ => 0) y + h y) ∂(K.L N m) := by
        refine lintegral_mono fun y => ?_
        unfold Pfz
        by_cases hy : K.good y
        · rw [gate_of_pos hy, gate_of_pos hy, zero_add]
        · rw [gate_of_neg hy, gate_of_neg hy, top_add]
    _ = ∫⁻ y, h y ∂(K.L N m) := by
        rw [lintegral_add_right _ hh, K.lintegral_gate_zero hN m, zero_add]

/-- A bound on the run's states, gated, bounds the mean. -/
lemma lintegral_le_of_good (hN : N ∈ K.C) (m : ℕ) {f h : DState ι E → ℝ≥0∞} (hh : Measurable h)
    (hfh : ∀ y, K.good y → f y ≤ h y) : ∫⁻ y, f y ∂(K.L N m) ≤ ∫⁻ y, h y ∂(K.L N m) := by
  rw [← K.lintegral_gate hN m hh]
  refine lintegral_mono fun y => ?_
  by_cases hy : K.good y
  · rw [gate_of_pos hy]; exact hfh y hy
  · rw [gate_of_neg hy]; exact le_top


/-! ### Lemma F.4 of the paper on the run's paths -/

lemma recurErr_eq (c : ℕ → E) (u : ℕ) : recurErr K.F K.lam c (fun r => K.xs r c) (u + 1) = K.e u c := by
  simp [recurErr, Setting.e, Setting.Φ, Setting.Φs]

lemma recur_hΔ (c : ℕ → E) (hc0 : c 0 = K.x0) (y : E) : K.F (c 0) - K.F y ≤ K.Δ := by
  rw [hc0]; linarith [K.hFl y, K.hx0]

/-- The start of the first round is within `(2Δ/λ)^{1/2}` of the first minimiser. -/
lemma D_zero_le (c : ℕ → E) (hc0 : c 0 = K.x0) : K.D 0 c ≤ 2 * K.Δ / K.lam := by
  obtain ⟨hlo, hhi⟩ := recurReg_bounds E K.F K.g K.β K.lam c 0 K.hlow K.hup
  have h := strong_min_growth E (K.Φ 0 c) (recurGrad K.g K.lam c 0) (K.lam * (2 ^ (0 + 1) - 1))
    (K.β + K.lam * (2 ^ (0 + 1) - 1)) (K.xs 0 c) hlo hhi (K.xs_min 0 c) (c 0)
  have hΦ0 : K.Φ 0 c (c 0) = K.F K.x0 := by simp [Setting.Φ, recurReg, hc0]
  have hs := K.Fl_le_Φs 0 c
  have hl := K.hlam
  have hx := K.hx0
  unfold Setting.Φs at hs
  rw [hΦ0] at h
  unfold Setting.D
  rw [le_div_iff₀ hl]
  norm_num at h
  nlinarith

/-- The start of round `u + 2` is within `(2 e_{u+1}/(λ (2^{u+1} - 1)))^{1/2}` of the minimiser of that round. -/
lemma D_succ_le (c : ℕ → E) (hc0 : c 0 = K.x0) (u : ℕ) :
    K.D (u + 1) c ≤ 2 * K.e u c / (K.lam * (2 ^ (u + 1) - 1)) := by
  obtain ⟨h1, -, h3, -, -, -⟩ := recur_bounds E K.F K.g K.β K.lam K.Δ c (fun r => K.xs r c) K.hβ0 K.hlam K.hlow
    K.hup (K.recur_hΔ c hc0) (fun r y => K.xs_min r c y)
  have ha := h1 (u + 1) (by omega)
  have hb := h3 (u + 1) (by omega)
  simp only [Nat.add_sub_cancel] at ha hb
  rw [K.recurErr_eq] at hb
  have hpos : 0 < K.lam * (2 ^ (u + 1) - 1) := by have := K.mu_pos u; unfold mu at this; exact this
  have hnn : 0 ≤ 2 * K.e u c / (K.lam * (2 ^ (u + 1) - 1)) := div_nonneg (by linarith [K.e_nonneg u c]) hpos.le
  unfold Setting.D
  rw [norm_sub_rev]
  calc ‖K.xs (u + 1) c - c (u + 1)‖ ^ 2 ≤ (Real.sqrt (2 * K.e u c / (K.lam * (2 ^ (u + 1) - 1)))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (ha.trans hb) 2
    _ = _ := Real.sq_sqrt hnn

/-! ### The rounds in mean -/

instance (N : NoiseSeq) (m : ℕ) : IsProbabilityMeasure (K.L N m) := by
  unfold L; infer_instance

/-- The mean excess of round `u + 1`, under the law after it. -/
noncomputable def EX (N : NoiseSeq) (u : ℕ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (K.e u y.2.2.2) ∂(K.L N (u * K.T + K.T))

/-- The mean squared distance of the start of round `u + 1` to its minimiser, under the law before it. -/
noncomputable def DX (N : NoiseSeq) (u : ℕ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (K.D u y.2.2.2) ∂(K.L N (u * K.T))

lemma measurable_ofReal_comp {f : (ℕ → E) → ℝ} (hf : Continuous f) :
    Measurable fun y : DState ι E => ENNReal.ofReal (f y.2.2.2) :=
  ENNReal.measurable_ofReal.comp (hf.measurable.comp measurable_cen)

/-- The excess chain in mean: `T E_u ≤ μ t₀ D_u + σ² ∑_{l ≤ T} τ_l`. -/
lemma EX_le (hN : N ∈ K.C) (u : ℕ) :
    ENNReal.ofReal K.T * K.EX N u ≤ ENNReal.ofReal (mu K.lam (u + 1) * toff K.lam K.β (u + 1)) * K.DX N u +
      ENNReal.ofReal (K.σ2 * ∑ l ∈ Finset.Icc 1 K.T, tau K.lam K.β (u + 1) (l : ℝ)) := by
  have h := K.pex_chain hN u
  simp_rw [K.Pex_end, K.Pex_start] at h
  have ha : 0 ≤ mu K.lam (u + 1) * toff K.lam K.β (u + 1) := by have := K.mu_pos u; positivity
  have hb : 0 ≤ K.σ2 * ∑ l ∈ Finset.Icc 1 K.T, tau K.lam K.β (u + 1) (l : ℝ) :=
    mul_nonneg K.hσ (Finset.sum_nonneg fun l _ => K.tau_nonneg u _ (Nat.cast_nonneg _))
  have hmD := measurable_ofReal_comp (ι := ι) (K.continuous_D u)
  have hme := measurable_ofReal_comp (ι := ι) (K.continuous_e u)
  have hc : Continuous fun c : ℕ → E => K.D u c * (mu K.lam (u + 1) * toff K.lam K.β (u + 1)) +
      K.σ2 * ∑ l ∈ Finset.Icc 1 K.T, tau K.lam K.β (u + 1) (l : ℝ) :=
    ((K.continuous_D u).mul continuous_const).add continuous_const
  rw [K.lintegral_gate hN _ (measurable_ofReal_comp (ι := ι) hc)] at h
  have hL : ENNReal.ofReal K.T * K.EX N u ≤
      ∫⁻ y, gate (K.good y) (ENNReal.ofReal (K.T * K.e u y.2.2.2)) ∂(K.L N (u * K.T + K.T)) := by
    unfold EX
    rw [← lintegral_const_mul _ hme]
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact le_gate _ _
  refine hL.trans (h.trans (le_of_eq ?_))
  unfold DX
  have hpt : ∀ y : DState ι E, ENNReal.ofReal (K.D u y.2.2.2 * (mu K.lam (u + 1) * toff K.lam K.β (u + 1)) +
      K.σ2 * ∑ l ∈ Finset.Icc 1 K.T, tau K.lam K.β (u + 1) (l : ℝ)) =
      ENNReal.ofReal (mu K.lam (u + 1) * toff K.lam K.β (u + 1)) * ENNReal.ofReal (K.D u y.2.2.2) +
        ENNReal.ofReal (K.σ2 * ∑ l ∈ Finset.Icc 1 K.T, tau K.lam K.β (u + 1) (l : ℝ)) := fun y => by
    have hD : 0 ≤ K.D u y.2.2.2 := sq_nonneg _
    rw [ENNReal.ofReal_add (mul_nonneg hD ha) hb, mul_comm, ENNReal.ofReal_mul ha]
  simp_rw [hpt]
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hmD, lintegral_const, measure_univ, mul_one]

/-- The first start: `D_0 ≤ 2Δ/λ`. -/
lemma DX_zero_le (hN : N ∈ K.C) : K.DX N 0 ≤ ENNReal.ofReal (2 * K.Δ / K.lam) := by
  unfold DX
  refine (K.lintegral_le_of_good hN _ (h := fun _ => ENNReal.ofReal (2 * K.Δ / K.lam)) measurable_const
    fun y hy => ENNReal.ofReal_le_ofReal (K.D_zero_le y.2.2.2 hy.2)).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- The later starts: `D_{u+1} ≤ 2 E_u/(λ (2^{u+1} - 1))`. -/
lemma DX_succ_le (hN : N ∈ K.C) (u : ℕ) :
    K.DX N (u + 1) ≤ ENNReal.ofReal (2 / (K.lam * (2 ^ (u + 1) - 1))) * K.EX N u := by
  have hpos : 0 < K.lam * (2 ^ (u + 1) - 1) := by have := K.mu_pos u; unfold mu at this; exact this
  have hme := measurable_ofReal_comp (ι := ι) (K.continuous_e u)
  unfold DX EX
  rw [Nat.succ_mul, ← lintegral_const_mul _ hme]
  refine K.lintegral_le_of_good hN _ (hme.const_mul _) fun y hy => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((K.D_succ_le y.2.2.2 hy.2 u).trans (le_of_eq ?_))
  ring

lemma EX_DX_ne_top (hN : N ∈ K.C) : ∀ u, K.DX N u ≠ ⊤ ∧ K.EX N u ≠ ⊤ := by
  have hEX : ∀ u, K.DX N u ≠ ⊤ → K.EX N u ≠ ⊤ := fun u hD => by
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal K.T := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by exact_mod_cast K.hT)
    refine ne_top_of_le_ne_top ?_ ((le_mul_of_one_le_left zero_le h1).trans (K.EX_le hN u))
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD, ENNReal.ofReal_ne_top⟩
  intro u
  induction u with
  | zero =>
    have hD : K.DX N 0 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (K.DX_zero_le hN)
    exact ⟨hD, hEX 0 hD⟩
  | succ u ih =>
    have hD : K.DX N (u + 1) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ih.2) (K.DX_succ_le hN u)
    exact ⟨hD, hEX (u + 1) hD⟩

/-! ### The rounds on reals -/

/-- The mean excess of round `t`, on reals. -/
noncomputable def Er (N : NoiseSeq) (t : ℕ) : ℝ := (K.EX N (t - 1)).toReal

/-- The mean squared start distance of round `t`, on reals. -/
noncomputable def DS (N : NoiseSeq) (t : ℕ) : ℝ := (K.DX N (t - 1)).toReal

lemma Δ_nonneg : 0 ≤ K.Δ := by linarith [K.hFl K.x0, K.hx0]

lemma mu_eq (u : ℕ) : mu K.lam (u + 1) = K.lam * (2 ^ (u + 1) - 1) := rfl

lemma sum_tau_le (u : ℕ) :
    ∑ l ∈ Finset.Icc 1 K.T, tau K.lam K.β (u + 1) (l : ℝ) ≤ Real.log (1 + K.T) / mu K.lam (u + 1) :=
  step_sum_le_log (mu K.lam (u + 1)) (toff K.lam K.β (u + 1)) K.T (K.mu_pos u) (K.toff_ge u).2.1

/-- The excess chain on reals: `T E_t ≤ (2β + 3μ_t) D_t + σ²/μ_t log(1 + T)`. -/
lemma round_real (hN : N ∈ K.C) (u : ℕ) :
    (K.T : ℝ) * K.Er N (u + 1) ≤ (2 * K.β + 3 * (K.lam * (2 ^ (u + 1) - 1))) * K.DS N (u + 1) +
      K.σ2 / (K.lam * (2 ^ (u + 1) - 1)) * Real.log (1 + K.T) := by
  obtain ⟨hD, -⟩ := K.EX_DX_ne_top hN u
  have hμ := K.mu_pos u
  obtain ⟨-, -, ht2⟩ := K.toff_ge u
  have ha : 0 ≤ mu K.lam (u + 1) * toff K.lam K.β (u + 1) := by positivity
  have hb : 0 ≤ K.σ2 * ∑ l ∈ Finset.Icc 1 K.T, tau K.lam K.β (u + 1) (l : ℝ) :=
    mul_nonneg K.hσ (Finset.sum_nonneg fun l _ => K.tau_nonneg u _ (Nat.cast_nonneg _))
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD,
    ENNReal.ofReal_ne_top⟩) (K.EX_le hN u)
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _), ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb] at h
  simp only [Er, DS, Nat.add_sub_cancel]
  have hDS : 0 ≤ (K.DX N u).toReal := ENNReal.toReal_nonneg
  have hsum := K.sum_tau_le u
  rw [← K.mu_eq]
  refine h.trans ?_
  have h1 : mu K.lam (u + 1) * toff K.lam K.β (u + 1) * (K.DX N u).toReal ≤
      (2 * K.β + 3 * mu K.lam (u + 1)) * (K.DX N u).toReal := mul_le_mul_of_nonneg_right ht2 hDS
  have h2 : K.σ2 * ∑ l ∈ Finset.Icc 1 K.T, tau K.lam K.β (u + 1) (l : ℝ) ≤
      K.σ2 / mu K.lam (u + 1) * Real.log (1 + K.T) := by
    calc K.σ2 * ∑ l ∈ Finset.Icc 1 K.T, tau K.lam K.β (u + 1) (l : ℝ)
        ≤ K.σ2 * (Real.log (1 + K.T) / mu K.lam (u + 1)) := mul_le_mul_of_nonneg_left hsum K.hσ
      _ = K.σ2 / mu K.lam (u + 1) * Real.log (1 + K.T) := by ring
  linarith

lemma DS_one_le (hN : N ∈ K.C) : K.DS N 1 ≤ 2 * K.Δ / K.lam := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (K.DX_zero_le hN)
  rw [ENNReal.toReal_ofReal (div_nonneg (by linarith [K.Δ_nonneg]) K.hlam.le)] at h
  exact h

lemma DS_succ_le (hN : N ∈ K.C) (u : ℕ) :
    K.DS N (u + 2) ≤ 2 * K.Er N (u + 1) / (K.lam * (2 ^ (u + 1) - 1)) := by
  obtain ⟨-, hE⟩ := K.EX_DX_ne_top hN u
  have hpos : 0 < K.lam * (2 ^ (u + 1) - 1) := K.mu_pos u
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE) (K.DX_succ_le hN u)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
  simp only [Er, DS, Nat.add_sub_cancel, show u + 2 - 1 = u + 1 by omega]
  refine h.trans (le_of_eq ?_)
  ring

/-! ### Means under a later law -/

lemma round_end_le {u m : ℕ} (h : u + 1 ≤ m) : u * K.T + K.T ≤ m * K.T :=
  calc u * K.T + K.T = (u + 1) * K.T := by ring
    _ ≤ m * K.T := Nat.mul_le_mul_right _ h

/-- The excess of round `u + 1` keeps its mean under every later law: the later rounds keep the centres. -/
lemma lintegral_e_le (hN : N ∈ K.C) (u : ℕ) {m : ℕ} (hm : u * K.T + K.T ≤ m) :
    ∫⁻ y, ENNReal.ofReal (K.e u y.2.2.2) ∂(K.L N m) ≤ K.EX N u := by
  have hme := measurable_ofReal_comp (ι := ι) (K.continuous_e u)
  have h := K.pfz_chain hN (fun c => ENNReal.ofReal (K.e u c)) (t := u + 1)
    (fun c c' hcc => by rw [K.e_congr hcc]) (a := u * K.T + K.T) (le_of_eq (by ring)) (m - (u * K.T + K.T))
  rw [Nat.add_sub_cancel' hm] at h
  unfold Pfz at h
  rw [K.lintegral_gate hN _ hme, K.lintegral_gate hN _ hme] at h
  exact h

lemma lintegral_mul_e_le (hN : N ∈ K.C) (u : ℕ) {m : ℕ} (hm : u * K.T + K.T ≤ m) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ y, ENNReal.ofReal (a * K.e u y.2.2.2) ∂(K.L N m) ≤ ENNReal.ofReal (a * (K.EX N u).toReal) := by
  have hme := measurable_ofReal_comp (ι := ι) (K.continuous_e u)
  simp_rw [ENNReal.ofReal_mul ha]
  rw [lintegral_const_mul _ hme, ENNReal.ofReal_toReal (K.EX_DX_ne_top hN u).2]
  gcongr
  exact K.lintegral_e_le hN u hm

lemma lintegral_sqrt_le (m : ℕ) {h : DState ι E → ℝ} (h0 : ∀ y, 0 ≤ h y) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ∫⁻ y, ENNReal.ofReal (h y) ∂(K.L N m) ≤ ENNReal.ofReal r) :
    ∫⁻ y, ENNReal.ofReal (Real.sqrt (h y)) ∂(K.L N m) ≤ ENNReal.ofReal (Real.sqrt r) := by
  have hp : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal (Real.sqrt x) = ENNReal.ofReal x ^ (1 / 2 : ℝ) := fun x hx => by
    rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hx (by norm_num)]
  rw [hp r hr0, lintegral_congr fun y => hp _ (h0 y)]
  exact (lintegral_rpow_half_le _ (K.L N m) _).trans (ENNReal.rpow_le_rpow hr (by norm_num))

lemma lintegral_sqrt_e_le (hN : N ∈ K.C) (u : ℕ) {m : ℕ} (hm : u * K.T + K.T ≤ m) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ y, ENNReal.ofReal (Real.sqrt (a * K.e u y.2.2.2)) ∂(K.L N m) ≤
      ENNReal.ofReal (Real.sqrt (a * (K.EX N u).toReal)) :=
  K.lintegral_sqrt_le m (fun _ => mul_nonneg ha (K.e_nonneg u _)) (mul_nonneg ha ENNReal.toReal_nonneg)
    (K.lintegral_mul_e_le hN u hm ha)

/-- A function bounded on the run's states by `a₀ + w ∑ h_t + w' h'` has at most the mean `a₀ + w ∑ r_t + w' r'`. -/
lemma lintegral_comb_le (hN : N ∈ K.C) (m : ℕ) {Fv : DState ι E → ℝ≥0∞} (s : Finset ℕ)
    (h : ℕ → DState ι E → ℝ) (h' : DState ι E → ℝ) (r : ℕ → ℝ) {r' a0 w w' : ℝ} (ha0 : 0 ≤ a0) (hw : 0 ≤ w)
    (hw' : 0 ≤ w') (hm : ∀ t ∈ s, Measurable (h t)) (hm' : Measurable h') (h0 : ∀ t ∈ s, ∀ y, 0 ≤ h t y)
    (h0' : ∀ y, 0 ≤ h' y) (hr0 : ∀ t ∈ s, 0 ≤ r t) (hr0' : 0 ≤ r')
    (hr : ∀ t ∈ s, ∫⁻ y, ENNReal.ofReal (h t y) ∂(K.L N m) ≤ ENNReal.ofReal (r t))
    (hr' : ∫⁻ y, ENNReal.ofReal (h' y) ∂(K.L N m) ≤ ENNReal.ofReal r')
    (hf : ∀ y, K.good y → Fv y ≤ ENNReal.ofReal (a0 + w * ∑ t ∈ s, h t y + w' * h' y)) :
    ∫⁻ y, Fv y ∂(K.L N m) ≤ ENNReal.ofReal (a0 + w * ∑ t ∈ s, r t + w' * r') := by
  have hms : Measurable fun y => ∑ t ∈ s, ENNReal.ofReal (h t y) :=
    Finset.measurable_sum _ fun t ht => (hm t ht).ennreal_ofReal
  have hm2 : Measurable fun y => ENNReal.ofReal w' * ENNReal.ofReal (h' y) :=
    (hm'.ennreal_ofReal).const_mul _
  have hmeas : Measurable fun y => ENNReal.ofReal a0 + ENNReal.ofReal w * ∑ t ∈ s, ENNReal.ofReal (h t y) +
      ENNReal.ofReal w' * ENNReal.ofReal (h' y) := (measurable_const.add (hms.const_mul _)).add hm2
  have hsplit : ∀ (v : ℕ → ℝ) (v' : ℝ), (∀ t ∈ s, 0 ≤ v t) → 0 ≤ v' →
      ENNReal.ofReal (a0 + w * ∑ t ∈ s, v t + w' * v') =
        ENNReal.ofReal a0 + ENNReal.ofReal w * ∑ t ∈ s, ENNReal.ofReal (v t) + ENNReal.ofReal w' * ENNReal.ofReal v' :=
    fun v v' hv hv' => by
      rw [ENNReal.ofReal_add (add_nonneg ha0 (mul_nonneg hw (Finset.sum_nonneg hv))) (mul_nonneg hw' hv'),
        ENNReal.ofReal_add ha0 (mul_nonneg hw (Finset.sum_nonneg hv)), ENNReal.ofReal_mul hw, ENNReal.ofReal_mul hw',
        ENNReal.ofReal_sum_of_nonneg hv]
  refine (K.lintegral_le_of_good hN m hmeas fun y hy => (hf y hy).trans
    (le_of_eq (hsplit (fun t => h t y) (h' y) (fun t ht => h0 t ht y) (h0' y)))).trans ?_
  rw [hsplit r r' hr0 hr0', lintegral_add_right _ hm2, lintegral_add_left measurable_const, lintegral_const,
    measure_univ, mul_one, lintegral_const_mul _ hms, lintegral_const_mul _ (hm'.ennreal_ofReal),
    lintegral_finsetSum _ fun t ht => (hm t ht).ennreal_ofReal]
  gcongr with t ht
  exact hr t ht

/-! ### The output on the run's paths -/

lemma recurErr_eq' (c : ℕ → E) {t : ℕ} (ht : 1 ≤ t) :
    recurErr K.F K.lam c (fun r => K.xs r c) t = K.e (t - 1) c := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact K.recurErr_eq c u

lemma sum_recurErr (c : ℕ → E) (S : ℕ) (f : ℕ → ℝ → ℝ) :
    ∑ t ∈ Finset.Icc 1 S, f t (recurErr K.F K.lam c (fun r => K.xs r c) t) =
      ∑ t ∈ Finset.Icc 1 S, f t (K.e (t - 1) c) :=
  Finset.sum_congr rfl fun t ht => by rw [K.recurErr_eq' c (Finset.mem_Icc.1 ht).1]

/-- Item 1 of Lemma F.4 of the paper on a path of the run. -/
lemma grad_path (c : ℕ → E) (hc0 : c 0 = K.x0) (S : ℕ) :
    ‖K.g (c (S + 1))‖ ≤ Real.sqrt (2 * K.lam * K.Δ) +
      6 * ∑ t ∈ Finset.Icc 1 S, Real.sqrt (K.lam * 2 ^ t * K.e (t - 1) c) +
      2 * Real.sqrt (2 * (K.β + K.lam * (2 ^ (S + 1) - 1)) * K.e S c) := by
  obtain ⟨-, -, -, h4, -, -⟩ := recur_bounds E K.F K.g K.β K.lam K.Δ c (fun r => K.xs r c) K.hβ0 K.hlam K.hlow
    K.hup (K.recur_hΔ c hc0) (fun r y => K.xs_min r c y)
  have h := h4 S
  rw [K.recurErr_eq c S, K.sum_recurErr c S (fun t x => Real.sqrt (K.lam * 2 ^ t * x))] at h
  exact h

/-- The optimum of round `u + 1` on a path of the run: `Φ*_u - Fl ≤ Δ + ∑_{k ≤ u} e_k`. -/
lemma Φs_path (c : ℕ → E) (hc0 : c 0 = K.x0) (u : ℕ) :
    K.Φs u c - K.Fl ≤ K.Δ + ∑ k ∈ Finset.Icc 1 u, K.e (k - 1) c := by
  obtain ⟨-, -, -, -, h5, -⟩ := recur_bounds E K.F K.g K.β K.lam K.Δ c (fun r => K.xs r c) K.hβ0 K.hlam K.hlow
    K.hup (K.recur_hΔ c hc0) (fun r y => K.xs_min r c y)
  have h := h5 u
  rw [K.sum_recurErr c u (fun _ x => x), hc0] at h
  have h' : K.Φs u c = recurReg K.F K.lam c u (K.xs u c) := rfl
  linarith [K.hx0]

/-- Item 2 of Lemma F.4 of the paper on a path of the run. -/
lemma level_path (c : ℕ → E) (hc0 : c 0 = K.x0) (S : ℕ) :
    K.F (c (S + 1)) - K.Fl ≤ K.Δ + 1 * ∑ t ∈ Finset.Icc 1 S, K.e (t - 1) c + 1 * K.e S c := by
  have h1 := K.F_le_Φ S c (c (S + 1))
  have h2 : K.Φ S c (c (S + 1)) = K.Φs S c + K.e S c := by unfold Setting.e; ring
  linarith [K.Φs_path c hc0 S]

/-- Item 3 of Lemma F.4 of the paper on a path of the run. -/
lemma dist_path (c : ℕ → E) (hc0 : c 0 = K.x0) (S : ℕ) :
    ‖c (S + 1) - K.x0‖ ≤ Real.sqrt (2 * K.Δ / K.lam) +
      2 * ∑ t ∈ Finset.Icc 1 S, Real.sqrt (2 / (K.lam * (2 ^ t - 1)) * K.e (t - 1) c) +
      1 * Real.sqrt (2 / (K.lam * (2 ^ (S + 1) - 1)) * K.e S c) := by
  obtain ⟨-, -, h3, -, -, h6⟩ := recur_bounds E K.F K.g K.β K.lam K.Δ c (fun r => K.xs r c) K.hβ0 K.hlam K.hlow
    K.hup (K.recur_hΔ c hc0) (fun r y => K.xs_min r c y)
  have h := h6 S
  rw [hc0, K.recurErr_eq c S] at h
  have hs : ∑ t ∈ Finset.Icc 1 S, ‖c t - K.xs (t - 1) c‖ ≤
      ∑ t ∈ Finset.Icc 1 S, Real.sqrt (2 / (K.lam * (2 ^ t - 1)) * K.e (t - 1) c) :=
    Finset.sum_le_sum fun t ht => by
      have h' := h3 t (Finset.mem_Icc.1 ht).1
      rw [K.recurErr_eq' c (Finset.mem_Icc.1 ht).1] at h'
      rw [div_mul_eq_mul_div]
      exact h'
  rw [div_mul_eq_mul_div 2 _ (K.e S c)]
  linarith

/-! ### The bill -/

/-- The bound of the bill of round `t`, per unit of `κ`, on reals. -/
noncomputable def Bill (N : NoiseSeq) (t : ℕ) : ℝ :=
  (2 * K.β + 3 * (K.lam * (2 ^ t - 1))) * K.DS N t + K.σ2 / (K.lam * (2 ^ t - 1)) * Real.log (1 + K.T) +
    K.T * (K.Δ + ∑ k ∈ Finset.Icc 1 (t - 1), K.Er N k)

lemma log_nonneg : 0 ≤ Real.log (1 + K.T) :=
  Real.log_nonneg (by have : (0 : ℝ) ≤ K.T := Nat.cast_nonneg _; linarith)

lemma Bill_nonneg (t : ℕ) : 0 ≤ K.Bill N t := by
  have h2 : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
  have hd : 0 ≤ K.lam * (2 ^ t - 1) := mul_nonneg K.hlam.le (by linarith)
  have hE : 0 ≤ ∑ k ∈ Finset.Icc 1 (t - 1), K.Er N k := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hD : 0 ≤ K.DS N t := ENNReal.toReal_nonneg
  have h1 : 0 ≤ (2 * K.β + 3 * (K.lam * (2 ^ t - 1))) * K.DS N t := mul_nonneg (by linarith [K.hβ0]) hD
  have h3 : 0 ≤ K.σ2 / (K.lam * (2 ^ t - 1)) * Real.log (1 + K.T) := mul_nonneg (div_nonneg K.hσ hd) K.log_nonneg
  have h4 : 0 ≤ (K.T : ℝ) * (K.Δ + ∑ k ∈ Finset.Icc 1 (t - 1), K.Er N k) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg K.Δ_nonneg hE)
  unfold Bill
  linarith

/-- The bill of round `u + 1` in mean: at most `κ` times its bound on reals. -/
lemma round_bill_le (hN : N ∈ K.C) (u : ℕ) :
    ∫⁻ y, K.Pb u (u * K.T) y ∂(K.L N (u * K.T)) ≤ ENNReal.ofReal (K.κ * K.Bill N (u + 1)) := by
  have hμ := K.mu_pos u
  obtain ⟨-, -, ht2⟩ := K.toff_ge u
  have hsum := K.sum_tau_le u
  have hT0 : (0 : ℝ) ≤ K.T := Nat.cast_nonneg _
  have hc := K.hκ
  refine (K.lintegral_comb_le hN (u * K.T) (Finset.Icc 1 u) (fun k y => K.e (k - 1) y.2.2.2)
    (fun y => K.D u y.2.2.2) (K.Er N) (r' := K.DS N (u + 1))
    (a0 := K.κ * (K.σ2 / mu K.lam (u + 1) * Real.log (1 + K.T) + K.T * K.Δ)) (w := K.κ * K.T)
    (w' := K.κ * (2 * K.β + 3 * mu K.lam (u + 1)))
    (mul_nonneg hc (add_nonneg (mul_nonneg (div_nonneg K.hσ hμ.le) K.log_nonneg) (mul_nonneg hT0 K.Δ_nonneg)))
    (mul_nonneg hc hT0) (mul_nonneg hc (by linarith [K.hβ0]))
    (fun k _ => (K.continuous_e (k - 1)).measurable.comp measurable_cen)
    ((K.continuous_D u).measurable.comp measurable_cen) (fun _ _ _ => K.e_nonneg _ _) (fun _ => sq_nonneg _)
    (fun _ _ => ENNReal.toReal_nonneg) ENNReal.toReal_nonneg ?_ ?_ ?_).trans (le_of_eq ?_)
  · intro k hk
    have hk' := Finset.mem_Icc.1 hk
    rw [Er, ENNReal.ofReal_toReal (K.EX_DX_ne_top hN _).2]
    exact K.lintegral_e_le hN (k - 1) (K.round_end_le (by omega))
  · rw [DS, Nat.add_sub_cancel, ENNReal.ofReal_toReal (K.EX_DX_ne_top hN u).1]
    exact le_rfl
  · intro y hy
    rw [K.Pb_start, gate_of_pos hy]
    refine ENNReal.ofReal_le_ofReal ?_
    have hD0 : 0 ≤ K.D u y.2.2.2 := sq_nonneg _
    have e1 : K.D u y.2.2.2 * (mu K.lam (u + 1) * toff K.lam K.β (u + 1)) ≤
        (2 * K.β + 3 * mu K.lam (u + 1)) * K.D u y.2.2.2 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right ht2 hD0
    have e2 : K.σ2 * ∑ l ∈ Finset.Icc 1 K.T, tau K.lam K.β (u + 1) (l : ℝ) ≤
        K.σ2 * (Real.log (1 + K.T) / mu K.lam (u + 1)) := mul_le_mul_of_nonneg_left hsum K.hσ
    have e3 : (K.T : ℝ) * (K.Φs u y.2.2.2 - K.Fl) ≤ K.T * (K.Δ + ∑ k ∈ Finset.Icc 1 u, K.e (k - 1) y.2.2.2) :=
      mul_le_mul_of_nonneg_left (K.Φs_path y.2.2.2 hy.2 u) hT0
    have e4 : K.D u y.2.2.2 * (mu K.lam (u + 1) * toff K.lam K.β (u + 1)) +
        K.σ2 * ∑ l ∈ Finset.Icc 1 K.T, tau K.lam K.β (u + 1) (l : ℝ) + K.T * (K.Φs u y.2.2.2 - K.Fl) ≤
        (2 * K.β + 3 * mu K.lam (u + 1)) * K.D u y.2.2.2 + K.σ2 * (Real.log (1 + K.T) / mu K.lam (u + 1)) +
          K.T * (K.Δ + ∑ k ∈ Finset.Icc 1 u, K.e (k - 1) y.2.2.2) := by linarith
    refine (mul_le_mul_of_nonneg_left e4 hc).trans (le_of_eq ?_)
    ring
  · congr 1
    unfold Bill
    rw [Nat.add_sub_cancel, ← K.mu_eq]
    ring

/-- The bill of the first `n` rounds: at most `κ ∑_{t ≤ n}` of the rounds' bounds. -/
lemma bill_total (hN : N ∈ K.C) (n : ℕ) :
    (seqM K.R (n * K.T)).ecostN N K.φ K.b K.y0 ≤ ENNReal.ofReal (K.κ * ∑ t ∈ Finset.Icc 1 n, K.Bill N t) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    show (pure (X := X) id measurable_id).ecostN N K.φ K.b K.y0 ≤ _
    rw [ecostN_pure]
    exact zero_le
  | succ n ih =>
    rw [show (n + 1) * K.T = n * K.T + K.T by ring]
    refine (K.pb_chain hN n).trans ?_
    rw [Finset.sum_Icc_succ_top (by omega), mul_add,
      ENNReal.ofReal_add (mul_nonneg K.hκ (Finset.sum_nonneg fun t _ => K.Bill_nonneg t))
        (mul_nonneg K.hκ (K.Bill_nonneg _))]
    exact add_le_add ih (K.round_bill_le hN n)

/-! ### The descent machine -/

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma measurable_out (S : ℕ) : Measurable fun y : DState ι E => y.2.2.2 (S + 1) :=
  (measurable_pi_apply (S + 1)).comp measurable_cen

lemma descent_olawN (S : ℕ) : (descent K.Or K.lam K.β S K.T).olawN N K.φ (K.i, K.x0) =
    (K.L N ((S + 1) * K.T)).map fun y => y.2.2.2 (S + 1) := by
  ext A hA
  rw [Measure.map_apply (measurable_out S) hA]
  unfold descent
  rw [olawN_pure_andThen K.hφ _ _ _ hA, olawN_andThen_pure K.hφ _ _ _ hA]
  rfl

lemma descent_ecostN (S : ℕ) : (descent K.Or K.lam K.β S K.T).ecostN N K.φ K.b (K.i, K.x0) =
    (seqM K.R ((S + 1) * K.T)).ecostN N K.φ K.b K.y0 := by
  unfold descent
  rw [ecostN_pure_andThen K.hφ K.hb, ecostN_andThen_pure K.hφ K.hb]
  rfl

/-- Theorem F.5 of the paper on one admissible input. -/
theorem output_le (hN : N ∈ K.C) (S : ℕ) {η : ℝ} (hη : 0 < η) (hΔ : 0 < K.Δ) (hlamη : K.lam = η ^ 2 / (8 * K.Δ))
    (hβS : K.β / K.lam ≤ 2 ^ S) (hS : 1 ≤ S)
    (hTst : 2304 * (S : ℝ) ^ 2 * (K.σ2 / η ^ 2) * Real.log (1 + K.T) +
      23168 * (S : ℝ) ^ 2 * (K.β * K.Δ / η ^ 2) + 2560 ≤ K.T) :
    ∫⁻ y, ENNReal.ofReal ‖K.g y‖ ∂((descent K.Or K.lam K.β S K.T).olawN N K.φ (K.i, K.x0)) ≤
        ENNReal.ofReal (7 / 8 * η) ∧
      ∫⁻ y, ENNReal.ofReal (K.F y - K.Fl) ∂((descent K.Or K.lam K.β S K.T).olawN N K.φ (K.i, K.x0)) ≤
        ENNReal.ofReal (103 / 100 * K.Δ) ∧
      ∫⁻ y, ENNReal.ofReal ‖y - K.x0‖ ∂((descent K.Or K.lam K.β S K.T).olawN N K.φ (K.i, K.x0)) ≤
        ENNReal.ofReal (6 * K.Δ / η) ∧
      (descent K.Or K.lam K.β S K.T).ecostN N K.φ K.b (K.i, K.x0) ≤
        ENNReal.ofReal (K.κ * (103 / 100 * (S + 1) * K.T * K.Δ)) := by
  have hround : ∀ t ∈ Finset.Icc 1 (S + 1), (K.T : ℝ) * K.Er N t ≤
      (2 * K.β + 3 * (K.lam * (2 ^ t - 1))) * K.DS N t + K.σ2 / (K.lam * (2 ^ t - 1)) * Real.log (1 + K.T) := by
    intro t ht
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by have := (Finset.mem_Icc.1 ht).1; omega⟩
    exact K.round_real hN u
  have hsucc : ∀ t ∈ Finset.Icc 2 (S + 1), K.DS N t ≤ 2 * K.Er N (t - 1) / (K.lam * (2 ^ (t - 1) - 1)) := by
    intro t ht
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 2 := ⟨t - 2, by have := (Finset.mem_Icc.1 ht).1; omega⟩
    rw [show u + 2 - 1 = u + 1 by omega]
    exact K.DS_succ_le hN u
  obtain ⟨hC1, hC2⟩ := descent_rate_of_rounds η K.Δ K.lam K.β K.σ2 S K.T (K.Er N) (K.DS N) hη hΔ hlamη K.hβ hβS hS
    K.hσ hTst hround (K.DS_one_le hN) hsucc
  obtain ⟨i1, i2, i3, i4⟩ := descent_items_of_rate η K.Δ K.lam K.β K.σ2 S K.T (K.Er N) (K.DS N) hη hΔ hlamη K.hβ
    hβS hS K.hσ hTst (K.DS_one_le hN) hsucc hC1 hC2
  have hm : ∀ t ∈ Finset.Icc 1 S, (t - 1) * K.T + K.T ≤ (S + 1) * K.T := fun t ht =>
    K.round_end_le (by have := Finset.mem_Icc.1 ht; omega)
  have hmS : S * K.T + K.T ≤ (S + 1) * K.T := K.round_end_le le_rfl
  have hl := K.hlam
  have hpow : ∀ t : ℕ, 1 ≤ t → 0 < K.lam * (2 ^ t - 1) := fun t ht => by
    have h2 : (2 : ℝ) ≤ 2 ^ t :=
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) ht
    exact mul_pos hl (by linarith)
  have hmE : ∀ (a : ℝ) (u : ℕ), Measurable fun y : DState ι E => Real.sqrt (a * K.e u y.2.2.2) := fun a u =>
    (Real.continuous_sqrt.comp (continuous_const.mul (K.continuous_e u))).measurable.comp measurable_cen
  have hEr : ∀ t, ENNReal.ofReal (K.Er N t) = K.EX N (t - 1) := fun t =>
    ENNReal.ofReal_toReal (K.EX_DX_ne_top hN _).2
  rw [K.descent_olawN S, K.descent_ecostN S]
  have hout := (measurable_out (ι := ι) (E := E) S).aemeasurable (μ := K.L N ((S + 1) * K.T))
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (lintegral_map_le _ hout).trans ((K.lintegral_comb_le hN _ (Finset.Icc 1 S)
      (fun t y => Real.sqrt (K.lam * 2 ^ t * K.e (t - 1) y.2.2.2))
      (fun y => Real.sqrt (2 * (K.β + K.lam * (2 ^ (S + 1) - 1)) * K.e S y.2.2.2))
      (fun t => Real.sqrt (K.lam * 2 ^ t * K.Er N t))
      (r' := Real.sqrt (2 * (K.β + K.lam * (2 ^ (S + 1) - 1)) * K.Er N (S + 1)))
      (a0 := Real.sqrt (2 * K.lam * K.Δ)) (w := 6) (w' := 2) (Real.sqrt_nonneg _) (by norm_num) (by norm_num)
      (fun t _ => hmE _ _) (hmE _ _) (fun _ _ _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
      (fun _ _ => Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (fun t ht => K.lintegral_sqrt_e_le hN (t - 1) (hm t ht) (mul_nonneg hl.le (by positivity)))
      (K.lintegral_sqrt_e_le hN S hmS (mul_nonneg (by norm_num) (add_nonneg K.hβ0 (hpow _ (by omega)).le)))
      (fun y hy => ENNReal.ofReal_le_ofReal (K.grad_path y.2.2.2 hy.2 S))).trans (ENNReal.ofReal_le_ofReal i1))
  · refine (lintegral_map_le _ hout).trans ((K.lintegral_comb_le hN _ (Finset.Icc 1 S)
      (fun t y => K.e (t - 1) y.2.2.2) (fun y => K.e S y.2.2.2) (K.Er N) (r' := K.Er N (S + 1))
      (a0 := K.Δ) (w := 1) (w' := 1) hΔ.le (by norm_num) (by norm_num)
      (fun t _ => (K.continuous_e _).measurable.comp measurable_cen) ((K.continuous_e _).measurable.comp measurable_cen)
      (fun _ _ _ => K.e_nonneg _ _) (fun _ => K.e_nonneg _ _) (fun _ _ => ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
      (fun t ht => (K.lintegral_e_le hN (t - 1) (hm t ht)).trans_eq (hEr t).symm)
      ((K.lintegral_e_le hN S hmS).trans_eq (hEr (S + 1)).symm)
      (fun y hy => ENNReal.ofReal_le_ofReal (K.level_path y.2.2.2 hy.2 S))).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [Finset.sum_Icc_succ_top (by omega)] at i2
    linarith
  · refine (lintegral_map_le _ hout).trans ((K.lintegral_comb_le hN _ (Finset.Icc 1 S)
      (fun t y => Real.sqrt (2 / (K.lam * (2 ^ t - 1)) * K.e (t - 1) y.2.2.2))
      (fun y => Real.sqrt (2 / (K.lam * (2 ^ (S + 1) - 1)) * K.e S y.2.2.2))
      (fun t => Real.sqrt (2 / (K.lam * (2 ^ t - 1)) * K.Er N t))
      (r' := Real.sqrt (2 / (K.lam * (2 ^ (S + 1) - 1)) * K.Er N (S + 1)))
      (a0 := Real.sqrt (2 * K.Δ / K.lam)) (w := 2) (w' := 1) (Real.sqrt_nonneg _) (by norm_num) (by norm_num)
      (fun t _ => hmE _ _) (hmE _ _) (fun _ _ _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
      (fun _ _ => Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (fun t ht => K.lintegral_sqrt_e_le hN (t - 1) (hm t ht)
        (div_nonneg (by norm_num) (hpow t (Finset.mem_Icc.1 ht).1).le))
      (K.lintegral_sqrt_e_le hN S hmS (div_nonneg (by norm_num) (hpow _ (by omega)).le))
      (fun y hy => ENNReal.ofReal_le_ofReal (K.dist_path y.2.2.2 hy.2 S))).trans (ENNReal.ofReal_le_ofReal ?_))
    refine le_trans (le_of_eq ?_) i3
    simp only [div_mul_eq_mul_div, one_mul]
  · exact (K.bill_total hN (S + 1)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left i4 K.hκ))

end Setting

end BcoDim.Lib.Descent

namespace BcoDim.Lib

/-- Theorem F.5 of the paper as a machine. -/
theorem exists_descent_machine : DescentSpecN := by
  intro X ι E _ _ _ _ _ _ _ _ Or lam β S T hlam hT
  refine ⟨Descent.descent Or lam β S T, (Descent.descent_bound Or lam β S T).le, ?_⟩
  intro φ b C adm F g Flow η Δ σ2 κ hφ hb hC hη hΔ hlamη hβ hβS hS hσ hκ hTst hlow hup hFl hmem hmean hvar hbill
    N hN i hi x0 hx0
  let K : Descent.Setting X ι E := ⟨Or, lam, β, T, φ, b, C, i, F i, g i, Flow i, σ2, κ, x0, Δ, hφ, hb, hC, hlam, hβ,
    hT, hσ, hκ, hlow i hi, hup i hi, hFl i hi, fun N hN z => hmem N hN i hi z, fun N hN z => hmean N hN i hi z,
    fun N hN z => hvar N hN i hi z, fun N hN z => hbill N hN i hi z, hx0⟩
  exact K.output_le (N := N) hN S hη hΔ hlamη hβS hS hTst

end BcoDim.Lib
