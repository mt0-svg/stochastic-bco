/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Anchor.Learner.Bias
public import BcoDim.Field.Anchor.Spec.P1

@[expose] public section

/-!
# The read of one round and the truncation biases under a field noise

`BcoDim/Anchor/Learner/Read.lean` and `BcoDim/Anchor/Learner/Bias.lean` for the law `nuF d κ` of the randomness of a
round (`W ~ N(0, I)` and, given `W = w`, a `1`-subgaussian noise), in place of `nuN d ν₀`. Two sentences of the N3
proofs used the independence of the noise from `W`; both hold given `W`:

* the read `Y = f(W) + σ Z` is subgaussian about `E f(W)` with proxy `L² + σ²` (`subG_readF`): at each fixed `w` the
  noise contributes at most `e^{σ² t²/2}` to the moment generating function (the tower property with the
  subgaussian bound given the point, `NoiseLaw.subG_read`);
* `E[(Y - y₀) u(W)] = E[φ(μ + A W) u(W)]` for `E u(W) = 0` (`integral_nu_read_mulF`): the noise is centred given `W`
  (`NoiseLaw.integral_mix_fst_mul_snd`).

The rest of each proof is that of the N3 file, with the same constants.
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace NNReal

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Probability

namespace BcoDim.Anchor

variable {d : ℕ}

/-! ## The read `f(W) + σ Z` -/

/-- `Y - E f(W)` with `Y = f(W) + σ Z` is subgaussian with proxy `L² + σ²` under `nuF d κ`. -/
theorem subG_readF {f : Euc d → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (σ : ℝ) (κ : NoiseLaw (Euc d)) :
    HasSubgaussianMGF (fun q : Euc d × ℝ => f q.1 + σ * q.2 - ∫ w, f w ∂(gam d))
      (L ^ 2 + (σ ^ 2).toNNReal) (Width.nuF d κ) :=
  κ.subG_read (gam d) hf.continuous.measurable
    (BcoDim.Vendor.AdversarialBco.Poly.GConc.hasSubgaussianMGF_sub_integral_of_lipschitz_sharp (k := d) hf) σ


/-- `P(|Y - y₀| > D_m ∨ ‖W‖ > W_m) ≤ 2 exp(-(D_m/2)²/(2(L² + σ²))) + exp(-(W_m - d^{1/2})²/2)` when
`|E Y - y₀| ≤ D_m/2`. -/
theorem cut_probF {f : Euc d → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (σ y₀ Dm Wm : ℝ) (hDm : 0 ≤ Dm)
    (hWm : √(d : ℝ) ≤ Wm) (hy : |∫ w, f w ∂(gam d) - y₀| ≤ Dm / 2)
    (κ : NoiseLaw (Euc d)) :
    (Width.nuF d κ).real {q | ¬ (|f q.1 + σ * q.2 - y₀| ≤ Dm ∧ ‖q.1‖ ≤ Wm)} ≤
      2 * exp (-(Dm / 2) ^ 2 / (2 * ((L : ℝ) ^ 2 + σ ^ 2))) + exp (-(Wm - √(d : ℝ)) ^ 2 / 2) := by
  set m := ∫ w, f w ∂(gam d) with hm
  have hX := subG_readF hf σ κ
  have hsub : {q : Euc d × ℝ | ¬ (|f q.1 + σ * q.2 - y₀| ≤ Dm ∧ ‖q.1‖ ≤ Wm)} ⊆
      {q | Dm / 2 ≤ |f q.1 + σ * q.2 - m|} ∪ {q | Wm ≤ ‖q.1‖} := by
    intro q hq
    simp only [Set.mem_ofPred_eq, Set.mem_union, not_and_or, not_le] at hq ⊢
    rcases hq with h | h
    · left
      have : |f q.1 + σ * q.2 - y₀| ≤ |f q.1 + σ * q.2 - m| + |m - y₀| := by
        rw [show f q.1 + σ * q.2 - y₀ = (f q.1 + σ * q.2 - m) + (m - y₀) by ring]
        exact abs_add_le _ _
      linarith
    · exact Or.inr h.le
  have h1 := subG_abs_tail hX (r := Dm / 2) (by linarith)
  have h1' : (Width.nuF d κ).real {q : Euc d × ℝ | Dm / 2 ≤ |f q.1 + σ * q.2 - m|} ≤
      2 * exp (-(Dm / 2) ^ 2 / (2 * ((L : ℝ) ^ 2 + σ ^ 2))) := by
    refine h1.trans_eq ?_
    congr 4
    push_cast
    rw [Real.coe_toNNReal _ (sq_nonneg σ)]
  have h2 : (Width.nuF d κ).real {q : Euc d × ℝ | Wm ≤ ‖q.1‖} = (gam d).real {w | Wm ≤ ‖w‖} := by
    simp only [measureReal_def]
    rw [show {q : Euc d × ℝ | Wm ≤ ‖q.1‖} = Prod.fst ⁻¹' {w : Euc d | Wm ≤ ‖w‖} from rfl,
      κ.mix_fst_preimage (gam d) (measurableSet_le measurable_const continuous_norm.measurable)]
  calc _ ≤ (Width.nuF d κ).real ({q : Euc d × ℝ | Dm / 2 ≤ |f q.1 + σ * q.2 - m|} ∪ {q | Wm ≤ ‖q.1‖}) :=
        measureReal_mono hsub
    _ ≤ (Width.nuF d κ).real {q : Euc d × ℝ | Dm / 2 ≤ |f q.1 + σ * q.2 - m|} +
          (Width.nuF d κ).real {q : Euc d × ℝ | Wm ≤ ‖q.1‖} := measureReal_union_le _ _
    _ ≤ _ := by
        rw [h2]
        exact add_le_add h1' (gam_norm_tail hWm)

theorem read_fourth_leF {f : Euc d → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (σ y₀ : ℝ)
    (κ : NoiseLaw (Euc d)) :
    Integrable (fun q : Euc d × ℝ => (f q.1 + σ * q.2 - y₀) ^ 4) (Width.nuF d κ) ∧
      ∫ q, (f q.1 + σ * q.2 - y₀) ^ 4 ∂(Width.nuF d κ) ≤
        8 * (48 * exp (((L : ℝ) ^ 2 + σ ^ 2) / 2) + (∫ w, f w ∂(gam d) - y₀) ^ 4) := by
  set m := ∫ w, f w ∂(gam d) with hm
  obtain ⟨hi, hle⟩ := subG_fourth_le (subG_readF hf σ κ)
  have hi' : Integrable (fun q : Euc d × ℝ => (f q.1 + σ * q.2 - m) ^ 4) (Width.nuF d κ) := hi
  have hc : ((L ^ 2 + (σ ^ 2).toNNReal : ℝ≥0) : ℝ) = (L : ℝ) ^ 2 + σ ^ 2 := by
    push_cast
    rw [Real.coe_toNNReal _ (sq_nonneg σ)]
  rw [hc] at hle
  have hle' : ∫ q, (f q.1 + σ * q.2 - m) ^ 4 ∂(Width.nuF d κ) ≤ 48 * exp (((L : ℝ) ^ 2 + σ ^ 2) / 2) := hle
  have hpt : ∀ q : Euc d × ℝ, (f q.1 + σ * q.2 - y₀) ^ 4 ≤ 8 * ((f q.1 + σ * q.2 - m) ^ 4 + (m - y₀) ^ 4) :=
    fun q => by
      have := add_pow_four_le (f q.1 + σ * q.2 - m) (m - y₀)
      rwa [show f q.1 + σ * q.2 - m + (m - y₀) = f q.1 + σ * q.2 - y₀ by ring] at this
  have hR : Integrable (fun q : Euc d × ℝ => 8 * ((f q.1 + σ * q.2 - m) ^ 4 + (m - y₀) ^ 4)) (Width.nuF d κ) :=
    (hi'.add (integrable_const _)).const_mul 8
  have hcont : Continuous (fun q : Euc d × ℝ => (f q.1 + σ * q.2 - y₀) ^ 4) := by
    have := hf.continuous
    fun_prop
  have hint : Integrable (fun q : Euc d × ℝ => (f q.1 + σ * q.2 - y₀) ^ 4) (Width.nuF d κ) := by
    refine hR.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt q
  refine ⟨hint, ?_⟩
  calc ∫ q, (f q.1 + σ * q.2 - y₀) ^ 4 ∂(Width.nuF d κ)
      ≤ ∫ q, 8 * ((f q.1 + σ * q.2 - m) ^ 4 + (m - y₀) ^ 4) ∂(Width.nuF d κ) := integral_mono hint hR hpt
    _ = 8 * (∫ q, (f q.1 + σ * q.2 - m) ^ 4 ∂(Width.nuF d κ) + (m - y₀) ^ 4) := by
        rw [integral_const_mul, integral_add hi' (integrable_const _), integral_const, probReal_univ, one_smul]
    _ ≤ _ := by gcongr


/-! ## Integrals over `nuF d κ` of functions of one coordinate -/

section Fst

variable (κ : NoiseLaw (Euc d))

theorem integral_nu_fstF {g : Euc d → ℝ} (hg : AEStronglyMeasurable g (gam d)) :
    ∫ q, g q.1 ∂(Width.nuF d κ) = ∫ w, g w ∂(gam d) :=
  κ.integral_mix_fst (gam d) hg

theorem integrable_nu_fstF {g : Euc d → ℝ} (hg : Integrable g (gam d)) :
    Integrable (fun q : Euc d × ℝ => g q.1) (Width.nuF d κ) :=
  κ.integrable_mix_fst (gam d) hg

theorem integral_nu_fst_mul_sndF {g : Euc d → ℝ} (hg : Integrable g (gam d)) :
    ∫ q, g q.1 * q.2 ∂(Width.nuF d κ) = 0 :=
  κ.integral_mix_fst_mul_snd (gam d) hg

theorem integrable_nu_fst_mul_sndF {g : Euc d → ℝ} (hg : Integrable g (gam d)) :
    Integrable (fun q : Euc d × ℝ => g q.1 * q.2) (Width.nuF d κ) :=
  κ.integrable_mix_fst_mul_snd (gam d) hg

variable {κ}

/-- The conceptual part of the bias lemma: for `E u(W) = 0` and a noise centred given `W`,
`E[(φ(μ + A W) + σ Z - y₀) u(W)] = E[φ(μ + A W) u(W)]`. -/
theorem integral_nu_read_mulF (κ : NoiseLaw (Euc d)) {φ : Euc d → ℝ} (s : LGState d) (σ y₀ : ℝ)
    {u : Euc d → ℝ} (hu : Integrable u (gam d)) (hφu : Integrable (fun w => φ (s.play w) * u w) (gam d))
    (hu0 : ∫ w, u w ∂(gam d) = 0) :
    Integrable (fun q : Euc d × ℝ => (φ (s.play q.1) + σ * q.2 - y₀) * u q.1) (Width.nuF d κ) ∧
      ∫ q, (φ (s.play q.1) + σ * q.2 - y₀) * u q.1 ∂(Width.nuF d κ) = ∫ w, φ (s.play w) * u w ∂(gam d) := by
  have e : (fun q : Euc d × ℝ => (φ (s.play q.1) + σ * q.2 - y₀) * u q.1) =
      fun q => (φ (s.play q.1) * u q.1 + σ * (u q.1 * q.2)) - y₀ * u q.1 := by
    funext q
    ring
  have i1 : Integrable (fun q : Euc d × ℝ => φ (s.play q.1) * u q.1) (Width.nuF d κ) := integrable_nu_fstF κ hφu
  have i2 : Integrable (fun q : Euc d × ℝ => σ * (u q.1 * q.2)) (Width.nuF d κ) :=
    (integrable_nu_fst_mul_sndF κ hu).const_mul σ
  have i3 : Integrable (fun q : Euc d × ℝ => y₀ * u q.1) (Width.nuF d κ) :=
    (integrable_nu_fstF κ hu).const_mul y₀
  have i12 : Integrable (fun q : Euc d × ℝ => φ (s.play q.1) * u q.1 + σ * (u q.1 * q.2)) (Width.nuF d κ) :=
    i1.add i2
  refine ⟨by rw [e]; exact i12.sub i3, ?_⟩
  rw [e, integral_sub i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_nu_fstF κ hφu.aestronglyMeasurable, integral_nu_fst_mul_sndF κ hu,
    integral_nu_fstF κ hu.aestronglyMeasurable, hu0]
  ring

end Fst

/-! ## The bias of a read, from the cut and the fourth moment -/


/-- The core of the bias lemma: on a stable cloud of round `t ≥ 1` (`StabAB`, `StabC`), for `u` with `E u(W) = 0`,
`|E[φ(μ + A W) u(W)] - E[D u(W)]| ≤ 6 D_max c_P^{-1/4} b` whenever `E u(W)² ≤ b²`. -/
theorem bias_coreF (k : LGConst) (hk : k.Valid) {d n : ℕ} (hd : 1 ≤ d) {φ : Euc d → ℝ} (hφ : LipschitzWith 1 φ)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (κ : NoiseLaw (Euc d)) {t : ℕ}
    (ht : 1 ≤ t) (s : LGState d)
    (hstab : (anchorPar k d n).StabAB s) (hC : (anchorPar k d n).StabC φ s) {u : Euc d → ℝ}
    (hu : Integrable u (gam d)) (hu2 : Integrable (fun w => u w ^ 2) (gam d))
    (hφu : Integrable (fun w => φ (s.play w) * u w) (gam d)) (hu0 : ∫ w, u w ∂(gam d) = 0) {b : ℝ} (hb : 0 ≤ b)
    (hub : ∫ w, u w ^ 2 ∂(gam d) ≤ b ^ 2) :
    |∫ w, φ (s.play w) * u w ∂(gam d) -
        ∫ q, Width.rdD (anchorPar k d n) φ σ t s q.1 q.2 * u q.1 ∂(Width.nuF d κ)| ≤
      6 * (anchorPar k d n).Dmax * (anchorPar k d n).cP ^ (-(1 / 4 : ℝ)) * b := by
  set p := anchorPar k d n with hp
  have hm : 6 ≤ p.k.m := hk.R3
  have hCD : 15 ≤ p.k.CD := hk.R2
  have hCW : 3 ≤ p.k.CW := hk.R1
  have hdiam : 0 ≤ p.diam := Real.sqrt_nonneg _
  have hD2 := p.two_le_Dmax hCD hdiam hm
  have hcP := p.cP_pos hm
  -- `w ↦ φ(μ + A w)` is `2^{1/2}`-Lipschitz on `StabAB`
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsig : p.sig1 ≤ 1 := by
    show √(d : ℝ) / d ≤ 1
    rw [div_le_one (by positivity), Real.sqrt_le_left (by positivity)]
    nlinarith
  have hsig0 : 0 ≤ p.sig1 := by show 0 ≤ √(d : ℝ) / d; positivity
  have hAt : ‖ContinuousLinearMap.adjoint s.A‖ ≤ √2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    have h1 := hstab.1 x
    have h2 : 2 * p.sig1 ^ 2 * ‖x‖ ^ 2 ≤ (√2 * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have : p.sig1 ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ‖x‖]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp (h1.trans h2)
  have hA : ‖s.A‖₊ ≤ NNReal.sqrt 2 := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_sqrt, NNReal.coe_ofNat,
      ← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint s.A]
    exact hAt
  have hplay : LipschitzWith ‖s.A‖₊ (fun w : Euc d => s.mu + s.A w) := by
    have := ((isometry_add_left s.mu).lipschitzWith).comp s.A.lipschitzWith
    simpa [Function.comp_def] using this
  have hf : LipschitzWith (NNReal.sqrt 2) (fun w => φ (s.play w)) := by
    have := hφ.comp hplay
    simp only [one_mul] at this
    exact this.weaken hA
  have hcsq : ((NNReal.sqrt 2 : ℝ≥0) : ℝ) ^ 2 = 2 := by
    rw [Real.coe_sqrt, NNReal.coe_ofNat, Real.sq_sqrt (by norm_num)]
  -- the cut
  set B := {q : Euc d × ℝ | |φ (s.play q.1) + σ * q.2 - s.yprev| ≤ p.Dmax ∧ ‖q.1‖ ≤ p.Wmax}ᶜ with hBdef
  have hBm : MeasurableSet B := (measurableSet_keep p hφ.continuous σ s).compl
  have hC' : |∫ w, φ (s.play w) ∂(gam d) - s.yprev| ≤ p.Dmax / 2 := hC
  have hcut := cut_probF hf σ s.yprev p.Dmax p.Wmax (by linarith) (p.Wmax_sub_ge hCW hd hm).1 hC' κ
  rw [hcsq] at hcut
  have hPB : (Width.nuF d κ).real B ≤ 1 / p.cP := by
    refine le_trans (le_of_eq ?_) (hcut.trans (p.cut_le hCD hCW hdiam hd hm (c := 2 + σ ^ 2) (by positivity)
      (by nlinarith)))
    rfl
  -- the fourth moment
  obtain ⟨hD4i, hD4⟩ := read_fourth_leF hf σ s.yprev κ
  rw [hcsq] at hD4
  have hD4' : ∫ q, (φ (s.play q.1) + σ * q.2 - s.yprev) ^ 4 ∂(Width.nuF d κ) ≤ 1296 * p.Dmax ^ 4 := by
    refine hD4.trans ?_
    have he : exp ((2 + σ ^ 2) / 2) ≤ 8 := by
      have h1 : exp ((2 + σ ^ 2) / 2) ≤ exp 2 := exp_le_exp.mpr (by nlinarith)
      have h2 : exp 2 = exp 1 ^ 2 := by rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]; ring
      have h3 := Real.exp_one_lt_d9
      have h4 : exp 1 ^ 2 ≤ 2.7182818286 ^ 2 := pow_le_pow_left₀ (exp_pos 1).le h3.le 2
      linarith [show (2.7182818286 : ℝ) ^ 2 ≤ 8 by norm_num]
    have hm4 : (∫ w, φ (s.play w) ∂(gam d) - s.yprev) ^ 4 ≤ (p.Dmax / 2) ^ 4 := by
      rw [← Even.pow_abs ⟨2, rfl⟩]
      exact pow_le_pow_left₀ (abs_nonneg _) hC' 4
    have hD16 : 16 ≤ p.Dmax ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num) hD2 4
      norm_num at this
      linarith
    nlinarith
  -- the bound
  have hlift := integral_nu_read_mulF κ (φ := φ) s σ s.yprev hu hφu hu0
  have hrdu : Integrable (fun q : Euc d × ℝ => Width.rdD p φ σ t s q.1 q.2 * u q.1) (Width.nuF d κ) := by
    refine ((integrable_nu_fstF κ hu).norm.const_mul p.Dmax).mono'
      ((measurable_rdD p hφ.continuous σ ht s).aestronglyMeasurable.mul
        (integrable_nu_fstF κ hu).aestronglyMeasurable) (Filter.Eventually.of_forall fun q => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_rdD_le p φ σ ht s (by linarith) q.1 q.2) (abs_nonneg _)
  have hdiff : ∫ w, φ (s.play w) * u w ∂(gam d) -
      ∫ q, Width.rdD p φ σ t s q.1 q.2 * u q.1 ∂(Width.nuF d κ) =
      ∫ q, ((φ (s.play q.1) + σ * q.2 - s.yprev) - Width.rdD p φ σ t s q.1 q.2) * u q.1 ∂(Width.nuF d κ) := by
    rw [← hlift.2, ← integral_sub hlift.1 hrdu]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only
    ring
  rw [hdiff]
  have hYc : Continuous fun q : Euc d × ℝ => φ (s.play q.1) + σ * q.2 - s.yprev := by
    have := hφ.continuous
    unfold LGState.play
    fun_prop
  have hGm : AEStronglyMeasurable
      (fun q : Euc d × ℝ => (φ (s.play q.1) + σ * q.2 - s.yprev) - Width.rdD p φ σ t s q.1 q.2) (Width.nuF d κ) :=
    hYc.aestronglyMeasurable.sub (measurable_rdD p hφ.continuous σ ht s).aestronglyMeasurable
  have hK : 0 < 6 * p.Dmax * p.cP ^ (-(1 / 4 : ℝ)) := by
    have := Real.rpow_pos_of_pos hcP (-(1 / 4 : ℝ))
    positivity
  have hKB : (Width.nuF d κ).real B * ∫ q, (φ (s.play q.1) + σ * q.2 - s.yprev) ^ 4 ∂(Width.nuF d κ) ≤
      (6 * p.Dmax * p.cP ^ (-(1 / 4 : ℝ))) ^ 4 := by
    rw [mul_pow, mul_pow, p.rpow_quarter_pow_four hm]
    have h0 : 0 ≤ ∫ q, (φ (s.play q.1) + σ * q.2 - s.yprev) ^ 4 ∂(Width.nuF d κ) :=
      integral_nonneg fun q => by positivity
    calc (Width.nuF d κ).real B * ∫ q, (φ (s.play q.1) + σ * q.2 - s.yprev) ^ 4 ∂(Width.nuF d κ)
        ≤ 1 / p.cP * (1296 * p.Dmax ^ 4) := mul_le_mul hPB hD4' h0 (by positivity)
      _ = 6 ^ 4 * p.Dmax ^ 4 * (1 / p.cP) := by ring
  have hub' : ∫ q, u q.1 ^ 2 ∂(Width.nuF d κ) ≤ b ^ 2 := by
    rw [integral_nu_fstF κ hu2.aestronglyMeasurable]
    exact hub
  exact abs_integral_tail_le hBm hGm hD4i (integrable_nu_fstF κ hu2) (abs_sub_rdD_le p φ σ ht s) hK hb hKB hub'


/-! ## (bias-a) and (bias-b) -/

theorem integrable_rdGF (p : LGPar d) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) {t : ℕ} (ht : 1 ≤ t)
    (s : LGState d) (hD : 0 ≤ p.Dmax) (κ : NoiseLaw (Euc d)) :
    Integrable (fun q : Euc d × ℝ => Width.rdG p φ σ t s q.1 q.2) (Width.nuF d κ) := by
  have hn : Integrable (fun q : Euc d × ℝ => ‖q.1‖) (Width.nuF d κ) :=
    integrable_nu_fstF κ (by simpa using integrable_norm_pow_gam (d := d) 1)
  refine (hn.const_mul (p.Dmax * ‖ContinuousLinearMap.adjoint s.S‖)).mono'
    ((measurable_rdD p hφ σ ht s).aestronglyMeasurable.smul
      (by fun_prop : Continuous fun q : Euc d × ℝ => ContinuousLinearMap.adjoint s.S q.1).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun q => ?_)
  simp only [Width.rdG, norm_smul, Real.norm_eq_abs]
  have h1 := abs_rdD_le p φ σ ht s hD q.1 q.2
  have h2 := (ContinuousLinearMap.adjoint s.S).le_opNorm q.1
  calc |Width.rdD p φ σ t s q.1 q.2| * ‖ContinuousLinearMap.adjoint s.S q.1‖
      ≤ p.Dmax * (‖ContinuousLinearMap.adjoint s.S‖ * ‖q.1‖) := mul_le_mul h1 h2 (norm_nonneg _) hD
    _ = _ := by ring

/-- **(bias-a)** of P1 under a field noise. -/
theorem biasAF : Width.BiasAF := by
  intro k hk d n hd hn hsz φ hc hφ σ hσ0 hσ1 κ t ht s hSA hstab hC v
  set p := anchorPar k d n with hp
  have hD : 0 ≤ p.Dmax := by linarith [p.two_le_Dmax hk.R2 (Real.sqrt_nonneg _) hk.R3]
  have hrdG := integrable_rdGF p hφ.continuous σ ht s hD κ
  have hφu : Integrable (fun w => φ (s.play w) * ⟪w, s.S v⟫) (gam d) := by
    have h := (integrable_cloud_vec hφ s (ContinuousLinearMap.id ℝ (Euc d))).inner_const (𝕜 := ℝ) (s.S v)
    refine h.congr (Filter.Eventually.of_forall fun w => ?_)
    simp only [ContinuousLinearMap.id_apply, real_inner_smul_left]
  have e1 : ⟪v, Width.biasGF p φ σ κ t s⟫ = ∫ w, φ (s.play w) * ⟪w, s.S v⟫ ∂(gam d) -
      ∫ q, Width.rdD p φ σ t s q.1 q.2 * ⟪q.1, s.S v⟫ ∂(Width.nuF d κ) := by
    rw [Width.biasGF, inner_sub_right, real_inner_comm (cloudGrad φ s) v, inner_cloudGrad hφ, Width.meanGF,
      ← integral_inner hrdG]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [Width.rdG, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have hu2 : Integrable (fun w : Euc d => ⟪w, s.S v⟫ ^ 2) (gam d) := by
    simpa only [sq] using integrable_inner_mul_inner_gam (s.S v) (s.S v)
  have hub : ∫ w, ⟪w, s.S v⟫ ^ 2 ∂(gam d) ≤ ‖s.S v‖ ^ 2 := by
    simp only [sq]
    rw [integral_inner_mul_inner_gam, real_inner_self_eq_norm_mul_norm]
  rw [e1]
  exact bias_coreF k hk hd hφ hσ0 hσ1 κ ht s hstab hC (integrable_inner_gam (s.S v)) hu2 hφu
    (integral_inner_gam (s.S v)) (norm_nonneg _) hub

theorem integrable_rdHF (p : LGPar d) {φ : Euc d → ℝ} (hφ : Continuous φ) (σ : ℝ) {t : ℕ} (ht : 1 ≤ t)
    (s : LGState d) (hD : 0 ≤ p.Dmax) (hl : 0 ≤ p.lam) (κ : NoiseLaw (Euc d)) :
    Integrable (fun q : Euc d × ℝ => Width.rdH p φ σ t s q.1 q.2) (Width.nuF d κ) := by
  set C := ‖ContinuousLinearMap.adjoint s.S‖ * ‖s.S‖
  have hn : Integrable (fun q : Euc d × ℝ => ‖q.1‖ ^ 2 + 1) (Width.nuF d κ) :=
    integrable_nu_fstF κ ((integrable_norm_pow_gam (d := d) 2).add (integrable_const 1))
  have hM : Continuous fun q : Euc d × ℝ => (ContinuousLinearMap.adjoint s.S).comp
      ((InnerProductSpace.rankOne ℝ q.1 q.1 - ContinuousLinearMap.id ℝ (Euc d)).comp s.S) := by
    refine continuous_const.clm_comp ((Continuous.sub ?_ continuous_const).clm_comp continuous_const)
    rw [continuous_clm_apply]
    intro z
    simp only [InnerProductSpace.rankOne_apply]
    fun_prop
  refine (hn.const_mul (p.lam * p.Dmax * C)).mono'
    ((((measurable_rdD p hφ σ ht s).const_mul p.lam).aestronglyMeasurable).smul hM.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun q => ?_)
  have hR : ‖InnerProductSpace.rankOne ℝ q.1 q.1 - ContinuousLinearMap.id ℝ (Euc d)‖ ≤ ‖q.1‖ ^ 2 + 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [InnerProductSpace.norm_rankOne, sq]
    gcongr
    exact ContinuousLinearMap.norm_id_le
  have hop : ‖(ContinuousLinearMap.adjoint s.S).comp
      ((InnerProductSpace.rankOne ℝ q.1 q.1 - ContinuousLinearMap.id ℝ (Euc d)).comp s.S)‖ ≤
      C * (‖q.1‖ ^ 2 + 1) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖ContinuousLinearMap.adjoint s.S‖ *
          ‖(InnerProductSpace.rankOne ℝ q.1 q.1 - ContinuousLinearMap.id ℝ (Euc d)).comp s.S‖ ≤
        ‖ContinuousLinearMap.adjoint s.S‖ * ((‖q.1‖ ^ 2 + 1) * ‖s.S‖) := by
          gcongr
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
      _ = C * (‖q.1‖ ^ 2 + 1) := by ring
  have h1 := abs_rdD_le p φ σ ht s hD q.1 q.2
  simp only [Width.rdH, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hl]
  calc p.lam * |Width.rdD p φ σ t s q.1 q.2| * ‖(ContinuousLinearMap.adjoint s.S).comp
        ((InnerProductSpace.rankOne ℝ q.1 q.1 - ContinuousLinearMap.id ℝ (Euc d)).comp s.S)‖
      ≤ p.lam * p.Dmax * (C * (‖q.1‖ ^ 2 + 1)) := by
        gcongr
    _ = _ := by ring

/-- **(bias-b)** of P1 under a field noise. -/
theorem biasBF : Width.BiasBF := by
  intro k hk d n hd hn hsz φ hc hφ σ hσ0 hσ1 κ t ht s hSA hstab hC v
  set p := anchorPar k d n with hp
  have hD : 0 ≤ p.Dmax := by linarith [p.two_le_Dmax hk.R2 (Real.sqrt_nonneg _) hk.R3]
  have hl0 : 0 < p.lam := p.lam_pos hk.pos.2.1 hk.pos.2.2 hd hk.R3
  have hrdH := integrable_rdHF p hφ.continuous σ ht s hD hl0.le κ
  set x := s.S v with hx
  set u : Euc d → ℝ := fun w => ⟪w, x⟫ * ⟪w, x⟫ - ⟪x, x⟫ with hu
  have hφu : Integrable (fun w => φ (s.play w) * u w) (gam d) := by
    have h := ((integrable_cloudHess_integrand hφ s).apply_continuousLinearMap v).const_inner (𝕜 := ℝ) v
    refine h.congr (Filter.Eventually.of_forall fun h => ?_)
    simp only [hu, hx, smul_apply, ContinuousLinearMap.comp_apply, real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right, sub_apply, InnerProductSpace.rankOne_apply,
      ContinuousLinearMap.id_apply, inner_sub_right, real_inner_smul_right]
    rw [real_inner_comm (s.S v) h]
  have e1 : ⟪v, Width.biasHF p φ σ κ t s v⟫ = p.lam * (∫ w, φ (s.play w) * u w ∂(gam d) -
      ∫ q, Width.rdD p φ σ t s q.1 q.2 * u q.1 ∂(Width.nuF d κ)) := by
    have hH : ⟪v, Width.meanHF p φ σ κ t s v⟫ =
        p.lam * ∫ q, Width.rdD p φ σ t s q.1 q.2 * u q.1 ∂(Width.nuF d κ) := by
      rw [Width.meanHF, ContinuousLinearMap.integral_apply hrdH, ← integral_inner (hrdH.apply_continuousLinearMap v),
        ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      simp only [hu, hx, Width.rdH, smul_apply, ContinuousLinearMap.comp_apply, real_inner_smul_right,
        ContinuousLinearMap.adjoint_inner_right, sub_apply, InnerProductSpace.rankOne_apply,
        ContinuousLinearMap.id_apply, inner_sub_right]
      rw [real_inner_comm (s.S v) q.1]
      ring
    have hG : ⟪v, cloudHess φ s v⟫ = ∫ w, φ (s.play w) * u w ∂(gam d) := inner_cloudHess hφ s v v
    rw [Width.biasHF, sub_apply, smul_apply, inner_sub_right,
      real_inner_smul_right, hG, hH]
    ring
  -- the moments of `u`
  have hi2 := integrable_inner_mul_inner_gam x x
  have hu1 : Integrable u (gam d) := hi2.sub (integrable_const _)
  have hi4 : Integrable (fun w : Euc d => ⟪w, x⟫ ^ 4) (gam d) := by
    refine ((integrable_norm_pow_gam (d := d) 4).const_mul (‖x‖ ^ 4)).mono'
      (by fun_prop) (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_pow, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm w x).trans_eq (mul_comm _ _)) 4
  have e2 : (fun w => u w ^ 2) = fun w => ⟪w, x⟫ ^ 4 + (-(2 * ⟪x, x⟫) * (⟪w, x⟫ * ⟪w, x⟫) + ⟪x, x⟫ ^ 2) := by
    funext w
    simp only [hu]
    ring
  have hu2 : Integrable (fun w => u w ^ 2) (gam d) := by
    rw [e2]
    exact hi4.add ((hi2.const_mul _).add (integrable_const _))
  have hu0 : ∫ w, u w ∂(gam d) = 0 := by
    simp only [hu]
    rw [integral_sub hi2 (integrable_const _), integral_inner_mul_inner_gam, integral_const, probReal_univ,
      one_smul, sub_self]
  have hub : ∫ w, u w ^ 2 ∂(gam d) ≤ (√2 * ‖x‖ ^ 2) ^ 2 := by
    have I3 : Integrable (fun w : Euc d => -(2 * ⟪x, x⟫) * (⟪w, x⟫ * ⟪w, x⟫)) (gam d) := hi2.const_mul _
    have I2 : Integrable (fun w : Euc d => -(2 * ⟪x, x⟫) * (⟪w, x⟫ * ⟪w, x⟫) + ⟪x, x⟫ ^ 2) (gam d) :=
      I3.add (integrable_const _)
    rw [e2, integral_add hi4 I2, integral_add I3 (integrable_const _), integral_const_mul,
      integral_inner_pow_four_gam, integral_inner_mul_inner_gam, integral_const, probReal_univ, one_smul,
      real_inner_self_eq_norm_sq, mul_pow, Real.sq_sqrt (by norm_num)]
    ring_nf
    rfl
  have core := bias_coreF k hk hd hφ hσ0 hσ1 κ ht s hstab hC hu1 hu2 hφu hu0 (by positivity) hub
  rw [e1, abs_mul, abs_of_pos hl0]
  have hPb := hsz.Pb
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs2 : √2 ≤ (d : ℝ) + 1 := by
    have : √2 ≤ 2 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hK : 0 ≤ 6 * p.Dmax * p.cP ^ (-(1 / 4 : ℝ)) := by
    have := Real.rpow_nonneg (p.cP_pos hk.R3).le (-(1 / 4 : ℝ))
    positivity
  have hx2 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
  calc p.lam * |∫ w, φ (s.play w) * u w ∂(gam d) - ∫ q, Width.rdD p φ σ t s q.1 q.2 * u q.1 ∂(Width.nuF d κ)|
      ≤ p.lam * (6 * p.Dmax * p.cP ^ (-(1 / 4 : ℝ)) * (√2 * ‖x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left core hl0.le
    _ ≤ p.lam * (6 * p.Dmax * p.cP ^ (-(1 / 4 : ℝ)) * (((d : ℝ) + 1) * ‖x‖ ^ 2)) := by
        gcongr
    _ = ‖x‖ ^ 2 * (6 * p.lam * p.Dmax * (d + 1) * p.cP ^ (-(1 / 4 : ℝ))) := by ring
    _ ≤ ‖x‖ ^ 2 * Width.biasHRate p := mul_le_mul_of_nonneg_left hPb hx2

end BcoDim.Anchor
