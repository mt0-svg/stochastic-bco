/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Stage.Gauss.Shift
public import BcoDim.Oct30.Stage.Item5.Markov
public import BcoDim.Oct30.Stage.Item5.Rot
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

/-!
# Item 5 of Lemma 5.6 of the paper: the Metropolis kernel on the Gaussian reference (for the defect bound)

On standard coordinates `u`, the pair `(u, a u + β ξ)` under `N(0, I) ⊗ N(0, I)` with `a² + β² = 1` has a law
`jlaw a β` invariant under the swap (`jlaw_swap`, by the rotation of Item5/Rot.lean). A proposal
`y = a u + β (ξ + v(u))` from a law `e^{lW(u)} N(0, I)(du)` has, by the Cameron-Martin shift of Gauss/Shift.lean, the
density `e^{mlp(u, y)}` against `jlaw a β`, `mlp(u, y) = lW(u) + ⟨v(u), (y - a u)/β⟩ - ‖v(u)‖²/2`
(`lintegral_jlaw`, `integral_jlaw`). The Metropolis kernel keeps the symmetric part
`min(e^{mlp(u, y)}, e^{mlp(y, u)})`, whose integral against `H(y) - H(u)` vanishes by the swap (detailed balance); the
rest gives, for a `C`-Lipschitz `H`, `|E[H(y) - H(u)]| ≤ C E[|r| ‖y - u‖]`, `r = mlp(y, u) - mlp(u, y)` the log
acceptance ratio (`mh_defect`). No density against the Lebesgue measure is used.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BcoDim.Oct30.Stage

open BcoDim.Oct30.Count

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The pair `(u, a u + β ξ)`. -/
def jmap (a β : ℝ) (p : E × E) : E × E := (p.1, a • p.1 + β • p.2)

theorem measurable_jmap (a β : ℝ) : Measurable (jmap (E := E) a β) :=
  measurable_fst.prodMk ((measurable_fst.const_smul a).add (measurable_snd.const_smul β))

/-- The law of `(u, a u + β ξ)` under `N(0, I) ⊗ N(0, I)`. -/
noncomputable def jlaw (a β : ℝ) : Measure (E × E) := ((stdGaussian E).prod (stdGaussian E)).map (jmap a β)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem jmap_rotPair {a β : ℝ} (h : a ^ 2 + β ^ 2 = 1) (p : E × E) :
    jmap a β (rotPair a β p) = (jmap a β p).swap := by
  simp only [jmap, rotPair, Prod.swap_prod_mk]
  ext
  · rfl
  · simp only [smul_add, smul_sub, smul_smul]
    linear_combination (norm := module) h • p.1

/-- The pair law is invariant under the swap. -/
theorem jlaw_swap {a β : ℝ} (h : a ^ 2 + β ^ 2 = 1) : (jlaw (E := E) a β).map Prod.swap = jlaw a β := by
  unfold jlaw
  rw [Measure.map_map measurable_swap (measurable_jmap a β)]
  have e : Prod.swap ∘ jmap (E := E) a β = jmap a β ∘ rotPair a β :=
    funext fun p => (jmap_rotPair h p).symm
  rw [e, ← Measure.map_map (measurable_jmap a β) (measurable_rotPair a β), (measurePreserving_rotPair h).map_eq]

theorem integral_jlaw_swap {a β : ℝ} (h : a ^ 2 + β ^ 2 = 1) (g : E × E → ℝ) :
    ∫ q, g q.swap ∂jlaw a β = ∫ q, g q ∂jlaw (E := E) a β := by
  have hs : MeasurableEmbedding (Prod.swap : E × E → E × E) := MeasurableEquiv.prodComm.measurableEmbedding
  conv_rhs => rw [← jlaw_swap h]
  rw [hs.integral_map]

/-- `e^s - min(e^s, e^t) ≤ e^s |t - s|`. -/
theorem exp_sub_min_le (s t : ℝ) : Real.exp s - min (Real.exp s) (Real.exp t) ≤ Real.exp s * |t - s| := by
  rcases le_total s t with hst | hst
  · rw [min_eq_left (Real.exp_le_exp.2 hst), sub_self]
    positivity
  · rw [min_eq_right (Real.exp_le_exp.2 hst)]
    have h1 : Real.exp t = Real.exp s * Real.exp (t - s) := by rw [← Real.exp_add]; ring_nf
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t - s)) (Real.exp_pos s).le
    rw [h1, abs_of_nonpos (by linarith)]
    nlinarith

/-- The log-density `lW(u) + ⟨v(u), (y - a u)/β⟩ - ‖v(u)‖²/2` of `(u, y)` against `jlaw a β`. -/
noncomputable def mlp (a β : ℝ) (lW : E → ℝ) (v : E → E) (q : E × E) : ℝ :=
  lW q.1 + (⟪v q.1, β⁻¹ • (q.2 - a • q.1)⟫ - ‖v q.1‖ ^ 2 / 2)

/-- The proposal `a u + β (ξ + v(u))`. -/
def ystep (a β : ℝ) (v : E → E) (u ξ : E) : E := a • u + β • (ξ + v u)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mlp_pair {a β : ℝ} (hβ : β ≠ 0) (lW : E → ℝ) (v : E → E) (u ξ : E) :
    mlp a β lW v (u, a • u + β • ξ) = lW u + (⟪v u, ξ⟫ - ‖v u‖ ^ 2 / 2) := by
  simp only [mlp, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hβ, one_smul]

theorem measurable_mlp {a β : ℝ} {lW : E → ℝ} (hlW : Measurable lW) {v : E → E} (hv : Measurable v) :
    Measurable (mlp a β lW v) :=
  (hlW.comp measurable_fst).add (((hv.comp measurable_fst).inner
    ((measurable_snd.sub (measurable_fst.const_smul a)).const_smul β⁻¹)).sub
    (((hv.comp measurable_fst).norm.pow_const 2).div_const 2))

/-- Lower integrals against the density `e^{mlp}` of the proposal, by the Cameron-Martin shift. -/
theorem lintegral_jlaw {a β : ℝ} (hβ : β ≠ 0) {lW : E → ℝ} (hlW : Measurable lW) {v : E → E}
    (hv : Measurable v) {G : E × E → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ q, ENNReal.ofReal (Real.exp (mlp a β lW v q)) * G q ∂jlaw a β =
      ∫⁻ u, ENNReal.ofReal (Real.exp (lW u)) * ∫⁻ ξ, G (u, ystep a β v u ξ) ∂stdGaussian E
        ∂stdGaussian E := by
  have hF : Measurable fun q => ENNReal.ofReal (Real.exp (mlp a β lW v q)) * G q :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_mlp hlW hv))).mul hG
  rw [jlaw, lintegral_map hF (measurable_jmap a β),
    lintegral_prod (fun p => ENNReal.ofReal (Real.exp (mlp a β lW v (jmap a β p))) * G (jmap a β p))
      (hF.comp (measurable_jmap a β)).aemeasurable]
  simp only [jmap]
  refine lintegral_congr fun u => ?_
  have hm1 : Measurable fun ξ : E => G (u, a • u + β • ξ) :=
    hG.comp (measurable_const.prodMk (measurable_const.add (measurable_id.const_smul β)))
  have hm2 : Measurable fun ξ : E =>
      ENNReal.ofReal (Real.exp (⟪v u, ξ⟫ - ‖v u‖ ^ 2 / 2)) * G (u, a • u + β • ξ) :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.inner measurable_id).sub measurable_const))).mul hm1
  calc ∫⁻ ξ, ENNReal.ofReal (Real.exp (mlp a β lW v (u, a • u + β • ξ))) * G (u, a • u + β • ξ)
        ∂stdGaussian E
      = ∫⁻ ξ, ENNReal.ofReal (Real.exp (lW u)) *
          (ENNReal.ofReal (Real.exp (⟪v u, ξ⟫ - ‖v u‖ ^ 2 / 2)) * G (u, a • u + β • ξ)) ∂stdGaussian E :=
        lintegral_congr fun ξ => by
          rw [mlp_pair hβ, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
    _ = ENNReal.ofReal (Real.exp (lW u)) *
          ∫⁻ ξ, ENNReal.ofReal (Real.exp (⟪v u, ξ⟫ - ‖v u‖ ^ 2 / 2)) * G (u, a • u + β • ξ) ∂stdGaussian E :=
        lintegral_const_mul _ hm2
    _ = ENNReal.ofReal (Real.exp (lW u)) * ∫⁻ ξ, G (u, ystep a β v u ξ) ∂stdGaussian E := by
        rw [← lintegral_add_std (v u) (fun ξ => G (u, a • u + β • ξ)) hm1]
        rfl

/-- Integrals against the density `e^{mlp}` of the proposal, by the Cameron-Martin shift. -/
theorem integral_jlaw {a β : ℝ} (hβ : β ≠ 0) {lW : E → ℝ} {v : E → E} {g : E × E → ℝ}
    (hi : Integrable (fun q => Real.exp (mlp a β lW v q) * g q) (jlaw a β)) :
    ∫ q, Real.exp (mlp a β lW v q) * g q ∂jlaw a β =
      ∫ u, Real.exp (lW u) * ∫ ξ, g (u, ystep a β v u ξ) ∂stdGaussian E ∂stdGaussian E := by
  have hi' := (integrable_map_measure hi.aestronglyMeasurable (measurable_jmap a β).aemeasurable).1 hi
  rw [jlaw, integral_map (measurable_jmap a β).aemeasurable hi.aestronglyMeasurable, integral_prod (fun p => Real.exp (mlp a β lW v (jmap a β p)) * g (jmap a β p)) hi']
  simp only [jmap]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  calc ∫ ξ, Real.exp (mlp a β lW v (u, a • u + β • ξ)) * g (u, a • u + β • ξ) ∂stdGaussian E
      = ∫ ξ, Real.exp (lW u) * (Real.exp (⟪v u, ξ⟫ - ‖v u‖ ^ 2 / 2) • g (u, a • u + β • ξ)) ∂stdGaussian E :=
        integral_congr_ae (Eventually.of_forall fun ξ => by
          simp only [mlp_pair hβ, Real.exp_add, smul_eq_mul]
          ring)
    _ = Real.exp (lW u) * ∫ ξ, g (u, ystep a β v u ξ) ∂stdGaussian E := by
        rw [integral_const_mul, ← integral_add_std (v u) (fun ξ => g (u, a • u + β • ξ))]
        rfl

/-- The lower integral of `e^{mlp} |g|` under a bound `|g(u, y)| ≤ B(u, ξ)` and `e^{lW} ≤ W_m`. -/
theorem lintegral_jlaw_le {a β : ℝ} (hβ : β ≠ 0) {lW : E → ℝ} (hlW : Measurable lW) {v : E → E}
    (hv : Measurable v) {Wm : ℝ} (hWm : ∀ u, Real.exp (lW u) ≤ Wm) {g : E × E → ℝ} (hg : Measurable g)
    {B : E × E → ℝ} (hBi : Integrable B ((stdGaussian E).prod (stdGaussian E)))
    (hb : ∀ u ξ, |g (u, ystep a β v u ξ)| ≤ B (u, ξ)) :
    ∫⁻ q, ENNReal.ofReal (Real.exp (mlp a β lW v q)) * ‖g q‖ₑ ∂jlaw a β ≤
      ENNReal.ofReal Wm * ∫⁻ p, ENNReal.ofReal (B p) ∂((stdGaussian E).prod (stdGaussian E)) := by
  rw [lintegral_jlaw hβ hlW hv hg.eNorm]
  calc ∫⁻ u, ENNReal.ofReal (Real.exp (lW u)) * ∫⁻ ξ, ‖g (u, ystep a β v u ξ)‖ₑ ∂stdGaussian E ∂stdGaussian E
      ≤ ∫⁻ u, ENNReal.ofReal Wm * ∫⁻ ξ, ENNReal.ofReal (B (u, ξ)) ∂stdGaussian E ∂stdGaussian E := by
        refine lintegral_mono fun u => mul_le_mul' (ENNReal.ofReal_le_ofReal (hWm u))
          (lintegral_mono fun ξ => ?_)
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hb u ξ)
    _ = ENNReal.ofReal Wm * ∫⁻ p, ENNReal.ofReal (B p) ∂((stdGaussian E).prod (stdGaussian E)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_prod _ hBi.aestronglyMeasurable.aemeasurable.ennreal_ofReal]

theorem integrable_jlaw_of_le {a β : ℝ} (hβ : β ≠ 0) {lW : E → ℝ} (hlW : Measurable lW) {v : E → E}
    (hv : Measurable v) {Wm : ℝ} (hWm : ∀ u, Real.exp (lW u) ≤ Wm) {g : E × E → ℝ} (hg : Measurable g)
    {B : E × E → ℝ} (hBi : Integrable B ((stdGaussian E).prod (stdGaussian E)))
    (hb : ∀ u ξ, |g (u, ystep a β v u ξ)| ≤ B (u, ξ)) :
    Integrable (fun q => Real.exp (mlp a β lW v q) * g q) (jlaw a β) := by
  refine ⟨((Real.measurable_exp.comp (measurable_mlp hlW hv)).mul hg).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have e : ∀ q, ‖Real.exp (mlp a β lW v q) * g q‖ₑ =
      ENNReal.ofReal (Real.exp (mlp a β lW v q)) * ‖g q‖ₑ := fun q => by
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _),
      abs_of_pos (Real.exp_pos _)]
  simp_rw [e]
  calc _ ≤ _ := lintegral_jlaw_le hβ hlW hv hWm hg hBi hb
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBi.lintegral_lt_top

theorem integral_jlaw_le {a β : ℝ} (hβ : β ≠ 0) {lW : E → ℝ} (hlW : Measurable lW) {v : E → E}
    (hv : Measurable v) {Wm : ℝ} (hWm : ∀ u, Real.exp (lW u) ≤ Wm) {g : E × E → ℝ} (hg : Measurable g)
    (hg0 : ∀ q, 0 ≤ g q) {B : E × E → ℝ} (hBi : Integrable B ((stdGaussian E).prod (stdGaussian E)))
    (hb : ∀ u ξ, |g (u, ystep a β v u ξ)| ≤ B (u, ξ)) :
    ∫ q, Real.exp (mlp a β lW v q) * g q ∂jlaw a β ≤ Wm * ∫ p, B p ∂((stdGaussian E).prod (stdGaussian E)) := by
  have hB0 : ∀ p : E × E, 0 ≤ B p := fun p => (abs_nonneg _).trans (hb p.1 p.2)
  have hWm0 : 0 ≤ Wm := (Real.exp_pos _).le.trans (hWm 0)
  have hi := integrable_jlaw_of_le hβ hlW hv hWm hg hBi hb
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun q => mul_nonneg (Real.exp_pos _).le (hg0 q))
      hi.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hB0) hBi.aestronglyMeasurable]
  have e : ∀ q, ENNReal.ofReal (Real.exp (mlp a β lW v q) * g q) =
      ENNReal.ofReal (Real.exp (mlp a β lW v q)) * ‖g q‖ₑ := fun q => by
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, Real.eNorm_eq_ofReal (hg0 q)]
  simp_rw [e]
  rw [← ENNReal.toReal_ofReal hWm0, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBi.lintegral_lt_top.ne)
    (lintegral_jlaw_le hβ hlW hv hWm hg hBi hb)

/-- The Metropolis defect: for a `C`-Lipschitz `H`, `|E[e^{mlp} (H(y) - H(u))]| ≤ C W_m E B₂` under the bounds
`‖y - u‖ ≤ B₁` and `|r| ‖y - u‖ ≤ B₂`, `r` the log acceptance ratio. -/
theorem mh_defect {a β : ℝ} (hab : a ^ 2 + β ^ 2 = 1) (hβ : 0 < β) {lW : E → ℝ} (hlW : Measurable lW)
    {v : E → E} (hv : Measurable v) {Wm : ℝ} (hWm : ∀ u, Real.exp (lW u) ≤ Wm)
    {B₁ B₂ : E × E → ℝ} (hB₁ : Integrable B₁ ((stdGaussian E).prod (stdGaussian E)))
    (hB₂ : Integrable B₂ ((stdGaussian E).prod (stdGaussian E)))
    (hb₁ : ∀ u ξ, ‖ystep a β v u ξ - u‖ ≤ B₁ (u, ξ))
    (hb₂ : ∀ u ξ, |mlp a β lW v (ystep a β v u ξ, u) - mlp a β lW v (u, ystep a β v u ξ)| *
      ‖ystep a β v u ξ - u‖ ≤ B₂ (u, ξ))
    {C : ℝ} (hC : 0 ≤ C) {H : E → ℝ} (hH : LipR C H) :
    |∫ q, Real.exp (mlp a β lW v q) * (H q.2 - H q.1) ∂jlaw a β| ≤
      C * (Wm * ∫ p, B₂ p ∂((stdGaussian E).prod (stdGaussian E))) := by
  have hβ0 : β ≠ 0 := hβ.ne'
  have hm := measurable_mlp (a := a) (β := β) hlW hv
  have hHc := hH.continuous hC
  have hd : Measurable fun q : E × E => ‖q.2 - q.1‖ := (continuous_snd.sub continuous_fst).norm.measurable
  have hi1 : Integrable (fun q => Real.exp (mlp a β lW v q) * ‖q.2 - q.1‖) (jlaw a β) :=
    integrable_jlaw_of_le hβ0 hlW hv hWm hd hB₁ fun u ξ => by
      rw [abs_of_nonneg (norm_nonneg _)]; exact hb₁ u ξ
  have hr : Measurable fun q : E × E => |mlp a β lW v q.swap - mlp a β lW v q| * ‖q.2 - q.1‖ :=
    ((hm.comp measurable_swap).sub hm).abs.mul hd
  have hi2 : Integrable (fun q => Real.exp (mlp a β lW v q) *
      (|mlp a β lW v q.swap - mlp a β lW v q| * ‖q.2 - q.1‖)) (jlaw a β) :=
    integrable_jlaw_of_le hβ0 hlW hv hWm hr hB₂ fun u ξ => by
      rw [abs_of_nonneg (by positivity)]; exact hb₂ u ξ
  have hΔ : Measurable fun q : E × E => H q.2 - H q.1 :=
    (hHc.measurable.comp measurable_snd).sub (hHc.measurable.comp measurable_fst)
  have hK : Measurable fun q : E × E => min (Real.exp (mlp a β lW v q)) (Real.exp (mlp a β lW v q.swap)) :=
    (Real.measurable_exp.comp hm).min (Real.measurable_exp.comp (hm.comp measurable_swap))
  have hΔb : ∀ q : E × E, |H q.2 - H q.1| ≤ C * ‖q.2 - q.1‖ := fun q => hH q.2 q.1
  have hiP : Integrable (fun q => Real.exp (mlp a β lW v q) * (H q.2 - H q.1)) (jlaw a β) :=
    (hi1.const_mul C).mono' ((Real.measurable_exp.comp hm).mul hΔ).aestronglyMeasurable
      (Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have := mul_le_mul_of_nonneg_left (hΔb q) (Real.exp_pos (mlp a β lW v q)).le
        linarith)
  have hiK : Integrable (fun q => min (Real.exp (mlp a β lW v q)) (Real.exp (mlp a β lW v q.swap)) *
      (H q.2 - H q.1)) (jlaw a β) :=
    (hi1.const_mul C).mono' (hK.mul hΔ).aestronglyMeasurable
      (Eventually.of_forall fun q => by
        have h0 : 0 ≤ min (Real.exp (mlp a β lW v q)) (Real.exp (mlp a β lW v q.swap)) :=
          le_min (Real.exp_pos _).le (Real.exp_pos _).le
        have h1 := min_le_left (Real.exp (mlp a β lW v q)) (Real.exp (mlp a β lW v q.swap))
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
        have h2 := mul_le_mul h1 (hΔb q) (abs_nonneg _) (Real.exp_pos _).le
        linarith)
  -- detailed balance: the symmetric part integrates `H(y) - H(u)` to zero
  have hsym : ∫ q, min (Real.exp (mlp a β lW v q)) (Real.exp (mlp a β lW v q.swap)) * (H q.2 - H q.1)
      ∂jlaw a β = 0 := by
    have e : ∫ q, min (Real.exp (mlp a β lW v q.swap)) (Real.exp (mlp a β lW v q.swap.swap)) *
        (H q.swap.2 - H q.swap.1) ∂jlaw a β =
        ∫ q, min (Real.exp (mlp a β lW v q)) (Real.exp (mlp a β lW v q.swap)) * (H q.2 - H q.1) ∂jlaw a β :=
      integral_jlaw_swap hab
        (fun q => min (Real.exp (mlp a β lW v q)) (Real.exp (mlp a β lW v q.swap)) * (H q.2 - H q.1))
    have e2 : (fun q : E × E => min (Real.exp (mlp a β lW v q.swap)) (Real.exp (mlp a β lW v q.swap.swap)) *
        (H q.swap.2 - H q.swap.1)) =
        fun q => -(min (Real.exp (mlp a β lW v q)) (Real.exp (mlp a β lW v q.swap)) * (H q.2 - H q.1)) := by
      funext q
      rw [Prod.swap_swap, min_comm, Prod.snd_swap, Prod.fst_swap]
      ring
    rw [e2, integral_neg] at e
    linarith
  have hsplit : ∫ q, Real.exp (mlp a β lW v q) * (H q.2 - H q.1) ∂jlaw a β =
      ∫ q, (Real.exp (mlp a β lW v q) * (H q.2 - H q.1) -
        min (Real.exp (mlp a β lW v q)) (Real.exp (mlp a β lW v q.swap)) * (H q.2 - H q.1)) ∂jlaw a β := by
    rw [integral_sub hiP hiK, hsym, sub_zero]
  rw [hsplit]
  have hbd : ∫ q, Real.exp (mlp a β lW v q) * (|mlp a β lW v q.swap - mlp a β lW v q| * ‖q.2 - q.1‖)
      ∂jlaw a β ≤ Wm * ∫ p, B₂ p ∂((stdGaussian E).prod (stdGaussian E)) :=
    integral_jlaw_le hβ0 hlW hv hWm hr (fun q => by positivity) hB₂ fun u ξ => by
      rw [abs_of_nonneg (by positivity)]; exact hb₂ u ξ
  have hle : |∫ q, (Real.exp (mlp a β lW v q) * (H q.2 - H q.1) -
      min (Real.exp (mlp a β lW v q)) (Real.exp (mlp a β lW v q.swap)) * (H q.2 - H q.1)) ∂jlaw a β| ≤
      ∫ q, C * (Real.exp (mlp a β lW v q) * (|mlp a β lW v q.swap - mlp a β lW v q| * ‖q.2 - q.1‖))
        ∂jlaw a β := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hi2.const_mul C) (Eventually.of_forall fun q => ?_)
    have hpk := exp_sub_min_le (mlp a β lW v q) (mlp a β lW v q.swap)
    have hk0 : 0 ≤ Real.exp (mlp a β lW v q) - min (Real.exp (mlp a β lW v q)) (Real.exp (mlp a β lW v q.swap)) :=
      sub_nonneg.2 (min_le_left _ _)
    rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0]
    have h1 := mul_le_mul hpk (hΔb q) (abs_nonneg _) (by positivity)
    linarith
  rw [integral_const_mul] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left hbd hC)

end BcoDim.Oct30.Stage
