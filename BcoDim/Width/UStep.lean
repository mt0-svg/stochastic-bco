/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.SandStep

@[expose] public section

/-!
# One round of the step of Lemma C.4 of the paper: the increment of (D1)

For a state `s` with `S A = I`, a comparator `x⋆`, `α = S(μ - x⋆)` and
`β = S ν`, the increment `X = -η g + κ H (μ - x⋆) + u` of (D1) (`linCoef + uVec` of `Width/Decomp.lean`) is, in closed
form (`xVec_eq_xCl`),

  `X = D F Sᵀ w - κλD Sᵀ α`,  `F = -η + κλ⟨w, α⟩ - κηλD(‖w‖² - 1)`,

so `⟨ν, X⟩ = D⟨w, β⟩F - κλD⟨β, α⟩` (`inner_xCl`). With the truncation `J = 1{|⟨α, w⟩| ≤ s_J ‖α‖}`,
`s_J = (2 log(2n³))^{1/2}`, and `‖α‖ ≤ D₁`, `1 ≤ s_J`:

  `|⟨ν, J X⟩| ≤ a₁ |⟨w, β⟩| + b₁ ‖β‖`  (`abs_inner_xJ_le`),

`a₁ = D_max(η + κλ s_J D₁ + κηλD_max(W_max² + 1))`, `b₁ = κλD_max s_J D₁` (`D ≠ 0` forces `‖w‖ ≤ W_max`).
Lemma C.3 of the paper (`mgf_centred_le_of_dom`, at `G = ⟨w, β⟩/‖β‖`) then gives **the step of Lemma C.4 of the paper**
(`integral_exp_inner_xJ_sub_le`):

  `∫ exp⟨ν, J X - E[J X]⟩ dν ≤ exp(γ_U ‖β‖²/2)`,  `γ_U = 40(a₁ + b₁)²`,

the paper's `γη²D_max²` with `γ = 40(1 + 2ϑ + ω)²` written out. Also `‖J X‖ ≤ (a₁ W_max + b₁)‖S‖` (`norm_xJ_le`).
-/

open MeasureTheory ProbabilityTheory Real Finset ContinuousLinearMap
open scoped RealInnerProductSpace
open BcoDim.Anchor

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Width

variable {d : ℕ}

/-- `α = S(μ - x⋆)`, the whitened offset of the comparator. -/
noncomputable def alV (s : LGState d) (xs : Euc d) : Euc d := s.S (s.mu - xs)

/-- The truncation level `s_J = (2 log(2n³))^{1/2}`. -/
noncomputable def sJ (n : ℕ) : ℝ := √(2 * log (2 * (n : ℝ) ^ 3))

/-- The truncation `J = 1{|⟨α, w⟩| ≤ s_J ‖α‖}`. -/
noncomputable def jInd (n : ℕ) (s : LGState d) (xs w : Euc d) : ℝ :=
  if |⟪alV s xs, w⟫| ≤ sJ n * ‖alV s xs‖ then 1 else 0

/-- The factor `F = -η + κλ⟨w, α⟩ - κηλD(‖w‖² - 1)` of the increment. -/
noncomputable def xFac (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ) (s : LGState d) (xs w : Euc d) (z : ℝ) : ℝ :=
  -p.eta + kap p * p.lam * ⟪w, alV s xs⟫ - kap p * p.eta * p.lam * rdD p φ σ t s w z * (‖w‖ ^ 2 - 1)

/-- The increment of (D1) in closed form, `X = D F Sᵀ w - κλD Sᵀ α`. -/
noncomputable def xCl (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ) (s : LGState d) (xs w : Euc d) (z : ℝ) :
    Euc d :=
  (rdD p φ σ t s w z * xFac p φ σ t s xs w z) • adjoint s.S w -
    (kap p * p.lam * rdD p φ σ t s w z) • adjoint s.S (alV s xs)

/-- The truncated increment `J X`. -/
noncomputable def xJ (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ) (s : LGState d) (xs w : Euc d) (z : ℝ) :
    Euc d :=
  jInd p.n s xs w • xCl p φ σ t s xs w z

/-- `a₁ = D_max(η + κλ s_J D₁ + κηλD_max(W_max² + 1))`. -/
noncomputable def aOne (p : LGPar d) : ℝ :=
  p.Dmax * (p.eta + kap p * p.lam * (sJ p.n * p.D1) + kap p * p.eta * p.lam * (p.Dmax * (p.Wmax ^ 2 + 1)))

/-- `b₁ = κλD_max s_J D₁`. -/
noncomputable def bOne (p : LGPar d) : ℝ := kap p * p.lam * p.Dmax * (sJ p.n * p.D1)

/-- `γ_U = 40(a₁ + b₁)²`, the variance factor of the step of Lemma C.4 of the paper. -/
noncomputable def gamU (p : LGPar d) : ℝ := 40 * (aOne p + bOne p) ^ 2

variable (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (t : ℕ) (s : LGState d) (xs : Euc d)

theorem inner_xCl (w : Euc d) (z : ℝ) (ν : Euc d) :
    ⟪ν, xCl p φ σ t s xs w z⟫ = rdD p φ σ t s w z * xFac p φ σ t s xs w z * ⟪w, s.S ν⟫ -
      kap p * p.lam * rdD p φ σ t s w z * ⟪s.S ν, alV s xs⟫ := by
  simp only [xCl, inner_sub_right, inner_smul_right, adjoint_inner_right]
  rw [real_inner_comm (s.S ν) w]

theorem xCl_of_rdD_eq_zero {w : Euc d} {z : ℝ} (h : rdD p φ σ t s w z = 0) : xCl p φ σ t s xs w z = 0 := by
  simp [xCl, h]

variable {s} in
/-- With `S A = I`, the increment `linCoef + uVec` of (D1) is `xCl`. -/
theorem xVec_eq_xCl (hSA : ∀ x, s.S (s.A x) = x) (w : Euc d) (z : ℝ) :
    linCoef p φ σ t s w z xs + uVec p φ σ t s w z = xCl p φ σ t s xs w z := by
  refine ext_inner_left ℝ fun ν => ?_
  rw [inner_xCl, inner_add_right]
  simp only [linCoef, uVec, inner_add_right, inner_smul_right]
  rw [sigma_rdG p φ σ t w z hSA, map_smul, inner_smul_right, inner_rdH, inner_rdH,
    real_inner_comm (rdG p φ σ t s w z) ν, inner_rdG, hSA w]
  simp only [xFac, alV, real_inner_self_eq_norm_sq]
  rw [real_inner_comm (s.S ν) w]
  ring

theorem sJ_nonneg (n : ℕ) : 0 ≤ sJ n := sqrt_nonneg _

/-- `|D|·|‖w‖² - 1| ≤ D_max(W_max² + 1)`: a nonzero read has `‖w‖ ≤ W_max`. -/
theorem abs_rdD_mul_le (hD : 0 ≤ p.Dmax) (w : Euc d) (z : ℝ) :
    |rdD p φ σ t s w z| * |‖w‖ ^ 2 - 1| ≤ p.Dmax * (p.Wmax ^ 2 + 1) := by
  by_cases h0 : rdD p φ σ t s w z = 0
  · rw [h0, abs_zero, zero_mul]
    positivity
  · have hw := norm_le_Wmax_of_rdD p h0
    have hw2 : ‖w‖ ^ 2 ≤ p.Wmax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
    have h1 : |‖w‖ ^ 2 - 1| ≤ p.Wmax ^ 2 + 1 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg ‖w‖]
    exact mul_le_mul (abs_rdD_le p hD φ σ t s w z) h1 (abs_nonneg _) hD

/-- **The domination of the truncated increment**: `|⟨ν, J X⟩| ≤ a₁ |⟨w, β⟩| + b₁ ‖β‖`, `β = S ν`. -/
theorem abs_inner_xJ_le (hD : 0 ≤ p.Dmax) (hk : 0 ≤ kap p) (hl : 0 ≤ p.lam) (he : 0 ≤ p.eta)
    (hα : ‖alV s xs‖ ≤ p.D1) (hsJ : 1 ≤ sJ p.n) (w : Euc d) (z : ℝ) (ν : Euc d) :
    |⟪ν, xJ p φ σ t s xs w z⟫| ≤ aOne p * |⟪w, s.S ν⟫| + bOne p * ‖s.S ν‖ := by
  have hD1 : 0 ≤ p.D1 := (norm_nonneg _).trans hα
  have hsJ0 : 0 ≤ sJ p.n := sJ_nonneg _
  have ha : 0 ≤ aOne p := by unfold aOne; positivity
  have hb : 0 ≤ bOne p := by unfold bOne; positivity
  unfold xJ jInd
  split_ifs with hJ
  · rw [one_smul, inner_xCl]
    obtain ⟨D, hDdef⟩ : ∃ D, D = rdD p φ σ t s w z := ⟨_, rfl⟩
    rw [← hDdef]
    have hDa : |D| ≤ p.Dmax := hDdef ▸ abs_rdD_le p hD φ σ t s w z
    have hDW : |D| * |‖w‖ ^ 2 - 1| ≤ p.Dmax * (p.Wmax ^ 2 + 1) := hDdef ▸ abs_rdD_mul_le p φ σ t s hD w z
    have hc : |⟪w, alV s xs⟫| ≤ sJ p.n * p.D1 := by
      rw [real_inner_comm]
      exact hJ.trans (mul_le_mul_of_nonneg_left hα hsJ0)
    have hc' : |⟪s.S ν, alV s xs⟫| ≤ ‖s.S ν‖ * (sJ p.n * p.D1) := by
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      calc ‖alV s xs‖ ≤ p.D1 := hα
        _ = 1 * p.D1 := (one_mul _).symm
        _ ≤ sJ p.n * p.D1 := mul_le_mul_of_nonneg_right hsJ hD1
    have hF : |xFac p φ σ t s xs w z| ≤
        p.eta + kap p * p.lam * |⟪w, alV s xs⟫| + kap p * p.eta * p.lam * (|D| * |‖w‖ ^ 2 - 1|) := by
      unfold xFac
      rw [← hDdef]
      have e1 : |-p.eta + kap p * p.lam * ⟪w, alV s xs⟫| ≤ p.eta + kap p * p.lam * |⟪w, alV s xs⟫| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_of_nonneg he, abs_mul, abs_of_nonneg (mul_nonneg hk hl)]
      have e2 : |kap p * p.eta * p.lam * D * (‖w‖ ^ 2 - 1)| =
          kap p * p.eta * p.lam * (|D| * |‖w‖ ^ 2 - 1|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ kap p * p.eta * p.lam)]
        ring
      refine (abs_sub _ _).trans ?_
      rw [e2]
      linarith
    have hDF : |D| * |xFac p φ σ t s xs w z| ≤ aOne p := by
      calc |D| * |xFac p φ σ t s xs w z| ≤
          |D| * (p.eta + kap p * p.lam * |⟪w, alV s xs⟫| + kap p * p.eta * p.lam * (|D| * |‖w‖ ^ 2 - 1|)) :=
            mul_le_mul_of_nonneg_left hF (abs_nonneg _)
        _ ≤ p.Dmax * (p.eta + kap p * p.lam * (sJ p.n * p.D1) +
            kap p * p.eta * p.lam * (p.Dmax * (p.Wmax ^ 2 + 1))) := by
            refine mul_le_mul hDa ?_ (by positivity) hD
            gcongr
        _ = aOne p := rfl
    calc |D * xFac p φ σ t s xs w z * ⟪w, s.S ν⟫ - kap p * p.lam * D * ⟪s.S ν, alV s xs⟫| ≤
        |D * xFac p φ σ t s xs w z * ⟪w, s.S ν⟫| + |kap p * p.lam * D * ⟪s.S ν, alV s xs⟫| := abs_sub _ _
      _ = |D| * |xFac p φ σ t s xs w z| * |⟪w, s.S ν⟫| + kap p * p.lam * |D| * |⟪s.S ν, alV s xs⟫| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hk, abs_of_nonneg hl]
      _ ≤ aOne p * |⟪w, s.S ν⟫| + kap p * p.lam * p.Dmax * (‖s.S ν‖ * (sJ p.n * p.D1)) := by
          gcongr
      _ = aOne p * |⟪w, s.S ν⟫| + bOne p * ‖s.S ν‖ := by unfold bOne; ring
  · rw [zero_smul, inner_zero_right, abs_zero]
    positivity

/-- `‖J X‖ ≤ (a₁ W_max + b₁) ‖S‖`. -/
theorem norm_xJ_le (hD : 0 ≤ p.Dmax) (hW : 0 ≤ p.Wmax) (hk : 0 ≤ kap p) (hl : 0 ≤ p.lam) (he : 0 ≤ p.eta)
    (hα : ‖alV s xs‖ ≤ p.D1) (hsJ : 1 ≤ sJ p.n) (w : Euc d) (z : ℝ) :
    ‖xJ p φ σ t s xs w z‖ ≤ (aOne p * p.Wmax + bOne p) * ‖s.S‖ := by
  have hD1 : 0 ≤ p.D1 := (norm_nonneg _).trans hα
  have ha : 0 ≤ aOne p := by unfold aOne; have := sJ_nonneg p.n; positivity
  have hb : 0 ≤ bOne p := by unfold bOne; have := sJ_nonneg p.n; positivity
  by_cases h0 : rdD p φ σ t s w z = 0
  · rw [xJ, xCl_of_rdD_eq_zero p φ σ t s xs h0, smul_zero, norm_zero]
    positivity
  · have hw := norm_le_Wmax_of_rdD p h0
    set v := xJ p φ σ t s xs w z
    have h1 := abs_inner_xJ_le p φ σ t s xs hD hk hl he hα hsJ w z v
    have h2 : |⟪w, s.S v⟫| ≤ p.Wmax * (‖s.S‖ * ‖v‖) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hw (s.S.le_opNorm v) (norm_nonneg _)
        ((norm_nonneg _).trans hw))
    have h3 : ‖s.S v‖ ≤ ‖s.S‖ * ‖v‖ := s.S.le_opNorm v
    have h4 : ‖v‖ ^ 2 ≤ (aOne p * p.Wmax + bOne p) * ‖s.S‖ * ‖v‖ := by
      rw [← real_inner_self_eq_norm_sq]
      calc ⟪v, v⟫ ≤ |⟪v, v⟫| := le_abs_self _
        _ ≤ aOne p * |⟪w, s.S v⟫| + bOne p * ‖s.S v‖ := h1
        _ ≤ aOne p * (p.Wmax * (‖s.S‖ * ‖v‖)) + bOne p * (‖s.S‖ * ‖v‖) := by gcongr
        _ = (aOne p * p.Wmax + bOne p) * ‖s.S‖ * ‖v‖ := by ring
    by_cases hv : ‖v‖ = 0
    · rw [hv]
      positivity
    · have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
      nlinarith


/-! ## The step of Lemma C.4 of the paper -/

theorem measurable_jInd (n : ℕ) (s : LGState d) (xs : Euc d) : Measurable (fun w : Euc d => jInd n s xs w) := by
  unfold jInd
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le (by fun_prop : Continuous fun w : Euc d => |⟪alV s xs, w⟫|).measurable measurable_const

theorem measurable_xJ {φ : Euc d → ℝ} (hφ : Continuous φ) :
    Measurable (fun q : Euc d × ℝ => xJ p φ σ t s xs q.1 q.2) := by
  have hD := measurable_rdD p hφ σ t s
  have hJ : Measurable (fun q : Euc d × ℝ => jInd p.n s xs q.1) := (measurable_jInd p.n s xs).comp measurable_fst
  unfold xJ xCl xFac
  fun_prop

/-- The law of `⟨W, u⟩/‖u‖` under the law of a round is standard Gaussian. -/
theorem map_nu_inner_div (ν₀ : ProbabilityMeasure ℝ) {u : Euc d} (hu : u ≠ 0) :
    (nuN d ν₀).map (fun q : Euc d × ℝ => ⟪q.1, u⟫ / ‖u‖) = gaussianReal 0 1 := by
  have hne : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have h1 : (fun q : Euc d × ℝ => ⟪q.1, u⟫ / ‖u‖) = (fun g => g / ‖u‖) ∘ (fun w : Euc d => ⟪w, u⟫) ∘ Prod.fst :=
    rfl
  have hfst : (nuN d ν₀).map Prod.fst = gam d := by simp [nuN]
  rw [h1, ← Measure.map_map (by fun_prop) ((by fun_prop : Measurable fun w : Euc d => ⟪w, u⟫).comp measurable_fst),
    ← Measure.map_map (by fun_prop) measurable_fst, hfst, map_inner_gam, Measure.map_map (by fun_prop) (by fun_prop)]
  have h2 : (fun g : ℝ => g / ‖u‖) ∘ (fun g => ‖u‖ * g) = id := by
    funext g
    simp only [Function.comp_apply, id_eq]
    field_simp
  rw [h2, Measure.map_id]

/-- **The step of Lemma C.4 of the paper** for one frozen state: with `‖α‖ ≤ D₁` and `1 ≤ s_J`,
`∫ exp⟨ν, J X - E[J X]⟩ dν ≤ exp(γ_U ‖S ν‖²/2)` for every `ν`. -/
theorem integral_exp_inner_xJ_sub_le {φ : Euc d → ℝ} (hφ : Continuous φ) (ν₀ : ProbabilityMeasure ℝ) (hD : 0 ≤ p.Dmax)
    (hW : 0 ≤ p.Wmax) (hk : 0 ≤ kap p) (hl : 0 ≤ p.lam) (he : 0 ≤ p.eta) (hα : ‖alV s xs‖ ≤ p.D1)
    (hsJ : 1 ≤ sJ p.n) (ν : Euc d) :
    ∫ q, exp ⟪ν, xJ p φ σ t s xs q.1 q.2 - ∫ q', xJ p φ σ t s xs q'.1 q'.2 ∂(nuN d ν₀)⟫ ∂(nuN d ν₀) ≤
      exp (gamU p * ‖s.S ν‖ ^ 2 / 2) := by
  have hm := measurable_xJ p σ t s xs hφ
  have hint : Integrable (fun q : Euc d × ℝ => xJ p φ σ t s xs q.1 q.2) (nuN d ν₀) :=
    Integrable.of_bound hm.aestronglyMeasurable _
      (ae_of_all _ fun q => norm_xJ_le p φ σ t s xs hD hW hk hl he hα hsJ q.1 q.2)
  obtain ⟨Z, hZ⟩ : ∃ Z : Euc d × ℝ → ℝ, Z = fun q => ⟪ν, xJ p φ σ t s xs q.1 q.2⟫ := ⟨_, rfl⟩
  have hZm : Measurable Z := by rw [hZ]; exact measurable_const.inner hm
  have hinner : (fun q : Euc d × ℝ => exp ⟪ν, xJ p φ σ t s xs q.1 q.2 - ∫ q', xJ p φ σ t s xs q'.1 q'.2 ∂(nuN d ν₀)⟫) =
      fun q => exp (1 * (Z q - ∫ q', Z q' ∂(nuN d ν₀))) := by
    funext q
    rw [hZ, one_mul, inner_sub_right, integral_inner hint]
  rw [hinner]
  have ha : 0 ≤ aOne p := by unfold aOne; have := sJ_nonneg p.n; have := (norm_nonneg _).trans hα; positivity
  have hb : 0 ≤ bOne p := by unfold bOne; have := sJ_nonneg p.n; have := (norm_nonneg _).trans hα; positivity
  by_cases hβ : s.S ν = 0
  · have h0 : ∀ q, Z q = 0 := fun q => by
      have h := abs_inner_xJ_le p φ σ t s xs hD hk hl he hα hsJ q.1 q.2 ν
      rw [hβ, inner_zero_right, abs_zero, mul_zero, norm_zero, mul_zero, add_zero] at h
      rw [hZ]
      exact abs_nonpos_iff.1 h
    simp [h0, hβ]
  · obtain ⟨G, hG⟩ : ∃ G : Euc d × ℝ → ℝ, G = fun q => ⟪q.1, s.S ν⟫ / ‖s.S ν‖ := ⟨_, rfl⟩
    have hGm : Measurable G := by rw [hG]; fun_prop
    have hlaw : (nuN d ν₀).map G = gaussianReal 0 1 := by rw [hG]; exact map_nu_inner_div ν₀ hβ
    have hnpos : 0 < ‖s.S ν‖ := norm_pos_iff.2 hβ
    have hdom : ∀ q, |Z q| ≤ aOne p * ‖s.S ν‖ * |G q| + bOne p * ‖s.S ν‖ := fun q => by
      have h := abs_inner_xJ_le p φ σ t s xs hD hk hl he hα hsJ q.1 q.2 ν
      have hGq : ‖s.S ν‖ * |G q| = |⟪q.1, s.S ν⟫| := by
        rw [hG]
        simp only
        rw [abs_div, abs_of_pos hnpos]
        field_simp
      rw [hZ]
      calc |⟪ν, xJ p φ σ t s xs q.1 q.2⟫| ≤ aOne p * |⟪q.1, s.S ν⟫| + bOne p * ‖s.S ν‖ := h
        _ = aOne p * ‖s.S ν‖ * |G q| + bOne p * ‖s.S ν‖ := by rw [mul_assoc, hGq]
    have h := (mgf_centred_le_of_dom hZm hGm hlaw (by positivity) (by positivity) hdom 1).2
    refine h.trans (exp_le_exp.2 (le_of_eq ?_))
    unfold gamU
    ring

end BcoDim.Width
