/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.UPieces

@[expose] public section

/-!
# Lemma C.5 of the paper: one round

For one frozen state `s` with `S A = I`; `b = x⋆ - y`,
`v = μ - y`.

* `integral_linA`: `Ā(y) = E A(y) = -η⟨ĝ, v⟩ + (κ/2)⟨v, Ĥ v⟩` (`linAbar`).
* `linAbar_le`: with `κ = η/8`, the focus lemma at `y` and bounds `c₁`, `c₂` on the biases,
  `Ā(y) ≤ -(η/2)⟨ḡ, v⟩ + (η/2)(2 tr M + φ(y) - F + 2/n) + η c₁ + (κ/2) c₂`.
* `round_split` (D2): `A(y) + B(y) = Ā(y) + [A(x⋆) - Ā(x⋆)] + B(x⋆) + ⟨(X - E X) + E u, b⟩ + (κ/2)(⟨b, H b⟩ - ⟨b, Ĥ b⟩)`.
* On the run: `Blk.kap_inner_rdH_run` (`κ⟨x, H_t x⟩ = ‖S_{t+1}x‖² - ‖S_t x‖²`).
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace
open BcoDim.Anchor

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Width

variable {d : ℕ}

section Frozen

variable (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (ν₀ : ProbabilityMeasure ℝ) (t : ℕ) (s : LGState d)

/-- `Ā_t(v) = E_t A_t(v)`, the frozen mean of the linear part of the step at `v`. -/
noncomputable def linAbar (v : Euc d) : ℝ := ∫ q, linA p φ σ t s v q.1 q.2 ∂(nuN d ν₀)

theorem measurable_rdGw {φ : Euc d → ℝ} (hφ : Continuous φ) :
    Measurable (fun q : Euc d × ℝ => rdG p φ σ t s q.1 q.2) := by
  have hD := measurable_rdD p hφ σ t s
  unfold rdG
  exact hD.smul ((ContinuousLinearMap.adjoint s.S).continuous.measurable.comp measurable_fst)

theorem integrable_rdGw (hD : 0 ≤ p.Dmax) {φ : Euc d → ℝ} (hφ : Continuous φ) :
    Integrable (fun q : Euc d × ℝ => rdG p φ σ t s q.1 q.2) (nuN d ν₀) := by
  have hn : Integrable (fun q : Euc d × ℝ => ‖q.1‖) (nuN d ν₀) :=
    integrable_nuN_fst ν₀ (by simpa using integrable_norm_pow_gam (d := d) 1)
  refine (hn.const_mul (p.Dmax * ‖ContinuousLinearMap.adjoint s.S‖)).mono'
    (measurable_rdGw p σ t s hφ).aestronglyMeasurable (ae_of_all _ fun q => ?_)
  rw [rdG, norm_smul, Real.norm_eq_abs]
  calc |rdD p φ σ t s q.1 q.2| * ‖ContinuousLinearMap.adjoint s.S q.1‖ ≤
      p.Dmax * (‖ContinuousLinearMap.adjoint s.S‖ * ‖q.1‖) :=
        mul_le_mul (abs_rdD_le p hD φ σ t s q.1 q.2) ((ContinuousLinearMap.adjoint s.S).le_opNorm q.1)
          (norm_nonneg _) hD
    _ = p.Dmax * ‖ContinuousLinearMap.adjoint s.S‖ * ‖q.1‖ := by ring

theorem integrable_linA (hD : 0 ≤ p.Dmax) (hl : 0 ≤ p.lam) {φ : Euc d → ℝ} (hφ : Continuous φ) (v : Euc d) :
    Integrable (fun q : Euc d × ℝ => linA p φ σ t s v q.1 q.2) (nuN d ν₀) := by
  have hG := integrable_rdGw p σ ν₀ t s hD hφ
  have hH := integrable_rdH p hD hl hφ σ ν₀ t s
  have h := ((hG.inner_const (s.mu - v)).const_mul (-p.eta)).add
    (((hH.apply_continuousLinearMap (s.mu - v)).const_inner (s.mu - v)).const_mul (kap p / 2))
  refine h.congr (ae_of_all _ fun q => ?_)
  simp only [linA, Pi.add_apply]

/-- `Ā(v) = -η⟨ĝ, μ - v⟩ + (κ/2)⟨μ - v, Ĥ(μ - v)⟩`. -/
theorem integral_linA (hD : 0 ≤ p.Dmax) (hl : 0 ≤ p.lam) {φ : Euc d → ℝ} (hφ : Continuous φ) (v : Euc d) :
    linAbar p φ σ ν₀ t s v =
      -p.eta * ⟪meanGN p φ σ ν₀ t s, s.mu - v⟫ + kap p / 2 * ⟪s.mu - v, meanHN p φ σ ν₀ t s (s.mu - v)⟫ := by
  have hG := integrable_rdGw p σ ν₀ t s hD hφ
  have hH := integrable_rdH p hD hl hφ σ ν₀ t s
  have e1 : ∫ q, ⟪rdG p φ σ t s q.1 q.2, s.mu - v⟫ ∂(nuN d ν₀) = ⟪meanGN p φ σ ν₀ t s, s.mu - v⟫ := by
    rw [meanGN, real_inner_comm, ← integral_inner hG]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [real_inner_comm]
  have e2 := integral_inner_rdH p hD hl hφ σ ν₀ t s (s.mu - v)
  rw [linAbar]
  simp only [linA]
  rw [integral_add ((hG.inner_const (s.mu - v)).const_mul (-p.eta))
      (((hH.apply_continuousLinearMap (s.mu - v)).const_inner (s.mu - v)).const_mul (kap p / 2)),
    integral_const_mul, integral_const_mul, e1, e2]

/-- **The mean part of one round**: with `κ = η/8`, the focus lemma at `y` and the bias bounds `c₁`, `c₂`,
`Ā(y) ≤ -(η/2)⟨ḡ, v⟩ + (η/2)(2 tr M + φ(y) - F + 2/n) + η c₁ + (κ/2) c₂`. -/
theorem linAbar_le (hD : 0 ≤ p.Dmax) (hl : 0 ≤ p.lam) (he : 0 ≤ p.eta) (hkap : kap p = p.eta / 8)
    {φ : Euc d → ℝ} (hφ : Continuous φ) (y : Euc d) {r c₁ c₂ : ℝ}
    (hfocus : cloudMean φ s - φ y - 2 * trL (cloudM φ s) +
        p.lam / 8 * ⟪s.mu - y, cloudHess φ s (s.mu - y)⟫ - r ≤ ⟪cloudGrad φ s, s.mu - y⟫)
    (hA : |⟪s.mu - y, biasGN p φ σ ν₀ t s⟫| ≤ c₁) (hB : |⟪s.mu - y, biasHN p φ σ ν₀ t s (s.mu - y)⟫| ≤ c₂) :
    linAbar p φ σ ν₀ t s y ≤ -(p.eta / 2) * ⟪cloudGrad φ s, s.mu - y⟫ +
      p.eta / 2 * (2 * trL (cloudM φ s) + φ y - cloudMean φ s + r) + p.eta * c₁ + kap p / 2 * c₂ := by
  rw [integral_linA p σ ν₀ t s hD hl hφ y]
  have hmG : meanGN p φ σ ν₀ t s = cloudGrad φ s - biasGN p φ σ ν₀ t s := by rw [biasGN]; abel
  have hmH : meanHN p φ σ ν₀ t s = p.lam • cloudHess φ s - biasHN p φ σ ν₀ t s := by rw [biasHN]; abel
  rw [hmG, hmH, inner_sub_left (cloudGrad φ s) (biasGN p φ σ ν₀ t s) (s.mu - y), sub_apply, smul_apply,
    inner_sub_right (s.mu - y) (p.lam • cloudHess φ s (s.mu - y)) (biasHN p φ σ ν₀ t s (s.mu - y)),
    real_inner_smul_right, hkap]
  have h1 : ⟪biasGN p φ σ ν₀ t s, s.mu - y⟫ ≤ c₁ := by
    rw [real_inner_comm]; exact (le_abs_self _).trans hA
  have h2 : -⟪s.mu - y, biasHN p φ σ ν₀ t s (s.mu - y)⟫ ≤ c₂ := (neg_le_abs _).trans hB
  have hf := mul_le_mul_of_nonneg_left hfocus (by positivity : 0 ≤ p.eta / 2)
  have h1' := mul_le_mul_of_nonneg_left h1 he
  have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ p.eta / 8 / 2)
  nlinarith

variable (xs : Euc d)

theorem integrable_linCoef (hD : 0 ≤ p.Dmax) (hl : 0 ≤ p.lam) {φ : Euc d → ℝ} (hφ : Continuous φ) :
    Integrable (fun q : Euc d × ℝ => linCoef p φ σ t s q.1 q.2 xs) (nuN d ν₀) := by
  have hG := integrable_rdGw p σ ν₀ t s hD hφ
  have hH := integrable_rdH p hD hl hφ σ ν₀ t s
  refine ((hG.smul (-p.eta)).add ((hH.apply_continuousLinearMap (s.mu - xs)).smul (kap p))).congr
    (ae_of_all _ fun q => ?_)
  simp only [linCoef, Pi.add_apply, Pi.smul_apply]

variable {s} in
/-- **(D2) for one round**: `A(y) + B(y) = Ā(y) + [A(x⋆) - Ā(x⋆)] + B(x⋆) + ⟨(X - E X) + E u, b⟩
+ (κ/2)(⟨b, H b⟩ - ⟨b, Ĥ b⟩)`, `b = x⋆ - y`. -/
theorem round_split (hSA : ∀ x, s.S (s.A x) = x) (hD : 0 ≤ p.Dmax) (hW : 0 ≤ p.Wmax) (hk : 0 ≤ kap p)
    (hl : 0 ≤ p.lam) (he : 0 ≤ p.eta) (hα : ‖alV s xs‖ ≤ p.D1) {φ : Euc d → ℝ} (hφ : Continuous φ) (y w : Euc d)
    (z : ℝ) :
    linA p φ σ t s y w z + quadB p φ σ t s y w z =
      linAbar p φ σ ν₀ t s y + (linA p φ σ t s xs w z - linAbar p φ σ ν₀ t s xs) + quadB p φ σ t s xs w z +
        ⟪(xCl p φ σ t s xs w z - ∫ q, xCl p φ σ t s xs q.1 q.2 ∂(nuN d ν₀)) +
            ∫ q, uVec p φ σ t s q.1 q.2 ∂(nuN d ν₀), xs - y⟫ +
        kap p / 2 * (⟪xs - y, rdH p φ σ t s w z (xs - y)⟫ - ⟪xs - y, meanHN p φ σ ν₀ t s (xs - y)⟫) := by
  have hH := integrable_rdH p hD hl hφ σ ν₀ t s
  have hLc := integrable_linCoef p σ ν₀ t s xs hD hl hφ
  have hX := integrable_xCl p σ t s xs ν₀ hφ hD hW hk hl he hα
  have hU : Integrable (fun q : Euc d × ℝ => uVec p φ σ t s q.1 q.2) (nuN d ν₀) := by
    refine (hX.sub hLc).congr (ae_of_all _ fun q => ?_)
    simp only [Pi.sub_apply]
    rw [← xVec_eq_xCl p φ σ t xs hSA q.1 q.2]
    abel
  -- the mean of the increment
  have hEX : ∫ q, xCl p φ σ t s xs q.1 q.2 ∂(nuN d ν₀) =
      ∫ q, linCoef p φ σ t s q.1 q.2 xs ∂(nuN d ν₀) + ∫ q, uVec p φ σ t s q.1 q.2 ∂(nuN d ν₀) := by
    rw [← integral_add hLc hU]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    exact (xVec_eq_xCl p φ σ t xs hSA q.1 q.2).symm
  -- the integrated split of `A`
  have hbar : linAbar p φ σ ν₀ t s y = linAbar p φ σ ν₀ t s xs +
      ⟪∫ q, linCoef p φ σ t s q.1 q.2 xs ∂(nuN d ν₀), xs - y⟫ + kap p / 2 * ⟪xs - y, meanHN p φ σ ν₀ t s (xs - y)⟫ := by
    have hA := integrable_linA p σ ν₀ t s hD hl hφ xs
    have hc : Integrable (fun q : Euc d × ℝ => ⟪linCoef p φ σ t s q.1 q.2 xs, xs - y⟫) (nuN d ν₀) :=
      hLc.inner_const (xs - y)
    have hq : Integrable (fun q : Euc d × ℝ => kap p / 2 * ⟪xs - y, rdH p φ σ t s q.1 q.2 (xs - y)⟫) (nuN d ν₀) :=
      ((hH.apply_continuousLinearMap (xs - y)).const_inner (xs - y)).const_mul _
    have e1 : ∫ q, ⟪linCoef p φ σ t s q.1 q.2 xs, xs - y⟫ ∂(nuN d ν₀) =
        ⟪∫ q, linCoef p φ σ t s q.1 q.2 xs ∂(nuN d ν₀), xs - y⟫ := by
      rw [real_inner_comm, ← integral_inner hLc]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      simp only [real_inner_comm]
    have e2 : ∫ q, kap p / 2 * ⟪xs - y, rdH p φ σ t s q.1 q.2 (xs - y)⟫ ∂(nuN d ν₀) =
        kap p / 2 * ⟪xs - y, meanHN p φ σ ν₀ t s (xs - y)⟫ := by
      rw [integral_const_mul, integral_inner_rdH p hD hl hφ σ ν₀ t s (xs - y)]
    rw [linAbar, linAbar]
    rw [show (fun q : Euc d × ℝ => linA p φ σ t s y q.1 q.2) = fun q =>
        linA p φ σ t s xs q.1 q.2 + ⟪linCoef p φ σ t s q.1 q.2 xs, xs - y⟫ +
          kap p / 2 * ⟪xs - y, rdH p φ σ t s q.1 q.2 (xs - y)⟫ from
        funext fun q => linA_split p φ σ t s q.1 q.2 xs y]
    have hAc : Integrable (fun q : Euc d × ℝ => linA p φ σ t s xs q.1 q.2 +
        ⟪linCoef p φ σ t s q.1 q.2 xs, xs - y⟫) (nuN d ν₀) := hA.add hc
    rw [integral_add hAc hq, integral_add hA hc, e1, e2]
  rw [linA_split p φ σ t s w z xs y, quadB_split p φ σ t s w z xs y, hbar, hEX,
    ← xVec_eq_xCl p φ σ t xs hSA w z]
  simp only [inner_add_left, inner_sub_left]
  ring

end Frozen

namespace Blk

variable {k : LGConst} {n : ℕ} (hb : Blk k d n)
include hb

/-- `κ⟨x, H_t x⟩ = ‖S_{t+1} x‖² - ‖S_t x‖²` on the run. -/
theorem kap_inner_rdH_run (φ : Euc d → ℝ) (σ : ℝ) (w : ℕ → Euc d) (z : ℕ → ℝ) (t : ℕ) (x : Euc d) :
    kap (anchorPar k d n) * ⟪x, rdH (anchorPar k d n) φ σ t ((anchorPar k d n).run φ σ w z t) (w t) (z t) x⟫ =
      ‖((anchorPar k d n).run φ σ w z (t + 1)).S x‖ ^ 2 - ‖((anchorPar k d n).run φ σ w z t).S x‖ ^ 2 := by
  rw [hb.norm_run_succ_S_sq φ σ w z t x, inner_rdH, real_inner_self_eq_norm_sq]
  ring

end Blk

end BcoDim.Width
