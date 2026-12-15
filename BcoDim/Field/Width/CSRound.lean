/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Width.CSRound
public import BcoDim.Field.Width.UPieces
public import BcoDim.Field.Width.SandStep
public import BcoDim.Field.Anchor.Spec.P1

@[expose] public section

/-!
# Lemma C.5 of the paper under a field noise: one round

The declarations of `BcoDim/Width/CSRound.lean` that read the law of a round, ported from `nuN d ν₀` to `nuF d κ` for a
noise law `κ : NoiseLaw (Euc d)`: the frozen mean `linAbarF` of the linear part, its integrability and its integrated
split, the bounds on the biases (`meanGF`, `meanHF`, `biasGF`, `biasHF` of `BcoDim/Field/Anchor/Spec/P1.lean`), and the
split (D2) of one round. The noise enters these only through the first marginal `gam d` of `nuF d κ` and through the
F lemmas of the earlier field files, so each proof is that of the N3 file. Every deterministic declaration of the N3 file
is used under its original name.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace
open BcoDim.Anchor

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Probability

namespace BcoDim.Width

variable {d : ℕ}

section Frozen

variable (p : LGPar d) (φ : Euc d → ℝ) (σ : ℝ) (κ : NoiseLaw (Euc d)) (t : ℕ) (s : LGState d)

/-- `Ā_t(v) = E_t A_t(v)`, the frozen mean of the linear part of the step at `v`. -/
noncomputable def linAbarF (v : Euc d) : ℝ := ∫ q, linA p φ σ t s v q.1 q.2 ∂(nuF d κ)

theorem integrable_rdGwF (hD : 0 ≤ p.Dmax) {φ : Euc d → ℝ} (hφ : Continuous φ) :
    Integrable (fun q : Euc d × ℝ => rdG p φ σ t s q.1 q.2) (nuF d κ) := by
  have hn : Integrable (fun q : Euc d × ℝ => ‖q.1‖) (nuF d κ) :=
    integrable_nu_fstF κ (by simpa using integrable_norm_pow_gam (d := d) 1)
  refine (hn.const_mul (p.Dmax * ‖ContinuousLinearMap.adjoint s.S‖)).mono'
    (measurable_rdGw p σ t s hφ).aestronglyMeasurable (ae_of_all _ fun q => ?_)
  rw [rdG, norm_smul, Real.norm_eq_abs]
  calc |rdD p φ σ t s q.1 q.2| * ‖ContinuousLinearMap.adjoint s.S q.1‖ ≤
      p.Dmax * (‖ContinuousLinearMap.adjoint s.S‖ * ‖q.1‖) :=
        mul_le_mul (abs_rdD_le p hD φ σ t s q.1 q.2) ((ContinuousLinearMap.adjoint s.S).le_opNorm q.1)
          (norm_nonneg _) hD
    _ = p.Dmax * ‖ContinuousLinearMap.adjoint s.S‖ * ‖q.1‖ := by ring

theorem integrable_linAF (hD : 0 ≤ p.Dmax) (hl : 0 ≤ p.lam) {φ : Euc d → ℝ} (hφ : Continuous φ) (v : Euc d) :
    Integrable (fun q : Euc d × ℝ => linA p φ σ t s v q.1 q.2) (nuF d κ) := by
  have hG := integrable_rdGwF p σ κ t s hD hφ
  have hH := integrable_rdHF p hD hl hφ σ κ t s
  have h := ((hG.inner_const (s.mu - v)).const_mul (-p.eta)).add
    (((hH.apply_continuousLinearMap (s.mu - v)).const_inner (s.mu - v)).const_mul (kap p / 2))
  refine h.congr (ae_of_all _ fun q => ?_)
  simp only [linA, Pi.add_apply]

/-- `Ā(v) = -η⟨ĝ, μ - v⟩ + (κ/2)⟨μ - v, Ĥ(μ - v)⟩`. -/
theorem integral_linAF (hD : 0 ≤ p.Dmax) (hl : 0 ≤ p.lam) {φ : Euc d → ℝ} (hφ : Continuous φ) (v : Euc d) :
    linAbarF p φ σ κ t s v =
      -p.eta * ⟪meanGF p φ σ κ t s, s.mu - v⟫ + kap p / 2 * ⟪s.mu - v, meanHF p φ σ κ t s (s.mu - v)⟫ := by
  have hG := integrable_rdGwF p σ κ t s hD hφ
  have hH := integrable_rdHF p hD hl hφ σ κ t s
  have e1 : ∫ q, ⟪rdG p φ σ t s q.1 q.2, s.mu - v⟫ ∂(nuF d κ) = ⟪meanGF p φ σ κ t s, s.mu - v⟫ := by
    rw [meanGF, real_inner_comm, ← integral_inner hG]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [real_inner_comm]
  have e2 := integral_inner_rdHF p hD hl hφ σ κ t s (s.mu - v)
  rw [linAbarF]
  simp only [linA]
  rw [integral_add ((hG.inner_const (s.mu - v)).const_mul (-p.eta))
      (((hH.apply_continuousLinearMap (s.mu - v)).const_inner (s.mu - v)).const_mul (kap p / 2)),
    integral_const_mul, integral_const_mul, e1, e2]


/-- **The mean part of one round**: with `κ = η/8`, the focus lemma at `y` and the bias bounds `c₁`, `c₂`,
`Ā(y) ≤ -(η/2)⟨ḡ, v⟩ + (η/2)(2 tr M + φ(y) - F + 2/n) + η c₁ + (κ/2) c₂`. -/
theorem linAbar_leF (hD : 0 ≤ p.Dmax) (hl : 0 ≤ p.lam) (he : 0 ≤ p.eta) (hkap : kap p = p.eta / 8)
    {φ : Euc d → ℝ} (hφ : Continuous φ) (y : Euc d) {r c₁ c₂ : ℝ}
    (hfocus : cloudMean φ s - φ y - 2 * trL (cloudM φ s) +
        p.lam / 8 * ⟪s.mu - y, cloudHess φ s (s.mu - y)⟫ - r ≤ ⟪cloudGrad φ s, s.mu - y⟫)
    (hA : |⟪s.mu - y, biasGF p φ σ κ t s⟫| ≤ c₁) (hB : |⟪s.mu - y, biasHF p φ σ κ t s (s.mu - y)⟫| ≤ c₂) :
    linAbarF p φ σ κ t s y ≤ -(p.eta / 2) * ⟪cloudGrad φ s, s.mu - y⟫ +
      p.eta / 2 * (2 * trL (cloudM φ s) + φ y - cloudMean φ s + r) + p.eta * c₁ + kap p / 2 * c₂ := by
  rw [integral_linAF p σ κ t s hD hl hφ y]
  have hmG : meanGF p φ σ κ t s = cloudGrad φ s - biasGF p φ σ κ t s := by rw [biasGF]; abel
  have hmH : meanHF p φ σ κ t s = p.lam • cloudHess φ s - biasHF p φ σ κ t s := by rw [biasHF]; abel
  rw [hmG, hmH, inner_sub_left (cloudGrad φ s) (biasGF p φ σ κ t s) (s.mu - y), sub_apply, smul_apply,
    inner_sub_right (s.mu - y) (p.lam • cloudHess φ s (s.mu - y)) (biasHF p φ σ κ t s (s.mu - y)),
    real_inner_smul_right, hkap]
  have h1 : ⟪biasGF p φ σ κ t s, s.mu - y⟫ ≤ c₁ := by
    rw [real_inner_comm]; exact (le_abs_self _).trans hA
  have h2 : -⟪s.mu - y, biasHF p φ σ κ t s (s.mu - y)⟫ ≤ c₂ := (neg_le_abs _).trans hB
  have hf := mul_le_mul_of_nonneg_left hfocus (by positivity : 0 ≤ p.eta / 2)
  have h1' := mul_le_mul_of_nonneg_left h1 he
  have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ p.eta / 8 / 2)
  nlinarith

variable (xs : Euc d)

theorem integrable_linCoefF (hD : 0 ≤ p.Dmax) (hl : 0 ≤ p.lam) {φ : Euc d → ℝ} (hφ : Continuous φ) :
    Integrable (fun q : Euc d × ℝ => linCoef p φ σ t s q.1 q.2 xs) (nuF d κ) := by
  have hG := integrable_rdGwF p σ κ t s hD hφ
  have hH := integrable_rdHF p hD hl hφ σ κ t s
  refine ((hG.smul (-p.eta)).add ((hH.apply_continuousLinearMap (s.mu - xs)).smul (kap p))).congr
    (ae_of_all _ fun q => ?_)
  simp only [linCoef, Pi.add_apply, Pi.smul_apply]

variable {s} in
/-- **(D2) for one round**: `A(y) + B(y) = Ā(y) + [A(x⋆) - Ā(x⋆)] + B(x⋆) + ⟨(X - E X) + E u, b⟩
+ (κ/2)(⟨b, H b⟩ - ⟨b, Ĥ b⟩)`, `b = x⋆ - y`. -/
theorem round_splitF (hSA : ∀ x, s.S (s.A x) = x) (hD : 0 ≤ p.Dmax) (hW : 0 ≤ p.Wmax) (hk : 0 ≤ kap p)
    (hl : 0 ≤ p.lam) (he : 0 ≤ p.eta) (hα : ‖alV s xs‖ ≤ p.D1) {φ : Euc d → ℝ} (hφ : Continuous φ) (y w : Euc d)
    (z : ℝ) :
    linA p φ σ t s y w z + quadB p φ σ t s y w z =
      linAbarF p φ σ κ t s y + (linA p φ σ t s xs w z - linAbarF p φ σ κ t s xs) + quadB p φ σ t s xs w z +
        ⟪(xCl p φ σ t s xs w z - ∫ q, xCl p φ σ t s xs q.1 q.2 ∂(nuF d κ)) +
            ∫ q, uVec p φ σ t s q.1 q.2 ∂(nuF d κ), xs - y⟫ +
        kap p / 2 * (⟪xs - y, rdH p φ σ t s w z (xs - y)⟫ - ⟪xs - y, meanHF p φ σ κ t s (xs - y)⟫) := by
  have hH := integrable_rdHF p hD hl hφ σ κ t s
  have hLc := integrable_linCoefF p σ κ t s xs hD hl hφ
  have hX := integrable_xClF p σ t s xs κ hφ hD hW hk hl he hα
  have hU : Integrable (fun q : Euc d × ℝ => uVec p φ σ t s q.1 q.2) (nuF d κ) := by
    refine (hX.sub hLc).congr (ae_of_all _ fun q => ?_)
    simp only [Pi.sub_apply]
    rw [← xVec_eq_xCl p φ σ t xs hSA q.1 q.2]
    abel
  -- the mean of the increment
  have hEX : ∫ q, xCl p φ σ t s xs q.1 q.2 ∂(nuF d κ) =
      ∫ q, linCoef p φ σ t s q.1 q.2 xs ∂(nuF d κ) + ∫ q, uVec p φ σ t s q.1 q.2 ∂(nuF d κ) := by
    rw [← integral_add hLc hU]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    exact (xVec_eq_xCl p φ σ t xs hSA q.1 q.2).symm
  -- the integrated split of `A`
  have hbar : linAbarF p φ σ κ t s y = linAbarF p φ σ κ t s xs +
      ⟪∫ q, linCoef p φ σ t s q.1 q.2 xs ∂(nuF d κ), xs - y⟫ + kap p / 2 * ⟪xs - y, meanHF p φ σ κ t s (xs - y)⟫ := by
    have hA := integrable_linAF p σ κ t s hD hl hφ xs
    have hc : Integrable (fun q : Euc d × ℝ => ⟪linCoef p φ σ t s q.1 q.2 xs, xs - y⟫) (nuF d κ) :=
      hLc.inner_const (xs - y)
    have hq : Integrable (fun q : Euc d × ℝ => kap p / 2 * ⟪xs - y, rdH p φ σ t s q.1 q.2 (xs - y)⟫) (nuF d κ) :=
      ((hH.apply_continuousLinearMap (xs - y)).const_inner (xs - y)).const_mul _
    have e1 : ∫ q, ⟪linCoef p φ σ t s q.1 q.2 xs, xs - y⟫ ∂(nuF d κ) =
        ⟪∫ q, linCoef p φ σ t s q.1 q.2 xs ∂(nuF d κ), xs - y⟫ := by
      rw [real_inner_comm, ← integral_inner hLc]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      simp only [real_inner_comm]
    have e2 : ∫ q, kap p / 2 * ⟪xs - y, rdH p φ σ t s q.1 q.2 (xs - y)⟫ ∂(nuF d κ) =
        kap p / 2 * ⟪xs - y, meanHF p φ σ κ t s (xs - y)⟫ := by
      rw [integral_const_mul, integral_inner_rdHF p hD hl hφ σ κ t s (xs - y)]
    rw [linAbarF, linAbarF]
    rw [show (fun q : Euc d × ℝ => linA p φ σ t s y q.1 q.2) = fun q =>
        linA p φ σ t s xs q.1 q.2 + ⟪linCoef p φ σ t s q.1 q.2 xs, xs - y⟫ +
          kap p / 2 * ⟪xs - y, rdH p φ σ t s q.1 q.2 (xs - y)⟫ from
        funext fun q => linA_split p φ σ t s q.1 q.2 xs y]
    have hAc : Integrable (fun q : Euc d × ℝ => linA p φ σ t s xs q.1 q.2 +
        ⟪linCoef p φ σ t s q.1 q.2 xs, xs - y⟫) (nuF d κ) := hA.add hc
    rw [integral_add hAc hq, integral_add hA hc, e1, e2]
  rw [linA_split p φ σ t s w z xs y, quadB_split p φ σ t s w z xs y, hbar, hEX,
    ← xVec_eq_xCl p φ σ t xs hSA w z]
  simp only [inner_add_left, inner_sub_left]
  ring

end Frozen

end BcoDim.Width
