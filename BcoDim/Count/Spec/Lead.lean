/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Count.Spec.Sign

@[expose] public section

/-!
# Interface: the lead of one stage, its sum over a run, and the output

Notation of `BcoDim.Count.Spec.Sign`. At a stage, `q` is a subgradient of the kernel `M` at the query
`y* = o + λ' z*` of the exact resolvent, `g = (κ_f/λ') q` the subgradient of the peeled function `ψ̃` at `z*`, split
as `g = d + (ĉ - ε w*)` with `d ∈ S^⊥` the kept part's subgradient and `ĉ - ε w*` its part on the span (the held
span lemma, item (i)). The frame is centred at the anchor `m₀`: `o - m₀ = λ' c_o` with `c_o ∈ S`, `u - m₀ = λ' x_u`
for the comparator `u`.

* `leadGap`: `Λ = ⟪g, z*⟫ - ψ̃(z*)`.
* `LeadStageSpec` (the lead at a stage): from the lead of a smoothed gradient at `y*`, `Λ ≥ 0` and
  `⟪d, x_u⟫ ≤ 2Λ + (κ_f/λ'²) L_c + (‖ĉ‖ + ε‖w*‖)‖2 c_o - Π_S x_u‖ - 2 (κ_f/λ'²)(M o - f⋆)`, with `L_c` the additive
  term of that lemma (`cmpLev G + C₁ h`).
* `LambdaBoundSpec` (the bound on the gap): `Λ ≤ Z + N_e/λ' + (κ_f/λ'²)(M o - f⋆) + (‖ĉ‖ + L)‖w*‖ - ε‖w*‖²`.
* `LeadSumSpec` (the summed lead, on reals): the lead `λ' Σ_{j≤k} ℓ_j` of the stages `0, ..., k` of a run of at most
  `K` stages, from the lead at a stage and the bound on the gap at each stage, and a bound of the upper sum of the sign
  terms.
* `OutputSpec` (the output lemma, on reals): the output's excess from the potential at the last stage.
-/

open scoped RealInnerProductSpace

open Finset

namespace BcoDim.Count

/-- The gap `Λ = ⟪g, z⟫ - ψ̃(z)` of the peeled function at `z` with the subgradient `g = (κ_f/λ') q`. -/
noncomputable def leadGap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : E → ℝ) (o : E)
    (lam κf : ℝ) (q z : E) : ℝ :=
  ⟪(κf / lam) • q, z⟫ - peelLevel M o lam κf z

/-- The lead at a stage: `q` is a subgradient of `M` at `y = o + λ' z`, the lead of a smoothed gradient holds at `y`
with the additive term `L_c`, `(κ_f/λ') q = d + (c - ε w)` with `d ∈ S^⊥` and `c, w ∈ S`, and the frame is centred at
`m₀` with `o - m₀ = λ' c_o`, `c_o ∈ S`, `u - m₀ = λ' x_u`. Then `Λ ≥ 0` and the lead of the kept part on the comparator
is bounded. -/
def LeadStageSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (S : Submodule ℝ E)
    (M : E → ℝ) (o m₀ u q z d c w co xu : E) (lam κf ε fs Lc : ℝ),
    0 < lam → 0 < κf → 0 ≤ ε → 0 ≤ Lc →
    (∀ v, M (o + lam • z) + ⟪q, v - (o + lam • z)⟫ ≤ M v) →
    ⟪q, u - m₀⟫ ≤ 2 * ⟪q, (o + lam • z) - m₀⟫ + Lc - 2 * (M (o + lam • z) - fs) →
    (κf / lam) • q = d + (c - ε • w) →
    d ∈ Sᗮ → c ∈ S → w ∈ S → co ∈ S →
    o - m₀ = lam • co → u - m₀ = lam • xu →
    0 ≤ leadGap M o lam κf q z ∧
      ⟪d, xu⟫ ≤ 2 * leadGap M o lam κf q z + κf / lam ^ 2 * Lc
        + (‖c‖ + ε * ‖w‖) * ‖(2 : ℝ) • co - S.starProjection xu‖ - 2 * (κf / lam ^ 2) * (M o - fs)

/-- The bound on the gap: in the setting of the sign step with a tilt (`x ∈ S^⊥` the kept part, `w ∈ S`, the cut bound
`N_e` with `N_e/(λ' b₀) = ρ κ_f/λ'²`, `ρ ≤ 1`, `λ'‖x‖ ≤ R`), with `θ* ∈ S^⊥`, `M ≥ f⋆` and the split
`(κ_f/λ') q = (θ* - Π_{S^⊥} e - x) + (c - ε w)` of the subgradient at the query, the gap `Λ` at `z = x + w` is at most
`⟪θ* - x, x⟫ + N_e/λ' + (κ_f/λ'²)(M o - f⋆) + (‖c‖ + L)‖w‖ - ε‖w‖²`, `L = N_e/R + ‖Π_S e‖`. -/
def LambdaBoundSpec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (S : Submodule ℝ E)
    (M : E → ℝ) (o e q c θs x w : E) (lam κf ε b₀ R Ne ρ fs : ℝ),
    ConvexOn ℝ Set.univ M → 0 < lam → 0 < κf → 0 < b₀ → 0 < R → 0 ≤ ρ → ρ ≤ 1 →
    (∀ y, M y ≤ M o + b₀ → ‖y - o‖ ≤ R → |⟪e, y - o⟫| ≤ Ne) →
    Ne / (lam * b₀) = ρ * (κf / lam ^ 2) →
    θs ∈ Sᗮ → c ∈ S → x ∈ Sᗮ → w ∈ S → lam * ‖x‖ ≤ R →
    (∀ v, fs ≤ M v) →
    (κf / lam) • q = (θs - Sᗮ.starProjection e - x) + (c - ε • w) →
    leadGap M o lam κf q (x + w) ≤
      ⟪θs - x, x⟫ + Ne / lam + κf / lam ^ 2 * (M o - fs)
        + (‖c‖ + (Ne / R + ‖S.starProjection e‖)) * ‖w‖ - ε * ‖w‖ ^ 2

/-- The summed lead on reals: at the stages `j = 0, ..., k` of a run of at most `K` stages, the lead
`ℓ_j = 2Λ_j + (κ_f/λ'²) L_c + (c_j + ε w_j) p_j` (the lead at a stage, `c_j = ‖ĉ_j‖`, `w_j = ‖w*_j‖`,
`p_j = ‖2c_o - Π_S x_u‖`) with `Λ_j ≤ Z_j + N_j/λ' + (κ_f/λ'²) lev + (c_j + L_j) w_j - ε w_j²` (the bound on the
gap, `lev = M o - f⋆`), the bounds `N_j ≤ N`, `c_j ≤ c_m`, `λ' p_j ≤ P`, `L_j ≤ L_m` and `Σ_{j≤k} Z_j ≤ Z_s`. Then
`λ' Σ_{j≤k} ℓ_j ≤ 2λ' Z_s + K (2N + (κ_f/λ')(2 lev + L_c) + 2 c_m P + λ' c_m²/ε + ε P²/(4λ') + λ' L_m²/ε)`. -/
def LeadSumSpec : Prop :=
  ∀ (k K : ℕ) (ℓ Λ Z N cn pn L wn : ℕ → ℝ) (lam κf ε Lc lev Zs Nmax cm P Lm : ℝ),
    0 < lam → 0 < κf → 0 < ε → 0 ≤ Lc → 0 ≤ lev → k + 1 ≤ K →
    (∀ j ≤ k, ℓ j = 2 * Λ j + κf / lam ^ 2 * Lc + (cn j + ε * wn j) * pn j) →
    (∀ j ≤ k, Λ j ≤ Z j + N j / lam + κf / lam ^ 2 * lev + (cn j + L j) * wn j - ε * wn j ^ 2) →
    (∀ j ≤ k, 0 ≤ wn j) →
    (∀ j ≤ k, 0 ≤ N j ∧ N j ≤ Nmax) →
    (∀ j ≤ k, 0 ≤ cn j ∧ cn j ≤ cm) →
    (∀ j ≤ k, 0 ≤ pn j ∧ lam * pn j ≤ P) →
    (∀ j ≤ k, 0 ≤ L j ∧ L j ≤ Lm) →
    ∑ j ∈ range (k + 1), Z j ≤ Zs →
    lam * ∑ j ∈ range (k + 1), ℓ j ≤
      2 * lam * Zs + K * (2 * Nmax + κf / lam * (2 * lev + Lc) + 2 * cm * P + lam * cm ^ 2 / ε
        + ε * P ^ 2 / (4 * lam) + lam * Lm ^ 2 / ε)

/-- The output lemma on reals: the potential `P_K ≥ A_K (Φ(x_K) - Φ(u))` at the last stage is at most
`(P₀/D² + m_u) D² + a_K c τ₀ K + A_K c'_pot G`, with `a_K² = γ_a A_K`, `A_K ≥ γ_a K²/4`, `A_K ≥ A_lo D²/G` and
`Φ(u) - f⋆ ≤ uLev G`. Then `Φ(x_K) - f⋆ ≤ (uLev + (P₀/D² + m_u)/A_lo + 2 c τ₀/G + c'_pot) G`. -/
def OutputSpec : Prop :=
  ∀ (K : ℕ) (Φx Φu fs PK AK aK γa cL τ0 G D P0D mu Alo cpot uLev : ℝ),
    1 ≤ K → 0 < G → 0 < D → 0 < γa → 0 < Alo → 0 ≤ cL → 0 ≤ τ0 → 0 ≤ P0D + mu → 0 ≤ aK →
    aK ^ 2 = γa * AK → γa * K ^ 2 / 4 ≤ AK → Alo * D ^ 2 / G ≤ AK →
    AK * (Φx - Φu) ≤ PK →
    PK ≤ (P0D + mu) * D ^ 2 + aK * cL * τ0 * K + AK * cpot * G →
    Φu - fs ≤ uLev * G →
    Φx - fs ≤ (uLev + (P0D + mu) / Alo + 2 * cL * τ0 / G + cpot) * G

end BcoDim.Count
