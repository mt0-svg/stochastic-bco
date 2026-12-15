/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Const.Peel

@[expose] public section

/-!
# The parameters of the count

`CountParams` extends the peel's parameters (`PeelParams`: the strength `κ_f`, the scale `λ'`, the regularisation `ε`,
the bound `ρ`, the solve's input bound `a_max`, the tilt's bound `c_max`, the prox's bound `t₀⋆`) with what the count
reads besides: the anchor's depth `D₁` and the origin's ratio `ρ_o`, the energy's bound and
start, the stage's shares `b_S`, `b_ng`, its error bound `e_N` and failure `p_st`, the solve's accuracy `σ̂`, bias share
`b_sv` and vote range `ℓ_B` with the vote's failure `p_v` a stage, the count's confidence `δ`, the failures `δ_T` of the
tilts and `δ_o` of the origin, and the count's absolute numbers (the comparator's level, the free energy's gap, the final
stage, the success level, the bounds `P̄` and `c̄_fin`).

The derived constants are those of the count, written exactly in the parameters (no value of the `1/18` point and
no bound on `K R₀/D` is used in them; the limits of the budget are a separate statement):

* the step `γ_a = R₀²/(2G)`, the solve's target `t_ς = σ̂² G²/(R₀² K)`, Freedman's level `λ_δ = log(2/δ)`;
* the energy's constants: `Γ_B = 2 E_max^{1/2} + 2 e_N R₀/G + 2 t₀⋆ R₀/G` (the error's norm enters through `e_N`,
  which is `L₀((π/2) n^{1/2} + t) + b_ng G/D` at the stage of the run, so its first part is `r_σ ℓ_f G/R₀`), `ω`,
  `ℓ_V`, `β_B`, `X_max`, the four parts of `c_sign` (noise, centre `s_g`, tilt, span `c_sp`), `span_E`, `pert`, `B_Π`,
  `m_E2`, `c_Z^B`;
* the lead and the potential: `c` (the summed lead, with the three terms of the sizes of the tilt written
  exactly), `c_ℓ`, `m_u`, `c'_pot(P)`, `P₀`; the output `c_out`, `A_lo`, `c_fin`; the good event's failure
  `K p_st + 2δ + K p_v + δ_T + δ_o`.

The martingales are written on the solve's whole error `ς = T - x*`, with the sign term
`Z = Z^ex + ⟪θ* - 2x*, ς⟫ - |ς|²`: `ς`, `x*`, `θ*` are functions of the run's state and the solve's output, while the
mean `ς̄` of the centred part `ς^c = ς - ς̄` is taken under the noise's law, which the class N3 leaves unknown. (M-ς) is Freedman's
inequality for `γ_a ⟪θ* - 2x*, ς⟫` truncated on the vote's event `{|ς| ≤ ℓ_V σ̂ G/R₀}` (which holds on the solve's
`{|ς^c| ≤ ℓ_B σ̂ G/R₀}`), with mean at most `γ_a Γ_B (G/R₀)(b_sv G/D + (ω t_ς p_v)^{1/2})` a stage (the bias and the
truncation's compensator), second moment at most `γ_a² Γ_B² (G/R₀)² ω t_ς` and range `γ_a Γ_B (G/R₀) ℓ_V σ̂ G/R₀`;
(B-ς) is the same for `|ς|²`; (M-u) for `a_j ⟪ς, u⟫`. Freedman's level is `(2Vλ)^{1/2} + bλ/3` (Bennett's bound
with Chernoff's parameter). At `p_v = n⁻⁵/K` the compensator `(K ω p_v)^{1/2}` is `ω^{1/2} n^{-5/2}`.

`CountParams.Valid` lists what the count uses: positivity, `D₁ ≤ D`, `δ ≤ 1`, the energy budget, the potential's
bound `P̄` as a post-fixed point, `c_fin ≤ c̄_fin`, the cut's cover of the sign step's noise, `E_max ≤ 2` and
`C₁, lo, clip, abortS ≥ 0`.
The ledgers' constants (`r`, `Γ_B G/R₀`, `pert_1 + m_E2`, `β_B σ̂²/2 + pert_2`, `b_sv D₁/D`) and the additive
term of Lemma "Lead of a smoothed gradient" of version 1.2 of the paper, `C₁ h + cmpLev G`, are named for the induction (Spec/Induction).
-/

open Real

namespace BcoDim

/-- The parameters of the count. -/
structure CountParams extends PeelParams where
  /-- The anchor's depth `D₁`, `|u| < D₁`, `|x₀ - u| ≤ (1 + √2) D₁`. -/
  D1 : ℝ
  /-- The origin's ratio, `|o| ≤ ρ_o D₁` on every path. -/
  ρo : ℝ
  /-- The bound of the energy, `E_k ≤ E_max G`. -/
  Emax : ℝ
  /-- The energy at the start, `E₀ ≤ E₀ G`. -/
  E0 : ℝ
  /-- The tilt's accuracy share `c_δ`. -/
  cδ : ℝ
  /-- The stage's share on the span. -/
  bS : ℝ
  /-- The stage's share of the non-Gaussian errors. -/
  bng : ℝ
  /-- The bound of the stage's error in norm on its event. -/
  eN : ℝ
  /-- The failure of a stage's event given its input. -/
  pst : ℝ
  /-- The solve's accuracy `σ̂`. -/
  σh : ℝ
  /-- The solve's bias share, `D |ς̄| ≤ b_sv G`. -/
  bsv : ℝ
  /-- The vote's range: on the vote's event `|ς^c| ≤ ℓ_B σ̂ G/R₀`. -/
  ℓB : ℝ
  /-- The failure of the vote at one stage (`n⁻⁵/K` at the run's parameters). -/
  pv : ℝ
  /-- The count's confidence `δ`. -/
  δc : ℝ
  /-- The failure of the tilts. -/
  δT : ℝ
  /-- The failure of the origin. -/
  δo : ℝ
  /-- The comparator's level in units of `G`, `e(u) ≤ f⋆ + cmpLev G`. -/
  cmpLev : ℝ
  /-- The free energy's gap in units of `G`. -/
  gapE : ℝ
  /-- The final stage's regularisation constant, `λ = G/(finReg R²)`. -/
  finReg : ℝ
  /-- The final stage's regret in units of `G`. -/
  finTol : ℝ
  /-- The success level, `Δ(z̄_fin) ≤ succLev G`. -/
  succLev : ℝ
  /-- The bound `P̄` of the potential, `P_k ≤ P̄ D²`. -/
  Pbar : ℝ
  /-- The bound `c̄_fin` of the output's mean excess. -/
  cfinBar : ℝ

namespace CountParams

variable (C : CountParams)

/-- The step `γ_a = R₀²/(2G)` of the accelerated method. -/
noncomputable def γa : ℝ := C.R0 ^ 2 / (2 * C.G)

/-- The solve's target accuracy `t_ς = σ̂² G²/(R₀² K)`. -/
noncomputable def tς : ℝ := C.σh ^ 2 * C.G ^ 2 / (C.R0 ^ 2 * C.K)

/-- Freedman's level `λ_δ = log(2/δ)`. -/
noncomputable def lamδ : ℝ := Real.log (2 / C.δc)

/-- The ratio `K R₀/D`. -/
noncomputable def kr : ℝ := C.K * C.R0 / C.D

/-- The bound `Γ_B G/R₀` of the weight `|θ* - 2x*|` of the solve's error in the sign term, in units of `G/R₀`:
`|θ*| ≤ 2E_max^{1/2} G/R₀` and the reflected proximal bound with `|T(q)| ≤ t₀⋆ + e_N`. -/
noncomputable def ΓB : ℝ := 2 * √C.Emax + 2 * C.eN * C.R0 / C.G + 2 * C.t0star * C.R0 / C.G

/-- The second moment of the solve's error in units of `t_ς`, `ω = 1 + K b_sv² R₀²/(σ̂² D²)`:
`E|ς|² = |ς̄|² + E|ς^c|² ≤ (b_sv G/D)² + t_ς = ω t_ς`. -/
noncomputable def omg : ℝ := 1 + C.K * C.bsv ^ 2 * C.R0 ^ 2 / (C.σh ^ 2 * C.D ^ 2)

/-- The range of the solve's error on the vote's event in units of `σ̂ G/R₀`, `ℓ_V = ℓ_B + b_sv R₀/(σ̂ D)`:
`|ς| ≤ |ς^c| + |ς̄| ≤ ℓ_B σ̂ G/R₀ + b_sv G/D`. -/
noncomputable def ℓV : ℝ := C.ℓB + C.bsv * C.R0 / (C.σh * C.D)

/-- Freedman's level of (B-ς) in units of `σ̂² G/2`, the mean included: `1 + ℓ_V (2ωλ_δ)^{1/2} + ℓ_V² λ_δ/3`
(`Σ_{j≤k} |ς_j|² ≤ β_B σ̂² G²/R₀² + K b_sv² G²/D²` on the event). -/
noncomputable def βB : ℝ := 1 + C.ℓV * √(2 * C.omg * C.lamδ) + C.ℓV ^ 2 * C.lamδ / 3

/-- The bound of `Σ_{j<k} |x*_j|²` at the energy's bound, `(16 E_max + 2 β_B σ̂² + 2 K b_sv² R₀²/D²) G²/R₀²`
(`|x*|² ≤ 2|T|² + 2|ς|²`, `Σ|T_j|² ≤ Σ|g_j|² ≤ 8 E_max G²/R₀²`). -/
noncomputable def Xmax : ℝ :=
  (16 * C.Emax + 2 * C.βB * C.σh ^ 2 + 2 * C.K * C.bsv ^ 2 * C.R0 ^ 2 / C.D ^ 2) * C.G ^ 2 / C.R0 ^ 2

/-- The noise part of the sign sums in units of `G`, `γ_a K (2 b_F G/λ')/G` (`c_W` at the window). -/
noncomputable def cnoise : ℝ := C.γa * C.K * (2 * C.bF * C.G / C.lam) / C.G

/-- The centre part of the sign sums in units of `G`, `s_g = γ_a (1 + ρ) c_max ((K X_max)^{1/2} + a_max + t₀⋆)/G`. -/
noncomputable def sg : ℝ :=
  C.γa * (1 + C.ρ) * C.cmax * (√(C.K * C.Xmax) + C.amax + C.t0star) / C.G

/-- The tilt part of the sign sums in units of `G`, `γ_a K (2 (κ_f/λ') δ_t)²/(ε G)` (`8 c_δ` at the tilt's accuracy). -/
noncomputable def ctilt : ℝ := C.γa * C.K * (2 * (C.κf / C.lam) * C.δt) ^ 2 / (C.ε * C.G)

/-- The span part of the sign sums in units of `G`, `c_sp = γ_a K ((b_F + b_S) G/D)²/(ε G)`. -/
noncomputable def csp : ℝ := C.γa * C.K * ((C.bF + C.bS) * C.G / C.D) ^ 2 / (C.ε * C.G)

/-- The constant of the sign sums, `γ_a Σ_{j≤k} (Z^ex_j)₋ ≤ c_sign G`. -/
noncomputable def csign : ℝ := C.cnoise + C.sg + C.ctilt + C.csp

/-- The span's term of the energy, `span_E = (K R₀/D)(2 b_S E_max^{1/2} + (b_S²/2) R₀/D)`. -/
noncomputable def spanE : ℝ := C.kr * (2 * C.bS * √C.Emax + C.bS ^ 2 / 2 * (C.R0 / C.D))

/-- The solve's perturbation of the energy, `pert = (K R₀/(2D))(Γ_B b_sv + b_sv² R₀/D)`. -/
noncomputable def pert : ℝ := C.kr / 2 * (C.ΓB * C.bsv + C.bsv ^ 2 * (C.R0 / C.D))

/-- The sign, perturbation and square terms of the energy, `B_Π = c_sign + pert + β_B σ̂²/2`. -/
noncomputable def Bpi : ℝ := C.csign + C.pert + C.βB * C.σh ^ 2 / 2

/-- The common factor of the levels of (M-ς) and (M-u): Freedman's variance and range terms and the vote's
compensator, `(ωλ_δ/2)^{1/2} + ℓ_V λ_δ/6 + (K ω p_v)^{1/2}/2`. -/
noncomputable def mLev : ℝ := √(C.omg * C.lamδ / 2) + C.ℓV * C.lamδ / 6 + √(C.K * C.omg * C.pv) / 2

/-- The level of (M-ς) in units of `G`, besides the means `γ_a Γ_B (G/R₀)(b_sv G/D)` a stage (which are in `pert`):
`Γ_B σ̂ mLev`. -/
noncomputable def mE2 : ℝ := C.ΓB * C.σh * C.mLev

/-- The bound of the upper sums of the sign terms, `Σ_{j≤k} Z^ex_j ≤ c_Z^B G/γ_a`. -/
noncomputable def cZB : ℝ := C.E0 + C.spanE + C.pert + C.βB * C.σh ^ 2 / 2 + C.mE2

/-- The bound `|p| ≤ (1 + 2ρ_o) D₁/λ'` of the lead's offset `p = 2 c_o - Π_S x_u^m`, times `λ'`. -/
noncomputable def pOff : ℝ := (1 + 2 * C.ρo) * C.D1

/-- The lead's constant in units of `τ₀` (the summed lead, with the three tilt terms of the sizes of the tilt
exact): the levels `2 λ' c_Z^B G/(γ_a τ₀ K)`, the noise `4 b_F G/τ₀`, the base
`(κ_f/λ')((2 lo + 1) C₁ h + cmpLev G)/τ₀`, the tilt `2 c_max p/τ₀ + λ' c_max²/(ε τ₀) + ε p²/(4 λ' τ₀)` with
`p = (1 + 2ρ_o) D₁`, and the span `λ'((b_F + b_S) G/D)²/(ε τ₀)`. -/
noncomputable def cLead : ℝ :=
  2 * C.lam * C.cZB * C.G / (C.γa * C.τ0 * C.K) + 4 * C.bF * C.G / C.τ0 +
    C.κf / C.lam * ((2 * C.lo + 1) * C.C1 * C.h + C.cmpLev * C.G) / C.τ0 +
    (2 * C.cmax * C.pOff / C.τ0 + C.lam * C.cmax ^ 2 / (C.ε * C.τ0) + C.ε * C.pOff ^ 2 / (4 * C.lam * C.τ0)) +
    C.lam * ((C.bF + C.bS) * C.G / C.D) ^ 2 / (C.ε * C.τ0)

/-- The lead's share of the potential in units of `D²`, `c_ℓ = γ_a K² c τ₀/D²`. -/
noncomputable def cℓ : ℝ := C.γa * C.K ^ 2 * C.cLead * C.τ0 / C.D ^ 2

/-- The level of (M-u) in units of `D²`, besides the means `a_j |u| b_sv G/D` (which are in `c'_pot`):
`(K R₀/D)(D₁/D) σ̂ mLev`. -/
noncomputable def mu : ℝ := C.kr * (C.D1 / C.D) * C.σh * C.mLev

/-- The comparator's level of the smoothed loss in units of `G`, `Φ(u) ≤ f⋆ + (cmpLev + gapE) G`. -/
noncomputable def uLev : ℝ := C.cmpLev + C.gapE

/-- The potential's constant at a bound `P` of `P_k/D²` (the potential lemma):
`b_F + b_S (1 + (2P + 2 uLev (K R₀/D)²/2)^{1/2}) + (K R₀/D)(b_S E_max^{1/2} + (b_S²/2) R₀/D) + B_Π + 2 m_E2 + b_sv`. -/
noncomputable def cpot (P : ℝ) : ℝ :=
  C.bF + C.bS * (1 + √(2 * P + C.uLev * C.kr ^ 2)) +
    C.kr * (C.bS * √C.Emax + C.bS ^ 2 / 2 * (C.R0 / C.D)) + C.Bpi + 2 * C.mE2 + C.bsv

/-- The potential at the start, `P₀ = (1/2)(1 + √2)² D₁²`. -/
noncomputable def P0 : ℝ := (1 + √2) ^ 2 * C.D1 ^ 2 / 2

/-- The lower bound `A_K ≥ A_lo D²/G`, `A_lo = (K R₀/D)²/8`. -/
noncomputable def Alo : ℝ := C.kr ^ 2 / 8

/-- The output's constant, `Φ(x_K) - f⋆ ≤ c_out G` (the output lemma). -/
noncomputable def cout : ℝ :=
  C.uLev + (C.P0 / C.D ^ 2 + C.mu) / C.Alo + 2 * C.cLead * C.τ0 / C.G + C.cpot C.Pbar

/-- The final stage's constant, `E[Δ(z̄_fin) 1_A] ≤ c_fin G` (the output of a run). -/
noncomputable def cfin : ℝ := C.cout + (C.gapE + 4 * C.cout) / (2 * C.finReg) + C.finTol

/-- The failure of the good event given link 1's, `K p_st + 2δ + K p_v + δ_T + δ_o` (the events lemma). -/
noncomputable def pA0 : ℝ := C.K * C.pst + 2 * C.δc + C.K * C.pv + C.δT + C.δo

/-- The truncation radius of the solve's error, `r = ℓ_V σ̂ G/R₀` (the ledgers' increments vanish off `‖ς‖ ≤ r`). -/
noncomputable def rς : ℝ := C.ℓV * C.σh * C.G / C.R0

/-- The bound `Γ_B G/R₀` of the weight `θ* - 2x*` (the ledgers set a larger weight to `0`). -/
noncomputable def wB : ℝ := C.ΓB * C.G / C.R0

/-- The ledger of (M-ς) in units of `G`, its means and its level: `pert_1 + m_E2`, `pert_1 = (K R₀/(2D)) Γ_B b_sv`. -/
noncomputable def mς : ℝ := C.kr / 2 * C.ΓB * C.bsv + C.mE2

/-- The ledger of (B-ς) in units of `G`, its means and its level: `β_B σ̂²/2 + pert_2`,
`pert_2 = (K R₀/(2D)) b_sv² R₀/D`. -/
noncomputable def bς : ℝ := C.βB * C.σh ^ 2 / 2 + C.kr / 2 * (C.bsv ^ 2 * (C.R0 / C.D))

/-- The bias's share of (M-u) in units of `G` a unit of weight, `b_sv D₁/D`. -/
noncomputable def bu : ℝ := C.bsv * C.D1 / C.D

/-- The additive term of Lemma "Lead of a smoothed gradient" of version 1.2 of the paper at the comparator, `L_c = C₁ h + cmpLev G`. -/
noncomputable def leadAdd : ℝ := C.C1 * C.h + C.cmpLev * C.G

/-- The inequalities of the count. -/
structure Valid : Prop where
  D1_pos : 0 < C.D1
  D1_le : C.D1 ≤ C.D
  ρo_nonneg : 0 ≤ C.ρo
  Emax_pos : 0 < C.Emax
  E0_pos : 0 < C.E0
  cδ_pos : 0 < C.cδ
  bS_nonneg : 0 ≤ C.bS
  bng_nonneg : 0 ≤ C.bng
  eN_nonneg : 0 ≤ C.eN
  pst_nonneg : 0 ≤ C.pst
  σh_pos : 0 < C.σh
  bsv_pos : 0 < C.bsv
  ℓB_nonneg : 0 ≤ C.ℓB
  pv_nonneg : 0 ≤ C.pv
  δc_pos : 0 < C.δc
  /-- `δ ≤ 1`, so that `λ_δ ≥ log 2`. -/
  δc_le : C.δc ≤ 1
  δT_nonneg : 0 ≤ C.δT
  δo_nonneg : 0 ≤ C.δo
  cmpLev_pos : 0 < C.cmpLev
  gapE_pos : 0 < C.gapE
  finReg_pos : 0 < C.finReg
  finTol_pos : 0 < C.finTol
  succLev_pos : 0 < C.succLev
  Pbar_pos : 0 < C.Pbar
  cfinBar_pos : 0 < C.cfinBar
  /-- The budget: `E₀ + span_E + B_Π + m_E2 ≤ E_max` (the energy lemma). -/
  budget : C.E0 + C.spanE + C.Bpi + C.mE2 ≤ C.Emax
  /-- The potential's bound is a post-fixed point (the potential lemma):
  `P₀/D² + c_ℓ + m_u + (1/2)(K R₀/D)² c'_pot(P̄) ≤ P̄`. -/
  pot : C.P0 / C.D ^ 2 + C.cℓ + C.mu + C.kr ^ 2 / 2 * C.cpot C.Pbar ≤ C.Pbar
  /-- The output's mean excess, `c_fin ≤ c̄_fin`. -/
  cfin_le : C.cfin ≤ C.cfinBar
  /-- The cut covers the sign step's noise (the cut constant lemma, `Abs.cut2_ge` at `τ₀ = G/τDen`): `2G ≤ cut2 τ₀`, so
  that `N_e C_B h/(τ₀ b₀) ≤ 2 b_F G C_B/(τ₀ C_b) ≤ ρ` on the stage's event. -/
  noise_cut : 2 * C.G ≤ C.cut2 * C.τ0
  /-- The stage's centre: `E_max ≤ 2`, so that `Φ(y) - f⋆ ≤ 2 E_max G ≤ 4G` at the centre of every stage. -/
  Emax_le : C.Emax ≤ 2
  /-- The anchor's level constant, the origin's level ratio, the clip and the stage's abort radius are nonnegative
  (`C₁ = 1`, `lo = 37/2`, `clip = 28`, `abortS = 12` at the point). -/
  C1_nonneg : 0 ≤ C.C1
  lo_nonneg : 0 ≤ C.lo
  clip_nonneg : 0 ≤ C.clip
  abortS_nonneg : 0 ≤ C.abortS

end CountParams

end BcoDim
