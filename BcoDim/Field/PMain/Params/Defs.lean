/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.Point
public import BcoDim.Field.Link1.Six
public import BcoDim.Field.Stage.Spec
public import BcoDim.PMain.Spec.SolveRegime

/-!
# The point of the run by route PS for random losses as a function of the dimension and the scale

The field copy of BcoDim/PMain/Params/Defs.lean (namespace `PSAtF`, point `psPointAtF`). Two changes: link 1's
constant `C_w` is that of the field statement `link1NF_kStar6` (BcoDim/Field/Link1/Six.lean), which every
parameter built from `C_w` inherits; the count reads the stage's failure `max p_st p^F_st`, so that both N3's
`p_st` and the field stage's `p^F_st = (Λ_q ι/b₃)^p + 7δ'` (`StageParams.pstF`) are inside it.

At a dimension `D` and a scale `G` of the middle range, the parameters of the run (the table of parameters of the paper and
Proposition "The regime of the solve"), in the order they are built (`PSAtF`):

* the probe scale `κ = D^{1/6}`, the level `h = κ G/40`, `ℓ = log(2D/G)`, `C₀ = 25 ℓ`;
* link 1 at `kStar` with the constant `C_w` and the power `6` of `link1NF_kStar6`, at the level `h/2`: its horizon
  `n₁ = anchorHorizon kStar D (h/2)` and depth `D₁`; the width polylogarithm `w_n = C_w log⁶(2D/(h/2))`;
* the radius constant `c_R = c_{R0} max(1, w_n)` with `c_{R0} = 10⁹`, the frame scale `R = c_R D₁/(C₀ D)^{1/2}`,
  the scale `K = ⌈D₁/R⌉`, the relaxation times `M = ⌈log(10⁶ C₀ D)⌉`;
* the stage: depth `D₁`, `B₀ = D`, `C_L = 2^{1/2}`, moment `p = 24` with `Λ_q = max(1, momK 12)`, `δ' = D^{-2}`,
  `c₃ = 30`, the held line `d_S = 1`, the width bound `w = 13 C_w log⁶(2D/(h/2)) D` (Lemma "The cut" (e));
* the solve at the table's constants and those of Lemma "The cut" (`SolveConsts`): `b = 10⁻⁴`, `ω = (4·10⁻⁶)²`, `c_ρ = (8·10⁻⁶)²`,
  `c_σ = 1`, `c = 10⁻¹¹`, `C_a = 12`, `B = 5/4`, `C_K = 1`, `C_E = 2`, `C_m = 3/2`, `β_B = 3/2`, `γ_max = 1`;
* the count: `c_A = 4`, `c_k = 1`, `C_run = 27`, `N = ⌈27 K⌉`, `a_ab = 12`, `C_v = 30`, `x = 1/10`,
  `J_ū = 9/200 = 1/40 + 1/50`, `J_{ξ₀} = 209/200`, `c_{ξ₀} = 121/50 ≥ 1 + 2^{1/2}`, `C_J = 190000`, the stage's
  failure and its shares at the centre level `Λ = C_J K²`, `C = 5/2`, `b_p = 10⁻⁴`, `β_lead` and `v_max` of the
  exact operation, `c_s = 10⁻¹¹`, the bills `B₀`, `B₁` of a stage and `B_sv` of a solve;
* link 1's confidence `δ₁ = G²/D⁴`; the reference value's `J_ref = ⌈8 log(D⁴/G²)⌉` groups (so `e^{-J_ref/8} ≤ G²/D⁴`)
  of `N_ref = ⌈69/h²⌉` pairs with the variance proxy `v_ref = 107/100`;
* the final radius `ρ_f = finalRho Q Λ`.

The fields of `PSPoint.Valid` that are definitions hold by `rfl` at `psPointAtF` (`psPointAt_*` below).

Junk values: `D^{1/6}` is a real power of `D ≥ 0`; `log(2D/G)`, `log(2D/(h/2))` and `log(D⁴/G²)` read at `D ≥ 1`,
`G > 0` on the range; `√(C₀ D)` and the divisions by it, by `h` and by `C₀` are true ones there.
-/

@[expose] public section

open Real

namespace BcoDim.PMain

open BcoDim.Anchor BcoDim.Count BcoDim.PRun

namespace PSAtF

/-- Link 1's width constant at the power `6`. -/
noncomputable def Cw : ℝ := Classical.choose link1NF_kStar6

theorem Cw_nonneg : 0 ≤ Cw := (Classical.choose_spec link1NF_kStar6).1

theorem link1NF : Link1NF kStar Cw 6 := (Classical.choose_spec link1NF_kStar6).2

/-- The probe scale `κ = D^{1/6}`. -/
noncomputable def kap (D : ℕ) : ℝ := (D : ℝ) ^ (1 / 6 : ℝ)

/-- The level unit `h = κ G/40`. -/
noncomputable def h (D : ℕ) (G : ℝ) : ℝ := kap D * G / 40

/-- `ℓ = log(2D/G)`. -/
noncomputable def ell (D : ℕ) (G : ℝ) : ℝ := log (2 * D / G)

/-- The temperature constant `C₀ = 25 ℓ`. -/
noncomputable def C0 (D : ℕ) (G : ℝ) : ℝ := 25 * ell D G

/-- Link 1's horizon at the level `h/2`. -/
noncomputable def n1 (D : ℕ) (G : ℝ) : ℕ := anchorHorizon kStar D (h D G / 2)

/-- Link 1's depth at the level `h/2`. -/
noncomputable def D1 (D : ℕ) (G : ℝ) : ℝ := (anchorPar kStar D (n1 D G)).D1

/-- Link 1's logarithm at the level `h/2`, `L₁ = log(2D/(h/2))`. -/
noncomputable def L1 (D : ℕ) (G : ℝ) : ℝ := log (2 * D / (h D G / 2))

/-- The width polylogarithm `w_n = C_w L₁⁶`. -/
noncomputable def wn (D : ℕ) (G : ℝ) : ℝ := Cw * L1 D G ^ 6

/-- The constant `c_{R0} = 10⁹`. -/
noncomputable def cR0 : ℝ := 10 ^ 9

/-- The radius constant `c_R = c_{R0} max(1, w_n)`. -/
noncomputable def cR (D : ℕ) (G : ℝ) : ℝ := cR0 * max 1 (wn D G)

/-- The frame scale `R = c_R D₁/(C₀ D)^{1/2}`. -/
noncomputable def R (D : ℕ) (G : ℝ) : ℝ := cR D G * D1 D G / √(C0 D G * D)

/-- The scale `K = ⌈D₁/R⌉`. -/
noncomputable def K (D : ℕ) (G : ℝ) : ℕ := ⌈D1 D G / R D G⌉₊

/-- The relaxation times `M = ⌈log(10⁶ C₀ D)⌉`. -/
noncomputable def M (D : ℕ) (G : ℝ) : ℕ := ⌈log (10 ^ 6 * C0 D G * D)⌉₊

/-- The stage's level constant `C_J`. -/
noncomputable def CJ : ℝ := 190000

/-- The centre level `Λ = C_J K²`. -/
noncomputable def Lam (D : ℕ) (G : ℝ) : ℝ := CJ * (K D G : ℝ) ^ 2

/-- The factor of item 3 at the moment `24`. -/
noncomputable def Λq : ℝ := max 1 (Stage.Mom.momK 12)

/-- The width bound of the far body, `w = 13 C_w L₁⁶ D`. -/
noncomputable def w (D : ℕ) (G : ℝ) : ℝ := 13 * Cw * L1 D G ^ 6 * D

/-- The stage. -/
noncomputable def stage (D : ℕ) (G : ℝ) : StageParams where
  n := D
  G := G
  s := 1 / kap D
  D := D1 D G
  R := R D G
  C0 := C0 D G
  M := M D G
  B0 := D
  CL := √2
  Cpad := 0
  p := 24
  Λq := Λq
  δ' := ((D : ℝ) ^ 2)⁻¹
  c3 := 30
  dS := 1
  w := w D G

/-- The perspective solve. -/
noncomputable def solve (D : ℕ) (G : ℝ) : Persp.PSParams where
  d := D
  K := K D G
  R := R D G
  h := h D G
  CK := 1
  CE := 2
  Cm := 3 / 2
  βB := 3 / 2
  γmax := 1
  ω := (4 / 10 ^ 6) ^ 2
  b := 1 / 10 ^ 4
  cρ := (8 / 10 ^ 6) ^ 2
  cσ := 1
  c := 1 / 10 ^ 11
  Ca := 12
  B := 5 / 4

/-- The loop and its count. -/
noncomputable def count (D : ℕ) (G : ℝ) : PRun.PSParams where
  K := K D G
  cA := 4
  ck := 1
  N := ⌈27 * (K D G : ℝ)⌉₊
  aAb := 12
  Cv := 30
  Crun := 27
  x := 1 / 10
  vmax := vmaxOf (solve D G).b (solve D G).ω (solve D G).lam 12
  Jub := 9 / 200
  Jxi0 := 209 / 200
  cxi0 := 121 / 50
  CJ := CJ
  pst := max (stage D G).pst (stage D G).pstF
  bSF := (stage D G).bFAt (Lam D G)
  bU := (stage D G).bSAt (Lam D G)
  Csg := 5 / 2
  bp := 1 / 10 ^ 4
  blead := bleadOf (solve D G).b (solve D G).ρ (solve D G).ω (solve D G).lam (K D G) 12
  cs := 1 / 10 ^ 11
  B0 := (stagePlaysN (stage D G).toOctParams : ℝ) * (29 / 60 * G / C0 D G)
  B1 := (stagePlaysN (stage D G).toOctParams : ℝ) * (11 / 5 * G)
  Bsv := (solve D G).rate * (solve D G).playsBound

end PSAtF

/-- **The point of the run by route PS at `(D, G)`.** -/
noncomputable def psPointAtF (D : ℕ) (G : ℝ) : PSPoint where
  n := D
  G := G
  h := PSAtF.h D G
  R := PSAtF.R D G
  k := kStar
  Cw := PSAtF.Cw
  aw := 6
  δ1 := G ^ 2 / (D : ℝ) ^ 4
  Jr := ⌈8 * log ((D : ℝ) ^ 4 / G ^ 2)⌉₊
  Nr := ⌈69 / PSAtF.h D G ^ 2⌉₊
  vr := 107 / 100
  count := PSAtF.count D G
  solve := PSAtF.solve D G
  stage := PSAtF.stage D G
  rhoF := finalRho (PSAtF.stage D G).toOctParams (PSAtF.Lam D G)

namespace psPointAtF

variable (D : ℕ) (G : ℝ)

theorem n1_eq : (psPointAtF D G).n1 = PSAtF.n1 D G := rfl

theorem D1_eq : (psPointAtF D G).D1 = PSAtF.D1 D G := rfl

theorem Lam_eq : (psPointAtF D G).Lam = PSAtF.Lam D G := rfl

theorem link1NF : Link1NF (psPointAtF D G).k (psPointAtF D G).Cw (psPointAtF D G).aw := PSAtF.link1NF

/-! The fields of `PSPoint.Valid` that are definitions or constants. -/

theorem Cw_nonneg : 0 ≤ (psPointAtF D G).Cw := PSAtF.Cw_nonneg

theorem stage_n : (psPointAtF D G).stage.n = (psPointAtF D G).n := rfl

theorem stage_G : (psPointAtF D G).stage.G = (psPointAtF D G).G := rfl

theorem stage_R : (psPointAtF D G).stage.R = (psPointAtF D G).R := rfl

theorem stage_CL : (psPointAtF D G).stage.CL = √2 := rfl

theorem width : 13 * (psPointAtF D G).Cw * Real.log (2 * (psPointAtF D G).n / ((psPointAtF D G).h / 2)) ^
    (psPointAtF D G).aw * (psPointAtF D G).n ≤ (psPointAtF D G).stage.w := le_rfl

theorem pst : (psPointAtF D G).stage.pst ≤ (psPointAtF D G).count.pst := le_max_left _ _

theorem pstF : (psPointAtF D G).stage.pstF ≤ (psPointAtF D G).count.pst := le_max_right _ _

theorem bSF : (psPointAtF D G).stage.bFAt (psPointAtF D G).Lam ≤ (psPointAtF D G).count.bSF := le_rfl

theorem bU : (psPointAtF D G).stage.bSAt (psPointAtF D G).Lam ≤ (psPointAtF D G).count.bU := le_rfl

theorem B0 : (stagePlaysN (psPointAtF D G).Q : ℝ) * (29 / 60 * (psPointAtF D G).G / (psPointAtF D G).stage.C0) ≤
    (psPointAtF D G).count.B0 := le_rfl

theorem B1 : (stagePlaysN (psPointAtF D G).Q : ℝ) * (11 / 5 * (psPointAtF D G).G) ≤ (psPointAtF D G).count.B1 :=
  le_rfl

theorem cut : CutConsts (psPointAtF D G).solve := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem solveConsts : SolveConsts (psPointAtF D G).solve where
  table := ⟨rfl, rfl, rfl, rfl, le_rfl, rfl, rfl⟩
  cσ_eq := rfl
  CK_eq := rfl
  CE_eq := rfl
  Cm_eq := rfl
  βB_eq := rfl
  γmax_eq := rfl

theorem solve_d : (psPointAtF D G).solve.d = (psPointAtF D G).n := rfl

theorem solve_R : (psPointAtF D G).solve.R = (psPointAtF D G).R := rfl

theorem solve_h : (psPointAtF D G).solve.h = (psPointAtF D G).h := rfl

theorem solve_CK : (psPointAtF D G).solve.CK = 1 := rfl

theorem K_eq : ((psPointAtF D G).solve.K : ℝ) = (psPointAtF D G).count.K := rfl

theorem aAb_le : (psPointAtF D G).count.aAb ≤ (psPointAtF D G).solve.Ca := le_rfl

theorem cs : (psPointAtF D G).solve.c ≤ (psPointAtF D G).count.cs := le_rfl

theorem Csg : 5 / 2 ≤ (psPointAtF D G).count.Csg := le_rfl

theorem bp : (psPointAtF D G).count.bp ≤ (psPointAtF D G).solve.b := le_rfl

theorem blead : bleadOf (psPointAtF D G).solve.b (psPointAtF D G).solve.ρ (psPointAtF D G).solve.ω
    (psPointAtF D G).solve.lam (psPointAtF D G).count.K (psPointAtF D G).count.aAb ≤ (psPointAtF D G).count.blead :=
  le_rfl

theorem vmax : vmaxOf (psPointAtF D G).solve.b (psPointAtF D G).solve.ω (psPointAtF D G).solve.lam
    (psPointAtF D G).count.aAb ≤ (psPointAtF D G).count.vmax := le_rfl

theorem Bsv : (psPointAtF D G).solve.rate * (psPointAtF D G).solve.playsBound ≤ (psPointAtF D G).count.Bsv := le_rfl

theorem rhoF_ge : finalRho (psPointAtF D G).Q (psPointAtF D G).Lam ≤ (psPointAtF D G).rhoF := le_rfl

end psPointAtF

end BcoDim.PMain
