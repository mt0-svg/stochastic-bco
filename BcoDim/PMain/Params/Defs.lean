/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.Point
public import BcoDim.PMain.Params.Link1Six
public import BcoDim.PMain.Spec.SolveRegime

/-!
# The point of the run by route PS as a function of the dimension and the scale

At a dimension `D` and a scale `G` of the middle range, the parameters of the run (Section 6 of the paper,
Proposition 6.4 and Appendix G of the paper, Lemma G.3 of the paper), in the order they are built (`PSAt`):

* the probe scale `κ = D^{1/6}`, the level `h = κ G/40`, `ℓ = log(2D/G)`, `C₀ = 25 ℓ`;
* link 1 at `kStar` with the constant `C_w` and the power `6` of `link1N_kStar6`, at the level `h/2`: its horizon
  `n₁ = anchorHorizon kStar D (h/2)` and depth `D₁`; the width polylogarithm `w_n = C_w log⁶(2D/(h/2))`;
* the radius constant `c_R = c_{R0} max(1, w_n)` with `c_{R0} = 10⁹`, the frame scale `R = c_R D₁/(C₀ D)^{1/2}`,
  the scale `K = ⌈D₁/R⌉`, the relaxation times `M = ⌈log(10⁶ C₀ D)⌉`;
* the stage: depth `D₁`, `B₀ = D`, `C_L = 2^{1/2}`, moment `p = 24` with `Λ_q = max(1, momK 12)`, `δ' = D^{-2}`,
  `c₃ = 30`, the held line `d_S = 1`, the width bound `w = 13 C_w log⁶(2D/(h/2)) D` (Lemma "The cut" (e));
* the solve at the table's constants and Lemma "The cut"'s (`SolveConsts`): `b = 10⁻⁴`, `ω = (4·10⁻⁶)²`, `c_ρ = (8·10⁻⁶)²`,
  `c_σ = 1`, `c = 10⁻¹¹`, `C_a = 12`, `B = 5/4`, `C_K = 1`, `C_E = 2`, `C_m = 3/2`, `β_B = 3/2`, `γ_max = 1`;
* the count: `c_A = 4`, `c_k = 1`, `C_run = 27`, `N = ⌈27 K⌉`, `a_ab = 12`, `C_v = 30`, `x = 1/10`,
  `J_ū = 9/200 = 1/40 + 1/50`, `J_{ξ₀} = 209/200`, `c_{ξ₀} = 121/50 ≥ 1 + 2^{1/2}`, `C_J = 190000`, the stage's
  failure and its shares at the centre level `Λ = C_J K²`, `C = 5/2`, `b_p = 10⁻⁴`, `β_lead` and `v_max` of the
  exact operation, `c_s = 10⁻¹¹`, the bills `B₀`, `B₁` of a stage and `B_sv` of a solve;
* link 1's confidence `δ₁ = G²/D⁴`; the reference value's `J_ref = ⌈8 log(D⁴/G²)⌉` groups (so `e^{-J_ref/8} ≤ G²/D⁴`)
  of `N_ref = ⌈69/h²⌉` pairs with the variance proxy `v_ref = 107/100`;
* the final radius `ρ_f = finalRho Q Λ`.

The fields of `PSPoint.Valid` that are definitions hold by `rfl` at `psPointAt` (`psPointAt_*` below).

Junk values: `D^{1/6}` is a real power of `D ≥ 0`; `log(2D/G)`, `log(2D/(h/2))` and `log(D⁴/G²)` read at `D ≥ 1`,
`G > 0` on the range; `√(C₀ D)` and the divisions by it, by `h` and by `C₀` are true ones there.
-/

@[expose] public section

open Real

namespace BcoDim.PMain

open BcoDim.Anchor BcoDim.Count BcoDim.PRun

namespace PSAt

/-- Link 1's width constant at the power `6`. -/
noncomputable def Cw : ℝ := Classical.choose link1N_kStar6

theorem Cw_nonneg : 0 ≤ Cw := (Classical.choose_spec link1N_kStar6).1

theorem link1N : Link1N kStar Cw 6 := (Classical.choose_spec link1N_kStar6).2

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
  pst := (stage D G).pst
  bSF := (stage D G).bFAt (Lam D G)
  bU := (stage D G).bSAt (Lam D G)
  Csg := 5 / 2
  bp := 1 / 10 ^ 4
  blead := bleadOf (solve D G).b (solve D G).ρ (solve D G).ω (solve D G).lam (K D G) 12
  cs := 1 / 10 ^ 11
  B0 := (stagePlaysN (stage D G).toOctParams : ℝ) * (29 / 60 * G / C0 D G)
  B1 := (stagePlaysN (stage D G).toOctParams : ℝ) * (11 / 5 * G)
  Bsv := (solve D G).rate * (solve D G).playsBound

end PSAt

/-- **The point of the run by route PS at `(D, G)`.** -/
noncomputable def psPointAt (D : ℕ) (G : ℝ) : PSPoint where
  n := D
  G := G
  h := PSAt.h D G
  R := PSAt.R D G
  k := kStar
  Cw := PSAt.Cw
  aw := 6
  δ1 := G ^ 2 / (D : ℝ) ^ 4
  Jr := ⌈8 * log ((D : ℝ) ^ 4 / G ^ 2)⌉₊
  Nr := ⌈69 / PSAt.h D G ^ 2⌉₊
  vr := 107 / 100
  count := PSAt.count D G
  solve := PSAt.solve D G
  stage := PSAt.stage D G
  rhoF := finalRho (PSAt.stage D G).toOctParams (PSAt.Lam D G)

namespace psPointAt

variable (D : ℕ) (G : ℝ)

theorem n1_eq : (psPointAt D G).n1 = PSAt.n1 D G := rfl

theorem D1_eq : (psPointAt D G).D1 = PSAt.D1 D G := rfl

theorem Lam_eq : (psPointAt D G).Lam = PSAt.Lam D G := rfl

theorem link1N : Link1N (psPointAt D G).k (psPointAt D G).Cw (psPointAt D G).aw := PSAt.link1N

/-! The fields of `PSPoint.Valid` that are definitions or constants. -/

theorem Cw_nonneg : 0 ≤ (psPointAt D G).Cw := PSAt.Cw_nonneg

theorem stage_n : (psPointAt D G).stage.n = (psPointAt D G).n := rfl

theorem stage_G : (psPointAt D G).stage.G = (psPointAt D G).G := rfl

theorem stage_R : (psPointAt D G).stage.R = (psPointAt D G).R := rfl

theorem stage_CL : (psPointAt D G).stage.CL = √2 := rfl

theorem width : 13 * (psPointAt D G).Cw * Real.log (2 * (psPointAt D G).n / ((psPointAt D G).h / 2)) ^
    (psPointAt D G).aw * (psPointAt D G).n ≤ (psPointAt D G).stage.w := le_rfl

theorem pst : (psPointAt D G).stage.pst ≤ (psPointAt D G).count.pst := le_rfl

theorem bSF : (psPointAt D G).stage.bFAt (psPointAt D G).Lam ≤ (psPointAt D G).count.bSF := le_rfl

theorem bU : (psPointAt D G).stage.bSAt (psPointAt D G).Lam ≤ (psPointAt D G).count.bU := le_rfl

theorem B0 : (stagePlaysN (psPointAt D G).Q : ℝ) * (29 / 60 * (psPointAt D G).G / (psPointAt D G).stage.C0) ≤
    (psPointAt D G).count.B0 := le_rfl

theorem B1 : (stagePlaysN (psPointAt D G).Q : ℝ) * (11 / 5 * (psPointAt D G).G) ≤ (psPointAt D G).count.B1 :=
  le_rfl

theorem cut : CutConsts (psPointAt D G).solve := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem solveConsts : SolveConsts (psPointAt D G).solve where
  table := ⟨rfl, rfl, rfl, rfl, le_rfl, rfl, rfl⟩
  cσ_eq := rfl
  CK_eq := rfl
  CE_eq := rfl
  Cm_eq := rfl
  βB_eq := rfl
  γmax_eq := rfl

theorem solve_d : (psPointAt D G).solve.d = (psPointAt D G).n := rfl

theorem solve_R : (psPointAt D G).solve.R = (psPointAt D G).R := rfl

theorem solve_h : (psPointAt D G).solve.h = (psPointAt D G).h := rfl

theorem solve_CK : (psPointAt D G).solve.CK = 1 := rfl

theorem K_eq : ((psPointAt D G).solve.K : ℝ) = (psPointAt D G).count.K := rfl

theorem aAb_le : (psPointAt D G).count.aAb ≤ (psPointAt D G).solve.Ca := le_rfl

theorem cs : (psPointAt D G).solve.c ≤ (psPointAt D G).count.cs := le_rfl

theorem Csg : 5 / 2 ≤ (psPointAt D G).count.Csg := le_rfl

theorem bp : (psPointAt D G).count.bp ≤ (psPointAt D G).solve.b := le_rfl

theorem blead : bleadOf (psPointAt D G).solve.b (psPointAt D G).solve.ρ (psPointAt D G).solve.ω
    (psPointAt D G).solve.lam (psPointAt D G).count.K (psPointAt D G).count.aAb ≤ (psPointAt D G).count.blead :=
  le_rfl

theorem vmax : vmaxOf (psPointAt D G).solve.b (psPointAt D G).solve.ω (psPointAt D G).solve.lam
    (psPointAt D G).count.aAb ≤ (psPointAt D G).count.vmax := le_rfl

theorem Bsv : (psPointAt D G).solve.rate * (psPointAt D G).solve.playsBound ≤ (psPointAt D G).count.Bsv := le_rfl

theorem rhoF_ge : finalRho (psPointAt D G).Q (psPointAt D G).Lam ≤ (psPointAt D G).rhoF := le_rfl

end psPointAt

end BcoDim.PMain
