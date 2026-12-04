/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Valid.Peel
public import BcoDim.Main.Valid.Solve
public import BcoDim.Main.Valid.CountSmall
public import BcoDim.Solve.Out

@[expose] public section

/-!
# The facts of the solve's bridge at the run's parameters

The bridge from the solve to the count's `SolveHyp` (`BcoDim.Solve.SolveHypSpec`, BcoDim/Solve/SpecHyp.lean) reads,
at the point: the oracle's second moment on spans of dimension at most `5`,
`(3eΛ² + 2)(n - r + r/ε) ≤ 2(4Λ² + 2)(n + 1)` (from `ε ≥ 6/(n + 1)`, the peel's `ε_ge`, and `Λ² = 25/(2n)`); the
vote's ratio `8√2 D ≤ K R₀ ≤ voteB D` (from `8√2 r ≤ K ≤ 8√2 r + 1` and `R₀/D ≤ voteB - 8√2`); and the radius
`d_good ≤ d_bad`, that is `lo C₁ h ≤ ℓ_bad = C₁ h + Λ ρ_o D₁` (from `C₁ h ≤ 1` and `Λ D₁ ≥ (5/2)(2n)^{1/2}`).
The ratio `κ_f/λ' = τ₀/(C_B h)` puts the oracle's bound in the form of `SolveHypSpec` (`bridge_oracle'`); the vote's
ratio and `voteK ≥ 6` give the tail through `devR_le` (`bridge_devR`); the radius gives `a_max + d_good ≤ ρ_v`
(`bridge_radius'`). `solveBridge` gathers them with the solve's constants (`Abs.LimValid`) at every large `n`.
-/

open Real

namespace BcoDim.Main

namespace Point

variable {P : Point}

theorem bridge_Λ_sq (hp : P.Pos) : P.Λ ^ 2 = 25 / (2 * (P.n : ℝ)) := by
  have hn : (0 : ℝ) < P.n := by have := hp.n_ge; exact_mod_cast (show 0 < P.n by omega)
  show (5 / 2 * √(2 / (P.n : ℝ))) ^ 2 = _
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- The oracle's second moment on spans of dimension at most `5`. -/
theorem bridge_oracle (hp : P.Pos) (hε : 6 / ((P.n : ℝ) + 1) ≤ P.ε) (r : ℕ) (hr : r ≤ 5) :
    (3 * exp 1 * P.Λ ^ 2 + 2) * ((P.n : ℝ) - r + r / P.ε) ≤ 2 * (4 * P.Λ ^ 2 + 2) * ((P.n : ℝ) + 1) := by
  have hn : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hn1 : (0 : ℝ) < (P.n : ℝ) + 1 := by linarith
  have hε0 : 0 < P.ε := lt_of_lt_of_le (by positivity) hε
  have hr' : (r : ℝ) ≤ 5 := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hx := bridge_Λ_sq hp
  have hx1 : P.Λ ^ 2 ≤ 1 / 80 := by
    rw [hx, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hx0 : 0 ≤ P.Λ ^ 2 := sq_nonneg _
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  -- `r/ε ≤ r (n + 1)/6 ≤ 5 (n + 1)/6`
  have hrε : (r : ℝ) / P.ε ≤ 5 * ((P.n : ℝ) + 1) / 6 := by
    calc (r : ℝ) / P.ε ≤ r / (6 / ((P.n : ℝ) + 1)) := div_le_div_of_nonneg_left hr0 (by positivity) hε
      _ = r * ((P.n : ℝ) + 1) / 6 := by field_simp
      _ ≤ 5 * ((P.n : ℝ) + 1) / 6 := by gcongr
  have hB : (P.n : ℝ) - r + r / P.ε ≤ 11 * ((P.n : ℝ) + 1) / 6 := by linarith
  have hpos : 0 ≤ 3 * exp 1 * P.Λ ^ 2 + 2 := by positivity
  calc (3 * exp 1 * P.Λ ^ 2 + 2) * ((P.n : ℝ) - r + r / P.ε)
      ≤ (3 * exp 1 * P.Λ ^ 2 + 2) * (11 * ((P.n : ℝ) + 1) / 6) := mul_le_mul_of_nonneg_left hB hpos
    _ ≤ 2 * (4 * P.Λ ^ 2 + 2) * ((P.n : ℝ) + 1) := by
        have : (3 * exp 1 * P.Λ ^ 2 + 2) * 11 / 6 ≤ 2 * (4 * P.Λ ^ 2 + 2) := by nlinarith
        nlinarith

/-- `8√2 D ≤ K R₀`. -/
theorem bridge_kr_lo (hp : P.Pos) : 8 * √2 * P.D ≤ P.K * P.R0 := by
  have hR := hp.R0_pos
  have hK := hp.K_ge
  have hr : P.r * P.R0 = P.D := by show P.D / P.R0 * P.R0 = P.D; field_simp
  calc 8 * √2 * P.D = 8 * √2 * P.r * P.R0 := by rw [← hr]; ring
    _ ≤ P.K * P.R0 := mul_le_mul_of_nonneg_right hK hR.le

/-- `K R₀ ≤ voteB D` once `R₀/D ≤ voteB - 8√2`. -/
theorem bridge_kr_hi (hp : P.Pos) (he : P.R0 / P.D ≤ P.A.voteB - 8 * √2) : (P.K : ℝ) * P.R0 ≤ P.A.voteB * P.D := by
  have hR := hp.R0_pos
  have hD : 0 < P.D := by linarith [hp.D1_le_D, hp.D1_ge, (show (0 : ℝ) < P.n by
    have := hp.n_ge; exact_mod_cast (show 0 < P.n by omega))]
  have hK := hp.K_le
  have hr : P.r * P.R0 = P.D := by show P.D / P.R0 * P.R0 = P.D; field_simp
  have he' : P.R0 ≤ (P.A.voteB - 8 * √2) * P.D := by rwa [div_le_iff₀ hD] at he
  calc (P.K : ℝ) * P.R0 ≤ (8 * √2 * P.r + 1) * P.R0 := mul_le_mul_of_nonneg_right hK hR.le
    _ = 8 * √2 * P.D + P.R0 := by rw [← hr]; ring
    _ ≤ P.A.voteB * P.D := by linarith

/-- The radius: `lo C₁ h ≤ C₁ h + Λ ρ_o D₁` once `(lo - 1)² ≤ (25/2) ρ_o² n`. -/
theorem bridge_radius (hA : P.A.Valid) (hp : P.Pos)
    (hn : (P.A.lo - 1) ^ 2 ≤ 25 / 2 * P.A.ρo ^ 2 * P.n) : P.A.lo * (P.A.C1 * P.h) ≤ P.ellBad := by
  have hnn : (1000 : ℝ) ≤ P.n := by exact_mod_cast hp.n_ge
  have hn0 : (0 : ℝ) < P.n := by linarith
  have hlo : 1 ≤ P.A.lo := by linarith [hA.lo_ge, hA.one_lt_vTest]
  have hρo : 0 < P.A.ρo := div_pos (mul_pos hA.dTest_pos hA.C1_pos) hA.cp_pos
  have hCh : 0 ≤ P.A.C1 * P.h := mul_nonneg hA.C1_pos.le hp.h_pos.le
  have hCh1 := hp.C1h_le
  have hΛ0 : 0 ≤ P.Λ := by show 0 ≤ 5 / 2 * √(2 / (P.n : ℝ)); positivity
  -- `Λ D₁ ≥ Λ n` and `(Λ n)² = (25/2) n`
  have hΛn : (P.Λ * P.n) ^ 2 = 25 / 2 * P.n := by
    rw [mul_pow, bridge_Λ_sq hp]; field_simp
  have hΛn0 : 0 ≤ P.Λ * P.n := by positivity
  have hkey : P.A.lo - 1 ≤ P.A.ρo * (P.Λ * P.n) := by
    have h2 : (P.A.lo - 1) ^ 2 ≤ (P.A.ρo * (P.Λ * P.n)) ^ 2 := by
      rw [mul_pow, hΛn]; nlinarith
    exact (sq_le_sq₀ (by linarith) (mul_nonneg hρo.le hΛn0)).1 h2
  have hD1 : P.Λ * P.n ≤ P.Λ * P.D1 := mul_le_mul_of_nonneg_left hp.D1_ge hΛ0
  show P.A.lo * (P.A.C1 * P.h) ≤ P.A.C1 * P.h + P.Λ * P.A.ρo * P.D1
  nlinarith [mul_le_mul_of_nonneg_left hD1 hρo.le]

theorem bridge_τ0_pos (hA : P.A.Valid) (hp : P.Pos) : 0 < P.τ0 := div_pos hp.G_pos hA.τDen_pos

/-- `κ_f/λ' = τ₀/(C_B h)`. -/
theorem bridge_ratio (hA : P.A.Valid) (hp : P.Pos) : P.count.κf / P.count.lam = P.τ0 / (P.A.CB * P.h) := by
  have hn : (0 : ℝ) < P.n := by have := hp.n_ge; exact_mod_cast (show 0 < P.n by omega)
  have := hp.Ap_pos
  have := hp.h_pos
  have := hA.CB_pos
  have := bridge_τ0_pos hA hp
  show P.Ap * P.n / P.h / (P.Ap * P.n * P.A.CB / P.τ0) = _
  field_simp

/-- The oracle's second moment in the form of `SolveHypSpec`, at `dim E = n`. -/
theorem bridge_oracle' (hA : P.A.Valid) (hp : P.Pos) (hε : 6 / ((P.n : ℝ) + 1) ≤ P.ε) (r : ℕ) (hr : r ≤ 5) :
    (P.count.κf / P.count.lam) ^ 2 * (3 * exp 1 * P.Λ ^ 2 + 2) * ((P.n : ℝ) - r + r / P.count.ε) ≤
      (√2 * P.solve.ν) ^ 2 := by
  rw [bridge_ratio hA hp]
  have hn : (0 : ℝ) ≤ P.n := Nat.cast_nonneg _
  have hν : (√2 * P.solve.ν) ^ 2 =
      (P.τ0 / (P.A.CB * P.h)) ^ 2 * (2 * (4 * P.Λ ^ 2 + 2) * ((P.n : ℝ) + 1)) := by
    show (√2 * (P.τ0 / (P.A.CB * P.h) * √((4 * P.Λ ^ 2 + 2) * ((P.n : ℝ) + 1)))) ^ 2 = _
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    ring
  rw [hν, mul_assoc]
  exact mul_le_mul_of_nonneg_left (bridge_oracle hp hε r hr) (sq_nonneg _)

/-- The tail `devR P.solve ≤ ℓ_B σ̂ G/R₀` (`devR_le` at `κ₁ = 8√2`, `κ₂ = voteB`, with `voteK ≥ 6`). -/
theorem bridge_devR (hp : P.Pos) (hL : P.A.LimValid) (hV : P.solve.Valid)
    (he : P.R0 / P.D ≤ P.A.voteB - 8 * √2) :
    6 * √P.solve.t0 + P.solve.ccl + P.solve.bsv * P.solve.G / P.solve.D ≤
      P.count.ℓB * P.count.σh * P.count.G / P.count.R0 := by
  have h := BcoDim.Solve.devR_le P.solve (8 * √2) P.A.voteB hV hL.svAB (by positivity) (bridge_kr_lo hp)
    (bridge_kr_hi hp he)
  unfold BcoDim.Solve.devR at h
  have hσ : 0 ≤ P.σh * P.G / P.R0 := by
    have := hp.σh_pos
    have := hp.G_pos
    have := hp.R0_pos
    positivity
  have h6 : 6 / √(P.K : ℝ) ≤ P.A.voteK / √(P.K : ℝ) :=
    div_le_div_of_nonneg_right hL.voteK_ge (Real.sqrt_nonneg _)
  have hsum : P.σh / (2 * (8 * √2) * P.A.bsv) + 6 / √(P.K : ℝ) + P.A.voteB * P.A.bsv / (P.σh * P.K) ≤
      P.ellB := by
    show _ ≤ P.σh / (16 * √2 * P.A.bsv) + P.A.voteK / √(P.K : ℝ) + P.A.voteB * P.A.bsv / (P.σh * P.K)
    rw [show 2 * (8 * √2) * P.A.bsv = 16 * √2 * P.A.bsv by ring]
    linarith
  calc 6 * √P.solve.t0 + P.solve.ccl + P.solve.bsv * P.solve.G / P.solve.D
      ≤ (P.σh / (2 * (8 * √2) * P.A.bsv) + 6 / √(P.K : ℝ) + P.A.voteB * P.A.bsv / (P.σh * P.K)) *
          (P.σh * P.G / P.R0) := h
    _ ≤ P.ellB * (P.σh * P.G / P.R0) := mul_le_mul_of_nonneg_right hsum hσ
    _ = P.count.ℓB * P.count.σh * P.count.G / P.count.R0 := by
        show _ = P.ellB * P.σh * P.G / P.R0
        ring

/-- The radius in the form of `SolveHypSpec`: `a_max + d_good ≤ ρ_v`. -/
theorem bridge_radius' (hA : P.A.Valid) (hp : P.Pos)
    (hn : (P.A.lo - 1) ^ 2 ≤ 25 / 2 * P.A.ρo ^ 2 * P.n) :
    P.count.amax + √(P.count.amax ^ 2 + P.count.cmax ^ 2 / P.count.ε +
      2 * (P.count.κf / P.count.lam ^ 2) * (P.count.lo * (P.count.C1 * P.count.h))) ≤ P.solve.ρv := by
  have hrad := bridge_radius hA hp hn
  have hk : 0 ≤ P.peel.κf / P.peel.lam ^ 2 := by
    have := hp.Ap_pos
    have := hp.h_pos
    have hn0 : (0 : ℝ) ≤ P.n := Nat.cast_nonneg _
    exact div_nonneg (show 0 ≤ P.Ap * P.n / P.h by positivity) (sq_nonneg _)
  show P.amax + √(P.amax ^ 2 + P.peel.cmax ^ 2 / P.peel.ε +
      2 * (P.peel.κf / P.peel.lam ^ 2) * (P.A.lo * (P.A.C1 * P.h))) ≤
    P.amax + √(P.amax ^ 2 + P.peel.cmax ^ 2 / P.peel.ε + 2 * P.ellBad * P.peel.κf / P.peel.lam ^ 2)
  refine add_le_add le_rfl (Real.sqrt_le_sqrt ?_)
  have he : 2 * P.ellBad * P.peel.κf / P.peel.lam ^ 2 = 2 * (P.peel.κf / P.peel.lam ^ 2) * P.ellBad := by ring
  rw [he]
  have := mul_le_mul_of_nonneg_left hrad (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hk)
  linarith

/-- The bridge's hypotheses at a point, from the positivity, the solve's and the peel's inequalities, `R₀/D` small
and `n` large. -/
theorem solveBridge_of (hA : P.A.Valid) (hL : P.A.LimValid) (hp : P.Pos) (hV : P.solve.Valid)
    (hε : 6 / ((P.n : ℝ) + 1) ≤ P.ε) (he : P.R0 / P.D ≤ P.A.voteB - 8 * √2)
    (hn : (P.A.lo - 1) ^ 2 ≤ 25 / 2 * P.A.ρo ^ 2 * P.n) : P.SolveBridge where
  svA_sq := hL.svA_sq
  svB_ge := hL.svB_ge
  ε_pos := hp.ε_pos
  lam_pos := by
    have := hp.Ap_pos
    have := hA.CB_pos
    have := bridge_τ0_pos hA hp
    have hn0 : (0 : ℝ) < P.n := by have := hp.n_ge; exact_mod_cast (show 0 < P.n by omega)
    show 0 < P.Ap * P.n * P.A.CB / P.τ0
    positivity
  κf_pos := by
    have := hp.Ap_pos
    have := hp.h_pos
    have hn0 : (0 : ℝ) < P.n := by have := hp.n_ge; exact_mod_cast (show 0 < P.n by omega)
    show 0 < P.Ap * P.n / P.h
    positivity
  D_eq := rfl
  G_eq := rfl
  bsv_eq := rfl
  tς_le := le_of_eq rfl
  amax_le := le_of_eq rfl
  pv_ge := by
    show 1 / ((P.K : ℝ) * (P.n : ℝ) ^ 5) ≤ ((P.n : ℝ) ^ 5)⁻¹ / P.K
    exact le_of_eq (by ring)
  devR := bridge_devR hp hL hV he
  radius := bridge_radius' hA hp hn
  oracle := bridge_oracle' hA hp hε

end Point

/-- The bridge's hypotheses hold at every large `n`, uniformly in `G` in the range. -/
theorem solveBridge (hP : PosSpec) (hS : SharesSpec) : SolveBridgeSpec := by
  intro I hI
  have hL := hI.absLim
  have hv : 0 < I.A.voteB - 8 * √2 := by linarith [hL.voteB_gt]
  have ht0 : 0 < min 1 (I.A.voteB - 8 * √2) := lt_min one_pos hv
  have hρo : 0 < I.A.ρo := div_pos (mul_pos hI.abs.dTest_pos hI.abs.C1_pos) hI.abs.cp_pos
  obtain ⟨n1, h1⟩ := hP I hI
  obtain ⟨n2, h2⟩ := peelValid hP hS I hI
  obtain ⟨n3, h3⟩ := eventually_cntSmall hP hS hI ht0 (min_le_left _ _)
  obtain ⟨n4, h4⟩ := solveValid hP hS I hI
  refine ⟨max (max n1 n2) (max (max n3 n4) ⌈2 * (I.A.lo - 1) ^ 2 / (25 * I.A.ρo ^ 2)⌉₊), fun n hn G hG => ?_⟩
  have hp := h1 n (by omega) G hG
  have hpe := h2 n (by omega) G hG
  have hs := h3 n (by omega) G hG
  have hV := h4 n (by omega) G hG
  have hN : 2 * (I.A.lo - 1) ^ 2 / (25 * I.A.ρo ^ 2) ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈2 * (I.A.lo - 1) ^ 2 / (25 * I.A.ρo ^ 2)⌉₊ ≤ n by omega))
  rw [div_le_iff₀ (by positivity)] at hN
  exact Point.solveBridge_of hI.abs hL hp hV hpe.ε_ge (hs.e1.trans (min_le_right _ _))
    (by show (I.A.lo - 1) ^ 2 ≤ 25 / 2 * I.A.ρo ^ 2 * (n : ℝ); linarith)

end BcoDim.Main
