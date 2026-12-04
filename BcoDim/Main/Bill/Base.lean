/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Bill.Order
public import BcoDim.Main.Valid.ParamsValid
public import BcoDim.Main.Inputs18

@[expose] public section

/-!
# The first parameters of the run against the monomials

At inputs with `κ = n^{1/9}`, `G ≤ n^{-4/9}` and shares `n^{-1/6}` (`Hyp`, met by `inputs18`), the facts that the
bounds of the bill read hold at every large `n`, uniformly in `G` in the range (`eventually_facts`): the positivity and
first orders of the parameters (`Point.Pos`), their validity (`Point.Valid`), the shares at `n^{-1/6}` up to `ℓ²` and
`b_Lip` at least `n^{-1/6}` over `ℓ^{a_w + 1}`, the depth `D₁ ≤ c n ℓ²`, the radius constant
`c_R ≤ c_R0 (1 + C_w 2^{a_w} ℓ^{a_w})`, the ratio `r = (C₀ n)^{1/2}/(n^{1/6} c_R)` and `M ≤ 3ℓ`.

From them, the orders of the first parameters, with `a = a_w`: `h ≍ n^{1/9} G`, `τ₀ ≍ G`, `C₀ ≍ ℓ`,
`n ≤ D ≤ c n ℓ²`, `1 ≤ c_R ≤ c ℓ^a` (up to constants), `n^{2/3} ℓ^{-1/2} ≲ R₀ ≲ n^{2/3} ℓ^{a + 3/2}`,
`n^{1/3} ℓ^{1/2 - a} ≲ r, K ≲ n^{1/3} ℓ^{1/2}`, `M ≲ ℓ`, `n^{-1/6} ℓ^{-a-1} ≲ b_F ≲ n^{-1/6} ℓ²`,
`b_S ≲ n^{-1/6} ℓ²`, `Λ ≲ n^{-1/2}`, `ℓ^{-1/2} ≲ σ̂ ≲ 1`.
-/

open Real

namespace BcoDim.Main

namespace Bill

/-- The inputs of the octave at `δ = 1/18`, as the bill reads them. -/
structure Hyp (I : Inputs) : Prop where
  valid : I.Valid
  k : (I.E.k : ℝ) = 1 / 9
  g : (I.E.g : ℝ) = 4 / 9
  ρ : (I.E.ρ : ℝ) = 1 / 6

theorem hyp_inputs18 {k : Anchor.LGConst} {C : ℝ} {a : ℕ} (hk : k.Valid) (hChor : 0 < k.Chor) (hC : 0 ≤ C) :
    Hyp (inputs18 k C a) where
  valid := inputs18_valid hk hChor hC
  k := by show ((exps18.k : ℚ) : ℝ) = 1 / 9; norm_num [exps18]
  g := by show ((exps18.g : ℚ) : ℝ) = 4 / 9; norm_num [exps18]
  ρ := by show ((exps18.ρ : ℚ) : ℝ) = 1 / 6; norm_num [exps18]

/-- The facts at a point of the range that the bounds of the parameters read, with the constant `cS` of the shares
and `cD` of the depth. -/
structure Facts (I : Inputs) (cS cD : ℝ) (P : Point) : Prop where
  inp : P.toInputs = I
  base : Base P
  pos : P.Pos
  valid : P.Valid
  bF_le : P.bF ≤ cS * (P.n : ℝ) ^ (-(P.E.ρ : ℝ)) * P.ell ^ 2
  bS_le : P.stage.bS ≤ cS * (P.n : ℝ) ^ (-(P.E.ρ : ℝ)) * P.ell ^ 2
  bLip_ge : (P.n : ℝ) ^ (-(P.E.ρ : ℝ)) ≤ cS * P.ell ^ (P.aw + 1) * P.stage.bLip
  D1_le : P.D1 ≤ cD * P.n * P.ell ^ 2
  cR_le : P.cR ≤ P.A.cR0 * (1 + P.Cw * 2 ^ P.aw * P.ell ^ P.aw)
  r_eq : P.r = √(P.C0 * P.n) / ((P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR)
  Mb_le : (P.Mb : ℝ) ≤ 3 * P.ell

variable {I : Inputs}

/-- The facts hold at every large `n`, uniformly in `G` in the range. -/
theorem eventually_facts (h : Hyp I) : ∃ cS cD : ℝ, 0 < cS ∧ 0 < cD ∧ I.Eventually (Facts I cS cD) := by
  have hH0 : HorizonSpec := Orders.horizonSpec Orders.levelSpec Orders.anchorLogSpec
  have hD0 : DepthSpec := Orders.depthSpec Orders.anchorLogSpec hH0
  have hR0 : RadiusConstSpec := Orders.radiusConstSpec Orders.anchorLogSpec
  have hr0 : RatioSpec := Orders.ratioSpec Orders.anchorLogSpec hR0 hD0
  have hM0 : RelaxSpec := Orders.relaxSpec hR0 hr0
  obtain ⟨cS, hcS, hS⟩ := sharesSpec posSpec I h.valid
  obtain ⟨cD, hcD, hD⟩ := hD0 I h.valid
  refine ⟨cS, cD, hcS, hcD, ?_⟩
  obtain ⟨n0, h0⟩ := (posSpec I h.valid).and ((params_valid I h.valid).and (hS.and (hD.and
    ((hR0 I h.valid).and ((hr0 I h.valid).and (hM0 I h.valid))))))
  refine ⟨n0, fun n hn G hG => ?_⟩
  obtain ⟨hp, hv, ⟨s1, s2, -, -, s5⟩, ⟨-, d2⟩, ⟨-, c2⟩, ⟨r1, -⟩, ⟨-, -, -, m4⟩⟩ := h0 n hn G hG
  refine ⟨rfl, ⟨by have := hp.n_ge; omega, hp.G_pos, hp.G_le_one, ?_, hp.ell_ge⟩, hp, hv, s1, s2, s5, d2, c2, r1, m4⟩
  have := hp.G_le
  have hg : ((⟨I, n, G⟩ : Point).E.g : ℝ) = 4 / 9 := h.g
  rwa [hg] at this

/-! ### The orders of the first parameters -/

/-- `UB` through an eventual equality. -/
theorem UB.of_eq {X Y : Point → ℝ} {a b j : ℝ} (hY : UB I Y a b j) (h : I.Eventually fun P => Base P → X P = Y P) :
    UB I X a b j :=
  hY.of_le ((hY.nonneg.and h).mono fun _ ⟨h1, h2⟩ hB => ⟨(h2 hB) ▸ h1 hB, (h2 hB).le⟩)

/-- `LB` through an eventual equality. -/
theorem LB.of_eq {X Y : Point → ℝ} {a b j : ℝ} (hY : LB I Y a b j) (h : I.Eventually fun P => Base P → X P = Y P) :
    LB I X a b j :=
  hY.of_le (h.mono fun _ h1 hB => (h1 hB).ge)

/-- Facts at a point, from the eventual facts. -/
theorem facts_mono {cS cD : ℝ} (hF : I.Eventually (Facts I cS cD)) {Q : Point → Prop}
    (hQ : ∀ P : Point, Facts I cS cD P → Q P) : I.Eventually fun P => Base P → Q P :=
  hF.mono fun P hP _ => hQ P hP

variable (h : Hyp I)
include h

/-- `κ = n^{1/9}`. -/
theorem κ_eq : I.Eventually fun P => Base P → P.κ = (P.n : ℝ) ^ (1 / 9 : ℝ) := by
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  show (P.n : ℝ) ^ (P.E.k : ℝ) = _
  rw [hP.inp, h.k]

theorem ub_κ : UB I (fun P => P.κ) (1 / 9) 0 0 :=
  (UB.npow (I := I) (1 / 9)).of_eq (κ_eq h)

theorem lb_κ : LB I (fun P => P.κ) (1 / 9) 0 0 :=
  (LB.npow (I := I) (1 / 9)).of_eq (κ_eq h)

/-- `h = κ G/hDen`. -/
theorem ub_h : UB I (fun P => P.h) (1 / 9) 1 0 := by
  have hA := h.valid.abs
  refine ((((ub_κ h).mul UB.G).const_mul (1 / I.A.hDen) (by have := hA.hDen_pos; positivity)).of_eq ?_).congr
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  show P.κ * P.G / P.A.hDen = _
  rw [hP.inp]; ring

theorem lb_h : LB I (fun P => P.h) (1 / 9) 1 0 := by
  have hA := h.valid.abs
  refine ((((lb_κ h).mul LB.G).const_mul (1 / I.A.hDen) (by have := hA.hDen_pos; positivity)).of_eq ?_).congr
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  show P.κ * P.G / P.A.hDen = _
  rw [hP.inp]; ring

/-- `τ₀ = G/τDen`. -/
theorem ub_τ0 : UB I (fun P => P.τ0) 0 1 0 := by
  have hA := h.valid.abs
  refine ((UB.G.const_mul (1 / I.A.τDen) (by have := hA.τDen_pos; positivity)).of_eq ?_)
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  show P.G / P.A.τDen = _
  rw [hP.inp]; ring

theorem lb_τ0 : LB I (fun P => P.τ0) 0 1 0 := by
  have hA := h.valid.abs
  refine ((LB.G.const_mul (1 / I.A.τDen) (by have := hA.τDen_pos; positivity)).of_eq ?_)
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  show P.G / P.A.τDen = _
  rw [hP.inp]; ring

omit h in
/-- `C₀ = 25 ℓ`. -/
theorem ub_C0 : UB I (fun P => P.C0) 0 0 1 :=
  (UB.ell.const_mul 25 (by norm_num)).of_eq ⟨0, fun _ _ _ _ _ => rfl⟩

omit h in
theorem lb_C0 : LB I (fun P => P.C0) 0 0 1 :=
  (LB.ell.const_mul 25 (by norm_num)).of_eq ⟨0, fun _ _ _ _ _ => rfl⟩

/-- `D₁ ≤ c n ℓ²`. -/
theorem ub_D1 : UB I (fun P => P.D1) 1 0 2 := by
  obtain ⟨cS, cD, -, hcD, hF⟩ := eventually_facts h
  refine (((UB.n.mul (UB.ell.pow 2)).const_mul cD hcD.le).congr (by norm_num) (by norm_num) (by norm_num)).of_le
    (facts_mono hF fun P hP => ⟨by linarith [hP.pos.D1_ge, hP.base.n_pos], ?_⟩)
  have := hP.D1_le
  linarith

theorem lb_D1 : LB I (fun P => P.D1) 1 0 0 := by
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  exact LB.n.of_le (facts_mono hF fun P hP => hP.pos.D1_ge)

/-- `D = (1 + ρ_o) D₁`. -/
theorem ub_D : UB I (fun P => P.D) 1 0 2 := by
  have hρ := solve_rho_nonneg I.A h.valid.abs
  refine ((ub_D1 h).const_mul (1 + I.A.ρo) (by linarith)).of_eq ?_
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  exact facts_mono hF fun P hP => by show (1 + P.A.ρo) * P.D1 = _; rw [hP.inp]

theorem lb_D : LB I (fun P => P.D) 1 0 0 := by
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  exact (lb_D1 h).of_le (facts_mono hF fun P hP => hP.pos.D1_le_D)

/-- `c_R ≤ c_R0 (1 + C_w 2^{a_w}) ℓ^{a_w}`. -/
theorem ub_cR : UB I (fun P => P.cR) 0 0 I.aw := by
  have hA := h.valid.abs
  have hCw := h.valid.Cw_nonneg
  refine ((UB.ellpow (I := I) I.aw).const_mul (I.A.cR0 * (1 + I.Cw * 2 ^ I.aw))
    (by have := hA.cR0_pos; positivity)).of_le ?_
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ⟨le_trans hA.cR0_pos.le (hP.inp ▸ hP.pos.cR_ge), ?_⟩
  have h1 := hP.cR_le
  rw [hP.inp] at h1
  have hℓ := hP.base.ell_ge
  have hpow : (1 : ℝ) ≤ P.ell ^ I.aw := one_le_pow₀ hℓ
  rw [rpow_natCast]
  have hc := hA.cR0_pos
  have : 0 ≤ I.Cw * 2 ^ I.aw := by positivity
  nlinarith

theorem lb_cR : LB I (fun P => P.cR) 0 0 0 := by
  have hA := h.valid.abs
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  exact (LB.const (I := I) I.A.cR0 hA.cR0_pos).of_le (facts_mono hF fun P hP => hP.inp ▸ hP.pos.cR_ge)

omit h in
/-- `(C₀ n)^{1/2}`. -/
theorem ub_sqrtC0n : UB I (fun P => √(P.C0 * P.n)) (1 / 2) 0 (1 / 2) :=
  ((ub_C0.mul UB.n).sqrt).congr (by norm_num) (by norm_num) (by norm_num)

omit h in
theorem lb_sqrtC0n : LB I (fun P => √(P.C0 * P.n)) (1 / 2) 0 (1 / 2) :=
  ((lb_C0.mul LB.n).sqrt).congr (by norm_num) (by norm_num) (by norm_num)

/-- `R₀ = n^{1/6} c_R D/(C₀ n)^{1/2}`. -/
theorem R0_eq : I.Eventually fun P => Base P →
    P.R0 = (P.n : ℝ) ^ (1 / 6 : ℝ) * P.cR * P.D / √(P.C0 * P.n) := by
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  show (P.n : ℝ) ^ (P.E.ρ : ℝ) * P.cR * P.D / √(P.C0 * P.n) = _
  rw [hP.inp, h.ρ]

theorem ub_R0 : UB I (fun P => P.R0) (2 / 3) 0 (I.aw + 3 / 2) :=
  ((((UB.npow (I := I) (1 / 6)).mul (ub_cR h)).mul (ub_D h)).div lb_sqrtC0n).of_eq (R0_eq h) |>.congr
    (by norm_num) (by norm_num) (by ring)

theorem lb_R0 : LB I (fun P => P.R0) (2 / 3) 0 (-1 / 2) :=
  ((((LB.npow (I := I) (1 / 6)).mul (lb_cR h)).mul (lb_D h)).div ub_sqrtC0n
    (lb_sqrtC0n.pos)).of_eq (R0_eq h) |>.congr (by norm_num) (by norm_num) (by norm_num)

/-- `r = (C₀ n)^{1/2}/(n^{1/6} c_R)`. -/
theorem r_eq' : I.Eventually fun P => Base P → P.r = √(P.C0 * P.n) / ((P.n : ℝ) ^ (1 / 6 : ℝ) * P.cR) := by
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  rw [hP.r_eq, hP.inp, h.ρ]

theorem ub_r : UB I (fun P => P.r) (1 / 3) 0 (1 / 2) :=
  (ub_sqrtC0n.div ((LB.npow (I := I) (1 / 6)).mul (lb_cR h))).of_eq (r_eq' h) |>.congr
    (by norm_num) (by norm_num) (by norm_num)

theorem lb_r : LB I (fun P => P.r) (1 / 3) 0 (1 / 2 - I.aw) :=
  (lb_sqrtC0n.div ((UB.npow (I := I) (1 / 6)).mul (ub_cR h))
    (((LB.npow (I := I) (1 / 6)).mul (lb_cR h)).pos)).of_eq (r_eq' h) |>.congr
    (by norm_num) (by norm_num) (by ring)

/-- `8√2 r ≤ K ≤ 8√2 r + 1 ≤ (8√2 + 1) r`. -/
theorem ub_K : UB I (fun P => (P.K : ℝ)) (1 / 3) 0 (1 / 2) := by
  refine ((ub_r h).const_mul (8 * √2 + 1) (by positivity)).of_le ?_
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ⟨Nat.cast_nonneg _, ?_⟩
  have := hP.pos.K_le
  have := hP.pos.r_ge
  linarith

theorem lb_K : LB I (fun P => (P.K : ℝ)) (1 / 3) 0 (1 / 2 - I.aw) := by
  refine ((lb_r h).const_mul (8 * √2) (by positivity)).of_le ?_
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  exact facts_mono hF fun P hP => hP.pos.K_ge

/-- `M ≤ 3ℓ`. -/
theorem ub_Mb : UB I (fun P => (P.Mb : ℝ)) 0 0 1 := by
  refine (UB.ell.const_mul 3 (by norm_num)).of_le ?_
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  exact facts_mono hF fun P hP => ⟨Nat.cast_nonneg _, hP.Mb_le⟩

/-- `b_F ≤ c n^{-1/6} ℓ²`. -/
theorem ub_bF : UB I (fun P => P.bF) (-1 / 6) 0 2 := by
  obtain ⟨cS, cD, hcS, -, hF⟩ := eventually_facts h
  refine ((((UB.npow (I := I) (-1 / 6)).mul (UB.ellpow 2)).const_mul cS hcS.le).congr (by norm_num) (by norm_num)
    (by norm_num)).of_le (facts_mono hF fun P hP => ⟨hP.pos.bF_pos.le, ?_⟩)
  have h1 := hP.bF_le
  rw [hP.inp, h.ρ] at h1
  have e : P.ell ^ (2 : ℝ) = P.ell ^ 2 := by rw [show (2 : ℝ) = (2 : ℕ) by norm_num, rpow_natCast]
  rw [e, show (-1 / 6 : ℝ) = -(1 / 6) by norm_num]
  linarith

/-- `b_S ≤ c n^{-1/6} ℓ²`. -/
theorem ub_bS : UB I (fun P => P.stage.bS) (-1 / 6) 0 2 := by
  obtain ⟨cS, cD, hcS, -, hF⟩ := eventually_facts h
  refine ((((UB.npow (I := I) (-1 / 6)).mul (UB.ellpow 2)).const_mul cS hcS.le).congr (by norm_num) (by norm_num)
    (by norm_num)).of_le (facts_mono hF fun P hP => ⟨hP.pos.bS_pos.le, ?_⟩)
  have h1 := hP.bS_le
  rw [hP.inp, h.ρ] at h1
  have e : P.ell ^ (2 : ℝ) = P.ell ^ 2 := by rw [show (2 : ℝ) = (2 : ℕ) by norm_num, rpow_natCast]
  rw [e, show (-1 / 6 : ℝ) = -(1 / 6) by norm_num]
  linarith

/-- `b_F ≥ b_Lip ≥ n^{-1/6}/(c ℓ^{a_w + 1})`. -/
theorem lb_bF : LB I (fun P => P.bF) (-1 / 6) 0 (-(I.aw + 1)) := by
  obtain ⟨cS, cD, hcS, -, hF⟩ := eventually_facts h
  refine ((((LB.npow (I := I) (-1 / 6)).div (UB.ellpow (I := I) (I.aw + 1)) ((LB.ellpow (I := I) _).pos)).const_mul
    (1 / cS) (by positivity)).congr (by norm_num) (by norm_num) (by ring)).of_le
    (facts_mono hF fun P hP => ?_)
  have h1 := hP.bLip_ge
  rw [hP.inp, h.ρ] at h1
  have hbF : P.stage.bLip ≤ P.bF := by
    show P.stage.bLip ≤ P.stage.bLip + 3 * P.stage.bng
    linarith [hP.pos.bng_nonneg]
  have hℓ := hP.base.ell_pos
  have e : P.ell ^ ((I.aw : ℝ) + 1) = P.ell ^ (I.aw + 1) := by
    rw [show ((I.aw : ℝ) + 1) = ((I.aw + 1 : ℕ) : ℝ) by push_cast; ring, rpow_natCast]
  rw [e, show (-1 / 6 : ℝ) = -(1 / 6) by norm_num]
  have hp : 0 < P.ell ^ (I.aw + 1) := by positivity
  have hb : 0 ≤ cS * P.ell ^ (I.aw + 1) := by positivity
  have h2 : (P.n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ cS * P.ell ^ (I.aw + 1) * P.bF :=
    h1.trans (mul_le_mul_of_nonneg_left hbF hb)
  rw [div_mul_div_comm, one_mul, div_le_iff₀ (by positivity)]
  linarith

/-- `Λ = (5/2)(2/n)^{1/2} ≤ 4 n^{-1/2}`. -/
theorem ub_Λ : UB I (fun P => P.Λ) (-1 / 2) 0 0 := by
  refine ((UB.npow (I := I) (-1 / 2)).const_mul (5 / 2 * √2) (by positivity)).of_eq ?_
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  show 5 / 2 * √(2 / (P.n : ℝ)) = _
  have hn := hP.base.n_pos
  rw [Real.sqrt_div' _ hn.le, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, rpow_neg hn.le, ← sqrt_eq_rpow]
  ring

/-- `σ̂ = c_σ (log(128 n))^{-1/2}`: at most `c_σ` and at least `c_σ (6ℓ)^{-1/2}`. -/
theorem σh_eq : I.Eventually fun P => Base P → P.σh = I.A.cσ / √(log (128 * (P.n : ℝ))) := by
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  show P.A.cσ / √(log (2 / P.δc)) = _
  rw [hP.inp, small_lam_eq]

theorem log128_bounds : I.Eventually fun P => Base P →
    1 ≤ log (128 * (P.n : ℝ)) ∧ log (128 * (P.n : ℝ)) ≤ 6 * P.ell := by
  obtain ⟨cS, cD, -, -, hF⟩ := eventually_facts h
  refine facts_mono hF fun P hP => ?_
  have hn := hP.base.n_pos
  have h1 := hP.base.one_le_n
  rw [log_mul (by norm_num) hn.ne']
  have hl0 := log_nonneg h1
  have hln := hP.base.log_n_le
  have hℓ := hP.base.ell_ge
  have h128 : log (128 : ℝ) ≤ 5 := by
    have : (128 : ℝ) = 2 ^ 7 := by norm_num
    rw [this, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    linarith
  have h128' : 1 ≤ log (128 : ℝ) := by
    rw [le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  constructor <;> linarith

theorem ub_σh : UB I (fun P => P.σh) 0 0 0 := by
  have hA := h.valid.abs
  refine (UB.const (I := I) I.A.cσ hA.cσ_pos.le).of_le ?_
  refine ((σh_eq h).and (log128_bounds h)).mono fun P ⟨h1, h2⟩ hB => ?_
  rw [h1 hB]
  have hs : 1 ≤ √(log (128 * (P.n : ℝ))) := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (h2 hB).1
  exact ⟨div_nonneg hA.cσ_pos.le (by linarith), div_le_self hA.cσ_pos.le hs⟩

theorem lb_σh : LB I (fun P => P.σh) 0 0 (-1 / 2) := by
  have hA := h.valid.abs
  refine ((LB.const (I := I) I.A.cσ hA.cσ_pos).div ((UB.ell.const_mul 6 (by norm_num)).sqrt) ?_ |>.congr
    (by norm_num) (by norm_num) (by norm_num)).of_le ?_
  · exact (log128_bounds h).mono fun P h1 hB => by have := hB.ell_pos; positivity
  · refine ((σh_eq h).and (log128_bounds h)).mono fun P ⟨h1, h2⟩ hB => ?_
    rw [h1 hB]
    have hs : 0 < √(log (128 * (P.n : ℝ))) := Real.sqrt_pos.2 (by linarith [(h2 hB).1])
    exact div_le_div_of_nonneg_left hA.cσ_pos.le hs (Real.sqrt_le_sqrt (h2 hB).2)

end Bill

end BcoDim.Main
