/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Inputs18
public import BcoDim.Main.Orders.Level
public import BcoDim.Link1.Link1N
public import BcoDim.Width.AnchorWidth
public import BcoDim.Anchor.Learner.Exists

@[expose] public section

/-!
# Link 1 at the parameters of the run

`Link1N k C a` (BcoDim/Link1/Spec.lean) is general in the level `h`; at `δ = 1/18` it is read at `D = n` and
`h = h₁ = C₁ h/2` with `h = n^{1/9} G/40`. This file instantiates it and ties it to the parameters of `Main.Point`.

* `link1N_mono`: `Link1N k C a` is monotone in `C`, so `C` may be taken nonnegative.
* `link1N_kStar`: link 1 holds at the anchor's constants `kStar`, with some `C ≥ 0` and power `a`
  (`link1N` from Proposition C.1 of the paper under N3, `propAnchorWidthN`, and the constants of `existsValid`).
* At a point of `inputs18 k C a`: the anchor's horizon is `n₁` (`Point.n1_eq`), its depth is `D₁`
  (`Point.D1_eq`), and link 1's width bound is `w_n n ((ℓ₀ - f(x_o))/h₁ + 1)` (`Point.wn_eq`).
* `eventually_link1_level`: `1 ≤ n` and `0 < h₁ ≤ 1` eventually, the range of `Link1N`.
* The supplied centre: `linkRho_le_one_of` bounds
  `ρ_v = η n₁ (φ(v) - φ(x_o))/F_max` by `c (c_η/(C_D C_F)) (C_hor^{1/2} log⁴(2d/h)/h + 1)` when
  `φ(v) - φ(x_o) ≤ c`; `eventually_linkRho_le_one` gives `ρ_v ≤ 1` at every large `n`, uniformly in `G` and in the
  loss, when `φ(v) - φ(x_o) ≤ c G` for a fixed `c`. It needs `4 c₁ < k` (`Inputs.Valid.centre`), since
  `log⁴(2n/h₁)/κ` is the term that must vanish. With `ρ_v ≤ 1` the supplied centre lies at whitened depth at most
  `2^{1/2} D₁` (`Link1Good`, conjunct (1b)).
-/

open Real MeasureTheory

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Main

open Anchor

/-- Link 1 is monotone in its constant `C`: every bound it states grows with `C`. -/
theorem link1N_mono {k : LGConst} {C C' : ℝ} {a : ℕ} (hCC : C ≤ C') (hL : Link1N k C a) : Link1N k C' a := by
  intro D hD h h0 h1 δ hδ0 hδ1
  obtain ⟨M, hOK, hB, hM⟩ := hL D hD h h0 h1 δ hδ0 hδ1
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hlog : 0 ≤ log (2 * D / h) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  have hl2 : 0 ≤ log (2 / δ) ^ 2 := sq_nonneg _
  refine ⟨M, hOK, hB.trans (by gcongr), fun f hf xo hxo hmin N hN => ?_⟩
  obtain ⟨hcost, hgood⟩ := hM f hf xo hxo hmin N hN
  refine ⟨fun v => (hcost v).trans (ENNReal.ofReal_le_ofReal ?_), fun v hv hρ => ?_⟩
  · have hy : (0 : ℝ) ≤ h ^ 2 * anchorHorizon k D h := by positivity
    have hz : (0 : ℝ) ≤ h * anchorHorizon k D h / 2 + 12 :=
      add_nonneg (div_nonneg (mul_nonneg h0.le (Nat.cast_nonneg _)) (by norm_num)) (by norm_num)
    have hq : C * log (2 / δ) ^ 2 / (h ^ 2 * anchorHorizon k D h) ≤
        C' * log (2 / δ) ^ 2 / (h ^ 2 * anchorHorizon k D h) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hl2) hy
    exact mul_le_mul_of_nonneg_right (by linarith) hz
  · refine (measure_mono ?_).trans ((hgood v hv hρ).trans (ENNReal.ofReal_le_ofReal (by gcongr)))
    intro fr hfr hC
    obtain ⟨g1, g2, g3, g4⟩ := hC
    refine hfr ⟨g1, g2, g3, fun l0 hl0 => (g4 l0 hl0).trans ?_⟩
    have hY : 0 ≤ (l0 - f xo) / h + 1 := by
      have : 0 ≤ (l0 - f xo) / h := div_nonneg (by linarith) h0.le
      linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCC (pow_nonneg hlog _)) hY) (by linarith)

/-- The size conditions at `kStar`, at every `d ≥ 1` and `n ≥ 2`. -/
theorem kStar_sizeOK : ∀ d n : ℕ, 1 ≤ d → 2 ≤ n → (anchorPar kStar d n).SizeOK := fun d n hd hn =>
  ⟨ks_Pa hd hn, ks_Pb hd hn, ks_Pc hd hn, ks_Pd (n := n) hd, ks_K2b (d := d) (n := n), ks_K2c (n := n) hd,
    ks_K3 hd hn, ks_K4 hd hn⟩

/-- **Link 1 at the anchor's constants `kStar`**, with a nonnegative constant `C` and a power `a`. -/
theorem link1N_kStar : ∃ C : ℝ, ∃ a : ℕ, 0 ≤ C ∧ Link1N kStar C a := by
  obtain ⟨C, a, hL⟩ := Link1.link1N Width.propAnchorWidthN kStar kStar_valid kStar_sizeOK kStar_horizonOK
  exact ⟨max C 0, a, le_max_right _ _, link1N_mono (le_max_left _ _) hL⟩

namespace Point

variable {k : LGConst} {C : ℝ} {a : ℕ} (P : Point)

/-- At a point of `inputs18 k C a` the anchor's horizon at level `h₁` is `n₁`. -/
theorem n1_eq (hP : P.toInputs = inputs18 k C a) : P.n1 = anchorHorizon k P.n P.h1 := by
  have hChor : P.Chor = k.Chor := by rw [show P.Chor = P.toInputs.Chor from rfl, hP]; rfl
  simp only [Point.n1, anchorHorizon, hChor]

/-- At a point of `inputs18 k C a` the anchor's depth at the horizon `n₁` is `D₁`. -/
theorem D1_eq (hP : P.toInputs = inputs18 k C a) : P.D1 = (anchorPar k P.n P.n1).D1 := by
  have hCF : P.CF = k.CF := by rw [show P.CF = P.toInputs.CF from rfl, hP]; rfl
  have hm : P.mA = k.m := by rw [show P.mA = P.toInputs.mA from rfl, hP]; rfl
  simp only [Point.D1, Point.LP, LGPar.D1, LGPar.Fmax, LGPar.LP, LGPar.cP, anchorPar, hCF, hm]

/-- At a point of `inputs18 k C a` link 1's width polylogarithm is `C log^a(2n/h₁)`. -/
theorem wn_eq (hP : P.toInputs = inputs18 k C a) : P.wn = C * log (2 * P.n / P.h1) ^ a := by
  have hC : P.Cw = C := by rw [show P.Cw = P.toInputs.Cw from rfl, hP]; rfl
  have ha : P.aw = a := by rw [show P.aw = P.toInputs.aw from rfl, hP]; rfl
  simp only [Point.wn, hC, ha]

end Point

/-- Link 1's range at the points of the run: `1 ≤ n` and `0 < h₁ ≤ 1`, at every large `n`, uniformly in `G`. -/
theorem eventually_link1_level {I : Inputs} (hI : I.Valid) :
    I.Eventually fun P => 1 ≤ P.n ∧ 0 < P.h1 ∧ P.h1 ≤ 1 := by
  obtain ⟨N0, hN0⟩ := (Orders.levelSpec I hI).and (Inputs.eventually_n_ge (I := I) 1)
  refine ⟨N0, fun n hn G hG => ?_⟩
  obtain ⟨⟨h0, h1⟩, hn1⟩ := hN0 n hn G hG
  have hC1 : 0 < (⟨I, n, G⟩ : Point).A.C1 := hI.abs.C1_pos
  refine ⟨hn1, ?_, ?_⟩
  · show 0 < (⟨I, n, G⟩ : Point).A.C1 * (⟨I, n, G⟩ : Point).h / 2
    positivity
  · show (⟨I, n, G⟩ : Point).A.C1 * (⟨I, n, G⟩ : Point).h / 2 ≤ 1
    linarith

/-- The coefficient of `ρ_v` at the anchor's horizon: `η n₁/F_max ≤ (c_η/(C_D C_F)) (C_hor^{1/2} log⁴(2d/h)/h + 1)`
for `d ≥ 1` and `0 < h ≤ 1`. -/
theorem rhoCoef_le {k : LGConst} (hk : k.Valid) (hChor : 0 < k.Chor) {d : ℕ} (hd : 1 ≤ d) {h : ℝ} (h0 : 0 < h)
    (h1 : h ≤ 1) :
    (anchorPar k d (anchorHorizon k d h)).eta * anchorHorizon k d h / (anchorPar k d (anchorHorizon k d h)).Fmax ≤
      k.ceta / (k.CD * k.CF) * (√k.Chor * log (2 * d / h) ^ 4 / h + 1) := by
  set N := anchorHorizon k d h with hNdef
  set p := anchorPar k d N with hp
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  set L := log (2 * d / h) with hLdef
  have hL : 0 < L := Real.log_pos (by rw [lt_div_iff₀ h0]; linarith)
  have hX : 0 < k.Chor * (d : ℝ) ^ 3 * L ^ 8 / h ^ 2 := by positivity
  have hN1 : (1 : ℝ) ≤ N := by
    have : 0 < N := Nat.ceil_pos.2 hX
    exact_mod_cast this
  have hN0 : (0 : ℝ) < N := by linarith
  have hNlt : (N : ℝ) < k.Chor * (d : ℝ) ^ 3 * L ^ 8 / h ^ 2 + 1 := Nat.ceil_lt_add_one hX.le
  have hm : 6 ≤ p.k.m := hk.R3
  have hLP : 4 ≤ p.LP := p.four_le_LP hm
  have hceta : 0 < k.ceta := hk.pos.1
  have hCD : (15 : ℝ) ≤ k.CD := hk.R2
  have hCF : (1 : ℝ) ≤ k.CF := hk.pos.2.2
  have hsL : 1 ≤ √p.LP := by rw [Real.one_le_sqrt]; linarith
  have hDmax : k.CD ≤ p.Dmax := by
    show k.CD ≤ k.CD * (1 + √(d : ℝ) / d) * √p.LP
    have h1d : 1 ≤ 1 + √(d : ℝ) / d := by
      have : 0 ≤ √(d : ℝ) / d := by positivity
      linarith
    calc k.CD = k.CD * 1 * 1 := by ring
      _ ≤ k.CD * (1 + √(d : ℝ) / d) * √p.LP := by gcongr
  have hDmax0 : 0 < p.Dmax := by linarith
  have hFmax : k.CF * (d : ℝ) ^ 2 ≤ p.Fmax := by
    show k.CF * (d : ℝ) ^ 2 ≤ k.CF * (d : ℝ) ^ 2 * p.LP ^ 3
    have : 1 ≤ p.LP ^ 3 := one_le_pow₀ (by linarith)
    have h0' : 0 ≤ k.CF * (d : ℝ) ^ 2 := by positivity
    nlinarith
  have hF0 : 0 < k.CF * (d : ℝ) ^ 2 := by positivity
  -- `η n₁ ≤ (c_η/C_D) √(d n₁)`
  have heta : p.eta ≤ k.ceta / p.Dmax * √((d : ℝ) / N) := by
    show k.ceta / p.Dmax * min (√((d : ℝ) / N)) (1 / (d * √p.LP)) ≤ _
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  have hsq : √((d : ℝ) / N) * N = √(d : ℝ) * √(N : ℝ) := by
    rw [Real.sqrt_div hd0.le]
    have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
    have hNN : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt hN0.le
    field_simp
    nlinarith [hNN]
  -- `√(d n₁) ≤ S := C_hor^{1/2} d² L⁴/h + √d`
  set S := √k.Chor * (d : ℝ) ^ 2 * L ^ 4 / h + √(d : ℝ) with hSdef
  have hS0 : 0 ≤ S := by positivity
  have hdN : √(d : ℝ) * √(N : ℝ) ≤ S := by
    rw [← Real.sqrt_mul hd0.le, Real.sqrt_le_iff]
    refine ⟨hS0, ?_⟩
    have hA : (√k.Chor * (d : ℝ) ^ 2 * L ^ 4 / h) ^ 2 = k.Chor * (d : ℝ) ^ 4 * L ^ 8 / h ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hChor.le]
      ring
    have hB : √(d : ℝ) ^ 2 = d := Real.sq_sqrt hd0.le
    have hAB : 0 ≤ √k.Chor * (d : ℝ) ^ 2 * L ^ 4 / h * √(d : ℝ) := by positivity
    have hdN' : (d : ℝ) * N ≤ d * (k.Chor * (d : ℝ) ^ 3 * L ^ 8 / h ^ 2 + 1) :=
      mul_le_mul_of_nonneg_left hNlt.le hd0.le
    have e : (d : ℝ) * (k.Chor * (d : ℝ) ^ 3 * L ^ 8 / h ^ 2 + 1) = k.Chor * (d : ℝ) ^ 4 * L ^ 8 / h ^ 2 + d := by
      ring
    nlinarith [hA, hB, hAB]
  have hnum : p.eta * N ≤ k.ceta / k.CD * S := by
    calc p.eta * N ≤ k.ceta / p.Dmax * √((d : ℝ) / N) * N := mul_le_mul_of_nonneg_right heta hN0.le
      _ = k.ceta / p.Dmax * (√(d : ℝ) * √(N : ℝ)) := by rw [mul_assoc, hsq]
      _ ≤ k.ceta / k.CD * S := by
          gcongr
  have hnum0 : 0 ≤ p.eta * N := by
    have : 0 ≤ p.eta := by
      show 0 ≤ k.ceta / p.Dmax * min (√((d : ℝ) / N)) (1 / (d * √p.LP))
      exact mul_nonneg (by positivity) (le_min (Real.sqrt_nonneg _) (by positivity))
    positivity
  have hSd : S / (d : ℝ) ^ 2 ≤ √k.Chor * L ^ 4 / h + 1 := by
    have e : S / (d : ℝ) ^ 2 = √k.Chor * L ^ 4 / h + √(d : ℝ) / (d : ℝ) ^ 2 := by
      rw [hSdef]
      field_simp
    have hsd : √(d : ℝ) / (d : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h1 : √(d : ℝ) ≤ d := Real.sqrt_le_iff.2 ⟨hd0.le, by nlinarith⟩
      nlinarith
    rw [e]
    linarith
  calc p.eta * N / p.Fmax ≤ k.ceta / k.CD * S / (k.CF * (d : ℝ) ^ 2) :=
        div_le_div₀ (by positivity) hnum hF0 hFmax
    _ = k.ceta / (k.CD * k.CF) * (S / (d : ℝ) ^ 2) := by
        field_simp
    _ ≤ k.ceta / (k.CD * k.CF) * (√k.Chor * L ^ 4 / h + 1) :=
        mul_le_mul_of_nonneg_left hSd (by positivity)

/-- The centre's bound at a level: if `φ(v) - φ(x_o) ≤ c` with `c ≥ 0` and
`c (c_η/(C_D C_F)) (C_hor^{1/2} log⁴(2d/h)/h + 1) ≤ 1`, then `ρ_v ≤ 1`. -/
theorem linkRho_le_one_of {k : LGConst} (hk : k.Valid) (hChor : 0 < k.Chor) {d : ℕ} (hd : 1 ≤ d) {h : ℝ}
    (h0 : 0 < h) (h1 : h ≤ 1) {c : ℝ} (hc : 0 ≤ c)
    (hB : c * (k.ceta / (k.CD * k.CF) * (√k.Chor * log (2 * d / h) ^ 4 / h + 1)) ≤ 1)
    {f : Euc d → ℝ} {xo v : Euc d} (hΔ : anchorLoss f v - anchorLoss f xo ≤ c) : linkRho k h f xo v ≤ 1 := by
  have hcoef := rhoCoef_le hk hChor hd h0 h1
  set N := anchorHorizon k d h
  set p := anchorPar k d N
  have hF : 0 < p.Fmax := p.Fmax_pos hk.pos.2.2 hd hk.R3
  have heta : 0 ≤ p.eta * N := by
    have hLP : 4 ≤ p.LP := p.four_le_LP hk.R3
    have hDmax : 0 < p.Dmax := by
      show 0 < k.CD * (1 + √(d : ℝ) / d) * √p.LP
      have : (15 : ℝ) ≤ k.CD := hk.R2
      have : 0 < √p.LP := Real.sqrt_pos.2 (by linarith)
      positivity
    have : 0 ≤ p.eta := by
      show 0 ≤ k.ceta / p.Dmax * min (√((d : ℝ) / N)) (1 / (d * √p.LP))
      exact mul_nonneg (div_nonneg hk.pos.1.le hDmax.le) (le_min (Real.sqrt_nonneg _) (by positivity))
    positivity
  show p.eta * N * (anchorLoss f v - anchorLoss f xo) / p.Fmax ≤ 1
  calc p.eta * N * (anchorLoss f v - anchorLoss f xo) / p.Fmax ≤ p.eta * N * c / p.Fmax := by
        gcongr
    _ = c * (p.eta * N / p.Fmax) := by ring
    _ ≤ c * (k.ceta / (k.CD * k.CF) * (√k.Chor * log (2 * d / h) ^ 4 / h + 1)) :=
        mul_le_mul_of_nonneg_left hcoef hc
    _ ≤ 1 := hB

/-- **The centre at the parameters of the run**: for every constant `c`, at every large `n`,
uniformly in `G` in the range, every loss `f` and points `x_o`, `v` with `φ(v) - φ(x_o) ≤ c G` have `ρ_v ≤ 1` at the
level `h₁`. -/
theorem eventually_linkRho_le_one {I : Inputs} (hI : I.Valid) {k : LGConst} (hk : k.Valid) (hChor : 0 < k.Chor)
    (c : ℝ) :
    I.Eventually fun P => ∀ (f : Euc P.n → ℝ) (xo v : Euc P.n),
      anchorLoss f v - anchorLoss f xo ≤ c * P.G → linkRho k P.h1 f xo v ≤ 1 := by
  set c' := max c 0 with hc'
  have hc'0 : 0 ≤ c' := le_max_right _ _
  set A0 := k.ceta / (k.CD * k.CF) with hA0
  have hA0 : 0 ≤ A0 := by
    have : (15 : ℝ) ≤ k.CD := hk.R2
    have : (1 : ℝ) ≤ k.CF := hk.pos.2.2
    exact div_nonneg hk.pos.1.le (by positivity)
  have hC1 : 0 < I.A.C1 := hI.abs.C1_pos
  have hDen : 0 < I.A.hDen := hI.abs.hDen_pos
  set K1 := 2 * (c' * A0 * √k.Chor * 16 * (2 * I.A.hDen / I.A.C1)) with hK1
  have t1 := Inputs.eventually_polylog_le (I := I) hI.c1_pos hI.g_pos.le K1 (-(I.E.k : ℝ)) 0 4
    (by push_cast; linarith [hI.centre])
  have t2 := Inputs.eventually_polylog_le (I := I) hI.c1_pos hI.g_pos.le (2 * (c' * A0)) (-(I.E.g : ℝ)) 0 0
    (by push_cast; linarith [hI.g_pos])
  obtain ⟨N0, hN0⟩ := ((eventually_link1_level hI).and (Orders.anchorLogSpec I hI)).and (t1.and t2)
  refine ⟨N0, fun n hn G hG => ?_⟩
  obtain ⟨⟨⟨hn1, hh0, hh1⟩, hℓ1, hLlo, hLhi⟩, ht1, ht2⟩ := hN0 n hn G hG
  intro f xo v hΔ
  refine linkRho_le_one_of hk hChor hn1 hh0 hh1 (c := c' * G) (mul_nonneg hc'0 hG.G_pos.le) ?_
    (hΔ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hG.G_pos.le))
  -- the arithmetic at the point `⟨I, n, G⟩`
  have hGp : 0 < G := hG.G_pos
  have hn1' : 1 ≤ n := hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hκ : 0 < (n : ℝ) ^ (I.E.k : ℝ) := Real.rpow_pos_of_pos hnpos _
  have hh1def : (⟨I, n, G⟩ : Point).h1 = I.A.C1 * ((n : ℝ) ^ (I.E.k : ℝ) * G / I.A.hDen) / 2 := rfl
  have hGh : G / (⟨I, n, G⟩ : Point).h1 = 2 * I.A.hDen / I.A.C1 * (n : ℝ) ^ (-(I.E.k : ℝ)) := by
    rw [hh1def, Real.rpow_neg hnpos.le]
    field_simp
  set L := log (2 * ((⟨I, n, G⟩ : Point).n : ℝ) / (⟨I, n, G⟩ : Point).h1) with hLdef
  set ℓ := (⟨I, n, G⟩ : Point).ell with hℓdef
  have hL0 : 0 ≤ L := by linarith
  have hL4 : L ^ 4 ≤ 16 * ℓ ^ 4 := by
    have := pow_le_pow_left₀ hL0 hLhi 4
    linarith [show (2 * ℓ) ^ 4 = 16 * ℓ ^ 4 by ring]
  have hℓ : log ((n : ℝ) / G) = ℓ := rfl
  simp only [pow_zero, mul_one, Real.rpow_zero] at ht1 ht2
  rw [hℓ] at ht1
  have hGg : G ≤ (n : ℝ) ^ (-(I.E.g : ℝ)) := hG.2
  have hnk0 : 0 ≤ (n : ℝ) ^ (-(I.E.k : ℝ)) := (Real.rpow_pos_of_pos hnpos _).le
  have hs0 : 0 ≤ √k.Chor := Real.sqrt_nonneg _
  have hfac : 0 ≤ 2 * I.A.hDen / I.A.C1 := by positivity
  -- the two terms
  have e : c' * G * (A0 * (√k.Chor * L ^ 4 / (⟨I, n, G⟩ : Point).h1 + 1)) =
      c' * A0 * √k.Chor * L ^ 4 * (G / (⟨I, n, G⟩ : Point).h1) + c' * A0 * G := by
    have : (⟨I, n, G⟩ : Point).h1 ≠ 0 := hh0.ne'
    field_simp
  have hT1 : c' * A0 * √k.Chor * L ^ 4 * (G / (⟨I, n, G⟩ : Point).h1) ≤ 1 / 2 := by
    rw [hGh]
    have hcA : 0 ≤ c' * A0 * √k.Chor := by positivity
    calc c' * A0 * √k.Chor * L ^ 4 * (2 * I.A.hDen / I.A.C1 * (n : ℝ) ^ (-(I.E.k : ℝ)))
        ≤ c' * A0 * √k.Chor * (16 * ℓ ^ 4) * (2 * I.A.hDen / I.A.C1 * (n : ℝ) ^ (-(I.E.k : ℝ))) := by
          gcongr
      _ = K1 * (n : ℝ) ^ (-(I.E.k : ℝ)) * ℓ ^ 4 / 2 := by rw [hK1]; ring
      _ ≤ 1 / 2 := by linarith
  have hT2 : c' * A0 * G ≤ 1 / 2 := by
    have : c' * A0 * G ≤ c' * A0 * (n : ℝ) ^ (-(I.E.g : ℝ)) :=
      mul_le_mul_of_nonneg_left hGg (mul_nonneg hc'0 hA0)
    linarith
  show c' * G * (A0 * (√k.Chor * L ^ 4 / (⟨I, n, G⟩ : Point).h1 + 1)) ≤ 1
  rw [e]
  linarith

end BcoDim.Main
