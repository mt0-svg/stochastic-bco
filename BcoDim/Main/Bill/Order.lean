/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Asymp

@[expose] public section

/-!
# Monomial bounds on the range

A quantity `X` of the run is compared with the monomials `n^α G^β ℓ^j`, `ℓ = log(n/G)`, at every large `n`, uniformly
in `G` in the range `[exp(-n^{c₁}), n^{-4/9}]`:

* `UB I X α β j`: eventually `0 ≤ X ≤ C n^α G^β ℓ^j` for a constant `C`;
* `LB I X α β j`: eventually `X ≥ c n^α G^β ℓ^j` for a constant `c > 0`.

Both are read at the points where the facts `Base` hold (`1 ≤ n`, `0 < G ≤ 1`, `G ≤ n^{-4/9}`, `1 ≤ ℓ`), which hold
eventually at the inputs of the octave. The bounds are closed under sums, products, quotients by a lower bound, square
roots, powers, natural ceilings and logarithms; the power of `G` is kept exact, and a positive power of `G` can be
traded for a power of `n` through `G ≤ n^{-4/9}`.
-/

open Real

namespace BcoDim.Main

namespace Bill

/-- The facts on a point of the range that the monomial bounds use. -/
structure Base (P : Point) : Prop where
  n_ge : 1 ≤ P.n
  G_pos : 0 < P.G
  G_le_one : P.G ≤ 1
  G_le : P.G ≤ (P.n : ℝ) ^ (-(4 / 9 : ℝ))
  ell_ge : 1 ≤ P.ell

/-- The monomial `n^α G^β ℓ^j`. -/
noncomputable def mono (P : Point) (α β j : ℝ) : ℝ := (P.n : ℝ) ^ α * P.G ^ β * P.ell ^ j

/-- `X` is eventually nonnegative and at most `C n^α G^β ℓ^j`. -/
def UB (I : Inputs) (X : Point → ℝ) (α β j : ℝ) : Prop :=
  ∃ C : ℝ, I.Eventually fun P => Base P → 0 ≤ X P ∧ X P ≤ C * mono P α β j

/-- `X` is eventually at least `c n^α G^β ℓ^j` for a constant `c > 0`. -/
def LB (I : Inputs) (X : Point → ℝ) (α β j : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ I.Eventually fun P => Base P → c * mono P α β j ≤ X P

/-! ### The monomials at a point -/

section Mono

variable {P : Point}

theorem Base.n_pos (h : Base P) : (0 : ℝ) < P.n := by
  have : (1 : ℝ) ≤ P.n := by exact_mod_cast h.n_ge
  linarith

theorem Base.one_le_n (h : Base P) : (1 : ℝ) ≤ P.n := by exact_mod_cast h.n_ge

theorem Base.ell_pos (h : Base P) : 0 < P.ell := lt_of_lt_of_le one_pos h.ell_ge

/-- `log n ≤ ℓ`, since `G ≤ 1`. -/
theorem Base.log_n_le (h : Base P) : log (P.n : ℝ) ≤ P.ell := by
  show log (P.n : ℝ) ≤ log (P.n / P.G)
  rw [log_div h.n_pos.ne' h.G_pos.ne']
  have : log P.G ≤ 0 := log_nonpos h.G_pos.le h.G_le_one
  linarith

/-- `log(1/G) ≤ ℓ`, since `n ≥ 1`. -/
theorem Base.neg_log_G_le (h : Base P) : -log P.G ≤ P.ell := by
  show -log P.G ≤ log (P.n / P.G)
  rw [log_div h.n_pos.ne' h.G_pos.ne']
  have : 0 ≤ log (P.n : ℝ) := log_nonneg h.one_le_n
  linarith

theorem mono_pos (h : Base P) (α β j : ℝ) : 0 < mono P α β j := by
  have := h.n_pos
  have := h.G_pos
  have := h.ell_pos
  unfold mono
  positivity

theorem mono_mul (h : Base P) (a b j a' b' j' : ℝ) :
    mono P a b j * mono P a' b' j' = mono P (a + a') (b + b') (j + j') := by
  unfold mono
  rw [rpow_add h.n_pos, rpow_add h.G_pos, rpow_add h.ell_pos]
  ring

theorem mono_div (h : Base P) (a b j a' b' j' : ℝ) :
    mono P a b j / mono P a' b' j' = mono P (a - a') (b - b') (j - j') := by
  unfold mono
  rw [rpow_sub h.n_pos, rpow_sub h.G_pos, rpow_sub h.ell_pos]
  have := h.n_pos
  have := h.G_pos
  have := h.ell_pos
  have : 0 < (P.n : ℝ) ^ a' := by positivity
  have : 0 < P.G ^ b' := by positivity
  have : 0 < P.ell ^ j' := by positivity
  field_simp

theorem mono_zero (P : Point) : mono P 0 0 0 = 1 := by
  simp [mono]

theorem mono_sqrt (h : Base P) (a b j : ℝ) : √(mono P a b j) = mono P (a / 2) (b / 2) (j / 2) := by
  have := h.n_pos
  have := h.G_pos
  have := h.ell_pos
  unfold mono
  rw [sqrt_eq_rpow, mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
    ← rpow_mul h.n_pos.le, ← rpow_mul h.G_pos.le, ← rpow_mul h.ell_pos.le]
  congr 2 <;> ring_nf

theorem mono_pow (h : Base P) (a b j : ℝ) (k : ℕ) : mono P a b j ^ k = mono P (k * a) (k * b) (k * j) := by
  have := h.n_pos
  have := h.G_pos
  have := h.ell_pos
  unfold mono
  rw [mul_pow, mul_pow, ← rpow_natCast, ← rpow_natCast, ← rpow_natCast, ← rpow_mul h.n_pos.le,
    ← rpow_mul h.G_pos.le, ← rpow_mul h.ell_pos.le]
  congr 2 <;> ring_nf

theorem one_le_mono (h : Base P) {a b j : ℝ} (ha : 0 ≤ a) (hb : b ≤ 0) (hj : 0 ≤ j) : 1 ≤ mono P a b j := by
  unfold mono
  have h1 : 1 ≤ (P.n : ℝ) ^ a := one_le_rpow h.one_le_n ha
  have h2 : 1 ≤ P.G ^ b := one_le_rpow_of_pos_of_le_one_of_nonpos h.G_pos h.G_le_one hb
  have h3 : 1 ≤ P.ell ^ j := one_le_rpow h.ell_ge hj
  have h12 : 1 ≤ (P.n : ℝ) ^ a * P.G ^ b := one_le_mul_of_one_le_of_one_le h1 h2
  exact one_le_mul_of_one_le_of_one_le h12 h3

theorem mono_le_mono (h : Base P) {a b j a' j' : ℝ} (ha : a ≤ a') (hj : j ≤ j') :
    mono P a b j ≤ mono P a' b j' := by
  unfold mono
  have := h.n_pos
  have := h.G_pos
  have := h.ell_pos
  have h1 : (P.n : ℝ) ^ a ≤ (P.n : ℝ) ^ a' := rpow_le_rpow_of_exponent_le h.one_le_n ha
  have h3 : P.ell ^ j ≤ P.ell ^ j' := rpow_le_rpow_of_exponent_le h.ell_ge hj
  have : 0 < P.G ^ b := by positivity
  gcongr

/-- A positive power of `G` traded for a power of `n`: `G^{b - b'} ≤ n^{-(4/9)(b - b')}`. -/
theorem mono_le_mono_G (h : Base P) {a b j b' : ℝ} (hb : b' ≤ b) :
    mono P a b j ≤ mono P (a - 4 / 9 * (b - b')) b' j := by
  unfold mono
  have := h.n_pos
  have := h.G_pos
  have := h.ell_pos
  have e1 : P.G ^ b = P.G ^ b' * P.G ^ (b - b') := by rw [← rpow_add h.G_pos]; ring_nf
  have e2 : (P.n : ℝ) ^ (a - 4 / 9 * (b - b')) = (P.n : ℝ) ^ a * ((P.n : ℝ) ^ (-(4 / 9 : ℝ))) ^ (b - b') := by
    rw [← rpow_mul h.n_pos.le, ← rpow_add h.n_pos]; ring_nf
  rw [e1, e2]
  have h4 : P.G ^ (b - b') ≤ ((P.n : ℝ) ^ (-(4 / 9 : ℝ))) ^ (b - b') :=
    rpow_le_rpow h.G_pos.le h.G_le (by linarith)
  have : 0 < (P.n : ℝ) ^ a := by positivity
  have : 0 < P.G ^ b' := by positivity
  have : 0 < P.ell ^ j := by positivity
  calc (P.n : ℝ) ^ a * (P.G ^ b' * P.G ^ (b - b')) * P.ell ^ j
      = ((P.n : ℝ) ^ a * P.G ^ b' * P.ell ^ j) * P.G ^ (b - b') := by ring
    _ ≤ ((P.n : ℝ) ^ a * P.G ^ b' * P.ell ^ j) * ((P.n : ℝ) ^ (-(4 / 9 : ℝ))) ^ (b - b') := by gcongr
    _ = (P.n : ℝ) ^ a * ((P.n : ℝ) ^ (-(4 / 9 : ℝ))) ^ (b - b') * P.G ^ b' * P.ell ^ j := by ring

/-- `log` of a monomial is at most `(|α| + |β| + |j|) ℓ`. -/
theorem log_mono_le (h : Base P) (a b j : ℝ) : log (mono P a b j) ≤ (|a| + |b| + |j|) * P.ell := by
  unfold mono
  have := h.n_pos
  have := h.G_pos
  have := h.ell_pos
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_rpow h.n_pos,
    log_rpow h.G_pos, log_rpow h.ell_pos]
  have hn0 : 0 ≤ log (P.n : ℝ) := log_nonneg h.one_le_n
  have hn1 := h.log_n_le
  have hG0 : log P.G ≤ 0 := log_nonpos h.G_pos.le h.G_le_one
  have hG1 := h.neg_log_G_le
  have hl0 : 0 ≤ log P.ell := log_nonneg h.ell_ge
  have hl1 : log P.ell ≤ P.ell := (log_le_sub_one_of_pos h.ell_pos).trans (by linarith)
  have t1 : a * log (P.n : ℝ) ≤ |a| * P.ell :=
    (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hn0]; exact mul_le_mul_of_nonneg_left hn1 (abs_nonneg a))
  have t2 : b * log P.G ≤ |b| * P.ell :=
    (le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonpos hG0]; exact mul_le_mul_of_nonneg_left hG1 (abs_nonneg b))
  have t3 : j * log P.ell ≤ |j| * P.ell :=
    (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hl0]; exact mul_le_mul_of_nonneg_left hl1 (abs_nonneg j))
  linarith

end Mono

/-! ### Upper bounds -/

namespace UB

variable {I : Inputs} {X Y : Point → ℝ} {a b j a' b' j' : ℝ}

theorem nonneg (hX : UB I X a b j) : I.Eventually fun P => Base P → 0 ≤ X P := by
  obtain ⟨C, hC⟩ := hX
  exact hC.mono fun P hP hB => (hP hB).1

/-- An upper bound through a pointwise comparison. -/
theorem of_le (hY : UB I Y a b j) (h : I.Eventually fun P => Base P → 0 ≤ X P ∧ X P ≤ Y P) : UB I X a b j := by
  obtain ⟨C, hC⟩ := hY
  exact ⟨C, (hC.and h).mono fun P ⟨h1, h2⟩ hB => ⟨(h2 hB).1, (h2 hB).2.trans (h1 hB).2⟩⟩

/-- Equal exponents. -/
theorem congr (hX : UB I X a b j) (ha : a = a') (hb : b = b') (hj : j = j') : UB I X a' b' j' := by
  subst ha hb hj; exact hX

/-- A nonnegative constant. -/
theorem const (c : ℝ) (hc : 0 ≤ c) : UB I (fun _ => c) 0 0 0 :=
  ⟨c, ⟨0, fun _ _ _ _ hB => ⟨hc, by rw [mono_zero, mul_one]⟩⟩⟩

/-- A monomial. -/
theorem mono' (a b j : ℝ) : UB I (fun P => mono P a b j) a b j :=
  ⟨1, ⟨0, fun _ _ _ _ hB => ⟨(mono_pos hB _ _ _).le, by rw [one_mul]⟩⟩⟩

/-- `n^α`. -/
theorem npow (a : ℝ) : UB I (fun P => (P.n : ℝ) ^ a) a 0 0 :=
  (mono' (I := I) a 0 0).of_le ⟨0, fun _ _ _ _ hB => ⟨by have := hB.n_pos; positivity, by simp [mono]⟩⟩

/-- `G^β`. -/
theorem Gpow (b : ℝ) : UB I (fun P => P.G ^ b) 0 b 0 :=
  (mono' (I := I) 0 b 0).of_le ⟨0, fun _ _ _ _ hB => ⟨by have := hB.G_pos; positivity, by simp [mono]⟩⟩

/-- `ℓ^j`. -/
theorem ellpow (j : ℝ) : UB I (fun P => P.ell ^ j) 0 0 j :=
  (mono' (I := I) 0 0 j).of_le ⟨0, fun _ _ _ _ hB => ⟨by have := hB.ell_pos; positivity, by simp [mono]⟩⟩

/-- `n`. -/
theorem n : UB I (fun P => (P.n : ℝ)) 1 0 0 :=
  (npow (I := I) 1).of_le ⟨0, fun _ _ _ _ hB => ⟨by have := hB.n_pos; positivity, by simp⟩⟩

/-- `G`. -/
theorem G : UB I (fun P => P.G) 0 1 0 :=
  (Gpow (I := I) 1).of_le ⟨0, fun _ _ _ _ hB => ⟨hB.G_pos.le, by simp⟩⟩

/-- `ℓ`. -/
theorem ell : UB I (fun P => P.ell) 0 0 1 :=
  (ellpow (I := I) 1).of_le ⟨0, fun _ _ _ _ hB => ⟨hB.ell_pos.le, by simp⟩⟩

/-- Larger exponents of `n` and `ℓ`. -/
theorem weaken (hX : UB I X a b j) (ha : a ≤ a') (hj : j ≤ j') : UB I X a' b j' := by
  obtain ⟨C, hC⟩ := hX
  refine ⟨max C 0, hC.mono fun P hP hB => ⟨(hP hB).1, (hP hB).2.trans ?_⟩⟩
  calc C * mono P a b j ≤ max C 0 * mono P a b j :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (mono_pos hB _ _ _).le
    _ ≤ max C 0 * mono P a' b j' := mul_le_mul_of_nonneg_left (mono_le_mono hB ha hj) (le_max_right _ _)

/-- A positive power of `G` traded for a power of `n`. -/
theorem weakenG (hX : UB I X a b j) (hb : b' ≤ b) : UB I X (a - 4 / 9 * (b - b')) b' j := by
  obtain ⟨C, hC⟩ := hX
  refine ⟨max C 0, hC.mono fun P hP hB => ⟨(hP hB).1, (hP hB).2.trans ?_⟩⟩
  calc C * mono P a b j ≤ max C 0 * mono P a b j :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (mono_pos hB _ _ _).le
    _ ≤ max C 0 * mono P (a - 4 / 9 * (b - b')) b' j :=
        mul_le_mul_of_nonneg_left (mono_le_mono_G hB hb) (le_max_right _ _)

theorem add (hX : UB I X a b j) (hY : UB I Y a b j) : UB I (fun P => X P + Y P) a b j := by
  obtain ⟨C, hC⟩ := hX
  obtain ⟨C', hC'⟩ := hY
  exact ⟨C + C', (hC.and hC').mono fun P ⟨h1, h2⟩ hB => ⟨add_nonneg (h1 hB).1 (h2 hB).1, by
    have := (h1 hB).2; have := (h2 hB).2; rw [add_mul]; linarith⟩⟩

theorem mul (hX : UB I X a b j) (hY : UB I Y a' b' j') :
    UB I (fun P => X P * Y P) (a + a') (b + b') (j + j') := by
  obtain ⟨C, hC⟩ := hX
  obtain ⟨C', hC'⟩ := hY
  refine ⟨C * C', (hC.and hC').mono fun P ⟨h1, h2⟩ hB => ⟨mul_nonneg (h1 hB).1 (h2 hB).1, ?_⟩⟩
  obtain ⟨x0, x1⟩ := h1 hB
  obtain ⟨y0, y1⟩ := h2 hB
  have hm := mono_pos hB a' b' j'
  calc X P * Y P ≤ (C * mono P a b j) * (C' * mono P a' b' j') :=
        mul_le_mul x1 y1 y0 (le_trans x0 x1)
    _ = C * C' * mono P (a + a') (b + b') (j + j') := by rw [← mono_mul hB]; ring

/-- A nonnegative constant factor. -/
theorem const_mul (c : ℝ) (hc : 0 ≤ c) (hX : UB I X a b j) : UB I (fun P => c * X P) a b j :=
  ((const (I := I) c hc).mul hX).congr (by ring) (by ring) (by ring)

theorem pow (hX : UB I X a b j) (k : ℕ) : UB I (fun P => X P ^ k) (k * a) (k * b) (k * j) := by
  obtain ⟨C, hC⟩ := hX
  refine ⟨C ^ k, hC.mono fun P hP hB => ⟨pow_nonneg (hP hB).1 _, ?_⟩⟩
  rw [← mono_pow hB, ← mul_pow]
  exact pow_le_pow_left₀ (hP hB).1 (hP hB).2 k

theorem sqrt (hX : UB I X a b j) : UB I (fun P => √(X P)) (a / 2) (b / 2) (j / 2) := by
  obtain ⟨C, hC⟩ := hX
  refine ⟨√(max C 0), hC.mono fun P hP hB => ⟨Real.sqrt_nonneg _, ?_⟩⟩
  rw [← mono_sqrt hB, ← Real.sqrt_mul (le_max_right _ _)]
  refine Real.sqrt_le_sqrt ((hP hB).2.trans ?_)
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mono_pos hB _ _ _).le

theorem max' (hX : UB I X a b j) (hY : UB I Y a b j) : UB I (fun P => max (X P) (Y P)) a b j := by
  obtain ⟨C, hC⟩ := hX
  obtain ⟨C', hC'⟩ := hY
  refine ⟨max C C', (hC.and hC').mono fun P ⟨h1, h2⟩ hB => ⟨le_max_of_le_left (h1 hB).1, max_le ?_ ?_⟩⟩
  · exact (h1 hB).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (mono_pos hB _ _ _).le)
  · exact (h2 hB).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (mono_pos hB _ _ _).le)

end UB

/-! ### Lower bounds -/

namespace LB

variable {I : Inputs} {X Y : Point → ℝ} {a b j a' b' j' : ℝ}

theorem pos (hX : LB I X a b j) : I.Eventually fun P => Base P → 0 < X P := by
  obtain ⟨c, hc, hC⟩ := hX
  exact hC.mono fun P hP hB => lt_of_lt_of_le (mul_pos hc (mono_pos hB _ _ _)) (hP hB)

/-- A lower bound through a pointwise comparison. -/
theorem of_le (hY : LB I Y a b j) (h : I.Eventually fun P => Base P → Y P ≤ X P) : LB I X a b j := by
  obtain ⟨c, hc, hC⟩ := hY
  exact ⟨c, hc, (hC.and h).mono fun P ⟨h1, h2⟩ hB => (h1 hB).trans (h2 hB)⟩

theorem congr (hX : LB I X a b j) (ha : a = a') (hb : b = b') (hj : j = j') : LB I X a' b' j' := by
  subst ha hb hj; exact hX

/-- A positive constant. -/
theorem const (c : ℝ) (hc : 0 < c) : LB I (fun _ => c) 0 0 0 :=
  ⟨c, hc, ⟨0, fun _ _ _ _ _ => by rw [mono_zero, mul_one]⟩⟩

/-- A monomial. -/
theorem mono' (a b j : ℝ) : LB I (fun P => mono P a b j) a b j :=
  ⟨1, one_pos, ⟨0, fun _ _ _ _ _ => by rw [one_mul]⟩⟩

theorem npow (a : ℝ) : LB I (fun P => (P.n : ℝ) ^ a) a 0 0 :=
  (mono' (I := I) a 0 0).of_le ⟨0, fun _ _ _ _ _ => by simp [mono]⟩

theorem Gpow (b : ℝ) : LB I (fun P => P.G ^ b) 0 b 0 :=
  (mono' (I := I) 0 b 0).of_le ⟨0, fun _ _ _ _ _ => by simp [mono]⟩

theorem ellpow (j : ℝ) : LB I (fun P => P.ell ^ j) 0 0 j :=
  (mono' (I := I) 0 0 j).of_le ⟨0, fun _ _ _ _ _ => by simp [mono]⟩

theorem n : LB I (fun P => (P.n : ℝ)) 1 0 0 :=
  (npow (I := I) 1).of_le ⟨0, fun _ _ _ _ _ => by simp⟩

theorem G : LB I (fun P => P.G) 0 1 0 :=
  (Gpow (I := I) 1).of_le ⟨0, fun _ _ _ _ _ => by simp⟩

theorem ell : LB I (fun P => P.ell) 0 0 1 :=
  (ellpow (I := I) 1).of_le ⟨0, fun _ _ _ _ _ => by simp⟩

/-- Smaller exponents of `n` and `ℓ`. -/
theorem weaken (hX : LB I X a b j) (ha : a' ≤ a) (hj : j' ≤ j) : LB I X a' b j' := by
  obtain ⟨c, hc, hC⟩ := hX
  exact ⟨c, hc, hC.mono fun P hP hB => le_trans (mul_le_mul_of_nonneg_left (mono_le_mono hB ha hj) hc.le) (hP hB)⟩

theorem add_left (hX : UB I X a' b' j') (hY : LB I Y a b j) : LB I (fun P => X P + Y P) a b j :=
  hY.of_le ((UB.nonneg hX).mono fun _ hP hB => le_add_of_nonneg_left (hP hB))

theorem add_right (hX : LB I X a b j) (hY : UB I Y a' b' j') : LB I (fun P => X P + Y P) a b j :=
  hX.of_le ((UB.nonneg hY).mono fun _ hP hB => le_add_of_nonneg_right (hP hB))

theorem mul (hX : LB I X a b j) (hY : LB I Y a' b' j') :
    LB I (fun P => X P * Y P) (a + a') (b + b') (j + j') := by
  obtain ⟨c, hc, hC⟩ := hX
  obtain ⟨c', hc', hC'⟩ := hY
  refine ⟨c * c', mul_pos hc hc', (hC.and hC').mono fun P ⟨h1, h2⟩ hB => ?_⟩
  have m1 := mono_pos hB a b j
  have m2 := mono_pos hB a' b' j'
  calc c * c' * mono P (a + a') (b + b') (j + j') = (c * mono P a b j) * (c' * mono P a' b' j') := by
        rw [← mono_mul hB]; ring
    _ ≤ X P * Y P := mul_le_mul (h1 hB) (h2 hB) (by positivity) (le_trans (by positivity) (h1 hB))

theorem const_mul (c : ℝ) (hc : 0 < c) (hX : LB I X a b j) : LB I (fun P => c * X P) a b j :=
  ((const (I := I) c hc).mul hX).congr (by ring) (by ring) (by ring)

theorem pow (hX : LB I X a b j) (k : ℕ) : LB I (fun P => X P ^ k) (k * a) (k * b) (k * j) := by
  obtain ⟨c, hc, hC⟩ := hX
  refine ⟨c ^ k, pow_pos hc k, hC.mono fun P hP hB => ?_⟩
  rw [← mono_pow hB, ← mul_pow]
  exact pow_le_pow_left₀ (mul_pos hc (mono_pos hB _ _ _)).le (hP hB) k

theorem sqrt (hX : LB I X a b j) : LB I (fun P => √(X P)) (a / 2) (b / 2) (j / 2) := by
  obtain ⟨c, hc, hC⟩ := hX
  refine ⟨√c, Real.sqrt_pos.2 hc, hC.mono fun P hP hB => ?_⟩
  rw [← mono_sqrt hB, ← Real.sqrt_mul hc.le]
  exact Real.sqrt_le_sqrt (hP hB)

/-- The quotient of an upper bound by a lower bound. -/
theorem div (hX : LB I X a b j) (hY : UB I Y a' b' j') (hY0 : I.Eventually fun P => Base P → 0 < Y P) :
    LB I (fun P => X P / Y P) (a - a') (b - b') (j - j') := by
  obtain ⟨c, hc, hC⟩ := hX
  obtain ⟨C, hC'⟩ := hY
  refine ⟨c / max C 1, div_pos hc (lt_of_lt_of_le one_pos (le_max_right _ _)),
    ((hC.and hC').and hY0).mono fun P ⟨⟨h1, h2⟩, h3⟩ hB => ?_⟩
  have m1 := mono_pos hB a b j
  have m2 := mono_pos hB a' b' j'
  have hy := h3 hB
  have hM : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hYle : Y P ≤ max C 1 * mono P a' b' j' :=
    (h2 hB).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) m2.le)
  rw [← mono_div hB, le_div_iff₀ hy]
  calc c / max C 1 * (mono P a b j / mono P a' b' j') * Y P
      ≤ c / max C 1 * (mono P a b j / mono P a' b' j') * (max C 1 * mono P a' b' j') := by gcongr
    _ = c * mono P a b j := by field_simp
    _ ≤ X P := h1 hB

end LB

namespace UB

variable {I : Inputs} {X Y : Point → ℝ} {a b j a' b' j' : ℝ}

/-- The quotient of an upper bound by a lower bound. -/
theorem div (hX : UB I X a b j) (hY : LB I Y a' b' j') :
    UB I (fun P => X P / Y P) (a - a') (b - b') (j - j') := by
  obtain ⟨C, hC⟩ := hX
  obtain ⟨c, hc, hC'⟩ := hY
  refine ⟨C / c, (hC.and hC').mono fun P ⟨h1, h2⟩ hB => ?_⟩
  have m1 := mono_pos hB a b j
  have m2 := mono_pos hB a' b' j'
  have hy : 0 < Y P := lt_of_lt_of_le (mul_pos hc m2) (h2 hB)
  obtain ⟨x0, x1⟩ := h1 hB
  refine ⟨div_nonneg x0 hy.le, ?_⟩
  rw [← mono_div hB, div_le_iff₀ hy]
  have hC0 : 0 ≤ C := by
    by_contra hneg
    have : C * mono P a b j < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) m1
    linarith
  calc X P ≤ C * mono P a b j := x1
    _ = C / c * (mono P a b j / mono P a' b' j') * (c * mono P a' b' j') := by field_simp
    _ ≤ C / c * (mono P a b j / mono P a' b' j') * Y P := by
        gcongr
        exact h2 hB

/-- The inverse of a lower bound. -/
theorem inv (hY : LB I Y a b j) : UB I (fun P => 1 / Y P) (-a) (-b) (-j) :=
  ((const (I := I) 1 zero_le_one).div hY).congr (by ring) (by ring) (by ring)

/-- A natural ceiling, when the monomial is at least one. -/
theorem natCeil (hX : UB I X a b j) (ha : 0 ≤ a) (hb : b ≤ 0) (hj : 0 ≤ j) :
    UB I (fun P => (⌈X P⌉₊ : ℝ)) a b j := by
  obtain ⟨C, hC⟩ := hX
  refine ⟨max C 0 + 1, hC.mono fun P hP hB => ⟨Nat.cast_nonneg _, ?_⟩⟩
  have h1 := one_le_mono hB ha hb hj
  have hc := (Nat.ceil_lt_add_one (hP hB).1).le
  have : X P ≤ max C 0 * mono P a b j :=
    (hP hB).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (mono_pos hB _ _ _).le)
  nlinarith

/-- The logarithm of a quantity at least one: at most a constant times `ℓ`. -/
theorem log (hX : UB I X a b j) (h1 : I.Eventually fun P => Base P → 1 ≤ X P) :
    UB I (fun P => Real.log (X P)) 0 0 1 := by
  obtain ⟨C, hC⟩ := hX
  refine ⟨|Real.log (max C 1)| + |a| + |b| + |j|, (hC.and h1).mono fun P ⟨hP, h1⟩ hB => ?_⟩
  have hx1 := h1 hB
  have m := mono_pos hB a b j
  refine ⟨Real.log_nonneg hx1, ?_⟩
  have hM : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hle : X P ≤ max C 1 * mono P a b j :=
    (hP hB).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) m.le)
  have hl := Real.log_le_log (by linarith) hle
  rw [Real.log_mul hM.ne' m.ne'] at hl
  have hlm := log_mono_le hB a b j
  have hℓ := hB.ell_ge
  have : Real.log (max C 1) ≤ |Real.log (max C 1)| * P.ell :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hℓ)
  have e : (P.ell : ℝ) ^ (1 : ℝ) = P.ell := rpow_one _
  simp only [mono, rpow_zero, one_mul, e]
  nlinarith

/-- The natural ceiling of a nonnegative multiple of the logarithm of a positive quantity. -/
theorem natCeil_log (hX : UB I X a b j) (hX0 : I.Eventually fun P => Base P → 0 < X P) (c : ℝ) (hc : 0 ≤ c) :
    UB I (fun P => (⌈c * Real.log (X P)⌉₊ : ℝ)) 0 0 1 := by
  obtain ⟨C, hC⟩ := hX
  refine ⟨c * (|Real.log (max C 1)| + |a| + |b| + |j|) + 1, (hC.and hX0).mono fun P ⟨hP, h0⟩ hB =>
    ⟨Nat.cast_nonneg _, ?_⟩⟩
  have x0 := h0 hB
  have m := mono_pos hB a b j
  have hM : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hle : X P ≤ max C 1 * mono P a b j :=
    (hP hB).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) m.le)
  have hl : Real.log (X P) ≤ Real.log (max C 1) + Real.log (mono P a b j) := by
    rw [← Real.log_mul hM.ne' m.ne']; exact Real.log_le_log x0 hle
  have hlm := log_mono_le hB a b j
  have hℓ := hB.ell_ge
  have hceil : (⌈c * Real.log (X P)⌉₊ : ℝ) ≤ max (c * Real.log (X P)) 0 + 1 := by
    have h1 : ⌈c * Real.log (X P)⌉₊ ≤ ⌈max (c * Real.log (X P)) 0⌉₊ := Nat.ceil_mono (le_max_left _ _)
    have h2 := Nat.ceil_lt_add_one (le_max_right (c * Real.log (X P)) 0)
    have h1' : (⌈c * Real.log (X P)⌉₊ : ℝ) ≤ ⌈max (c * Real.log (X P)) 0⌉₊ := by exact_mod_cast h1
    linarith
  have hL : |Real.log (max C 1)| ≤ |Real.log (max C 1)| * P.ell := le_mul_of_one_le_right (abs_nonneg _) hℓ
  have hlx : c * Real.log (X P) ≤ c * (|Real.log (max C 1)| * P.ell + (|a| + |b| + |j|) * P.ell) :=
    mul_le_mul_of_nonneg_left (by linarith [le_abs_self (Real.log (max C 1))]) hc
  have hmax : max (c * Real.log (X P)) 0 ≤ c * (|Real.log (max C 1)| * P.ell + (|a| + |b| + |j|) * P.ell) :=
    max_le hlx (by positivity)
  have e : mono P 0 0 1 = P.ell := by simp [mono]
  rw [e]
  nlinarith


/-- A smaller power of `G`, since `G ≤ 1`. -/
theorem weakenGle (hX : UB I X a b j) (hb : b' ≤ b) : UB I X a b' j := by
  obtain ⟨C, hC⟩ := hX
  refine ⟨max C 0, hC.mono fun P hP hB => ⟨(hP hB).1, (hP hB).2.trans ?_⟩⟩
  have := hB.n_pos
  have := hB.G_pos
  have := hB.ell_pos
  have hG : P.G ^ b ≤ P.G ^ b' := rpow_le_rpow_of_exponent_ge hB.G_pos hB.G_le_one hb
  have h1 : mono P a b j ≤ mono P a b' j := by
    unfold mono
    have : 0 < (P.n : ℝ) ^ a := by positivity
    have : 0 < P.ell ^ j := by positivity
    gcongr
  calc C * mono P a b j ≤ max C 0 * mono P a b j :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (mono_pos hB _ _ _).le
    _ ≤ max C 0 * mono P a b' j := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)

/-- Any larger monomial: larger powers of `n` and `ℓ`, a smaller power of `G`. -/
theorem weaken' (hX : UB I X a b j) (ha : a ≤ a') (hb : b' ≤ b) (hj : j ≤ j') : UB I X a' b' j' :=
  (hX.weaken ha hj).weakenGle hb

/-- A sum of two bounds, at a common larger monomial. -/
theorem add' (hX : UB I X a b j) (hY : UB I Y a' b' j') {a'' b'' j'' : ℝ} (h1 : a ≤ a'') (h2 : b'' ≤ b)
    (h3 : j ≤ j'') (h4 : a' ≤ a'') (h5 : b'' ≤ b') (h6 : j' ≤ j'') : UB I (fun P => X P + Y P) a'' b'' j'' :=
  (hX.weaken' h1 h2 h3).add (hY.weaken' h4 h5 h6)

/-- An upper bound on a quantity below a bounded one, without its sign: eventually `X ≤ C n^α G^β ℓ^j`. -/
theorem le_of_le (hY : UB I Y a b j) (h : I.Eventually fun P => Base P → X P ≤ Y P) :
    ∃ C : ℝ, I.Eventually fun P => Base P → X P ≤ C * mono P a b j := by
  obtain ⟨C, hC⟩ := hY
  exact ⟨C, (hC.and h).mono fun P ⟨h1, h2⟩ hB => (h2 hB).trans (h1 hB).2⟩

/-- A row below the top power: `n^α ℓ^j` with `α + j' c₁ < 26/9` for a natural `j' ≥ j` is eventually below `n^{26/9}`. -/
theorem absorb (hX : UB I X a 0 j) (hc1 : 0 < I.c1) (hg : 0 ≤ (I.E.g : ℝ)) (j' : ℕ) (hj : j ≤ j')
    (hlt : a + j' * I.c1 < 26 / 9) : UB I X (26 / 9) 0 0 := by
  obtain ⟨C, hC⟩ := hX
  obtain ⟨n0, h0⟩ := Inputs.eventually_polylog_le (I := I) hc1 hg (max C 0) a (26 / 9) j' hlt
  refine ⟨1, ⟨max n0 hC.choose, fun n hn G hG hB => ⟨(hC.choose_spec n (le_trans (le_max_right _ _) hn) G hG hB).1,
    ?_⟩⟩⟩
  have h1 := hC.choose_spec n (le_trans (le_max_right _ _) hn) G hG hB
  have h2 := h0 n (le_trans (le_max_left _ _) hn) G hG
  set P : Point := ⟨I, n, G⟩
  have hm : mono P a 0 j ≤ (P.n : ℝ) ^ a * P.ell ^ j' := by
    have := hB.n_pos
    have := hB.ell_pos
    unfold mono
    rw [rpow_zero, mul_one, ← rpow_natCast]
    have : 0 < (P.n : ℝ) ^ a := by positivity
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hB.ell_ge hj) this.le
  have e : mono P (26 / 9) 0 0 = (P.n : ℝ) ^ (26 / 9 : ℝ) := by simp [mono]
  rw [e, one_mul]
  calc X P ≤ C * mono P a 0 j := h1.2
    _ ≤ max C 0 * mono P a 0 j := mul_le_mul_of_nonneg_right (le_max_left _ _) (mono_pos hB _ _ _).le
    _ ≤ max C 0 * ((P.n : ℝ) ^ a * P.ell ^ j') := mul_le_mul_of_nonneg_left hm (le_max_right _ _)
    _ = max C 0 * (P.n : ℝ) ^ a * P.ell ^ j' := by ring
    _ ≤ (P.n : ℝ) ^ (26 / 9 : ℝ) := h2

end UB

end Bill

end BcoDim.Main
