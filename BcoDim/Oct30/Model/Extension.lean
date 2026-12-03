/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Interfaces.Model.RadialExt
public import Mathlib.Analysis.Convex.Approximation
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linter.Style
public import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Lemma 2.2 of the paper: the radial extension of a loss of the ball

For `f` convex and `1`-Lipschitz on the closed unit ball, `ext f x = f (retr x) + betaR (max 1 ‖x‖)` equals `f` on
the ball, is convex and `5/2`-Lipschitz on the whole space, and grows at least like `2 (‖x‖ - 1)` off the ball
(Lemma 2.2 of the paper at `ρ = L = 1`). `radialExtFacts` proves the interface `RadialExtFacts` of
Interfaces/Model/RadialExt.lean.

The proof is not the one of the notes (mollification and second variation): `ext f` is the upper envelope of a family
of explicit convex `5/2`-Lipschitz functions (`convexOn_lipschitz_of_envelope`).

* Minorants. Through every point `y` of the ball, below `f y` by any `ε > 0`, passes an affine minorant
  `c₀ + ⟪g, ·⟫` of `f` on the ball with `‖g‖ ≤ 1` (`exists_minorant`): Mathlib's affine minorant
  (`ConvexOn.exists_affine_le_of_lt`, Hahn-Banach) of the McShane extension `lipExt f`, which is convex and
  `1`-Lipschitz on the whole space, so that its minorants have slope at most `1`.
* The family. For a minorant `(g, c₀)` and `σ = √(1 - ‖g‖²)`: `linPiece g c₀ x = c₀ + ⟪g, x⟫`, and for
  `‖p‖² + q² ≤ 4`, `radPiece g c₀ p q x = c₀ + ⟪p, x + g⟫ + q σ + (2 - (‖p‖² + q²)/2) ‖x‖ - 3`. Each is an affine
  function plus a nonnegative multiple of the norm, and `5/2`-Lipschitz since `‖p‖ + 2 - ‖p‖²/2 ≤ 5/2`.
* Below `ext f`. Off the ball, with `r = ‖x‖`, completing the square:
  `2 r (c₀ + ⟪g, x⟫/r + betaR r - radPiece) = ‖x + g - r p‖² + (σ - r q)²`. In the ball, `radPiece ≤ linPiece`, since
  `A² - ‖p - g‖² = (A - 1)² + (q - σ)²` with `A = 1 + (‖p‖² + q²)/2 - ⟪p, g⟫ - q σ`.
* Touching. In the ball, `linPiece` of a minorant through `x`; off the ball, `radPiece` with `p = (x + g)/r` and
  `q = σ/r` of a minorant through `x/r`, which equals `c₀ + ⟪g, x/r⟫ + betaR r`.
-/

open Metric

namespace BcoDim.Oct30

/-! ### Upper envelopes of convex `K`-Lipschitz functions -/

section Envelope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function bounded below by every member of a family of convex `K`-Lipschitz functions, and approached by members
from below at every point, is convex and `K`-Lipschitz. -/
theorem convexOn_lipschitz_of_envelope {φ : E → ℝ} {K : NNReal} (𝓜 : Set (E → ℝ))
    (hconv : ∀ m ∈ 𝓜, ConvexOn ℝ Set.univ m) (hlip : ∀ m ∈ 𝓜, LipschitzWith K m)
    (hle : ∀ m ∈ 𝓜, ∀ x, m x ≤ φ x) (happrox : ∀ x, ∀ ε > 0, ∃ m ∈ 𝓜, φ x - ε < m x) :
    ConvexOn ℝ Set.univ φ ∧ LipschitzWith K φ := by
  constructor
  · refine ⟨convex_univ, fun x _ y _ a c ha hc hac => ?_⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨m, hm, hmx⟩ := happrox (a • x + c • y) ε hε
    have h1 := (hconv m hm).2 (Set.mem_univ x) (Set.mem_univ y) ha hc hac
    have h2 := mul_le_mul_of_nonneg_left (hle m hm x) ha
    have h3 := mul_le_mul_of_nonneg_left (hle m hm y) hc
    simp only [smul_eq_mul] at h1 ⊢
    linarith
  · refine LipschitzWith.of_le_add_mul K fun x y => ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨m, hm, hmx⟩ := happrox x ε hε
    have h1 := (hlip m hm).dist_le_mul x y
    have h2 := hle m hm y
    rw [Real.dist_eq] at h1
    have h3 := le_abs_self (m x - m y)
    linarith

end Envelope

variable {D : ℕ}

lemma zero_mem_closedBall_one : (0 : Euc D) ∈ closedBall (0 : Euc D) 1 := mem_closedBall_self zero_le_one

instance : Nonempty (closedBall (0 : Euc D) 1) := ⟨⟨0, zero_mem_closedBall_one⟩⟩

lemma inv_norm_smul_mem {x : Euc D} (hx : 1 ≤ ‖x‖) : ‖x‖⁻¹ • x ∈ closedBall (0 : Euc D) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by positivity)]

lemma ext_of_norm_le (f : Euc D → ℝ) {x : Euc D} (hx : ‖x‖ ≤ 1) : ext f x = f x := by
  simp [ext, retr, max_eq_left hx, betaR]

lemma ext_of_one_le (f : Euc D → ℝ) {x : Euc D} (hx : 1 ≤ ‖x‖) : ext f x = f (‖x‖⁻¹ • x) + betaR ‖x‖ := by
  simp only [ext, retr, max_eq_right hx]

/-! ### Affine minorants of slope at most one -/

section Minorant

/-- The McShane extension of `f` from the closed unit ball, at constant `1`. -/
noncomputable def lipExt (f : Euc D → ℝ) (x : Euc D) : ℝ :=
  ⨅ z : closedBall (0 : Euc D) 1, f z + ‖x - z‖

variable {f : Euc D → ℝ}

lemma lipExt_bddBelow (hf : LipschitzOnWith 1 f (closedBall (0 : Euc D) 1)) (x : Euc D) :
    BddBelow (Set.range fun z : closedBall (0 : Euc D) 1 => f z + ‖x - z‖) := by
  refine ⟨f 0 - 1, ?_⟩
  rintro _ ⟨z, rfl⟩
  have h1 := hf.dist_le_mul z.1 z.2 0 zero_mem_closedBall_one
  have h2 : dist (z : Euc D) 0 ≤ 1 := z.2
  rw [Real.dist_eq, NNReal.coe_one, one_mul] at h1
  have h3 := neg_abs_le (f z - f 0)
  have h4 := norm_nonneg (x - z)
  show f 0 - 1 ≤ f z + ‖x - z‖
  linarith

lemma lipExt_le (hf : LipschitzOnWith 1 f (closedBall (0 : Euc D) 1)) (x : Euc D) {z : Euc D}
    (hz : z ∈ closedBall (0 : Euc D) 1) : lipExt f x ≤ f z + ‖x - z‖ :=
  ciInf_le (lipExt_bddBelow hf x) ⟨z, hz⟩

lemma lipExt_eq (hf : LipschitzOnWith 1 f (closedBall (0 : Euc D) 1)) {y : Euc D}
    (hy : y ∈ closedBall (0 : Euc D) 1) : lipExt f y = f y := by
  refine le_antisymm (by simpa using lipExt_le hf y hy) (le_ciInf fun z => ?_)
  have h1 := hf.dist_le_mul y hy z.1 z.2
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm] at h1
  have h2 := le_abs_self (f y - f z)
  linarith

lemma lipExt_le_add (hf : LipschitzOnWith 1 f (closedBall (0 : Euc D) 1)) (x x' : Euc D) :
    lipExt f x ≤ lipExt f x' + ‖x - x'‖ := by
  have : lipExt f x - ‖x - x'‖ ≤ lipExt f x' := le_ciInf fun z => by
    have h1 := lipExt_le hf x z.2
    have h2 := dist_triangle x x' (z : Euc D)
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at h2
    linarith
  linarith

lemma lipExt_lipschitz (hf : LipschitzOnWith 1 f (closedBall (0 : Euc D) 1)) : LipschitzWith 1 (lipExt f) :=
  LipschitzWith.of_le_add_mul 1 fun x x' => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm]
    exact lipExt_le_add hf x x'

lemma lipExt_convexOn (hf : f ∈ LossB D) : ConvexOn ℝ Set.univ (lipExt f) := by
  refine ⟨convex_univ, fun x _ y _ a c ha hc hac => ?_⟩
  simp only [smul_eq_mul]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨z₁, hz₁⟩ := exists_lt_of_ciInf_lt (show lipExt f x < lipExt f x + ε by linarith)
  obtain ⟨z₂, hz₂⟩ := exists_lt_of_ciInf_lt (show lipExt f y < lipExt f y + ε by linarith)
  have hz₁' : f z₁ + ‖x - z₁‖ < lipExt f x + ε := hz₁
  have hz₂' : f z₂ + ‖y - z₂‖ < lipExt f y + ε := hz₂
  have hz : a • (z₁ : Euc D) + c • (z₂ : Euc D) ∈ closedBall (0 : Euc D) 1 :=
    convex_closedBall (0 : Euc D) 1 z₁.2 z₂.2 ha hc hac
  have h1 := lipExt_le hf.2 (a • x + c • y) hz
  have h2 := hf.1.2 z₁.2 z₂.2 ha hc hac
  simp only [smul_eq_mul] at h2
  have h3 : ‖a • x + c • y - (a • (z₁ : Euc D) + c • (z₂ : Euc D))‖ ≤ a * ‖x - z₁‖ + c * ‖y - z₂‖ := by
    calc ‖a • x + c • y - (a • (z₁ : Euc D) + c • (z₂ : Euc D))‖
        = ‖a • (x - z₁) + c • (y - z₂)‖ := by rw [smul_sub, smul_sub]; congr 1; abel
      _ ≤ ‖a • (x - z₁)‖ + ‖c • (y - z₂)‖ := norm_add_le _ _
      _ = a * ‖x - z₁‖ + c * ‖y - z₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc]
  have h4 := mul_le_mul_of_nonneg_left hz₁'.le ha
  have h5 := mul_le_mul_of_nonneg_left hz₂'.le hc
  have h6 : a * ε + c * ε = ε := by rw [← add_mul, hac, one_mul]
  linarith

/-- An affine minorant of `f` on the ball, of slope at most `1`, within `ε` of `f` at a given point of the ball. -/
theorem exists_minorant (hf : f ∈ LossB D) {y : Euc D} (hy : y ∈ closedBall (0 : Euc D) 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ g : Euc D, ∃ c₀ : ℝ, ‖g‖ ≤ 1 ∧ (∀ z ∈ closedBall (0 : Euc D) 1, c₀ + inner ℝ g z ≤ f z) ∧
      f y - ε < c₀ + inner ℝ g y := by
  obtain ⟨l, c, hle, heq⟩ := (lipExt_convexOn hf).exists_affine_le_of_lt (𝕜 := ℝ) (Set.mem_univ y)
    (show f y - ε / 2 < lipExt f y by rw [lipExt_eq hf.2 hy]; linarith) isClosed_univ
    ((lipExt_lipschitz hf.2).continuous.lowerSemicontinuous.lowerSemicontinuousOn _)
  have hle' : ∀ z, l z + c ≤ lipExt f z := fun z => by
    simpa using hle ⟨z, Set.mem_univ z⟩
  have heq' : l y + c = f y - ε / 2 := by simpa using heq
  have hl : ∀ v, l v ≤ ‖v‖ := by
    intro v
    by_contra hv
    replace hv := not_le.1 hv
    have h0 : c ≤ lipExt f 0 := by simpa using hle' 0
    have hpos : 0 < l v - ‖v‖ := by linarith
    have h3 : (lipExt f 0 - c + 1) / (l v - ‖v‖) * (l v - ‖v‖) = lipExt f 0 - c + 1 :=
      div_mul_cancel₀ _ hpos.ne'
    have ht : 0 < (lipExt f 0 - c + 1) / (l v - ‖v‖) := div_pos (by linarith) hpos
    generalize (lipExt f 0 - c + 1) / (l v - ‖v‖) = t at h3 ht
    have h1 := hle' (t • v)
    have h2 := lipExt_le_add hf.2 (t • v) 0
    rw [map_smul, smul_eq_mul] at h1
    rw [sub_zero, norm_smul, Real.norm_of_nonneg ht.le] at h2
    linarith
  refine ⟨(InnerProductSpace.toDual ℝ (Euc D)).symm l, c, ?_, fun z hz => ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound l zero_le_one fun v => ?_
    rw [one_mul, Real.norm_eq_abs, abs_le]
    have := hl (-v)
    rw [map_neg, norm_neg] at this
    exact ⟨by linarith, hl v⟩
  · rw [InnerProductSpace.toDual_symm_apply, add_comm, ← lipExt_eq hf.2 hz]
    exact hle' z
  · rw [InnerProductSpace.toDual_symm_apply]
    linarith

end Minorant

/-! ### The family -/

section Pieces

/-- The affine members of the family. -/
noncomputable def linPiece (g : Euc D) (c₀ : ℝ) (x : Euc D) : ℝ := c₀ + inner ℝ g x

/-- The radial members of the family. -/
noncomputable def radPiece (g : Euc D) (c₀ : ℝ) (p : Euc D) (q : ℝ) (x : Euc D) : ℝ :=
  c₀ + inner ℝ p (x + g) + q * √(1 - ‖g‖ ^ 2) + (2 - (‖p‖ ^ 2 + q ^ 2) / 2) * ‖x‖ - 3

lemma coe_five_halves : ((5 / 2 : NNReal) : ℝ) = 5 / 2 := by norm_num

lemma linPiece_convexOn (g : Euc D) (c₀ : ℝ) : ConvexOn ℝ Set.univ (linPiece g c₀) := by
  refine ⟨convex_univ, fun x _ y _ a c ha hc hac => ?_⟩
  obtain rfl : c = 1 - a := by linarith
  simp only [linPiece, inner_add_right, real_inner_smul_right, smul_eq_mul]
  linarith

lemma radPiece_convexOn (g : Euc D) (c₀ : ℝ) {p : Euc D} {q : ℝ} (hpq : ‖p‖ ^ 2 + q ^ 2 ≤ 4) :
    ConvexOn ℝ Set.univ (radPiece g c₀ p q) := by
  refine ⟨convex_univ, fun x _ y _ a c ha hc hac => ?_⟩
  have hk : 0 ≤ 2 - (‖p‖ ^ 2 + q ^ 2) / 2 := by linarith
  have hn : ‖a • x + c • y‖ ≤ a * ‖x‖ + c * ‖y‖ := by
    calc ‖a • x + c • y‖ ≤ ‖a • x‖ + ‖c • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + c * ‖y‖ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc]
  have h1 := mul_le_mul_of_nonneg_left hn hk
  obtain rfl : c = 1 - a := by linarith
  simp only [radPiece, inner_add_right, real_inner_smul_right, smul_eq_mul]
  linarith

lemma linPiece_lipschitz {g : Euc D} (hg : ‖g‖ ≤ 1) (c₀ : ℝ) : LipschitzWith (5 / 2) (linPiece g c₀) :=
  LipschitzWith.of_le_add_mul _ fun x y => by
    rw [coe_five_halves, dist_eq_norm]
    have h1 := real_inner_le_norm g (x - y)
    have h2 := mul_le_mul_of_nonneg_right hg (norm_nonneg (x - y))
    rw [inner_sub_right] at h1
    have h3 := norm_nonneg (x - y)
    simp only [linPiece]
    linarith

lemma radPiece_lipschitz (g : Euc D) (c₀ : ℝ) {p : Euc D} {q : ℝ} (hpq : ‖p‖ ^ 2 + q ^ 2 ≤ 4) :
    LipschitzWith (5 / 2) (radPiece g c₀ p q) :=
  LipschitzWith.of_le_add_mul _ fun x y => by
    rw [coe_five_halves, dist_eq_norm]
    have hk : 0 ≤ 2 - (‖p‖ ^ 2 + q ^ 2) / 2 := by linarith
    have h1 := real_inner_le_norm p (x - y)
    rw [inner_sub_right] at h1
    have h2 := mul_le_mul_of_nonneg_left (norm_sub_norm_le x y) hk
    have h3 : ‖p‖ + (2 - (‖p‖ ^ 2 + q ^ 2) / 2) ≤ 5 / 2 := by
      nlinarith [sq_nonneg (‖p‖ - 1), sq_nonneg q]
    have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (x - y))
    simp only [radPiece, inner_add_right]
    linarith

variable {f : Euc D → ℝ} {g : Euc D} {c₀ : ℝ}

lemma linPiece_le_ext (hg : ‖g‖ ≤ 1) (hmin : ∀ z ∈ closedBall (0 : Euc D) 1, c₀ + inner ℝ g z ≤ f z)
    (x : Euc D) : linPiece g c₀ x ≤ ext f x := by
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · rw [ext_of_norm_le f hx]
    exact hmin x (mem_closedBall_zero_iff.2 hx)
  · rw [ext_of_one_le f hx.le]
    have h1 := hmin _ (inv_norm_smul_mem hx.le)
    rw [real_inner_smul_right] at h1
    have hu : inner ℝ g x ≤ ‖x‖ := by
      have h := real_inner_le_norm g x
      have h' := mul_le_mul_of_nonneg_right hg (norm_nonneg x)
      linarith
    have h2 : inner ℝ g x * (1 - ‖x‖⁻¹) ≤ ‖x‖ * (1 - ‖x‖⁻¹) :=
      mul_le_mul_of_nonneg_right hu (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hx.le)
    have h3 : ‖x‖ * (1 - ‖x‖⁻¹) = ‖x‖ - 1 := by field_simp
    have h4 : 0 ≤ (‖x‖ - 1) ^ 2 / (2 * ‖x‖) := by positivity
    simp only [linPiece, betaR]
    linarith

lemma sqrt_one_sub_sq (hg : ‖g‖ ≤ 1) : √(1 - ‖g‖ ^ 2) ^ 2 = 1 - ‖g‖ ^ 2 :=
  Real.sq_sqrt (by nlinarith [norm_nonneg g])

/-- In the ball the radial members lie below the affine member. -/
lemma radPiece_le_linPiece (hg : ‖g‖ ≤ 1) {p : Euc D} {q : ℝ} (hpq : ‖p‖ ^ 2 + q ^ 2 ≤ 4) {x : Euc D}
    (hx : ‖x‖ ≤ 1) : radPiece g c₀ p q x ≤ linPiece g c₀ x := by
  have hσ := sqrt_one_sub_sq hg
  simp only [radPiece, linPiece, inner_add_right]
  generalize √(1 - ‖g‖ ^ 2) = σ at hσ ⊢
  have hk : 0 ≤ 2 - (‖p‖ ^ 2 + q ^ 2) / 2 := by linarith
  have hpg : ‖p - g‖ ^ 2 = ‖p‖ ^ 2 - 2 * inner ℝ p g + ‖g‖ ^ 2 := norm_sub_sq_real p g
  have hA0 : 0 ≤ 1 + (‖p‖ ^ 2 + q ^ 2) / 2 - inner ℝ p g - q * σ := by
    nlinarith [sq_nonneg (q - σ), sq_nonneg ‖p - g‖]
  have hsq : ‖p - g‖ ^ 2 ≤ (1 + (‖p‖ ^ 2 + q ^ 2) / 2 - inner ℝ p g - q * σ) ^ 2 := by
    nlinarith [sq_nonneg (q - σ), sq_nonneg ((1 + (‖p‖ ^ 2 + q ^ 2) / 2 - inner ℝ p g - q * σ) - 1)]
  have hnA : ‖p - g‖ ≤ 1 + (‖p‖ ^ 2 + q ^ 2) / 2 - inner ℝ p g - q * σ := by
    nlinarith [norm_nonneg (p - g)]
  have h1 := real_inner_le_norm (p - g) x
  rw [inner_sub_left] at h1
  have h2 := mul_le_mul_of_nonneg_left hx (norm_nonneg (p - g))
  have h3 := mul_le_mul_of_nonneg_left hx hk
  linarith

/-- Off the origin, a radial member lies below `c₀ + ⟪g, x⟫/‖x‖ + betaR ‖x‖` (completing the square). -/
lemma radPiece_le_out (hg : ‖g‖ ≤ 1) {p : Euc D} {q : ℝ} {x : Euc D} (hx : 0 < ‖x‖) :
    radPiece g c₀ p q x ≤ c₀ + ‖x‖⁻¹ * inner ℝ g x + betaR ‖x‖ := by
  have hσ := sqrt_one_sub_sq hg
  simp only [radPiece, betaR]
  generalize √(1 - ‖g‖ ^ 2) = σ at hσ ⊢
  have e1 : ‖x + g - ‖x‖ • p‖ ^ 2 =
      ‖x‖ ^ 2 + 2 * inner ℝ x g + ‖g‖ ^ 2 - 2 * (‖x‖ * inner ℝ (x + g) p) + ‖x‖ ^ 2 * ‖p‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (norm_nonneg x),
      mul_pow]
  have hK : 0 ≤ ‖x + g - ‖x‖ • p‖ ^ 2 + (σ - ‖x‖ * q) ^ 2 := by positivity
  rw [e1, real_inner_comm p (x + g), real_inner_comm g x, show ‖g‖ ^ 2 = 1 - σ ^ 2 by linarith] at hK
  have key : c₀ + ‖x‖⁻¹ * inner ℝ g x + (2 * (‖x‖ - 1) + (‖x‖ - 1) ^ 2 / (2 * ‖x‖)) -
      (c₀ + inner ℝ p (x + g) + q * σ + (2 - (‖p‖ ^ 2 + q ^ 2) / 2) * ‖x‖ - 3) =
      (‖x‖ ^ 2 + 2 * inner ℝ g x + (1 - σ ^ 2) - 2 * (‖x‖ * inner ℝ p (x + g)) + ‖x‖ ^ 2 * ‖p‖ ^ 2 +
        (σ - ‖x‖ * q) ^ 2) / (2 * ‖x‖) := by
    field_simp
    ring
  rw [← sub_nonneg, key]
  exact div_nonneg hK (by positivity)

lemma radPiece_le_ext (hg : ‖g‖ ≤ 1) (hmin : ∀ z ∈ closedBall (0 : Euc D) 1, c₀ + inner ℝ g z ≤ f z)
    {p : Euc D} {q : ℝ} (hpq : ‖p‖ ^ 2 + q ^ 2 ≤ 4) (x : Euc D) : radPiece g c₀ p q x ≤ ext f x := by
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · exact (radPiece_le_linPiece hg hpq hx).trans (linPiece_le_ext hg hmin x)
  · rw [ext_of_one_le f hx.le]
    have h1 := hmin _ (inv_norm_smul_mem hx.le)
    rw [real_inner_smul_right] at h1
    have h2 := radPiece_le_out (c₀ := c₀) (p := p) (q := q) hg (by linarith : 0 < ‖x‖)
    linarith

/-- The radial member touching `ext f` at a point off the ball is in the family. -/
lemma touch_mem {x : Euc D} (hg : ‖g‖ ≤ 1) (hx : 1 ≤ ‖x‖) :
    ‖‖x‖⁻¹ • (x + g)‖ ^ 2 + (‖x‖⁻¹ * √(1 - ‖g‖ ^ 2)) ^ 2 ≤ 4 := by
  have hσ := sqrt_one_sub_sq hg
  generalize √(1 - ‖g‖ ^ 2) = σ at hσ ⊢
  have hx0 : 0 < ‖x‖ := by linarith
  have hu : inner ℝ x g ≤ ‖x‖ := by
    have h := real_inner_le_norm x g
    have h' := mul_le_mul_of_nonneg_left hg (norm_nonneg x)
    linarith
  rw [norm_smul, norm_inv, norm_norm, mul_pow, mul_pow, ← mul_add, norm_add_sq_real, inv_pow,
    inv_mul_le_iff₀ (by positivity)]
  nlinarith

/-- The touching radial member: its value at `x` is `c₀ + ⟪g, x⟫/‖x‖ + betaR ‖x‖`. -/
lemma radPiece_touch {x : Euc D} (hg : ‖g‖ ≤ 1) (hx : 0 < ‖x‖) :
    radPiece g c₀ (‖x‖⁻¹ • (x + g)) (‖x‖⁻¹ * √(1 - ‖g‖ ^ 2)) x = c₀ + ‖x‖⁻¹ * inner ℝ g x + betaR ‖x‖ := by
  have hσ := sqrt_one_sub_sq hg
  simp only [radPiece, betaR]
  generalize √(1 - ‖g‖ ^ 2) = σ at hσ ⊢
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm, mul_pow,
    norm_add_sq_real, real_inner_comm g x, show ‖g‖ ^ 2 = 1 - σ ^ 2 by linarith]
  field_simp
  ring

end Pieces

/-! ### The radial extension -/

/-- `ext f` is convex and `5/2`-Lipschitz on the whole space. -/
theorem ext_convex_lipschitz {f : Euc D → ℝ} (hf : f ∈ LossB D) :
    ConvexOn ℝ Set.univ (ext f) ∧ LipschitzWith (5 / 2) (ext f) := by
  let 𝓜 : Set (Euc D → ℝ) := {m | ∃ g : Euc D, ∃ c₀ : ℝ, ‖g‖ ≤ 1 ∧
    (∀ z ∈ closedBall (0 : Euc D) 1, c₀ + inner ℝ g z ≤ f z) ∧
    (m = linPiece g c₀ ∨ ∃ p q, ‖p‖ ^ 2 + q ^ 2 ≤ 4 ∧ m = radPiece g c₀ p q)}
  refine convexOn_lipschitz_of_envelope 𝓜 ?_ ?_ ?_ ?_
  · rintro m ⟨g, c₀, -, -, rfl | ⟨p, q, hpq, rfl⟩⟩
    · exact linPiece_convexOn g c₀
    · exact radPiece_convexOn g c₀ hpq
  · rintro m ⟨g, c₀, hg, -, rfl | ⟨p, q, hpq, rfl⟩⟩
    · exact linPiece_lipschitz hg c₀
    · exact radPiece_lipschitz g c₀ hpq
  · rintro m ⟨g, c₀, hg, hmin, rfl | ⟨p, q, hpq, rfl⟩⟩ x
    · exact linPiece_le_ext hg hmin x
    · exact radPiece_le_ext hg hmin hpq x
  · intro x ε hε
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · obtain ⟨g, c₀, hg, hmin, hlt⟩ := exists_minorant hf (mem_closedBall_zero_iff.2 hx) hε
      refine ⟨linPiece g c₀, ⟨g, c₀, hg, hmin, Or.inl rfl⟩, ?_⟩
      rw [ext_of_norm_le f hx]
      exact hlt
    · obtain ⟨g, c₀, hg, hmin, hlt⟩ := exists_minorant hf (inv_norm_smul_mem hx.le) hε
      refine ⟨radPiece g c₀ (‖x‖⁻¹ • (x + g)) (‖x‖⁻¹ * √(1 - ‖g‖ ^ 2)),
        ⟨g, c₀, hg, hmin, Or.inr ⟨_, _, touch_mem hg hx.le, rfl⟩⟩, ?_⟩
      rw [radPiece_touch hg (by linarith), ext_of_one_le f hx.le]
      rw [real_inner_smul_right] at hlt
      linarith

/-- Lemma 2.2 of the paper at `ρ = L = 1`, items (i) to (iv): the interface `RadialExtFacts`. -/
theorem radialExtFacts : RadialExtFacts := by
  intro D f hf
  obtain ⟨hconv, hlip⟩ := ext_convex_lipschitz hf
  refine ⟨fun x hx => ext_of_norm_le f (mem_closedBall_zero_iff.1 hx), hconv, hlip, fun x hx => ?_⟩
  have h : 0 ≤ (‖x‖ - 1) ^ 2 / (2 * ‖x‖) := by positivity
  simp only [ext, max_eq_right hx, betaR]
  linarith

end BcoDim.Oct30
