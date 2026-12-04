/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.BatchUla.Fluct
public import BcoDim.Stage.Gauss.Compare

@[expose] public section

/-!
# Lemma D.4 of the paper: rotations of a pair of independent standard Gaussians

For `a² + c² = 1` the map `(w, w') ↦ (a w + c w', c w - a w')` preserves `N(0, I) ⊗ N(0, I)` on `E × E`
(`measurePreserving_rotPair`): the pair is the standard Gaussian of the `L²` product `PairSp E` (`map_ofPair_std`,
from `map_pi_std_eq`), on which the rotation is self-adjoint and preserves the norm, so the characteristic functions
agree. This is the Gaussian computation behind every identity of the smoothing used for item 5:
the smoothing at `s` is the smoothing at `s/√2` of the smoothing at `s/√2`, and the
noise of a step splits into a part along the smoothed direction and an independent part.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The pair space, the `L²` product of two copies of `E`. -/
abbrev PairSp (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Type := PiLp 2 (fun _ : Fin 2 => E)

/-- A vector of the pair space as a pair. -/
def ofPair (v : PairSp E) : E × E := (v 0, v 1)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_ofPair : Measurable (ofPair (E := E)) :=
  ((measurable_pi_apply 0).comp (WithLp.measurable_ofLp 2 _)).prodMk
    ((measurable_pi_apply 1).comp (WithLp.measurable_ofLp 2 _))

/-- `N(0, I) ⊗ N(0, I)` is the standard Gaussian of the pair space. -/
theorem map_ofPair_std :
    (stdGaussian (PairSp E)).map ofPair = (stdGaussian E).prod (stdGaussian E) := by
  have h1 := map_pi_std_eq (G := fun _ : Fin 2 => E)
  have h2 := (measurePreserving_finTwoArrow (stdGaussian E)).map_eq
  rw [← h1, Measure.map_map measurable_ofPair (WithLp.measurable_toLp 2 _), ← h2]
  rfl

/-- The rotation of the pair space. -/
noncomputable def rotSp (a c : ℝ) (v : PairSp E) : PairSp E :=
  WithLp.toLp 2 ![a • v 0 + c • v 1, c • v 0 - a • v 1]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem inner_rotSp (a c : ℝ) (v t : PairSp E) : ⟪rotSp a c v, t⟫ = ⟪v, rotSp a c t⟫ := by
  simp only [rotSp, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_rotSp {a c : ℝ} (h : a ^ 2 + c ^ 2 = 1) (v : PairSp E) : ‖rotSp a c v‖ = ‖v‖ := by
  have hsq : ‖rotSp a c v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [rotSp, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [real_inner_comm (v 1) (v 0)]
    linear_combination (⟪v 0, v 0⟫ + ⟪v 1, v 1⟫) * h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

theorem measurable_rotSp (a c : ℝ) : Measurable (rotSp (E := E) a c) := by
  unfold rotSp
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => ?_)
  fin_cases i
  · exact ((measurable_pi_apply 0).comp (WithLp.measurable_ofLp 2 _)).const_smul a |>.add
      (((measurable_pi_apply 1).comp (WithLp.measurable_ofLp 2 _)).const_smul c)
  · exact ((measurable_pi_apply 0).comp (WithLp.measurable_ofLp 2 _)).const_smul c |>.sub
      (((measurable_pi_apply 1).comp (WithLp.measurable_ofLp 2 _)).const_smul a)

/-- The rotation preserves the standard Gaussian of the pair space. -/
theorem map_rotSp_std {a c : ℝ} (h : a ^ 2 + c ^ 2 = 1) :
    (stdGaussian (PairSp E)).map (rotSp a c) = stdGaussian (PairSp E) := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_map_std (measurable_rotSp a c) (inner_rotSp a c), charFun_stdGaussian, charFun_stdGaussian,
    norm_rotSp h]

/-- The rotation of a pair, `(w, w') ↦ (a w + c w', c w - a w')`. -/
def rotPair (a c : ℝ) (p : E × E) : E × E := (a • p.1 + c • p.2, c • p.1 - a • p.2)

theorem measurable_rotPair (a c : ℝ) : Measurable (rotPair (E := E) a c) :=
  ((measurable_fst.const_smul a).add (measurable_snd.const_smul c)).prodMk
    ((measurable_fst.const_smul c).sub (measurable_snd.const_smul a))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rotPair_ofPair (a c : ℝ) (v : PairSp E) : rotPair a c (ofPair v) = ofPair (rotSp a c v) := by
  simp [rotPair, ofPair, rotSp]

/-- The rotation preserves `N(0, I) ⊗ N(0, I)`. -/
theorem measurePreserving_rotPair {a c : ℝ} (h : a ^ 2 + c ^ 2 = 1) :
    MeasurePreserving (rotPair (E := E) a c) ((stdGaussian E).prod (stdGaussian E))
      ((stdGaussian E).prod (stdGaussian E)) := by
  refine ⟨measurable_rotPair a c, ?_⟩
  rw [← map_ofPair_std, Measure.map_map (measurable_rotPair a c) measurable_ofPair]
  have e : rotPair a c ∘ ofPair = ofPair ∘ rotSp (E := E) a c := funext (rotPair_ofPair a c)
  rw [e, ← Measure.map_map measurable_ofPair (measurable_rotSp a c), map_rotSp_std h]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rotPair_rotPair {a c : ℝ} (h : a ^ 2 + c ^ 2 = 1) (p : E × E) : rotPair a c (rotPair a c p) = p := by
  simp only [rotPair]
  ext
  · simp only [smul_add, smul_sub, smul_smul]
    linear_combination (norm := module) h • p.1
  · simp only [smul_add, smul_sub, smul_smul]
    linear_combination (norm := module) h • p.2

/-- The rotation as a measurable involution. -/
def rotPairEquiv {a c : ℝ} (h : a ^ 2 + c ^ 2 = 1) : E × E ≃ᵐ E × E where
  toFun := rotPair a c
  invFun := rotPair a c
  left_inv := rotPair_rotPair h
  right_inv := rotPair_rotPair h
  measurable_toFun := measurable_rotPair a c
  measurable_invFun := measurable_rotPair a c

/-- Integrals over `N(0, I) ⊗ N(0, I)` are invariant under the rotation. -/
theorem integral_rotPair {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a c : ℝ} (h : a ^ 2 + c ^ 2 = 1)
    (g : E × E → F) :
    ∫ p, g (rotPair a c p) ∂((stdGaussian E).prod (stdGaussian E)) =
      ∫ p, g p ∂((stdGaussian E).prod (stdGaussian E)) :=
  (measurePreserving_rotPair h).integral_comp' (f := rotPairEquiv h) g

end BcoDim.Stage
