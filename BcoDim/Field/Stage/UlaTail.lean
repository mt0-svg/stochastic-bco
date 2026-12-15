/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Stage.Lift.Items
public import BcoDim.Stage.N3.Burnin
public import BcoDim.Stage.Gauss.Compare

/-!
# The Gaussian tail of the ULA chain of a stage (Lemma "Item 6" on `x̂`)

The ULA chain at the step `h/2` and the temperature `ν`, driven by standard Gaussian directions `Z`, is the stage's
chain `x̃` of the class (N3) at the coins and noise `ζ₀` (every coin `true`, every noise `0`, `zeta0`): there the
injected noise is `(η κ/4) (2 B₀ · 2)^{1/2} V_last = (2 (h/2) ν)^{1/2} V_last` (`nzN_zeta0`), since `ν = η κ²/4` and
`h = B₀ η`, so a step of `x̃` is a ULA step driven by the last direction (`tildeXN_zeta0`). At `ζ₀` the statistic of
the noise is `X = 1`, so `ζ₀` lies in the noise event (`noiseGoodN_zeta0`), and N3's item 6 at the confidence `δ'`
(`tailEvN_le'`) bounds the tail of `x̂ = ulaOutN` read through the last directions, whose law is that of `Z`
(`map_lastDir_std`).

* `ulaTail_le`: `P(thr6'(T, ρ) ≤ h_T(γ⁻¹ (x̂ - E x̂))) ≤ δ'` under `N(0, I)^{⊗ nsteps}`, for every nonempty `T` in the
  ball of radius `ρ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage

/-- Two chains whose steps agree on the inputs of a path run alike. -/
theorem pathMap_congr_inputs {Q Ξ Ξ' : Type} [MeasurableSpace Q] [MeasurableSpace Ξ] [MeasurableSpace Ξ']
    (S : Q → Ξ → Q) (S' : Q → Ξ' → Q) :
    ∀ (m : ℕ) (q : Q) (ω : Fin m → Ξ) (ω' : Fin m → Ξ'), (∀ k q, S q (ω k) = S' q (ω' k)) →
      pathMap S m q ω = pathMap S' m q ω'
  | 0, _, _, _, _ => rfl
  | m + 1, q, ω, ω', h => by
    show S (pathMap S m q (Fin.init ω)) (ω (Fin.last m)) = S' (pathMap S' m q (Fin.init ω')) (ω' (Fin.last m))
    rw [pathMap_congr_inputs S S' m q (Fin.init ω) (Fin.init ω') (fun k q => h k.castSucc q), h]

namespace N3

open BcoDim BcoDim.Count BcoDim.StageParams

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The coins and noise at which the stage's chain is the ULA chain: every coin `true`, every noise `0`. -/
def zeta0 (B : ℕ) : ZetaN B := (fun _ => true, 0)

/-- The last direction of every step. -/
def lastDir {m B : ℕ} (v : DirSp m (B + 1) E) : Fin m → E := fun k => unflat v k (Fin.last B)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_lastDir {m B : ℕ} : Measurable (lastDir (E := E) (m := m) (B := B)) :=
  measurable_pi_iff.2 fun k => (measurable_pi_apply (Fin.last B)).comp ((measurable_pi_apply k).comp measurable_unflat)

/-- The last directions of the steps have the law of independent standard Gaussians. -/
theorem map_lastDir_std (m B : ℕ) :
    (stdGaussian (DirSp m (B + 1) E)).map lastDir = Measure.pi fun _ : Fin m => stdGaussian E := by
  have hp : Measurable fun W : Fin m → Fin (B + 1) → E => fun k => W k (Fin.last B) :=
    measurable_pi_iff.2 fun k => (measurable_pi_apply (Fin.last B)).comp (measurable_pi_apply k)
  have e : (lastDir : DirSp m (B + 1) E → Fin m → E) =
      (fun W : Fin m → Fin (B + 1) → E => fun k => W k (Fin.last B)) ∘ unflat := rfl
  rw [e, ← Measure.map_map hp measurable_unflat, map_unflat_std,
    Measure.pi_map_pi (f := fun _ (W : Fin (B + 1) → E) => W (Fin.last B))
      (fun _ => (measurable_pi_apply (Fin.last B)).aemeasurable)]
  congr 1
  funext k
  exact (measurePreserving_eval (fun _ : Fin (B + 1) => stdGaussian E) (Fin.last B)).map_eq

variable (P : OctParams)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- At `ζ₀` the noise of a step is `(2 (h/2) ν)^{1/2}` times the last direction. -/
theorem nzN_zeta0 (hs : 0 < P.s) (hC0 : 0 < P.C0) (hn : (0 : ℝ) < P.n) (hG : 0 < P.G)
    (V : Fin (P.B0 + 1) → E) :
    nzN P (zeta0 P.B0) V = √(2 * (P.h / 2) * P.ν) • V (Fin.last P.B0) := by
  rw [nzN_eq]
  have hpair : ∀ i : Fin P.B0, pairD ((zeta0 P.B0).1 i) i (zeta0 P.B0).2 = 0 := fun i => by
    simp [zeta0, pairD]
  have hpad : padP P.B0 (zeta0 P.B0).1 (zeta0 P.B0).2 = 2 := by
    simp [zeta0, padP, sqSum, pairD]
  simp only [hpair, zero_smul, Finset.sum_const_zero, neg_zero, zero_add, hpad]
  congr 1
  have hκ : 0 < P.κ := by unfold OctParams.κ; positivity
  have hη : 0 < P.η := by unfold OctParams.η; positivity
  have e1 : 2 * (P.h / 2) * P.ν = (P.η * P.κ / 4) ^ 2 * (2 * P.B0 * 2) := by
    unfold OctParams.h OctParams.ν
    have hη' : P.η * P.κ ^ 2 = P.G / (P.C0 * P.n) := by
      unfold OctParams.η
      field_simp
    have : (P.η * P.κ / 4) ^ 2 * (2 * P.B0 * 2) = P.B0 * P.η * (P.η * P.κ ^ 2) / 4 := by ring
    rw [this, hη']
    field_simp
  rw [e1, Real.sqrt_mul (sq_nonneg (P.η * P.κ / 4)), Real.sqrt_sq (by positivity),
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * P.B0) 2]

omit [BorelSpace E] in
/-- At `ζ₀` a step of the stage's chain is a ULA step driven by the last direction. -/
theorem tildeXN_zeta0 (φ : E → ℝ) (hs : 0 < P.s) (hC0 : 0 < P.C0) (hn : (0 : ℝ) < P.n) (hG : 0 < P.G)
    (q : StState E) (V : Fin (P.B0 + 1) → E) :
    tildeXN P φ q (zeta0 P.B0, V) = ulaXN P φ q (V (Fin.last P.B0)) := by
  unfold tildeXN ulaXN
  rw [nzN_zeta0 P hs hC0 hn hG]

omit [BorelSpace E] in
/-- At `ζ₀` the output of the stage's chain is that of the ULA chain driven by the last directions. -/
theorem outN_zeta0 (φ : E → ℝ) (hs : 0 < P.s) (hC0 : 0 < P.C0) (hn : (0 : ℝ) < P.n) (hG : 0 < P.G) (y : E)
    (v : DirSp (nstepsN P) (P.B0 + 1) E) :
    outN P (tildeXN P φ) y (mkPathN P (fun _ => zeta0 P.B0) v) = ulaOutN P φ y (lastDir v) := by
  unfold outN ulaOutN
  congr 1
  refine pathMap_congr_inputs _ _ _ _ _ _ fun k q => ?_
  show cStep (burnN P) (tildeXN P φ) q (zeta0 P.B0, unflat v k) =
    cStep (burnN P) (ulaXN P φ) q (unflat v k (Fin.last P.B0))
  unfold cStep
  rw [tildeXN_zeta0 P φ hs hC0 hn hG]

/-- `ζ₀` lies in the noise event: its statistic is `X = 1` and its deviation `0`. -/
theorem noiseGoodN_zeta0 (hB : 0 < P.B0) : NoiseGoodN P (fun _ => zeta0 P.B0) := by
  have hX : statX P.B0 (zeta0 P.B0).1 (zeta0 P.B0).2 = 1 := by
    have hB' : (P.B0 : ℝ) ≠ 0 := (Nat.cast_pos.2 hB).ne'
    simp only [statX, padP, sqSum, zeta0, pairD]
    simp
    field_simp
    ring
  have hD : sqDev P.B0 (zeta0 P.B0) = 0 := by
    unfold sqDev
    rw [hX, Real.sqrt_one]
    norm_num
  refine ⟨?_, ?_⟩
  · show ∑ _k : Fin (nstepsN P), statX P.B0 (zeta0 P.B0).1 (zeta0 P.B0).2 ≤ _
    rw [hX, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    unfold nstepsN
    push_cast
    have : (0 : ℝ) ≤ burnN P := Nat.cast_nonneg _
    linarith
  · simp only [hD, Finset.sum_const_zero]
    have : (0 : ℝ) ≤ burnN P := Nat.cast_nonneg _
    positivity

/-- **The Gaussian tail of the ULA chain of a stage** (Lemma "Item 6" on `x̂`): under `N(0, I)^{⊗ nsteps}`, the support
function of `T` at `γ⁻¹ (x̂ - E x̂)` reaches `thr6'(T, ρ)` with probability at most `δ'`. -/
theorem ulaTail_le (S : StageParams) (hR : S.Regime') {φ : E → ℝ} {ψs : ℝ} {Kout : Set E}
    (hF : StageFrame S.toOctParams φ ψs Kout) (y : E) {T : Set E} (hT : T.Nonempty) {ρ : ℝ} (hρ : 0 < ρ)
    (hM : ∀ p ∈ T, ‖p‖ ≤ ρ) :
    (Measure.pi fun _ : Fin (nstepsN S.toOctParams) => stdGaussian E)
      {Z | thr6' S T ρ ≤ supportFn T (S.γ⁻¹ • ulaOutN S.toOctParams φ y Z - S.γ⁻¹ • ulaMeanN S.toOctParams φ y)}
      ≤ ENNReal.ofReal S.δ' := by
  set P := S.toOctParams with hP
  have hRc := hR.toRegimeCore
  have hs := hRc.pos_s
  have hG := hRc.pos_G
  have hC0 : 0 < P.C0 := lt_of_lt_of_le (by norm_num) hRc.C0_ge.2
  have hn : (0 : ℝ) < P.n := lt_of_lt_of_le one_pos (by exact_mod_cast hRc.pos_n)
  have hB : 0 < P.B0 := lt_of_lt_of_le (by norm_num) hRc.B0_ge
  have hS := stepHyp_of_regime P hRc hF
  have hmU := measurable_ulaOutN P φ hS y
  have hfm : ∀ v, fluctMapN P φ y (fun _ => zeta0 P.B0) v = P.γ⁻¹ • ulaOutN P φ y (lastDir v) := fun v => by
    unfold fluctMapN
    rw [outN_zeta0 P φ hs hC0 hn hG]
  have hmean : fluctMeanN P φ y (fun _ => zeta0 P.B0) = P.γ⁻¹ • ulaMeanN P φ y := by
    unfold fluctMeanN ulaMeanN
    simp_rw [hfm]
    rw [integral_smul, ← map_lastDir_std (nstepsN P) P.B0,
      integral_map measurable_lastDir.aemeasurable hmU.aestronglyMeasurable]
  have hA : MeasurableSet
      {Z : Fin (nstepsN P) → E | thr6' S T ρ ≤ supportFn T (S.γ⁻¹ • ulaOutN P φ y Z - S.γ⁻¹ • ulaMeanN P φ y)} :=
    measurableSet_le measurable_const ((continuous_supportFn hT hM).measurable.comp
      ((hmU.const_smul _).sub_const _))
  rw [← map_lastDir_std (nstepsN P) P.B0, Measure.map_apply measurable_lastDir hA]
  have hev := tailEvN_le' S hR hF y (fun _ => zeta0 P.B0) (noiseGoodN_zeta0 P hB) hT hρ hM
  have hset : lastDir ⁻¹' {Z : Fin (nstepsN P) → E |
      thr6' S T ρ ≤ supportFn T (S.γ⁻¹ • ulaOutN P φ y Z - S.γ⁻¹ • ulaMeanN P φ y)} =
      tailEvN' S φ y (fun _ => zeta0 P.B0) T ρ := by
    ext v
    show thr6' S T ρ ≤ supportFn T (S.γ⁻¹ • ulaOutN P φ y (lastDir v) - S.γ⁻¹ • ulaMeanN P φ y) ↔
      thr6' S T ρ ≤ supportFn T (fluctMapN P φ y (fun _ => zeta0 P.B0) v - fluctMeanN P φ y (fun _ => zeta0 P.B0))
    rw [hfm, hmean]
  rw [hset]
  exact hev

end N3

end BcoDim.Stage
