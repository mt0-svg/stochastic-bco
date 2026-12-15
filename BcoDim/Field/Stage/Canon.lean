/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Field.Stage.Law

@[expose] public section

/-!
# The canonical form of a step of the field stage

A step of the field stage reads `4 B₀` rounds; the coin of block `i` decides which two of its rounds carry the stage
pair. Since the parameters of the rounds are independent of one law, the coins can be taken out of the law: write
the parameters of block `i` in the order stage `+`, stage `-`, calibration, calibration,
`β i r = θ (4 i + σ (c i) r)` with `σ true = id` and `σ false r = r + 2 mod 4` (`blocks`). For every coin vector `c`
the blocks are independent, each of law `P^{⊗4}` (`map_blocks`, from `map_reindex_infinitePi`).

* `CInF`, `cinLawF`: the canonical input of a step, the directions `V` (the probes `W_i = V i.castSucc` and the padding
  direction `Ξ = V (last B₀)`), the calibration directions `W'` and the blocks, under independent standard Gaussians
  and `P^{⊗4}` a block.
* `cDiff`, `cCal`, `cPad`, `cXF`, `cstepF`: the read difference of the stage pair
  `ev (β i 0) (z + s W_i) - ev (β i 1) (z - s W_i)`, that of the calibration pair
  `ev (β i 2) (z + s W'_i) - ev (β i 3) (z + s W'_i)` (`z = c + x`), the padding, the new point and the new state.
* `stepF_eq_cstepF`: the step of the machine is the canonical step at the blocks of its coins.
* `lintegral_inLawF_stepF`, `lintegral_pathF_eq`, `olawF_stageF_apply_canon`, `lintegral_olawF_stageStepF`: the
  laws of a step, of a path and of the output of the field stage, read on the canonical inputs.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Stage.N3

open BcoDim BcoDim.Lib.Bandit.Machine BcoDim.Stage

/-! ### Reindexed independent parameters -/

section Reindex

variable {Θ : Type} [MeasurableSpace Θ]

/-- A sequence of independent parameters of law `P`, read at the distinct places `e a`, gives independent parameters
of law `P`. -/
theorem map_reindex_infinitePi {α : Type} [Fintype α] (P : Measure Θ) [IsProbabilityMeasure P] {e : α → ℕ}
    (he : Function.Injective e) :
    (Measure.infinitePi fun _ : ℕ => P).map (fun θ a => θ (e a)) = Measure.pi fun _ : α => P := by
  classical
  have hm : Measurable fun θ : ℕ → Θ => fun a => θ (e a) := measurable_pi_iff.2 fun a => measurable_pi_apply (e a)
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  set t : ℕ → Set Θ := fun j => if h : ∃ a, e a = j then s h.choose else Set.univ with ht_def
  have ht : ∀ a, t (e a) = s a := fun a => by
    have h : ∃ a', e a' = e a := ⟨a, rfl⟩
    simp only [ht_def, h, dite_true]
    rw [he h.choose_spec]
  have htm : ∀ j ∈ (Finset.univ.image e : Finset ℕ), MeasurableSet (t j) := by
    intro j hj
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hj
    rw [ht a]
    exact hs a
  have hpre : (fun θ : ℕ → Θ => fun a => θ (e a)) ⁻¹' Set.univ.pi s =
      Set.pi (↑(Finset.univ.image e : Finset ℕ)) t := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.coe_image, Finset.coe_univ,
      Set.image_univ, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, ht]
  rw [hpre, Measure.infinitePi_pi _ htm, Finset.prod_image (fun a _ b _ h => he h)]
  exact Finset.prod_congr rfl fun a _ => by rw [ht]

/-- The place of the parameter of role `r` in a block whose coin is `b`: `r` for `true`, `r + 2 mod 4` for `false`.
-/
def blkSig (b : Bool) (r : Fin 4) : ℕ := if b then r else (r + 2) % 4

theorem blkSig_lt (b : Bool) (r : Fin 4) : blkSig b r < 4 := by
  unfold blkSig; split <;> omega

theorem blkSig_inj (b : Bool) {r r' : Fin 4} (h : blkSig b r = blkSig b r') : r = r' := by
  unfold blkSig at h
  split at h
  · exact Fin.ext h
  · ext; omega

/-- The parameters of the rounds of a step, by blocks in the order stage `+`, stage `-`, calibration,
calibration. -/
def blocks {B : ℕ} (c : Fin B → Bool) (θ : ℕ → Θ) : Fin B → Fin 4 → Θ :=
  fun i r => θ (4 * i + blkSig (c i) r)

theorem measurable_blocks {B : ℕ} (c : Fin B → Bool) : Measurable (blocks (Θ := Θ) c) :=
  measurable_pi_iff.2 fun _ => measurable_pi_iff.2 fun _ => measurable_pi_apply _

/-- For every coin vector the blocks are independent, each of law `P^{⊗4}`. -/
theorem map_blocks (P : Measure Θ) [IsProbabilityMeasure P] {B : ℕ} (c : Fin B → Bool) :
    (Measure.infinitePi fun _ : ℕ => P).map (blocks c) =
      Measure.pi fun _ : Fin B => Measure.pi fun _ : Fin 4 => P := by
  have hinj : Function.Injective fun p : Fin B × Fin 4 => 4 * (p.1 : ℕ) + blkSig (c p.1) p.2 := by
    rintro ⟨i, r⟩ ⟨i', r'⟩ h
    have h1 := blkSig_lt (c i) r
    have h2 := blkSig_lt (c i') r'
    simp only at h
    have hi : (i : ℕ) = i' := by omega
    have hi' : i = i' := Fin.ext hi
    subst hi'
    have : blkSig (c i) r = blkSig (c i) r' := by omega
    rw [blkSig_inj (c i) this]
  have hm : Measurable fun θ : ℕ → Θ => fun p : Fin B × Fin 4 => θ (4 * (p.1 : ℕ) + blkSig (c p.1) p.2) :=
    measurable_pi_iff.2 fun p => measurable_pi_apply _
  have hcomp : blocks (Θ := Θ) c =
      (MeasurableEquiv.curry (Fin B) (Fin 4) Θ) ∘ fun θ p => θ (4 * (p.1 : ℕ) + blkSig (c p.1) p.2) := rfl
  rw [hcomp, ← Measure.map_map (MeasurableEquiv.curry (Fin B) (Fin 4) Θ).measurable hm,
    map_reindex_infinitePi P hinj, ← Measure.infinitePi_eq_pi,
    Measure.infinitePi_map_curry (fun (_ : Fin B) (_ : Fin 4) => P)]
  simp only [Measure.infinitePi_eq_pi]

end Reindex

/-! ### The canonical step -/

section Canon

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The canonical input of a step: the directions (the probes and the padding direction), the calibration directions
and the blocks of parameters. -/
abbrev CInF (E : Type) (B : ℕ) (Θ : Type) := ((Fin (B + 1) → E) × (Fin B → E)) × (Fin B → Fin 4 → Θ)

variable (E) in
/-- The law of the canonical input: independent standard Gaussian directions and independent blocks of law
`P^{⊗4}`. -/
noncomputable def cinLawF (O : ROracle E) (B : ℕ) : Measure (CInF E B O.Θ) :=
  ((Measure.pi fun _ : Fin (B + 1) => stdGaussian E).prod (Measure.pi fun _ : Fin B => stdGaussian E)).prod
    (Measure.pi fun _ : Fin B => Measure.pi fun _ : Fin 4 => O.P)

instance (O : ROracle E) (B : ℕ) : IsProbabilityMeasure (cinLawF E O B) := by unfold cinLawF; infer_instance

variable (P : Count.OctParams) (O : ROracle E)

/-- The read difference of the stage pair of block `i`: `ev (β i 0) (z + s W_i) - ev (β i 1) (z - s W_i)`. -/
noncomputable def cDiff (q : StState E) (ζ : CInF E P.B0 O.Θ) (i : Fin P.B0) : ℝ :=
  O.ev (ζ.2 i 0) (q.1 + q.2.1 + P.s • ζ.1.1 i.castSucc) - O.ev (ζ.2 i 1) (q.1 + q.2.1 - P.s • ζ.1.1 i.castSucc)

/-- The read difference of the calibration pair of block `i`: `ev (β i 2) (z + s W'_i) - ev (β i 3) (z + s W'_i)`. -/
noncomputable def cCal (q : StState E) (ζ : CInF E P.B0 O.Θ) (i : Fin P.B0) : ℝ :=
  O.ev (ζ.2 i 2) (q.1 + q.2.1 + P.s • ζ.1.2 i) - O.ev (ζ.2 i 3) (q.1 + q.2.1 + P.s • ζ.1.2 i)

/-- The padding `(2 - Σ_i C_i²/(2 B₀))₊`. -/
noncomputable def cPad (q : StState E) (ζ : CInF E P.B0 O.Θ) : ℝ :=
  max (2 - (∑ i, cCal P O q ζ i ^ 2) / (2 * P.B0)) 0

/-- The point after a canonical step:
`(1 - a') x - (h/2) B₀⁻¹ Σ_i (κ/2) D_i W_i + (η κ/4)(2 B₀ P)^{1/2} Ξ`. -/
noncomputable def cXF (q : StState E) (ζ : CInF E P.B0 O.Θ) : E :=
  (1 - (2 * P.TB)⁻¹) • q.2.1 -
      (P.h / 2) • ((P.B0 : ℝ)⁻¹ • ∑ i : Fin P.B0, (P.κ / 2 * cDiff P O q ζ i) • ζ.1.1 i.castSucc) +
    (P.η * P.κ / 4 * Real.sqrt (2 * P.B0 * cPad P O q ζ)) • ζ.1.1 (Fin.last P.B0)

/-- The canonical step: the new point, the second-half sum and the count. -/
noncomputable def cstepF (q : StState E) (ζ : CInF E P.B0 O.Θ) : StState E :=
  (q.1, cXF P O q ζ, q.2.2.1 + (if burnN P ≤ q.2.2.2 then cXF P O q ζ else 0), q.2.2.2 + 1)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_ev_comp {α : Type} [MeasurableSpace α] {f : α → O.Θ} {g : α → E} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun a => O.ev (f a) (g a) :=
  O.measurable_ev.comp (hf.prodMk hg)

theorem measurable_cDiff (i : Fin P.B0) :
    Measurable fun p : StState E × CInF E P.B0 O.Θ => cDiff P O p.1 p.2 i := by
  have hz : Measurable fun p : StState E × CInF E P.B0 O.Θ => p.1.1 + p.1.2.1 :=
    (measurable_fst.comp measurable_fst).add (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have hW : Measurable fun p : StState E × CInF E P.B0 O.Θ => p.2.1.1 i.castSucc :=
    (measurable_pi_apply _).comp (measurable_fst.comp (measurable_fst.comp measurable_snd))
  have hb : ∀ r : Fin 4, Measurable fun p : StState E × CInF E P.B0 O.Θ => p.2.2 i r := fun r =>
    (measurable_pi_apply r).comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
  exact (measurable_ev_comp O (hb 0) (hz.add (hW.const_smul _))).sub
    (measurable_ev_comp O (hb 1) (hz.sub (hW.const_smul _)))

theorem measurable_cCal (i : Fin P.B0) :
    Measurable fun p : StState E × CInF E P.B0 O.Θ => cCal P O p.1 p.2 i := by
  have hz : Measurable fun p : StState E × CInF E P.B0 O.Θ => p.1.1 + p.1.2.1 :=
    (measurable_fst.comp measurable_fst).add (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have hW : Measurable fun p : StState E × CInF E P.B0 O.Θ => p.2.1.2 i :=
    (measurable_pi_apply _).comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
  have hb : ∀ r : Fin 4, Measurable fun p : StState E × CInF E P.B0 O.Θ => p.2.2 i r := fun r =>
    (measurable_pi_apply r).comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
  exact (measurable_ev_comp O (hb 2) (hz.add (hW.const_smul _))).sub
    (measurable_ev_comp O (hb 3) (hz.add (hW.const_smul _)))

theorem measurable_cPad : Measurable fun p : StState E × CInF E P.B0 O.Θ => cPad P O p.1 p.2 := by
  unfold cPad
  exact (measurable_const.sub ((Finset.measurable_sum _ fun i _ =>
    (measurable_cCal P O i).pow_const 2).div_const _)).max measurable_const

theorem measurable_cXF : Measurable fun p : StState E × CInF E P.B0 O.Θ => cXF P O p.1 p.2 := by
  have hx : Measurable fun p : StState E × CInF E P.B0 O.Θ => p.1.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hV : ∀ j : Fin (P.B0 + 1), Measurable fun p : StState E × CInF E P.B0 O.Θ => p.2.1.1 j := fun j =>
    (measurable_pi_apply j).comp (measurable_fst.comp (measurable_fst.comp measurable_snd))
  unfold cXF
  refine ((hx.const_smul _).sub (Measurable.const_smul (Measurable.const_smul
    (Finset.measurable_sum _ fun i _ => (measurable_const.mul (measurable_cDiff P O i)).smul (hV _)) _) _)).add ?_
  exact (measurable_const.mul ((measurable_const.mul (measurable_cPad P O)).sqrt)).smul (hV _)

theorem measurable_cstepF : Measurable fun p : StState E × CInF E P.B0 O.Θ => cstepF P O p.1 p.2 := by
  unfold cstepF
  have hk : Measurable fun p : StState E × CInF E P.B0 O.Θ => p.1.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hS : Measurable fun p : StState E × CInF E P.B0 O.Θ => p.1.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hset : MeasurableSet {p : StState E × CInF E P.B0 O.Θ | burnN P ≤ p.1.2.2.2} :=
    hk (MeasurableSet.of_discrete (s := {k : ℕ | burnN P ≤ k}))
  exact (measurable_fst.comp measurable_fst).prodMk ((measurable_cXF P O).prodMk
    ((hS.add (Measurable.ite hset (measurable_cXF P O) measurable_const)).prodMk (hk.add_const 1)))

/-! ### The step of the machine in canonical form -/

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem fhist_apply (q : StState E) (c : Fin P.B0 → Bool) (V : Fin (P.B0 + 1) → E) (W' : Fin P.B0 → E)
    (θ : ℕ → O.Θ) (i : Fin P.B0) {r : ℕ} (hr : r < 4) :
    fixedHistF O (stepPtF P) (4 * P.B0) (q, ((c, V), W')) θ (4 * i + r) =
      O.ev (θ (4 * i + r)) (q.1 + q.2.1 + (playSgn (c i) r * P.s) • V i.castSucc +
        (calSgn (c i) r * P.s) • W' i) := by
  have hlt : 4 * (i : ℕ) + r < 4 * P.B0 := by omega
  have hd : (4 * (i : ℕ) + r) / 4 = i := by omega
  have hm : (4 * (i : ℕ) + r) % 4 = r := by omega
  have hV : dirOf V (i : ℕ) = V i.castSucc := by
    have : (i : ℕ) < P.B0 + 1 := by omega
    simp only [dirOf, this, ↓reduceDIte]
    rfl
  have hW : dirOf W' (i : ℕ) = W' i := by
    simp only [dirOf, i.2, ↓reduceDIte]
  simp only [fixedHistF, hlt, ↓reduceIte, stepPtF, hd, hm, coinOf_fin, hV, hW]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The read difference of the stage pair of the machine is the canonical one at the blocks of the coins. -/
theorem pairD_stage_fhist (q : StState E) (c : Fin P.B0 → Bool) (V : Fin (P.B0 + 1) → E) (W' : Fin P.B0 → E)
    (θ : ℕ → O.Θ) (i : Fin P.B0) :
    pairD (c i) i (fixedHistF O (stepPtF P) (4 * P.B0) (q, ((c, V), W')) θ) =
      cDiff P O q ((V, W'), blocks c θ) i := by
  unfold cDiff blocks
  rcases hci : c i with _ | _
  · simp only [pairD]
    rw [fhist_apply P O q c V W' θ i (by norm_num : 2 < 4), fhist_apply P O q c V W' θ i (by norm_num : 3 < 4),
      hci]
    simp only [playSgn, calSgn, one_mul, neg_one_mul, neg_smul, zero_mul, zero_smul, add_zero, ← sub_eq_add_neg,
      blkSig, Bool.false_eq_true, ↓reduceIte]
    norm_num
  · simp only [pairD]
    rw [show 4 * (i : ℕ) = 4 * i + 0 from rfl, fhist_apply P O q c V W' θ i (by norm_num : 0 < 4),
      fhist_apply P O q c V W' θ i (by norm_num : 1 < 4), hci]
    simp only [playSgn, calSgn, one_mul, neg_one_mul, neg_smul, zero_mul, zero_smul, add_zero, ← sub_eq_add_neg,
      blkSig, ↓reduceIte]
    norm_num

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The read difference of the calibration pair of the machine is the canonical one at the blocks of the coins. -/
theorem pairD_cal_fhist (q : StState E) (c : Fin P.B0 → Bool) (V : Fin (P.B0 + 1) → E) (W' : Fin P.B0 → E)
    (θ : ℕ → O.Θ) (i : Fin P.B0) :
    pairD (!c i) i (fixedHistF O (stepPtF P) (4 * P.B0) (q, ((c, V), W')) θ) =
      cCal P O q ((V, W'), blocks c θ) i := by
  unfold cCal blocks
  rcases hci : c i with _ | _
  · simp only [Bool.not_false, pairD]
    rw [show 4 * (i : ℕ) = 4 * i + 0 from rfl, fhist_apply P O q c V W' θ i (by norm_num : 0 < 4),
      fhist_apply P O q c V W' θ i (by norm_num : 1 < 4), hci]
    simp only [playSgn, calSgn, one_mul, zero_mul, zero_smul, add_zero, blkSig, Bool.false_eq_true, ↓reduceIte]
    norm_num
  · simp only [Bool.not_true, pairD]
    rw [fhist_apply P O q c V W' θ i (by norm_num : 2 < 4), fhist_apply P O q c V W' θ i (by norm_num : 3 < 4),
      hci]
    simp only [playSgn, calSgn, one_mul, zero_mul, zero_smul, add_zero, blkSig, ↓reduceIte]
    norm_num

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The step of the machine is the canonical step at the blocks of its coins. -/
theorem stepF_eq_cstepF (q : StState E) (c : Fin P.B0 → Bool) (V : Fin (P.B0 + 1) → E) (W' : Fin P.B0 → E)
    (θ : ℕ → O.Θ) : stepF P O q (((c, V), W'), θ) = cstepF P O q ((V, W'), blocks c θ) := by
  have hpad : padP P.B0 c (fixedHistF O (stepPtF P) (4 * P.B0) (q, ((c, V), W')) θ) =
      cPad P O q ((V, W'), blocks c θ) := by
    unfold padP sqSum cPad
    simp_rw [pairD_cal_fhist P O q c V W' θ]
  have hgrad : batchGradN P c V (fixedHistF O (stepPtF P) (4 * P.B0) (q, ((c, V), W')) θ) =
      (P.B0 : ℝ)⁻¹ • ∑ i : Fin P.B0, (P.κ / 2 * cDiff P O q ((V, W'), blocks c θ) i) • V i.castSucc := by
    unfold batchGradN
    simp_rw [pairD_stage_fhist P O q c V W' θ]
  have hX : stepXN P (q, (c, V)) (fixedHistF O (stepPtF P) (4 * P.B0) (q, ((c, V), W')) θ) =
      cXF P O q ((V, W'), blocks c θ) := by
    unfold stepXN cXF
    rw [hgrad, hpad]
  show stepNextN P (q, (c, V)) (fixedHistF O (stepPtF P) (4 * P.B0) (q, ((c, V), W')) θ) = _
  unfold stepNextN cstepF
  rw [hX]

/-! ### Laws in canonical form -/

/-- One step against `O` integrated over its input: the canonical step integrated over the canonical input. -/
theorem lintegral_inLawF_stepF (q : StState E) {G : StState E → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ξ, G (stepF P O q ξ) ∂inLawF E O P.B0 = ∫⁻ ζ, G (cstepF P O q ζ) ∂cinLawF E O P.B0 := by
  have hcs := measurable_cstepF P O
  set μV := Measure.pi fun _ : Fin (P.B0 + 1) => stdGaussian E
  set μW := Measure.pi fun _ : Fin P.B0 => stdGaussian E
  set μβ := Measure.pi fun _ : Fin P.B0 => Measure.pi fun _ : Fin 4 => O.P
  have hK : Measurable fun p : ((Fin (P.B0 + 1) → E) × (Fin P.B0 → E)) × (Fin P.B0 → Fin 4 → O.Θ) =>
      G (cstepF P O q p) := hG.comp (hcs.comp (measurable_const.prodMk measurable_id))
  have hKin : Measurable fun vw : (Fin (P.B0 + 1) → E) × (Fin P.B0 → E) => ∫⁻ β, G (cstepF P O q (vw, β)) ∂μβ :=
    hK.lintegral_prod_right'
  -- the parameters to the blocks, for each seed
  have h1 : ∀ s : SeedF E P.B0, ∫⁻ θ, G (stepF P O q (s, θ)) ∂O.seqLaw =
      ∫⁻ β, G (cstepF P O q ((s.1.2, s.2), β)) ∂μβ := by
    rintro ⟨⟨c, V⟩, W'⟩
    simp_rw [stepF_eq_cstepF]
    have hb : Measurable fun β : Fin P.B0 → Fin 4 → O.Θ => G (cstepF P O q ((V, W'), β)) :=
      hK.comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_map hb (measurable_blocks c), ROracle.seqLaw, map_blocks O.P c]
  have hS : Measurable fun s : SeedF E P.B0 => ∫⁻ β, G (cstepF P O q ((s.1.2, s.2), β)) ∂μβ :=
    hKin.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hstep : Measurable fun p : InF E P.B0 O.Θ => G (stepF P O q p) :=
    hG.comp ((measurable_stepF P O).comp (measurable_const.prodMk measurable_id))
  unfold inLawF cinLawF seedLawF seedLaw
  rw [lintegral_prod _ hstep.aemeasurable, lintegral_congr h1,
    lintegral_prod _ hS.aemeasurable]
  have hCV : Measurable fun cv : (Fin P.B0 → Bool) × (Fin (P.B0 + 1) → E) =>
      ∫⁻ W', ∫⁻ β, G (cstepF P O q ((cv.2, W'), β)) ∂μβ ∂μW :=
    (hKin.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).lintegral_prod_right'
  rw [lintegral_prod _ hCV.aemeasurable]
  dsimp only
  rw [lintegral_const, measure_univ, mul_one,
    lintegral_prod _ hK.aemeasurable, lintegral_prod _ hKin.aemeasurable]

/-- The path of the field stage under independent inputs has the law of the path of the canonical step under
independent canonical inputs. -/
theorem lintegral_pathF_eq : ∀ (m : ℕ) (q : StState E) {G : StState E → ℝ≥0∞}, Measurable G →
    ∫⁻ ω, G (pathF P O m q ω) ∂(Measure.pi fun _ : Fin m => inLawF E O P.B0) =
      ∫⁻ ω, G (pathMap (cstepF P O) m q ω) ∂(Measure.pi fun _ : Fin m => cinLawF E O P.B0)
  | 0, q, G, _ => by simp only [pathF, pathMap, lintegral_const, measure_univ, mul_one]
  | m + 1, q, G, hG => by
    unfold pathF
    rw [lintegral_pathMap_succ _ _ (measurable_stepF P O) hG,
      lintegral_pathMap_succ _ _ (measurable_cstepF P O) hG]
    have hH : Measurable fun q' : StState E => ∫⁻ ζ, G (cstepF P O q' ζ) ∂cinLawF E O P.B0 :=
      (hG.comp (measurable_cstepF P O)).lintegral_prod_right'
    simp_rw [lintegral_inLawF_stepF P O _ hG]
    exact lintegral_pathF_eq m q hH

/-- The output law of the field stage on a measurable set, read on the canonical inputs. -/
theorem olawF_stageF_apply_canon (y : E) {A : Set E} (hA : MeasurableSet A) :
    (stageF P).olawF O y A = (Measure.pi fun _ : Fin (nstepsN P) => cinLawF E O P.B0)
      {ω | stageOutN P (pathMap (cstepF P O) (nstepsN P) (stageInit y) ω) ∈ A} := by
  have hm : Measurable fun ω : Fin (nstepsN P) → CInF E P.B0 O.Θ =>
      stageOutN P (pathMap (cstepF P O) (nstepsN P) (stageInit y) ω) :=
    (measurable_stageOutN P).comp ((measurable_pathMap _ (measurable_cstepF P O) _).comp
      (measurable_const.prodMk measurable_id))
  have hG : Measurable ((stageOutN P ⁻¹' A).indicator (1 : StState E → ℝ≥0∞)) :=
    measurable_one.indicator ((measurable_stageOutN P) hA)
  rw [← lintegral_indicator_one hA, lintegral_olawF_stageF P O (measurable_one.indicator hA) y]
  have e1 : ∀ ω : Fin (nstepsN P) → InF E P.B0 O.Θ,
      A.indicator (1 : E → ℝ≥0∞) (stageOutN P (pathF P O (nstepsN P) (stageInit y) ω)) =
        (stageOutN P ⁻¹' A).indicator 1 (pathF P O (nstepsN P) (stageInit y) ω) := fun _ => rfl
  simp_rw [e1]
  rw [lintegral_pathF_eq P O _ _ hG]
  change _ = (Measure.pi fun _ : Fin (nstepsN P) => cinLawF E O P.B0)
    ((fun ω => stageOutN P (pathMap (cstepF P O) (nstepsN P) (stageInit y) ω)) ⁻¹' A)
  rw [← lintegral_indicator_one (hm hA)]
  rfl

/-- The output law of one step of the field stage, integrated: the canonical step under the canonical input. -/
theorem lintegral_olawF_stageStepF (q : StState E) {G : StState E → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ q', G q' ∂((stageStepF P).olawF O q) = ∫⁻ ζ, G (cstepF P O q ζ) ∂cinLawF E O P.B0 := by
  have hm : Measurable fun ξ : InF E P.B0 O.Θ => G (stepF P O q ξ) :=
    hG.comp ((measurable_stepF P O).comp (measurable_const.prodMk measurable_id))
  unfold stageStepF
  rw [lintegral_olawF_fixedRead (seedLawF E P.B0) (4 * P.B0) (measurable_stepPtF P) (measurable_stepNextF P) q hG,
    ← lintegral_inLawF_stepF P O q hG, inLawF, lintegral_prod _ hm.aemeasurable]
  rfl

end Canon

end BcoDim.Stage.N3
