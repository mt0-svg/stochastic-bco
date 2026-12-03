/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Model.Top.Compose
public import BcoDim.Oct30.Model.Top.Level
public import BcoDim.Oct30.Model.Top.TopFrame
public import BcoDim.Oct30.Model.N3.PSimulate

@[expose] public section

/-!
# The run of the top octave

From the supplied centre `c`, link 1 from `retr c` gives the first frame `fr₁`, the
level machine reads `λ_t` from the first cloud, Lemma 4.8 of the paper gives
the second frame `fr` from `fr₁`, and the octave
runs at the parameter `θ = (fr₁, λ_t, fr)` from `(w₀, x₀) = (S₁(m⋆ - m₁), topX0 D θ c)` (`prep`). Each phase reads the
input of the chain and the outputs before it (`Machine.bind`, Model/N3/Bind.lean), so `runM` is one stage.

* `octSim M`: the octave machine `M` (parameter in its input) on the physical game, by the parametric simulation
  (`PMachine.simulate`, Model/PSimulate.lean) with `A_θ z = m₁ + A₁ z` (`topPt`), the read corrected by
  `β(max(1, |m₁ + A₁ z|))` (`corr`), `r = 1`, `σ = 0`, and the output sent to `m₁ + A₁ z`. Its output law is the image
  by `topPt θ` of that of `M` against `φ = topLoss f θ` under the completed laws `complSeq 1 0 N` (`octSim_olawN`), and
  its bill is at most that of `M` in the octave's currency `octBill φ f(x°)` (`octSim_ecostN_le`), since the
  physical excess at `m₁ + A₁ z` is at most `e(m₁ + A₁ z) - f(x°)`.
* `run_olawN_le`, `run_ecostN_le`: the failure and the bill of `runM`, phase by phase on good sets `T₁` (of the first
  frame), `T₂ fr₁` (of the level), `T₃ fr₁` (of the second frame) through `olawN_bind_le_of`, `ecostN_bind_le_of`
  (Model/Top/Compose.lean); off a good set the rest of the run is billed at most `2` per play.
-/

open MeasureTheory Real

namespace BcoDim.Oct30.TopOct

open BcoDim.Oct30.Anchor BcoDim.Oct30.Count BcoDim.Oct30.Level

variable {D : ℕ}

/-! ### The octave on the physical game -/

/-- The physical point `m₁ + A₁ z` of the frame point `z`. -/
def topPt (θ : TopParam D) (z : Euc D) : Euc D := θ.1.1 + θ.1.2.1 z

/-- The application `(A, x) ↦ A x` is measurable. -/
lemma measurable_clmApply : Measurable fun p : L D × Euc D => p.1 p.2 :=
  (continuous_fst.clm_apply continuous_snd).measurable

lemma measurable_topPt : Measurable fun p : TopParam D × Euc D => topPt p.1 p.2 :=
  measurable_fst.fst.fst.add (measurable_clmApply.comp (measurable_fst.fst.snd.fst.prodMk measurable_snd))

/-- The octave machine `M` on the physical game. -/
noncomputable def octSim (M : Machine (Euc D) (TopParam D × (Euc D × Euc D)) (Euc D)) :
    Machine (Euc D) (TopParam D × (Euc D × Euc D)) (Euc D) :=
  (PMachine.simulate (PMachine.ofInput M) (A := fun θ z => topPt θ z) measurable_topPt
    (h := fun θ z => corr (topPt θ z)) (measurable_corr.comp measurable_topPt)
    (r := fun _ => 1) (σ := fun _ => 0) measurable_const measurable_const
    (g := fun θ z => topPt θ z) measurable_topPt).toMachine

lemma octSim_bound (M : Machine (Euc D) (TopParam D × (Euc D × Euc D)) (Euc D)) : (octSim M).bound = M.bound :=
  rfl

variable {f : Euc D → ℝ}

lemma sim_loss_eq (θ : TopParam D) :
    (fun q => (1 : ℝ) * (physOracle f (topPt θ q) + corr (topPt θ q))) = topLoss f θ := by
  funext q
  rw [one_mul, ← ext_eq_add_corr]
  rfl

/-- The output law of the octave on the physical game. -/
theorem octSim_olawN (hf : f ∈ LossB D) (M : Machine (Euc D) (TopParam D × (Euc D × Euc D)) (Euc D))
    (N : NoiseSeq) (θ : TopParam D) (i : Euc D × Euc D) :
    (octSim M).olawN N (physOracle f) (θ, i) =
      (M.olawN (complSeq 1 0 N) (topLoss f θ) (θ, i)).map (topPt θ) := by
  unfold octSim
  rw [PMachine.olawN_simulate _ _ _ _ _ _ (LossB.measurable_physOracle hf) N θ i, PMachine.freeze_ofInput,
    Machine.olawN_comap]
  rw [sim_loss_eq]

/-- The bill of the octave on the physical game is at most that of the octave in its currency. -/
theorem octSim_ecostN_le (hf : f ∈ LossB D) {xo : Euc D} (hxo : f xo = minB f)
    (M : Machine (Euc D) (TopParam D × (Euc D × Euc D)) (Euc D)) (N : NoiseSeq) (θ : TopParam D)
    (i : Euc D × Euc D) :
    (octSim M).ecostN N (physOracle f) (physBill f) (θ, i) ≤
      M.ecostN (complSeq 1 0 N) (topLoss f θ) (octBill (topLoss f θ) (f xo)) (θ, i) := by
  unfold octSim
  rw [PMachine.ecostN_simulate _ _ _ _ _ _ (LossB.measurable_physOracle hf) (LossB.measurable_physBill hf) N θ i,
    PMachine.freeze_ofInput, Machine.ecostN_comap]
  rw [sim_loss_eq]
  refine Machine.ecostN_mono_bill (fun q => ?_) _
  unfold physBill octBill
  refine ENNReal.ofReal_le_ofReal ?_
  have := excess_le_ext (f := f) (topPt θ q)
  rw [hxo]
  exact this

/-! ### The run -/

/-- The input of the octave from the centre and the outputs of the phases: `θ = (fr₁, λ_t, fr)`,
`w₀ = S₁(m⋆ - m₁)`, `x₀ = topX0 D θ c`. -/
noncomputable def prep (q : ((Euc D × LinkFrame D) × ℝ) × LinkFrame D) : TopParam D × (Euc D × Euc D) :=
  ((q.1.1.2, q.1.2, q.2), (q.1.1.2.2.2 (q.2.1 - q.1.1.2.1), topX0 D (q.1.1.2, q.1.2, q.2) q.1.1.1))

lemma measurable_prep : Measurable (prep (D := D)) := by
  unfold prep topX0
  refine Measurable.prodMk (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd)) ?_
  refine Measurable.prodMk ?_ ?_
  · exact (measurable_clmApply (D := D)).comp
      (measurable_fst.fst.snd.snd.snd.prodMk (measurable_snd.fst.sub measurable_fst.fst.snd.fst))
  · exact ((measurable_clmApply (D := D)).comp (measurable_fst.fst.snd.snd.snd.prodMk
      ((continuous_retr.measurable.comp measurable_fst.fst.fst).sub measurable_fst.fst.snd.fst))).const_smul
        (1 - 1 / topKappa D : ℝ)

/-- The run of the top octave from the supplied centre: link 1 from `retr c`, the level, Lemma 4.8 of the paper,
the octave. -/
noncomputable def runM (L : Machine (Euc D) (Euc D) (LinkFrame D)) (Nr : ℕ) (h₁ : ℝ)
    (F2 : Machine (Euc D) (LinkFrame D) (LinkFrame D))
    (M : Machine (Euc D) (TopParam D × (Euc D × Euc D)) (Euc D)) : Stage D :=
  Machine.bind (L.comap retr continuous_retr.measurable)
    (Machine.bind (levelM D Nr h₁)
      (Machine.bind (F2.comap (fun q : (Euc D × LinkFrame D) × ℝ => q.1.2) measurable_fst.snd)
        ((octSim M).comap prep measurable_prep)))

variable {L : Machine (Euc D) (Euc D) (LinkFrame D)} {Nr : ℕ} {h₁ : ℝ}
  {F2 : Machine (Euc D) (LinkFrame D) (LinkFrame D)} {M : Machine (Euc D) (TopParam D × (Euc D × Euc D)) (Euc D)}

lemma runM_bound : (runM L Nr h₁ F2 M).bound = L.bound + (Nr + (F2.bound + M.bound)) := rfl

/-- **The failure of the run**, phase by phase on the good sets. -/
theorem run_olawN_le (hf : f ∈ LossB D) (c : Euc D) {A : Set (Euc D)} (hA : MeasurableSet A)
    {T₁ : Set (LinkFrame D)} {T₂ : LinkFrame D → Set ℝ} {T₃ : LinkFrame D → Set (LinkFrame D)}
    {pL pV pF q : ENNReal}
    (h1 : ∀ N ∈ noiseN3, L.olawN N (physOracle f) (retr c) T₁ᶜ ≤ pL)
    (h2 : ∀ N ∈ noiseN3, ∀ fr₁ ∈ T₁, (levelM D Nr h₁).olawN N (physOracle f) (c, fr₁) (T₂ fr₁)ᶜ ≤ pV)
    (h3 : ∀ N ∈ noiseN3, ∀ fr₁ ∈ T₁, F2.olawN N (physOracle f) fr₁ (T₃ fr₁)ᶜ ≤ pF)
    (h4 : ∀ N ∈ noiseN3, ∀ fr₁ ∈ T₁, ∀ l ∈ T₂ fr₁, ∀ fr ∈ T₃ fr₁,
      (octSim M).olawN N (physOracle f) (prep (((c, fr₁), l), fr)) A ≤ q)
    {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (runM L Nr h₁ F2 M).olawN N (physOracle f) c A ≤ pL + (pV + (pF + q)) := by
  have hℓ := LossB.measurable_physOracle hf
  unfold runM
  refine Machine.olawN_bind_le_of _ _ shiftClosed_noiseN3 hℓ c hA (T := T₁) hN ?_ ?_
  · rw [Machine.olawN_comap]
    exact h1 N hN
  · intro N' hN' fr₁ hfr₁
    refine Machine.olawN_bind_le_of _ _ shiftClosed_noiseN3 hℓ (c, fr₁) hA (T := T₂ fr₁) hN'
      (h2 N' hN' fr₁ hfr₁) ?_
    intro N'' hN'' l hl
    refine Machine.olawN_bind_le_of _ _ shiftClosed_noiseN3 hℓ ((c, fr₁), l) hA (T := T₃ fr₁) hN'' ?_ ?_
    · rw [Machine.olawN_comap]
      exact h3 N'' hN'' fr₁ hfr₁
    · intro N₃ hN₃ fr hfr
      rw [Machine.olawN_comap]
      exact h4 N₃ hN₃ fr₁ hfr₁ l hl fr hfr

/-- **The bill of the run**, phase by phase on the good sets; off a good set the rest of the run is billed at most
`2` per play. -/
theorem run_ecostN_le (hf : f ∈ LossB D) (c : Euc D)
    {T₁ : Set (LinkFrame D)} {T₂ : LinkFrame D → Set ℝ} {T₃ : LinkFrame D → Set (LinkFrame D)}
    {pL pV pF BL BV BF BO : ENNReal}
    (h1 : ∀ N ∈ noiseN3, L.olawN N (physOracle f) (retr c) T₁ᶜ ≤ pL)
    (h2 : ∀ N ∈ noiseN3, ∀ fr₁ ∈ T₁, (levelM D Nr h₁).olawN N (physOracle f) (c, fr₁) (T₂ fr₁)ᶜ ≤ pV)
    (h3 : ∀ N ∈ noiseN3, ∀ fr₁ ∈ T₁, F2.olawN N (physOracle f) fr₁ (T₃ fr₁)ᶜ ≤ pF)
    (b1 : ∀ N ∈ noiseN3, L.ecostN N (physOracle f) (physBill f) (retr c) ≤ BL)
    (b2 : ∀ N ∈ noiseN3, ∀ fr₁ ∈ T₁, (levelM D Nr h₁).ecostN N (physOracle f) (physBill f) (c, fr₁) ≤ BV)
    (b3 : ∀ N ∈ noiseN3, ∀ fr₁ ∈ T₁, F2.ecostN N (physOracle f) (physBill f) fr₁ ≤ BF)
    (b4 : ∀ N ∈ noiseN3, ∀ fr₁ ∈ T₁, ∀ l ∈ T₂ fr₁, ∀ fr ∈ T₃ fr₁,
      (octSim M).ecostN N (physOracle f) (physBill f) (prep (((c, fr₁), l), fr)) ≤ BO)
    {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (runM L Nr h₁ F2 M).ecostN N (physOracle f) (physBill f) c ≤
      BL + (((Nr + (F2.bound + M.bound) : ℕ) : ENNReal) * 2 * pL +
        (BV + (((F2.bound + M.bound : ℕ) : ENNReal) * 2 * pV + (BF + ((M.bound : ENNReal) * 2 * pF + BO))))) := by
  have hℓ := LossB.measurable_physOracle hf
  have hb := LossB.measurable_physBill hf
  have h2b : ∀ x, physBill f x ≤ 2 := LossB.physBill_le_two hf
  unfold runM
  refine (Machine.ecostN_bind_le_of _ _ shiftClosed_noiseN3 hℓ hb c (T := T₁) (p := pL)
    (Bb := ((Nr + (F2.bound + M.bound) : ℕ) : ENNReal) * 2)
    (Bg := BV + (((F2.bound + M.bound : ℕ) : ENNReal) * 2 * pV + (BF + ((M.bound : ENNReal) * 2 * pF + BO))))
    hN ?_ ?_ ?_).trans ?_
  · rw [Machine.olawN_comap]
    exact h1 N hN
  · intro N' hN' fr₁ hfr₁
    refine (Machine.ecostN_bind_le_of _ _ shiftClosed_noiseN3 hℓ hb (c, fr₁) (T := T₂ fr₁) (p := pV)
      (Bb := ((F2.bound + M.bound : ℕ) : ENNReal) * 2) (Bg := BF + ((M.bound : ENNReal) * 2 * pF + BO))
      hN' (h2 N' hN' fr₁ hfr₁) ?_ ?_).trans (add_le_add (b2 N' hN' fr₁ hfr₁) le_rfl)
    · intro N'' hN'' l hl
      refine (Machine.ecostN_bind_le_of _ _ shiftClosed_noiseN3 hℓ hb ((c, fr₁), l) (T := T₃ fr₁) (p := pF)
        (Bb := (M.bound : ENNReal) * 2) (Bg := BO) hN'' ?_ ?_ ?_).trans ?_
      · rw [Machine.olawN_comap]
        exact h3 N'' hN'' fr₁ hfr₁
      · intro N₃ hN₃ fr hfr
        rw [Machine.ecostN_comap]
        exact b4 N₃ hN₃ fr₁ hfr₁ l hl fr hfr
      · intro N₃ _ fr
        exact Machine.ecostN_le_bound_mul _ h2b _
      · rw [Machine.ecostN_comap]
        exact add_le_add (b3 N'' hN'' fr₁ hfr₁) le_rfl
    · intro N'' _ l
      exact Machine.ecostN_le_bound_mul _ h2b _
  · intro N' _ fr₁
    exact Machine.ecostN_le_bound_mul _ h2b _
  · rw [Machine.ecostN_comap]
    exact add_le_add (b1 N hN) le_rfl

end BcoDim.Oct30.TopOct
