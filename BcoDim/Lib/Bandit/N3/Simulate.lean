/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.N3.Class
public import BcoDim.Lib.Bandit.Simulate
public import BcoDim.Lib.Bandit.N3.Run

@[expose] public section

/-!
# Simulation of a loss by another under a noise sequence

`simulate M hA hh r σ hg` (Simulate.lean) plays `A q` for the play `q` of `M` and feeds `M` the read `y` as
`r (y + h q) + σ ξ`, with `ξ` a fresh standard Gaussian of its own seed. Under the noise laws `N`, the read of round
`t` is `ℓ (A q) + ζ_t` with `ζ_t ~ N t`, so `M` observes `ℓ' q = r (ℓ (A q) + h q)` plus `r ζ_t + σ ξ_t`, of law
`complPM r σ (N t)`, independent of the past. The run of the simulation is therefore a run of `M` against `ℓ'` under
the completed laws `complSeq r σ N`, which stay in N3 when `N` is in N3 and `r² + σ² ≤ 1` (`complSeq_mem_noiseN3`):

* `simulate_valN`, `simulate_ecostN`, `simulate_olawN`: equalities with `M`
  against `ℓ'` under `complSeq r σ N`, for every `r` and `σ`;
* with `r² + σ² = 1` the completion of i.i.d. `N(0, 1)` noise is i.i.d. `N(0, 1)`, which gives
  back the theorems of Simulate.lean.
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib.Bandit

/-- One step of a simulation: the fresh Gaussian of the seed and the read noise of law `ν` make one observation of
law `complPM r σ ν`. -/
lemma lintegral_mixN_step {S : Type} [MeasurableSpace S] {V : S × (ℕ → ℝ) → ENNReal} (hV : Measurable V)
    {W : S → ENNReal} (hW : ∀ s', ∫⁻ ξ, V (s', ξ) ∂noise = W s') {Φ : ℝ → S} (hΦ : Measurable Φ)
    (r σ : ℝ) (ν : ProbabilityMeasure ℝ) :
    ∫⁻ ξ, ∫⁻ y, V (Φ (r * y + σ * ξ 0), tailSeq ξ) ∂(ν : Measure ℝ) ∂noise =
      ∫⁻ u, W (Φ u) ∂(complPM r σ ν : Measure ℝ) := by
  have hm2 : Measurable fun p : (ℕ → ℝ) × ℝ => V (Φ (r * p.2 + σ * p.1 0), tailSeq p.1) :=
    hV.comp ((hΦ.comp ((measurable_const.mul measurable_snd).add
      (measurable_const.mul ((measurable_pi_apply 0).comp measurable_fst)))).prodMk
        (measurable_tailSeq.comp measurable_fst))
  rw [lintegral_noise_cons hm2.lintegral_prod_right']
  simp only [consSeq_zero, tailSeq_consSeq]
  have hWm : Measurable W := by
    have : W = fun s' => ∫⁻ ξ, V (s', ξ) ∂noise := funext fun s' => (hW s').symm
    rw [this]
    exact hV.lintegral_prod_right'
  rw [lintegral_complPM r σ ν (H := fun u => W (Φ u)) (hWm.comp hΦ)]
  refine lintegral_congr fun x => ?_
  have hm3 : Measurable fun p : (ℕ → ℝ) × ℝ => V (Φ (r * p.2 + σ * x), p.1) :=
    hV.comp ((hΦ.comp ((measurable_const.mul measurable_snd).add measurable_const)).prodMk measurable_fst)
  rw [lintegral_lintegral_swap hm3.aemeasurable]
  exact lintegral_congr fun y => hW _

variable {X Y ι α β : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace ι] [MeasurableSpace α]
  [MeasurableSpace β]

namespace Machine

section Simulate

variable (M : Machine Y ι α) {A : Y → X} (hA : Measurable A) {h : Y → ℝ} (hh : Measurable h) (r σ : ℝ)
  {g : α → β} (hg : Measurable g) {ℓ : X → ℝ} {b : X → ENNReal}

/-- Integrated over the fresh Gaussians, the value of the simulation from `s` under `N` is that of `M` against `ℓ'`
with the bill `b ∘ A` under the completed laws. -/
theorem simulate_valN (hℓ : Measurable ℓ) (hb : Measurable b) {F : M.S → ENNReal} (hF : Measurable F) :
    ∀ k (N : NoiseSeq) (s : M.S),
      ∫⁻ ξ, (simulate M hA hh r σ hg).valN N ℓ b (fun p => F p.1) k (s, ξ) ∂noise =
        M.valN (complSeq r σ N) (fun q => r * (ℓ (A q) + h q)) (fun q => b (A q)) F k s := by
  have hℓ' : Measurable fun q => r * (ℓ (A q) + h q) := measurable_const.mul ((hℓ.comp hA).add hh)
  have hb' : Measurable fun q => b (A q) := hb.comp hA
  have hF' : Measurable fun p : M.S × (ℕ → ℝ) => F p.1 := hF.comp measurable_fst
  intro k
  induction k with
  | zero =>
    intro N s
    simp only [valN_zero]
    rw [lintegral_const, measure_univ, mul_one]
  | succ k ih =>
    intro N s
    by_cases hs : s ∈ M.halt
    · calc ∫⁻ ξ, (simulate M hA hh r σ hg).valN N ℓ b (fun p => F p.1) (k + 1) (s, ξ) ∂noise
          = ∫⁻ _ξ, F s ∂noise :=
            lintegral_congr fun ξ => valN_of_mem (M := simulate M hA hh r σ hg) (s := (s, ξ)) hs (k + 1)
        _ = F s := by rw [lintegral_const, measure_univ, mul_one]
        _ = _ := (valN_of_mem hs (k + 1)).symm
    · rw [valN_succ hℓ' hb' hF hs k]
      have hstep : ∀ ξ, (simulate M hA hh r σ hg).valN N ℓ b (fun p => F p.1) (k + 1) (s, ξ) =
          b (A (M.act s)) + ∫⁻ y, (simulate M hA hh r σ hg).valN (shiftN N) ℓ b (fun p => F p.1) k
            ((fun u => M.step s (r * (ℓ (A (M.act s)) + h (M.act s)) + u)) (r * y + σ * ξ 0), tailSeq ξ)
              ∂(N 0 : Measure ℝ) := by
        intro ξ
        rw [valN_succ (M := simulate M hA hh r σ hg) hℓ hb hF'
          (show (s, ξ) ∉ {p : M.S × (ℕ → ℝ) | p.1 ∈ M.halt} from hs) k]
        congr 1
        refine lintegral_congr fun y => ?_
        have harg : r * (ℓ (A (M.act s)) + y + h (M.act s)) + σ * ξ 0 =
            r * (ℓ (A (M.act s)) + h (M.act s)) + (r * y + σ * ξ 0) := by ring
        show (simulate M hA hh r σ hg).valN (shiftN N) ℓ b (fun p => F p.1) k
          (M.step s (r * (ℓ (A (M.act s)) + y + h (M.act s)) + σ * ξ 0), tailSeq ξ) = _
        rw [harg]
      rw [lintegral_congr hstep, lintegral_const_add_prob]
      congr 1
      exact lintegral_mixN_step (measurable_valN (M := simulate M hA hh r σ hg) hℓ hb hF' k) (ih (shiftN N) ·)
        (M.measurable_step.comp (measurable_const.prodMk (measurable_const.add measurable_id))) r σ (N 0)

/-- The expected bill of the simulation under `N` is that of `M` against `ℓ'` with the bill `b ∘ A` under the
completed laws. -/
theorem simulate_ecostN (hℓ : Measurable ℓ) (hb : Measurable b) (N : NoiseSeq) (i : ι) :
    (simulate M hA hh r σ hg).ecostN N ℓ b i =
      M.ecostN (complSeq r σ N) (fun q => r * (ℓ (A q) + h q)) (fun q => b (A q)) i := by
  have hℓ' : Measurable fun q => r * (ℓ (A q) + h q) := measurable_const.mul ((hℓ.comp hA).add hh)
  rw [ecostN_eq_valN (M := simulate M hA hh r σ hg) hℓ hb,
    ecostN_eq_valN (M := M) (b := fun q => b (A q)) hℓ' (hb.comp hA)]
  have hm : Measurable fun ω : M.Ω × (ℕ → ℝ) => (simulate M hA hh r σ hg).valN N ℓ b (fun _ => 0)
      (simulate M hA hh r σ hg).bound ((simulate M hA hh r σ hg).init i ω) :=
    (measurable_valN (M := simulate M hA hh r σ hg) hℓ hb measurable_const _).comp
      (measurable_init_left (M := simulate M hA hh r σ hg) i)
  rw [show (simulate M hA hh r σ hg).μ = M.μ.prod noise from rfl, lintegral_prod _ hm.aemeasurable]
  exact lintegral_congr fun ω => simulate_valN M hA hh r σ hg hℓ hb (F := fun _ => 0) measurable_const
    M.bound N (M.init i ω)

/-- The output law of the simulation under `N` is the image by `g` of that of `M` against `ℓ'` under the completed
laws. -/
theorem simulate_olawN (hℓ : Measurable ℓ) (N : NoiseSeq) (i : ι) :
    (simulate M hA hh r σ hg).olawN N ℓ i =
      (M.olawN (complSeq r σ N) (fun q => r * (ℓ (A q) + h q)) i).map g := by
  have hℓ' : Measurable fun q => r * (ℓ (A q) + h q) := measurable_const.mul ((hℓ.comp hA).add hh)
  ext S hS
  rw [Measure.map_apply hg hS, olawN_apply (M := simulate M hA hh r σ hg) hℓ i hS, olawN_apply hℓ' i (hg hS)]
  have hF : Measurable ((g ⁻¹' S).indicator (1 : α → ENNReal) ∘ M.out) :=
    (measurable_one.indicator (hg hS)).comp M.measurable_out
  have hm : Measurable fun ω : M.Ω × (ℕ → ℝ) => (simulate M hA hh r σ hg).valN N ℓ (fun _ => 0)
      (S.indicator (1 : β → ENNReal) ∘ (simulate M hA hh r σ hg).out) (simulate M hA hh r σ hg).bound
        ((simulate M hA hh r σ hg).init i ω) :=
    (measurable_valN (M := simulate M hA hh r σ hg) hℓ measurable_const ((measurable_one.indicator hS).comp
      (simulate M hA hh r σ hg).measurable_out) _).comp (measurable_init_left (M := simulate M hA hh r σ hg) i)
  rw [show (simulate M hA hh r σ hg).μ = M.μ.prod noise from rfl, lintegral_prod _ hm.aemeasurable]
  exact lintegral_congr fun ω => simulate_valN M hA hh r σ hg (b := fun _ => 0) hℓ measurable_const hF
    M.bound N (M.init i ω)

end Simulate

end Machine

end BcoDim.Lib.Bandit
