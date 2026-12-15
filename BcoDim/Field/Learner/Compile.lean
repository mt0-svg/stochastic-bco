/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Learner.Compile
public import BcoDim.Field.Gap.Main
public import BcoDim.Lib.Bandit.Field.Pseudo

@[expose] public section

/-!
# A machine as a learner of the field game

The learner of a machine `M : Machine (Euc D) Unit (Euc D)` is `M.policy` (BcoDim/Learner/Compile.lean): at round
`t` it feeds the observations so far to `M` and plays the retraction of the point `M` plays. In the field game of
`TheoremField.lean` the losses are `L (θ t)`, the parameters `θ t` i.i.d. of law `P`. For `FieldLoss D L`:

* `randLoss P L hL`: the random loss of `LossB D` that the machine sees, `x ↦ L θ (ofEuc x)`;
* `regretL_policy`: the realised regret is the sum of the observations of the first `n` plays of `M` against the
  oracle of `randLoss P L hL` minus the minimum over the ball of the realised cumulative loss;
* `expRegL_policy`: the regret is integrable and its expectation is the expected bill of the first `n` plays plus the
  gap `gapL D n P L` of Lemma "Regret and bill". The step is `𝔼 l_t(x_t) = 𝔼 f(x_t)` (`Machine.lintegral_obs_playPt`), and the
  first `n` parameters of an i.i.d. sequence have law `P^n` (`map_restrict_infinitePi`).

So a machine whose expected bill over the first `n` plays is at most `B` against every random loss gives the learner
of `RegretBoundField` at `(D, n)` with expected regret at most `B + 4 (D n log(2Dn))^{1/2}` (`learner_of_machineF`).
-/

open MeasureTheory ProbabilityTheory Metric Real
open BcoDim BcoDim.Lib.Bandit

namespace BcoDim.Lib.Bandit

/-- The first `n` coordinates of an i.i.d. sequence of law `P` are i.i.d. of law `P`. -/
theorem map_restrict_infinitePi {Θ : Type} [MeasurableSpace Θ] (P : Measure Θ) [IsProbabilityMeasure P] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => P).map (fun θ (i : Fin n) => θ i) = Measure.pi fun _ : Fin n => P := by
  have hm : Measurable fun θ : ℕ → Θ => fun i : Fin n => θ i :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (i : ℕ)
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  classical
  have hpre : (fun θ : ℕ → Θ => fun i : Fin n => θ i) ⁻¹' Set.univ.pi s =
      Set.pi (↑(Finset.range n) : Set ℕ) (fun u => if h : u < n then s ⟨u, h⟩ else Set.univ) := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
    constructor
    · intro hθ u hu
      simpa [hu] using hθ ⟨u, hu⟩
    · intro hθ i
      simpa [i.2] using hθ i i.2
  rw [hpre, Measure.infinitePi_pi]
  · rw [Finset.prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [i.2]
  · intro u _
    by_cases h : u < n
    · simpa [h] using hs ⟨u, h⟩
    · simp [h]

end BcoDim.Lib.Bandit

namespace BcoDim.Field

variable {D : ℕ} {Θ : Type} [MeasurableSpace Θ]

/-- The random loss of the field game: the loss `L θ` read on `Euc D`. -/
noncomputable def randLoss (P : ProbabilityMeasure Θ) (L : Θ → (Fin D → ℝ) → ℝ) (hL : FieldLoss D L) :
    RandLoss D where
  Θ := Θ
  P := P
  L θ x := L θ (ofEuc x)
  mem θ := lossB_of_flip (hL.2 θ).1
  mem_Icc θ _ hx := (hL.2 θ).2 _ (ofEuc_mem_ball (mem_closedBall_zero_iff.1 hx))
  measurable_L _ hx := hL.1 _ (ofEuc_mem_ball (mem_closedBall_zero_iff.1 hx))

/-- The parameter sequence that extends `a` by `θ₀`. -/
def extP {n : ℕ} (θ₀ : Θ) (a : Fin n → Θ) : ℕ → Θ := fun t => if h : t < n then a ⟨t, h⟩ else θ₀

omit [MeasurableSpace Θ] in
lemma restrict_extP {n : ℕ} (θ₀ : Θ) (a : Fin n → Θ) : (fun i : Fin n => extP θ₀ a i) = a :=
  funext fun i => by simp [extP, i.2]

lemma measurable_extP {n : ℕ} (θ₀ : Θ) : Measurable (extP (n := n) θ₀) :=
  measurable_pi_iff.2 fun t => by
    by_cases h : t < n
    · simpa [extP, h] using measurable_pi_apply (⟨t, h⟩ : Fin n)
    · simp [extP, h]

variable (P : ProbabilityMeasure Θ) {L : Θ → (Fin D → ℝ) → ℝ} (hL : FieldLoss D L)

lemma randLoss_mean : (randLoss P L hL).mean = meanL P L ∘ ofEuc := rfl

lemma minB_randLoss_mean : minB (randLoss P L hL).mean = fmin D (meanL P L) := by
  rw [randLoss_mean, fmin_eq_minB]

lemma minB_randLoss_mean_nonneg : 0 ≤ minB (randLoss P L hL).mean := by
  rw [minB_randLoss_mean]
  exact le_fmin fun x hx => (meanL_mem_Icc hL P hx).1

lemma randLoss_obs_mem_Icc (θ : Θ) (x : Euc D) : (randLoss P L hL).obs θ x ∈ Set.Icc (0 : ℝ) 1 :=
  (randLoss P L hL).mem_Icc θ _ (retr_mem x)

/-- The realised minimum over the ball of the first `n` losses. -/
noncomputable def fminSum (L : Θ → (Fin D → ℝ) → ℝ) {n : ℕ} (a : Fin n → Θ) : ℝ :=
  fmin D (fun x => ∑ t : Fin n, L (a t) x)

include hL in
/-- The realised minimum of the first `n` losses lies in `[0, n]`. -/
lemma fminSum_mem_Icc {n : ℕ} (a : Fin n → Θ) : fminSum L a ∈ Set.Icc (0 : ℝ) n := by
  have hnn : ∀ x ∈ ball D, 0 ≤ ∑ t : Fin n, L (a t) x := fun x hx =>
    Finset.sum_nonneg fun t _ => (fieldLoss_mem_Icc hL (a t) hx).1
  refine ⟨le_fmin hnn, (fmin_le_of_nonneg hnn (zero_mem_ball D)).trans ?_⟩
  calc ∑ t : Fin n, L (a t) 0 ≤ ∑ _t : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun t _ => (fieldLoss_mem_Icc hL (a t) (zero_mem_ball D)).2
    _ = n := by simp

include hL in
lemma measurable_fminSum (n : ℕ) : Measurable fun a : Fin n → Θ => fminSum L a :=
  measurable_fmin (fun a : Fin n → Θ => fun x => ∑ t : Fin n, L (a t) x)
    (fun x hx => Finset.measurable_sum _ fun t _ => (hL.1 x hx).comp (measurable_pi_apply t))
    (fun a => continuousOn_finsetSum _ fun t _ => fieldLoss_continuousOn hL (a t))

end BcoDim.Field

namespace BcoDim.Lib.Bandit.Machine

open BcoDim.Field

variable {D : ℕ} (M : Machine (Euc D) Unit (Euc D)) {Θ : Type} [MeasurableSpace Θ] (P : ProbabilityMeasure Θ)
  {L : Θ → (Fin D → ℝ) → ℝ} (hL : FieldLoss D L)

/-- Fed the history of the field game, the machine follows its trajectory against the oracle of `randLoss`, for the
first `n` rounds. -/
lemma feed_histL (ω : M.Ω) (θ : ℕ → Θ) {n : ℕ} :
    ∀ t ≤ n, feed M.step M.halt (M.init () ω)
        (padNoise (histL (padLoss L (fun i : Fin n => θ i)) (fun t => M.policy t ω) t)) t =
      M.trajF (randLoss P L hL).oracle (M.init () ω) θ t
  | 0, _ => rfl
  | t + 1, ht => by
    have ih := feed_histL ω θ t (Nat.le_of_succ_le ht)
    have htn : t < n := ht
    have hagree : ∀ u < t, padNoise (histL (padLoss L (fun i : Fin n => θ i)) (fun t => M.policy t ω) (t + 1)) u =
        padNoise (histL (padLoss L (fun i : Fin n => θ i)) (fun t => M.policy t ω) t) u := by
      intro u hu
      simp [padNoise, histL, Fin.snoc, hu, show u < t + 1 by omega]
    have hval : padNoise (histL (padLoss L (fun i : Fin n => θ i)) (fun t => M.policy t ω) (t + 1)) t =
        L (θ t) (ofEuc (retr (M.playPt (feed M.step M.halt (M.init () ω)
          (padNoise (histL (padLoss L (fun i : Fin n => θ i)) (fun t => M.policy t ω) t)) t)))) := by
      simp [padNoise, histL, Fin.snoc, padLoss, htn, policy]
    have h1 : feed M.step M.halt (M.init () ω)
        (padNoise (histL (padLoss L (fun i : Fin n => θ i)) (fun t => M.policy t ω) (t + 1))) t =
        M.trajF (randLoss P L hL).oracle (M.init () ω) θ t := (feed_congr t hagree).trans ih
    by_cases hm : M.trajF (randLoss P L hL).oracle (M.init () ω) θ t ∈ M.halt
    · rw [feed_succ_of_mem (h1 ▸ hm), h1, trajF_succ_of_mem hm]
    · rw [feed_succ_of_not_mem (h1 ▸ hm), h1, trajF_succ_of_not_mem hm, hval, ih, playPt_of_not_mem M hm]
      rfl

/-- The sum of the observations of the first `n` plays, as a function of the seed and the parameter sequence. -/
noncomputable def obsSum (n : ℕ) (p : M.Ω × (ℕ → Θ)) : ℝ :=
  ∑ t ∈ Finset.range n, (randLoss P L hL).obs (p.2 t)
    (M.playPt (M.trajF (randLoss P L hL).oracle (M.init () p.1) p.2 t))

/-- The realised regret of the learner of `M` in the field game. -/
lemma regretL_policy (ω : M.Ω) (θ : ℕ → Θ) (n : ℕ) :
    regretL (padLoss L (fun i : Fin n => θ i)) (fun t => M.policy t ω) n =
      M.obsSum P hL n (ω, θ) - fminSum L (fun i : Fin n => θ i) := by
  unfold regretL obsSum fminSum
  congr 1
  · refine Finset.sum_congr rfl fun t ht => ?_
    have htn : t < n := Finset.mem_range.1 ht
    simp only [padLoss, htn, ↓reduceDIte]
    rw [policy, feed_histL M P hL ω θ t htn.le]
    rfl
  · congr 1
    funext x
    rw [Finset.sum_range (fun t => padLoss L (fun i : Fin n => θ i) t x)]
    simp [padLoss]

lemma measurable_obsSum (n : ℕ) : Measurable (M.obsSum P hL n) := by
  refine Finset.measurable_sum _ fun t _ => ?_
  have hs : Measurable fun p : M.Ω × (ℕ → Θ) => (M.init () p.1, p.2) :=
    ((M.measurable_init_left ()).comp measurable_fst).prodMk measurable_snd
  have htr : Measurable fun p : M.Ω × (ℕ → Θ) =>
      M.trajF (randLoss P L hL).oracle (M.init () p.1) p.2 t :=
    (measurable_trajF (M := M) (O := (randLoss P L hL).oracle) t).comp hs
  have hpair : Measurable fun p : M.Ω × (ℕ → Θ) =>
      (p.2 t, M.playPt (M.trajF (randLoss P L hL).oracle (M.init () p.1) p.2 t)) :=
    ((measurable_pi_apply t).comp measurable_snd).prodMk (M.measurable_playPt.comp htr)
  exact (randLoss P L hL).measurable_obs.comp hpair

lemma obsSum_mem_Icc (n : ℕ) (p : M.Ω × (ℕ → Θ)) : M.obsSum P hL n p ∈ Set.Icc (0 : ℝ) n := by
  refine ⟨Finset.sum_nonneg fun t _ => (randLoss_obs_mem_Icc P hL _ _).1, ?_⟩
  calc M.obsSum P hL n p ≤ ∑ _t ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_le_sum fun t _ => (randLoss_obs_mem_Icc P hL _ _).2
    _ = n := by simp

/-- The expected sum of the observations of the first `n` plays is the expected bill plus `n` times the minimum. -/
lemma lintegral_obsSum (n : ℕ) :
    ∫⁻ p, ENNReal.ofReal (M.obsSum P hL n p) ∂(M.μ.prod (Measure.infinitePi fun _ : ℕ => (P : Measure Θ))) =
      M.elvalF (randLoss P L hL).oracle (physBill (randLoss P L hL).mean) n () +
        n * ENNReal.ofReal (minB (randLoss P L hL).mean) := by
  have hφ : Measurable (physOracle (randLoss P L hL).mean) := LossB.measurable_physOracle (randLoss P L hL).mean_mem
  have hmean : ∀ x, ∫⁻ a, ENNReal.ofReal ((randLoss P L hL).oracle.ev a x) ∂(randLoss P L hL).oracle.P =
      ENNReal.ofReal (physOracle (randLoss P L hL).mean x) := by
    intro x
    rw [← (randLoss P L hL).integral_obs x]
    exact (ofReal_integral_eq_lintegral_ofReal ((randLoss P L hL).integrable_obs x)
      (Filter.Eventually.of_forall fun a => (randLoss_obs_mem_Icc P hL a x).1)).symm
  have hmin := minB_randLoss_mean_nonneg P hL
  have hsplit : ∀ y : Euc D, ENNReal.ofReal (physOracle (randLoss P L hL).mean y) =
      physBill (randLoss P L hL).mean y + ENNReal.ofReal (minB (randLoss P L hL).mean) := by
    intro y
    rw [physBill, ← ENNReal.ofReal_add (LossB.excess_nonneg (randLoss P L hL).mean_mem y) hmin, excess]
    congr 1
    simp only [physOracle]
    ring
  rw [lintegral_prod _ (M.measurable_obsSum P hL n).ennreal_ofReal.aemeasurable]
  have hω : ∀ ω : M.Ω, ∫⁻ θ, ENNReal.ofReal (M.obsSum P hL n (ω, θ)) ∂(Measure.infinitePi fun _ : ℕ => (P : Measure Θ)) =
      M.lvalF (randLoss P L hL).oracle (physBill (randLoss P L hL).mean) n (M.init () ω) +
        n * ENNReal.ofReal (minB (randLoss P L hL).mean) := by
    intro ω
    have h := M.lintegral_obs_playPt (O := (randLoss P L hL).oracle) hφ hmean n (M.init () ω)
    simp only [obsSum, ENNReal.ofReal_sum_of_nonneg fun t _ => (randLoss_obs_mem_Icc P hL _ _).1]
    refine h.trans ?_
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    rfl
  simp only [hω]
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  rfl

/-- **The expected regret of the learner of `M` in the field game** is the expected bill of its first `n` plays
against the oracle of `randLoss` plus the gap of Lemma "Regret and bill"; the regret is integrable. -/
theorem expRegL_policy (n : ℕ) :
    Integrable (fun p : M.Ω × (Fin n → Θ) => regretL (padLoss L p.2) (fun t => M.policy t p.1) n)
        (M.μ.prod (Measure.pi fun _ : Fin n => (P : Measure Θ))) ∧
      expRegL M.μ M.policy P L n =
        (M.elvalF (randLoss P L hL).oracle (physBill (randLoss P L hL).mean) n ()).toReal + gapL D n P L := by
  obtain ⟨θ₀⟩ : Nonempty Θ := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := measure_univ (μ := (P : Measure Θ))
    rw [Set.univ_eq_empty_iff.2 h, measure_empty] at h1
    exact zero_ne_one h1
  have hmin := minB_randLoss_mean_nonneg P hL
  have hlin := M.lintegral_obsSum P hL n
  have hres : Measurable fun θ : ℕ → Θ => fun i : Fin n => θ i :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (i : ℕ)
  have hmap : (M.μ.prod (Measure.infinitePi fun _ : ℕ => (P : Measure Θ))).map
      (Prod.map id fun θ (i : Fin n) => θ i) = M.μ.prod (Measure.pi fun _ : Fin n => (P : Measure Θ)) := by
    rw [← Measure.map_prod_map _ _ measurable_id hres, Measure.map_id, map_restrict_infinitePi]
  have hFres : ∀ p : M.Ω × (ℕ → Θ),
      regretL (padLoss L (fun i : Fin n => p.2 i)) (fun t => M.policy t p.1) n =
        M.obsSum P hL n p - fminSum L (fun i : Fin n => p.2 i) :=
    fun p => M.regretL_policy P hL p.1 p.2 n
  have hFmeas : Measurable fun p : M.Ω × (Fin n → Θ) => regretL (padLoss L p.2) (fun t => M.policy t p.1) n := by
    have h : (fun p : M.Ω × (Fin n → Θ) => regretL (padLoss L p.2) (fun t => M.policy t p.1) n) =
        fun p => M.obsSum P hL n (p.1, extP θ₀ p.2) - fminSum L p.2 := by
      funext p
      have h2 := hFres (p.1, extP θ₀ p.2)
      simp only [restrict_extP] at h2
      exact h2
    rw [h]
    exact ((M.measurable_obsSum P hL n).comp (measurable_fst.prodMk ((measurable_extP θ₀).comp measurable_snd))).sub
      ((measurable_fminSum hL n).comp measurable_snd)
  have hpm : AEMeasurable (Prod.map id fun θ (i : Fin n) => θ i)
      (M.μ.prod (Measure.infinitePi fun _ : ℕ => (P : Measure Θ))) :=
    (measurable_id.prodMap hres).aemeasurable
  have hOm := M.measurable_obsSum P hL n
  have hgm : Measurable fun p : M.Ω × (ℕ → Θ) => fminSum L (fun i : Fin n => p.2 i) :=
    (measurable_fminSum hL n).comp (hres.comp measurable_snd)
  have hOI : Integrable (M.obsSum P hL n) (M.μ.prod (Measure.infinitePi fun _ : ℕ => (P : Measure Θ))) :=
    Integrable.of_bound hOm.aestronglyMeasurable n (Filter.Eventually.of_forall fun p => by
      have h := M.obsSum_mem_Icc P hL n p
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [h.1, h.2])
  have hgI : Integrable (fun p : M.Ω × (ℕ → Θ) => fminSum L (fun i : Fin n => p.2 i))
      (M.μ.prod (Measure.infinitePi fun _ : ℕ => (P : Measure Θ))) :=
    Integrable.of_bound hgm.aestronglyMeasurable n (Filter.Eventually.of_forall fun p => by
      have h := fminSum_mem_Icc hL (fun i : Fin n => p.2 i)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [h.1, h.2])
  refine ⟨?_, ?_⟩
  · rw [← hmap, integrable_map_measure hFmeas.aestronglyMeasurable hpm]
    refine (hOI.sub hgI).congr (Filter.Eventually.of_forall fun p => ?_)
    exact (hFres p).symm
  -- the expected regret through the whole parameter sequence
  have hexp : expRegL M.μ M.policy P L n =
      ∫ p, (M.obsSum P hL n p - fminSum L (fun i : Fin n => p.2 i))
        ∂(M.μ.prod (Measure.infinitePi fun _ : ℕ => (P : Measure Θ))) := by
    unfold expRegL
    rw [← hmap, integral_map hpm hFmeas.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall hFres)
  -- the observations: the expected bill plus `n` times the minimum
  have hO0 : 0 ≤ᵐ[M.μ.prod (Measure.infinitePi fun _ : ℕ => (P : Measure Θ))] M.obsSum P hL n :=
    Filter.Eventually.of_forall fun p => (M.obsSum_mem_Icc P hL n p).1
  have hfin : M.elvalF (randLoss P L hL).oracle (physBill (randLoss P L hL).mean) n () ≠ ⊤ := by
    have h1 : M.elvalF (randLoss P L hL).oracle (physBill (randLoss P L hL).mean) n () ≤ ENNReal.ofReal n := by
      calc M.elvalF (randLoss P L hL).oracle (physBill (randLoss P L hL).mean) n ()
          ≤ M.elvalF (randLoss P L hL).oracle (physBill (randLoss P L hL).mean) n () +
              n * ENNReal.ofReal (minB (randLoss P L hL).mean) := le_self_add
        _ = ∫⁻ p, ENNReal.ofReal (M.obsSum P hL n p)
              ∂(M.μ.prod (Measure.infinitePi fun _ : ℕ => (P : Measure Θ))) := hlin.symm
        _ ≤ ∫⁻ _p, ENNReal.ofReal n ∂(M.μ.prod (Measure.infinitePi fun _ : ℕ => (P : Measure Θ))) :=
            lintegral_mono fun p => ENNReal.ofReal_le_ofReal (M.obsSum_mem_Icc P hL n p).2
        _ = ENNReal.ofReal n := by rw [lintegral_const, measure_univ, mul_one]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  have hOint : ∫ p, M.obsSum P hL n p ∂(M.μ.prod (Measure.infinitePi fun _ : ℕ => (P : Measure Θ))) =
      (M.elvalF (randLoss P L hL).oracle (physBill (randLoss P L hL).mean) n ()).toReal +
        n * minB (randLoss P L hL).mean := by
    rw [integral_eq_lintegral_of_nonneg_ae hO0 hOm.aestronglyMeasurable, hlin,
      ENNReal.toReal_add hfin (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) ENNReal.ofReal_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hmin]
  -- the realised minimum depends on the first `n` parameters only
  have hgint : ∫ p, fminSum L (fun i : Fin n => p.2 i)
        ∂(M.μ.prod (Measure.infinitePi fun _ : ℕ => (P : Measure Θ))) =
      ∫ a, fminSum L a ∂(Measure.pi fun _ : Fin n => (P : Measure Θ)) := by
    rw [integral_fun_snd (f := fun θ : ℕ → Θ => fminSum L (fun i : Fin n => θ i)), probReal_univ, one_smul,
      ← map_restrict_infinitePi (P : Measure Θ) n, integral_map hres.aemeasurable]
    rw [map_restrict_infinitePi]
    exact (measurable_fminSum hL n).aestronglyMeasurable
  rw [hexp, integral_sub hOI hgI, hOint, hgint, gapL, ← minB_randLoss_mean P hL]
  unfold fminSum
  ring

end BcoDim.Lib.Bandit.Machine


namespace BcoDim

open BcoDim.Field

variable {D : ℕ}

/-- **A machine as a learner of the field game.** A machine whose expected bill over the first `n` plays is at
most `B` against every random loss gives the learner that `RegretBoundField` asks for at `(D, n)`, with expected regret
at most `B + 4 (D n log(2Dn))^{1/2}`. -/
theorem learner_of_machineF (M : Machine (Euc D) Unit (Euc D)) (hD : 1 ≤ D) {n : ℕ} (hn : 1 ≤ n) {B : ℝ}
    (hB : ∀ R : RandLoss D, M.elvalF R.oracle (physBill R.mean) n () ≤ ENNReal.ofReal B) (hB0 : 0 ≤ B) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (pol : (t : ℕ) → Ω → (Fin t → ℝ) → (Fin D → ℝ)), IsLearner pol ∧
      ∀ (Θ : Type) (_ : MeasurableSpace Θ) (P : ProbabilityMeasure Θ) (L : Θ → (Fin D → ℝ) → ℝ), FieldLoss D L →
        Integrable (fun p : Ω × (Fin n → Θ) => regretL (padLoss L p.2) (fun t => pol t p.1) n)
          (μ.prod (Measure.pi fun _ : Fin n => (P : Measure Θ))) ∧
        expRegL μ pol P L n ≤ B + 4 * √((D : ℝ) * n * log (2 * D * n)) := by
  refine ⟨M.Ω, inferInstance, M.μ, inferInstance, M.policy, M.isLearner_policy, fun Θ _ P L hL => ?_⟩
  obtain ⟨hI, hE⟩ := M.expRegL_policy P hL n
  refine ⟨hI, ?_⟩
  rw [hE]
  have h1 := ENNReal.toReal_le_of_le_ofReal hB0 (hB (randLoss P L hL))
  have h2 := (gapSpec D hD n hn Θ inferInstance P L hL).2
  linarith

end BcoDim
