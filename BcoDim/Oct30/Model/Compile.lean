/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Oct30.Model.N3.Play
public import BcoDim.Oct30.Model.N3.Restrict
public import BcoDim.Statement

@[expose] public section

/-!
# A machine as a learner of the frozen game

`Machine.policy` turns a machine `M : Machine (Euc D) Unit (Euc D)` into policies of the game of `StatementOct30.lean`:
at round `t` it feeds the observations so far to `M` and plays the radial retraction of the point `M` plays (its
action, or its output once halted). Against `f ∈ Flip D` and noise laws `ν` (a `NoiseSeq`):

* the policies form a learner (`isLearner_policy`): measurable, with values in the ball;
* the regret is the bill of the first `n` plays of `M` against the loss `f ∘ ofEuc` of `LossB D`, read through
  `physOracle` and billed by `physBill` (`ofReal_regret_policy`);
* the regret is integrable, and `expRegN = (M.elvalN ν (physOracle f') (physBill f') n ()).toReal` with
  `f' = f ∘ ofEuc` (`expRegN_policy`): the first `n` plays read the first `n` noise values only, whose law is
  `Measure.pi ν` (`map_restrict_noiseOf`).

So a machine whose expected bill over the first `n` plays is at most `B` for every loss of `LossB D` and every noise
of the class N3 gives the witness of `TheoremOct30` at `(D, n)` (`learner_of_machine`); `ν ∈ noiseN3` is
`∀ t, SubG1 (ν t)` by definition.
-/

open MeasureTheory ProbabilityTheory Metric

namespace BcoDim.Oct30

variable {D : ℕ}

/-! ### The frozen coordinates and `Euc D` -/

lemma inner_toEuc (x y : Fin D → ℝ) : inner ℝ (toEuc x) (toEuc y) = x ⬝ᵥ y := by
  change y ⬝ᵥ star x = x ⬝ᵥ y
  rw [star_trivial, dotProduct_comm]

lemma norm_toEuc_sq (x : Fin D → ℝ) : ‖toEuc x‖ ^ 2 = x ⬝ᵥ x := by
  rw [← real_inner_self_eq_norm_sq, inner_toEuc]

@[simp] lemma ofEuc_toEuc (x : Fin D → ℝ) : ofEuc (toEuc x) = x := rfl

@[simp] lemma toEuc_ofEuc (x : Euc D) : toEuc (ofEuc x) = x := rfl

lemma mem_ball_iff_norm (x : Fin D → ℝ) : x ∈ ball D ↔ ‖toEuc x‖ ≤ 1 := by
  change x ⬝ᵥ x ≤ 1 ↔ _
  rw [← norm_toEuc_sq]
  constructor
  · intro h; nlinarith [norm_nonneg (toEuc x)]
  · intro h; nlinarith [norm_nonneg (toEuc x)]

lemma ofEuc_mem_ball {x : Euc D} (hx : ‖x‖ ≤ 1) : ofEuc x ∈ ball D := by
  rw [mem_ball_iff_norm]; exact hx

lemma measurable_ofEuc : Measurable (ofEuc : Euc D → Fin D → ℝ) := WithLp.measurable_ofLp 2 _

lemma ofEuc_sub (x y : Euc D) : ofEuc (x - y) = ofEuc x - ofEuc y := rfl

lemma ofEuc_add (x y : Euc D) : ofEuc (x + y) = ofEuc x + ofEuc y := rfl

lemma ofEuc_smul (a : ℝ) (x : Euc D) : ofEuc (a • x) = a • ofEuc x := rfl

lemma norm_eq_sqrt_dot (x : Euc D) : ‖x‖ = √(ofEuc x ⬝ᵥ ofEuc x) := by
  rw [← norm_toEuc_sq, toEuc_ofEuc, Real.sqrt_sq (norm_nonneg x)]

/-- A loss of the frozen class, read on `Euc D`, is in `LossB D`. -/
lemma lossB_of_flip {f : (Fin D → ℝ) → ℝ} (hf : f ∈ Flip D) : f ∘ ofEuc ∈ LossB D := by
  refine ⟨⟨convex_closedBall 0 1, fun x hx y hy a b ha hb hab => ?_⟩, ?_⟩
  · have hx' := ofEuc_mem_ball (mem_closedBall_zero_iff.1 hx)
    have hy' := ofEuc_mem_ball (mem_closedBall_zero_iff.1 hy)
    have := hf.1.2 hx' hy' ha hb hab
    simpa only [Function.comp, ofEuc_add, ofEuc_smul] using this
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, norm_eq_sqrt_dot, ofEuc_sub]
    exact hf.2 _ (ofEuc_mem_ball (mem_closedBall_zero_iff.1 hx)) _ (ofEuc_mem_ball (mem_closedBall_zero_iff.1 hy))

lemma fmin_eq_minB (f : (Fin D → ℝ) → ℝ) : fmin D f = minB (f ∘ ofEuc) := by
  unfold fmin minB
  congr 1
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨toEuc x, mem_closedBall_zero_iff.2 ((mem_ball_iff_norm x).1 hx), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨ofEuc x, ofEuc_mem_ball (mem_closedBall_zero_iff.1 hx), rfl⟩

/-! ### Losses of the ball, the retraction, the excess -/

lemma norm_retr_le (x : Euc D) : ‖retr x‖ ≤ 1 := by
  have hm : 0 < max 1 ‖x‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [retr, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hm.le), inv_mul_le_iff₀ hm, mul_one]
  exact le_max_right _ _

lemma retr_mem (x : Euc D) : retr x ∈ closedBall (0 : Euc D) 1 := mem_closedBall_zero_iff.2 (norm_retr_le x)

lemma continuous_retr : Continuous (retr : Euc D → Euc D) :=
  ((continuous_const.max continuous_norm).inv₀ fun _ => ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _))).smul
    continuous_id

section LossB

variable {f : Euc D → ℝ} (hf : f ∈ LossB D)
include hf

lemma LossB.le_add {x y : Euc D} (hx : x ∈ closedBall (0 : Euc D) 1) (hy : y ∈ closedBall (0 : Euc D) 1) :
    f x ≤ f y + 2 := by
  have h1 := hf.2.dist_le_mul x hx y hy
  rw [Real.dist_eq, NNReal.coe_one, one_mul] at h1
  have h2 : dist x y ≤ 2 := by
    calc dist x y ≤ dist x 0 + dist y 0 := dist_triangle_right x y 0
      _ ≤ 1 + 1 := add_le_add hx hy
      _ = 2 := by norm_num
  have h3 := le_abs_self (f x - f y)
  linarith

lemma LossB.bddBelow : BddBelow (f '' closedBall (0 : Euc D) 1) :=
  ⟨f 0 - 2, by
    rintro _ ⟨x, hx, rfl⟩
    have := LossB.le_add hf (mem_closedBall_self zero_le_one) hx
    linarith⟩

lemma LossB.minB_le {x : Euc D} (hx : x ∈ closedBall (0 : Euc D) 1) : minB f ≤ f x :=
  csInf_le (LossB.bddBelow hf) ⟨x, hx, rfl⟩

lemma LossB.le_minB_add {x : Euc D} (hx : x ∈ closedBall (0 : Euc D) 1) : f x ≤ minB f + 2 := by
  have : f x - 2 ≤ minB f :=
    le_csInf ⟨f x, x, hx, rfl⟩ (by
      rintro _ ⟨y, hy, rfl⟩
      have := LossB.le_add hf hx hy
      linarith)
  linarith

lemma LossB.excess_nonneg (x : Euc D) : 0 ≤ excess f x := sub_nonneg.2 (LossB.minB_le hf (retr_mem x))

lemma LossB.excess_le_two (x : Euc D) : excess f x ≤ 2 := by
  have := LossB.le_minB_add hf (retr_mem x)
  unfold excess
  linarith

lemma LossB.physBill_le_two (x : Euc D) : physBill f x ≤ 2 := by
  unfold physBill
  rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num]
  exact ENNReal.ofReal_le_ofReal (LossB.excess_le_two hf x)

lemma LossB.continuous_physOracle : Continuous (physOracle f) :=
  hf.2.continuousOn.comp_continuous continuous_retr retr_mem

lemma LossB.measurable_physOracle : Measurable (physOracle f) := (LossB.continuous_physOracle hf).measurable

lemma LossB.measurable_physBill : Measurable (physBill f) :=
  ENNReal.measurable_ofReal.comp ((LossB.measurable_physOracle hf).sub_const _)

end LossB

/-! ### Feeding a finite history -/

lemma feed_congr {S : Type} {step : S → ℝ → S} {halt : Set S} {s : S} {y y' : ℕ → ℝ} :
    ∀ t, (∀ u < t, y u = y' u) → feed step halt s y t = feed step halt s y' t
  | 0, _ => rfl
  | t + 1, h => by
    have ih : feed step halt s y t = feed step halt s y' t := feed_congr t fun u hu => h u (by omega)
    by_cases hm : feed step halt s y t ∈ halt
    · rw [feed_succ_of_mem hm, feed_succ_of_mem (ih ▸ hm), ih]
    · rw [feed_succ_of_not_mem hm, feed_succ_of_not_mem (ih ▸ hm), ih, h t (by omega)]

namespace Machine

variable {X ι α : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace α]

lemma measurable_feed (M : Machine X ι α) :
    ∀ t, Measurable fun p : M.S × (ℕ → ℝ) => feed M.step M.halt p.1 p.2 t
  | 0 => measurable_fst
  | t + 1 => by
    classical
    have ih := measurable_feed M t
    have h2 : Measurable fun p : M.S × (ℕ → ℝ) => M.step (feed M.step M.halt p.1 p.2 t) (p.2 t) :=
      M.measurable_step.comp (ih.prodMk ((measurable_pi_apply t).comp measurable_snd))
    have h3 : Measurable fun p : M.S × (ℕ → ℝ) => if feed M.step M.halt p.1 p.2 t ∈ M.halt then
        feed M.step M.halt p.1 p.2 t else M.step (feed M.step M.halt p.1 p.2 t) (p.2 t) :=
      Measurable.ite (M.measurableSet_halt.preimage ih) ih h2
    have heq : (fun p : M.S × (ℕ → ℝ) => feed M.step M.halt p.1 p.2 (t + 1)) = fun p =>
        if feed M.step M.halt p.1 p.2 t ∈ M.halt then feed M.step M.halt p.1 p.2 t
        else M.step (feed M.step M.halt p.1 p.2 t) (p.2 t) := by
      funext p
      by_cases h : feed M.step M.halt p.1 p.2 t ∈ M.halt
      · simp only [h, ↓reduceIte, feed_succ_of_mem h]
      · simp only [h, ↓reduceIte, feed_succ_of_not_mem h]
    rw [heq]; exact h3

variable {ℓ : X → ℝ} {b : X → ENNReal}

/-- The trajectory up to `t` reads the noise before `t` only. -/
lemma traj_congr_noise (M : Machine X ι α) (s : M.S) {z z' : ℕ → ℝ} :
    ∀ t, (∀ u < t, z u = z' u) → M.traj ℓ s z t = M.traj ℓ s z' t
  | 0, _ => rfl
  | t + 1, h => by
    have ih := traj_congr_noise M s t fun u hu => h u (by omega)
    by_cases hm : M.traj ℓ s z t ∈ M.halt
    · rw [traj_succ_of_mem hm, traj_succ_of_mem (ih ▸ hm), ih]
    · rw [traj_succ_of_not_mem hm, traj_succ_of_not_mem (ih ▸ hm), ih, h t (by omega)]

lemma playN_congr_noise (M : Machine X ι X) (s : M.S) {z z' : ℕ → ℝ} {k : ℕ} (h : ∀ u < k, z u = z' u) :
    M.playN ℓ b k s z = M.playN ℓ b k s z' :=
  Finset.sum_congr rfl fun t ht =>
    by rw [traj_congr_noise M s t fun u hu => h u (by have := Finset.mem_range.1 ht; omega)]

end Machine

lemma measurable_padNoise (t : ℕ) : Measurable (padNoise : (Fin t → ℝ) → ℕ → ℝ) :=
  measurable_pi_iff.2 fun u => by
    by_cases h : u < t
    · simpa [padNoise, h] using measurable_pi_apply (⟨u, h⟩ : Fin t)
    · simp [padNoise, h]

/-! ### The learner of a machine -/

namespace Machine

variable (M : Machine (Euc D) Unit (Euc D))

/-- Round `t` of the learner of `M`: feed the observations so far, play the retraction of the point `M` plays. -/
noncomputable def policy (t : ℕ) (ω : M.Ω) (y : Fin t → ℝ) : Fin D → ℝ :=
  ofEuc (retr (M.playPt (feed M.step M.halt (M.init () ω) (padNoise y) t)))

lemma isLearner_policy : IsLearner M.policy := by
  refine ⟨fun t => ?_, fun t ω y => ofEuc_mem_ball (norm_retr_le _)⟩
  have h1 : Measurable fun p : M.Ω × (Fin t → ℝ) => feed M.step M.halt (M.init () p.1) (padNoise p.2) t :=
    (measurable_feed M t).comp (((M.measurable_init_left ()).comp measurable_fst).prodMk
      ((measurable_padNoise t).comp measurable_snd))
  exact measurable_ofEuc.comp (continuous_retr.measurable.comp (M.measurable_playPt.comp h1))

variable (f : (Fin D → ℝ) → ℝ)

/-- Fed the history of the game, the machine follows its trajectory against `physOracle (f ∘ ofEuc)`. -/
lemma feed_hist (ω : M.Ω) (z : ℕ → ℝ) :
    ∀ t, feed M.step M.halt (M.init () ω) (padNoise (hist f (fun t => M.policy t ω) z t)) t =
      M.traj (physOracle (f ∘ ofEuc)) (M.init () ω) z t
  | 0 => rfl
  | t + 1 => by
    have ih := feed_hist ω z t
    have hagree : ∀ u < t, padNoise (hist f (fun t => M.policy t ω) z (t + 1)) u =
        padNoise (hist f (fun t => M.policy t ω) z t) u := by
      intro u hu
      simp [padNoise, hist, Fin.snoc, hu, show u < t + 1 by omega]
    have hval : padNoise (hist f (fun t => M.policy t ω) z (t + 1)) t =
        f (M.policy t ω (hist f (fun t => M.policy t ω) z t)) + z t := by
      simp [padNoise, hist, Fin.snoc]
    have h1 : feed M.step M.halt (M.init () ω) (padNoise (hist f (fun t => M.policy t ω) z (t + 1))) t =
        M.traj (physOracle (f ∘ ofEuc)) (M.init () ω) z t := (feed_congr t hagree).trans ih
    by_cases hm : M.traj (physOracle (f ∘ ofEuc)) (M.init () ω) z t ∈ M.halt
    · rw [feed_succ_of_mem (h1 ▸ hm), h1, traj_succ_of_mem hm]
    · rw [feed_succ_of_not_mem (h1 ▸ hm), h1, traj_succ_of_not_mem hm, hval]
      congr 2
      simp only [policy, ih, playPt_of_not_mem M hm, physOracle, Function.comp]

lemma policy_hist (ω : M.Ω) (z : ℕ → ℝ) (t : ℕ) :
    M.policy t ω (hist f (fun t => M.policy t ω) z t) =
      ofEuc (retr (M.playPt (M.traj (physOracle (f ∘ ofEuc)) (M.init () ω) z t))) := by
  simp only [policy, feed_hist]

lemma regret_policy (ω : M.Ω) (z : ℕ → ℝ) (n : ℕ) :
    regret f (fun t => M.policy t ω) z n =
      ∑ t ∈ Finset.range n, excess (f ∘ ofEuc) (M.playPt (M.traj (physOracle (f ∘ ofEuc)) (M.init () ω) z t)) := by
  unfold regret
  refine Finset.sum_congr rfl fun t _ => ?_
  show f (M.policy t ω (hist f (fun t => M.policy t ω) z t)) - fmin D f = _
  rw [policy_hist, fmin_eq_minB]
  rfl

lemma ofReal_regret_policy {f : (Fin D → ℝ) → ℝ} (hf : f ∈ Flip D) (ω : M.Ω) (z : ℕ → ℝ) (n : ℕ) :
    ENNReal.ofReal (regret f (fun t => M.policy t ω) z n) =
      M.playN (physOracle (f ∘ ofEuc)) (physBill (f ∘ ofEuc)) n (M.init () ω) z := by
  rw [regret_policy, ENNReal.ofReal_sum_of_nonneg fun t _ => LossB.excess_nonneg (lossB_of_flip hf) _]
  rfl

lemma regret_policy_nonneg {f : (Fin D → ℝ) → ℝ} (hf : f ∈ Flip D) (ω : M.Ω) (z : ℕ → ℝ) (n : ℕ) :
    0 ≤ regret f (fun t => M.policy t ω) z n := by
  rw [regret_policy]
  exact Finset.sum_nonneg fun t _ => LossB.excess_nonneg (lossB_of_flip hf) _

lemma regret_policy_eq_toReal {f : (Fin D → ℝ) → ℝ} (hf : f ∈ Flip D) (ω : M.Ω) (z : ℕ → ℝ) (n : ℕ) :
    regret f (fun t => M.policy t ω) z n =
      (M.playN (physOracle (f ∘ ofEuc)) (physBill (f ∘ ofEuc)) n (M.init () ω) z).toReal := by
  rw [← ofReal_regret_policy M hf, ENNReal.toReal_ofReal (regret_policy_nonneg M hf ω z n)]

theorem integrable_regret_policy {f : (Fin D → ℝ) → ℝ} (hf : f ∈ Flip D) (n : ℕ) (ν : NoiseSeq) :
    Integrable (fun p : M.Ω × (Fin n → ℝ) => regret f (fun t => M.policy t p.1) (padNoise p.2) n)
      (M.μ.prod (Measure.pi fun t : Fin n => (ν t : Measure ℝ))) := by
  have hL := lossB_of_flip hf
  have hmeas : Measurable fun p : M.Ω × (Fin n → ℝ) => regret f (fun t => M.policy t p.1) (padNoise p.2) n := by
    simp_rw [regret_policy_eq_toReal M hf]
    exact ((measurable_playN M (LossB.measurable_physOracle hL) (LossB.measurable_physBill hL) n).comp
      (((M.measurable_init_left ()).comp measurable_fst).prodMk
        ((measurable_padNoise n).comp measurable_snd))).ennreal_toReal
  refine Integrable.of_bound hmeas.aestronglyMeasurable (2 * n) (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (regret_policy_nonneg M hf _ _ _), regret_policy]
  calc ∑ t ∈ Finset.range n, excess (f ∘ ofEuc) _ ≤ ∑ _t ∈ Finset.range n, (2 : ℝ) :=
        Finset.sum_le_sum fun t _ => LossB.excess_le_two hL _
    _ = 2 * n := by simp [mul_comm]

/-- The bill of the first `n` plays, integrated over the seed and `n` independent values of laws `ν 0, ..., ν (n-1)`
padded by `0`, is `elvalN ν`: the first `n` plays read the first `n` noise values only. -/
lemma lintegral_playN_padNoise {ℓ : Euc D → ℝ} {b : Euc D → ENNReal} (hℓ : Measurable ℓ) (hb : Measurable b)
    (ν : NoiseSeq) (n : ℕ) :
    ∫⁻ p : M.Ω × (Fin n → ℝ), M.playN ℓ b n (M.init () p.1) (padNoise p.2)
      ∂(M.μ.prod (Measure.pi fun t : Fin n => (ν t : Measure ℝ))) = M.elvalN ν ℓ b n () := by
  have hP : Measurable fun p : M.Ω × (ℕ → ℝ) => M.playN ℓ b n (M.init () p.1) p.2 :=
    (measurable_playN M hℓ hb n).comp (((M.measurable_init_left ()).comp measurable_fst).prodMk measurable_snd)
  have hR : Measurable fun z : ℕ → ℝ => fun i : Fin n => z i :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (i : ℕ)
  have hQ : Measurable fun p : M.Ω × (Fin n → ℝ) => M.playN ℓ b n (M.init () p.1) (padNoise p.2) :=
    hP.comp (measurable_fst.prodMk ((measurable_padNoise n).comp measurable_snd))
  have hmap : (M.μ.prod (noiseOf ν)).map (Prod.map id fun z (i : Fin n) => z i) =
      M.μ.prod (Measure.pi fun t : Fin n => (ν t : Measure ℝ)) := by
    rw [← Measure.map_prod_map _ _ measurable_id hR, Measure.map_id, map_restrict_noiseOf]
  have hpad : ∀ z : ℕ → ℝ, ∀ u < n, padNoise (fun i : Fin n => z i) u = z u := fun z u hu => by
    simp [padNoise, hu]
  rw [← hmap, lintegral_map hQ (measurable_id.prodMap hR)]
  calc ∫⁻ a, M.playN ℓ b n (M.init () (Prod.map id (fun z (i : Fin n) => z i) a).1)
        (padNoise (Prod.map id (fun z (i : Fin n) => z i) a).2) ∂(M.μ.prod (noiseOf ν))
      = ∫⁻ a, M.playN ℓ b n (M.init () a.1) a.2 ∂(M.μ.prod (noiseOf ν)) :=
        lintegral_congr fun a => playN_congr_noise M _ (hpad a.2)
    _ = ∫⁻ ω, ∫⁻ z, M.playN ℓ b n (M.init () ω) z ∂noiseOf ν ∂M.μ := lintegral_prod _ hP.aemeasurable
    _ = M.elvalN ν ℓ b n () := rfl

/-- The expected regret of the learner of `M` under the noise laws `ν` is the expected bill of the first `n` plays
of `M` under `ν`. -/
theorem expRegN_policy {f : (Fin D → ℝ) → ℝ} (hf : f ∈ Flip D) (n : ℕ) (ν : NoiseSeq) :
    expRegN M.μ M.policy f n ν =
      (M.elvalN ν (physOracle (f ∘ ofEuc)) (physBill (f ∘ ofEuc)) n ()).toReal := by
  have hL := lossB_of_flip hf
  have h0 : 0 ≤ᵐ[M.μ.prod (Measure.pi fun t : Fin n => (ν t : Measure ℝ))]
      fun p : M.Ω × (Fin n → ℝ) => regret f (fun t => M.policy t p.1) (padNoise p.2) n :=
    Filter.Eventually.of_forall fun p => regret_policy_nonneg M hf _ _ _
  unfold expRegN
  rw [integral_eq_lintegral_of_nonneg_ae h0 (integrable_regret_policy M hf n ν).aestronglyMeasurable]
  refine congrArg ENNReal.toReal ?_
  rw [← lintegral_playN_padNoise M (LossB.measurable_physOracle hL) (LossB.measurable_physBill hL) ν n]
  exact lintegral_congr fun p => ofReal_regret_policy M hf p.1 (padNoise p.2) n

end Machine

/-- A machine whose expected bill over the first `n` plays is at most `B` against every loss of `LossB D` under
every noise of the class N3 gives the witness of `TheoremOct30` at `(D, n)`. -/
theorem learner_of_machine (M : Machine (Euc D) Unit (Euc D)) (n : ℕ) {B : ℝ}
    (hB : ∀ f ∈ LossB D, ∀ N ∈ noiseN3, M.elvalN N (physOracle f) (physBill f) n () ≤ ENNReal.ofReal B)
    (hB0 : 0 ≤ B) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (pol : (t : ℕ) → Ω → (Fin t → ℝ) → (Fin D → ℝ)), IsLearner pol ∧
      ∀ f ∈ Flip D, ∀ ν : ℕ → ProbabilityMeasure ℝ, (∀ t, SubG1 (ν t)) →
        Integrable (fun p : Ω × (Fin n → ℝ) => regret f (fun t => pol t p.1) (padNoise p.2) n)
          (μ.prod (Measure.pi fun t : Fin n => (ν t : Measure ℝ))) ∧
        expRegN μ pol f n ν ≤ B := by
  refine ⟨M.Ω, inferInstance, M.μ, inferInstance, M.policy, M.isLearner_policy, fun f hf ν hν =>
    ⟨M.integrable_regret_policy hf n ν, ?_⟩⟩
  rw [M.expRegN_policy hf n ν]
  exact ENNReal.toReal_le_of_le_ofReal hB0 (hB _ (lossB_of_flip hf) ν fun t => hν t)

end BcoDim.Oct30
