/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.N3.Noise
public import BcoDim.Lib.Bandit.Run

@[expose] public section

/-!
# The semantics of a machine under a noise sequence of the class N3

`Machine.lean` and `Run.lean` run a machine against i.i.d. `N(0, 1)` noise. Here round `t` has the law `N t`
(`NoiseSeq`, N3/Noise.lean). The trajectory, the bill of a run and the halting facts of Run.lean do not involve the
law of the noise and are reused as they are.

* `PN N = μ ⊗ noiseOf N`: the probability space of a run; `ecostN N`, `olawN N`: the expected bill and the law of the
  output under it. At the i.i.d. `N(0, 1)` noise they are the semantics of Machine.lean (by `rfl`).
* `valN N ℓ b F k s = 𝔼 [costN k + F (state after k rounds)]` from `s` under `noiseOf N`, with the one-step recursion
  `valN N (k + 1) s = b (act s) + 𝔼_{a ~ N 0} valN (shiftN N) k (step s (ℓ (act s) + a))` for `s` not halted
  (`valN_succ`): the first observation has the law `N 0`, and the run goes on under the shifted laws.
-/

open MeasureTheory ProbabilityTheory

namespace BcoDim.Lib.Bandit

namespace Machine

variable {X ι α : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace α] (M : Machine X ι α)

/-- The probability space of a run under the noise laws `N`: the seed and the noise sequence. -/
noncomputable def PN (N : NoiseSeq) : Measure (M.Ω × (ℕ → ℝ)) := M.μ.prod (noiseOf N)

instance (N : NoiseSeq) : IsProbabilityMeasure (M.PN N) := by unfold PN; infer_instance

/-- The expected bill of a run from the input `i` under the noise laws `N`. -/
noncomputable def ecostN (N : NoiseSeq) (ℓ : X → ℝ) (b : X → ENNReal) (i : ι) : ENNReal :=
  ∫⁻ p, M.cost ℓ b (M.init i p.1) p.2 ∂M.PN N

/-- The law of the output of a run from the input `i` under the noise laws `N`. -/
noncomputable def olawN (N : NoiseSeq) (ℓ : X → ℝ) (i : ι) : Measure α :=
  (M.PN N).map fun p => M.out (M.final ℓ (M.init i p.1) p.2)

/-- The expected bill of the first `k` rounds from `s` under the noise laws `N`, plus the reward `F` of the state
after them. -/
noncomputable def valN (N : NoiseSeq) (ℓ : X → ℝ) (b : X → ENNReal) (F : M.S → ENNReal) (k : ℕ) (s : M.S) :
    ENNReal :=
  ∫⁻ z, (M.costN ℓ b k s z + F (M.traj ℓ s z k)) ∂noiseOf N

variable {M} {N : NoiseSeq} {ℓ : X → ℝ} {b : X → ENNReal} {s : M.S} {F : M.S → ENNReal}

lemma valN_of_mem (hs : s ∈ M.halt) (k : ℕ) : M.valN N ℓ b F k s = F s := by
  simp [valN, costN_of_mem hs, traj_of_mem hs]

lemma valN_zero : M.valN N ℓ b F 0 s = F s := by
  simp [valN, costN, traj_zero]

lemma valN_zero_bill (k : ℕ) : M.valN N ℓ (fun _ => 0) F k s = ∫⁻ z, F (M.traj ℓ s z k) ∂noiseOf N := by
  simp [valN, costN_zero_bill]

lemma measurable_valN (hℓ : Measurable ℓ) (hb : Measurable b) (hF : Measurable F) (k : ℕ) :
    Measurable (M.valN N ℓ b F k) :=
  ((measurable_costN hℓ hb k).add (hF.comp (measurable_traj hℓ k))).lintegral_prod_right'

/-- The one-step recursion: the first observation has the law `N 0`, the rest of the run the laws `shiftN N`. -/
lemma valN_succ (hℓ : Measurable ℓ) (hb : Measurable b) (hF : Measurable F) (hs : s ∉ M.halt) (k : ℕ) :
    M.valN N ℓ b F (k + 1) s =
      b (M.act s) + ∫⁻ a, M.valN (shiftN N) ℓ b F k (M.step s (ℓ (M.act s) + a)) ∂(N 0 : Measure ℝ) := by
  have hm : Measurable fun z => M.costN ℓ b (k + 1) s z + F (M.traj ℓ s z (k + 1)) :=
    ((measurable_costN hℓ hb (k + 1)).add (hF.comp (measurable_traj hℓ (k + 1)))).comp
      (measurable_const.prodMk measurable_id)
  rw [valN, lintegral_noiseOf_cons N hm]
  have : ∀ a, ∫⁻ w, (M.costN ℓ b (k + 1) s (consSeq a w) + F (M.traj ℓ s (consSeq a w) (k + 1)))
      ∂noiseOf (shiftN N) = b (M.act s) + M.valN (shiftN N) ℓ b F k (M.step s (ℓ (M.act s) + a)) := by
    intro a
    simp_rw [costN_succ_shift hs, traj_succ_shift hs, consSeq_zero, tailSeq_consSeq, add_assoc]
    rw [lintegral_const_add_prob]
    rfl
  simp_rw [this]
  rw [lintegral_const_add_prob]

lemma valN_stable {k k' : ℕ} (h : M.HaltsWithin s k) (hk : k ≤ k') :
    M.valN N ℓ b F k' s = M.valN N ℓ b F k s := by
  unfold valN
  congr 1
  funext z
  rw [costN_stable h hk, traj_stays h.traj_mem k' hk]

lemma valN_add_split (hℓ : Measurable ℓ) (hb : Measurable b) (k : ℕ) (s : M.S) :
    M.valN N ℓ b F k s = M.valN N ℓ b (fun _ => 0) k s + M.valN N ℓ (fun _ => 0) F k s := by
  have hm : Measurable fun z => M.costN ℓ b k s z :=
    (measurable_costN hℓ hb k).comp (measurable_const.prodMk measurable_id)
  simp only [valN, add_zero, costN_zero_bill, zero_add]
  exact lintegral_add_left hm _

/-! ### The semantics through `valN` -/

lemma ecostN_eq_valN (hℓ : Measurable ℓ) (hb : Measurable b) (i : ι) :
    M.ecostN N ℓ b i = ∫⁻ ω, M.valN N ℓ b (fun _ => 0) M.bound (M.init i ω) ∂M.μ := by
  have hm : Measurable fun p : M.Ω × (ℕ → ℝ) => M.cost ℓ b (M.init i p.1) p.2 :=
    (measurable_costN hℓ hb M.bound).comp ((M.measurable_init_left i).prodMap measurable_id)
  unfold ecostN PN
  rw [lintegral_prod _ hm.aemeasurable]
  simp [valN, cost_eq_costN]

lemma lintegral_olawN (hℓ : Measurable ℓ) (i : ι) {g : α → ENNReal} (hg : Measurable g) :
    ∫⁻ y, g y ∂(M.olawN N ℓ i) = ∫⁻ ω, M.valN N ℓ (fun _ => 0) (g ∘ M.out) M.bound (M.init i ω) ∂M.μ := by
  have hm : Measurable fun p : M.Ω × (ℕ → ℝ) => g (M.out (M.final ℓ (M.init i p.1) p.2)) :=
    hg.comp (M.measurable_out_final hℓ i)
  unfold olawN PN
  rw [lintegral_map hg (M.measurable_out_final hℓ i), lintegral_prod _ hm.aemeasurable]
  simp_rw [valN_zero_bill]
  rfl

lemma olawN_apply (hℓ : Measurable ℓ) (i : ι) {A : Set α} (hA : MeasurableSet A) :
    M.olawN N ℓ i A = ∫⁻ ω, M.valN N ℓ (fun _ => 0) (A.indicator 1 ∘ M.out) M.bound (M.init i ω) ∂M.μ := by
  rw [← lintegral_olawN hℓ i (measurable_one.indicator hA), lintegral_indicator_one hA]

instance (i : ι) : IsProbabilityMeasure (M.olawN N ℓ i) := by
  unfold olawN; infer_instance

variable (M) in
lemma measurable_ecostN (hℓ : Measurable ℓ) (hb : Measurable b) : Measurable fun i => M.ecostN N ℓ b i := by
  have : (fun i => M.ecostN N ℓ b i) = fun i => ∫⁻ ω, M.valN N ℓ b (fun _ => 0) M.bound (M.init i ω) ∂M.μ :=
    funext fun i => ecostN_eq_valN hℓ hb i
  rw [this]
  exact ((measurable_valN hℓ hb measurable_const _).comp M.measurable_init).lintegral_prod_right'

variable (M) in
/-- The integral of a function against the law of the output is measurable in the input. -/
lemma measurable_lintegral_olawN (hℓ : Measurable ℓ) {g : α → ENNReal} (hg : Measurable g) :
    Measurable fun i => ∫⁻ y, g y ∂(M.olawN N ℓ i) := by
  have : (fun i => ∫⁻ y, g y ∂(M.olawN N ℓ i)) =
      fun i => ∫⁻ ω, M.valN N ℓ (fun _ => 0) (g ∘ M.out) M.bound (M.init i ω) ∂M.μ :=
    funext fun i => lintegral_olawN hℓ i hg
  rw [this]
  exact ((measurable_valN hℓ measurable_const (hg.comp M.measurable_out) _).comp
    M.measurable_init).lintegral_prod_right'

/-! ### Comparisons of bills -/

/-- The expected bill is monotone in the bill. -/
lemma ecostN_mono_bill {b' : X → ENNReal} (h : ∀ x, b x ≤ b' x) (i : ι) :
    M.ecostN N ℓ b i ≤ M.ecostN N ℓ b' i :=
  lintegral_mono fun _ => Finset.sum_le_sum fun _ _ => Set.indicator_le_indicator (h _)

/-- A constant factor of the bill comes out of the expected bill. -/
lemma ecostN_const_mul_bill {c : ENNReal} (hc : c ≠ ⊤) (i : ι) :
    M.ecostN N ℓ (fun x => c * b x) i = c * M.ecostN N ℓ b i := by
  unfold ecostN cost
  rw [← lintegral_const_mul' c _ hc]
  refine lintegral_congr fun p => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hm : M.traj ℓ (M.init i p.1) p.2 t ∈ M.haltᶜ
  · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
  · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, mul_zero]

end Machine

end BcoDim.Lib.Bandit
