/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Origin.Tests
public import BcoDim.Origin.Spec.OriginHP
public import BcoDim.Origin.Sizes
public import BcoDim.Origin.Gauss.Hess
public import BcoDim.Origin.Gauss.Mono
public import BcoDim.Lib.StochApprox.Descent
public import BcoDim.Lib.Bandit.N3.PotC
public import BcoDim.Lib.Probability.MarkovThree

/-!
# The origin with high probability: proof of `OriginHPSpecN`

The machine (`originHP`) runs `m₁` rounds (`originRound`) on the state `(i, o, found)` (`OState`). A round runs the
descent (the descent theorem, `exists_descent_machine` with the oracle `estRead` at scale `1/2`) from `(i, 0)`, then
the value test and the gradient test (BcoDim/Origin/Tests.lean) at its output `c`, and keeps `c` if no candidate was
kept before and `c` passes the three tests (`originUpd`); every round makes all its plays. The output is the kept
candidate with no flag when it passes the distance test, else `0` with the flag (`originOut`), so the pathwise bounds
(b) hold on every output.

The failure (a) is bounded by the potential `min (1, q^r + 2 r ε)` over the `r` rounds left while nothing is kept,
`q = 3/16`, `ε = e^{-J/8}`, and by the indicator of the bad event once a candidate is kept: a round from an empty state
ends with a bad kept candidate or nothing kept, outside the two tests' deviation events (`ε` each), only if the
descent's output is far (the union of three Markov events of mass `3/16`, `measure_markov_three_le`). The bill (c) is
the potential `(m₁ - j) B` with `B` the price of one round. Both potentials are gated by the input (`⊤` on a state of
another input), which the rounds keep; the potentials need not be measurable (BcoDim/Lib/Bandit/N3/PotC.lean).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit BcoDim.Lib.Bandit.Machine BcoDim.Count BcoDim.Stage

namespace BcoDim.Origin

/-- The state of the origin's rounds: the input, the kept candidate, whether a candidate was kept. -/
abbrev OState (ι E : Type) := ι × E × Bool

variable {X ι E : Type} [MeasurableSpace X] [Inhabited X] [MeasurableSpace ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section Machine

variable (O : OriginParams) (A : Abs)

/-- A candidate `c` passes the three tests with the statistics `vs` (value) and `gs` (gradient). -/
def originAccept (c : E) (vs gs : ℝ) : Prop :=
  vs ≤ A.vTest * (O.C1 * O.h) ∧ gs ≤ A.gTest * O.η ^ 2 ∧ ‖c‖ ≤ A.dTest * (O.C1 * O.h) / O.η

open Classical in
/-- The end of a round from the state `y`, the candidate `c` and the statistics `vs`, `gs`: keep `c` if nothing was
kept and `c` passes. -/
noncomputable def originUpd (q : ((OState ι E × E) × ℝ) × ℝ) : OState ι E :=
  if q.1.1.1.2.2 = false ∧ originAccept O A q.1.1.2 q.1.2 q.2 then (q.1.1.1.1, q.1.1.2, true) else q.1.1.1

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measurable_originUpd : Measurable (originUpd (ι := ι) (E := E) O A) := by
  classical
  unfold originUpd originAccept
  have h1 : MeasurableSet {q : ((OState ι E × E) × ℝ) × ℝ | q.1.1.1.2.2 = false} :=
    (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))))
      (measurableSet_singleton false)
  have h2 : MeasurableSet {q : ((OState ι E × E) × ℝ) × ℝ | q.1.2 ≤ A.vTest * (O.C1 * O.h)} :=
    measurableSet_le (measurable_snd.comp measurable_fst) measurable_const
  have h3 : MeasurableSet {q : ((OState ι E × E) × ℝ) × ℝ | q.2 ≤ A.gTest * O.η ^ 2} :=
    measurableSet_le measurable_snd measurable_const
  have h4 : MeasurableSet {q : ((OState ι E × E) × ℝ) × ℝ | ‖q.1.1.2‖ ≤ A.dTest * (O.C1 * O.h) / O.η} :=
    measurableSet_le (measurable_snd.comp (measurable_fst.comp measurable_fst)).norm measurable_const
  convert Measurable.ite (p := fun q : ((OState ι E × E) × ℝ) × ℝ => q.1.1.1.2.2 = false ∧
    q.1.2 ≤ A.vTest * (O.C1 * O.h) ∧ q.2 ≤ A.gTest * O.η ^ 2 ∧ ‖q.1.1.2‖ ≤ A.dTest * (O.C1 * O.h) / O.η)
    (h1.inter (h2.inter (h3.inter h4)))
    ((measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
      ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_const))
    (measurable_fst.comp (measurable_fst.comp measurable_fst)) <;> first | rfl | infer_instance

open Classical in
/-- The origin's output from the last state: the kept candidate with no flag if it passes the distance test, else
`0` with the flag. -/
noncomputable def originOut (y : OState ι E) : E × Bool :=
  if y.2.2 = true ∧ ‖y.2.1‖ ≤ A.dTest * (O.C1 * O.h) / O.η then (y.2.1, false) else (0, true)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measurable_originOut : Measurable (originOut (ι := ι) (E := E) O A) := by
  classical
  unfold originOut
  have h1 : MeasurableSet {y : OState ι E | y.2.2 = true} :=
    (measurable_snd.comp measurable_snd) (measurableSet_singleton true)
  have h2 : MeasurableSet {y : OState ι E | ‖y.2.1‖ ≤ A.dTest * (O.C1 * O.h) / O.η} :=
    measurableSet_le (measurable_fst.comp measurable_snd).norm measurable_const
  convert Measurable.ite (p := fun y : OState ι E => y.2.2 = true ∧ ‖y.2.1‖ ≤ A.dTest * (O.C1 * O.h) / O.η)
    (h1.inter h2)
    ((measurable_fst.comp measurable_snd).prodMk measurable_const) measurable_const <;> first | rfl | infer_instance

variable {fr : ι → E → X} (hfr : Measurable fun p : ι × E => fr p.1 p.2)

/-- The value test of a round, at the descent's output. -/
noncomputable abbrev roundVal : Machine X (OState ι E × E) ℝ :=
  valTest O.J O.Nv hfr (ix := fun p : OState ι E × E => p.1.1) (measurable_fst.comp measurable_fst)
    (cx := fun p => p.2) measurable_snd

/-- The gradient test of a round, at the descent's output. -/
noncomputable abbrev roundGrad : Machine X ((OState ι E × E) × ℝ) ℝ :=
  gradTest O.J O.Ng hfr (ix := fun p : (OState ι E × E) × ℝ => p.1.1.1)
    (measurable_fst.comp (measurable_fst.comp measurable_fst)) (cx := fun p => p.1.2)
    (measurable_snd.comp measurable_fst)

/-- One round of the origin: the descent `D` from `(i, 0)`, the value test, the gradient test, the update. -/
noncomputable def originRound (D : Machine X (ι × E) E) : Machine X (OState ι E) (OState ι E) :=
  Machine.bind (D.comap (fun y : OState ι E => (y.1, (0 : E))) (measurable_fst.prodMk measurable_const))
    (Machine.bind (roundVal O hfr)
      (Machine.bind (roundGrad O hfr) (Machine.pure (originUpd O A) (measurable_originUpd O A))))

/-- The origin: `m₁` rounds from `(i, 0, false)`, then the output map. -/
noncomputable def originHP (D : Machine X (ι × E) E) : Machine X ι (E × Bool) :=
  (andThen (seqM (fun _ => originRound O A hfr D) O.m1)
    (Machine.pure (originOut O A) (measurable_originOut O A))).comap
    (fun i => ((i, 0, false) : OState ι E)) (measurable_id.prodMk measurable_const)

theorem originHP_bound (D : Machine X (ι × E) E) :
    (originHP O A hfr D).bound = O.m1 * (D.bound + (2 * (O.J * O.Nv) + 2 * (O.J * (2 * O.Ng)))) := by
  have h := seqM_bound (fun _ => originRound O A hfr D) O.m1
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h
  simp only [originHP, andThen, Machine.bind, comap, h]
  simp [originRound, roundVal, roundGrad, valTest_bound, gradTest_bound, Machine.pure]

/-- The bill plus the mean potential after a round, through its three stages: the descent's bill plus the mean of
`B1` over the descent's output, when the value test from `(y, c)` stays below `B1 (y, c)` with the mean of `B2`, and
the gradient test from `((y, c), vs)` below `B2 ((y, c), vs)` with the mean of the potential at the update. -/
theorem originRound_pot_le (D : Machine X (ι × E) E) {φ : X → ℝ} {b : X → ℝ≥0∞} (hφ : Measurable φ)
    (hb : Measurable b) (y : OState ι E) {Ψ' : OState ι E → ℝ≥0∞} {B2 : (OState ι E × E) × ℝ → ℝ≥0∞}
    {B1 : OState ι E × E → ℝ≥0∞}
    (h2 : ∀ N' ∈ noiseN3, ∀ c vs, (roundGrad O hfr).ecostN N' φ b ((y, c), vs) +
        ∫⁻ gs, Ψ' (originUpd O A (((y, c), vs), gs)) ∂((roundGrad O hfr).olawN N' φ ((y, c), vs)) ≤ B2 ((y, c), vs))
    (h1 : ∀ N' ∈ noiseN3, ∀ c, (roundVal O hfr).ecostN N' φ b (y, c) +
        ∫⁻ vs, B2 ((y, c), vs) ∂((roundVal O hfr).olawN N' φ (y, c)) ≤ B1 (y, c))
    {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (originRound O A hfr D).ecostN N φ b y + ∫⁻ y', Ψ' y' ∂((originRound O A hfr D).olawN N φ y) ≤
      D.ecostN N φ b (y.1, 0) + ∫⁻ c, B1 (y, c) ∂(D.olawN N φ (y.1, 0)) := by
  unfold originRound
  have hC := shiftClosed_noiseN3
  have h := ecostN_add_lintegral_bind_le hC hφ hb
    (D.comap (fun y : OState ι E => (y.1, (0 : E))) (measurable_fst.prodMk measurable_const))
    (Machine.bind (roundVal O hfr)
      (Machine.bind (roundGrad O hfr) (Machine.pure (originUpd O A) (measurable_originUpd O A))))
    (Ψm := fun c => B1 (y, c)) (Ψ' := Ψ') y (fun N' hN' c => ?_) hN
  · simpa only [ecostN_comap, olawN_comap] using h
  refine (ecostN_add_lintegral_bind_le hC hφ hb (roundVal O hfr)
    (Machine.bind (roundGrad O hfr) (Machine.pure (originUpd O A) (measurable_originUpd O A)))
    (Ψm := fun vs => B2 ((y, c), vs)) (Ψ' := Ψ') (y, c) (fun N'' hN'' vs => ?_) hN').trans (h1 N' hN' c)
  refine (ecostN_add_lintegral_bind_le hC hφ hb (roundGrad O hfr)
    (Machine.pure (originUpd O A) (measurable_originUpd O A))
    (Ψm := fun gs => Ψ' (originUpd O A (((y, c), vs), gs))) (Ψ' := Ψ') ((y, c), vs) (fun N''' _ gs => ?_)
    hN'').trans (h2 N'' hN'' c vs)
  rw [ecostN_pure, olawN_pure, zero_add]
  exact BcoDim.Lib.Descent.lintegral_dirac_le' _ _

end Machine

/-! ### The analysis at one admissible input -/

/-- An admissible input of the origin with its loss, bill and the descent's four bounds from `(i, 0)`. -/
structure OSetting (X ι E : Type) [MeasurableSpace X] [Inhabited X] [MeasurableSpace ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] where
  O : OriginParams
  A : Abs
  fr : ι → E → X
  hfr : Measurable fun p : ι × E => fr p.1 p.2
  D : Machine X (ι × E) E
  φ : X → ℝ
  b : X → ℝ≥0∞
  fstar : ℝ
  i : ι
  hO : O.Valid
  hA : A.Valid
  hvVar : O.vVar = A.vVar
  hvN : O.vN = A.vN
  hn : Module.finrank ℝ E = O.n
  hφ : Measurable φ
  hb : Measurable b
  hconv : ConvexOn ℝ Set.univ fun x => φ (fr i x)
  hlip : ∀ x y, |φ (fr i x) - φ (fr i y)| ≤ O.Λ * ‖x - y‖
  hlow : ∀ x, fstar ≤ φ (fr i x)
  hlev : smoothed (fun x => φ (fr i x)) 1 0 ≤ fstar + O.C1 * O.h
  hbill : ∀ x, b (fr i x) ≤ ENNReal.ofReal (O.G * (φ (fr i x) - fstar))
  hDg : ∀ N ∈ noiseN3, ∫⁻ y, ENNReal.ofReal ‖steinGrad (fun x => φ (fr i x)) (1 / 2) y‖ ∂(D.olawN N φ (i, 0)) ≤
    ENNReal.ofReal (7 / 8 * O.η)
  hDl : ∀ N ∈ noiseN3, ∫⁻ y, ENNReal.ofReal (smoothed (fun x => φ (fr i x)) (1 / 2) y - fstar) ∂(D.olawN N φ (i, 0)) ≤
    ENNReal.ofReal (103 / 100 * (O.C1 * O.h))
  hDd : ∀ N ∈ noiseN3, ∫⁻ y, ENNReal.ofReal ‖y‖ ∂(D.olawN N φ (i, 0)) ≤ ENNReal.ofReal (6 * (O.C1 * O.h) / O.η)
  hDb : ∀ N ∈ noiseN3, D.ecostN N φ b (i, 0) ≤
    ENNReal.ofReal (2 * O.G * (103 / 100 * (O.S + 1) * O.Tst * (O.C1 * O.h)))

namespace OSetting

variable (K : OSetting X ι E)

/-- The loss in the frame. -/
noncomputable def ψ : E → ℝ := fun x => K.φ (K.fr K.i x)

/-- The kernel `M = F_{1/2}`. -/
noncomputable def M : E → ℝ := smoothed K.ψ (1 / 2)

/-- The gradient of the kernel. -/
noncomputable def gM : E → E := steinGrad K.ψ (1 / 2)

/-- The descent's gap `Δ = C₁ h`. -/
def Δ : ℝ := K.O.C1 * K.O.h

/-- The distance test's radius `dTest C₁ h/η`. -/
noncomputable def R : ℝ := K.A.dTest * K.Δ / K.O.η

/-- The median's failure `ε = e^{-J/8}`. -/
noncomputable def ε : ℝ := Real.exp (-(K.O.J : ℝ) / 8)

/-- A good candidate: the event `E_o` without the flag. -/
def good (o : E) : Prop :=
  ‖K.gM o‖ ≤ K.A.clip * K.O.η ∧ K.M o - K.fstar ≤ K.A.lo * K.Δ ∧ ‖o‖ ≤ K.R

/-- A far output of the descent: one of the three Markov events. -/
def far (c : E) : Prop :=
  K.A.gLo * K.O.η < ‖K.gM c‖ ∨ (K.A.vTest - 1 / 2) * K.Δ < K.M c - K.fstar ∨ K.A.dTest * K.Δ / K.O.η < ‖c‖

/-- The value test's deviation. -/
def devV (c : E) (vs : ℝ) : Prop := K.Δ / 2 < |vs - (K.M c - K.M 0)|

/-- The gradient test's deviation. -/
noncomputable def devG (c : E) (gs : ℝ) : Prop :=
  2 * Real.sqrt (2 * (K.O.c0 / K.O.Ng) * ‖K.gM c‖ ^ 2 + K.O.c0 / K.O.Ng * (K.O.n * K.O.c0 / K.O.Ng)) <
    |gs - ‖K.gM c‖ ^ 2|

/-- The potential with `r` rounds left and nothing kept. -/
noncomputable def potNf (r : ℕ) : ℝ := min 1 ((3 / 16 : ℝ) ^ r + 2 * r * K.ε)

open Classical in
/-- The failure potential after `j` rounds, gated by the input. -/
noncomputable def probPot (j : ℕ) (y : OState ι E) : ℝ≥0∞ :=
  if y.1 = K.i then (if y.2.2 = true then (if K.good y.2.1 then 0 else 1) else ENNReal.ofReal (K.potNf (K.O.m1 - j)))
  else ⊤

lemma Δ_pos : 0 < K.Δ := mul_pos K.hO.C1_pos K.hO.h_pos

lemma η_pos : 0 < K.O.η := K.hO.η_pos

lemma Λ_nonneg : 0 ≤ K.O.Λ := K.hO.Λ_nonneg

lemma R_nonneg : 0 ≤ K.R := div_nonneg (mul_nonneg K.hA.dTest_pos.le K.Δ_pos.le) K.η_pos.le

lemma lip_ψ : ∀ x y, |K.ψ x - K.ψ y| ≤ K.O.Λ * ‖x - y‖ := K.hlip

lemma lip_M (x y : E) : |K.M x - K.M y| ≤ K.O.Λ * ‖x - y‖ := lip_smoothed K.Λ_nonneg K.lip_ψ _ x y

lemma continuous_M : Continuous K.M := continuous_of_lip K.lip_M

lemma continuous_gM : Continuous K.gM := by
  have h := norm_steinGrad_sub_le E K.ψ K.O.Λ (1 / 2) K.Λ_nonneg (by norm_num) K.lip_ψ
  have hK : 0 ≤ K.O.Λ * Real.sqrt (2 / Real.pi) / (1 / 2) := by
    have := K.Λ_nonneg
    positivity
  exact (LipschitzWith.of_dist_le_mul (K := ⟨_, hK⟩) fun x y => by
    rw [dist_eq_norm, dist_eq_norm]
    exact h x y).continuous

lemma le_M (x : E) : K.fstar ≤ K.M x := le_smoothed_of_le K.Λ_nonneg K.lip_ψ K.hlow _ x

lemma M0_le : K.M 0 - K.fstar ≤ K.Δ := by
  have h := smoothed_le_smoothed_of_le E K.ψ K.O.Λ (1 / 2) 1 K.Λ_nonneg K.lip_ψ K.hconv (by norm_num) (by norm_num) 0
  have h2 := K.hlev
  unfold M Δ ψ
  unfold ψ at h
  linarith

lemma ε_nonneg : 0 ≤ K.ε := (Real.exp_pos _).le

lemma m1_pos : 1 ≤ K.O.m1 := by
  by_contra h
  have h0 : K.O.m1 = 0 := by omega
  have h1 := K.hO.m1_fail
  rw [h0, pow_zero] at h1
  linarith [K.hO.δo_lt]

lemma ε_le : K.ε ≤ 13 / 32 := by
  have h := K.hO.J_fail
  have hm : (1 : ℝ) ≤ K.O.m1 := by exact_mod_cast K.m1_pos
  have hε := K.ε_nonneg
  have : 2 * K.ε ≤ 2 * K.O.m1 * K.ε := by nlinarith
  unfold ε at *
  linarith [K.hO.δo_lt]

lemma potNf_le_one (r : ℕ) : K.potNf r ≤ 1 := min_le_left _ _

lemma potNf_nonneg (r : ℕ) : 0 ≤ K.potNf r := by
  unfold potNf
  refine le_min zero_le_one ?_
  have := K.ε_nonneg
  positivity

/-- One round of the recursion of the potential: `2 ε + (3/16) min(1, q^r + 2 r ε) ≤ min(1, q^{r+1} + 2 (r+1) ε)`. -/
lemma potNf_step (r : ℕ) : 2 * K.ε + 3 / 16 * K.potNf r ≤ K.potNf (r + 1) := by
  have hε := K.ε_nonneg
  have hε' := K.ε_le
  have hq : (0 : ℝ) ≤ (3 / 16) ^ r := by positivity
  have hq1 : ((3 : ℝ) / 16) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold potNf
  push_cast
  refine le_min ?_ ?_
  · nlinarith [min_le_left (1 : ℝ) ((3 / 16) ^ r + 2 * r * K.ε)]
  · have h1 := min_le_right (1 : ℝ) ((3 / 16) ^ r + 2 * r * K.ε)
    rw [pow_succ]
    nlinarith

lemma potNf_m1_le : K.potNf K.O.m1 ≤ K.O.δo := by
  have h1 := K.hO.m1_fail
  have h2 := K.hO.J_fail
  unfold potNf ε
  refine (min_le_right _ _).trans ?_
  linarith

lemma Nv_pos : 0 < K.O.Nv := by
  have h := K.hO.Nv_ge
  have hvN : 0 < K.O.vN := K.hvN ▸ K.hA.vN_pos
  have hpos : 0 < K.O.vN / (K.O.C1 * K.O.h) ^ 2 := div_pos hvN (pow_pos K.Δ_pos 2)
  exact_mod_cast hpos.trans_le h

lemma valRad : 2 * Real.sqrt (K.O.vVar / K.O.Nv) ≤ K.Δ / 2 := by
  have hNv : (0 : ℝ) < K.O.Nv := by exact_mod_cast K.Nv_pos
  have hvN : 0 < K.O.vN := K.hvN ▸ K.hA.vN_pos
  have hvVar : 0 < K.O.vVar := K.hvVar ▸ (by linarith [K.hA.two_lt_vVar])
  have hrad : 2 * Real.sqrt (K.O.vVar / K.O.vN) ≤ 1 / 2 := by
    rw [K.hvVar, K.hvN]; exact K.hA.valueRadius
  have hge := K.hO.Nv_ge
  have hΔ := K.Δ_pos
  have h1 : K.O.vVar / K.O.Nv ≤ K.O.vVar / K.O.vN * K.Δ ^ 2 := by
    rw [div_le_iff₀ hNv]
    have h2 : K.O.vN ≤ K.O.Nv * K.Δ ^ 2 := by
      rw [div_le_iff₀ (pow_pos (show 0 < K.O.C1 * K.O.h from hΔ) 2)] at hge
      unfold Δ
      linarith
    calc K.O.vVar = K.O.vVar / K.O.vN * K.O.vN := by field_simp
      _ ≤ K.O.vVar / K.O.vN * (K.O.Nv * K.Δ ^ 2) := by gcongr
      _ = K.O.vVar / K.O.vN * K.Δ ^ 2 * K.O.Nv := by ring
  calc 2 * Real.sqrt (K.O.vVar / K.O.Nv) ≤ 2 * Real.sqrt (K.O.vVar / K.O.vN * K.Δ ^ 2) := by gcongr
    _ = 2 * Real.sqrt (K.O.vVar / K.O.vN) * K.Δ := by
        rw [Real.sqrt_mul (div_nonneg hvVar.le hvN.le), Real.sqrt_sq hΔ.le]; ring
    _ ≤ 1 / 2 * K.Δ := by gcongr
    _ = K.Δ / 2 := by ring

lemma c0_ok : (2 + 10 * (1 / 2 : ℝ) ^ 2 * K.O.Λ ^ 2) / (1 / 2) ^ 2 ≤ K.O.c0 := by
  rw [div_le_iff₀ (by norm_num)]
  nlinarith [K.hO.v2_ge, K.hO.c0_ge]

lemma c0_pos : 0 < K.O.c0 := lt_of_lt_of_le (by positivity) K.c0_ok

lemma Ng_pos : 0 < K.O.Ng := by
  have h := K.hO.Ng_ge
  have hn : (1 : ℝ) ≤ K.O.n := by exact_mod_cast K.hO.pos_n
  have hpos : 0 < K.O.c0 * Real.sqrt (K.O.n : ℝ) / K.O.η ^ 2 :=
    div_pos (mul_pos K.c0_pos (Real.sqrt_pos.2 (by linarith))) (pow_pos K.η_pos 2)
  exact_mod_cast hpos.trans_le h

omit [Inhabited X] in
lemma ecostN_zero_bill {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (M : Machine X α β) (N : NoiseSeq)
    (ℓ : X → ℝ) (a : α) : M.ecostN N ℓ (fun _ => 0) a = 0 := by
  simp [Machine.ecostN, Machine.cost_eq_costN, Machine.costN_zero_bill]

lemma measurableSet_far : MeasurableSet {c : E | K.far c} := by
  unfold far
  refine (measurableSet_lt measurable_const (K.continuous_gM.norm.measurable)).union
    ((measurableSet_lt measurable_const (K.continuous_M.measurable.sub measurable_const)).union
      (measurableSet_lt measurable_const measurable_norm))

lemma measurableSet_devV (c : E) : MeasurableSet {vs : ℝ | K.devV c vs} :=
  (isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))).measurableSet

lemma measurableSet_devG (c : E) : MeasurableSet {gs : ℝ | K.devG c gs} :=
  (isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))).measurableSet

/-- The gradient test's decision off its deviation. -/
lemma grad_decide (c : E) {gs : ℝ} (hg : ¬ K.devG c gs) :
    (‖K.gM c‖ ≤ K.A.gLo * K.O.η → gs ≤ K.A.gTest * K.O.η ^ 2) ∧
      (gs ≤ K.A.gTest * K.O.η ^ 2 → ‖K.gM c‖ ≤ K.A.clip * K.O.η) :=
  grad_test_accept_reject K.A K.O.n K.O.Ng K.O.c0 K.O.η ‖K.gM c‖ gs K.hA K.hO.pos_n K.c0_pos K.η_pos
    (norm_nonneg _) K.hO.Ng_ge (not_lt.1 hg)

/-- A candidate that passes the tests off their deviations is good. -/
lemma good_of_accept {c : E} {vs gs : ℝ} (hv : ¬ K.devV c vs) (hg : ¬ K.devG c gs)
    (hacc : originAccept K.O K.A c vs gs) : K.good c := by
  have hv' := abs_le.1 (not_lt.1 hv)
  have h0 := K.M0_le
  have hlo := K.hA.lo_ge
  have hΔ := K.Δ_pos
  refine ⟨(K.grad_decide c hg).2 hacc.2.1, ?_, hacc.2.2⟩
  have h1 : vs ≤ K.A.vTest * K.Δ := hacc.1
  nlinarith

/-- A candidate near the target passes the tests off their deviations. -/
lemma accept_of_not_far {c : E} {vs gs : ℝ} (hv : ¬ K.devV c vs) (hg : ¬ K.devG c gs) (hf : ¬ K.far c) :
    originAccept K.O K.A c vs gs := by
  have hv' := abs_le.1 (not_lt.1 hv)
  simp only [far, not_or, not_lt] at hf
  obtain ⟨hf1, hf2, hf3⟩ := hf
  have hM0 := K.le_M 0
  refine ⟨?_, (K.grad_decide c hg).1 hf1, hf3⟩
  show vs ≤ K.A.vTest * K.Δ
  nlinarith

/-- The potential after a round's update from an empty state, pointwise. -/
lemma probPot_upd_le (j : ℕ) (o c : E) (vs gs : ℝ) :
    K.probPot (j + 1) (originUpd K.O K.A ((((K.i, o, false), c), vs), gs)) ≤
      {gs : ℝ | K.devG c gs}.indicator 1 gs + ({vs : ℝ | K.devV c vs}.indicator 1 vs +
        {c : E | K.far c}.indicator (fun _ => ENNReal.ofReal (K.potNf (K.O.m1 - (j + 1)))) c) := by
  classical
  have hP1 : ENNReal.ofReal (K.potNf (K.O.m1 - (j + 1))) ≤ 1 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (K.potNf_le_one _)
  by_cases hdev : K.devV c vs ∨ K.devG c gs
  · have hone : (1 : ℝ≥0∞) ≤ {gs : ℝ | K.devG c gs}.indicator 1 gs + ({vs : ℝ | K.devV c vs}.indicator 1 vs +
        {c : E | K.far c}.indicator (fun _ => ENNReal.ofReal (K.potNf (K.O.m1 - (j + 1)))) c) := by
      rcases hdev with h | h
      · refine le_trans ?_ (le_add_left (le_add_right le_rfl))
        rw [Set.indicator_of_mem (show vs ∈ {vs : ℝ | K.devV c vs} from h)]
        rfl
      · refine le_trans ?_ (le_add_right le_rfl)
        rw [Set.indicator_of_mem (show gs ∈ {gs : ℝ | K.devG c gs} from h)]
        rfl
    refine le_trans ?_ hone
    unfold originUpd probPot
    split_ifs <;> simp_all
  · push Not at hdev
    obtain ⟨hv, hg⟩ := hdev
    unfold originUpd
    by_cases hacc : originAccept K.O K.A c vs gs
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, hacc⟩)]
      have hgood := K.good_of_accept hv hg hacc
      unfold probPot
      simp [hgood]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hacc h.2))]
      have hfar : K.far c := by
        by_contra hf
        exact hacc (K.accept_of_not_far hv hg hf)
      refine le_trans ?_ (le_add_left (le_add_left le_rfl))
      rw [Set.indicator_of_mem (show c ∈ {c : E | K.far c} from hfar)]
      unfold probPot
      simp

/-- The mass of the far set under the descent's law: at most `3/16` (three Markov bounds). -/
lemma measure_far_le {N : NoiseSeq} (hN : N ∈ noiseN3) :
    K.D.olawN N K.φ (K.i, 0) {c | K.far c} ≤ ENNReal.ofReal (3 / 16) :=
  measure_markov_three_le (K.D.olawN N K.φ (K.i, 0)) K.continuous_M K.continuous_gM.norm K.η_pos K.Δ_pos
    K.hA.gLo_ge K.hA.one_lt_vTest K.hA.markov K.hA.dMean_ge K.hA.dTest_ge (K.hDg N hN) (K.hDl N hN) (K.hDd N hN)

/-- One round of the failure potential. -/
theorem round_prob_le (j : ℕ) (hj : j < K.O.m1) {N : NoiseSeq} (hN : N ∈ noiseN3) (y : OState ι E) :
    (originRound K.O K.A K.hfr K.D).ecostN N K.φ (fun _ => 0) y +
        ∫⁻ y', K.probPot (j + 1) y' ∂((originRound K.O K.A K.hfr K.D).olawN N K.φ y) ≤ K.probPot j y := by
  classical
  obtain ⟨i', o, fd⟩ := y
  by_cases hi : i' = K.i
  swap
  · have : K.probPot j (i', o, fd) = ⊤ := by simp [probPot, hi]
    rw [this]; exact le_top
  subst hi
  set P := ENNReal.ofReal (K.potNf (K.O.m1 - (j + 1)))
  cases fd with
  | true =>
    have hupd : ∀ c vs gs, originUpd K.O K.A ((((K.i, o, true), c), vs), gs) = (K.i, o, true) := by
      intro c vs gs; simp [originUpd]
    refine (originRound_pot_le K.O K.A K.hfr K.D K.hφ measurable_const (K.i, o, true)
      (Ψ' := K.probPot (j + 1)) (B2 := fun _ => K.probPot (j + 1) (K.i, o, true))
      (B1 := fun _ => K.probPot (j + 1) (K.i, o, true)) (fun N' _ c vs => ?_) (fun N' _ c => ?_) hN).trans ?_
    · rw [ecostN_zero_bill, zero_add]
      simp only [hupd, lintegral_const, measure_univ, mul_one, le_refl]
    · rw [ecostN_zero_bill, zero_add]
      simp only [lintegral_const, measure_univ, mul_one, le_refl]
    · rw [ecostN_zero_bill, zero_add]
      simp only [lintegral_const, measure_univ, mul_one]
      simp [probPot]
  | false =>
    refine (originRound_pot_le K.O K.A K.hfr K.D K.hφ measurable_const (K.i, o, false)
      (Ψ' := K.probPot (j + 1))
      (B2 := fun p => ENNReal.ofReal K.ε + ({vs : ℝ | K.devV p.1.2 vs}.indicator 1 p.2 +
        {c : E | K.far c}.indicator (fun _ => P) p.1.2))
      (B1 := fun p => 2 * ENNReal.ofReal K.ε + {c : E | K.far c}.indicator (fun _ => P) p.2)
      (fun N' hN' c vs => ?_) (fun N' hN' c => ?_) hN).trans ?_
    · rw [ecostN_zero_bill, zero_add]
      have hG := olawN_gradTest_dev_le K.O.J K.O.Ng K.O.n K.Ng_pos K.hn K.hO.pos_n K.hfr
        (ix := fun p : (OState ι E × E) × ℝ => p.1.1.1) (measurable_fst.comp (measurable_fst.comp measurable_fst))
        (cx := fun p => p.1.2) (measurable_snd.comp measurable_fst) K.Λ_nonneg K.c0_ok K.hφ hN'
        (((K.i, o, false), c), vs) K.hlip
      calc ∫⁻ gs, K.probPot (j + 1) (originUpd K.O K.A ((((K.i, o, false), c), vs), gs))
            ∂((roundGrad K.O K.hfr).olawN N' K.φ (((K.i, o, false), c), vs))
          ≤ ∫⁻ gs, ({gs : ℝ | K.devG c gs}.indicator 1 gs + ({vs : ℝ | K.devV c vs}.indicator 1 vs +
              {c : E | K.far c}.indicator (fun _ => P) c))
            ∂((roundGrad K.O K.hfr).olawN N' K.φ (((K.i, o, false), c), vs)) :=
            lintegral_mono fun gs => K.probPot_upd_le j o c vs gs
        _ = (roundGrad K.O K.hfr).olawN N' K.φ (((K.i, o, false), c), vs) {gs : ℝ | K.devG c gs} +
              ({vs : ℝ | K.devV c vs}.indicator 1 vs + {c : E | K.far c}.indicator (fun _ => P) c) := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_indicator_one (K.measurableSet_devG c)]
        _ ≤ _ := add_le_add hG le_rfl
    · rw [ecostN_zero_bill, zero_add]
      have hV := olawN_valTest_dev_le K.O.J K.O.Nv K.Nv_pos K.hfr
        (ix := fun p : OState ι E × E => p.1.1) (measurable_fst.comp measurable_fst)
        (cx := fun p => p.2) measurable_snd K.Λ_nonneg K.hO.vVar_ge K.hφ hN' ((K.i, o, false), c) K.hlip
      have hsub : {vs : ℝ | K.devV c vs} ⊆ {s | 2 * Real.sqrt (K.O.vVar / K.O.Nv) <
          |s - (smoothed (fun y => K.φ (K.fr K.i y)) (1 / 2) c - smoothed (fun y => K.φ (K.fr K.i y)) (1 / 2) 0)|} :=
        fun vs hvs => lt_of_le_of_lt K.valRad hvs
      calc ∫⁻ vs, (ENNReal.ofReal K.ε + ({vs : ℝ | K.devV c vs}.indicator 1 vs +
              {c : E | K.far c}.indicator (fun _ => P) c)) ∂((roundVal K.O K.hfr).olawN N' K.φ ((K.i, o, false), c))
          = ENNReal.ofReal K.ε + ((roundVal K.O K.hfr).olawN N' K.φ ((K.i, o, false), c) {vs : ℝ | K.devV c vs} +
              {c : E | K.far c}.indicator (fun _ => P) c) := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_indicator_one (K.measurableSet_devV c)]
        _ ≤ ENNReal.ofReal K.ε + (ENNReal.ofReal K.ε + {c : E | K.far c}.indicator (fun _ => P) c) :=
            add_le_add le_rfl (add_le_add ((measure_mono hsub).trans hV) le_rfl)
        _ = 2 * ENNReal.ofReal K.ε + {c : E | K.far c}.indicator (fun _ => P) c := by ring
    · rw [ecostN_zero_bill, zero_add, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_indicator_const K.measurableSet_far]
      have hfar := K.measure_far_le hN
      have hr : K.O.m1 - j = K.O.m1 - (j + 1) + 1 := by omega
      have hstep := K.potNf_step (K.O.m1 - (j + 1))
      rw [← hr] at hstep
      have hPn := K.potNf_nonneg (K.O.m1 - (j + 1))
      calc 2 * ENNReal.ofReal K.ε + P * K.D.olawN N K.φ (K.i, 0) {c | K.far c}
          ≤ 2 * ENNReal.ofReal K.ε + P * ENNReal.ofReal (3 / 16) := by gcongr
        _ = ENNReal.ofReal (2 * K.ε + 3 / 16 * K.potNf (K.O.m1 - (j + 1))) := by
            rw [ENNReal.ofReal_add (by have := K.ε_nonneg; positivity) (by positivity),
              ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num), mul_comm P]
            simp [P]
        _ ≤ ENNReal.ofReal (K.potNf (K.O.m1 - j)) := ENNReal.ofReal_le_ofReal hstep
        _ = K.probPot j (K.i, o, false) := by simp [probPot]

/-- The price of one round: `G C₁ h (2 dMean (S + 1) T⋆ + 4 J N_g dMean + J N_v (dMean + 1))`. -/
noncomputable def B : ℝ :=
  K.O.G * K.Δ * (2 * K.A.dMean * (K.O.S + 1) * K.O.Tst + 4 * K.O.J * K.O.Ng * K.A.dMean +
    K.O.J * K.O.Nv * (K.A.dMean + 1))

open Classical in
/-- The bill potential after `j` rounds, gated by the input. -/
noncomputable def billPot (j : ℕ) (y : OState ι E) : ℝ≥0∞ :=
  if y.1 = K.i then ((K.O.m1 - j : ℕ) : ℝ≥0∞) * ENNReal.ofReal K.B else ⊤

lemma originUpd_fst (q : ((OState ι E × E) × ℝ) × ℝ) : (originUpd K.O K.A q).1 = q.1.1.1.1 := by
  unfold originUpd
  split_ifs <;> rfl

lemma measurable_ofReal_M (a : ℝ) : Measurable fun c : E => ENNReal.ofReal (a * (K.M c - K.fstar)) :=
  (measurable_const.mul (K.continuous_M.measurable.sub measurable_const)).ennreal_ofReal

/-- The mean of `ofReal (a (M - f⋆))` over the descent's output: at most `ofReal (a 1.03 Δ)`. -/
lemma lintegral_ofReal_M_le {a : ℝ} (ha : 0 ≤ a) {N : NoiseSeq} (hN : N ∈ noiseN3) :
    ∫⁻ c, ENNReal.ofReal (a * (K.M c - K.fstar)) ∂(K.D.olawN N K.φ (K.i, 0)) ≤
      ENNReal.ofReal (a * (103 / 100 * K.Δ)) := by
  simp_rw [ENNReal.ofReal_mul ha]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  exact K.hDl N hN

/-- One round of the bill potential. -/
theorem round_bill_le (j : ℕ) (hj : j < K.O.m1) {N : NoiseSeq} (hN : N ∈ noiseN3) (y : OState ι E) :
    (originRound K.O K.A K.hfr K.D).ecostN N K.φ K.b y +
        ∫⁻ y', K.billPot (j + 1) y' ∂((originRound K.O K.A K.hfr K.D).olawN N K.φ y) ≤ K.billPot j y := by
  classical
  obtain ⟨i', o, fd⟩ := y
  by_cases hi : i' = K.i
  swap
  · have : K.billPot j (i', o, fd) = ⊤ := by simp [billPot, hi]
    rw [this]; exact le_top
  subst hi
  set Kp := ((K.O.m1 - (j + 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal K.B
  have hG := K.hO.pos_G.le
  have hL := K.Λ_nonneg
  have hpot : ∀ q : ((OState ι E × E) × ℝ) × ℝ, q.1.1.1.1 = K.i → K.billPot (j + 1) (originUpd K.O K.A q) = Kp := by
    intro q hq
    have h1 : (originUpd K.O K.A q).1 = K.i := (K.originUpd_fst q).trans hq
    simp only [billPot, h1, ↓reduceIte]
    rfl
  refine (originRound_pot_le K.O K.A K.hfr K.D K.hφ K.hb (K.i, o, fd) (Ψ' := K.billPot (j + 1))
    (B2 := fun p => ENNReal.ofReal (4 * K.O.J * K.O.Ng * (K.O.G * (K.M p.1.2 - K.fstar))) + Kp)
    (B1 := fun p => ENNReal.ofReal (K.O.J * K.O.Nv * (K.O.G * (K.M p.2 - K.fstar))) +
      ENNReal.ofReal (K.O.J * K.O.Nv * (K.O.G * (K.M 0 - K.fstar))) +
      (ENNReal.ofReal (4 * K.O.J * K.O.Ng * (K.O.G * (K.M p.2 - K.fstar))) + Kp))
    (fun N' hN' c vs => ?_) (fun N' hN' c => ?_) hN).trans ?_
  · have hgr := ecostN_gradTest_le K.O.J K.O.Ng K.hfr (ix := fun p : (OState ι E × E) × ℝ => p.1.1.1)
      (measurable_fst.comp (measurable_fst.comp measurable_fst)) (cx := fun p => p.1.2)
      (measurable_snd.comp measurable_fst) hL hG N' K.φ K.hb (((K.i, o, fd), c), vs) K.hlip K.hlow K.hbill
    have hint : ∫⁻ gs, K.billPot (j + 1) (originUpd K.O K.A ((((K.i, o, fd), c), vs), gs))
        ∂((roundGrad K.O K.hfr).olawN N' K.φ (((K.i, o, fd), c), vs)) = Kp := by
      have hc : ∀ gs, K.billPot (j + 1) (originUpd K.O K.A ((((K.i, o, fd), c), vs), gs)) = Kp :=
        fun gs => hpot _ rfl
      simp_rw [hc]
      rw [lintegral_const, measure_univ, mul_one]
    rw [hint]
    exact add_le_add hgr le_rfl
  · have hva := ecostN_valTest_le K.O.J K.O.Nv K.hfr (ix := fun p : OState ι E × E => p.1.1)
      (measurable_fst.comp measurable_fst) (cx := fun p => p.2) measurable_snd hL hG N' K.φ K.hb
      ((K.i, o, fd), c) K.hlip K.hlow K.hbill
    dsimp only
    rw [lintegral_const, measure_univ, mul_one]
    exact add_le_add hva le_rfl
  · -- the descent's bill and the means over its output
    have hD := K.hDb N hN
    have hJNv : 0 ≤ (K.O.J : ℝ) * K.O.Nv * K.O.G := by positivity
    have hJNg : 0 ≤ 4 * (K.O.J : ℝ) * K.O.Ng * K.O.G := by positivity
    have e1 : ∀ c : E, ENNReal.ofReal (K.O.J * K.O.Nv * (K.O.G * (K.M c - K.fstar))) =
        ENNReal.ofReal (K.O.J * K.O.Nv * K.O.G * (K.M c - K.fstar)) := fun c => by ring_nf
    have e2 : ∀ c : E, ENNReal.ofReal (4 * K.O.J * K.O.Ng * (K.O.G * (K.M c - K.fstar))) =
        ENNReal.ofReal (4 * K.O.J * K.O.Ng * K.O.G * (K.M c - K.fstar)) := fun c => by ring_nf
    simp_rw [e1, e2]
    have hA := K.measurable_ofReal_M ((K.O.J : ℝ) * K.O.Nv * K.O.G)
    rw [lintegral_add_left (f := fun c => ENNReal.ofReal ((K.O.J : ℝ) * K.O.Nv * K.O.G * (K.M c - K.fstar)) +
        ENNReal.ofReal ((K.O.J : ℝ) * K.O.Nv * K.O.G * (K.M 0 - K.fstar))) (hA.add measurable_const),
      lintegral_add_left hA, lintegral_const, measure_univ, mul_one,
      lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    have h1 := K.lintegral_ofReal_M_le hJNv hN
    have h2 := K.lintegral_ofReal_M_le hJNg hN
    have hM0 := K.M0_le
    have hM0' := sub_nonneg.2 (K.le_M 0)
    have hΔ := K.Δ_pos
    have hdM := K.hA.dMean_ge
    set x1 := 2 * K.O.G * (103 / 100 * (K.O.S + 1) * K.O.Tst * (K.O.C1 * K.O.h))
    set x2 := (K.O.J : ℝ) * K.O.Nv * K.O.G * (103 / 100 * K.Δ)
    set x3 := (K.O.J : ℝ) * K.O.Nv * K.O.G * (K.M 0 - K.fstar)
    set x4 := 4 * (K.O.J : ℝ) * K.O.Ng * K.O.G * (103 / 100 * K.Δ)
    have hx1 : 0 ≤ x1 := mul_nonneg (mul_nonneg (by norm_num) hG) (mul_nonneg (by positivity) K.Δ_pos.le)
    have hx2 : 0 ≤ x2 := mul_nonneg hJNv (mul_nonneg (by norm_num) K.Δ_pos.le)
    have hx3 : 0 ≤ x3 := mul_nonneg hJNv hM0'
    have hx4 : 0 ≤ x4 := mul_nonneg hJNg (mul_nonneg (by norm_num) K.Δ_pos.le)
    have hsum : x1 + x2 + x3 + x4 ≤ K.B := by
      have hS : (0 : ℝ) ≤ (K.O.S + 1) * K.O.Tst := by positivity
      have hGΔ : 0 ≤ K.O.G * K.Δ := by positivity
      have hJ1 : (0 : ℝ) ≤ K.O.J * K.O.Nv := by positivity
      have hJ2 : (0 : ℝ) ≤ K.O.J * K.O.Ng := by positivity
      have k1 : x1 ≤ 2 * K.A.dMean * (K.O.S + 1) * K.O.Tst * (K.O.G * K.Δ) := by
        have : x1 = 2 * (103 / 100) * ((K.O.S + 1) * K.O.Tst) * (K.O.G * K.Δ) := by simp only [x1, Δ]; ring
        rw [this]
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdM hS) hGΔ
        nlinarith
      have k2 : x2 ≤ K.O.J * K.O.Nv * K.A.dMean * (K.O.G * K.Δ) := by
        have : x2 = 103 / 100 * (K.O.J * K.O.Nv) * (K.O.G * K.Δ) := by simp only [x2]; ring
        rw [this]
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdM hJ1) hGΔ
        nlinarith
      have k3 : x3 ≤ K.O.J * K.O.Nv * (K.O.G * K.Δ) := by
        have h3 : x3 = (K.O.J * K.O.Nv) * (K.O.G * (K.M 0 - K.fstar)) := by simp only [x3]; ring
        rw [h3]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM0 hG) hJ1
      have k4 : x4 ≤ 4 * K.O.J * K.O.Ng * K.A.dMean * (K.O.G * K.Δ) := by
        have : x4 = 4 * (103 / 100) * (K.O.J * K.O.Ng) * (K.O.G * K.Δ) := by simp only [x4]; ring
        rw [this]
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdM hJ2) hGΔ
        nlinarith
      have hB : K.B = 2 * K.A.dMean * (K.O.S + 1) * K.O.Tst * (K.O.G * K.Δ) +
          4 * K.O.J * K.O.Ng * K.A.dMean * (K.O.G * K.Δ) + K.O.J * K.O.Nv * K.A.dMean * (K.O.G * K.Δ) +
          K.O.J * K.O.Nv * (K.O.G * K.Δ) := by unfold B; ring
      rw [hB]
      linarith
    have hj' : K.O.m1 - j = K.O.m1 - (j + 1) + 1 := by omega
    calc K.D.ecostN N K.φ K.b (K.i, 0) + (∫⁻ c, ENNReal.ofReal (K.O.J * K.O.Nv * K.O.G * (K.M c - K.fstar))
            ∂(K.D.olawN N K.φ (K.i, 0)) + ENNReal.ofReal x3 + (∫⁻ c, ENNReal.ofReal (4 * K.O.J * K.O.Ng * K.O.G *
            (K.M c - K.fstar)) ∂(K.D.olawN N K.φ (K.i, 0)) + Kp))
        ≤ ENNReal.ofReal x1 + (ENNReal.ofReal x2 + ENNReal.ofReal x3 + (ENNReal.ofReal x4 + Kp)) := by
          gcongr
      _ = ENNReal.ofReal (x1 + x2 + x3 + x4) + Kp := by
          rw [ENNReal.ofReal_add (by positivity) hx4, ENNReal.ofReal_add (by positivity) hx3,
            ENNReal.ofReal_add hx1 hx2]
          ring
      _ ≤ ENNReal.ofReal K.B + Kp := by gcongr
      _ = K.billPot j (K.i, o, fd) := by
          simp only [billPot, ↓reduceIte, Kp, hj']
          push_cast
          ring

/-! ### The three bounds of the output -/

lemma measurableSet_event : MeasurableSet {p : E × Bool | OriginEvent K.O K.A K.ψ K.fstar p} := by
  unfold OriginEvent
  refine (measurable_snd (measurableSet_singleton false)).inter
    ((measurableSet_le (K.continuous_gM.norm.measurable.comp measurable_fst) measurable_const).inter
      ((measurableSet_le ((K.continuous_M.measurable.comp measurable_fst).sub measurable_const) measurable_const).inter
        (measurableSet_le measurable_fst.norm measurable_const)))

/-- The output's law on a measurable set: the law of the last state on its preimage. -/
lemma olawN_originHP_apply (N : NoiseSeq) {S : Set (E × Bool)} (hS : MeasurableSet S) :
    (originHP K.O K.A K.hfr K.D).olawN N K.φ K.i S =
      (seqM (fun _ => originRound K.O K.A K.hfr K.D) K.O.m1).olawN N K.φ (K.i, 0, false)
        (originOut K.O K.A ⁻¹' S) := by
  simp only [originHP, olawN_comap]
  exact olawN_andThen_pure K.hφ _ (measurable_originOut K.O K.A) _ hS

/-- The failure potential after the last round bounds the bad event of the output. -/
lemma indicator_le_probPot (y : OState ι E) :
    (originOut K.O K.A ⁻¹' {p | ¬ OriginEvent K.O K.A K.ψ K.fstar p}).indicator 1 y ≤ K.probPot K.O.m1 y := by
  classical
  by_cases hy : y ∈ originOut K.O K.A ⁻¹' {p | ¬ OriginEvent K.O K.A K.ψ K.fstar p}
  swap
  · rw [Set.indicator_of_notMem hy]; exact zero_le
  rw [Set.indicator_of_mem hy, Pi.one_apply]
  obtain ⟨i', o, fd⟩ := y
  by_cases hi : i' = K.i
  swap
  · simp [probPot, hi]
  subst hi
  cases fd with
  | false => simp [probPot, potNf]
  | true =>
    by_cases hg : K.good o
    · exfalso
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hy
      apply hy
      have hout : originOut K.O K.A (K.i, o, true) = (o, false) := by
        unfold originOut
        split_ifs with h
        · rfl
        · exact absurd ⟨rfl, hg.2.2⟩ h
      rw [hout]
      exact ⟨rfl, hg.1, hg.2.1, hg.2.2⟩
    · simp [probPot, hg]

/-- (a) The bad event of the output has probability at most `δ_o`. -/
theorem prob_le {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (originHP K.O K.A K.hfr K.D).olawN N K.φ K.i {p | ¬ OriginEvent K.O K.A K.ψ K.fstar p} ≤
      ENNReal.ofReal K.O.δo := by
  have hS : MeasurableSet {p : E × Bool | ¬ OriginEvent K.O K.A K.ψ K.fstar p} := K.measurableSet_event.compl
  rw [K.olawN_originHP_apply N hS]
  have hpot := seqM_pot_le shiftClosed_noiseN3 K.hφ measurable_const (fun _ => originRound K.O K.A K.hfr K.D)
    (Ψ := K.probPot) 0 hN ((K.i, 0, false) : OState ι E) K.O.m1
    (fun j _ hj N' hN' y => K.round_prob_le j (by omega) hN' y)
  rw [zero_add] at hpot
  have h0 : (seqM (fun _ => originRound K.O K.A K.hfr K.D) 0).ecostN N K.φ (fun _ => 0) ((K.i, 0, false) : OState ι E) +
      ∫⁻ y, K.probPot 0 y ∂((seqM (fun _ => originRound K.O K.A K.hfr K.D) 0).olawN N K.φ (K.i, 0, false)) ≤
      K.probPot 0 (K.i, 0, false) := by
    simp only [seqM, ecostN_pure, olawN_pure, id, zero_add]
    exact BcoDim.Lib.Descent.lintegral_dirac_le' _ _
  have hP0 : K.probPot 0 ((K.i, 0, false) : OState ι E) ≤ ENNReal.ofReal K.O.δo := by
    simp only [probPot, ↓reduceIte, Nat.sub_zero, Bool.false_eq_true]
    exact ENNReal.ofReal_le_ofReal K.potNf_m1_le
  have hmeas : MeasurableSet (originOut K.O K.A ⁻¹' {p | ¬ OriginEvent K.O K.A K.ψ K.fstar p}) :=
    measurable_originOut (ι := ι) K.O K.A K.measurableSet_event.compl
  rw [← lintegral_indicator_one hmeas]
  calc ∫⁻ y, (originOut K.O K.A ⁻¹' {p | ¬ OriginEvent K.O K.A K.ψ K.fstar p}).indicator 1 y
        ∂((seqM (fun _ => originRound K.O K.A K.hfr K.D) K.O.m1).olawN N K.φ (K.i, 0, false))
      ≤ ∫⁻ y, K.probPot K.O.m1 y
        ∂((seqM (fun _ => originRound K.O K.A K.hfr K.D) K.O.m1).olawN N K.φ (K.i, 0, false)) :=
        lintegral_mono fun y => K.indicator_le_probPot y
    _ ≤ _ := le_add_self.trans hpot
    _ ≤ _ := h0
    _ ≤ _ := hP0

/-- (b) On every path: the distance at most `dTest C₁ h/η`, the level at most `C₁ h + Λ ‖o‖`, a flag returns `0`. -/
theorem path_ae (N : NoiseSeq) :
    ∀ᵐ p ∂((originHP K.O K.A K.hfr K.D).olawN N K.φ K.i), ‖p.1‖ ≤ K.A.dTest * (K.O.C1 * K.O.h) / K.O.η ∧
      K.M p.1 - K.fstar ≤ K.O.C1 * K.O.h + K.O.Λ * ‖p.1‖ ∧ (p.2 = true → p.1 = 0) := by
  have hS : MeasurableSet {p : E × Bool | ‖p.1‖ ≤ K.A.dTest * (K.O.C1 * K.O.h) / K.O.η ∧
      K.M p.1 - K.fstar ≤ K.O.C1 * K.O.h + K.O.Λ * ‖p.1‖ ∧ (p.2 = true → p.1 = 0)} :=
    (measurableSet_le measurable_fst.norm measurable_const).inter
      ((measurableSet_le ((K.continuous_M.measurable.comp measurable_fst).sub measurable_const)
        (measurable_const.add (measurable_fst.norm.const_mul _))).inter
        (MeasurableSet.imp (measurable_snd (measurableSet_singleton true))
          (measurable_fst (measurableSet_singleton 0))))
  have hS' : MeasurableSet {p : E × Bool | ¬ (‖p.1‖ ≤ K.A.dTest * (K.O.C1 * K.O.h) / K.O.η ∧
      K.M p.1 - K.fstar ≤ K.O.C1 * K.O.h + K.O.Λ * ‖p.1‖ ∧ (p.2 = true → p.1 = 0))} := hS.compl
  rw [ae_iff, K.olawN_originHP_apply N hS']
  have hempty : originOut (ι := ι) K.O K.A ⁻¹' {p : E × Bool | ¬ (‖p.1‖ ≤ K.A.dTest * (K.O.C1 * K.O.h) / K.O.η ∧
      K.M p.1 - K.fstar ≤ K.O.C1 * K.O.h + K.O.Λ * ‖p.1‖ ∧ (p.2 = true → p.1 = 0))} = ∅ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_not]
    have hM0 := K.M0_le
    unfold originOut
    split_ifs with h
    · refine ⟨h.2, ?_, fun h' => absurd h' (by simp)⟩
      have := K.lip_M y.2.1 0
      rw [sub_zero] at this
      have := (abs_le.1 this).2
      unfold Δ at hM0
      linarith
    · refine ⟨by rw [norm_zero]; exact K.R_nonneg, ?_, fun _ => rfl⟩
      rw [norm_zero, mul_zero, add_zero]
      exact hM0
  rw [hempty, measure_empty]

/-- (c) The mean bill: `m₁` rounds at the price `B` each. -/
theorem bill_le {N : NoiseSeq} (hN : N ∈ noiseN3) :
    (originHP K.O K.A K.hfr K.D).ecostN N K.φ K.b K.i ≤ ENNReal.ofReal (K.O.m1 * K.B) := by
  simp only [originHP, ecostN_comap]
  rw [ecostN_andThen_pure K.hφ K.hb]
  have hpot := seqM_pot_le shiftClosed_noiseN3 K.hφ K.hb (fun _ => originRound K.O K.A K.hfr K.D)
    (Ψ := K.billPot) 0 hN ((K.i, 0, false) : OState ι E) K.O.m1
    (fun j _ hj N' hN' y => K.round_bill_le j (by omega) hN' y)
  rw [zero_add] at hpot
  have h0 : (seqM (fun _ => originRound K.O K.A K.hfr K.D) 0).ecostN N K.φ K.b ((K.i, 0, false) : OState ι E) +
      ∫⁻ y, K.billPot 0 y ∂((seqM (fun _ => originRound K.O K.A K.hfr K.D) 0).olawN N K.φ (K.i, 0, false)) ≤
      K.billPot 0 (K.i, 0, false) := by
    simp only [seqM, ecostN_pure, olawN_pure, id, zero_add]
    exact BcoDim.Lib.Descent.lintegral_dirac_le' _ _
  have hB0 : K.billPot 0 ((K.i, 0, false) : OState ι E) = ENNReal.ofReal (K.O.m1 * K.B) := by
    simp only [billPot, ↓reduceIte, Nat.sub_zero]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  calc _ ≤ _ := le_self_add
    _ ≤ _ := hpot
    _ ≤ _ := h0
    _ = _ := hB0

end OSetting

end BcoDim.Origin

namespace BcoDim.Origin

/-- The origin with high probability as a machine. -/
theorem exists_originHP_machine : OriginHPSpecN := by
  intro X ι E _ _ _ _ _ _ _ _ O A fr hfr hO hA hvVar hvN hn
  have hΔ : 0 < O.C1 * O.h := mul_pos hO.C1_pos hO.h_pos
  have hlam : 0 < O.lamD := by
    rw [hO.lamD_eq]
    have := hO.η_pos
    positivity
  have hT : 1 ≤ O.Tst := by
    have h := hO.Tst_ge
    have h1 : (0 : ℝ) ≤ 2304 * (O.S : ℝ) ^ 2 * (O.σ2 / O.η ^ 2) * Real.log (1 + O.Tst) := by
      have hσ : 0 ≤ O.σ2 := le_trans (mul_nonneg (Nat.cast_nonneg _) (le_trans (by positivity)
        (le_trans (by nlinarith [hO.v2_ge] : (0 : ℝ) ≤ 4 * O.v2) hO.c0_ge))) hO.σ2_ge
      have := Real.log_nonneg (by have : (0 : ℝ) ≤ O.Tst := Nat.cast_nonneg _; linarith : (1 : ℝ) ≤ 1 + O.Tst)
      positivity
    have h2 : (0 : ℝ) ≤ 23168 * (O.S : ℝ) ^ 2 * (O.β * (O.C1 * O.h) / O.η ^ 2) := by
      have hβ : 0 ≤ O.β := hlam.le.trans hO.lamD_le
      have := hO.η_pos
      positivity
    have : (1 : ℝ) ≤ O.Tst := by linarith
    exact_mod_cast this
  obtain ⟨D, hDbound, hD⟩ := BcoDim.Lib.exists_descent_machine X ι E (estRead fr hfr (1 / 2)) O.lamD O.β O.S
    O.Tst hlam hT
  refine ⟨originHP O A hfr D, ?_, ?_⟩
  · rw [originHP_bound]
    rw [estRead_bound] at hDbound
    apply Nat.mul_le_mul_left
    nlinarith [hDbound]
  intro φ b adm fstar hφ hb hconv hlip hlow hlev hbill N hN i hi
  have hL := hO.Λ_nonneg
  have hG := hO.pos_G.le
  -- the descent's hypotheses at every admissible input
  have hc0 : (2 + 10 * (1 / 2 : ℝ) ^ 2 * O.Λ ^ 2) / (1 / 2) ^ 2 ≤ O.c0 := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith [hO.v2_ge, hO.c0_ge]
  have hσ2 : 0 ≤ O.σ2 := le_trans (mul_nonneg (Nat.cast_nonneg _) (le_trans (by positivity) hc0)) hO.σ2_ge
  have hDi := hD φ b noiseN3 adm (fun k => smoothed (fun x => φ (fr k x)) (1 / 2))
    (fun k => steinGrad (fun x => φ (fr k x)) (1 / 2)) fstar O.η (O.C1 * O.h) O.σ2 (2 * O.G) hφ hb
    shiftClosed_noiseN3 hO.η_pos hΔ hO.lamD_eq hO.lamD_le hO.S_ge.1 hO.S_ge.2 hσ2 (by positivity) hO.Tst_ge
    (fun k hk x y => convex_ineq (convexOn_smoothed hL (hlip k hk) (hconv k hk) (1 / 2))
      (fun z => hasGradientAt_smoothed hL (hlip k hk) (by norm_num) z) x y)
    (fun k hk x y => by
      have h := smoothed_le_add_inner_add_sq E (fun x => φ (fr k x)) O.Λ (1 / 2) hL (by norm_num) (hlip k hk) x y
      refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
      have := hO.hess
      linarith)
    (fun k hk x => le_smoothed_of_le hL (hlip k hk) (hlow k hk) _ x)
    (fun N' hN' k hk z => (estRead_moments memLp_estVal_and_integral_eq integral_inner_estVal_sub_sq_le
      integral_norm_sq_le_finrank_mul hfr hL (by norm_num : (0 : ℝ) < 1 / 2) hφ hN' k (hlip k hk) z).1)
    (fun N' hN' k hk z => (estRead_moments memLp_estVal_and_integral_eq integral_inner_estVal_sub_sq_le
      integral_norm_sq_le_finrank_mul hfr hL (by norm_num : (0 : ℝ) < 1 / 2) hφ hN' k (hlip k hk) z).2.1)
    (fun N' hN' k hk z => by
      refine (estRead_moments memLp_estVal_and_integral_eq integral_inner_estVal_sub_sq_le
        integral_norm_sq_le_finrank_mul hfr hL (by norm_num : (0 : ℝ) < 1 / 2) hφ hN' k (hlip k hk) z).2.2.2.trans ?_
      rw [hn]
      exact (mul_le_mul_of_nonneg_left hc0 (Nat.cast_nonneg _)).trans hO.σ2_ge)
    (fun N' _ k hk z => by
      have h := ecostN_estRead_le hfr hL hG hb N' k (hlip k hk) (hlow k hk) (hbill k hk) z (s := 1 / 2)
      rwa [← mul_assoc] at h)
  have h0 : smoothed (fun x => φ (fr i x)) (1 / 2) 0 - fstar i ≤ O.C1 * O.h := by
    have h := smoothed_le_smoothed_of_le E (fun x => φ (fr i x)) O.Λ (1 / 2) 1 hL (hlip i hi) (hconv i hi)
      (by norm_num) (by norm_num) 0
    linarith [hlev i hi]
  let K : OSetting X ι E :=
    { O := O, A := A, fr := fr, hfr := hfr, D := D, φ := φ, b := b, fstar := fstar i, i := i, hO := hO, hA := hA,
      hvVar := hvVar, hvN := hvN, hn := hn, hφ := hφ, hb := hb, hconv := hconv i hi, hlip := hlip i hi,
      hlow := hlow i hi, hlev := hlev i hi, hbill := hbill i hi,
      hDg := fun N' hN' => (hDi N' hN' i hi 0 h0).1,
      hDl := fun N' hN' => (hDi N' hN' i hi 0 h0).2.1,
      hDd := fun N' hN' => by simpa only [sub_zero] using (hDi N' hN' i hi 0 h0).2.2.1,
      hDb := fun N' hN' => (hDi N' hN' i hi 0 h0).2.2.2 }
  refine ⟨K.prob_le hN, K.path_ae N, ?_⟩
  refine (K.bill_le hN).trans (le_of_eq ?_)
  congr 1
  simp only [OSetting.B, OSetting.Δ, K]
  ring

end BcoDim.Origin
