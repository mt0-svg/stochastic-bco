/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.Near.Potential
public import BcoDim.Lib.Bandit.Octave

@[expose] public section

/-!
# The near stage: the octave price is at most `2·10⁷ D²/G²`

The near stage at scale `G` (`nearStage (nearPar D G) (nearN D G)`) ignores the supplied centre, runs
`N = ⌈(320 D/G)²⌉` iterations of `nearStep` from `(0, 0, 0)` with `σ = G/(80 √D)`, `m = ⌈512/G²⌉` reads per point
and `η = 1/(5 D √N)`, and outputs the mean iterate. Summing the potential of `nearStep_potential` over the
iterations (`Machine.iter_potentialN`), with the start at distance at most `1` from a minimiser `x°`:

`(η/(2m)) bill + η N E (h(ȳ_N) - h(x°) + ε) ≤ 1 + N (η² B² + 2ηε)`,

the counter of the state being `N` almost surely (`Machine.olawN_iter_counter`). With `ε = G/32` and `B² ≤ 25 D²`
the right side is at most `η N (3G/32)`: the mean excess is at most `3G/32`, the output has excess at most `G/2` with
probability at least `13/16` (Markov), and the bill is at most `3 m N G/16`, so that `G` times the bill is at most
`2·10⁷ D²/G²` (`octavePriceN_le_near`), under every noise sequence of the class N3. The stage is projected SGD on
the Gaussian smoothing with the two-point estimate of Nesterov and Spokoiny (Found. Comput. Math. 17 (2017)).
-/

open MeasureTheory ProbabilityTheory Metric
open scoped NNReal

namespace BcoDim.Lib.Bandit

namespace Machine

variable {X : Type} [MeasurableSpace X] [Inhabited X] {Y : Type} [MeasurableSpace Y] {ℓ : X → ℝ}
  (R : Machine X Y Y)

/-- A counter that every run raises by one almost surely, under every noise sequence, is raised by `m` over `m`
runs, almost surely. -/
theorem olawN_iter_counter (hℓ : Measurable ℓ) {κ : Y → ℕ} (hκ : Measurable κ)
    (hR : ∀ Q y, R.olawN Q ℓ y {y' | κ y' ≠ κ y + 1} = 0) :
    ∀ m Q y, (iter R m).olawN Q ℓ y {y' | κ y' ≠ κ y + m} = 0 := by
  have hA : ∀ n : ℕ, MeasurableSet {y' : Y | κ y' ≠ n} := fun n => (hκ (measurableSet_singleton n)).compl
  intro m
  induction m with
  | zero =>
    intro Q y
    rw [olawN_iter_zero, Measure.dirac_apply' _ (hA _)]
    simp
  | succ m ih =>
    intro Q y
    have hg : Measurable ({y' : Y | κ y' ≠ κ y + 1}.indicator (1 : Y → ENNReal)) :=
      measurable_one.indicator (hA _)
    have h2 : ∀ Q' ∈ (Set.univ : Set NoiseSeq), ∀ y', (iter R m).olawN Q' ℓ y' {y'' | κ y'' ≠ κ y + (m + 1)} ≤
        {y' : Y | κ y' ≠ κ y + 1}.indicator 1 y' := by
      intro Q' _ y'
      by_cases h : κ y' = κ y + 1
      · have hs : {y'' | κ y'' ≠ κ y + (m + 1)} = {y'' | κ y'' ≠ κ y' + m} := by
          ext y''
          simp only [Set.mem_ofPred_eq, h]
          constructor <;> intro h' <;> omega
        rw [hs, ih Q' y']
        exact zero_le
      · rw [Set.indicator_of_mem (show y' ∈ {y' : Y | κ y' ≠ κ y + 1} from h)]
        exact prob_le_one
    refine le_antisymm ?_ zero_le
    calc (iter R (m + 1)).olawN Q ℓ y {y' | κ y' ≠ κ y + (m + 1)}
        ≤ ∫⁻ y', {y' : Y | κ y' ≠ κ y + 1}.indicator 1 y' ∂(R.olawN Q ℓ y) :=
          olawN_andThen_apply_le R (iter R m) shiftClosed_univ hℓ y (hA _) hg h2 (Set.mem_univ Q)
      _ = 0 := by rw [lintegral_indicator_one (hA _)]; exact hR Q y

end Machine

variable {D : ℕ}

/-- An iteration raises the counter by one, under every noise sequence. -/
lemma nearStep_counter (P : NearPar) {ℓ : Euc D → ℝ} (hℓ : Measurable ℓ) (Q : NoiseSeq) (s : NState D) :
    (nearStep P).olawN Q ℓ s {s' | s'.2.2 ≠ s.2.2 + 1} = 0 := by
  have hκ : Measurable fun s' : NState D => s'.2.2 := measurable_snd.comp measurable_snd
  have hA : MeasurableSet {s' : NState D | s'.2.2 ≠ s.2.2 + 1} :=
    (hκ (measurableSet_singleton (s.2.2 + 1))).compl
  rw [← lintegral_indicator_one hA]
  unfold nearStep
  rw [Machine.lintegral_olawN_fixedRead _ _ _ _ hℓ s (measurable_one.indicator hA)]
  calc _ = ∫⁻ _ω, ∫⁻ _z, (0 : ENNReal) ∂noiseOf Q ∂(gaussW D) :=
        lintegral_congr fun ω => lintegral_congr fun z =>
          Set.indicator_of_notMem (by simp [NearPar.upd]) _
    _ = 0 := by simp

/-- The near stage: `N` iterations from `(0, 0, 0)`, whatever the centre, then the mean iterate. -/
noncomputable def nearStage (P : NearPar) (N : ℕ) : Stage D :=
  Machine.andThen (Machine.pure (X := Euc D) (fun _ : Euc D => ((0 : Euc D), (0 : Euc D), (0 : ℕ)))
      measurable_const)
    (Machine.andThen (Machine.iter (nearStep P) N)
      (Machine.pure (X := Euc D) (fun s : NState D => s.2.1) (measurable_fst.comp measurable_snd)))

section Stage

variable (P : NearPar) (N : ℕ) {f : Euc D → ℝ} (hf : f ∈ LossB D)
include hf

lemma nearStage_ecost (Q : NoiseSeq) (c : Euc D) :
    (nearStage P N).ecostN Q (physOracle f) (physBill f) c =
      (Machine.iter (nearStep P) N).ecostN Q (physOracle f) (physBill f) ((0 : Euc D), (0 : Euc D), 0) := by
  unfold nearStage
  rw [Machine.ecostN_pure_andThen (LossB.measurable_physOracle hf) (LossB.measurable_physBill hf),
    Machine.ecostN_andThen_pure (LossB.measurable_physOracle hf) (LossB.measurable_physBill hf)]

lemma nearStage_olaw (Q : NoiseSeq) (c : Euc D) :
    (nearStage P N).olawN Q (physOracle f) c =
      ((Machine.iter (nearStep P) N).olawN Q (physOracle f) ((0 : Euc D), (0 : Euc D), 0)).map
        (fun s : NState D => s.2.1) := by
  have hfst : Measurable fun s : NState D => s.2.1 := measurable_fst.comp measurable_snd
  ext A hA
  unfold nearStage
  rw [Machine.olawN_pure_andThen (LossB.measurable_physOracle hf) _ _ c hA,
    Machine.olawN_andThen_pure (LossB.measurable_physOracle hf) _ _ _ hA, Measure.map_apply hfst hA]

lemma smooth_min_le (hσ : 0 < P.σ) {x₀ : Euc D} (hx₀ : x₀ ∈ closedBall (0 : Euc D) 1) (hfx₀ : f x₀ = minB f) :
    smooth (ext f) P.σ x₀ ≤ minB f + P.eps D := by
  have h1 := smooth_le (LossB.ext_lipschitz hf) P.σ hσ.le x₀
  rw [coe_five_halves, LossB.ext_eq_of_mem hf hx₀, hfx₀] at h1
  unfold NearPar.eps; linarith

/-- The bill and the mean excess of the near stage under noise laws `Q` of the class N3, from the potential summed
over the iterations. -/
theorem nearStage_bounds (hm : 1 ≤ P.m) (hσ : 0 < P.σ) (hη : 0 < P.η) {Q : NoiseSeq} (hQ : Q ∈ noiseN3)
    (c : Euc D) :
    ENNReal.ofReal (P.η / (2 * P.m)) * (nearStage P N).ecostN Q (physOracle f) (physBill f) c ≤
        ENNReal.ofReal (1 + N * (P.η ^ 2 * P.B2 D + 2 * P.η * P.eps D)) ∧
      ENNReal.ofReal (P.η * N) * ∫⁻ y, ENNReal.ofReal (excess f y) ∂((nearStage P N).olawN Q (physOracle f) c) ≤
        ENNReal.ofReal (1 + N * (P.η ^ 2 * P.B2 D + 2 * P.η * P.eps D)) := by
  obtain ⟨x₀, hx₀, hfx₀⟩ := LossB.exists_minimizer hf
  have hℓ := LossB.measurable_physOracle hf
  have hb := LossB.measurable_physBill hf
  have he := LossB.ext_lipschitz hf
  have hc := LossB.ext_convex hf
  have hΦ : Measurable fun s' => ENNReal.ofReal (nearPot P f x₀ s') :=
    ENNReal.measurable_ofReal.comp (measurable_nearPot P hf x₀)
  have hpot := Machine.iter_potentialN (nearStep P) shiftClosed_noiseN3 hℓ hb hΦ ENNReal.ofReal_ne_top _
    (fun Q' hQ' s => nearStep_potential P hf hm hσ hη.le hx₀ hfx₀ hQ' s) N Q hQ ((0 : Euc D), (0 : Euc D), 0)
  have hB2 : 0 ≤ P.B2 D := by unfold NearPar.B2; positivity
  have heps : 0 ≤ P.eps D := by unfold NearPar.eps; have := hσ.le; positivity
  have hc' : 0 ≤ P.η ^ 2 * P.B2 D + 2 * P.η * P.eps D :=
    add_nonneg (mul_nonneg (sq_nonneg _) hB2) (mul_nonneg (mul_nonneg zero_le_two hη.le) heps)
  have h0 : nearPot P f x₀ ((0 : Euc D), (0 : Euc D), 0) = ‖x₀‖ ^ 2 := by
    unfold nearPot; simp
  have hR : ENNReal.ofReal (nearPot P f x₀ ((0 : Euc D), (0 : Euc D), 0)) +
      (N : ENNReal) * ENNReal.ofReal (P.η ^ 2 * P.B2 D + 2 * P.η * P.eps D) ≤
      ENNReal.ofReal (1 + N * (P.η ^ 2 * P.B2 D + 2 * P.η * P.eps D)) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), h0,
      ← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hc')]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := mem_closedBall_zero_iff.1 hx₀
    have h2 : ‖x₀‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x₀]
    linarith
  refine ⟨?_, ?_⟩
  · rw [nearStage_ecost P N hf Q c]
    exact le_trans le_self_add (hpot.trans hR)
  · have hexc : Measurable (excess f) := hℓ.sub_const _
    have hexcE : Measurable fun y : Euc D => ENNReal.ofReal (excess f y) := ENNReal.measurable_ofReal.comp hexc
    have hfst : Measurable fun s : NState D => s.2.1 := measurable_fst.comp measurable_snd
    have hcomp : Measurable fun s : NState D => ENNReal.ofReal (excess f s.2.1) := hexcE.comp hfst
    rw [nearStage_olaw P N hf Q c, lintegral_map hexcE hfst, ← lintegral_const_mul _ hcomp]
    have hcount := Machine.olawN_iter_counter (nearStep P) hℓ (κ := fun s : NState D => s.2.2)
      (measurable_snd.comp measurable_snd) (fun Q' s => nearStep_counter P hℓ Q' s) N Q
      ((0 : Euc D), (0 : Euc D), 0)
    have hae : ∀ᵐ s ∂((Machine.iter (nearStep P) N).olawN Q (physOracle f) ((0 : Euc D), (0 : Euc D), 0)),
        s.2.2 = N := by
      rw [ae_iff]; simpa only [ne_eq, zero_add] using hcount
    refine le_trans ?_ ((le_add_left le_rfl).trans (hpot.trans hR))
    refine lintegral_mono_ae (hae.mono fun s hs => ?_)
    have hηN : 0 ≤ P.η * N := mul_nonneg hη.le (Nat.cast_nonneg _)
    rw [← ENNReal.ofReal_mul hηN]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold nearPot
    rw [hs]
    have h1 := excess_le_ext (f := f) s.2.1
    have h2 := le_smooth he hc P.σ s.2.1
    have h3 := smooth_min_le P hf hσ hx₀ hfx₀
    have h4 : excess f s.2.1 ≤ smooth (ext f) P.σ s.2.1 - smooth (ext f) P.σ x₀ + P.eps D := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hηN
    linarith [sq_nonneg ‖s.1 - x₀‖]

end Stage

/-! ### The parameters at scale `G` -/

/-- The number of iterations `N = ⌈(320 D / G)²⌉`. -/
noncomputable def nearN (D : ℕ) (G : ℝ) : ℕ := ⌈(320 * D / G) ^ 2⌉₊

/-- The parameters at scale `G`: `σ = G/(80 √D)`, `η = 1/(5 D √N)`, `m = ⌈512/G²⌉`. -/
noncomputable def nearPar (D : ℕ) (G : ℝ) : NearPar where
  σ := G / (80 * Real.sqrt D)
  η := 1 / (5 * D * Real.sqrt (nearN D G))
  m := ⌈512 / G ^ 2⌉₊

lemma nearPar_facts {G : ℝ} (hD : 1 ≤ D) (hG : 0 < G) (hG1 : G ≤ 1) :
    1 ≤ (nearPar D G).m ∧ 0 < (nearPar D G).σ ∧ 0 < (nearPar D G).η ∧ 1 ≤ nearN D G ∧
    1 + (nearN D G : ℝ) * ((nearPar D G).η ^ 2 * (nearPar D G).B2 D +
      2 * (nearPar D G).η * (nearPar D G).eps D) ≤ (nearPar D G).η * nearN D G * (3 * G / 32) ∧
    ((nearPar D G).m : ℝ) * G ^ 2 ≤ 513 ∧ (nearN D G : ℝ) * G ^ 2 ≤ 204800 * D ^ 2 := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hD0' : (D : ℝ) ≠ 0 := hD0.ne'
  have hG0' : G ≠ 0 := hG.ne'
  have hG2 : G ^ 2 ≤ 1 := by nlinarith
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt D := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.2 hD0
  have hr0' : r ≠ 0 := hr0.ne'
  have hr2 : r ^ 2 = D := by rw [hr]; exact Real.sq_sqrt hD0.le
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = nearN D G := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = Real.sqrt N := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (nearPar D G).m := ⟨_, rfl⟩
  have hσ : (nearPar D G).σ = G / (80 * r) := by rw [hr]; rfl
  have hη : (nearPar D G).η = 1 / (5 * D * S) := by rw [hS, hN]; rfl
  have hN1 : (320 * D / G) ^ 2 ≤ (N : ℝ) := by rw [hN]; exact Nat.le_ceil _
  have hNc : (N : ℝ) < (320 * D / G) ^ 2 + 1 := by rw [hN]; exact Nat.ceil_lt_add_one (by positivity)
  have hm1 : (512 / G ^ 2 : ℝ) ≤ m := by rw [hm]; exact Nat.le_ceil _
  have hmc : (m : ℝ) < 512 / G ^ 2 + 1 := by rw [hm]; exact Nat.ceil_lt_add_one (by positivity)
  have hS1 : 320 * D / G ≤ S := by
    rw [hS, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 320 * D / G)]
    exact Real.sqrt_le_sqrt hN1
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS1
  have hS0' : S ≠ 0 := hS0.ne'
  have hS2 : S ^ 2 = N := by rw [hS]; exact Real.sq_sqrt (Nat.cast_nonneg _)
  have hSG : 320 * D ≤ S * G := (div_le_iff₀ hG).1 hS1
  have hmG : 512 ≤ (m : ℝ) * G ^ 2 := by
    have := mul_le_mul_of_nonneg_right hm1 (sq_nonneg G)
    rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hG0')] at this
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hm]
    have : 0 < m := by exact_mod_cast hm0
    omega
  · rw [hσ]; exact div_pos hG (mul_pos (by norm_num) hr0)
  · rw [hη]; exact one_div_pos.2 (mul_pos (mul_pos (by norm_num) hD0) hS0)
  · rw [← hN]
    have h1 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN1
    have : 0 < N := by exact_mod_cast h1
    omega
  · rw [← hN]
    have hepsv : (nearPar D G).eps D = G / 32 := by
      unfold NearPar.eps; rw [hσ, ← hr]; field_simp; ring
    have hB2v : (nearPar D G).B2 D ≤ 25 * D ^ 2 := by
      unfold NearPar.B2; rw [hσ, ← hm]
      have hσ2 : (G / (80 * r)) ^ 2 = G ^ 2 / (6400 * D) := by rw [div_pow, mul_pow, hr2]; norm_num
      rw [hσ2]
      have hpos : 0 < 2 * (m : ℝ) * (G ^ 2 / (6400 * D)) := by positivity
      have hterm : (D : ℝ) / (2 * m * (G ^ 2 / (6400 * D))) ≤ 25 / 4 * D ^ 2 := by
        rw [div_le_iff₀ hpos]
        have e : 25 / 4 * (D : ℝ) ^ 2 * (2 * m * (G ^ 2 / (6400 * D))) = D * (m * G ^ 2) / 512 := by
          field_simp; ring
        rw [e, le_div_iff₀ (by norm_num)]
        linarith [mul_le_mul_of_nonneg_left hmG hD0.le]
      nlinarith [hterm, mul_le_mul_of_nonneg_left hD1 hD0.le]
    have hηN : (nearPar D G).η * N = S / (5 * D) := by rw [hη, ← hS2]; field_simp
    have hη2N : (nearPar D G).η ^ 2 * N = 1 / (25 * D ^ 2) := by rw [hη, ← hS2]; field_simp; ring
    have hsplit : (N : ℝ) * ((nearPar D G).η ^ 2 * (nearPar D G).B2 D +
        2 * (nearPar D G).η * (nearPar D G).eps D) =
        ((nearPar D G).η ^ 2 * N) * (nearPar D G).B2 D + 2 * ((nearPar D G).η * N) * (nearPar D G).eps D := by
      ring
    rw [hsplit, hη2N, hηN, hepsv]
    have hB : 1 / (25 * (D : ℝ) ^ 2) * (nearPar D G).B2 D ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one (by positivity)]; exact hB2v
    have ht : 320 ≤ S * G / D := by rw [le_div_iff₀ hD0]; linarith
    have e1 : 2 * (S / (5 * D)) * (G / 32) = S * G / D / 80 := by field_simp; ring
    have e2 : S / (5 * D) * (3 * G / 32) = 3 * (S * G / D) / 160 := by field_simp; ring
    rw [e1, e2]
    linarith
  · rw [← hm]
    have h := mul_lt_mul_of_pos_right hmc (pow_pos hG 2)
    have e : (512 / G ^ 2 + 1) * G ^ 2 = 512 + G ^ 2 := by field_simp
    linarith
  · rw [← hN]
    have h := mul_lt_mul_of_pos_right hNc (pow_pos hG 2)
    have e : ((320 * D / G) ^ 2 + 1) * G ^ 2 = 102400 * D ^ 2 + G ^ 2 := by field_simp; ring
    nlinarith [mul_le_mul hD1 hD1 zero_le_one hD0.le]

/-- The near stage meets the octave task at scale `G` under every noise sequence of the class N3, and `G` times
its bill is at most `2·10⁷ D²/G²`. -/
theorem nearStage_spec {G : ℝ} (hD : 1 ≤ D) (hG : 0 < G) (hG1 : G ≤ 1) :
    OctaveSucceedsN D G (nearStage (nearPar D G) (nearN D G)) ∧
      ∀ f ∈ LossB D, ∀ Q ∈ noiseN3, ∀ c : Euc D, ENNReal.ofReal G *
        (nearStage (nearPar D G) (nearN D G)).ecostN Q (physOracle f) (physBill f) c ≤
          ENNReal.ofReal (20000000 * D ^ 2 / G ^ 2) := by
  obtain ⟨hm1, hσ, hη, hN1, hR, hmG, hNG⟩ := nearPar_facts hD hG hG1
  have hN0 : (0 : ℝ) < nearN D G := by exact_mod_cast hN1
  have hηN0 : 0 < (nearPar D G).η * nearN D G := mul_pos hη hN0
  refine ⟨OctaveSucceedsN.of_three_quarters fun f hf Q hQ c _ => ?_, fun f hf Q hQ c => ?_⟩
  · obtain ⟨-, hE⟩ := nearStage_bounds (nearPar D G) (nearN D G) hf hm1 hσ hη hQ c
    have hexc : Measurable (excess f) := (LossB.measurable_physOracle hf).sub_const _
    have hexcE : Measurable fun y : Euc D => ENNReal.ofReal (excess f y) := ENNReal.measurable_ofReal.comp hexc
    have hI : ∫⁻ y, ENNReal.ofReal (excess f y)
        ∂((nearStage (nearPar D G) (nearN D G)).olawN Q (physOracle f) c) ≤ ENNReal.ofReal (3 * G / 32) := by
      rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hηN0).ne' ENNReal.ofReal_ne_top,
        ← ENNReal.ofReal_mul hηN0.le]
      exact hE.trans (ENNReal.ofReal_le_ofReal hR)
    have hA : MeasurableSet {y : Euc D | excess f y ≤ G / 2} := measurableSet_le hexc measurable_const
    have hbad : (nearStage (nearPar D G) (nearN D G)).olawN Q (physOracle f) c {y | excess f y ≤ G / 2}ᶜ ≤ 1 / 4 := by
      have hsub : {y | excess f y ≤ G / 2}ᶜ ⊆ {y | ENNReal.ofReal (G / 2) ≤ ENNReal.ofReal (excess f y)} := by
        intro y hy
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hy ⊢
        exact ENNReal.ofReal_le_ofReal hy.le
      have hmk := mul_meas_ge_le_lintegral₀
        (μ := (nearStage (nearPar D G) (nearN D G)).olawN Q (physOracle f) c) hexcE.aemeasurable
        (ENNReal.ofReal (G / 2))
      have hq : (1 / 4 : ENNReal) = ENNReal.ofReal (1 / 4) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      have h1 : ENNReal.ofReal (G / 2) *
          (nearStage (nearPar D G) (nearN D G)).olawN Q (physOracle f) c {y | excess f y ≤ G / 2}ᶜ ≤
          ENNReal.ofReal (G / 2) * (1 / 4) := by
        calc _ ≤ ENNReal.ofReal (G / 2) * (nearStage (nearPar D G) (nearN D G)).olawN Q (physOracle f) c
              {y | ENNReal.ofReal (G / 2) ≤ ENNReal.ofReal (excess f y)} := mul_le_mul_right (measure_mono hsub) _
          _ ≤ _ := hmk
          _ ≤ ENNReal.ofReal (3 * G / 32) := hI
          _ ≤ _ := by
            rw [hq, ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal (by linarith)
      exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).1 h1
    have hc := prob_compl_eq_one_sub (μ := (nearStage (nearPar D G) (nearN D G)).olawN Q (physOracle f) c) hA.compl
    rw [compl_compl] at hc
    rw [hc]
    refine ENNReal.le_sub_of_add_le_right (measure_ne_top _ _) ?_
    calc (3 / 4 : ENNReal) + _ ≤ 3 / 4 + 1 / 4 := add_le_add le_rfl hbad
      _ = 1 := by
        rw [ENNReal.div_add_div_same, show (3 : ENNReal) + 1 = 4 by norm_num,
          ENNReal.div_self (by norm_num) (by norm_num)]
  · obtain ⟨hC, -⟩ := nearStage_bounds (nearPar D G) (nearN D G) hf hm1 hσ hη hQ c
    have hm0 : (0 : ℝ) < (nearPar D G).m := by exact_mod_cast hm1
    have ha : 0 < (nearPar D G).η / (2 * (nearPar D G).m) := div_pos hη (by positivity)
    have hE : (nearStage (nearPar D G) (nearN D G)).ecostN Q (physOracle f) (physBill f) c ≤
        ENNReal.ofReal (3 * (nearPar D G).m * nearN D G * G / 16) := by
      rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 ha).ne' ENNReal.ofReal_ne_top,
        ← ENNReal.ofReal_mul ha.le]
      refine hC.trans (ENNReal.ofReal_le_ofReal (hR.trans (le_of_eq ?_)))
      field_simp; ring
    calc ENNReal.ofReal G * (nearStage (nearPar D G) (nearN D G)).ecostN Q (physOracle f) (physBill f) c
        ≤ ENNReal.ofReal G * ENNReal.ofReal (3 * (nearPar D G).m * nearN D G * G / 16) := mul_le_mul_right hE _
      _ = ENNReal.ofReal (G * (3 * (nearPar D G).m * nearN D G * G / 16)) := (ENNReal.ofReal_mul hG.le).symm
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [le_div_iff₀ (by positivity)]
        have e : G * (3 * (nearPar D G).m * nearN D G * G / 16) * G ^ 2 =
            3 / 16 * (((nearPar D G).m * G ^ 2) * (nearN D G * G ^ 2)) := by ring
        have hprod : ((nearPar D G).m * G ^ 2) * ((nearN D G : ℝ) * G ^ 2) ≤ 513 * (204800 * D ^ 2) :=
          mul_le_mul hmG hNG (by positivity) (by norm_num)
        rw [e]
        nlinarith [hprod, sq_nonneg (D : ℝ)]

/-- The octave price is at most `2·10⁷ D²/G²` at every scale `0 < G ≤ 1`. -/
theorem octavePriceN_le_near {G : ℝ} (hD : 1 ≤ D) (hG : 0 < G) (hG1 : G ≤ 1) :
    octavePriceN D G ≤ ENNReal.ofReal (20000000 * D ^ 2 / G ^ 2) := by
  obtain ⟨hS, hP⟩ := nearStage_spec hD hG hG1
  unfold octavePriceN
  refine (iInf₂_le (nearStage (nearPar D G) (nearN D G)) hS).trans ?_
  unfold stagePriceN
  exact iSup₂_le fun f hf => iSup₂_le fun Q hQ => iSup₂_le fun c _ => hP f hf Q hQ c

end BcoDim.Lib.Bandit
