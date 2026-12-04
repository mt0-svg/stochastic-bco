/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Bandit.PickBest

@[expose] public section

/-!
# The boosted stage at one scale

One scale of the online policy of Lemma A.1 and Proposition 2.6 of the paper. At a scale
`0 < G ≤ 1` with `octavePrice D G ≤ X`, a stage `S` that meets the octave task and costs at most `(X + 1) / G` from
every admissible centre is chosen (`exists_stage_of_octavePrice_le`); it fails with probability at most `1/4`
(`olaw_bad_le_quarter`). `boostStage S G m M` is Lemma 2.5 of the paper (`pickBest`, PickBest.lean)
with `M` rounds and the screen `boostPar G m`: levels `k ≤ L` with `m 4^k` pairs of reads, half-widths `2^{-k}` and
threshold `G`, the last level `L = scrL G` the least with `2^{-L} ≤ G/8` up to a factor `2` (`8/G ≤ 2^L ≤ 18/G`).
From every centre of excess at most `G` (`boostStage_spec`):

* the expected bill is at most `M ((X + 1) + 3168 m) / G` (`boostPar_scr_le` bounds a screen by `3168 m / G`);
* the output has excess above `3G/4` with probability at most `M (36/G) e^{-m/4} + 4^{-M}` (the bad event of a screen
  has probability at most `2 (L + 1) e^{-m/4} ≤ (36/G) e^{-m/4}`, `boostPar_noise_le`).
-/

open MeasureTheory ProbabilityTheory Real

namespace BcoDim.Lib.Bandit

variable {D : ℕ}

/-- The last level of the screen at scale `G`. -/
noncomputable def scrL (G : ℝ) : ℕ := Nat.clog 2 ⌈8 / G⌉₊

lemma scrL_ge {G : ℝ} : 8 / G ≤ (2 : ℝ) ^ scrL G := by
  calc 8 / G ≤ (⌈8 / G⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ ((2 ^ scrL G : ℕ) : ℝ) := by exact_mod_cast Nat.le_pow_clog (by norm_num) _
    _ = (2 : ℝ) ^ scrL G := by push_cast; ring

lemma scrL_le {G : ℝ} (hG : 0 < G) (hG1 : G ≤ 1) : (2 : ℝ) ^ scrL G ≤ 18 / G := by
  have h8 : (8 : ℝ) ≤ 8 / G := by rw [le_div_iff₀ hG]; nlinarith
  have hx1 : 1 < ⌈8 / G⌉₊ := by
    have : (8 : ℝ) ≤ ⌈8 / G⌉₊ := h8.trans (Nat.le_ceil _)
    exact_mod_cast (show (1 : ℝ) < ⌈8 / G⌉₊ by linarith)
  have hpos : 0 < scrL G := Nat.clog_pos (by norm_num) hx1
  have hlt : 2 ^ (scrL G).pred < ⌈8 / G⌉₊ := Nat.pow_pred_clog_lt_self 2 hx1
  have hnat : 2 ^ scrL G ≤ 2 * ⌈8 / G⌉₊ := by
    calc 2 ^ scrL G = 2 ^ (scrL G).pred * 2 := by
          rw [← pow_succ]; exact congrArg (2 ^ ·) (Nat.succ_pred_eq_of_pos hpos).symm
      _ ≤ ⌈8 / G⌉₊ * 2 := Nat.mul_le_mul_right 2 hlt.le
      _ = 2 * ⌈8 / G⌉₊ := mul_comm _ _
  have hxr : (⌈8 / G⌉₊ : ℝ) < 8 / G + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : (2 : ℝ) ≤ 2 / G := by rw [le_div_iff₀ hG]; linarith
  calc (2 : ℝ) ^ scrL G = ((2 ^ scrL G : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((2 * ⌈8 / G⌉₊ : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = 2 * (⌈8 / G⌉₊ : ℝ) := by push_cast; ring
    _ ≤ 2 * (8 / G + 1) := by linarith
    _ ≤ 18 / G := by
        have : (18 : ℝ) / G = 2 * (8 / G) + 2 / G := by ring
        rw [this]; linarith

lemma half_pow_scrL_le {G : ℝ} (hG : 0 < G) : (1 / 2 : ℝ) ^ scrL G ≤ G / 8 := by
  have h := (div_le_iff₀ hG).1 (scrL_ge (G := G))
  rw [one_div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma succ_scrL_le {G : ℝ} (hG : 0 < G) (hG1 : G ≤ 1) : ((scrL G + 1 : ℕ) : ℝ) ≤ 18 / G := by
  have h : scrL G + 1 ≤ 2 ^ scrL G := Nat.lt_two_pow_self
  calc ((scrL G + 1 : ℕ) : ℝ) ≤ ((2 ^ scrL G : ℕ) : ℝ) := by exact_mod_cast h
    _ = (2 : ℝ) ^ scrL G := by push_cast; ring
    _ ≤ 18 / G := scrL_le hG hG1

/-- The screen at scale `G`: levels `k ≤ scrL G`, `m 4^k` pairs at level `k`, half-widths `2^{-k}`, threshold `G`. -/
noncomputable def boostPar (G : ℝ) (m : ℕ) : ScreenPar where
  L := scrL G
  n k := m * 4 ^ k
  w k := (1 / 2 : ℝ) ^ k
  θ := G

lemma boostPar_n_ne {G : ℝ} {m : ℕ} (hm : 1 ≤ m) : ∀ k ≤ (boostPar G m).L, (boostPar G m).n k ≠ 0 :=
  fun k _ => by simp only [boostPar]; positivity

lemma boostPar_w_nonneg (G : ℝ) (m : ℕ) : ∀ k ≤ (boostPar G m).L, 0 ≤ (boostPar G m).w k :=
  fun k _ => by simp only [boostPar]; positivity

/-- The bad event of the screen at scale `G`. -/
theorem boostPar_noise_le {G : ℝ} (hG : 0 < G) (hG1 : G ≤ 1) {m : ℕ} (hm : 1 ≤ m) {N : NoiseSeq}
    (hN : N ∈ noiseN3) :
    noiseOf N {z | ¬ (boostPar G m).Good z} ≤ ENNReal.ofReal (36 / G * exp (-(m : ℝ) / 4)) := by
  refine (ScreenPar.noiseOf_not_good_le _ hN (boostPar_n_ne hm) (boostPar_w_nonneg G m)).trans ?_
  have hterm : ∀ k, (((boostPar G m).n k : ℕ) : ℝ) * (boostPar G m).w k ^ 2 = m := by
    intro k
    have h : ((1 / 2 : ℝ) ^ k) ^ 2 * 4 ^ k = 1 := by
      rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num
    simp only [boostPar]
    push_cast
    linear_combination (m : ℝ) * h
  rw [Finset.sum_congr rfl fun k _ => by rw [hterm k], Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have he : 0 ≤ exp (-(m : ℝ) / 4) := (exp_pos _).le
  rw [show (((boostPar G m).L + 1 : ℕ) : ENNReal) * (2 * ENNReal.ofReal (exp (-(m : ℝ) / 4))) =
      ENNReal.ofReal (((boostPar G m).L + 1 : ℕ) * (2 * exp (-(m : ℝ) / 4))) by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat]]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (((boostPar G m).L + 1 : ℕ) : ℝ) * (2 * exp (-(m : ℝ) / 4)) ≤ 18 / G * (2 * exp (-(m : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_right (succ_scrL_le hG hG1) (by positivity)
    _ = 36 / G * exp (-(m : ℝ) / 4) := by ring

/-- The bill of a screen at scale `G` from a centre of excess at most `G`, when its bad event has probability at
most `G`. -/
theorem boostPar_scr_le {G : ℝ} (hG : 0 < G) (hG1 : G ≤ 1) (m : ℕ) {δ : ENNReal} (hδ : δ ≤ ENNReal.ofReal G) :
    (∑ k ∈ Finset.range ((boostPar G m).L + 1), ((boostPar G m).n k : ENNReal) *
          ((if k = 0 then 2 else ENNReal.ofReal (2 * G + 2 * (boostPar G m).w (k - 1))) + ENNReal.ofReal G)) +
        (∑ k ∈ Finset.range ((boostPar G m).L + 1), ((boostPar G m).n k : ENNReal) * (2 + 2)) * δ ≤
      ENNReal.ofReal (3168 * m / G) := by
  set L := (boostPar G m).L with hLdef
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hnk : ∀ k, ((boostPar G m).n k : ENNReal) = ENNReal.ofReal ((m : ℝ) * 4 ^ k) := by
    intro k
    simp only [boostPar]
    rw [ENNReal.ofReal_mul hm0, ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    push_cast; ring
  -- the reads on the good event
  have h1 : ∀ k ∈ Finset.range (L + 1), ((boostPar G m).n k : ENNReal) *
      ((if k = 0 then 2 else ENNReal.ofReal (2 * G + 2 * (boostPar G m).w (k - 1))) + ENNReal.ofReal G) ≤
        ENNReal.ofReal ((m : ℝ) * (3 * G * 4 ^ k + 4 * 2 ^ k)) := by
    intro k _
    rw [hnk k]
    rcases k with _ | j
    · simp only [↓reduceIte]
      rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_add (by norm_num) hG.le,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [pow_zero, mul_one]
      nlinarith
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, boostPar]
      rw [← ENNReal.ofReal_add (by positivity) hG.le, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have h12 : (1 / 2 : ℝ) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
      have h4 : (4 : ℝ) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
      rw [pow_succ, pow_succ, h4]
      linear_combination (8 * (m : ℝ) * 2 ^ j) * h12
  have hy0 : (0 : ℝ) < 2 ^ L := by positivity
  have hy : (2 : ℝ) ^ L ≤ 18 / G := scrL_le hG hG1
  have hGy : G * 2 ^ L ≤ 18 := by rw [le_div_iff₀ hG] at hy; linarith
  have h4L : (4 : ℝ) ^ (L + 1) = 4 * ((2 : ℝ) ^ L) ^ 2 := by
    have h4 : (4 : ℝ) ^ L = ((2 : ℝ) ^ L) ^ 2 := by rw [← pow_mul, mul_comm L 2, pow_mul]; norm_num
    rw [pow_succ, h4]; ring
  have hg4 : ∑ k ∈ Finset.range (L + 1), (4 : ℝ) ^ k = (4 ^ (L + 1) - 1) / 3 := by
    rw [geom_sum_eq (by norm_num)]; norm_num
  have hg2 : ∑ k ∈ Finset.range (L + 1), (2 : ℝ) ^ k = 2 ^ (L + 1) - 1 := by
    rw [geom_sum_eq (by norm_num)]; norm_num
  have hA : ∑ k ∈ Finset.range (L + 1), (m : ℝ) * (3 * G * 4 ^ k + 4 * 2 ^ k) ≤ 1440 * m / G := by
    have : ∑ k ∈ Finset.range (L + 1), (m : ℝ) * (3 * G * 4 ^ k + 4 * 2 ^ k) =
        m * (3 * G * ∑ k ∈ Finset.range (L + 1), (4 : ℝ) ^ k + 4 * ∑ k ∈ Finset.range (L + 1), (2 : ℝ) ^ k) := by
      simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
    rw [this, hg4, hg2, h4L, pow_succ]
    have hb : (m : ℝ) * (3 * G * ((4 * ((2 : ℝ) ^ L) ^ 2 - 1) / 3) + 4 * (2 ^ L * 2 - 1)) ≤ m * (80 * 2 ^ L) := by
      apply mul_le_mul_of_nonneg_left _ hm0
      nlinarith
    calc _ ≤ (m : ℝ) * (80 * 2 ^ L) := hb
      _ ≤ m * (80 * (18 / G)) := by gcongr
      _ = 1440 * m / G := by ring
  have hB : (∑ k ∈ Finset.range (L + 1), (m : ℝ) * 4 ^ k * 4) * G ≤ 1728 * m / G := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hg4, h4L]
    calc (m : ℝ) * ((4 * ((2 : ℝ) ^ L) ^ 2 - 1) / 3) * 4 * G ≤ m * (96 * 2 ^ L) := by
          apply le_of_sub_nonneg
          have : (m : ℝ) * (96 * 2 ^ L) - m * ((4 * ((2 : ℝ) ^ L) ^ 2 - 1) / 3) * 4 * G =
            m * ((16 / 3) * 2 ^ L * (18 - G * 2 ^ L) + 4 / 3 * G) := by ring
          rw [this]
          have : 0 ≤ 18 - G * 2 ^ L := by linarith
          positivity
      _ ≤ m * (96 * (18 / G)) := by gcongr
      _ = 1728 * m / G := by ring
  calc _ ≤ ENNReal.ofReal (∑ k ∈ Finset.range (L + 1), (m : ℝ) * (3 * G * 4 ^ k + 4 * 2 ^ k)) +
        ENNReal.ofReal (∑ k ∈ Finset.range (L + 1), (m : ℝ) * 4 ^ k * 4) * ENNReal.ofReal G := by
        refine add_le_add ?_ (mul_le_mul' (le_of_eq ?_) hδ)
        · rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
          exact Finset.sum_le_sum h1
        · rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hnk k, ENNReal.ofReal_mul (p := (m : ℝ) * 4 ^ k) (q := 4) (by positivity)]
          norm_num
    _ = ENNReal.ofReal (∑ k ∈ Finset.range (L + 1), (m : ℝ) * (3 * G * 4 ^ k + 4 * 2 ^ k)) +
        ENNReal.ofReal ((∑ k ∈ Finset.range (L + 1), (m : ℝ) * 4 ^ k * 4) * G) := by
        rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun k _ => by positivity)]
    _ ≤ ENNReal.ofReal (1440 * m / G) + ENNReal.ofReal (1728 * m / G) :=
        add_le_add (ENNReal.ofReal_le_ofReal hA) (ENNReal.ofReal_le_ofReal hB)
    _ = ENNReal.ofReal (3168 * m / G) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- A stage that meets the octave task at scale `G` in the class N3 and costs at most `(X + 1) / G` from every
admissible centre under every noise sequence of the class, when `octavePriceN D G ≤ X`. -/
theorem exists_stage_of_octavePrice_le {G X : ℝ} (hG : 0 < G) (hX : 0 ≤ X)
    (h : octavePriceN D G ≤ ENNReal.ofReal X) :
    ∃ S : Stage D, OctaveSucceedsN D G S ∧ ∀ f ∈ LossB D, ∀ N ∈ noiseN3, ∀ c : Euc D, excess f c ≤ G →
      S.ecostN N (physOracle f) (physBill f) c ≤ ENNReal.ofReal ((X + 1) / G) := by
  have hlt : octavePriceN D G < ENNReal.ofReal (X + 1) :=
    h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  unfold octavePriceN at hlt
  obtain ⟨S, hS⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hsucc, hS⟩ := iInf_lt_iff.1 hS
  refine ⟨S, hsucc, fun f hf N hN c hc => ?_⟩
  have hle : ENNReal.ofReal G * S.ecostN N (physOracle f) (physBill f) c ≤ ENNReal.ofReal (X + 1) := by
    refine le_trans ?_ hS.le
    unfold stagePriceN
    exact le_iSup₂_of_le f hf (le_iSup₂_of_le N hN (le_iSup₂_of_le c hc le_rfl))
  rw [ENNReal.ofReal_div_of_pos hG, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hG).ne')
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hle

/-- A stage that meets the octave task in the class N3 fails with probability at most `1/4` under every noise
sequence of the class. -/
lemma olaw_bad_le_quarter {S : Stage D} {G : ℝ} (hS : OctaveSucceedsN D G S) {f : Euc D → ℝ} (hf : f ∈ LossB D)
    {N : NoiseSeq} (hN : N ∈ noiseN3) {c : Euc D} (hc : excess f c ≤ G) :
    S.olawN N (physOracle f) c {y | excess f y ≤ G / 2}ᶜ ≤ 1 / 4 := by
  have hA : MeasurableSet {y : Euc D | excess f y ≤ G / 2} :=
    measurableSet_le (measurable_excess hf) measurable_const
  rw [prob_compl_eq_one_sub hA]
  calc 1 - S.olawN N (physOracle f) c {y | excess f y ≤ G / 2} ≤ 1 - 3 / 4 :=
        tsub_le_tsub_left (hS f hf N hN c hc) 1
    _ ≤ 1 / 4 := by
      rw [tsub_le_iff_right, ENNReal.div_add_div_same, show (1 : ENNReal) + 3 = 4 by norm_num,
        ENNReal.div_self (by norm_num) (by norm_num)]

/-- The boosted stage at scale `G`: Lemma 2.5 of the paper with `M` rounds and the screen `boostPar G m`. -/
noncomputable def boostStage (S : Stage D) (G : ℝ) (m M : ℕ) : Stage D := pickBest S (boostPar G m) M

/-- The boosted stage at scale `G`, its bill and its exit confidence, under every noise sequence of the class N3. -/
theorem boostStage_spec {S : Stage D} {G X : ℝ} (hG : 0 < G) (hG1 : G ≤ 1) (hsucc : OctaveSucceedsN D G S)
    (hcost : ∀ f ∈ LossB D, ∀ N ∈ noiseN3, ∀ c : Euc D, excess f c ≤ G →
      S.ecostN N (physOracle f) (physBill f) c ≤ ENNReal.ofReal ((X + 1) / G))
    (hX : 0 ≤ X) {m : ℕ} (hm : 1 ≤ m) (hδ : 36 / G * exp (-(m : ℝ) / 4) ≤ G) (M : ℕ) {f : Euc D → ℝ}
    (hf : f ∈ LossB D) {N : NoiseSeq} (hN : N ∈ noiseN3) {c : Euc D} (hc : excess f c ≤ G) :
    (boostStage S G m M).ecostN N (physOracle f) (physBill f) c ≤
        ENNReal.ofReal (M * ((X + 1 + 3168 * m) / G)) ∧
      (boostStage S G m M).olawN N (physOracle f) c {y | excess f y ≤ 3 / 4 * G}ᶜ ≤
        ENNReal.ofReal (M * (36 / G * exp (-(m : ℝ) / 4)) + (1 / 4) ^ M) := by
  have hθ : (boostPar G m).θ = G := rfl
  have hn := boostPar_n_ne (G := G) hm
  have hw := boostPar_w_nonneg G m
  have hnoise : ∀ N' ∈ noiseN3, noiseOf N' {z | ¬ (boostPar G m).Good z} ≤
      ENNReal.ofReal (36 / G * exp (-(m : ℝ) / 4)) := fun N' hN' => boostPar_noise_le hG hG1 hm hN'
  constructor
  · refine (pickBest_ecost_le hf (boostPar G m) hθ.le hG.le hn hw S M hc hnoise
      (fun N' hN' => hcost f hf N' hN' c hc) hN).trans ?_
    have hscr := boostPar_scr_le hG hG1 m (δ := ENNReal.ofReal (36 / G * exp (-(m : ℝ) / 4)))
      (ENNReal.ofReal_le_ofReal hδ)
    calc _ ≤ (M : ENNReal) * (ENNReal.ofReal ((X + 1) / G) + ENNReal.ofReal (3168 * m / G)) :=
          mul_le_mul' le_rfl (add_le_add le_rfl hscr)
      _ = ENNReal.ofReal (M * ((X + 1 + 3168 * m) / G)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  · have hwL : 0 ≤ (boostPar G m).w (boostPar G m).L := hw _ le_rfl
    have hsub : {y | excess f y ≤ 3 / 4 * G}ᶜ ⊆ {y | excess f y ≤ G / 2 + 2 * (boostPar G m).w (boostPar G m).L}ᶜ := by
      intro y hy hy'
      apply hy
      have h := half_pow_scrL_le hG
      simp only [Set.mem_ofPred_eq, boostPar] at hy' ⊢
      linarith
    refine (measure_mono hsub).trans ((pickBest_olaw_bad hf (boostPar G m) hθ hG.le hn hwL S M c hnoise
      (fun N' hN' => olaw_bad_le_quarter hsucc hf hN' hc) hN).trans ?_)
    refine le_of_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (p := (M : ℝ)) (Nat.cast_nonneg M),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
      show ENNReal.ofReal (1 / 4) = 1 / 4 by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]

end BcoDim.Lib.Bandit
