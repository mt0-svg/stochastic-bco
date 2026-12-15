/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Link1.Link1N
public import BcoDim.Field.Link1.Run
public import BcoDim.Field.Link1.SelProb
public import BcoDim.Field.Anchor.Learner.Mod
public import BcoDim.Field.Spec.Anchor
public import BcoDim.Lib.Bandit.Field.Bind

@[expose] public section

/-!
# Link 1 for random losses

`link1_on` of `BcoDim/Link1/Link1N.lean` for losses drawn at random: the machine `link1Machine` (the anchor with the
record of its clouds, then the selection) run against the oracle of a random loss `R`. The deterministic part (the
hypotheses `Hyp`, the mean bill of a record `avgBill_le`, the good records `goodRec` and `recOf_mem_goodRec`, the sizes
of the selection) is that of the N3 file, read at the loss `R.mean`.

* The bill (`ecostF_link1_le`): the anchor's, by Lemma 3.4 of the paper under a field noise (`ecostF_recMachine_le`),
  and per read of the selection the mean bill of a recorded cloud, at most `h/2` on the conclusions of Theorem 3.3 of
  the paper at `xo` (`theoremMODF` on the setting of the paths `randSetting`) and at most `2` off them. The
  selection's bill does not depend on the parameters (`ecostF_selMachine`, a fixed schedule of reads).
* The good event (`olawF_link1_bad_le`): off the conclusions of Theorem 3.3 of the paper at `xo` and at `v` and the
  width event, the record is good, and on a good record the selection misses with probability at most `δ` against
  the oracle of `R`, centred at `physOracle R.mean` with proxy `1/4` (`sel_goodF`, from `selMachine_olawF_bad`).
* `link1F_of`: `Link1NF k (|C_W| + 12 + 30000) a` once the width event fails with probability at most `C_W/n₁` on the
  settings of the paths.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim

open Anchor

namespace Link1

variable {D : ℕ}

/-- The expected bill of a machine against a random oracle is measurable in the input. -/
lemma measurable_ecostF_input {ι α : Type} [MeasurableSpace ι] [MeasurableSpace α] (M : Machine (Euc D) ι α)
    {O : ROracle (Euc D)} {b : Euc D → ℝ≥0∞} (hb : Measurable b) : Measurable fun i => M.ecostF O b i := by
  have e : (fun i => M.ecostF O b i) = fun i => ∫⁻ ω, M.valF O b (fun _ => 0) M.bound (M.init i ω) ∂M.μ :=
    funext fun i => Machine.ecostF_eq_valF hb i
  rw [e]
  exact ((Machine.measurable_valF hb measurable_const _).comp M.measurable_init).lintegral_prod_right'

/-- The record of the run against a random loss is measurable on the paths. -/
lemma measurable_recOfF (p : LGPar D) (T : ℕ) (R : RandLoss D) :
    Measurable fun ω : (ℕ → Euc D) × (ℕ → R.Θ) =>
      recOf p R.mean ((randSetting p R).wseq ω) ((randSetting p R).zseq ω) T := by
  have h := (recMachine p T).measurable_out_finalF (O := R.oracle) (0 : Euc D)
  have e : (fun q : (recMachine p T).Ω × (ℕ → R.oracle.Θ) =>
      (recMachine p T).out ((recMachine p T).trajF R.oracle ((recMachine p T).init 0 q.1) q.2
        (recMachine p T).bound)) =
      fun ω => recOf p R.mean ((randSetting p R).wseq ω) ((randSetting p R).zseq ω) T :=
    funext fun ω => out_trajF_recMachine p T R 0 ω.1 ω.2
  rw [e] at h
  exact h

variable {OK : Set (LinkFrame D)} {hOK : MeasurableSet OK} {dflt : LinkFrame D} {m N k : ℕ}

/-- The expected bill of the selection against a random oracle: its reads are fixed, so it is the sum of
`(m + 1)⁻¹ Σ_a E b(μ_a + A_a W)` over the reads. -/
lemma ecostF_selMachine {O : ROracle (Euc D)} {b : Euc D → ℝ≥0∞} (hb : Measurable b) (i : SelIn D) :
    (selMachine OK hOK dflt m N k).ecostF O b i =
      ∑ _t ∈ range (k * N), (m + 1 : ℝ≥0∞)⁻¹ * ∑ a : Fin (m + 1), ∫⁻ w, b ((i.2 a).1 + (i.2 a).2.1 w) ∂gam D := by
  unfold selMachine
  rw [Machine.fixedRead_ecostF _ _ _ _ hb, lintegral_finsetSum (range (k * N))
    (f := fun t (ω : SelSeed D m) => b (selPt N t (i, ω)))
    fun t _ => hb.comp ((measurable_selPt N t).comp (measurable_const.prodMk measurable_id))]
  exact Finset.sum_congr rfl fun t _ => lintegral_selPt hb i t

variable {k : LGConst} {h : ℝ} {xo : Euc D}

/-- On a good record the selection misses the good event with probability at most `δ` against the oracle of a
random loss. -/
theorem sel_goodF {R : RandLoss D} (H : Hyp k D h R.mean xo) {v : Euc D} {C : ℝ} {a : ℕ} {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {m : ℕ} (dflt : LinkFrame D) {y : ℕ → Alone.Tup D} (hy : y ∈ goodRec k C a h R.mean xo v m) :
    (selMachine (okSet k h) (measurableSet_okSet k h) dflt m (selN δ h) (selK δ)).olawF R.oracle (v, y)
      (goodM k C a h R.mean xo v)ᶜ ≤ ENNReal.ofReal δ :=
  (selMachine_olawF_bad (R.oracle_centred.mono (by rw [← NNReal.coe_le_coe]; norm_num)) (OK := okSet k h)
    (hOK := measurableSet_okSet k h) (dflt := dflt) (i := (v, y)) (c0 := R.mean xo) (m := m) (N := selN δ h)
    (k := selK δ) H.loss (measurableSet_goodM H.loss) (Λ := lamD D) (selN_pos hδ0 hδ1 H.h_pos)
    (selK_pos hδ0 hδ1) H.h_pos.le hy.1 hy.2.1 hy.2.2.1 hy.2.2.2).trans
    (selFail_le H.one_le_D hδ0 hδ1 H.h_pos)

/-- The bill against a random loss: `(1 + selK selN/n₁)(h n₁/2 + 12)`. -/
theorem ecostF_link1_le {R : RandLoss D} (H : Hyp k D h R.mean xo) {δ : ℝ} (v : Euc D) :
    (link1Machine k D h δ).ecostF R.oracle (physBill R.mean) v ≤
      ENNReal.ofReal ((1 + (selK δ * selN δ h : ℝ) / anchorHorizon k D h) * (h * anchorHorizon k D h / 2 + 12)) := by
  unfold link1Machine
  have hf := H.loss
  have hbm := LossB.measurable_physBill hf
  refine (Machine.ecostF_bind_le _ _ hbm v
    (g := fun y => (selMachine (okSet k h) (measurableSet_okSet k h) (dfltFrame k D h) (anchorHorizon k D h - 1)
      (selN δ h) (selK δ)).ecostF R.oracle (physBill R.mean) (v, y))
    ((measurable_ecostF_input _ hbm).comp measurable_prodMk_left) fun y => le_rfl).trans ?_
  set n := anchorHorizon k D h with hn
  set p := anchorPar k D n with hp
  set m := n - 1 with hm'
  have hm : m + 1 = n := by have := H.two_le_n; omega
  set KN : ℕ := selK δ * selN δ h with hKN
  set G := randSetting p R with hG
  set P := G.P with hP
  have hPp : IsProbabilityMeasure P := G.isProb
  have hb := H.blk
  have hη := Width.Blk.eta_pos hb
  have hF := Width.Blk.Fmax_pos hb
  -- the anchor's bill
  have h1 : (recMachine p n).ecostF R.oracle (physBill R.mean) v ≤ ENNReal.ofReal (h * n / 2 + 12) :=
    (ecostF_recMachine_le lemmaREGTF H.valid H.one_le_D H.two_le_n H.sizeOK R v).trans
      (ENNReal.ofReal_le_ofReal (by linarith [H.horizon]))
  -- the event off which item 2 of Theorem 3.3 of the paper holds at `xo`
  set Bx := {ω : (ℕ → Euc D) × (ℕ → R.Θ) | ¬ ModGood p (anchorLoss R.mean) (2 / 5) xo (G.wseq ω) (G.zseq ω)}
    with hBx
  have hBxP : P Bx ≤ ENNReal.ofReal (6 / n) :=
    theoremMODF k H.valid D n H.one_le_D H.two_le_n H.sizeOK _ (anchorLoss_convex radialExtFacts hf)
      (anchorLoss_lip radialExtFacts hf) xo H.xo_norm
      (fun x => by nlinarith [H.phi_min x, mul_nonneg hη.le (Nat.cast_nonneg n)]) (2 / 5) (by norm_num)
      (by norm_num) _ G
  set T := toMeasurable P Bx with hT'
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  -- the mean bill of the record
  set Q : (ℕ → Alone.Tup D) → ℝ≥0∞ := fun y =>
    (m + 1 : ℝ≥0∞)⁻¹ * ∑ b : Fin (m + 1), ∫⁻ x, physBill R.mean ((y b).1 + (y b).2.1 x) ∂gam D with hQ'
  have hQ : ∀ ω : (ℕ → Euc D) × (ℕ → R.Θ), Q (recOf p R.mean (G.wseq ω) (G.zseq ω) n) ≤
      2 * T.indicator (1 : (ℕ → Euc D) × (ℕ → R.Θ) → ℝ≥0∞) ω + ENNReal.ofReal (h / 2) := fun ω => by
    by_cases hω : ω ∈ T
    · rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
      refine le_add_right ?_
      calc Q (recOf p R.mean (G.wseq ω) (G.zseq ω) n) ≤ (m + 1 : ℝ≥0∞)⁻¹ * ∑ _b : Fin (m + 1), (2 : ℝ≥0∞) := by
            refine mul_le_mul_right (Finset.sum_le_sum fun b _ => ?_) _
            calc ∫⁻ x, physBill R.mean (((recOf p R.mean (G.wseq ω) (G.zseq ω) n) b).1 +
                  ((recOf p R.mean (G.wseq ω) (G.zseq ω) n) b).2.1 x) ∂gam D
                ≤ ∫⁻ _x, (2 : ℝ≥0∞) ∂gam D := lintegral_mono fun x => LossB.physBill_le_two hf _
              _ = 2 := by rw [lintegral_const, measure_univ, mul_one]
        _ = 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, Nat.cast_add,
              Nat.cast_one, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
    · have hGd : ModGood p (anchorLoss R.mean) (2 / 5) xo (G.wseq ω) (G.zseq ω) := by
        by_contra hc
        exact hω (subset_toMeasurable P Bx hc)
      rw [Set.indicator_of_notMem hω, mul_zero, zero_add]
      exact avgBill_le H hm hGd
  have h2 : ∫⁻ y, (selMachine (okSet k h) (measurableSet_okSet k h) (dfltFrame k D h) m (selN δ h)
      (selK δ)).ecostF R.oracle (physBill R.mean) (v, y) ∂((recMachine p n).olawF R.oracle v) ≤
      KN * (2 * ENNReal.ofReal (6 / n) + ENNReal.ofReal (h / 2)) := by
    rw [olawF_recMachine p n R v]
    refine (lintegral_map_le _ (measurable_recOfF p n R).aemeasurable).trans ?_
    calc ∫⁻ ω, (selMachine (okSet k h) (measurableSet_okSet k h) (dfltFrame k D h) m (selN δ h)
          (selK δ)).ecostF R.oracle (physBill R.mean) (v, recOf p R.mean (G.wseq ω) (G.zseq ω) n) ∂P
        = ∫⁻ ω, (KN : ℝ≥0∞) * Q (recOf p R.mean (G.wseq ω) (G.zseq ω) n) ∂P := by
          refine lintegral_congr fun ω => ?_
          rw [ecostF_selMachine hbm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∫⁻ ω, (KN : ℝ≥0∞) * (2 * T.indicator (1 : (ℕ → Euc D) × (ℕ → R.Θ) → ℝ≥0∞) ω +
          ENNReal.ofReal (h / 2)) ∂P :=
          lintegral_mono fun ω => mul_le_mul_right (hQ ω) _
      _ = KN * (2 * P T + ENNReal.ofReal (h / 2)) := by
          have hm1 : Measurable fun ω => 2 * T.indicator (1 : (ℕ → Euc D) × (ℕ → R.Θ) → ℝ≥0∞) ω +
              ENNReal.ofReal (h / 2) := (measurable_const.mul (measurable_one.indicator hT)).add measurable_const
          rw [lintegral_const_mul _ hm1]
          congr 1
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (measurable_one.indicator hT),
            lintegral_indicator_one hT, lintegral_const, measure_univ, mul_one]
      _ ≤ KN * (2 * ENNReal.ofReal (6 / n) + ENNReal.ofReal (h / 2)) := by
          rw [measure_toMeasurable]
          exact mul_le_mul_right (add_le_add (mul_le_mul_right hBxP 2) le_rfl) _
  have hn0 : (0 : ℝ) < n := H.n_pos
  have hA : 0 ≤ h * n / 2 + 12 := by nlinarith [H.h_pos]
  have hh2 : 0 ≤ h / 2 := by linarith [H.h_pos]
  have h6 : 0 ≤ 2 * (6 / (n : ℝ)) := by positivity
  have hB : 0 ≤ (KN : ℝ) * (2 * (6 / n) + h / 2) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  calc _ ≤ ENNReal.ofReal (h * n / 2 + 12) + KN * (2 * ENNReal.ofReal (6 / n) + ENNReal.ofReal (h / 2)) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (h * n / 2 + 12 + KN * (2 * (6 / n) + h / 2)) := by
        rw [show (2 : ℝ≥0∞) * ENNReal.ofReal (6 / n) = ENNReal.ofReal (2 * (6 / n)) by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat],
          ← ENNReal.ofReal_add h6 hh2, ← ENNReal.ofReal_natCast KN,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add hA hB]
    _ = ENNReal.ofReal ((1 + (selK δ * selN δ h : ℝ) / n) * (h * n / 2 + 12)) := by
        congr 1
        rw [hKN]
        push_cast
        field_simp
        ring

/-- The good event of link 1 fails with probability at most `(12 + |C_W|)/n₁ + δ` against a random loss, when the
width event fails with probability at most `C_W/n₁` on the setting of the paths. -/
theorem olawF_link1_bad_le {R : RandLoss D} (H : Hyp k D h R.mean xo) {C CW : ℝ} {a : ℕ} (hC : CW ≤ C) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hWd : (randSetting (anchorPar k D (anchorHorizon k D h)) R).P {ω | ¬ ∀ T ≤ anchorHorizon k D h, ∀ l0 : ℝ,
      R.mean xo ≤ l0 → gaussianWidth (cutFrame (anchorPar k D (anchorHorizon k D h)) (ext R.mean) l0
        ((anchorPar k D (anchorHorizon k D h)).run (anchorLoss R.mean) (2 / 5)
          ((randSetting (anchorPar k D (anchorHorizon k D h)) R).wseq ω)
          ((randSetting (anchorPar k D (anchorHorizon k D h)) R).zseq ω) T)) (gam D) ≤
        CW * log (2 * D / h) ^ a * ((l0 - R.mean xo) / h + 1) * D} ≤ ENNReal.ofReal (CW / anchorHorizon k D h))
    {v : Euc D} (hv : ‖v‖ ≤ √(D : ℝ)) (hρ : linkRho k h R.mean xo v ≤ 9.9) :
    (link1Machine k D h δ).olawF R.oracle v {fr | ¬ Link1Good k C a h R.mean xo v fr} ≤
      ENNReal.ofReal ((12 + |CW|) / anchorHorizon k D h + δ) := by
  unfold link1Machine
  have hf := H.loss
  set n := anchorHorizon k D h with hn
  set p := anchorPar k D n with hp
  set m := n - 1 with hm'
  have hm : m + 1 = n := by have := H.two_le_n; omega
  set G := randSetting p R with hG
  set P := G.P with hP
  have hPp : IsProbabilityMeasure P := G.isProb
  have hb := H.blk
  have hη := Width.Blk.eta_pos hb
  have hF := Width.Blk.Fmax_pos hb
  have hn0 : (0 : ℝ) < n := H.n_pos
  have hφc := anchorLoss_convex radialExtFacts hf
  have hφL := anchorLoss_lip radialExtFacts hf
  set Bx := {ω : (ℕ → Euc D) × (ℕ → R.Θ) | ¬ ModGood p (anchorLoss R.mean) (2 / 5) xo (G.wseq ω) (G.zseq ω)}
    with hBx
  set Bv := {ω : (ℕ → Euc D) × (ℕ → R.Θ) | ¬ ModGood p (anchorLoss R.mean) (2 / 5) v (G.wseq ω) (G.zseq ω)}
    with hBv
  set Bw := {ω : (ℕ → Euc D) × (ℕ → R.Θ) | ¬ ∀ T ≤ n, ∀ l0 : ℝ, R.mean xo ≤ l0 →
      gaussianWidth (cutFrame p (ext R.mean) l0 (p.run (anchorLoss R.mean) (2 / 5) (G.wseq ω) (G.zseq ω) T))
        (gam D) ≤ CW * log (2 * D / h) ^ a * ((l0 - R.mean xo) / h + 1) * D} with hBw
  have hBxP : P Bx ≤ ENNReal.ofReal (6 / n) :=
    theoremMODF k H.valid D n H.one_le_D H.two_le_n H.sizeOK _ hφc hφL xo H.xo_norm
      (fun x => by nlinarith [H.phi_min x, mul_nonneg hη.le (Nat.cast_nonneg n)]) (2 / 5) (by norm_num)
      (by norm_num) _ G
  have hρ' : p.eta * n * (anchorLoss R.mean v - anchorLoss R.mean xo) ≤ 9.9 * p.Fmax := by
    have h' := hρ
    unfold linkRho at h'
    rwa [div_le_iff₀ hF] at h'
  have hBvP : P Bv ≤ ENNReal.ofReal (6 / n) :=
    theoremMODF k H.valid D n H.one_le_D H.two_le_n H.sizeOK _ hφc hφL v hv
      (fun x => by nlinarith [H.phi_min x, mul_nonneg hη.le (Nat.cast_nonneg n)]) (2 / 5) (by norm_num)
      (by norm_num) _ G
  have hBwP : P Bw ≤ ENNReal.ofReal (|CW| / n) :=
    hWd.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_abs_self CW) hn0.le))
  set T := toMeasurable P (Bx ∪ Bv ∪ Bw) with hT'
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hPT : P T ≤ ENNReal.ofReal (6 / n) + ENNReal.ofReal (6 / n) + ENNReal.ofReal (|CW| / n) := by
    rw [measure_toMeasurable]
    calc P (Bx ∪ Bv ∪ Bw) ≤ P (Bx ∪ Bv) + P Bw := measure_union_le _ _
      _ ≤ P Bx + P Bv + P Bw := add_le_add (measure_union_le _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add hBxP hBvP) hBwP
  -- off `T` the record is good
  have hrec : ∀ ω : (ℕ → Euc D) × (ℕ → R.Θ), ω ∉ T →
      recOf p R.mean (G.wseq ω) (G.zseq ω) n ∈ goodRec k C a h R.mean xo v m := fun ω hω => by
    have hnB : ω ∉ Bx ∪ Bv ∪ Bw := fun h' => hω (subset_toMeasurable _ _ h')
    have hx : ModGood p (anchorLoss R.mean) (2 / 5) xo (G.wseq ω) (G.zseq ω) := by
      by_contra hc
      exact hnB (Or.inl (Or.inl hc))
    have hv' : ModGood p (anchorLoss R.mean) (2 / 5) v (G.wseq ω) (G.zseq ω) := by
      by_contra hc
      exact hnB (Or.inl (Or.inr hc))
    have hw : ∀ T ≤ n, ∀ l0 : ℝ, R.mean xo ≤ l0 →
        gaussianWidth (cutFrame p (ext R.mean) l0 (p.run (anchorLoss R.mean) (2 / 5) (G.wseq ω) (G.zseq ω) T))
          (gam D) ≤ CW * log (2 * D / h) ^ a * ((l0 - R.mean xo) / h + 1) * D := by
      by_contra hc
      exact hnB (Or.inr hc)
    exact recOf_mem_goodRec H hC hm hx hv' hw
  -- the selection's miss, bounded by a function of the record
  set Gd := goodRec k C a h R.mean xo v m with hGd'
  have hGd : MeasurableSet Gd := measurableSet_goodRec hf k C a h v m
  have hg : Measurable fun y => Gdᶜ.indicator (1 : (ℕ → Alone.Tup D) → ℝ≥0∞) y + ENNReal.ofReal δ :=
    (measurable_one.indicator hGd.compl).add measurable_const
  have hsel : ∀ y, (selMachine (okSet k h) (measurableSet_okSet k h) (dfltFrame k D h) m
      (selN δ h) (selK δ)).olawF R.oracle (v, y) (goodM k C a h R.mean xo v)ᶜ ≤
      Gdᶜ.indicator (1 : (ℕ → Alone.Tup D) → ℝ≥0∞) y + ENNReal.ofReal δ := fun y => by
    by_cases hy : y ∈ Gd
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hy), zero_add]
      exact sel_goodF H hδ0 hδ1 (dfltFrame k D h) hy
    · rw [Set.indicator_of_mem (show y ∈ Gdᶜ from hy), Pi.one_apply]
      exact le_add_right prob_le_one
  have hgT : ∀ ω : (ℕ → Euc D) × (ℕ → R.Θ),
      Gdᶜ.indicator (1 : (ℕ → Alone.Tup D) → ℝ≥0∞) (recOf p R.mean (G.wseq ω) (G.zseq ω) n) + ENNReal.ofReal δ ≤
        T.indicator (1 : (ℕ → Euc D) × (ℕ → R.Θ) → ℝ≥0∞) ω + ENNReal.ofReal δ := fun ω => by
    refine add_le_add ?_ le_rfl
    by_cases hω : ω ∈ T
    · rw [Set.indicator_of_mem hω, Pi.one_apply]
      by_cases hy : recOf p R.mean (G.wseq ω) (G.zseq ω) n ∈ Gdᶜ
      · rw [Set.indicator_of_mem hy, Pi.one_apply]
      · rw [Set.indicator_of_notMem hy]
        exact zero_le_one
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 (hrec ω hω)), Set.indicator_of_notMem hω]
  calc _ ≤ _ := measure_mono (show {fr | ¬ Link1Good k C a h R.mean xo v fr} ⊆ (goodM k C a h R.mean xo v)ᶜ from
        fun fr hfr hg => hfr (goodM_subset hg))
    _ ≤ ∫⁻ y, (Gdᶜ.indicator (1 : (ℕ → Alone.Tup D) → ℝ≥0∞) y + ENNReal.ofReal δ)
          ∂((recMachine p n).olawF R.oracle v) :=
        Machine.olawF_bind_apply_le _ _ v (measurableSet_goodM hf).compl hg hsel
    _ ≤ ∫⁻ ω, (Gdᶜ.indicator (1 : (ℕ → Alone.Tup D) → ℝ≥0∞) (recOf p R.mean (G.wseq ω) (G.zseq ω) n) +
          ENNReal.ofReal δ) ∂P := by
        rw [olawF_recMachine p n R v]
        exact lintegral_map_le _ (measurable_recOfF p n R).aemeasurable
    _ ≤ ∫⁻ ω, (T.indicator (1 : (ℕ → Euc D) × (ℕ → R.Θ) → ℝ≥0∞) ω + ENNReal.ofReal δ) ∂P := lintegral_mono hgT
    _ = P T + ENNReal.ofReal δ := by
        rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hT, lintegral_const, measure_univ,
          mul_one]
    _ ≤ ENNReal.ofReal (6 / n) + ENNReal.ofReal (6 / n) + ENNReal.ofReal (|CW| / n) + ENNReal.ofReal δ :=
        add_le_add hPT le_rfl
    _ = ENNReal.ofReal ((12 + |CW|) / n + δ) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) hδ0.le]
        congr 1
        ring

/-- **Link 1 for random losses**, with the constant `|C_W| + 12 + 30000`, once the width event of Proposition C.1 of
the paper fails with probability at most `C_W/n₁` on the settings of the paths of every random loss. -/
theorem link1F_of (k : LGConst) (hk : k.Valid) (hS : ∀ d n : ℕ, 1 ≤ d → 2 ≤ n → (anchorPar k d n).SizeOK)
    (hH : k.HorizonOK) {CW : ℝ} {a : ℕ}
    (hWd : ∀ D : ℕ, 1 ≤ D → ∀ R : RandLoss D, ∀ xo ∈ Metric.closedBall (0 : Euc D) 1,
      (∀ x ∈ Metric.closedBall (0 : Euc D) 1, R.mean xo ≤ R.mean x) → ∀ h : ℝ, 0 < h → h ≤ 1 →
      (randSetting (anchorPar k D (anchorHorizon k D h)) R).P {ω | ¬ ∀ T ≤ anchorHorizon k D h, ∀ l0 : ℝ,
        R.mean xo ≤ l0 → gaussianWidth (cutFrame (anchorPar k D (anchorHorizon k D h)) (ext R.mean) l0
          ((anchorPar k D (anchorHorizon k D h)).run (anchorLoss R.mean) (2 / 5)
            ((randSetting (anchorPar k D (anchorHorizon k D h)) R).wseq ω)
            ((randSetting (anchorPar k D (anchorHorizon k D h)) R).zseq ω) T)) (gam D) ≤
          CW * log (2 * D / h) ^ a * ((l0 - R.mean xo) / h + 1) * D} ≤ ENNReal.ofReal (CW / anchorHorizon k D h)) :
    Link1NF k (|CW| + 12 + 30000) a := by
  intro D hD h hh0 hh1 δ hδ0 hδ1
  have hn2 : 2 ≤ anchorHorizon k D h := (hH D hD h hh0 hh1).1
  have hnpos : (0 : ℝ) < anchorHorizon k D h := by exact_mod_cast (show 0 < anchorHorizon k D h by omega)
  have hKN := selK_mul_selN_le hδ0 hδ1 hh0 hh1
  have hL2 : 0 ≤ log (2 / δ) ^ 2 / h ^ 2 := by positivity
  have hKN' : (selK δ : ℝ) * selN δ h ≤ (|CW| + 12 + 30000) * log (2 / δ) ^ 2 / h ^ 2 := by
    have : (30000 : ℝ) * log (2 / δ) ^ 2 / h ^ 2 ≤ (|CW| + 12 + 30000) * log (2 / δ) ^ 2 / h ^ 2 := by
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg CW]) hL2
    linarith
  refine ⟨link1Machine k D h δ, fun O v ω θ => link1Machine_out_ok hk hD hn2 (hS D _ hD hn2) _, ?_,
    fun R xo hxo hmin => ?_⟩
  · rw [link1Machine_bound]
    push_cast
    linarith
  · have H : Hyp k D h R.mean xo := ⟨hk, hS, hH, hD, hh0, hh1, R.mean_mem, hxo, hmin⟩
    refine ⟨fun v => (ecostF_link1_le H v).trans (ENNReal.ofReal_le_ofReal ?_), fun v hv hρ => ?_⟩
    · have hpos : 0 ≤ h * anchorHorizon k D h / 2 + 12 := by positivity
      refine mul_le_mul_of_nonneg_right ?_ hpos
      have : (selK δ * selN δ h : ℝ) / anchorHorizon k D h ≤
          (|CW| + 12 + 30000) * log (2 / δ) ^ 2 / (h ^ 2 * anchorHorizon k D h) := by
        rw [← div_div]
        exact div_le_div_of_nonneg_right hKN' hnpos.le
      linarith
    · refine (olawF_link1_bad_le H ((le_abs_self CW).trans (by linarith [abs_nonneg CW])) hδ0 hδ1
        (hWd D hD R xo hxo hmin h hh0 hh1) hv hρ).trans (ENNReal.ofReal_le_ofReal ?_)
      have : (12 + |CW|) / anchorHorizon k D h ≤ (|CW| + 12 + 30000) / anchorHorizon k D h :=
        div_le_div_of_nonneg_right (by linarith) hnpos.le
      linarith

end Link1

end BcoDim
