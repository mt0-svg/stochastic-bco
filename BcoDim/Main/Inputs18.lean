/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Params
public import BcoDim.Anchor.Statements
public import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# The inputs of the run at `δ = 1/18`

`inputs18 k C a`: the exponents `exps18`, the absolute constants `abs18`, the anchor's constants `C_F`, `m`, `C_hor`
read from `k`, link 1's width constant `C` and power `a` (`Link1N k C a`), `c₁ = 1/(384 (a + 10))` and
`Λ_q = max(1, momK 12)`. `inputs18_valid`: these inputs are valid when `k` is (with `0 < C_hor`) and `0 ≤ C`.

At this `c₁` the room of every exponent condition is `c₁ (4a + 40) = 1/96`, and the centre's condition is
`4 c₁ ≤ 1/960 < 1/9 = k`. A smaller `c₁` would serve as well; it raises only the power of the logarithm in the
regret bound.
-/

open Real

namespace BcoDim.Main

open Anchor

/-- The inputs at `δ = 1/18` on the anchor's constants `k` and link 1's width constant `C` and power `a`. -/
noncomputable def inputs18 (k : LGConst) (C : ℝ) (a : ℕ) : Inputs where
  E := exps18
  A := abs18
  CF := k.CF
  mA := k.m
  Chor := k.Chor
  Cw := C
  aw := a
  c1 := 1 / (384 * ((a : ℝ) + 10))
  Λq := max 1 (Stage.Mom.momK (abs18.p / 2))

/-- The room of the exponent conditions at `inputs18`: `c₁ (4a + 40) = 1/96`. -/
theorem inputs18_room (k : LGConst) (C : ℝ) (a : ℕ) :
    (inputs18 k C a).c1 * (4 * ((inputs18 k C a).aw : ℝ) + 40) = 1 / 96 := by
  show 1 / (384 * ((a : ℝ) + 10)) * (4 * (a : ℝ) + 40) = 1 / 96
  have ha : (0 : ℝ) < (a : ℝ) + 10 := by positivity
  field_simp
  ring

/-- The inputs at `δ = 1/18` are valid. -/
theorem inputs18_valid {k : LGConst} {C : ℝ} {a : ℕ} (hk : k.Valid) (hChor : 0 < k.Chor) (hC : 0 ≤ C) :
    (inputs18 k C a).Valid := by
  have hroom := inputs18_room k C a
  have ha : (0 : ℝ) < (a : ℝ) + 10 := by positivity
  have hc1 : (inputs18 k C a).c1 = 1 / (384 * ((a : ℝ) + 10)) := rfl
  have hc1pos : 0 < (inputs18 k C a).c1 := by rw [hc1]; positivity
  have hc1le : (inputs18 k C a).c1 ≤ 1 / 3840 := by
    rw [hc1, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    linarith
  have hE : (inputs18 k C a).E = exps18 := rfl
  have hk' : ((inputs18 k C a).E.k : ℝ) = 1 / 9 := by rw [hE]; norm_num [exps18]
  have hg' : ((inputs18 k C a).E.g : ℝ) = 4 / 9 := by rw [hE]; norm_num [exps18]
  have hρ' : ((inputs18 k C a).E.ρ : ℝ) = 1 / 6 := by rw [hE]; norm_num [exps18]
  have hp : (inputs18 k C a).A.p = 24 := rfl
  refine
    { abs := abs18_valid
      absLim := abs18_limValid
      exps := exps18_valid
      CF_pos := lt_of_lt_of_le one_pos hk.pos.2.2
      mA_pos := le_trans (by norm_num) hk.R3
      Chor_pos := hChor
      Cw_nonneg := hC
      Λq_pos := lt_of_lt_of_le one_pos (le_max_left _ _)
      Λq_mom := ?_
      c1_pos := hc1pos
      k_pos := by rw [hk']; norm_num
      k_le := by rw [hk']; norm_num
      k_lt_g := by rw [hk', hg']; norm_num
      ρ_pos := by rw [hρ']; norm_num
      shares := by rw [hroom, hρ']; norm_num
      ρ_lt := by rw [hroom, hρ']; norm_num
      moment := by rw [hroom, hρ', hk', hp]; norm_num
      noise := by rw [hroom, hρ', hk', hg']; norm_num
      item5 := by rw [hroom, hρ', hk', hg']; norm_num
      centre := by rw [hk']; linarith }
  show Stage.Mom.momK (abs18.p / 2) ≤ (max 1 (Stage.Mom.momK (abs18.p / 2))) ^ abs18.p
  have h1 : (1 : ℝ) ≤ max 1 (Stage.Mom.momK (abs18.p / 2)) := le_max_left _ _
  exact (le_max_right _ _).trans (le_self_pow₀ h1 (by norm_num [abs18]))

end BcoDim.Main
