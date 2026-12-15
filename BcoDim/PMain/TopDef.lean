/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.PMain.Point

/-!
# The failure and the bill of the run of the octave by route PS at a point

The two explicit functions of a point `P` that `topPS_at` (BcoDim/PMain/TopAt.lean) bounds the run by, from every
centre of excess at most `G`, under every noise of the class N3.

* `topFail12 P = p₁ + p_ref + ε_run + p_fin`: link 1 off its good event (`p₁ = C_w/n₁ + δ₁`), the reference value off
  its good event (`p_ref = e^{-J_ref/8}`), the loop's abort or its end above `c_out` (`ε_run`, Theorem "The count" (d), (e)),
  and Markov's inequality at `0.46 G` on the final phase's value `1.06 (Φ(c) - f⋆) + 0.006675 G` from a centre with
  `Φ(c) - f⋆ ≤ c_out G` (`p_fin = (1.06 c_out + 0.006675)/0.46`).
* `topBill12 P = B_L + 2 (n_ref + n_loop + n_fin) p₁ + B_ref + 2 (n_loop + n_fin) p_ref + B_loop + B_fin`: link 1's bill
  `B_L = (1 + C_w log²(2/δ₁)/((h/2)² n₁)) ((h/2) n₁/2 + 12)`; off link 1's good event, the plays of the later phases
  at excess at most `2` each (`n_ref = 2 J_ref N_ref`, `n_loop = N (plays of a stage + 6 N_{j₁})`,
  `n_fin = 2 T_fin`); the reference reads at the level `F_{1/2}(0) - f⋆ ≤ h`, `B_ref = 2 J_ref N_ref h`; off the
  reference's good event, the plays of the loop and of the final phase; the loop's bill `B_loop` (Theorem "The count" (c));
  the final phase's bill `T_fin (2.12 G 𝔼J(ξ_N) + 0.01335 G)` with `𝔼J(ξ_N) ≤ P̄/(c_A K²)` (Theorem "The count" (b)), nothing
  after an abort.

Junk values: the divisions by `n₁` and by `(h/2)² n₁` are those of `Link1N`, which states link 1's failure and
bill with the same terms; `log(2/δ₁)` is read at `0 < δ₁ < 1`; `0.46 > 0`.
-/

@[expose] public section

open Real

namespace BcoDim.PMain

open BcoDim.Count BcoDim.PRun

namespace PSPoint

variable (P : PSPoint)

/-- Link 1's failure `C_w/n₁ + δ₁`. -/
noncomputable def topP1 : ℝ := P.Cw / P.n1 + P.δ1

/-- The reference value's failure `e^{-J_ref/8}`. -/
noncomputable def topPRef : ℝ := Real.exp (-(P.Jr : ℝ) / 8)

/-- Markov's inequality at `0.46 G` on the final phase's value from a centre with `Φ(c) - f⋆ ≤ c_out G`. -/
noncomputable def topPFin : ℝ := (1.06 * P.count.cout + 0.006675) / 0.46

/-- **The failure of the run at `0.46 G`.** -/
noncomputable def topFail12 : ℝ := P.topP1 + P.topPRef + P.count.epsRun + P.topPFin

/-- The plays of the reference reads, `2 J_ref N_ref`. -/
noncomputable def topNRef : ℝ := 2 * (P.Jr * P.Nr)

/-- The plays of the loop, `N (plays of a stage + 6 N_{j₁})`. -/
noncomputable def topNLoop : ℝ := P.count.N * (stagePlaysN P.Q + 6 * P.solve.Nst P.solve.j1)

/-- The plays of the final phase, `2 T_fin`. -/
noncomputable def topNFin : ℝ := 2 * Main.finalT P.Q

/-- Link 1's bill. -/
noncomputable def topBL : ℝ :=
  (1 + P.Cw * Real.log (2 / P.δ1) ^ 2 / ((P.h / 2) ^ 2 * P.n1)) * (P.h / 2 * P.n1 / 2 + 12)

/-- The bill of the reference reads, `2 J_ref N_ref h`. -/
noncomputable def topBRef : ℝ := 2 * (P.Jr * P.Nr * P.h)

/-- The final phase's bill, `T_fin (2.12 G P̄/(c_A K²) + 0.01335 G)`. -/
noncomputable def topBFin : ℝ := Main.finalT P.Q * (2.12 * P.G * P.count.levelB + 0.01335 * P.G)

/-- **The bill of the run.** -/
noncomputable def topBill12 : ℝ :=
  P.topBL + 2 * (P.topNRef + P.topNLoop + P.topNFin) * P.topP1 + P.topBRef +
    2 * (P.topNLoop + P.topNFin) * P.topPRef + P.count.billB + P.topBFin

end PSPoint

end BcoDim.PMain
