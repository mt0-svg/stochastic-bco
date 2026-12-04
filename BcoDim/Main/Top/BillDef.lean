/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Final.Params
public import BcoDim.Solve.HypBill
public import BcoDim.Stage.Spec.BatchUla

@[expose] public section

/-!
# The failure and the bill of the run of the octave at a point

The explicit real expressions that bound the run of the octave at a point `P` (`topM_at`, Top/At.lean): its failure
at the excess `0.46 G` (`topFail`) and its mean bill (`topBill`), as functions of the parameters. Link 1's constant is
the width constant `C_w` of the inputs (at `inputs18 k C a`, `C_w = C`).

The failure `topFail = p₁ + δ_o + p_A + c_fin/0.46`:
* link 1, `p₁ = C_w/n₁ + δ₁` with `δ₁ = (G/n)²` (`topP1`);
* the origin, `δ_o`;
* the run of the count, `p_A = K p_st + 2δ + K p_v + δ_T` (`runFail`);
* the final stage from the run's good set, `c_fin/0.46` (`topP4`).

The bill `topBill`: link 1's (`topBL`), then each phase's bill on the good set before it, and the plays of the rest of
the run at excess at most `2` weighted by the failure of that set:
* `topBL = (1 + C_w log²(2/δ₁)/(h₁² n₁)) (h₁ n₁/2 + 12)`;
* the plays after link 1, `N_O + N_R + N_F`, times `2 p₁`;
* the origin, `topBO = m₁ C₁ h (2 d_M (S + 1) T⋆ + 4 J N_g d_M + J N_v (d_M + 1))`;
* the plays after the origin, `N_R + N_F`, times `2 δ_o`;
* the run of the count, `runBill = K (c_T + c_G + c_Vg) + c_Vz (c_Z^B + c_sign) G/γ_a + K (c_B + c_Vb) p_A` with
  `c_T = 2 J_t N_t lo C₁ h`, `c_G = T_st (22/5 E_max G + G/C₀)`, `c_B = T_st ((41/40 + (6/5) K² E_max) G + G/C₀)` and
  the solve's `c_Vg`, `c_Vz`, `c_Vb` at the bill's scale `1` (`Solve.cVgOf`, `Solve.cVzOf`, `Solve.cVbOf`);
* the plays of the final stage, `N_F = 2T`, times `2 p_A`;
* the final stage at a good centre, `topBF = 0.64 G T`.
The plays: the origin's `N_O = m₁ (2 (S + 1) T⋆ + 4 J N_g + 2 J N_v)`, the run's
`N_R = K (2 J_t N_t + T_st + 2 N₀ (m_sv + 2^{L_sv}))`, the final stage's `N_F = 2T`.
-/

open Real

namespace BcoDim.Main

/-! ### The run of the count -/

/-- The tilt's bill a call at a good origin, `c_T = 2 J_t N_t lo C₁ h`. -/
noncomputable def runCT (P : Point) : ℝ := 2 * P.tilt.Jt * P.tilt.Nt * (P.A.lo * (P.A.C1 * P.h))

/-- The stage's bill a call at a good centre, `c_G = T_st (22/5 E_max G + G/C₀)`. -/
noncomputable def runCG (P : Point) : ℝ :=
  Count.stagePlaysN P.stage.toOctParams * (22 / 5 * P.A.Emax * P.G + P.G / P.C0)

/-- The stage's bill a call within `2 K R₀ E_max^{1/2}` of the start,
`c_B = T_st ((41/40 + (6/5) K² E_max) G + G/C₀)`. -/
noncomputable def runCB (P : Point) : ℝ :=
  Count.stagePlaysN P.stage.toOctParams * ((41 / 40 + 6 / 5 * P.K ^ 2 * P.A.Emax) * P.G + P.G / P.C0)

/-- The failure of the run of the count, `p_A = K p_st + 2δ + K p_v + δ_T`. -/
noncomputable def runFail (P : Point) : ℝ :=
  P.count.K * P.count.pst + 2 * P.count.δc + P.count.K * P.count.pv + P.count.δT

/-- The bill of the run of the count at the solve's bills `c_Vg`, `c_Vz`, `c_Vb`,
`K (c_T + c_G + c_Vg) + c_Vz (c_Z^B + c_sign) G/γ_a + K (c_B + c_Vb) p_A`. -/
noncomputable def runBill (P : Point) (cVg cVz cVb : ℝ) : ℝ :=
  P.count.K * (runCT P + runCG P + cVg) + cVz * ((P.count.cZB + P.count.csign) * P.count.G / P.count.γa) +
    P.count.K * (runCB P + cVb) * runFail P

/-! ### The run of the octave -/

/-- The confidence of link 1, `δ₁ = (G/n)²`. -/
noncomputable def topδ1 (P : Point) : ℝ := (P.G / P.n) ^ 2

/-- The failure of link 1, `p₁ = C_w/n₁ + δ₁`. -/
noncomputable def topP1 (P : Point) : ℝ := P.Cw / P.n1 + topδ1 P

/-- The failure of the final stage at `0.46 G` from the run's good set, `c_fin/0.46`. -/
noncomputable def topP4 (P : Point) : ℝ := P.count.cfin / (23 / 50)

/-- **The failure of the run of the octave** at the excess `0.46 G`, `p₁ + δ_o + p_A + c_fin/0.46`. -/
noncomputable def topFail (P : Point) : ℝ := topP1 P + P.δo + runFail P + topP4 P

/-- The bill of link 1, `(1 + C_w log²(2/δ₁)/(h₁² n₁)) (h₁ n₁/2 + 12)`. -/
noncomputable def topBL (P : Point) : ℝ :=
  (1 + P.Cw * log (2 / topδ1 P) ^ 2 / (P.h1 ^ 2 * P.n1)) * (P.h1 * P.n1 / 2 + 12)

/-- The plays of the origin, `N_O = m₁ (2 (S + 1) T⋆ + 4 J N_g + 2 J N_v)`. -/
noncomputable def topNO (P : Point) : ℕ :=
  P.origin.m1 * (2 * (P.origin.S + 1) * P.origin.Tst + 4 * P.origin.J * P.origin.Ng + 2 * P.origin.J * P.origin.Nv)

/-- The bill of the origin in the frame's currency, `m₁ C₁ h (2 d_M (S + 1) T⋆ + 4 J N_g d_M + J N_v (d_M + 1))`. -/
noncomputable def topBO (P : Point) : ℝ :=
  P.origin.m1 * (P.origin.C1 * P.origin.h) * (2 * P.A.dMean * (P.origin.S + 1) * P.origin.Tst +
    4 * P.origin.J * P.origin.Ng * P.A.dMean + P.origin.J * P.origin.Nv * (P.A.dMean + 1))

/-- The plays of the solve, `2 N₀ (m_sv + 2^{L_sv})`. -/
noncomputable def topNS (P : Point) : ℕ := 2 * P.solve.N0 * (P.solve.msv + 2 ^ P.solve.Lsv)

/-- The plays of the run of the count, `N_R = K (2 J_t N_t + T_st + 2 N₀ (m_sv + 2^{L_sv}))`. -/
noncomputable def topNR (P : Point) : ℕ :=
  P.K * (2 * P.tilt.Jt * P.tilt.Nt + (Count.stagePlaysN P.stage.toOctParams + topNS P))

/-- The plays of the final stage, `N_F = 2T`. -/
noncomputable def topNF (P : Point) : ℕ := (finalPar P).T * 2

/-- The bill of the final stage at a good centre, `0.64 G T`. -/
noncomputable def topBF (P : Point) : ℝ := 0.64 * P.G * (finalPar P).T

/-- The bill of the final stage from a start within `55 D` of the comparator, `G T (0.07 + 91 (D/R₀)²)`. -/
noncomputable def topBFfar (P : Point) : ℝ := P.G * (finalPar P).T * (0.07 + 91 * (P.D / P.R0) ^ 2)

/-- **The bill of the run of the octave**: link 1's, then each phase's on the good set before it and the plays of
the rest at excess at most `2` weighted by the failure of that set (link 1, the origin); off the run's good set the
final stage starts within reach of the comparator, and is billed there weighted by the run's failure. -/
noncomputable def topBill (P : Point) : ℝ :=
  topBL P + ((topNO P + (topNR P + topNF P) : ℕ) * 2 * topP1 P +
    (topBO P + ((topNR P + topNF P : ℕ) * 2 * P.δo +
      (runBill P (Solve.cVgOf P.count P.solve 1) (Solve.cVzOf P.count P.solve 1) (Solve.cVbOf P.count P.solve 1) +
        (topBFfar P * runFail P + topBF P)))))

end BcoDim.Main
