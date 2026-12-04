/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Const.AbsLim

@[expose] public section

/-!
# The count's bounds at a smallness parameter

Explicit functions of the constants of `Abs` and of a parameter `t ∈ (0, 1]`: when the count's vanishing quantities
are at most `t` (`Point.CntSmall`, BcoDim/Main/Valid/CountId.lean), the count's constants are at most these
functions (BcoDim/Main/Valid/CountBound.lean). At `t = 0` they are at most the limits of `Abs` (`budgetLim`,
`potLim`, `cfinLim`), and they are continuous, so a small `t` keeps them below `E_max`, `P̄` and `c̄_fin`.

The pieces: `Γ` bounds `Γ_B`, `B` bounds `β_B σ̂²`, `L` bounds `σ̂ mLev`, `M = Γ L` bounds `m_E2`, `kr` bounds
`K R₀/D`, `span`, `pert`, `sg`, `csp` bound the energy's span, perturbation, centre and span terms, `cZB`, `cLead`,
`mu`, `cpot` the lead's and the potential's constants, and `bud`, `pot`, `cout`, `cfin` the four inequalities.
-/

open Real

namespace BcoDim.Main

namespace CntT

variable (A : Abs) (t : ℝ)

/-- The bound of `Γ_B`. -/
noncomputable def Γ : ℝ := 2 * √A.Emax + 4 * t

/-- The bound of `β_B σ̂²`. -/
noncomputable def B : ℝ :=
  t ^ 2 + (A.ellLim + t) * √(2 * (1 + t)) * t ^ 2 + (A.ellLim + t) ^ 2 * t ^ 2 / 3

/-- The bound of `σ̂ mLev`. -/
noncomputable def L : ℝ := A.cσ * √((1 + t) / 2) + A.cσ * (A.ellLim + t) / 6 + t * √((1 + t) * t) / 2

/-- The bound of `m_E2 = Γ_B σ̂ mLev`. -/
noncomputable def M : ℝ := Γ A t * L A t

/-- The bound of `K R₀/D`. -/
noncomputable def kr : ℝ := 8 * √2 + t

/-- The bound of the span's term of the energy. -/
noncomputable def span : ℝ := kr t * (2 * t * √A.Emax + t ^ 3 / 2)

/-- The bound of the solve's perturbation. -/
noncomputable def pert : ℝ := kr t / 2 * (Γ A t * A.bsv + A.bsv ^ 2 * t)

/-- The factor `clip c' (1 + ρ_o)/(2 τDen C_B)` of the centre part. -/
noncomputable def cg : ℝ := A.clip * A.cp * (1 + A.ρo) / (2 * A.τDen * A.CB)

/-- The bound of the centre part of the sign sums. -/
noncomputable def sg : ℝ :=
  3 / 2 * cg A * (kr t * t * √(16 * A.Emax + 2 * B A t + 2 * kr t ^ 2 * A.bsv ^ 2 * t ^ 2) + t * (A.abortS + t))

/-- The bound of the span part of the sign sums. -/
noncomputable def csp : ℝ := A.win * A.cW * t / (2 * A.cs)

/-- The bound of the sign sums' constant. -/
noncomputable def csign : ℝ := A.cW + sg A t + 8 * A.cδ + csp A t

/-- The bound of `B_Π`. -/
noncomputable def Bpi : ℝ := csign A t + pert A t + B A t / 2

/-- The bound of the left side of (BUD-B). -/
noncomputable def bud : ℝ := A.E0 + span A t + Bpi A t + M A t

/-- The bound of `c_Z^B`. -/
noncomputable def cZB : ℝ := A.E0 + span A t + pert A t + B A t / 2 + M A t

/-- The bound of the lead's constant. -/
noncomputable def cLead : ℝ :=
  A.cLeadLim + 4 * A.τDen ^ 2 * t * cZB A t / (A.win * A.cW) + 4 * A.τDen * t + A.cmpLev * A.hDen * t / A.CB +
    A.τDen ^ 2 * (2 * t) ^ 2 / A.cs

/-- The bound of `m_u`. -/
noncomputable def mu : ℝ := kr t / (1 + A.ρo) * L A t

/-- The bound of the potential's constant at `P̄`. -/
noncomputable def cpot : ℝ :=
  t + t * (1 + √(2 * A.Pbar + (A.cmpLev + A.gapE) * kr t ^ 2)) + kr t * (t * √A.Emax + t ^ 3 / 2) + Bpi A t +
    2 * M A t + A.bsv

/-- The bound of the left side of the potential's inequality. -/
noncomputable def pot : ℝ := A.startLim + kr t ^ 2 * cLead A t / (2 * A.τDen) + mu A t + kr t ^ 2 / 2 * cpot A t

/-- The bound of the output's constant. -/
noncomputable def cout : ℝ :=
  A.cmpLev + A.gapE + (A.startLim + mu A t) / 16 + 2 * cLead A t / A.τDen + cpot A t

/-- The bound of the final constant. -/
noncomputable def cfin : ℝ := cout A t + (A.gapE + 4 * cout A t) / (2 * A.finReg) + A.finTol

end CntT

end BcoDim.Main
