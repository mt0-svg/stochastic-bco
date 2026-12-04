/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Final.Params
public import BcoDim.Main.Final.Value
public import BcoDim.Main.Final.Bill
public import BcoDim.Main.Final.Frame

/-!
# The final stage of the run

From the run's last point `c`, a projected stochastic descent on `B(c, 60 D)` for `F_c = f̂ + (λ/2)‖· - c‖²`,
`λ = G/(100 R₀²)`, with `T = ⌈100 C₀ κ² R₀² n/G²⌉` antithetic pairs, returning the mean of the points played, at the
stages' parameters of a valid point (`finalPar`, Final/Params.lean): its value against the comparator `c + m(c)`
(Final/Value.lean), its bill at a good centre and within reach of a comparator (Final/Bill.lean), and both for the loss
in the frame (Final/Frame.lean).
-/
