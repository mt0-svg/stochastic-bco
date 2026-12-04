/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Probability.Median.Spec
public import BcoDim.Lib.Probability.Median.Median
public import BcoDim.Lib.Probability.Median.Count
public import BcoDim.Lib.Probability.Median.MedianOfMeans

/-!
# The median trick

The median of `J` independent real variables, each within `ε` of `a` with probability at least
`3/4`, is within `ε` of `a` off an event of probability at most `exp (-J/8)`: the median lies in
every interval that holds more than half of the values, and by Hoeffding's inequality at least
half of `J` independent events of probability at most `1/4` occur with probability at most
`exp (-J/8)`.
-/

public section

namespace BcoDim.Lib

/-- The median trick. -/
theorem measureReal_med_dev_gt_le_exp : MedianTailSpec :=
  medianTailSpec_of isMedian_med le_and_le_of_isMedian measureReal_half_le_card_le_exp

end BcoDim.Lib
