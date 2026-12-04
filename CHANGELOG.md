# Changelog

## v1.1.0

- Theorem 1.1 at the exponent 13/9 = 3/2 - 1/18: the regret is at most d^{13/9} sqrt(n) up to logarithmic factors. The game and the noise class are those of version 1.0 (`BcoDim/Statement.lean` unchanged byte for byte; `BcoDim/Sanity.lean`, the witness, has the same statement and proof, its docstrings now naming `RegretBound` and `TheoremOct18`); the bound is stated at a general exponent in `BcoDim/Theorem.lean` (`RegretBound`), and Theorem 1.1 is `TheoremOct18 = RegretBound (13 / 9)`.
- The run of the middle range of the scale changes: its accelerated method computes a proximal map at each step, with three new steps (Section 1.5 of the paper): a sign step from the dilation of cut sublevel sets, a bound on the lead of the discarded part, and a solve of the proximal map from plays, with an origin and a tilt found by a stochastic descent and medians of means. The anchor, its frame and the reduction to the octave price are those of version 1.0.
- The Lean package is reorganised: general mathematics in `BcoDim/Lib/`, the parts of the proof in one folder each. The modules `BcoDim.Oct30.*` of version 1.0 are gone, and with them the proof at the exponent 22/15; the definition `TheoremOct30` stays in `BcoDim/Statement.lean`, unchanged.

## v1.0.1

- The record of a replay of the Lean proof of v1.0.0 with every checker that the Lean toolchain ships (`code/replay/`). The paper, the Lean code and the build are those of v1.0.0.

## v1.0.0

- Theorem 1.1 at the exponent 22/15, proved in Lean 4 with Mathlib.
