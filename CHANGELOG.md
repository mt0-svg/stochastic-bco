# Changelog

## v1.2.0

- The stage of the middle range of the scale is the accelerated learner, Algorithm 6.1 (Section 6, titled "The run" in version 1.1). Version 1.1 ran it twenty times and kept the best output by a screened selection; that selection is gone. A stage is valid at scale G when it returns a point of excess at most G/2 with probability at least 1/5 (Definition 2.3; it was 3/4), which the accelerated learner does (Lemma 8.3). The reduction to the regret (Proposition 2.6) repeats each stage 7(floor(log2 n) + 1) times from the same centre in place of floor(log2 n) + 1, keeps the best output by the selection of Lemma 2.5, and its constant is 152 (max(C,0) + 142561)^{1/2} in place of 57 (max(C,0) + 1308385)^{1/2}. Theorem 1.1 and its Lean statement are unchanged.
- The paper takes the layout of the field, the jmlr class of COLT and PMLR, with the references before the appendices, and its sections are cut into fewer, longer steps. The Langevin chain of Section 5 is named the sampler, so that a stage is only the object of Definition 2.3.
- The Lean module `BcoDim.Exit.Basic` and its folder `BcoDim/Exit/` are gone; `BcoDim.Main.BillAsympSpec` bounds the bill of the accelerated learner, and `BcoDim/Main/Runs.lean` is now `BcoDim/Main/Run.lean`.

## v1.1.0

- Theorem 1.1 at the exponent 13/9 = 3/2 - 1/18: the regret is at most d^{13/9} sqrt(n) up to logarithmic factors. The game and the noise class are those of version 1.0 (`BcoDim/Statement.lean` unchanged); the bound is stated at a general exponent in `BcoDim/Theorem.lean` (`RegretBound`), and Theorem 1.1 is `TheoremOct18 = RegretBound (13 / 9)`.
- The run of the middle range of the scale changes: its accelerated method computes a proximal map at each step, with three new steps (Section 1.5 of the paper): a sign step from the dilation of cut sublevel sets, a bound on the lead of the discarded part, and a solve of the proximal map from plays, with an origin and a tilt found by a stochastic descent and medians of means. The anchor, its frame and the reduction to the octave price are those of version 1.0.
- The Lean package is reorganised: general mathematics in `BcoDim/Lib/`, the parts of the proof in one folder each. The modules `BcoDim.Oct30.*` of version 1.0, the proof at the exponent 22/15, are gone.

## v1.0.1

- The record of a replay of the Lean proof of v1.0.0 with every checker that the Lean toolchain ships (`code/replay/`). The paper, the Lean code and the build are those of v1.0.0.

## v1.0.0

- Theorem 1.1 at the exponent 22/15, proved in Lean 4 with Mathlib.
