# Changelog

## v1.3.0

- Theorem 1.1 at the exponent 17/12 = 3/2 - 1/12: the regret is at most d^{17/12} sqrt(n) up to logarithmic factors. The game and the noise class are those of version 1.0 (the declarations of `BcoDim/Statement.lean` and `BcoDim/Theorem.lean` unchanged, their docstrings now naming the version of each bound); Theorem 1.1 is `TheoremOct12 = RegretBound (17 / 12)` (`BcoDim/TheoremOct12.lean`).
- The learner of the middle range of the scale changes (Sections 5 to 9 of the paper): at each step of Nesterov's method it moves along the output of a perspective problem built on the loss at half the scale (Section 5), computed from plays by a randomised telescoping sum of stochastic approximation runs (Section 6), and its count follows the potential on every path (Section 8). The probe scale is d^{1/6}.
- Theorem 10.1 (new): the same bound for losses drawn independently from one law of convex 1-Lipschitz functions with values in [0, 1], for the regret against the best point for the realised losses. Its Lean proof is `BcoDim.theoremField12 : BcoDim.TheoremField12` (`BcoDim/Field/PMain/Theorem.lean`), over the statement `BcoDim/TheoremField.lean`, with the witness `BcoDim.SanityField.fieldHyps_satisfiable`; it runs on a copy of the proof of Theorem 1.1 (`BcoDim/Field/`, `BcoDim/Lib/Bandit/Field/`).
- The Lean proof of Theorem 1.1 is `BcoDim.theoremOct12` (`BcoDim/PMain/Theorem.lean`). New folders: `BcoDim/Persp/` (the perspective problem and its solve), `BcoDim/PRun/` (the learner of the middle range and its count), `BcoDim/PMain/` (the parameters, the bill and the assembly). The modules of version 1.2 that the new proof does not import are gone (`BcoDim/FarBody/` among them). The Comparator challenge copies four statement files (`BcoDim/Challenge/`) and checks four theorems: Theorems 1.1 and 10.1 and their witnesses. Comparator finds the nanoda kernel through the toolchain's `bin` directory, which the CI, the replay and the commands of the README put on `PATH`. The scripts behind the numbers that the paper computes are in `code/checks/`, with their outputs.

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
