<h1 align="center">Breaking the d<sup>3/2</sup>&radic;n barrier in stochastic bandit convex optimisation</h1>

<p align="center">
  <a href="https://github.com/mt0-svg/stochastic-bco/releases/latest/download/stochastic-bco.pdf"><img alt="Paper" src="https://img.shields.io/badge/Paper-PDF-b31b1b"></a>
  <a href="https://doi.org/10.5281/zenodo.24766209"><img alt="DOI" src="https://zenodo.org/badge/DOI/10.5281/zenodo.24766209.svg"></a>
  <a href="https://mt0-svg.github.io/stochastic-bco/run.html"><img alt="Lean Proved" src="https://img.shields.io/endpoint?url=https%3A%2F%2Fraw.githubusercontent.com%2Fmt0-svg%2Fstochastic-bco%2Fbadges%2Flean.json"></a>
  <a href="https://mt0-svg.github.io/stochastic-bco/run.html"><img alt="Lean Comparator" src="https://img.shields.io/endpoint?url=https%3A%2F%2Fraw.githubusercontent.com%2Fmt0-svg%2Fstochastic-bco%2Fbadges%2Fcomparator.json"></a>
  <a href="LICENSE"><img alt="License" src="https://img.shields.io/badge/License-Apache%202.0-blue"></a>
</p>

<p align="center"><i>This is AI-generated research: the results, proofs and code were found and written by AI.<br>Credit goes to all the humans whose work it builds on.</i></p>

## The result

We prove that the minimax expected regret of stochastic bandit convex optimisation on the unit ball of $`\mathbb R^d`$ over $`n`$ rounds is at most $`d^{13/9}\sqrt n`$ up to logarithmic factors, for convex $`1`$-Lipschitz losses observed through independent centred $`1`$-subgaussian noise of unknown laws. This contradicts Conjecture 4.4 of Rajaraman and Han, a refinement of a conjecture of Bubeck, Eldan and Lee, which predicts the order $`d^{3/2}\sqrt n`$ for $`n\ge d^4`$. The bound also puts the dimension exponent of the stochastic problem strictly below $`\frac32`$, its value against an adaptive adversary. The proof is formalized in Lean 4 with Mathlib, with only the standard axioms.

```lean
theorem BcoDim.theoremOct18 : BcoDim.TheoremOct18
```

`TheoremOct18` (`BcoDim/Theorem.lean`) is Theorem 1.1 of the paper: there are constants $`C`$ and $`s`$ such that for every dimension $`d\ge1`$ and horizon $`n\ge2`$ some learner has, against every convex loss that is $`1`$-Lipschitz on the unit ball for the Euclidean norm and every sequence of noise laws that are $`1`$-subgaussian in the sense of the moment generating function, an integrable regret of expectation at most $`Cd^{13/9}\sqrt n\ln^s(2dn)`$. It is `RegretBound (13 / 9)`, the bound at a general exponent over the game of `BcoDim/Statement.lean`, which is the statement file of version 1.0 unchanged. The noises are independent and independent of the learner's seed, their laws may differ from round to round, and they are chosen after the learner. Section 10.1 of the paper explains how the statement files write the game.

## What is checked

- **Lean 4.** Theorem 1.1 is proved in Lean 4 with Mathlib, with no hypothesis, no `sorry` and no axiom beyond `propext`, `Classical.choice` and `Quot.sound` (`BcoDim.theoremOct18`). The results of the literature that the proof uses are proved there too. Comparator, run as `lake comparator`, checks that the theorem proves the statement of `BcoDim/Challenge.lean`, which states it over copies of the two statement files (`BcoDim/Challenge/`, importing only Mathlib), uses no other axiom and is accepted by the Lean kernel (`config.json`). It checks in the same way `BcoDim.Sanity.hyps_satisfiable`: the hypotheses of the theorem can be met at every dimension and horizon (the constant loss `0` is 1-Lipschitz and convex, the point mass at `0` is 1-subgaussian), so they are not vacuous. Every other numbered statement of the paper has its counterpart in the formal proof, many in a form of their own; [`STATEMENTS.md`](STATEMENTS.md) gives the Lean declarations of each one and says where the form differs.

The CI builds the package, reusing an earlier build from its cache or from the latest release. It fails on any other axiom, scans the sources for `sorry`, `admit` and `native_decide`, checks that the challenge copies the statement files, and runs Comparator.

The replay with every checker that the Lean toolchain ships (`lake comparator --config config.json --paranoid`, in `code/replay/replay.sh`) was not run on v1.1.0 before its release.

## Layout

| Path | Content |
| --- | --- |
| `BcoDim/Statement.lean`, `BcoDim/Theorem.lean` | the statement of Theorem 1.1: the game, unchanged since version 1.0, and the regret bound at a general exponent (Section 10.1) |
| `BcoDim/Lib/` | general mathematics that the proof uses and that does not depend on it: probability (Gaussian and subgaussian moments, medians, martingales), convex analysis (proximal maps, clips, the lead of a smoothed gradient), stochastic approximation (the descent, the dual averaging and the solves) and the bandit model with its learners |
| `BcoDim/Vendor/AdversarialBco/` | the lemmas of adversarial-bco that the proof uses (Gaussian concentration, Gaussian moments, the surrogate loss, nets of the sphere), listed under Built on |
| `BcoDim/Anchor/`, `BcoDim/Width/`, `BcoDim/Link1/` | the anchor learner and its frame (Section 4, Appendices B and C) |
| `BcoDim/Stage/` | one stage at a frozen centre (Section 5, Appendix D) |
| `BcoDim/Origin/`, `BcoDim/Solve/` | the descent, the origin and the tilt (Appendix F); the solves (Appendix G) |
| `BcoDim/Count/`, `BcoDim/FarBody/` | the accelerated method with a polar peel: the run, the far body and the count (Sections 6 and 7) |
| `BcoDim/Learner/`, `BcoDim/Exit/`, `BcoDim/Asymp/` | the game, the octave price and the reduction to it, the near learner and the ranges of the scale (Section 2, Appendices A and E) |
| `BcoDim/Const/`, `BcoDim/Main/` | the parameters and the conditions on them (Section 6, Appendix H); the bill of a run and the assembly of Theorem 1.1 (Section 8) |
| `BcoDim/Sanity.lean` | the witness that the hypotheses of Theorem 1.1 can be met |
| `BcoDim/Challenge.lean`, `BcoDim/Challenge/`, `BcoDim/Solution.lean`, `config.json` | the Comparator challenge (the theorem and the witness with `sorry`, over copies of the two statement files in `BcoDim/Challenge/`, all written by `code/formal-proof/challenge.sh`), the module that proves them and the Comparator configuration |
| `paper/` | the TeX source |
| `code/formal-proof/` | the scripts of the CI: `clean_build.sh` (the build in dependency order), `challenge.sh` (writes and checks the challenge), `main_axioms.lean` (the axioms of the theorems), `facts.lean` (the badges), `to-module.pl` (the Lean module system header) |
| `code/replay/` | `replay.sh`, Comparator with every checker of the Lean toolchain, run by hand on a built tree |

## Check and reuse

Fast check, with the build of the release:

```sh
lake exe cache get          # Mathlib, from its cache
lake build :release         # this package, from the release archive
lake build                  # the modules of LMLExplore, Tau Ceti and Statlib that the proof imports
rm -rf .lake/build/lib/lean/BcoDim/Challenge* .lake/build/ir/BcoDim/Challenge*
lake comparator --config config.json
```
On one machine (4 cores of a Ryzen 9 5900X), `lake comparator` takes 4 min 28 s, with 1.6 GiB for its largest process and 5.6 GiB for the whole run, page cache included. The build of this package from an empty build directory, Mathlib and the other dependencies already built, takes 7 min 35 s at 4 threads, with at most 1.9 GiB for one Lean process.

Full check, from source:

```sh
lake exe cache get && code/formal-proof/clean_build.sh
rm -rf .lake/build/lib/lean/BcoDim/Challenge* .lake/build/ir/BcoDim/Challenge*
lake comparator --config config.json
```

`lake comparator` builds and exports in a `bwrap` sandbox, so it needs bubblewrap and unprivileged user namespaces (on Ubuntu 24.04, `sysctl kernel.apparmor_restrict_unprivileged_userns=0`).

The replay with every checker, on a built tree: `code/replay/replay.sh`.

As a dependency (Lean and Mathlib `v4.37.0-rc1`):

```toml
[[require]]
name = "stochastic-bco"
git = "https://github.com/mt0-svg/stochastic-bco"
rev = "v1.1.0"
```

then `lake update stochastic-bco`, `lake exe cache get` and `lake build`, which downloads the build archive of the release and compiles the modules of LMLExplore and the packages it brings that the proof imports.

## Built on

Each file that copies code from one of these sources names it in its header (repository, commit, file).

- [Lean 4](https://github.com/leanprover/lean4) and [Mathlib](https://github.com/leanprover-community/mathlib4) (Apache 2.0): the formalization; the toolchain's Comparator (`lake comparator`) checks the statement in CI.
- [adversarial-bco](https://github.com/mt0-svg/adversarial-bco) (Apache 2.0), commit `12ea203c8d15d60c1bd81ac7d4e89d227705ea24` (v2.5.0): Gaussian concentration for Lipschitz functions, Gaussian moments, the surrogate loss and nets of the sphere, in `BcoDim/Vendor/AdversarialBco/`, copied from `AdversarialBco/` and ported from Lean v4.34.1 to v4.37.0-rc1 (module names and namespace moved under `BcoDim.Vendor.AdversarialBco`; lemma names renamed by Mathlib updated, and proofs repaired where Mathlib changed); each file names its source file in its header.
- [Maiti2026Power](https://github.com/RemyDegenne/Maiti2026Power) of Rémy Degenne (Apache 2.0): gradient bounds and integrability under Gaussian laws, in `BcoDim/Vendor/AdversarialBco/Gauss/Integrability.lean`, ported through adversarial-bco from commit `b9431dd9b3811779479d1ea108e51268eb7b24ce`; at commit `e1d921f9ac6d3fc66bdbdfc93fd2d5fab2825faa`, the support function and the Gaussian width, in `BcoDim/Lib/Probability/Gaussian/GaussianWidth.lean`, and the steps of the interpolation of Maurey and Pisier from Jensen's inequality to the rotation of a pair of Gaussian vectors, which `BcoDim/Stage/Gauss/Pisier.lean` follows.
- [LMLExplore](https://github.com/LeanMachineLearning/LMLExplore) (Apache 2.0), commit `e2b4c53fb446645d0e125099f66b092c58d09abf`, a dependency: the method of mixtures (a mixture of supermartingales, Ville's inequality, the Gaussian integral), rank-one updates, positive operators and elliptical potentials (Appendix C), and the choice of the exponent that turns the exponential bounds of Bernstein and Freedman into levels (`BcoDim/Count/Bennett.lean`, `BcoDim/Count/RunLedger.lean`, Section 8); `BcoDim/Width/SelfNorm.lean` follows its proof of `measure_exists_inner_ringInverse_designOp_ge_le` for frozen vector increments.
- [Tau Ceti](https://github.com/TauCetiProject/TauCeti) (Apache 2.0), commit `e0e414ce57522ba17560057ad0d7f2edab91bf0c`, brought by LMLExplore: the Prékopa and Leindler inequality, Gaussian integration by parts, Gaussian moments and the Hermite polynomials of the chaos expansion (Appendix C), and the compactness of the convex hull of a compact set (`BcoDim/FarBody/Kout.lean`, Lemma 7.3).
- [LeanMachineLearning](https://github.com/LeanMachineLearning/LML) (Apache 2.0), commit `859f9b0659861e7a9b66227c6a1a7dade324d6a8`, and [Statlib](https://github.com/stat-lib/statlib) (Apache 2.0), commit `8c95743db43600d829d675bf3f8675be65e1ef10`: dependencies of LMLExplore.
- [math](https://github.com/openai/math) of OpenAI (Apache 2.0), commit `3344da59991ed94f9ba711217b29c1d760badfa6`: the Gaussian density on a Euclidean space and the shift of a Gaussian law by a vector, copied from `lean/OAI/Probability/GaussianPropeller/Translation.lean` into `BcoDim/Stage/Gauss/Shift.lean`.

## Citation

```bibtex
@misc{stochastic-bco,
  title     = {Breaking the $d^{3/2}\sqrt n$ barrier in stochastic bandit convex optimisation},
  author    = {{mt0-svg}},
  year      = {2026},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.24766209},
  url       = {https://doi.org/10.5281/zenodo.24766209}
}
```

## Contact

Questions and corrections: [open an issue](https://github.com/mt0-svg/stochastic-bco/issues/new/choose).

## License

Apache 2.0 (`LICENSE`, `NOTICE`).
