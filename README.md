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

We prove that the minimax expected regret of stochastic bandit convex optimisation on the unit ball of $`\mathbb R^d`$ over $`n`$ rounds is at most $`d^{22/15}\sqrt n`$ up to logarithmic factors, for convex $`1`$-Lipschitz losses observed through independent centred $`1`$-subgaussian noise of unknown laws. This contradicts Conjecture 4.4 of Rajaraman and Han, a refinement of a conjecture of Bubeck, Eldan and Lee, which predicts the order $`d^{3/2}\sqrt n`$ for $`n\ge d^4`$. The bound also puts the dimension exponent of the stochastic problem strictly below $`\frac32`$, its value against an adaptive adversary. The proof is formalized in Lean 4 with Mathlib, with only the standard axioms.

The conjecture is Conjecture 4.4 of Rajaraman and Han, The price of hidden curvature: improved lower bounds for bandit convex optimization ([arXiv:2607.18652](https://arxiv.org/abs/2607.18652)), which refines the conjecture of Bubeck, Eldan and Lee, [Kernel-based methods for bandit convex optimization](https://doi.org/10.1145/3453721), J. ACM 68 (2021) ([arXiv:1607.03084](https://arxiv.org/abs/1607.03084)). The exponent $`\frac32`$ against an adaptive adversary comes from the upper bound of Bakhtiari, Jamieson, Lattimore and Ratliff, [arXiv:2611.33531](https://arxiv.org/abs/2611.33531), and the lower bound of [adversarial-bco](https://github.com/mt0-svg/adversarial-bco).

```lean
theorem BcoDim.Oct30.theoremOct30 : BcoDim.TheoremOct30
```

`TheoremOct30` (`BcoDim/Statement.lean`) is Theorem 1.1 of the paper: there are constants $`C`$ and $`s`$ such that for every dimension $`d\ge1`$ and horizon $`n\ge2`$ some learner has, against every convex loss that is $`1`$-Lipschitz on the unit ball for the Euclidean norm and every sequence of noise laws that are $`1`$-subgaussian in the sense of the moment generating function, an integrable regret of expectation at most $`Cd^{22/15}\sqrt n\ln^s(2dn)`$. The noises are independent and independent of the learner's seed, their laws may differ from round to round, and they are chosen after the learner. Section 10.1 of the paper explains how the statement file writes the game.

## What is checked

- **Lean 4.** Theorem 1.1 is proved in Lean 4 with Mathlib, with no hypothesis, no `sorry` and no axiom beyond `propext`, `Classical.choice` and `Quot.sound` (`BcoDim.Oct30.theoremOct30`). The results of the literature that the proof uses are proved there too. Comparator, run as `lake comparator`, checks that the theorem proves the statement of `BcoDim/Challenge.lean`, a copy of the statement file that imports only Mathlib, uses no other axiom and is accepted by the Lean kernel (`config.json`). It checks in the same way `BcoDim.Sanity.hyps_satisfiable`: the hypotheses of the theorem can be met at every dimension and horizon (the constant loss `0` is 1-Lipschitz and convex, the point mass at `0` is 1-subgaussian), so the theorem is not vacuous. Every other numbered statement of the paper is a step of this proof; [`STATEMENTS.md`](STATEMENTS.md) gives the Lean declarations of each one.

The CI builds the package, reusing an earlier build from its cache or from the latest release. It fails on any other axiom, scans the sources for `sorry`, `admit` and `native_decide`, checks that the challenge copies the statement file, and runs Comparator.

Comparator also ran once with every checker that the Lean toolchain ships, on the build of v1.0.0 (`lake comparator --config config.json --paranoid`, in `code/replay/replay.sh`): leanchecker-paranoid, lean4lean, nanoda, con-leche, con-ron and the Lean kernel each accepted the export of the theorem and its witness, 83,720 declarations. The complete outputs are in `code/replay/`. The CI does not run this replay.

## Layout

| Path | Content |
| --- | --- |
| `BcoDim/Statement.lean` | the statement of Theorem 1.1 |
| `BcoDim/Oct30/` | the proof (Lean v4.37.0-rc1, Mathlib at the same version): `Model/` the game, the octave price and the reduction to it, the ranges of the scale, the near learner and the assembly of Theorem 1.1 (Sections 2 and 8, Appendix D); `Anchor/` the anchor learner (Section 4, Appendix A); `Width/` the Gaussian width of the first frame (Appendix B); `Stage/` one stage at a frozen centre (Section 5, Appendix C); `Count/` the accelerated method with a polar peel and the threshold oracles (Sections 6 and 7); `Interfaces/` the statements these parts share |
| `BcoDim/Vendor/AdversarialBco/` | the lemmas of adversarial-bco that the proof uses (Gaussian concentration, Gaussian moments, the surrogate loss, nets of the sphere), listed under Built on |
| `BcoDim/Sanity.lean` | the witness that the hypotheses of Theorem 1.1 can be met |
| `BcoDim/Challenge.lean`, `BcoDim/Solution.lean`, `config.json` | the Comparator challenge (the statement file copied by `code/formal-proof/challenge.sh`, the theorem and the witness with `sorry`), the module that proves them and the Comparator configuration |
| `paper/` | the TeX source |
| `code/formal-proof/` | the scripts of the CI: `clean_build.sh` (the build in dependency order), `challenge.sh` (writes and checks the challenge), `main_axioms.lean` (the axioms of the theorem), `facts.lean` (the badges), `to-module.pl` (the Lean module system header) |
| `code/replay/` | `replay.sh`, Comparator with every checker of the Lean toolchain, run once by hand on a built tree, and its outputs for v1.0.0 |

## Check and reuse

Fast check, with the build of the release:

```sh
lake exe cache get          # Mathlib, from its cache
lake build :release         # this package, from the release archive
lake build                  # the modules of LMLExplore, Tau Ceti and Statlib that the proof imports
rm -f .lake/build/lib/lean/BcoDim/Challenge.* .lake/build/ir/BcoDim/Challenge.*
lake comparator --config config.json
```

On one machine (4 cores of a Ryzen 9 5900X), `lake comparator` takes 4 min 18 s, with 1.6 GiB for its largest process and 6.0 GiB for the whole run, page cache included. The full build from an empty build directory, Mathlib from its cache, takes about half an hour at 4 threads (extrapolated from a run over two thirds of the modules), with at most 2.6 GiB for one Lean process.

Full check, from source:

```sh
lake exe cache get && code/formal-proof/clean_build.sh
rm -f .lake/build/lib/lean/BcoDim/Challenge.* .lake/build/ir/BcoDim/Challenge.*
lake comparator --config config.json
```

`lake comparator` builds and exports in a `bwrap` sandbox, so it needs bubblewrap and unprivileged user namespaces (on Ubuntu 24.04, `sysctl kernel.apparmor_restrict_unprivileged_userns=0`).

The replay with every checker, on a built tree: `code/replay/replay.sh`. On the machine above, under a 16 GB memory cap at 4 cores, it took 14 min, with 13.9 GiB for the whole run, page cache included.

As a dependency (Lean and Mathlib `v4.37.0-rc1`):

```toml
[[require]]
name = "stochastic-bco"
git = "https://github.com/mt0-svg/stochastic-bco"
rev = "v1.0.0"
```

then `lake update stochastic-bco`, `lake exe cache get` and `lake build`, which downloads the build archive of the release and compiles the modules of LMLExplore and the packages it brings that the proof imports.

## Built on

Each file that copies code from one of these sources names it in its header (repository, commit, file).

- [Lean 4](https://github.com/leanprover/lean4) and [Mathlib](https://github.com/leanprover-community/mathlib4) (Apache 2.0): the formalization; the toolchain's Comparator (`lake comparator`) checks the statement in CI.
- [adversarial-bco](https://github.com/mt0-svg/adversarial-bco) (Apache 2.0), commit `12ea203c8d15d60c1bd81ac7d4e89d227705ea24` (v2.5.0): Gaussian concentration for Lipschitz functions, Gaussian moments, the surrogate loss and nets of the sphere, in `BcoDim/Vendor/AdversarialBco/`, copied from `AdversarialBco/` and ported from Lean v4.34.1 to v4.37.0-rc1 (module names and namespace moved under `BcoDim.Vendor.AdversarialBco`; lemma names renamed by Mathlib updated, and proofs repaired where Mathlib changed); each file names its source file in its header.
- [Maiti2026Power](https://github.com/RemyDegenne/Maiti2026Power) of Rémy Degenne (Apache 2.0): gradient bounds and integrability under Gaussian laws, in `BcoDim/Vendor/AdversarialBco/Gauss/Integrability.lean`, ported through adversarial-bco from commit `b9431dd9b3811779479d1ea108e51268eb7b24ce`; at commit `e1d921f9ac6d3fc66bdbdfc93fd2d5fab2825faa`, the support function and the Gaussian width, in `BcoDim/Oct30/Interfaces/Stage/GaussianWidth.lean`, and the steps of the interpolation of Maurey and Pisier from Jensen's inequality to the rotation of a pair of Gaussian vectors, which `BcoDim/Oct30/Stage/Gauss/Pisier.lean` follows.
- [LMLExplore](https://github.com/LeanMachineLearning/LMLExplore) (Apache 2.0), commit `e2b4c53fb446645d0e125099f66b092c58d09abf`, a dependency: the method of mixtures (a mixture of supermartingales, Ville's inequality, the Gaussian integral), rank-one updates, positive operators and elliptical potentials (Appendix B); `BcoDim/Oct30/Width/SelfNorm.lean` follows its proof of `measure_exists_inner_ringInverse_designOp_ge_le` for frozen vector increments.
- [Tau Ceti](https://github.com/TauCetiProject/TauCeti) (Apache 2.0), commit `e0e414ce57522ba17560057ad0d7f2edab91bf0c`, brought by LMLExplore: the Prékopa and Leindler inequality, Gaussian integration by parts, Gaussian moments and the Hermite polynomials of the chaos expansion (Appendix B).
- [LeanMachineLearning](https://github.com/LeanMachineLearning/LML) (Apache 2.0), commit `859f9b0659861e7a9b66227c6a1a7dade324d6a8`, and [Statlib](https://github.com/stat-lib/statlib) (Apache 2.0), commit `8c95743db43600d829d675bf3f8675be65e1ef10`: dependencies of LMLExplore.
- [math](https://github.com/openai/math) of OpenAI (Apache 2.0), commit `3344da59991ed94f9ba711217b29c1d760badfa6`: the Gaussian density on a Euclidean space and the shift of a Gaussian law by a vector, copied from `lean/OAI/Probability/GaussianPropeller/Translation.lean` into `BcoDim/Oct30/Stage/Gauss/Shift.lean`.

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
