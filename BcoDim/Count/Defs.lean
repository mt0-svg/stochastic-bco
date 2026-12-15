/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Lib.Probability.Gaussian.GaussianWidth
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import BcoDim.Lib.Bandit.N3.Run

@[expose] public section

/-!
# The parameters, the frame and the regime of an octave (the frame facts of Section "The accelerated method" of version 1.2 of the paper)

Everything is written in the frame coordinates `y` of the octave (the physical point is `m + L y`): the loss of the
octave is `φ y = ψ (m + L y)`, observed with unit Gaussian noise; its plays are billed at most `φ - ψ⋆`.

* `gaussianScaled σ`: the law `N(0, σ² I)` on `E`.
* `smoothed φ s`: the smoothed loss `f̂ y = E φ (y + s W)`, `W ∼ N(0, I)`.
* `freeEnergy f̂ ν γ`, `gibbsMean f̂ ν γ`: `Φ c = -ν log ∫ e^{-f̂(c+x)/ν} N(0, νγ I)(dx)` and the mean `m c` of the Gibbs
  law `π^c ∝ e^{-f̂(c+·)/ν} N(0, νγ I)` (Lemma 4.2 of the paper); `∇Φ c = -m c / γ`.
* `OctParams`: the dimension `n`, the accuracy `G` (written `G'` in the notes), the probe scale `s`, the depth `D`, the
  padding `R`, and the constants of a stage (`C₀`, `M`, `B₀`, `C_L`, `C_pad`); the derived step `γ = R²/G`, number of
  stages `K = ⌈8√2 D/R⌉`, thresholds `τ₀ = G/40`, `τ₁ = 3G/80`, cap `N_tot = K + ⌈3.91·10⁵ (D/R)²⌉`.
* `Regime`: (R), the inequalities that the stage's lemma uses (the terms with their shares), and the conditions on
  `C₀`, `M`, `B₀`.
* `OctFrame`: (F1) to (F4) for a loss, a lower bound, a comparator `v`, a start `x₀` and a far body `K_out`, the
  width being `gaussianWidth K_out (stdGaussian E)`.
* (F5), the threshold oracle: a machine from a direction to a flag and a point (`(true, p)` returns `p`,
  `(false, _)` is a stop), run against the octave's loss `φ`. `ThresholdOracleN` is (F5) under every noise of the
  noise class of Lemma 2.1 of the paper, the oracle being fixed before the noise.

The procedures of the octave are machines playing frame points against the oracle `φ` with unit noise, billed at
`ENNReal.ofReal (φ - ψ⋆)` (`octBill`).
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace ENNReal

open BcoDim.Lib BcoDim.Lib.Bandit

namespace BcoDim.Count

section Gauss

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The law `N(0, σ² I)` on `E`. -/
noncomputable def gaussianScaled (σ : ℝ) : Measure E := (stdGaussian E).map fun w => σ • w

/-- The smoothed loss `f̂ y = E φ (y + s W)`. -/
noncomputable def smoothed (φ : E → ℝ) (s : ℝ) (y : E) : ℝ := ∫ w, φ (y + s • w) ∂stdGaussian E

/-- The partition function `Z c = ∫ e^{-f̂(c+x)/ν} N(0, νγ I)(dx)`. -/
noncomputable def partitionFn (fh : E → ℝ) (ν γ : ℝ) (c : E) : ℝ :=
  ∫ x, Real.exp (-fh (c + x) / ν) ∂gaussianScaled (Real.sqrt (ν * γ))

/-- The free energy `Φ c = -ν log Z c`. -/
noncomputable def freeEnergy (fh : E → ℝ) (ν γ : ℝ) (c : E) : ℝ := -ν * Real.log (partitionFn fh ν γ c)

/-- The mean of the Gibbs law `π^c ∝ e^{-f̂(c+·)/ν} N(0, νγ I)`. -/
noncomputable def gibbsMean (fh : E → ℝ) (ν γ : ℝ) (c : E) : E :=
  (partitionFn fh ν γ c)⁻¹ • ∫ x, Real.exp (-fh (c + x) / ν) • x ∂gaussianScaled (Real.sqrt (ν * γ))

/-- The bill of a play of the octave at `y`: `φ y - ψ⋆`. -/
noncomputable def octBill (φ : E → ℝ) (ψs : ℝ) (y : E) : ℝ≥0∞ := ENNReal.ofReal (φ y - ψs)

end Gauss

/-- The parameters of an octave and the constants of its stages. -/
structure OctParams where
  /-- The dimension. -/
  n : ℕ
  /-- The accuracy (`G'`). -/
  G : ℝ
  /-- The probe scale (`1/κ` at the top level). -/
  s : ℝ
  /-- The depth. -/
  D : ℝ
  /-- The padding. -/
  R : ℝ
  /-- The temperature constant of a stage, `ν = G/(4 C₀ n)`. -/
  C0 : ℝ
  /-- The relaxation times of a stage. -/
  M : ℕ
  /-- The antithetic pairs of a step of a stage. -/
  B0 : ℕ
  /-- The norm constant of the frame, `‖L‖ ≤ C_L n^{-1/2}` (`√2` for the anchor's frames). -/
  CL : ℝ
  /-- The constant of the padding condition. -/
  Cpad : ℝ

namespace OctParams

variable (P : OctParams)

/-- The step `γ = R²/G` of the free energy. -/
noncomputable def γ : ℝ := P.R ^ 2 / P.G
/-- The step `γa = γ/2` of the accelerated method. -/
noncomputable def γa : ℝ := P.γ / 2
/-- The temperature `ν = G/(4 C₀ n)`. -/
noncomputable def ν : ℝ := P.G / (4 * P.C0 * P.n)
/-- The ratio `r = D/R`. -/
noncomputable def r : ℝ := P.D / P.R
/-- The number of stages `K = ⌈8√2 D/R⌉`. -/
noncomputable def K : ℕ := ⌈8 * Real.sqrt 2 * P.D / P.R⌉₊
/-- The threshold `τ₀ = G/40`. -/
noncomputable def τ0 : ℝ := P.G / 40
/-- The threshold `τ₁ = 3G/80`. -/
noncomputable def τ1 : ℝ := 3 * P.G / 80
/-- The cap on the oracle calls of a run, `K + ⌈3.91·10⁵ (D/R)²⌉`. -/
noncomputable def Ntot : ℕ := P.K + ⌈391000 * (P.D / P.R) ^ 2⌉₊
/-- The probe precision `κ = 1/s`. -/
noncomputable def κ : ℝ := 1 / P.s
/-- The step `η = G/(C₀ κ² n)` of the chain of a stage. -/
noncomputable def η : ℝ := P.G / (P.C0 * P.κ ^ 2 * P.n)
/-- The relaxation time `T = γ/η` of a stage, in plays. -/
noncomputable def T : ℝ := P.γ / P.η
/-- The steps of a batch, `h = B₀ η`. -/
noncomputable def h : ℝ := P.B0 * P.η
/-- The relaxation time in batches, `T_B = T/B₀`. -/
noncomputable def TB : ℝ := P.T / P.B0
/-- The bias constant of a stage, `L₀ = √5 G/(2 √(M C₀ n) R)` (Lemma 4.5 of the paper). -/
noncomputable def L0 : ℝ := Real.sqrt 5 * P.G / (2 * Real.sqrt (P.M * P.C0 * P.n) * P.R)
/-- The smoothness bound `L_U` of the potential of a stage. -/
noncomputable def LU : ℝ := 5 / 2 * P.CL * P.κ * Real.sqrt (2 / π) / Real.sqrt P.n + 1 / P.γ
/-- The Laplacian bound `Λ` of the potential of a stage. -/
noncomputable def Λ : ℝ := 5 / 2 * P.CL * P.κ + P.n / P.γ
/-- The squared `W₂` bias of the discretisation. -/
noncomputable def W2sq : ℝ :=
  4 / 3 * P.h ^ 2 * P.ν * P.LU * P.Λ * P.γ + P.h ^ 2 * P.γ ^ 2 * (P.LU ^ 2 * P.ν * P.Λ +
    9 * P.CL ^ 2 * P.κ ^ 4 * P.ν ^ 2)

end OctParams

/-- The regime (R) of an octave: the terms of Lemma 4.5 of the paper as the accelerated method of Section "The accelerated method" of version 1.2 of the
paper uses them, each below its share (`s r² ≪ n^{1/2}`, `s² r⁵ ≪ n C₀`, `r ≪ n^{3/8}`, `r ≤ n^{1/4}` and
`r^{3/2} ≪ n^{1/2}`), the conditions on the constants of a stage, as Lemma 4.5 of the paper states them. The failure
budget `p_st = (R/D)²/(32 K)` of a stage splits as `(R/D)²/(64 K)` for the term (b2), `(R/D)²/(128 K)` for the
Gaussian tails (`fail_n`) and `(R/D)²/(128 K)` for the noise event (`fail_noise`). -/
structure Regime (P : OctParams) : Prop where
  pos_n : 1 ≤ P.n
  pos_G : 0 < P.G
  G_le : P.G ≤ 1
  pos_s : 0 < P.s
  s_le : P.s ≤ 1
  lag : 1 / P.s ≤ (P.n : ℝ) ^ (1 / 4 : ℝ)
  pos_R : 0 < P.R
  R_le_D : P.R ≤ P.D
  CL_pos : 0 < P.CL
  /-- `C₀ ≥ 25 log(250 C_L R/(G √n))`, and `C₀ ≥ 25` (Lemma 4.2 of the paper). -/
  C0_ge : 25 * Real.log (250 * P.CL * P.R / (P.G * Real.sqrt P.n)) ≤ P.C0 ∧ 25 ≤ P.C0
  /-- `M ≥ max(6, log(4·10⁴ D/R))`. -/
  M_ge : 6 ≤ P.M ∧ Real.log (40000 * P.r) ≤ P.M
  /-- `B₀ = ⌈n^{3/4}⌉`. -/
  B0_eq : P.B0 = ⌈(P.n : ℝ) ^ (3 / 4 : ℝ)⌉₊
  /-- (b): `K · 4000 · (item 3) ≤ 1/64`, item 3 being `(D/γ) √(75 C_L² η γ)/G`. -/
  term_b : P.K * 4000 * (P.D / P.γ * Real.sqrt (75 * P.CL ^ 2 * P.η * P.γ) / P.G) ≤ 1 / 64
  /-- `r ≤ n^{1/4}` (term A of item 5). -/
  r_le : P.r ≤ (P.n : ℝ) ^ (1 / 4 : ℝ)
  /-- (b2): the bill off the good event, Markov's inequality on the second moment of item 3,
  `K · 4000² · (D/γ)² · 75 C_L² η γ/G² · r² ≤ 1/64` (share `1/64`, so that a stage fails with probability at most
  `(R/D)²/(32 K)` in Lemma 4.5 of the paper). -/
  term_b2 : P.K * 4000 ^ 2 * (P.D / P.γ) ^ 2 * (75 * P.CL ^ 2 * P.η * P.γ) / P.G ^ 2 * P.r ^ 2 ≤ 1 / 64
  /-- (c4): item 4, `(D/γ) √(2R²/(C₀ B₀))/G ≤ 1/4000`. -/
  term_c4 : P.D / P.γ * Real.sqrt (2 * P.R ^ 2 / (P.C0 * P.B0)) / P.G ≤ 1 / 4000
  /-- (c5): item 5 with the burn-in, at most `1/4000`. -/
  term_c5 : P.D / P.γ * (4 * Real.sqrt P.W2sq) / P.G +
      P.D / P.γ * Real.exp (-(P.M : ℝ)) * (Real.sqrt (P.R ^ 2 / (2 * P.C0) + 16 * P.R ^ 2) +
        4 * Real.sqrt P.W2sq) / P.G ≤ 1 / 4000
  /-- `16 h L_U ≤ 1` (the contraction `h ≤ 2/(L+m)`, the denominator of Lemma D.4 of the paper). -/
  hLU_le : 16 * P.h * P.LU ≤ 1
  /-- On the span, at the confidence `δ' = n^{-2}`, with the constant `π/2` of Lemma D.5 of the paper,
  `D L₀ ((π/2) √(K + 1) + √(2 log(n²)))/G ≤ 1/4000` (the spans have dimension at most `K + 1`: the span at the
  start holds `x₀` and the direction of the second frame). -/
  term_e : P.D * P.L0 * (Real.pi / 2 * Real.sqrt (P.K + 1) + Real.sqrt (2 * Real.log ((P.n : ℝ) ^ 2))) / P.G ≤
    1 / 4000
  /-- (f): the Euclidean fluctuation scale `γ L₀ √n / R ≤ 1`. -/
  term_f : P.γ * P.L0 * Real.sqrt P.n / P.R ≤ 1
  /-- `T_B ≥ 10` (Lemma 4.5 of the paper). -/
  TB_ge : 10 ≤ P.TB
  /-- `432 C_L² ≤ n` (Lemma 4.5 of the paper, and the second moment of the final stage). -/
  CL_n : 432 * P.CL ^ 2 ≤ P.n
  /-- `C_pad ≥ 160 √5 π` (on `K_out`, Lemma D.5 of the paper). -/
  Cpad_ge : 160 * Real.sqrt 5 * Real.pi ≤ P.Cpad
  /-- The three Gaussian tails of item 6, at the share `(R/D)²/(128 K)` of the failure budget:
  `384 K r² ≤ n²`. -/
  fail_n : 384 * P.K * P.r ^ 2 ≤ (P.n : ℝ) ^ 2
  /-- The noise event (Chebyshev on the `χ²` sums), at the share `(R/D)²/(128 K)` of the failure budget:
  `2200 K r² B₀² ≤ M T`. -/
  fail_noise : 2200 * P.K * P.r ^ 2 * (P.B0 : ℝ) ^ 2 ≤ P.M * P.T

section Frame

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- (F1) to (F4), the frame facts of Section "The accelerated method" of version 1.2 of the paper, in the frame coordinates: the loss `φ` of the octave
(convex, `(5/2) C_L n^{-1/2}`-Lipschitz, at least `ψs`), the comparator `v`, the start `x₀`, and the far body `K_out`
with the padding condition. That a play at `y` returns `φ y` plus unit Gaussian noise and is billed at most
`φ y - ψs` is the semantics of a `Machine` run against the oracle `φ` with the bill `octBill φ ψs`. -/
structure OctFrame (P : OctParams) (φ : E → ℝ) (ψs : ℝ) (v x0 : E) (Kout : Set E) : Prop where
  dim : Module.finrank ℝ E = P.n
  convex : ConvexOn ℝ Set.univ φ
  lip : ∀ x y, |φ x - φ y| ≤ 5 / 2 * P.CL / Real.sqrt P.n * ‖x - y‖
  lower : ∀ y, ψs ≤ φ y
  /-- (F2) -/
  comp_norm : ‖v‖ ≤ P.D
  comp_val : smoothed φ P.s v ≤ ψs + P.G / 40
  /-- (F3) -/
  start_dist : ‖x0 - v‖ ≤ (1 + Real.sqrt 2) * P.D
  start_val : smoothed φ P.s x0 ≤ ψs + 1.025 * P.G
  /-- (F4) -/
  kout_convex : Convex ℝ Kout
  kout_zero : (0 : E) ∈ Kout
  kout_v : v ∈ Kout
  kout_ball : Kout ⊆ Metric.closedBall 0 (3 * P.D)
  kout_bdd : Bornology.IsBounded Kout
  padding : P.Cpad * (BcoDim.Lib.gaussianWidth Kout (stdGaussian E) + P.D * Real.sqrt (2 * Real.log 128)) /
    Real.sqrt (P.C0 * P.n) ≤ P.R

/-- The output of a run of a machine from the input `i`, on the seed `ω` and the noise `z`. -/
noncomputable def runOut {X ι α : Type} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace α]
    (M : BcoDim.Lib.Bandit.Machine X ι α) (ℓ : X → ℝ) (i : ι) (ω : M.Ω) (z : ℕ → ℝ) : α :=
  M.out (M.final ℓ (M.init i ω) z)

/-- The good answers of a threshold oracle at the direction `g`: a returned point lies in `K_out`, a stop certifies
`⟪g, v⟫ ≤ τ₁`. -/
def OracleGood (P : OctParams) (v : E) (Kout : Set E) (g : E) (o : Bool × E) : Prop :=
  (o.1 = true → o.2 ∈ Kout) ∧ (o.1 = false → ⟪g, v⟫ ≤ P.τ1)

/-- (F5) under every noise of the noise class of Lemma 2.1 of the paper: the paths as in the threshold oracle,
the good answers for each `N ∈ noiseN3`, the oracle being fixed before the noise. -/
structure ThresholdOracleN (P : OctParams) (cp δL : ℝ) (φ : E → ℝ) (v : E) (Kout Dir : Set E)
    (O : BcoDim.Lib.Bandit.Machine E E (Bool × E)) : Prop where
  bound : ∀ g ω z, (runOut O φ g ω z).1 = true →
    ‖(runOut O φ g ω z).2‖ ≤ cp * P.D ∧ P.τ1 - P.τ0 / 8 < ⟪g, (runOut O φ g ω z).2⟫
  good : ∀ N ∈ noiseN3, ∀ g ∈ Dir, O.olawN N φ g {o | ¬ OracleGood P v Kout g o} ≤ ENNReal.ofReal δL

end Frame

end BcoDim.Count
