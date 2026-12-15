/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Unique minimisers over a moving set depend continuously on the parameter

A case of Berge's maximum theorem, in the form the projection of the perspective solve needs. On a set `S` of
parameters, let `Q θ` be a cost on a proper normed group `V`, jointly continuous in `(θ, v)` and coercive
(`κ ‖v‖² ≤ Q θ v`), and `C θ` a set whose graph `{(θ, x) | x ∈ C θ}` is closed and each point of which is a limit of
points that stay in `C θ'` for `θ'` near `θ` in `S`. If `f θ y` is the unique minimiser of `Q θ (· - y)` over `C θ`,
then `(θ, y) ↦ f θ y` is continuous on `S × V` (`continuousOn_argmin`).

The proof: near `(θ₀, y₀)` the values `f θ y` stay in a closed ball (they cost no more than a point `c₀` that stays in
`C θ`, and `Q` is coercive); a cluster point `a` of `f` there lies in `C θ₀` (the graph is closed) and costs no more
than any point that stays in `C θ` (the minimality of `f θ y` passes to the limit), hence than any point of `C θ₀`
(they are limits of such points), so `a = f θ₀ y₀`; a function that stays in a compact set and has a unique cluster
point converges to it.
-/

@[expose] public section

open Filter Topology Set

namespace BcoDim.Persp.ProjMeasAux

variable {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [ProperSpace V]

omit [ProperSpace V] in
/-- A cost continuous on `S × V` tends to its value along a parameter tending to `θ₀` within `S` and a point tending
to `v₀`. -/
theorem tendsto_cost {Y : Type*} {Q : X → V → ℝ} {S : Set X}
    (hQ : ContinuousOn (fun p : X × V => Q p.1 p.2) (S ×ˢ univ)) {θ₀ : X} (hθ₀ : θ₀ ∈ S) {v₀ : V}
    {l : Filter Y} {θ : Y → X} {v : Y → V} (hθ : Tendsto θ l (𝓝[S] θ₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun y => Q (θ y) (v y)) l (𝓝 (Q θ₀ v₀)) := by
  have h1 : ContinuousWithinAt (fun p : X × V => Q p.1 p.2) (S ×ˢ univ) (θ₀, v₀) := hQ _ ⟨hθ₀, trivial⟩
  have h2 : Tendsto (fun y => (θ y, v y)) l (𝓝[S ×ˢ univ] (θ₀, v₀)) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact hθ.prodMk hv
  exact h1.tendsto.comp h2

/-- **Continuity of unique minimisers** over a closed, inner semicontinuous family of sets. -/
theorem continuousOn_argmin (Q : X → V → ℝ) (C : X → Set V) (f : X → V → V) (S : Set X)
    (hQ : ContinuousOn (fun p : X × V => Q p.1 p.2) (S ×ˢ univ))
    {κ : ℝ} (hκ : 0 < κ) (hcoer : ∀ θ ∈ S, ∀ v, κ * ‖v‖ ^ 2 ≤ Q θ v)
    (hmem : ∀ θ ∈ S, ∀ y, f θ y ∈ C θ)
    (hmin : ∀ θ ∈ S, ∀ y, ∀ c ∈ C θ, Q θ (f θ y - y) ≤ Q θ (c - y))
    (huniq : ∀ θ ∈ S, ∀ y a, a ∈ C θ → (∀ c ∈ C θ, Q θ (a - y) ≤ Q θ (c - y)) → a = f θ y)
    (hcl : IsClosed {q : X × V | q.2 ∈ C q.1})
    (hin : ∀ θ ∈ S, ∀ c ∈ C θ, c ∈ closure {c' | ∀ᶠ θ' in 𝓝[S] θ, c' ∈ C θ'}) :
    ContinuousOn (fun p : X × V => f p.1 p.2) (S ×ˢ univ) := by
  rintro ⟨θ₀, y₀⟩ ⟨hθ₀, -⟩
  -- the filter at `(θ₀, y₀)` within `S × V` and its two projections
  set l := 𝓝[S ×ˢ univ] (θ₀, y₀) with hl
  have hlS : ∀ᶠ p in l, p.1 ∈ S := by
    filter_upwards [self_mem_nhdsWithin] with p hp using hp.1
  have hly : Tendsto (fun p : X × V => p.2) l (𝓝 y₀) :=
    (continuous_snd.tendsto (θ₀, y₀)).mono_left nhdsWithin_le_nhds
  have hlθ : Tendsto (fun p : X × V => p.1) l (𝓝[S] θ₀) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto (θ₀, y₀)).mono_left nhdsWithin_le_nhds, hlS⟩
  -- a point that stays in `C θ` near `θ₀`
  obtain ⟨c₀, hc₀⟩ : {c' | ∀ᶠ θ' in 𝓝[S] θ₀, c' ∈ C θ'}.Nonempty :=
    closure_nonempty_iff.1 ⟨_, hin θ₀ hθ₀ _ (hmem θ₀ hθ₀ y₀)⟩
  -- the values stay in a closed ball
  set M := Q θ₀ (c₀ - y₀) + 1 with hM
  have hQc : ∀ᶠ p in l, Q p.1 (c₀ - p.2) < M :=
    (tendsto_cost hQ hθ₀ hlθ (Tendsto.sub tendsto_const_nhds hly)).eventually_lt_const (by linarith)
  have hball : ∀ᶠ p in l, f p.1 p.2 ∈ Metric.closedBall (0 : V) (M / κ + ‖y₀‖ + 2) := by
    filter_upwards [hlS, hQc, hlθ.eventually hc₀, hly.eventually (Metric.ball_mem_nhds y₀ one_pos)]
      with p hpS hpQ hpc hpy
    have h1 := hcoer p.1 hpS (f p.1 p.2 - p.2)
    have h2 := hmin p.1 hpS p.2 c₀ hpc
    have h3 : ‖f p.1 p.2 - p.2‖ ^ 2 < M / κ := by
      rw [lt_div_iff₀ hκ]
      linarith
    have h4 : ‖f p.1 p.2 - p.2‖ ≤ 1 + M / κ := by
      nlinarith [sq_nonneg (‖f p.1 p.2 - p.2‖ - 1)]
    have h5 : ‖p.2‖ ≤ ‖y₀‖ + 1 := norm_le_of_mem_closedBall (Metric.ball_subset_closedBall hpy)
    rw [mem_closedBall_zero_iff]
    calc ‖f p.1 p.2‖ = ‖(f p.1 p.2 - p.2) + p.2‖ := by rw [sub_add_cancel]
      _ ≤ ‖f p.1 p.2 - p.2‖ + ‖p.2‖ := norm_add_le _ _
      _ ≤ M / κ + ‖y₀‖ + 2 := by linarith
  refine (isCompact_closedBall (0 : V) (M / κ + ‖y₀‖ + 2)).tendsto_nhds_of_unique_mapClusterPt hball ?_
  intro a _ ha
  -- the cluster point lies in `C θ₀`
  have haC : a ∈ C θ₀ := by
    by_contra hna
    have hopen : {q : X × V | q.2 ∉ C q.1} ∈ 𝓝 (θ₀, a) := hcl.isOpen_compl.mem_nhds hna
    rw [nhds_prod_eq] at hopen
    obtain ⟨t₁, ht₁, t₂, ht₂, hsub⟩ := mem_prod_iff.1 hopen
    have hfr := (ha.frequently (p := fun x => x ∈ t₂) ht₂).and_eventually
      (hlS.and ((hlθ.mono_right nhdsWithin_le_nhds).eventually ht₁))
    obtain ⟨p, hp2, hpS, hp1⟩ := hfr.exists
    exact hsub (mk_mem_prod hp1 hp2) (hmem p.1 hpS p.2)
  -- the cluster point costs no more than a point that stays in `C θ`
  have hle : ∀ c', (∀ᶠ θ' in 𝓝[S] θ₀, c' ∈ C θ') → Q θ₀ (a - y₀) ≤ Q θ₀ (c' - y₀) := by
    intro c' hc'
    by_contra hlt
    push Not at hlt
    have hG : Tendsto (fun r : (X × V) × V => Q r.1.1 (r.2 - r.1.2) - Q r.1.1 (c' - r.1.2)) (l ×ˢ 𝓝 a)
        (𝓝 (Q θ₀ (a - y₀) - Q θ₀ (c' - y₀))) := by
      have hθr : Tendsto (fun r : (X × V) × V => r.1.1) (l ×ˢ 𝓝 a) (𝓝[S] θ₀) := hlθ.comp tendsto_fst
      have hyr : Tendsto (fun r : (X × V) × V => r.1.2) (l ×ˢ 𝓝 a) (𝓝 y₀) := hly.comp tendsto_fst
      have har : Tendsto (fun r : (X × V) × V => r.2) (l ×ˢ 𝓝 a) (𝓝 a) := tendsto_snd
      exact (tendsto_cost hQ hθ₀ hθr (har.sub hyr)).sub
        (tendsto_cost hQ hθ₀ hθr (Tendsto.sub tendsto_const_nhds hyr))
    have hpos := hG.eventually_const_lt (sub_pos.2 hlt)
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hpos
    have hfr := (ha.frequently hpb).and_eventually (hpa.and (hlS.and (hlθ.eventually hc')))
    obtain ⟨p, hpb', hpa', hpS, hpc⟩ := hfr.exists
    have h1 := hab hpa' hpb'
    have h2 := hmin p.1 hpS p.2 c' hpc
    simp only at h1
    linarith
  -- hence than every point of `C θ₀`
  have hcont : Continuous fun v : V => Q θ₀ (v - y₀) := by
    rw [continuous_iff_continuousAt]
    intro v
    exact tendsto_cost hQ hθ₀ (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds, Eventually.of_forall fun _ => hθ₀⟩)
      ((continuous_id.sub continuous_const).tendsto v)
  have hamin : ∀ c ∈ C θ₀, Q θ₀ (a - y₀) ≤ Q θ₀ (c - y₀) := by
    intro c hc
    have hsub : closure {c' | ∀ᶠ θ' in 𝓝[S] θ₀, c' ∈ C θ'} ⊆ {v | Q θ₀ (a - y₀) ≤ Q θ₀ (v - y₀)} :=
      closure_minimal (fun c' hc' => hle c' hc') (isClosed_le continuous_const hcont)
    exact hsub (hin θ₀ hθ₀ c hc)
  exact huniq θ₀ hθ₀ y₀ a haC hamin

end BcoDim.Persp.ProjMeasAux
