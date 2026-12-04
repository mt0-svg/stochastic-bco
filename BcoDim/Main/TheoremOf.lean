/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import BcoDim.Main.Top.At
public import BcoDim.Main.Top.FailSmall
public import BcoDim.Main.Runs
public import BcoDim.Main.Spec.Bill

@[expose] public section

/-!
# The theorem from the run's specifications

At the inputs `inputs18 k C a` of a valid learner constant `k` with `0 < k.Chor`, a constant `C ≥ 0` and a width
exponent `a` for which link 1 holds, the run of the octave at every large `n` fails at `0.46 G` with probability at
most `topFail P` and bills at most `topBill P` (`eventually_topAt`, from `topM_at` at the valid, positive points
where `ρ_v ≤ 1`), and `topBill P ≥ 0` there (`eventually_topBill_nonneg`). With `topFail P ≤ 4/5` at every large `n`
and the bill's asymptotics (`BillAsympSpec`), the runs' facts hold at every large `n`, and the theorem follows at
the learner constant `kStar` (`theoremOct18_of`). The count's run and its bill enter as `RunSpec` and `RunBillSpec`.
-/

namespace BcoDim.Main

open Anchor BcoDim.Count

/-- **The run's facts at every large `n`**, at the inputs `inputs18 k C a`. -/
theorem eventually_topAt {k : LGConst} {C : ℝ} {a : ℕ} (hk : k.Valid) (hChor : 0 < k.Chor) (hC : 0 ≤ C)
    (hL : Link1N k C a) (hRun : RunSpec) (hRunBill : RunBillSpec) :
    (inputs18 k C a).Eventually TopAt := by
  have hI := inputs18_valid (a := a) hk hChor hC
  obtain ⟨n0, h0⟩ := ((params_valid _ hI).and (posSpec _ hI)).and (eventually_linkRho_le_one hI hk hChor 1)
  refine ⟨n0, fun n hn G hG => ?_⟩
  obtain ⟨⟨hV, hp⟩, hρ⟩ := h0 n hn G hG
  obtain ⟨L, Om, St, Tm, h⟩ := topM_at ⟨inputs18 k C a, n, G⟩ hV hp hI rfl hC hL hρ hRun hRunBill
  exact ⟨_, h⟩

/-- The bill `topBill P` is nonnegative at every large `n`, at the inputs `inputs18 k C a`. -/
theorem eventually_topBill_nonneg {k : LGConst} {C : ℝ} {a : ℕ} (hk : k.Valid) (hChor : 0 < k.Chor)
    (hC : 0 ≤ C) : (inputs18 k C a).Eventually fun P => 0 ≤ topBill P := by
  have hI := inputs18_valid (a := a) hk hChor hC
  obtain ⟨n0, h0⟩ := (params_valid _ hI).and (posSpec _ hI)
  exact ⟨n0, fun n hn G hG => topBill_nonneg _ (h0 n hn G hG).1 (h0 n hn G hG).2 rfl hC⟩

/-- **The theorem from the run's specifications**: the count's run (`RunSpec`), its bill (`RunBillSpec`) and the
bill's asymptotics (`BillAsympSpec`) give `TheoremOct18`. -/
theorem theoremOct18_of (hRun : RunSpec) (hRunBill : RunBillSpec) (hBA : BillAsympSpec) : TheoremOct18 := by
  obtain ⟨C, a, hC, hL⟩ := link1N_kStar
  have hk := kStar_valid
  have hChor := kStar_Chor_pos
  have hI := inputs18_valid (a := a) hk hChor hC
  obtain ⟨CS, s, hB⟩ := hBA kStar C a hk hChor hC
  have hg : ((inputs18 kStar C a).E.g : ℝ) = 4 / 9 := by
    rw [show (inputs18 kStar C a).E = exps18 from rfl]
    norm_num [exps18]
  exact theoremOct18_of_runs hI.c1_pos hg
    (eventually_runsAt (eventually_topAt hk hChor hC hL hRun hRunBill) (eventually_topFail_le hk hChor hC)
      (eventually_topBill_nonneg hk hChor hC) hB)

end BcoDim.Main
