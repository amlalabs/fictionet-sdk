import TcpLayer.Lemmas.NoHangs.Rank
import TcpLayer.Lemmas.NoHangs.ChosenClock
import TcpLayer.Lemmas.Timers.Progress.ProgressClause3
import TcpLayer.Step.NoHangs.PullNotTaken
import LayerNoHangs

/-! # No silent move of a due TCP raises `nhRank`

`rank_step_le`: `unsent` and `deferred` step the clock to `now`; with the
clock moved on `2 * (FAR - clock)` falls by 2, and with it kept the clock
was at or past `now`, so the wake that came was on the clock and counted. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)
open TcpProtoSpec.HostCalls (TcpHostConfig)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

theorem rank_step_le {now : U64} {s s' : Tcp M Bf Rn Rw Ow} {w : U64}
    (early : now.val < U64.max / 2)
    (p : ∃ l h, TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (ew : (tcpTakes mem).LayerInst.wake s = ok w) (le : w.val ≤ now.val)
    (st : Machines.Calls.Step (tcpTakes mem) now s false s') : nhRank mem s' ≤ nhRank mem s := by
  obtain ⟨l, h, rel⟩ := p
  have hfarv := seq.FAR_val
  have hmaxv : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  have hct : callTime now = now.val :=
    TcpLayerStepClock.callTime_of_lt (by rw [seq.FAR_val]; omega)
  obtain ⟨_, _, hRowsP, _, _⟩ := rel.witness
  obtain ⟨count, hcnt, _⟩ := hRowsP.1.count_ok
  have hfar := rel.clock_inv.clock_lt_far
  -- `unsent` and `deferred` step the clock to `now` after `prepare` kept it.
  have hclk : s.clock.val ≤ s'.clock.val ∧ now.val ≤ s'.clock.val := by
    cases st with
    | taken e => exact (pull_not_taken ⟨l, h, rel⟩ e).elim
    | unsent e u =>
      have h1 := TcpLayerTopTimersProgress.prepare_clock_le mem laws.rows _ _ now _ count hcnt hfar e
      have h2 := unsent_clock mem u
      omega
    | deferred e d =>
      have h1 := TcpLayerTopTimersProgress.prepare_clock_le mem laws.rows _ _ now _ count hcnt hfar e
      have h2 := deferred_clock mem d
      omega
  have hs' : s'.clock.val ≤ seq.FAR.val := by rw [seq.FAR_val]; scalar_tac
  unfold nhRank
  by_cases hkept : s'.clock.val = s.clock.val
  · -- The clock was at `now` or past it, so the wake that came was on it and counted.
    have hbit : ∃ w, (tcpTakes mem).LayerInst.wake s = ok w ∧ w.val ≤ s.clock.val ∧
        w.val < seq.FAR.val - 1 := ⟨w, ew, by omega, by omega⟩
    rw [ite_eq_left hbit]
    split <;> omega
  · split <;> split <;> omega

#print axioms rank_step_le

end TcpLayerNoHangs
