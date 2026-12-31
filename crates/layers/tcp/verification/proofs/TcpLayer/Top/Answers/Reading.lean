import TcpLayer.Top.Answers.Host
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.TcpTopRel

/-! # What the row says of the last connection log of its name

In the invariant's reading: a CLOSE was made exactly when the row's FIN is queued or sent, and a
TIME-WAIT the host finds over has run 2 MSL since its last start. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerStepClock

set_option autoImplicit false

namespace TcpLayerAnswers

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {slot : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- The application made its CLOSE exactly when the row's FIN is queued or sent. -/
theorem closeCall_iff (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l slot row inc) :
    (entries inc.log).any Entry.closeCall = true ↔ row.send.fin ≠ .None := by
  have matched := active.2.2.2
  by_cases listens : row.state = .Listen
  · have none_ := ((rows.pre_sync_clean slot row active.1).2.1 listens).1
    refine ⟨fun called => ?_, fun sent => absurd none_ sent⟩
    obtain ⟨e, member, isClose⟩ := List.any_eq_true.mp called
    have allowed := (matched.listen_sync listens).2.2.2.2.1 e member
    cases e with
    | user t c =>
      cases c with
      | close => cases allowed
      | _ => cases isClose
    | _ => cases isClose
  · have four : HasFourTuple row.state := by
      have open_ := active.2.1
      cases state : row.state <;> trivial
    exact (matched.fin_called_iff four).symm

/-- In the states that refuse a second CLOSE the FIN is queued or sent. -/
theorem fin_of_closing (active : ActiveRowInc deviceMtu mem laws s cs l slot row inc)
    (closing : ClosingState row.incarnation.state) : row.send.fin ≠ .None := by
  refine active.2.2.2.fin_in_closing ?_
  change ClosingState row.state at closing
  cases state : row.state <;> rw [state] at closing <;> simp_all [ClosingState]

/-- A TIME-WAIT the host finds over at `now` has run 2 MSL by the host's clock, or by the call's. -/
theorem time_wait_over (bounds : NotBeforeInv deviceMtu mem laws s cs l)
    (clock : s.clock.val < seq.FAR.val)
    (active : ActiveRowInc deviceMtu mem laws s cs l slot row inc) {now : U64}
    (over : isTimeWaitDue row (effNow s now) = true) :
    timeWait inc.agreed inc.proto = true ∧
      (twAnchor inc.agreed inc.proto + 2 * mslMs ≤ now.val ∨
        twAnchor inc.agreed inc.proto + 2 * mslMs ≤ s.clock.val) := by
  obtain ⟨state, reached⟩ := (isTimeWaitDue_eq_true_iff row _).mp over
  have four : HasFourTuple row.state := by rw [state]; trivial
  refine ⟨by rw [(active.2.2.2.state_sync four).1, state], ?_⟩
  have ran := effNow_val s now
  have read := callTime_le now
  have below := callTime_lt_far now
  rcases reached with ⟨finite, passed⟩ | ⟨far, -⟩
  · have exact_ := (bounds.time_wait_exact slot row inc active state).1
    omega
  · rw [far] at ran
    omega

end TcpLayerAnswers
