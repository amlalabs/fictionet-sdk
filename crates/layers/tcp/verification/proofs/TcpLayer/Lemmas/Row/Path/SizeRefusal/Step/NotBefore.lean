import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed

/-! # The not-before clauses of a TIME-WAIT row after a lowering size refusal

`TcpLayerTopHandshakeArriveIcmpEnd.path_reduction_not_before_checks` gives the
`NotBeforeInv` clauses of the row a path reduction writes outside TIME-WAIT.
A size refusal also meets the ACK a TIME-WAIT row owes. `limit_segment`
writes no timer, so the 2 MSL deadline stays, and the reduction it logs does
not move the TIME-WAIT anchor of the log (`twAnchor_snoc_reduced_in_tw`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerSizeRefusal

variable {M Bf Rn Rw Ow : Type}

/-- `twAnchor` is unchanged by appending a path reduction once in TIME-WAIT. -/
theorem twAnchor_snoc_reduced_in_tw (a : Agreed) (p : List Event) (t L : Nat)
    (htw : timeWait a p = true) :
    twAnchor a (p ++ [.pathMtuReduced t L]) = twAnchor a p := by
  unfold twAnchor
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  dsimp only
  split <;> simp [htw]

/-- The `NotBeforeInv` clauses of a TIME-WAIT row whose send MSS, path MSS,
congestion window and SMSS a size refusal rewrote, against the log with the
reduction. -/
theorem size_not_before_checks_tw
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {sClock final : Tcp M Bf Rn Rw Ow} {cs csNext : Nat → List (Inc Msg)}
    {clockLog batch : List (CallsEv Msg)} {t : Nat}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {incPath next : Inc Msg}
    {pathMss sendMss congestionMss congestionWindow : U64} {owes : Bool} {stored : flight.Flight Rn}
    (step : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws sClock final cs csNext
      clockLog batch t at_ row row1 init incPath next)
    (pathNotBefore : NotBeforeInv deviceMtu mem laws sClock cs clockLog)
    (oldActive : ActiveRowInc deviceMtu mem laws sClock cs clockLog at_ row incPath)
    (timeWaitRow : row.state = .TimeWait)
    {reducedAt limit : Nat}
    (proto : next.proto = incPath.proto ++ [.pathMtuReduced reducedAt limit])
    (agreed : next.agreed = incPath.agreed)
    (rowShape : row1 = { row with
      owes := owes,
      incarnation.agreed := { row.agreed with send_mss := sendMss },
      incarnation.send_cold := { row.send_cold with path_mss := pathMss },
      incarnation.congestion := { row.congestion with cwnd := congestionWindow, mss := congestionMss },
      flight := stored })
    (keepsOwes : row.owes = true → row1.owes = true)
    (L' : List (CallsEv Msg) := clockLog ++ batch) :
    TcpLayerTopFrameHostDue.ChangedNotBefore deviceMtu mem laws final csNext
      L' at_ row1 next := by
  have selectedPath := step.slot
  refine
    { rto_floor := fun _ => ?_
      persist_floor := fun _ => ?_
      persist_at_una := fun _ => ?_
      time_wait_exact := fun _ => ?_
      time_wait_only := ?_
      user_timeout_valid := ?_
      idle_positive_and_eligible := ?_
      idle_deadlines_exact := ?_
      rtt_min_floor := ?_
      timers_wake_eq := ?_ }
  · rw [rowShape]; exact pathNotBefore.rto_floor at_ row incPath oldActive
  · rw [rowShape]; exact pathNotBefore.persist_floor at_ row incPath oldActive
  · rw [rowShape]
    exact (pathNotBefore.persist_at_una at_ row incPath oldActive).clock_mono step.clk_le
  · intro _
    have old := pathNotBefore.time_wait_exact at_ row incPath oldActive timeWaitRow
    have four : HasFourTuple row.state := by rw [timeWaitRow]; trivial
    have inTimeWait : timeWait incPath.agreed incPath.proto = true := by
      have read := (oldActive.2.2.2.state_sync four).1
      rw [timeWaitRow] at read
      exact read
    rw [rowShape, agreed, proto,
      twAnchor_snoc_reduced_in_tw _ _ _ _ inTimeWait]
    exact old
  · rw [rowShape]; exact pathNotBefore.time_wait_only at_ row selectedPath
  · rw [rowShape]; exact pathNotBefore.user_timeout_valid at_ row selectedPath
  · rw [rowShape]; exact pathNotBefore.idle_positive_and_eligible at_ row selectedPath
  · have mask : row1.cold_mask = row.cold_mask := by rw [rowShape]
    have old := pathNotBefore.idle_deadlines_exact at_ row selectedPath
    refine ⟨by rw [rowShape]; exact old.1, by rw [rowShape]; exact old.2.1,
      by rw [rowShape]; exact old.2.2.1, by rw [rowShape]; exact old.2.2.2.1, ?_⟩
    exact old.2.2.2.2.frame (by rw [rowShape]) (by rw [rowShape]) (by rw [rowShape])
      (by rw [rowShape]) (by rw [rowShape]) (by rw [rowShape]) (by rw [rowShape])
      (by rw [rowShape]) (by rw [rowShape])
      (fun ready eligible => (ready (by rw [rowShape] at eligible; exact eligible)).imp keepsOwes
        (fun put => by rw [mask]; exact put))
  · rw [rowShape]; exact pathNotBefore.rtt_min_floor at_ row selectedPath
  · rw [rowShape]; exact pathNotBefore.timers_wake_eq at_ row selectedPath

end TcpLayerSizeRefusal
