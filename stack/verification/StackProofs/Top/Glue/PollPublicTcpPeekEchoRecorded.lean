import StackProofs.Effect.Sockets.TcpPeekSlice
import StackProofs.Top.Glue.PollPublicRoutedMixedRecorded

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- A native echo fragment reads without consuming, sends the peeked prefix,
and consumes the actual count accepted by the same TCP handle. -/
structure NativeTcpPeekEcho
    (tcp : sockets.TcpMemory TM TE B G C O) (h : sockets.TcpHandle)
    (before after : State) where
  scratch : Slice U8
  peeked : Slice U8
  peekCount : Usize
  peekedState : TcpSocks
  payload : Slice U8
  sentCount : Usize
  sentState : TcpSocks
  consumedState : TcpSocks
  peek : sockets.tcp_data.TcpSockets.peek_slice tcp before.sockets.tcp h scratch =
    ok (.Ok peekCount, peekedState, peeked)
  offered : payload.val = peeked.val.take peekCount.val
  offerCount : payload.length = peekCount.val
  sentPositive : 0 < sentCount.val
  sentFits : sentCount.val ≤ payload.length
  rowReady : ∀ at_ row,
    layer.Rows.row
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      before.sockets.tcp.host.rows at_ = ok (some row) →
    row.orphaned = false ∧ (tcpCallClock before.sockets.tcp).val ≤ row.now.val
  send : sockets.tcp_data.TcpSockets.send_slice tcp peekedState h payload =
    ok (.Ok sentCount, sentState)
  consume : sockets.tcp_data.TcpSockets.consume tcp sentState h sentCount = ok (.Ok (), consumedState)
  returned : after = { before with sockets := { before.sockets with tcp := consumedState } }

/-- The native call trace retains the peek buffer, exact send return, and
matching consume count, with the real intermediate socket state. -/
def NativeTcpPeekEcho.recordedCalls {h : sockets.TcpHandle} {before after : State}
    (echo : NativeTcpPeekEcho tcp h before after) (deviceMtu : U32) :
    NativeMixedDeferredCalls driver tcp udp deviceMtu before after :=
  let shown : State := { before with sockets := { before.sockets with tcp := echo.peekedState } }
  have frame := (StackEffect.tcpSockets_peek_slice_effect.mp echo.peek).frame
  let sent : State := { before with sockets := { before.sockets with tcp := echo.sentState } }
  .mixed (.peek_slice (after := shown) h echo.scratch echo.peeked (.Ok echo.peekCount) echo.peekedState echo.peek
      rfl rfl rfl) <|
  .mixed (.send_slice (after := sent) h echo.payload (.Ok echo.sentCount) echo.sentState
      (fun at_ row read _ _ _ => by
        rw [show shown.sockets.tcp = _ from frame] at read ⊢; exact echo.rowReady at_ row read) echo.send rfl rfl rfl) <|
  .mixed (.consume h echo.sentCount (.Ok ()) echo.consumedState echo.consume
      (congrArg (·.ifaceState) echo.returned)
      (congrArg (·.dev) echo.returned)
      (congrArg (·.sockets) echo.returned)) <|
  .nil after

theorem NativeTcpPeekEcho.peeked_bytes_partition {h : sockets.TcpHandle} {before after : State}
    (echo : NativeTcpPeekEcho tcp h before after) :
    (echo.payload.val.take echo.sentCount.val).length = echo.sentCount.val ∧
    echo.payload.val.take echo.sentCount.val ++ echo.payload.val.drop echo.sentCount.val =
      echo.peeked.val.take echo.peekCount.val := by
  constructor
  · rw [List.length_take]
    exact min_eq_left echo.sentFits
  · rw [List.take_append_drop]
    exact echo.offered

theorem NativeTcpPeekEcho.full_offer {h : sockets.TcpHandle} {before after : State}
    (echo : NativeTcpPeekEcho tcp h before after) (full : echo.sentCount = echo.peekCount) :
    echo.payload.val.take echo.sentCount.val = echo.peeked.val.take echo.peekCount.val ∧
    echo.payload.val.drop echo.sentCount.val = [] := by
  have size : echo.sentCount.val = echo.payload.val.length := by
    rw [full]
    exact echo.offerCount.symm
  rw [size]
  simp [echo.offered]

#print axioms NativeTcpPeekEcho.recordedCalls
#print axioms NativeTcpPeekEcho.peeked_bytes_partition
#print axioms NativeTcpPeekEcho.full_offer

end StackGlue.Poll
