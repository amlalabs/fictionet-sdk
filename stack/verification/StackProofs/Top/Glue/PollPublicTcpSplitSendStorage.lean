import StackProofs.Top.Glue.PollPublicTcpSplitSendRows
import StackProofs.Top.Glue.PollPublicTcpSplitSendExpiry
import StackProofs.Top.Glue.PollPublicTcpLifecycleRingBridge

/-! # Split sends on owned and borrowed storage -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- Both calls on one storage form: every literal result is described, on every table. -/
def TcpSplitSendsDescribed {TM TE B G C O : Type} (tcp : sockets.TcpMemory TM TE B G C O) : Prop :=
  ∀ (table : sockets.tcp.TcpSockets TM TE B G C O) (handle : sockets.TcpHandle),
    (∀ answer back written, sockets.tcp_data.TcpSockets.send_room tcp table handle = ok (answer, back) →
      TcpSendRoomCall tcp table handle written answer (back (tcpRoomReturned answer written))) ∧
    ∀ count answer after, sockets.tcp_data.TcpSockets.send_written tcp table handle count = ok (answer, after) →
      TcpSendWrittenCall tcp table handle count answer after

theorem vecTcpSockets_split_sends : TcpSplitSendsDescribed vecTcpSocketsMemory := by
  exact fun _ _ => ⟨fun _ _ _ ran => .of_run vecTcpEntriesLawful ran, fun _ _ _ ran => .of_run vecTcpEntriesLawful ran⟩

theorem borrowTcpSockets_split_sends : TcpSplitSendsDescribed borrowTcpSocketsMemory := by
  exact fun _ _ => ⟨fun _ _ _ ran => .of_run borrowTcpEntriesLawful ran, fun _ _ _ ran => .of_run borrowTcpEntriesLawful ran⟩

end StackGlue.Poll
