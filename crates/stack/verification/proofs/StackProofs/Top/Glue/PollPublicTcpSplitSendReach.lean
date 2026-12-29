import StackProofs.Top.Glue.PollTcpSendInPlaceRefusalsCore
import StackProofs.Top.Glue.PollPublicTcpSplitSendState

/-! # The write into a lent room, as a call of the joined layers

The octets a caller leaves in the room are in the connection's storage from then on,
and no SEND was made. The calls recorded so far have no such step, so it is added as
its own: it writes the run lent and answers it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines Machines.Calls Machines.Storage
open TcpLayerTopInv (TcpStorageLaws)
open TcpLayerTopFrameSendHeld (RowsHeld)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM B G C O : Type}

/-- A TCP relation that a write in the free room of a send buffer does not disturb:
the same calls and the same events explain the host after it. -/
def TcpRoomWriteKept {E Ev : Type} {mem : memory.Memory TM B G C O} (laws : TcpStorageLaws mem)
    (Rel : fictionet_layer_tcp.Tcp TM B G C O → List E → List Ev → Prop) : Prop :=
  ∀ {host rows log events}, RowsHeld mem laws host rows → Rel host log events →
    Rel { host with rows := rows } log events

/-- The TCP relation of the public theorems is one. -/
theorem openResolution_roomWriteKept {mem : memory.Memory TM B G C O} {laws : TcpStorageLaws mem}
    {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} :
    TcpRoomWriteKept laws (TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu) := by
  exact fun held related => related.of_rowsHeld held

end StackGlue.Poll
