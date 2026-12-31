import LayerTcpAcceptance.RefitKeepsMemory

/-! # A `Tcp::refit` that takes one buffer and keeps the other

`keepsSend` leaves the old send buffer in the place and `keepsReceive` the old receive buffer; the rest is the memory
that came with the call. `CallAnswers` refuses both (`kept_send_buffer_refused`, `kept_receive_buffer_refused`): after a
`true` for memory without an octet the next OPEN must be refused, and a place with either buffer opens.

For memory of any size the text ties each buffer by itself: a SEND that is taken fits the send buffer
(`taken_send_fits`), and the window that a connection opens again tells its receive buffer (`window_tells_buffer` in
`WrongSizes.lean`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop
open fictionet_interface_streams.tcp (TcpHostAnswer TcpName)

set_option autoImplicit false

namespace TcpLayerAcceptance

/-- What a wrong `Tcp::refit` puts in the place, from the row that is there and the memory that came. -/
abbrev Keeps := ∀ {Bf Rn : Type}, conn.Conn Bf Rn → memory.RowMemory Bf Rn → memory.RowMemory Bf Rn

/-- `Tcp::refit` with what `keeps` makes of the memory that came. -/
def refitKeeping (keeps : Keeps) : Refit := fun mem s at_ replacement => do
  let found ← mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_
  match found with
  | some row => Tcp.refit mem s at_ (keeps row replacement)
  | none => Tcp.refit mem s at_ replacement

/-- The place gets the new receive buffer and keeps its send buffer. -/
def keepsSend : Refit := refitKeeping fun row replacement => { replacement with send := row.send_buffer.storage }

/-- The place gets the new send buffer and keeps its receive buffer. -/
def keepsReceive : Refit := refitKeeping fun row replacement => { replacement with receive := row.recv_buffer.storage }

end TcpLayerAcceptance
