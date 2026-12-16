import StackProofs.Top.Glue.PollPublicUdpSelectedBindSegments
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

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- What goes back to the send buffer: `written` in the first run, the second as it was. -/
def tcpRunsWritten (written : Slice U8) : Option (Slice U8 × Slice U8) → Option (Slice U8 × Slice U8)
  | some (_, second) => some (written, second)
  | none => none

/-- The existing calls, and the write of a caller into the room `send_room` lent it. -/
def pollApiWithTcpRoomWrite (mem : memory.Memory TM B G C O) {Q A : Type} (api : Api Layers Q A) :
    Api Layers (Sum Q (fictionet_interface_streams.tcp.TcpName × Slice U8))
      (Sum A (Option (Slice U8 × Slice U8))) where
  admits s
    | .inl ask => api.admits s ask
    | .inr (connection, written) =>
      ∃ first second back, stream.Tcp.send_room mem s.upper.first connection = ok (some (first, second), back) ∧
        written.length = first.length
  call s now
    | .inl ask => do
      let (answer, next) ← api.call s now ask
      ok (.inl answer, next)
    | .inr (connection, written) => do
      let (room, back) ← stream.Tcp.send_room mem s.upper.first connection
      ok (.inr room, { s with upper := { s.upper with first := back (tcpRunsWritten written room) } })

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {Q A : Type}
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "RoomApi" =>
  (@pollApiWithTcpRoomWrite R MB TM UM B G C O U P Rows Addr tcp.fictionet_layer_tcpmemoryMemoryInst Q A)

/-- Calls recorded before stay as they are. -/
theorem pollReach_with_tcp_room_write {api : Api Layers Q A} {initial current : Layers}
    (run : PollReach tcp udp api initial current) : PollReach tcp udp (RoomApi api) initial current := by
  refine Reach.oneCall run (P := PollReach tcp udp (RoomApi api) initial) .start ?_
  intro before after tick kind reached step
  cases step with
  | arrive call stable => exact .arrive reached call stable
  | refused call backs refuse => exact .refused reached call backs refuse
  | release call release => exact .release reached call release
  | heldRefused call held backs refuse release =>
    exact .heldRefused reached call held backs refuse release
  | @call _ request answer admitted returned =>
    refine Reach.call (now := tick) (q := .inl request) (x := .inl answer) reached ?_ ?_
    · exact admitted
    · simp [pollApiWithTcpRoomWrite, returned]
  | pull call => exact .pull reached call
  | pulledRefused call backs refuse => exact .pulledRefused reached call backs refuse
  | want call => exact .want reached call
  | prepare call => exact .prepare reached call
  | emit prepare len emit => exact .emit reached prepare len emit
  | unsent prepare unsent => exact .unsent reached prepare unsent
  | deferred prepare defer => exact .deferred reached prepare defer
  | wrap header len sized wrap => exact .wrap reached header len sized wrap

/-- The write is an admitted call of the joined layers. -/
theorem pollReach_tcp_room_write {api : Api Layers Q A} {initial current : Layers} {now : U64}
    {connection : fictionet_interface_streams.tcp.TcpName} {first second written : Slice U8}
    {back : Option (Slice U8 × Slice U8) → fictionet_layer_tcp.Tcp TM B G C O}
    (prior : PollReach tcp udp (RoomApi api) initial current)
    (lent : stream.Tcp.send_room TcpMem current.upper.first connection = ok (some (first, second), back))
    (length : written.length = first.length) :
    let reached := { current with upper := { current.upper with first := back (some (written, second)) } }
    (RoomApi api).admits current (.inr (connection, written)) ∧
    (RoomApi api).call current now (.inr (connection, written)) = ok (.inr (some (first, second)), reached) ∧
    PollReach tcp udp (RoomApi api) initial reached := by
  intro reached
  have admitted : (RoomApi api).admits current (.inr (connection, written)) :=
    ⟨first, second, back, lent, length⟩
  have actual : (RoomApi api).call current now (.inr (connection, written)) =
      ok (.inr (some (first, second)), reached) := by
    simp [pollApiWithTcpRoomWrite, lent, reached, tcpRunsWritten]
  exact ⟨admitted, actual, .call prior admitted actual⟩

theorem PollLiveStateByRows.with_tcp_room_write
    {api : Api Layers Q A} {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {initial joined : Layers} {s : iface.InterfaceOf R MB} {ss : Sockets} {control : Control}
    (reached : PollLiveStateByRows tcp udp api live initial s ss control joined) :
    PollLiveStateByRows tcp udp (RoomApi api) live initial s ss control joined := by
  exact { reached with prior := pollReach_with_tcp_room_write reached.prior }

/-- A segment that makes no room write starts from the state reached. -/
theorem PollLiveStateByRows.replay_from_tcp_room
    {api : Api Layers Q A} {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {initial joined : Layers} {s : iface.InterfaceOf R MB} {ss : Sockets} {control : Control}
    (reached : PollLiveStateByRows tcp udp (RoomApi api) live initial s ss control joined) :
    PollLiveStateByRows tcp udp api live joined s ss control joined := by
  exact { reached with prior := .start }

/-- Such a segment, put after the calls recorded before it. -/
theorem PollLiveStateByRows.append_after_tcp_room
    {api : Api Layers Q A} {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {initial current finish : Layers} {s : iface.InterfaceOf R MB} {ss : Sockets} {control : Control}
    (prior : PollReach tcp udp (RoomApi api) initial current)
    (segment : PollLiveStateByRows tcp udp api live current s ss control finish) :
    PollLiveStateByRows tcp udp (RoomApi api) live initial s ss control finish := by
  exact { segment with prior := prior.append (pollReach_with_tcp_room_write segment.prior) }

/-- A TCP relation that a write in the free room of a send buffer does not disturb:
the same calls and the same events explain the host after it. -/
def TcpRoomWriteKept {E Ev : Type} {mem : memory.Memory TM B G C O} (laws : TcpStorageLaws mem)
    (Rel : fictionet_layer_tcp.Tcp TM B G C O → List E → List Ev → Prop) : Prop :=
  ∀ {host rows log events}, RowsHeld mem laws host rows → Rel host log events →
    Rel { host with rows := rows } log events

/-- The TCP relation of the public theorems is one. -/
theorem openResolution_roomWriteKept {mem : memory.Memory TM B G C O} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} :
    TcpRoomWriteKept laws (TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu) := by
  exact fun held related => openResolutionRelWithSettle_of_rowsHeld held related

end StackGlue.Poll
