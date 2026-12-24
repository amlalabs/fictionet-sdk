import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeState
import StackProofs.Top.Glue.PollPublicUdpSplitSendPublic
import StackProofs.Top.Glue.PollPublicUdpSplitSendOthers
import StackProofs.Top.Glue.PollPublicSocketObservationsUdp
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEntry
import FictionetStack.Groups.sockets_udp_BootstrapError
import FictionetStack.Groups.sockets_SocketSet_end_ipv4_bootstrap
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_bind
import FictionetStack.Groups.sockets_udp_UdpSockets_leaving
import FictionetStack.Groups.sockets_udp_UdpSockets_row_of
import FictionetStack.Groups.iface_InterfaceOf_sync_sockets
import FictionetStack.Groups.Upper_unblocked_default
import FictionetStack.Groups.iface_InterfaceOf_finish_frame_cycle
import FictionetStack.Groups.iface_PollIngressSingleResult
import FictionetStack.Groups.sockets_SocketSet_add_udp
import FictionetStack.Groups.sockets_udp_UdpSockets_add_loop
import FictionetStack.Groups.sockets_SocketSet_remove_udp
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_close
import FictionetStack.Groups.iface_InterfaceOf_poll_maintenance
import FictionetStack.Groups.iface_InterfaceOf_poll
import FictionetStack.Groups.iface_ingress_InterfaceOf_poll_ingress_single
import FictionetStack.Groups.iface_egress_InterfaceOf_poll_egress
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_send_slice

/-! # The public calls that may come between `send_room` and `send_written`

Each is recorded with its arguments, its answer and the literal native call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- A public call on the UDP sockets alone, besides `send_room`, `send_written` and the
reads. `SocketSet.add_udp` and `SocketSet.remove_udp` are `add` and `close`. -/
inductive NativeUdpRoomTableCall (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : UdpSocks) : Type where
  | sendSlice (handle : sockets.UdpHandle) (data : Slice U8) (to_ : sockets.udp.UdpTo)
      (answer : core.result.Result Unit sockets.udp.UdpSendError)
      {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
      (ran : sockets.udp_calls.UdpSockets.send_slice udp before st handle data to_ = ok (answer, after))
  | bind (handle : sockets.UdpHandle) (endpoint : sockets.ListenEndpoint)
      (answer : core.result.Result Unit sockets.udp.BindError)
      (ran : sockets.udp_calls.UdpSockets.bind udp before handle endpoint = ok (answer, after))
  | close (handle : sockets.UdpHandle) (answer : core.result.Result Unit sockets.InvalidHandle)
      (ran : sockets.udp_calls.UdpSockets.close udp before handle = ok (answer, after))
  | add (answer : core.result.Result sockets.UdpHandle sockets.Full)
      (ran : sockets.udp.UdpSockets.add udp before = ok (answer, after))
  | setOptions (handle : sockets.UdpHandle) (options : sockets.udp.UdpOptions)
      (answer : core.result.Result Unit sockets.udp.UdpOptionsError)
      (ran : sockets.udp_calls.UdpSockets.set_options udp before handle options = ok (answer, after))
  | takeIcmpError (handle : sockets.UdpHandle)
      (answer : core.result.Result (Option sockets.udp.UdpError) sockets.InvalidHandle)
      (ran : sockets.udp_calls.UdpSockets.take_error udp before handle = ok (answer, after))
  | recv (handle : sockets.UdpHandle)
      (answer : core.result.Result (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError)
      (ran : sockets.udp_calls.UdpSockets.recv udp before handle = ok (answer, after))
  | recvSlice (handle : sockets.UdpHandle) (out written : Slice U8)
      (answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError)
      (ran : sockets.udp_calls.UdpSockets.recv_slice udp before handle out = ok (answer, after, written))

/-- One public call between two states of the interface, the device and the sockets.
`beside` is a call that is not given the UDP sockets: one on a TCP socket, on the
interface (`set_addressing`, `configure`, a group) or a read of a deadline. -/
inductive NativeUdpRoomCall (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : State) : Type where
  | splitSend (call : NativeUdpSplitSend udp before after)
  | table (call : NativeUdpRoomTableCall udp before.sockets.udp after.sockets.udp)
      (rest : after = { before with sockets := { before.sockets with udp := after.sockets.udp } })
  | read (call : NativeUdpObservation udp before) (same_ : after = before)
  | permit (handle : sockets.UdpHandle) (answer : core.result.Result Unit sockets.udp.BootstrapError)
      (ran : sockets.SocketSet.permit_ipv4_bootstrap tcp udp before.sockets handle = ok (answer, after.sockets))
      (rest : after = { before with sockets := after.sockets })
  | endPermit (handle : sockets.UdpHandle) (answer : core.result.Result Unit sockets.InvalidHandle)
      (ran : sockets.SocketSet.end_ipv4_bootstrap tcp udp before.sockets handle = ok (answer, after.sockets))
      (rest : after = { before with sockets := after.sockets })
  | poll (timestamp : time.Instant) (answer : iface.PollResult)
      (ran : iface.InterfaceOf.poll driver tcp udp before.ifaceState timestamp before.dev before.sockets =
        ok (answer, after.toTuple))
  | pollEgress (timestamp : time.Instant) (answer : iface.PollResult)
      (ran : iface.egress.InterfaceOf.poll_egress driver tcp udp before.ifaceState timestamp before.dev
        before.sockets = ok (answer, after.toTuple))
  | pollIngress (timestamp : time.Instant) (answer : iface.PollIngressSingleResult)
      (ran : iface.ingress.InterfaceOf.poll_ingress_single driver tcp udp before.ifaceState timestamp before.dev
        before.sockets = ok (answer, after.toTuple))
  | sync (ran : iface.InterfaceOf.sync_sockets tcp udp before.ifaceState before.sockets = ok after.sockets)
      (rest : after = { before with sockets := after.sockets })
  | maintenance (timestamp : time.Instant)
      (ran : iface.InterfaceOf.poll_maintenance tcp udp before.ifaceState timestamp before.sockets =
        ok (after.ifaceState, after.sockets))
      (rest : after = { before with ifaceState := after.ifaceState, sockets := after.sockets })
  | beside (same_ : after.sockets.udp = before.sockets.udp)

/-- The handle a call was given. -/
def NativeUdpRoomTableCall.handle {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks} :
    NativeUdpRoomTableCall udp before after → Option sockets.UdpHandle
  | .sendSlice handle _ _ _ _ | .bind handle _ _ _ | .close handle _ _ | .setOptions handle _ _ _
  | .takeIcmpError handle _ _ | .recv handle _ _ | .recvSlice handle _ _ _ _ => some handle
  | .add _ _ => none

/-- `send_slice` and `close` end a room, whatever they answer. -/
def NativeUdpRoomTableCall.Ends {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks}
    (call : NativeUdpRoomTableCall udp before after) (handle : sockets.UdpHandle) : Prop :=
  match call with
  | .sendSlice h _ _ _ _ | .close h _ _ => h = handle
  | .bind .. | .setOptions .. | .takeIcmpError .. | .recv .. | .recvSlice .. | .add .. => False

def udpSplitSendHandle {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : State}
    (call : NativeUdpSplitSend udp before after) : sockets.UdpHandle :=
  match call with
  | .room handle _ _ _ _ _ _ _ _ _ => handle
  | .written handle _ _ _ => handle

/-- An accepted `send_room` gave `handle` a room, and its caller left `written` in it. -/
def UdpSplitSendGives {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : State}
    (call : NativeUdpSplitSend udp before after) (handle : sockets.UdpHandle)
    (written : Slice U8) : Prop :=
  match call with
  | .room h _ _ answer _ octets _ _ _ _ => h = handle ∧ octets = written ∧ ∃ first, answer = .Ok first
  | .written .. => False

/-- `send_written` ends a room, whatever it answers. -/
def UdpSplitSendEnds {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : State}
    (call : NativeUdpSplitSend udp before after) (handle : sockets.UdpHandle) : Prop :=
  match call with
  | .room .. => False
  | .written h _ _ _ => h = handle

variable {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

def NativeUdpRoomCall.handle {before after : State} (call : NativeUdpRoomCall driver tcp udp before after) : Option sockets.UdpHandle :=
  match call with
  | .splitSend call => some (udpSplitSendHandle call)
  | .table call _ => call.handle
  | .permit handle _ _ _ => some handle
  | .endPermit handle _ _ _ => some handle
  | .read .. | .poll .. | .pollEgress .. | .pollIngress .. | .sync .. | .maintenance .. | .beside .. => none

/-- The call gave `handle` a room, and its caller left `written` in it. -/
def NativeUdpRoomCall.Gives {before after : State} (call : NativeUdpRoomCall driver tcp udp before after) (handle : sockets.UdpHandle)
    (written : Slice U8) : Prop :=
  match call with
  | .splitSend call => UdpSplitSendGives call handle written
  | .table .. | .permit .. | .endPermit .. | .read .. | .poll .. | .pollEgress .. | .pollIngress .. | .sync ..
  | .maintenance .. | .beside .. => False

/-- The call ended the room `pending` of `handle`, read from its own arguments:
`send_written` and `send_slice` whatever they answered, a close, and the end of the
IPv4 permission when the room was given for a datagram from 0.0.0.0 under it. No poll, sync, bind, read,
added socket or new permission does, and neither does a call with another handle. -/
def NativeUdpRoomCall.Ends {before after : State} (call : NativeUdpRoomCall driver tcp udp before after) (handle : sockets.UdpHandle)
    (pending : sockets.udp.Pending) : Prop :=
  match call with
  | .splitSend call => UdpSplitSendEnds call handle
  | .table call _ => call.Ends handle
  | .endPermit h _ _ _ => h = handle ∧ pending.bootstrap = true
  | .permit .. | .read .. | .poll .. | .pollEgress .. | .pollIngress .. | .sync .. | .maintenance .. | .beside .. => False

/-- The handle was one `add` gave: its tag is not zero. Rust callers have no other. -/
def NativeUdpRoomCall.Minted {before after : State} (call : NativeUdpRoomCall driver tcp udp before after) : Prop :=
  ∀ h, call.handle = some h → h.tag ≠ 0#u64

/-- Public calls one after the other, from `start`. -/
inductive NativeUdpRoomCalls (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (start : State) : State → Type where
  | nil : NativeUdpRoomCalls driver tcp udp start start
  | step {middle last : State} (calls : NativeUdpRoomCalls driver tcp udp start middle)
      (call : NativeUdpRoomCall driver tcp udp middle last) : NativeUdpRoomCalls driver tcp udp start last

/-- `p` holds of every call in the history. -/
def NativeUdpRoomCalls.All {start : State} (p : {b a : State} → NativeUdpRoomCall driver tcp udp b a → Prop) :
    {last : State} → NativeUdpRoomCalls driver tcp udp start last → Prop
  | _, .nil => True
  | _, .step calls call => calls.All p ∧ p call

/-- The public `SocketSet.remove_udp` is `close` on the same handle, with its answer. -/
theorem udpRoomCall_of_remove {before after : State} {handle : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.InvalidHandle}
    (ran : sockets.SocketSet.remove_udp tcp udp before.sockets handle = ok (answer, after.sockets)) :
    sockets.udp_calls.UdpSockets.close udp before.sockets.udp handle = ok (answer, after.sockets.udp) ∧
      after.sockets = { before.sockets with udp := after.sockets.udp } := by
  unfold sockets.SocketSet.remove_udp at ran
  obtain ⟨⟨answer', table⟩, closed, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨rfl, same_⟩ := Prod.mk.inj (Library.ok_inj ran)
  rw [← same_]
  exact ⟨closed, rfl⟩

/-- The public `SocketSet.add_udp` is `add`, with its answer. -/
theorem udpRoomCall_of_add {before after : State} {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (ran : sockets.SocketSet.add_udp tcp udp before.sockets = ok (answer, after.sockets)) :
    sockets.udp.UdpSockets.add udp before.sockets.udp = ok (answer, after.sockets.udp) ∧
      after.sockets = { before.sockets with udp := after.sockets.udp } := by
  unfold sockets.SocketSet.add_udp at ran
  obtain ⟨⟨answer', table⟩, added, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨rfl, same_⟩ := Prod.mk.inj (Library.ok_inj ran)
  rw [← same_]
  exact ⟨added, rfl⟩

end StackGlue.Poll
