import LayerTcpAcceptance.CallAnswers

/-! # What the reads of TCP must say

The stack asks TCP for more than the calls of RFC 9293: the state of a place, the octets ready, the room to
write in. This file says what each read must answer, from the log of the connection (RFC 9293 3.3.2,
3.9.1.5, 3.10.3, 3.10.6). `LayerTcpAcceptance.StackCalls` asks it of TCP. -/

open Aeneas Aeneas.Std Result
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop
open fictionet_interface_streams.tcp (TcpError TcpState TcpStatus)

set_option autoImplicit false

namespace TcpLayerAcceptance

section Connection

variable {Message : Type}

/-- The state after the log `tr` of a connection past LISTEN (RFC 9293 3.3.2, 3.10.4, 3.10.7): SYN-SENT and
SYN-RECEIVED until the peer's SYN is taken and ours acknowledged, or our FIN goes; then by the FINs.
A CLOSE in ESTABLISHED enters FIN-WAIT-1 itself; CLOSE-WAIT lasts until our FIN is sent. -/
def connState (a : Agreed) (tr : List (Entry Message)) : TcpState :=
  let p := proj tr
  match phase a p with
  | .start | .synSent => .SynSent
  | .synReceived => .SynReceived
  | .synchronized =>
    if timeWait a p then .TimeWait
    else if closing a p then .Closing
    else if lastAck a p then .LastAck
    else if finWait2 a p then .FinWait2
    else if activeClose a p then .FinWait1
    else if (peerFinSeq a p).isSome then .CloseWait
    else .Established

/-- The state a read names: none in CLOSED ("i.e., TCB does not exist"). -/
def stateNow (a : Agreed) (tr : List (Entry Message)) : Stands → Option TcpState
  | .closed => none
  | .listens => some .Listen
  | .connected => some (connState a tr)

/-- The octets given to SEND and not acknowledged. -/
def unacked (a : Agreed) (tr : List (Entry Message)) : Nat :=
  written tr - ackedStreamOffset a (proj tr)

/-- `octets` are the octets ready: received in order, from the first RECEIVE has not given. -/
def ReadyOctets (a : Agreed) (tr : List (Entry Message)) (octets : List U8) : Prop :=
  octets.length = ready a tr ∧
    ∀ i < octets.length, ((receivedStream tr).length + i, (tcpOcts octets).getD i 0) ∈
      acceptedBytes a (proj tr)

/-- A SEND now is taken when it fits, and goes out: ESTABLISHED or CLOSE-WAIT, before the CLOSE
(RFC 9293 3.10.2, 3.10.4). -/
def MaySend (a : Agreed) (tr : List (Entry Message)) (stands : Stands) : Prop :=
  (stateNow a tr stands = some .Established ∨ stateNow a tr stands = some .CloseWait) ∧
    tr.any Entry.closeCall = false

/-- Octets are ready, or may still come: the peer's FIN did not (RFC 9293 3.10.3). -/
def MayReceive (a : Agreed) (tr : List (Entry Message)) (stands : Stands) : Prop :=
  0 < ready a tr ∨ ∃ st, stateNow a tr stands = some st ∧
    (st = .Established ∨ st = .FinWait1 ∨ st = .FinWait2)

end Connection

/-! ## The sockets -/

/-- A native address that names `a`, or is unspecified where `a` is none. -/
def AddressIs (x : fictionet_core.addresses.Address) : Option Address → Prop
  | some a => tcpToAddr x = a
  | none => unspecifiedSource (tcpToAddr x) = true

/-- The local and the remote socket of the record: those of its pair, and in LISTEN what it awaits. -/
def SocketsOk (s : TcpStatus) : Lookup.Records Address → Prop
  | ⟨p :: _, _⟩ => tcpToAddr s.local_address = p.localSocket.address ∧
      UInt16.ofNat s.local_port.val = p.localSocket.port ∧
      tcpToAddr s.remote_address = p.remoteSocket.address ∧
      UInt16.ofNat s.remote_port.val = p.remoteSocket.port
  | ⟨[], w :: _⟩ => AddressIs s.local_address w.address ∧
      UInt16.ofNat s.local_port.val = w.port ∧
      AddressIs s.remote_address none ∧ s.remote_port.val = 0
  | ⟨[], []⟩ => False

/-- STATUS of a connection with a send buffer of `buffer` octets (RFC 9293 3.9.1.5). -/
def StatusSays (buffer : Nat) (a : Agreed) (tr : List (Entry Msg)) (record : Lookup.Records Address)
    (s : TcpStatus) : Prop :=
  stateNow a tr (standsOf record) = some s.state ∧ s.ready.val = ready a tr ∧
    s.queued.val = unacked a tr ∧ s.room.val + s.queued.val = buffer ∧
    s.closed_here = tr.any Entry.closeCall ∧
    s.closed_there = (peerFinSeq a (proj tr)).isSome ∧ SocketsOk s record

/-! ## The reads by name and by place -/

/-- What the reads by name answer. -/
structure NameReads where
  status : Option TcpStatus
  readable : Slice U8 × Slice U8
  refusal : Option TcpError
  room : Option (Slice U8 × Slice U8)

/-- The reads of a name the application does not hold. -/
def NameReads.Nothing (r : NameReads) : Prop :=
  r.status = none ∧ r.readable.1.val = [] ∧ r.readable.2.val = [] ∧
    r.refusal = some .ConnectionDoesNotExist ∧ r.room = none

/-- The reads of the name of a connection with the log `tr`, in the state `record`. The refusal is what
a RECEIVE would be refused with now. -/
def NameReads.Say (buffer : Nat) (a : Agreed) (tr : List (Entry Msg)) (record : Lookup.Records Address)
    (r : NameReads) : Prop :=
  (match r.status with
    | none => standsOf record = .closed
    | some s => StatusSays buffer a tr record s) ∧
  ReadyOctets a tr (r.readable.1.val ++ r.readable.2.val) ∧
  (match r.refusal with
    | none => ∃ n, ReceiveAnswer a tr 1 (.Received n) (standsOf record)
    | some why => ReceiveAnswer a tr 1 (.Refused why) (standsOf record)) ∧
  (match r.room with
    | none => standsOf record = .closed ∨ buffer = unacked a tr
    | some (first, second) => standsOf record ≠ .closed ∧ 0 < first.length ∧
        first.length + second.length + unacked a tr = buffer)

/-- What the reads by place answer. -/
structure PlaceReads where
  state : Option TcpState
  unread : Usize
  ready : Bool
  maySend : Bool
  mayRecv : Bool
  canSend : Bool
  synAcknowledged : Bool

/-- The reads of a place without a connection: it gave no name, or its connection was aborted, which
flushes what it held (RFC 9293 3.10.5). -/
def PlaceReads.Nothing (r : PlaceReads) : Prop :=
  r = { state := none, unread := 0#usize, ready := false, maySend := false, mayRecv := false,
        canSend := false, synAcknowledged := false }

/-- The reads of the place of a connection the application holds. Its SYN is acknowledged once the handshake
is done (RFC 9293 3.10.7.4); a CLOSE in SYN-RECEIVED enters FIN-WAIT-1 before that (3.10.4). -/
def PlaceReads.Say {Message : Type} (buffer : Nat) (a : Agreed) (tr : List (Entry Message)) (stands : Stands)
    (r : PlaceReads) : Prop :=
  r.state = stateNow a tr stands ∧ r.unread.val = TcpLayerAcceptance.ready a tr ∧
    (r.ready = true ↔ 0 < TcpLayerAcceptance.ready a tr) ∧
    (r.maySend = true ↔ MaySend a tr stands) ∧ (r.mayRecv = true ↔ MayReceive a tr stands) ∧
    (r.canSend = true ↔ MaySend a tr stands ∧ unacked a tr < buffer) ∧
    (r.synAcknowledged = true ↔ stands = .connected ∧ established a (proj tr) = true)

end TcpLayerAcceptance
