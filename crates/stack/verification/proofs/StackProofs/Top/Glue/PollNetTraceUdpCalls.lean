import StackProofs.Acceptance.PublicCall
import StackProofs.Top.Glue.PollNetTraceUdpPermission
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceFacade
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressRead

/-! # What a public call on the UDP table added to the model

`PublicCall.UdpCallsOf call model record`: the native code of `call`, run at a state `model` is reached
at, added `record` to the model: the steps of UDP's RFC model and the calls with their answers at UDP's
upper side. Each arm is read off the native reads of the call: the place `row_of` gave for the handle,
the row the table held there, and for a receive the oldest datagram of the row's queue and the layer's
own `Socket.receive` on it. So the record is one (`PublicCall.UdpCallsOf.unique`).

STATED SO FAR: `addUdp` (places made and queues asked for), `udpSendRoom` and `giveUpUdpRoom` (no call of the layer: nothing), `closeUdp` and `removeUdp`
(the layer's CLOSE of the row, where the place held one), `endBootstrap`, `permitBootstrap`, `udpRecv`
and `udpRecvSlice`.

`udpSendSlice` and `udpSendWritten` are here only where the table answered by itself: then they added nothing.
A bind and a datagram that was queued are in PollNetTraceUdpSends.lean. For every call not named above it is
`False`.

WHAT READS THE MODEL. The model's step of a permission names the port the model has for the place
(`handlePort` of the history so far), so the record of `endBootstrap` and `permitBootstrap` is a
function of the run and of the model before. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- The three calls that poll. -/
def PublicCall.isPoll {before after : p.State} : PublicCall p before after → Bool
  | .poll .. | .pollEgress .. | .pollIngressSingle .. => true
  | _ => false

/-- The calls in which each layer hands up what it owes: the polls, and a list of addresses that is taken. -/
def PublicCall.handsUp {before after : p.State} : PublicCall p before after → Bool
  | .poll .. | .pollEgress .. | .pollIngressSingle .. => true
  | .setIpAddrs _ answer .. => answer
  | _ => false

theorem PublicCall.handsUp_of_poll {before after : p.State} {call : PublicCall p before after} (polls : call.isPoll = true) :
    call.handsUp = true := by
  cases call <;> first | rfl | cases polls

/-- What a call on the UDP table added: steps of the model and items at UDP's upper side, and for a
new permission what becomes of every queued entry. -/
inductive UdpRecord where
  | ran (run : List RetainedUdpEvent) (items : List UdpPullHistoryItem)
  | rewritten (run : List RetainedUdpEvent) (items : List UdpPullHistoryItem)
      (g : PublicSourceEntry → PublicSourceEntry)
  /-- The table has `rows` rows now, some of them new or with other queues. -/
  | resized (run : List RetainedUdpEvent) (items : List UdpPullHistoryItem) (rows : Usize)

/-- The model after it. -/
def UdpRecord.next (model : PublicModel p) : UdpRecord → PublicModel p
  | .ran run items => model.udpRan run items
  | .rewritten run items g => model.udpRewritten run items g
  | .resized run items rows => { model.udpRan run items with udpRows := rows }

/-- What it shows. -/
def UdpRecord.seen : UdpRecord → List (PublicObservation p)
  | .ran run items | .rewritten run items _ | .resized run items _ => udpRanSeen run items

/-- The octets a permission call passes: none. -/
abbrev udpNoOctets : Slice U8 := Array.to_slice (Array.repeat 0#usize 0#u8)

/-- The model's step of an ended permission at `slot`. -/
abbrev udpEndRun (h : List PublicUdpHistoryItem) (slot : Usize) : List RetainedUdpEvent :=
  [.configured (.pull (.base (.ordinary (.step (.endBootstrap (handlePort (publicUdpPortHistory h) slot))
    (.bootstrap .ended)))))]

/-- The model's step of a refused permission at `slot`. -/
abbrev udpPermitRefusedRun (h : List PublicUdpHistoryItem) (slot : Usize) : List RetainedUdpEvent :=
  [.configured (.pull (.base (.ordinary (.step (.permitBootstrap (handlePort (publicUdpPortHistory h) slot))
    (.bootstrap .refused)))))]

/-- The model's step of a given permission at `slot`. -/
abbrev udpPermittedRun (h : List PublicUdpHistoryItem) (slot : Usize) : List RetainedUdpEvent :=
  [.configured (.pull (.base (.ordinary (.step (.permitBootstrap (handlePort (publicUdpPortHistory h) slot))
    (.bootstrap .permitted)))))]

section Records

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- What becomes of the queued entries when `row` gets the permission: a row that had it keeps them,
a new permission revokes the checks of the ones from 0.0.0.0 on its port. -/
abbrev udpPermitRewrite (row : Socket U P) : PublicSourceEntry → PublicSourceEntry :=
  match row.bootstrap with | .Acquiring => id | .Off => .permittedOn row.port

/-- The record of a close: nothing where the handle was refused, else the layer's CLOSE of the row
the place held (nothing where it held none), and then the memory that sockets without a name gave back. -/
abbrev UdpCloseRecord (udp : sockets.UdpMemory UM UE U P Rows Addr) (table next : UdpSocks) (handle : sockets.UdpHandle) :
    core.result.Result Unit sockets.InvalidHandle → UdpRecord → Prop
  | .Err _, record => record = .ran [] []
  | .Ok _, record => ∃ slot row run refits rows, sockets.udp.UdpSockets.row_of udp table handle = ok (.Ok slot) ∧
      (udpRowsOf udp).row table.udp.rows slot = ok row ∧
      (udpRowsOf udp).count next.udp.rows = ok rows ∧ UdpRefits (UdpRefitTold udp next fun _ _ => False) run refits ∧
      record = .resized (udpCloseRun row ++ run) (udpCloseCalls slot row ++ refits) rows

/-- The record of `end_ipv4_bootstrap`: nothing where the handle was refused or the place held no
row, else the layer's call and the model's step. -/
abbrev UdpEndRecord (udp : sockets.UdpMemory UM UE U P Rows Addr) (table : UdpSocks) (h : List PublicUdpHistoryItem)
    (handle : sockets.UdpHandle) (record : UdpRecord) : Prop :=
  (sockets.udp.UdpSockets.row_of udp table handle = ok (.Err ()) ∧ record = .ran [] []) ∨
    ∃ slot, sockets.udp.UdpSockets.row_of udp table handle = ok (.Ok slot) ∧
      (((udpRowsOf udp).row table.udp.rows slot = ok none ∧ record = .ran [] []) ∨
        ∃ row : Socket U P, (udpRowsOf udp).row table.udp.rows slot = ok (some row) ∧
          record = .ran (udpEndRun h slot) (udpEndItems slot udpNoOctets))

/-- The record of `permit_ipv4_bootstrap`: nothing where the handle was refused; the layer's call
with its refusal; or the layer's call with the permission, and the entries rechecked. -/
abbrev UdpPermitRecord (udp : sockets.UdpMemory UM UE U P Rows Addr) (table : UdpSocks)
    (h : List PublicUdpHistoryItem) (handle : sockets.UdpHandle) :
    core.result.Result Unit sockets.udp.BootstrapError → UdpRecord → Prop
  | .Err .InvalidHandle, record => record = .ran [] []
  | .Err (.Refused _), record => ∃ slot, sockets.udp.UdpSockets.row_of udp table handle = ok (.Ok slot) ∧
      record = .ran (udpPermitRefusedRun h slot) (udpPermitItems slot .Refused udpNoOctets)
  | .Ok _, record => ∃ slot, ∃ row : Socket U P, sockets.udp.UdpSockets.row_of udp table handle = ok (.Ok slot) ∧
      (udpRowsOf udp).row table.udp.rows slot = ok (some row) ∧
      record = .rewritten (udpPermittedRun h slot) (udpPermitItems slot .Permitted udpNoOctets) (udpPermitRewrite row)

/-- The record of a receive that took the oldest datagram of the row the handle names: the layer's
RECEIVE of it, with the octets the datagram holds, and the model's step. -/
abbrev UdpRecvTaken (udp : sockets.UdpMemory UM UE U P Rows Addr) (table : UdpSocks) (handle : sockets.UdpHandle)
    (record : UdpRecord) : Prop :=
  ∃ slot row back m rest met pay rx' run run' copied,
    UdpHeadFound udp table handle slot row back m rest met pay ∧
    UdpReceiveRecord udp.fictionet_layer_udpmemoryMemoryInst slot row rx' m pay run run' copied ∧
    record = .ran (udpReceivedEvents slot row m pay run run' copied).ordinary
      (udpReceivedEvents slot row m pay run run' copied).pulls

theorem UdpRecvTaken.unique {udp : sockets.UdpMemory UM UE U P Rows Addr} {table : UdpSocks}
    {handle : sockets.UdpHandle} {one two : UdpRecord} (first : UdpRecvTaken udp table handle one)
    (second : UdpRecvTaken udp table handle two) : one = two := by
  obtain ⟨slot, row, back, m, rest, met, pay, rx', run, run', copied, head, record, rfl⟩ := first
  obtain ⟨slot₂, row₂, back₂, m₂, rest₂, met₂, pay₂, rx₂, run₂, run₂', copied₂, head₂, record₂, rfl⟩ := second
  obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (head.rowOf.symm.trans head₂.rowOf))
  obtain rfl := Option.some.inj (Library.ok_inj (head.read.symm.trans head₂.read))
  obtain ⟨queue, _, rfl⟩ := view_det head.view head₂.view
  obtain ⟨rfl, _⟩ := List.cons.inj queue
  obtain rfl : run = run₂ := Slice.ext _ _ (record.octets.trans record₂.octets.symm)
  have same_ := Library.ok_inj (record.receive.symm.trans record₂.receive)
  have up := (Prod.mk.inj same_).1
  have out := (Prod.mk.inj (Prod.mk.inj same_).2).2
  cases up
  cases out
  rfl

/-- The record of a receive: the datagram it took, or nothing. -/
abbrev UdpRecvRecord {α ε : Type} (udp : sockets.UdpMemory UM UE U P Rows Addr) (table : UdpSocks)
    (handle : sockets.UdpHandle) : core.result.Result α ε → UdpRecord → Prop
  | .Ok _, record => UdpRecvTaken udp table handle record
  | .Err _, record => record = .ran [] []

end Records

/-- `bind` reaches the layer: the handle names the row `row` at `slot`, which has no port yet. -/
def UdpBindEnters {UM UE U P Rows Addr : Type} (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (table : sockets.udp.UdpSockets UM UE U P Rows Addr) (handle : sockets.UdpHandle) (slot : Usize)
      (row : Socket U P) :
    Prop :=
  sockets.udp.UdpSockets.row_of udp table handle = ok (.Ok slot) ∧
    (udpRowsOf udp).row table.udp.rows slot = ok (some row) ∧ UdpLayerSim.Unbound (udpMemOf udp) row

/-- What the native code of the call added to the model, where the call is one on the UDP table. -/
def PublicCall.UdpCallsOf {before after : p.State} : PublicCall p before after → PublicModel p → UdpRecord → Prop
  | .addUdp buffers answer after _, _, record => ∃ run refits rows,
      (udpRowsOf p.udp).count after.udp.udp.rows = ok rows ∧
      UdpRefits (UdpRefitTold p.udp after.udp (UdpOpenedOn buffers answer)) run refits ∧ record = .resized run refits rows
  | .udpSendRoom .., _, record => record = .ran [] []
  | .giveUpUdpRoom .., _, record => record = .ran [] []
  | .udpSendSlice _ _ _ _ (.Err _) _ _, _, record => record = .ran [] []
  | .udpSendWritten _ _ (.Err _) _ _, _, record => record = .ran [] []
  | .closeUdp handle _ answer next _, _, record => UdpCloseRecord p.udp before.sockets.udp next handle answer record
  | .removeUdp handle _ answer next _, _, record => UdpCloseRecord p.udp before.sockets.udp next.udp handle answer record
  | .endBootstrap handle _ _ _ _, model, record =>
    UdpEndRecord p.udp before.sockets.udp model.udp.log.model handle record
  | .permitBootstrap handle _ answer _ _, model, record =>
    UdpPermitRecord p.udp before.sockets.udp model.udp.log.model handle answer record
  | .udpRecv handle _ answer _ _, _, record => UdpRecvRecord p.udp before.sockets.udp handle answer record
  | .udpRecvSlice handle _ _ answer _ _ _, _, record =>
    UdpRecvRecord p.udp before.sockets.udp handle answer record
  | _, _, _ => False

end StackGlue.Poll
