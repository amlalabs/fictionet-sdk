import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsState
import StackProofs.Top.Glue.PollPublicTcpSplitSendHistory
import StackProofs.Top.Glue.PollPublicIngressSingleRun
import StackProofs.Top.Glue.PollPublicStandaloneEgressRun
import StackProofs.Top.Glue.PollPublicMaintenanceReceipt

/-! # What each public call does to a room given before it

The calls are the recorded ones, each with its literal native return, and the three
standalone poll calls. `TcpRoomLedger` follows one handle through them, in order. It
starts a room where `send_room` answered one, keeps it through a call that left it
alone, and ends it at the call that ended it. Once ended, a room does not come back,
also when the poll count does. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Storage
open TcpLayerTopInv (TcpStorageLaws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- One public call between two states of the interface, the device and the sockets. -/
inductive NativeTcpRoomCall
    (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (deviceMtu : U32) : State → State → Type where
  | mixed {before after : State} (call : NativeRoutedMixedCall driver tcp udp deviceMtu before after) :
      NativeTcpRoomCall driver tcp udp deviceMtu before after
  | tcpRead {state : State} (call : NativeTcpReadCall tcp state.sockets.tcp) :
      NativeTcpRoomCall driver tcp udp deviceMtu state state
  | setAddressing {before after : State} (addressing : iface.Addressing)
      (ran : iface.InterfaceOf.set_addressing before.ifaceState addressing = ok after.ifaceState)
      (devEq : after.dev = before.dev) (sockEq : after.sockets = before.sockets) :
      NativeTcpRoomCall driver tcp udp deviceMtu before after
  | readWake {before after : State} (call : NativePublicWakeRead tcp udp before after) :
      NativeTcpRoomCall driver tcp udp deviceMtu before after
  | readTcpReport {before after : State} (call : NativeTcpReportRead tcp before after) :
      NativeTcpRoomCall driver tcp udp deviceMtu before after
  | bind {before after : State} (handle : sockets.UdpHandle) (endpoint : sockets.ListenEndpoint)
      (answer : core.result.Result Unit sockets.udp.BindError)
      (ran : sockets.udp_calls.UdpSockets.bind udp before.sockets.udp handle endpoint =
        ok (answer, after.sockets.udp))
      (tcpEq : after.sockets.tcp = before.sockets.tcp)
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      NativeTcpRoomCall driver tcp udp deviceMtu before after
  | splitSend {before after : State} (call : NativeTcpSplitSend tcp before after) :
      NativeTcpRoomCall driver tcp udp deviceMtu before after
  | pollEgress {before after : State} (timestamp : time.Instant) (answer : iface.PollResult)
      (ran : iface.egress.InterfaceOf.poll_egress driver tcp udp before.ifaceState timestamp before.dev
        before.sockets = ok (answer, after.toTuple)) :
      NativeTcpRoomCall driver tcp udp deviceMtu before after
  | pollIngress {before after : State} (timestamp : time.Instant) (answer : iface.PollIngressSingleResult)
      (ran : iface.ingress.InterfaceOf.poll_ingress_single driver tcp udp before.ifaceState timestamp before.dev
        before.sockets = ok (answer, after.toTuple)) :
      NativeTcpRoomCall driver tcp udp deviceMtu before after
  | maintenance {before after : State} (timestamp : time.Instant)
      (ran : iface.InterfaceOf.poll_maintenance tcp udp before.ifaceState timestamp before.sockets =
        ok (after.ifaceState, after.sockets))
      (devEq : after.dev = before.dev) :
      NativeTcpRoomCall driver tcp udp deviceMtu before after

/-- Public calls one after the other, each from the state the one before returned. -/
inductive NativeTcpRoomCalls
    (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (deviceMtu : U32) : State → State → Type where
  | nil (state : State) : NativeTcpRoomCalls driver tcp udp deviceMtu state state
  | cons {before middle after : State} (call : NativeTcpRoomCall driver tcp udp deviceMtu before middle)
      (rest : NativeTcpRoomCalls driver tcp udp deviceMtu middle after) :
      NativeTcpRoomCalls driver tcp udp deviceMtu before after

variable {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {deviceMtu : U32}

def NativeTcpRoomCalls.append {before middle after : State}
    (first : NativeTcpRoomCalls driver tcp udp deviceMtu before middle)
    (second : NativeTcpRoomCalls driver tcp udp deviceMtu middle after) :
    NativeTcpRoomCalls driver tcp udp deviceMtu before after :=
  match first with
  | .nil _ => second
  | .cons call rest => .cons call (rest.append second)

def NativeMixedDeferredCalls.roomCalls {before after : State} :
    NativeMixedDeferredCalls driver tcp udp deviceMtu before after →
      NativeTcpRoomCalls driver tcp udp deviceMtu before after
  | .nil state => .nil state
  | .mixed call rest => .cons (.mixed call) rest.roomCalls
  | .tcpRead call rest => .cons (.tcpRead call) rest.roomCalls
  | .setAddressing addressing ran devEq sockEq rest =>
    .cons (.setAddressing addressing ran devEq sockEq) rest.roomCalls

def NativeSelectedMixedCalls.roomCalls {before after : State} :
    NativeSelectedMixedCalls driver tcp udp deviceMtu before after →
      NativeTcpRoomCalls driver tcp udp deviceMtu before after
  | .nil state => .nil state
  | .segment head rest => head.roomCalls.append rest.roomCalls
  | .readWake call rest => .cons (.readWake call) rest.roomCalls
  | .readTcpReport _ call rest => .cons (.readTcpReport call) rest.roomCalls
  | .bind handle endpoint answer _ ran tcpEq ifaceEq devEq rest =>
    .cons (.bind handle endpoint answer ran tcpEq ifaceEq devEq) rest.roomCalls

/-- The calls of a recorded history with split sends, one by one. -/
def NativeSplitSendCalls.roomCalls {before after : State} :
    NativeSplitSendCalls driver tcp udp deviceMtu before after →
      NativeTcpRoomCalls driver tcp udp deviceMtu before after
  | .nil state => .nil state
  | .segment head rest => head.roomCalls.append rest.roomCalls
  | .splitSend call rest => .cons (.splitSend call) rest.roomCalls

/-- The octets left in a room of `handle`, when this call is the `send_room` that gave it. -/
def NativeTcpRoomCall.gave {before after : State} (handle : sockets.TcpHandle) :
    NativeTcpRoomCall driver tcp udp deviceMtu before after → Option (Slice U8)
  | .splitSend (.room asked (.Ok _) _ written _ _ _ _) =>
    if asked.tag = handle.tag ∧ asked.row = handle.row then some written else none
  | _ => none

/-- The calls that end a room given to `handle`, each read from its own arguments and
answer. -/
inductive NativeTcpRoomCall.Ends (handle : sockets.TcpHandle) :
    {before after : State} → NativeTcpRoomCall driver tcp udp deviceMtu before after → Prop
  /-- `send_written`, whatever it answered, for zero too. -/
  | committed {before after : State} {count : Usize} {answer} {ran} {rest} :
      Ends handle (.splitSend (before := before) (after := after) (.written handle count answer ran rest))
  /-- `send_slice`, whatever it answered. -/
  | copied {before after : State} {data : Slice U8} {answer} {table} {position} {ran} {iEq} {dEq} {sEq} :
      Ends handle (.mixed (before := before) (after := after)
        (.send_slice handle data answer table position ran iEq dEq sEq))
  /-- The recorded pair of a room and its `send_written`, with nothing between. -/
  | adjacent {before after : State} {first payload : Slice U8} {back} {answer} {table} {some_} {fits} {room}
      {written} {sent} {iEq} {dEq} {sEq} :
      Ends handle (.mixed (before := before) (after := after)
        (.send_inplace handle first payload back answer table some_ fits room written sent iEq dEq sEq))
  | closed {before after : State} {table} {ran} {iEq} {dEq} {sEq} :
      Ends handle (.mixed (before := before) (after := after) (.close handle (.Ok ()) table ran iEq dEq sEq))
  /-- A `close` that found no connection left. -/
  | closedGone {before after : State} {table} {ran} {iEq} {dEq} {sEq} :
      Ends handle (.mixed (before := before) (after := after)
        (.close handle (.Err .InvalidState) table ran iEq dEq sEq))
  | aborted {before after : State} {table} {ran} {iEq} {dEq} {sEq} :
      Ends handle (.mixed (before := before) (after := after) (.abort handle (.Ok ()) table ran iEq dEq sEq))
  | removed {before after : State} {ran} {iEq} {dEq} :
      Ends handle (.mixed (before := before) (after := after) (.remove_tcp handle (.Ok ()) ran iEq dEq))
  | released {before after : State} {ran} {iEq} {dEq} :
      Ends handle (.mixed (before := before) (after := after) (.release_tcp handle (.Ok ()) ran iEq dEq))
  /-- `add_tcp` named the same row again. -/
  | reused {before after : State} {named : sockets.TcpHandle} {ran} {iEq} {dEq} (row : named.row = handle.row) :
      Ends handle (.mixed (before := before) (after := after) (.add_tcp (.Ok named) ran iEq dEq))
  /-- A whole poll: it ends with `finish_egress_poll`. -/
  | polled {before after : State} {timestamp} {answer} {ran} :
      Ends handle (.mixed (before := before) (after := after) (.poll timestamp answer ran))
  /-- `poll_egress` ends with `finish_egress_poll` too. -/
  | egressPolled {before after : State} {timestamp} {answer} {ran} :
      Ends handle (.pollEgress (before := before) (after := after) timestamp answer ran)
  /-- `poll_ingress_single` that had a frame ends with `finish_poll`. With none it does
  not, and is not here. -/
  | ingressPolled {before after : State} {timestamp} {answer} {ran} (frame : answer ≠ .None) :
      Ends handle (.pollIngress (before := before) (after := after) timestamp answer ran)

/-- One handle's room through a history, in order. The two options are the room given
before the calls and the one still given after them. -/
inductive TcpRoomLedger (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (handle : sockets.TcpHandle) : Option TcpRoomLoan → {before after : State} →
      NativeTcpRoomCalls driver tcp udp deviceMtu before after → Option TcpRoomLoan → Prop
  | nil {room : Option TcpRoomLoan} {state : State} : TcpRoomLedger laws handle room (.nil state) room
  /-- No room was followed, and this call gave none. -/
  | none {before middle after : State} {call : NativeTcpRoomCall driver tcp udp deviceMtu before middle}
      {rest : NativeTcpRoomCalls driver tcp udp deviceMtu middle after} {last : Option TcpRoomLoan}
      (quiet : call.gave handle = none) (later : TcpRoomLedger laws handle none rest last) :
      TcpRoomLedger laws handle none (.cons call rest) last
  /-- This call gave `loan`. A room given before is replaced by it: the new run is the
  same run of the same storage, so what the caller left now lies over all that was left
  before. -/
  | gave {before middle after : State} {call : NativeTcpRoomCall driver tcp udp deviceMtu before middle}
      {rest : NativeTcpRoomCalls driver tcp udp deviceMtu middle after} {room last : Option TcpRoomLoan}
      {loan : TcpRoomLoan} (named : loan.handle = handle) (gave : call.gave handle = some loan.written)
      (count : loan.epoch = before.sockets.tcp.epoch) (stands : TcpRoomStands tcp laws loan middle.sockets.tcp)
      (replaces : ∀ old, room = some old → loan = { old with written := loan.written } ∧
        loan.written.length = old.written.length)
      (later : TcpRoomLedger laws handle (some loan) rest last) :
      TcpRoomLedger laws handle room (.cons call rest) last
  /-- This call left the room as it was. -/
  | kept {before middle after : State} {call : NativeTcpRoomCall driver tcp udp deviceMtu before middle}
      {rest : NativeTcpRoomCalls driver tcp udp deviceMtu middle after} {loan : TcpRoomLoan}
      {last : Option TcpRoomLoan} (quiet : call.gave handle = none)
      (stands : TcpRoomStands tcp laws loan middle.sockets.tcp)
      (later : TcpRoomLedger laws handle (some loan) rest last) :
      TcpRoomLedger laws handle (some loan) (.cons call rest) last
  /-- This call ended the room. -/
  | ended {before middle after : State} {call : NativeTcpRoomCall driver tcp udp deviceMtu before middle}
      {rest : NativeTcpRoomCalls driver tcp udp deviceMtu middle after} {loan : TcpRoomLoan}
      {last : Option TcpRoomLoan} (ends : call.Ends handle) (over : TcpRoomOver tcp loan middle.sockets.tcp)
      (later : TcpRoomLedger laws handle none rest last) :
      TcpRoomLedger laws handle (some loan) (.cons call rest) last

/-- `P` at every state from which one of these calls gave `handle` a room. -/
def NativeTcpRoomCalls.GivesFrom (handle : sockets.TcpHandle) (P : State → Prop) :
    {before after : State} → NativeTcpRoomCalls driver tcp udp deviceMtu before after → Prop
  | _, _, .nil _ => True
  | before, _, .cons call rest => (call.gave handle ≠ none → P before) ∧ rest.GivesFrom handle P

theorem NativeTcpRoomCalls.GivesFrom.append {handle : sockets.TcpHandle} {P : State → Prop}
    {before middle after : State} {first : NativeTcpRoomCalls driver tcp udp deviceMtu before middle}
    {second : NativeTcpRoomCalls driver tcp udp deviceMtu middle after} (one : first.GivesFrom handle P)
    (two : second.GivesFrom handle P) : (first.append second).GivesFrom handle P := by
  induction first with
  | nil => exact two
  | cons _ _ ih => exact ⟨one.1, ih one.2 two⟩

/-- The recorded calls between two split sends give no room that outlasts them. -/
theorem NativeMixedDeferredCalls.gives_none (handle : sockets.TcpHandle) (P : State → Prop)
    {before after : State} (calls : NativeMixedDeferredCalls driver tcp udp deviceMtu before after) :
    calls.roomCalls.GivesFrom handle P := by
  induction calls with
  | nil => trivial
  | mixed _ _ ih | tcpRead _ _ ih | setAddressing _ _ _ _ _ ih => exact ⟨fun gave => (gave rfl).elim, ih⟩

theorem NativeSelectedMixedCalls.gives_none (handle : sockets.TcpHandle) (P : State → Prop)
    {before after : State} (calls : NativeSelectedMixedCalls driver tcp udp deviceMtu before after) :
    calls.roomCalls.GivesFrom handle P := by
  induction calls with
  | nil => trivial
  | segment head _ ih => exact (head.gives_none handle P).append ih
  | readWake _ _ ih | readTcpReport _ _ _ ih | bind _ _ _ _ _ _ _ _ _ ih =>
    exact ⟨fun gave => (gave rfl).elim, ih⟩

end StackGlue.Poll
