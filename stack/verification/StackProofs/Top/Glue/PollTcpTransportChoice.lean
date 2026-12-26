import StackProofs.Top.Glue.PollTransportChoice
import StackProofs.Top.Glue.PollTcpEgressSpecCore
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.PrepareTcpEth

/-! A prepared TCP segment fixes its turn before any network action. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open fictionet_interface_packets (Frame)
open StackDriven.Prepare (networkTakes)
open StackGlue (tcpLayer udp_after_preference)
open Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "rowOps" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- When TCP has an offer, its step has the same output with TCP already selected. -/
theorem tcp_step_with_preferred_turn (isIp : Bool) (driver : device.Device D)
    (s : iface.InterfaceOf R MB) (now : time.Instant) (dev : D)
    (set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)
    {offer : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {next : fictionet_layer_tcp.Tcp TM B G C O}
    (ready : (StackGlue.tcpLayer Tcp).prepare set.tcp.host s.stack.last_now =
      ok (some offer, next)) :
    iface.egress.InterfaceOf.tcp_step isIp driver tcp udp
      { s with stack := { s.stack with turn := .First } } now dev set =
    iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set := by
  have read : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      Tcp set.tcp.host s.stack.last_now = ok (some offer, next) := ready
  have ip : tx.Stack.prepare_tcp_ip Tcp { s.stack with turn := .First } set.tcp.host =
      tx.Stack.prepare_tcp_ip Tcp s.stack set.tcp.host :=
    StackEffect.Tx.prepare_tcp_ip_turn .First read
  have eth : tx.Stack.prepare_tcp_eth Tcp { s.stack with turn := .First } set.tcp.host =
      tx.Stack.prepare_tcp_eth Tcp s.stack set.tcp.host :=
    StackEffect.Tx.prepare_tcp_eth_turn .First read
  cases s
  cases isIp <;> simp only [iface.egress.InterfaceOf.tcp_step, Bool.false_eq_true, ↓reduceIte, ip, eth]

/-- The active TCP witness continues from the reached point selected for the native call. -/
abbrev TcpActiveReplayAtCursor
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A) (initial : Layers) (inv : Point → Prop)
    (isIp : Bool) (dev0 : D) : Prop :=
  ∀ {start out : State} {w : iface.Went},
    EgressCursor driver now tcp udp api initial inv dev0 start → w ≠ .Nothing →
    iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now start.dev start.sockets =
      ok (w, out.toTuple) →
    ∃ (selected : Point), ∃ priorOps control joined ops,
      PollReach tcp udp api initial selected.joined ∧
      TxDeviceTrace driver now dev0 priorOps selected.concrete.dev ∧
      selected.concrete.ifaceState.stack.last_now = start.ifaceState.stack.last_now ∧
      TurnStepJoinedByRows driver tcp udp now selected.concrete.ifaceState selected.concrete.dev
        selected.concrete.sockets selected.control selected.joined w ops
        out.ifaceState out.dev out.sockets control joined ∧ inv ⟨out, control, joined⟩

/-- Record the outcome of each active TCP step at its returned cursor. -/
abbrev TcpActiveOutcomeAtCursor
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A) (initial : Layers) (inv : Point → Prop)
    (isIp : Bool) (dev0 : D) : Prop :=
  ∀ {start out : State} {went : iface.Went}, EgressCursor driver now tcp udp api initial inv dev0 start →
    went ≠ .Nothing →
    iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now
      start.dev start.sockets = ok (went, out.toTuple) →
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 went out

/-- The successful-send callback needed by terminal idle replay. -/
abbrev TcpSentOutcomeAtCursor
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A) (initial : Layers) (inv : Point → Prop)
    (isIp : Bool) (dev0 : D) : Prop :=
  ∀ {start out : State}, EgressCursor driver now tcp udp api initial inv dev0 start →
    iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now
      start.dev start.sockets = ok (.Sent, out.toTuple) →
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 .Sent out

/-- The original joined active receipt supplies the same cursor outcome. -/
theorem TcpActiveReplayAtCursor.activeOutcome
    {isIp : Bool} {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} (replay : TcpActiveReplayAtCursor driver now tcp udp api initial inv isIp dev0) :
    TcpActiveOutcomeAtCursor driver now tcp udp api initial inv isIp dev0 := by
  intro start out went cursor active step
  obtain ⟨selected, _, control, joined, _, reached, tx, clock, witness, live⟩ :=
    replay cursor active step
  exact turnHistoryOutcome_of_turnStepJoined (before := selected) (after := ⟨out, control, joined⟩)
    reached tx witness (fun _ => (tcp_step_keeps_udp isIp driver tcp udp step).2.trans clock.symm)
    (fun impossible => (active impossible).elim) live

#print axioms tcp_step_with_preferred_turn

end StackGlue.Poll
