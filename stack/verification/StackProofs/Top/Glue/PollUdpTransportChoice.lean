import StackProofs.Top.Glue.PollTransportChoice
import StackProofs.Top.Glue.PollUdpRetryClock
import StackProofs.Top.Glue.PollTcpFallbackPrep

/-! Replay the addressed UDP step when the native scheduler skips TCP. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open fictionet_interface_packets (Frame)
open Machines.Calls Machines.Storage
open StackDriven.Prepare (networkTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TransportOps" => StackDriven.Prepare.transportsTakes
  tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- An actual UDP offer selects the UDP turn before any lower-layer action. -/
theorem udp_step_with_preferred_turn (isIp : Bool) {ready : State}
    {offer : layer.Header (IpSend U32 Unit)} {next : fictionet_layer_udp.Udp UM U P Rows Addr}
    (prepared : (udpLayer Udp).prepare ready.sockets.udp.udp ready.ifaceState.stack.last_now =
      ok (some offer, next)) :
    iface.egress.InterfaceOf.udp_step isIp driver tcp udp
      (ready.chooseTransport .Second).ifaceState now ready.dev ready.sockets =
    iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState now ready.dev ready.sockets := by
  have read : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      Udp ready.sockets.udp.udp ready.ifaceState.stack.last_now = ok (some offer, next) := prepared
  have ip : tx.Stack.prepare_udp_ip Udp { ready.ifaceState.stack with turn := .Second } ready.sockets.udp.udp =
      tx.Stack.prepare_udp_ip Udp ready.ifaceState.stack ready.sockets.udp.udp := by
    unfold tx.Stack.prepare_udp_ip
    dsimp only
    simp only [read, bind_ok, uncurry_apply_pair]
  have eth : tx.Stack.prepare_udp_eth Udp { ready.ifaceState.stack with turn := .Second } ready.sockets.udp.udp =
      tx.Stack.prepare_udp_eth Udp ready.ifaceState.stack ready.sockets.udp.udp := by
    unfold tx.Stack.prepare_udp_eth
    dsimp only
    simp only [read, bind_ok, uncurry_apply_pair]
  cases ready
  cases isIp <;> simp only [EgressState.chooseTransport, iface.egress.InterfaceOf.udp_step,
    Bool.false_eq_true, ↓reduceIte, ip, eth]

/-- A UDP step continues from the native cursor and records its selected member or idle writeback. -/
abbrev UdpStepOutcomeAtCursor
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A) (initial : Layers) (inv : Point → Prop)
    (isIp : Bool) (dev0 : D) : Prop :=
  ∀ {ready after : State} {went : iface.Went},
    EgressCursor driver now tcp udp api initial inv dev0 ready →
    iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets = ok (went, after.toTuple) →
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after

private theorem udp_turn_run_with_addressed_replay
    {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {isIp tcpDue sent finalSent : Bool} {dev0 : D} {ready after : State} {went : iface.Went}
    (stepOutcome : UdpStepOutcomeAtCursor driver now tcp udp api initial inv isIp dev0)
    (cursor : EgressCursor driver now tcp udp api initial inv dev0 ready)
    (run : UdpTurnRun isIp driver tcp udp now tcpDue ready.ifaceState ready.dev ready.sockets sent
      after.ifaceState after.dev after.sockets finalSent went) :
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after := by
  rcases ready with ⟨readyIface, readyDev, readySockets⟩
  rcases after with ⟨afterIface, afterDev, afterSockets⟩
  dsimp only at run
  revert cursor
  induction run with
  | stop _ step =>
    intro cursor
    exact stepOutcome cursor step
  | sentYield step _ =>
    intro cursor
    exact stepOutcome cursor step
  | @sentMore _ mid _ _ midDev _ _ midSet _ _ _ _ step _ _ ih =>
    intro cursor
    exact ih ((stepOutcome (after := ⟨mid, midDev, midSet⟩) cursor step).exactCursor
      (fun impossible => nomatch impossible))

/-- Fold the actual UDP burst. Only successful sends start another UDP step. -/
theorem udp_turn_with_addressed_replay
    {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {isIp tcpDue changed marked : Bool} {dev0 : D} {ready after : State} {went : iface.Went}
    (stepOutcome : UdpStepOutcomeAtCursor driver now tcp udp api initial inv isIp dev0)
    (cursor : EgressCursor driver now tcp udp api initial inv dev0 ready)
    (returned : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets tcpDue changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after := by
  obtain ⟨_, run, _⟩ := udp_turn_to_run returned
  exact udp_turn_run_with_addressed_replay stepOutcome cursor run

#print axioms udp_step_with_preferred_turn
#print axioms udp_turn_with_addressed_replay

end StackGlue.Poll
