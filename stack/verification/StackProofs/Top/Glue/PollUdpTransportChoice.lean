import StackProofs.Top.Glue.PollTransportChoice
import StackProofs.Top.Glue.PollLowerIdle
import StackProofs.Top.Glue.PollTransportIdleReplay
import StackProofs.Top.Glue.PollUdpSchedulerReplay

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

/-- Selecting UDP changes only the turn in the read of an idle lower step. -/
theorem UdpLowerStart.chooseTransport {before : Point} {ready : State}
    {pending : layer.Pending (Frame U32)} (start : UdpLowerStart before ready pending)
    (turn : layer.Turn) :
    UdpLowerStart (before.chooseTransport turn) (ready.chooseTransport turn) pending := by
  refine ⟨rfl, start.clock, start.device, ?_, start.sockets, start.lower⟩
  exact congrArg (fun s : iface.InterfaceOf R MB =>
    { s with stack := { ready.ifaceState.stack with turn := turn } }) start.iface

private theorem udp_step_reads_prepare
    {isIp : Bool} {ready after : State} {went : iface.Went}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets = ok (went, after.toTuple)) :
    ∃ offer next, (udpLayer Udp).prepare ready.sockets.udp.udp
      ready.ifaceState.stack.last_now = ok (offer, next) := by
  unfold iface.egress.InterfaceOf.udp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨_, prepared, _⟩ := Library.bind_ok_inv step
    unfold tx.Stack.prepare_udp_ip at prepared
    obtain ⟨⟨offer, next⟩, read, _⟩ := Library.bind_ok_inv prepared
    exact ⟨offer, next, read⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨_, prepared, _⟩ := Library.bind_ok_inv step
    unfold tx.Stack.prepare_udp_eth at prepared
    obtain ⟨⟨offer, next⟩, read, _⟩ := Library.bind_ok_inv prepared
    exact ⟨offer, next, read⟩

/-- Replay an active UDP step through its chosen member, preserving the native
TCP table even when TCP would have offered a segment if called. -/
theorem udp_active_step_after_tcp_skip
    {isIp : Bool} {before : Point} {ready after : State} {went : iface.Went}
    {pending : layer.Pending (Frame U32)}
    (start : UdpLowerStart before ready pending)
    (matchActive : UdpActiveMatch (driver := driver) (now := now) (tcp := tcp) (udp := udp)
      isIp (before.chooseTransport .Second))
    (active : went ≠ .Nothing)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets = ok (went, after.toTuple)) :
    let selected := before.chooseTransport .Second
    ∃ control joined ops,
      TurnStepJoinedByRows driver tcp udp now selected.concrete.ifaceState selected.concrete.dev
        selected.concrete.sockets selected.control selected.joined went ops
        after.ifaceState after.dev after.sockets control joined := by
  obtain ⟨offer, next, prepared⟩ := udp_step_reads_prepare step
  cases offer with
  | none =>
    have idle := udp_step_nothing_eq driver tcp udp isIp ready.ifaceState
      ready.sockets now ready.dev next prepared
    exact (active (congrArg Prod.fst (Library.ok_inj (step.symm.trans idle)))).elim
  | some packet =>
    exact matchActive ((start.chooseTransport .Second).preferred_udp rfl) active
      ((udp_step_with_preferred_turn isIp prepared).trans step)

/-- When UDP returns no offer and TCP was skipped, replay exactly the idle UDP writeback. -/
theorem terminal_udp_idle_tcp_skipped
    {Q A : Type} {base : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {isIp : Bool} {dev0 : D} {before : Point} {after : State} {ops : List (FrameOp D)}
    (related : RelatedByRows TcpRows before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (invIdle : UdpIdleInv tcp udp inv inv)
    (reach : PollReach tcp udp (chainTransportIdleApi tcp udp base) initial before.joined)
    (tx : TxDeviceTrace driver now dev0 ops before.concrete.dev)
    (live : inv before)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp before.concrete.ifaceState now
      before.concrete.dev before.concrete.sockets = ok (.Nothing, after.toTuple)) :
    TurnHistoryOutcome driver now tcp udp (chainTransportIdleApi tcp udp base) initial inv dev0
      .Nothing after := by
  obtain ⟨ifaceEq, devEq, written, prepared, socketsEq⟩ := udp_step_nothing_inv step
  obtain ⟨joined, reached, lower, pending, first, _, _, kept, _⟩ :=
    udp_idle_reaches_by_rows related reach prepared
  refine .settled (fun impossible => nomatch impossible) (pt := ⟨after, before.control, joined⟩) reached (devEq ▸ tx) ?_
  have stateEq : after = { before.concrete with sockets := {
      before.concrete.sockets with udp := { before.concrete.sockets.udp with udp := written } } } := by
    cases after
    simp_all
  rw [stateEq]
  exact invIdle before written joined live prepared lower pending first kept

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

/-- Match the native UDP step from either cursor without checking a skipped TCP member. -/
theorem udp_step_outcome_at_cursor
    {Q A Q' A' : Type} {base : Api Layers Q A} {scheduler : Api Layers Q' A'}
    {initial : Layers} {inv : Point → Prop} {isIp : Bool} {dev0 : D}
    (embed : ∀ {before after},
      PollReach tcp udp (chainScheduleApi (networkTakes R MB) (TransportOps).LayerInst scheduler)
        before after →
      PollReach tcp udp (chainTransportIdleApi tcp udp base) before after)
    (selectUdp : ∀ (point : Layers) (_tick : U64),
      PollReach tcp udp (chainTransportIdleApi tcp udp base) point (chooseTransport point .Second))
    (related : ∀ pt : Point, inv pt → RelatedByRows TcpRows pt.concrete.ifaceState pt.concrete.sockets
      pt.control pt.joined)
    (quietAt : ∀ pt : Point, inv pt → ∃ pending, UdpLowerStart pt pt.concrete pending)
    (matchActive : ∀ pt : Point, inv pt →
      UdpActiveMatch (driver := driver) (now := now) (tcp := tcp) (udp := udp)
        isIp (pt.chooseTransport .Second))
    (keep : ∀ pt : Point, inv pt →
      UdpMatchPreserves (driver := driver) (now := now) (tcp := tcp) (udp := udp)
        (pt.chooseTransport .Second) inv)
    (invIdle : UdpIdleInv tcp udp inv inv) :
    UdpStepOutcomeAtCursor driver now tcp udp (chainTransportIdleApi tcp udp base)
      initial inv isIp dev0 := by
  intro ready after went cursor step
  by_cases empty : went = .Nothing
  · subst went
    obtain ⟨point, _, rfl, reached, tx, live⟩ := egress_idle_cursor_exact_of_schedule embed cursor
    exact terminal_udp_idle_tcp_skipped (related point live) invIdle reached tx live step
  · have activeFrom (before : Point) (ops : List (FrameOp D)) (pending : layer.Pending (Frame U32))
        (lower : UdpLowerStart before ready pending) (live : inv before)
        (reached : PollReach tcp udp (chainTransportIdleApi tcp udp base) initial before.joined)
        (tx : TxDeviceTrace driver now dev0 ops ready.dev) :
        TurnHistoryOutcome driver now tcp udp (chainTransportIdleApi tcp udp base) initial inv dev0
          went after := by
      obtain ⟨control, joined, _, matched⟩ :=
        udp_active_step_after_tcp_skip lower (matchActive before live) empty step
      have selected := reached.append (selectUdp before.joined ready.ifaceState.stack.last_now)
      have selectedTx : TxDeviceTrace driver now dev0 ops (before.chooseTransport .Second).concrete.dev :=
        lower.device ▸ tx
      have sameClock : after.ifaceState.stack.last_now =
          (before.chooseTransport .Second).concrete.ifaceState.stack.last_now :=
        (udp_step_keeps_clock step).trans lower.clock
      exact turnHistoryOutcome_of_turnStepJoined
        (after := ⟨after, control, joined⟩) selected selectedTx matched
        (fun _ => sameClock) (fun h => (empty h).elim) (keep before live matched)
    cases cursor with
    | @exact point ops reached tx live =>
      obtain ⟨pending, lower⟩ := quietAt point live
      exact activeFrom point ops pending lower live reached tx
    | @afterLowerIdle before post ops reached tx idle socketsEq ifaceEq liveBefore livePost =>
      have lower := UdpLowerStart.of_idle (related before liveBefore) (related post livePost)
        idle socketsEq ifaceEq
      exact activeFrom before ops post.control.networkPending lower liveBefore reached tx

private theorem udp_sent_cursor
    {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {after : State}
    (sent : TurnHistoryOutcome driver now tcp udp api initial inv dev0 .Sent after) :
    EgressCursor driver now tcp udp api initial inv dev0 after := by
  cases sent with
  | settled _ reach tx live => exact .exact reach tx live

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
    exact ih (udp_sent_cursor (stepOutcome (after := ⟨mid, midDev, midSet⟩) cursor step))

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
#print axioms UdpLowerStart.chooseTransport
#print axioms udp_active_step_after_tcp_skip
#print axioms terminal_udp_idle_tcp_skipped
#print axioms udp_step_outcome_at_cursor
#print axioms udp_turn_with_addressed_replay

end StackGlue.Poll
