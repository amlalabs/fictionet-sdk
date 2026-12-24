import StackProofs.Top.Glue.PollUdpColdWildcardGuardedRoundReadiness
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingGuardedRoundRun
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingGuardedRoundTurns
import StackProofs.Top.Glue.PollLinkDeviceFramesFreshEgress

/-! # The native egress round and pull from the turn laws

`EgressNativeLinkDeviceTurnLaws` asks for `turnReady` at a transport turn only.
The lower step and a drain that stops keep `live` and nothing more. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSockets" => sockets.udp.UdpSockets UM UE U P Rows Addr

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {live : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → List PollLinkEv → Prop}
variable {turnReady : Stack R MB → List PollLinkEv → Prop}

/-- The native laws with no condition, so a receipt can be read from the calls
alone. -/
theorem ColdWildcardResolvingGuardedNativeLaws.unconditional
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀) :
    ColdWildcardResolvingGuardedNativeLaws driver now tcp udp isIp c₀ facts₀ n fun _ : State => True := by
  exact {
    clock := fun _ _ => trivial
    lowerStep := fun _ _ => trivial
    expire := fun _ _ => trivial
    turn := fun run _ at_ => ColdWildcardResolvingGuardedTransportLaws.turn
      ⟨fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => trivial⟩ storage sendFacts run
      trivial at_
    pull := fun _ _ _ _ => trivial
    finish := fun _ _ => trivial }

/-- A pull receipt with a condition that holds where the pull began and that the
native `pull_all` keeps. -/
theorem ColdWildcardResolvingGuardedPull.with_ready {any ready : State → Prop} {state : State}
    {history final : ColdWildcardResolvingHistory} {set : Sockets} {reports : List Ab}
    (pull : ColdWildcardResolvingGuardedPull udp c₀ facts₀ n any state history set final reports)
    (atStart : ready state)
    (keeps : ∀ {after : UdpSockets} {tick : U64} {handed : Bool},
      Stack.impl.last_now state.ifaceState.stack = ok tick →
      sockets.udp.UdpSockets.pull_all udp state.sockets.udp tick = ok (handed, after) →
      ready { state with sockets := { state.sockets with udp := after } }) :
    ColdWildcardResolvingGuardedPull udp c₀ facts₀ n ready state history set final reports := by
  cases pull with
  | skipped udpNext _ at_ => exact .skipped udpNext atStart at_
  | pulled tcpNext clock run frame done _ at_ => exact .pulled tcpNext clock run frame done (keeps clock run) at_

/-- The native `egress_round`, from a state ready for a turn to the result it
returned. -/
theorem coldWildcard_guarded_round_readiness
    (laws : EgressNativeLinkDeviceTurnLaws driver now tcp udp isIp live turnReady)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {start : State} {before : Bool} {result : EgressAdvance State}
    (run : egressRound isIp udpEmpty tcpIdle driver now tcp udp start before = ok result)
    {history : ColdWildcardResolvingHistory} {links : List PollLinkEv}
    (startLive : live start links) (startTurn : turnReady start.ifaceState.stack links)
    (initial : history.At udp c₀ facts₀ n start.sockets) :
    ∃ final reports added frames,
      ColdWildcardGuardedRoundReadiness driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n live turnReady
        start before history links result final reports added frames := by
  obtain ⟨final, reports, round⟩ := coldWildcardResolving_guarded_egress_round
    (.unconditional storage sendFacts) storage sendFacts run trivial initial
  have clocked : live start.clocked links := laws.clock rfl startLive
  have turned : ∀ {went : iface.Went} {out : State} {marked : Bool} {middle : ColdWildcardResolvingHistory},
      ColdWildcardResolvingGuardedTurn driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n (fun _ => True)
        start before history went out marked middle →
      ∃ added frames, EgressLinkDeviceLeg driver now
        (fun s h => live s h ∧ (went = .Sent → turnReady s.ifaceState.stack h)) start.clocked out links added frames := by
    intro went out marked middle turn
    obtain ⟨_, _, _, _, native⟩ := turn.native
    exact (laws.turn (start := start.clocked) native ⟨clocked, startTurn⟩).leg
  cases round with
  | idle asked _ at_ => exact ⟨_, _, _, _, .idle asked clocked at_⟩
  | sent turn =>
    obtain ⟨_, _, leg⟩ := turned turn
    exact ⟨_, _, _, _, .sent turn ⟨⟨leg.atOut.1, leg.atOut.2 rfl⟩, leg.device⟩⟩
  | ended which turn =>
    obtain ⟨_, _, leg⟩ := turned turn
    exact ⟨_, _, _, _, .ended which turn ⟨leg.atOut.1, leg.device⟩⟩
  | lowerEnded turn notSent room lower _ =>
    obtain ⟨_, _, leg⟩ := turned turn
    obtain ⟨_, _, lowered⟩ := (laws.lower lower leg.atOut.1).leg
    exact ⟨_, _, _, _, .lowerEnded turn ⟨leg.atOut.1, leg.device⟩ notSent room lower lowered⟩
  | lowerFull turn lower _ pull =>
    obtain ⟨_, _, leg⟩ := turned turn
    obtain ⟨_, _, lowered⟩ := (laws.lower lower leg.atOut.1).leg
    have atLower := lowered.atOut
    rw [List.append_assoc] at atLower
    exact ⟨_, _, _, _, .lowerFull turn ⟨leg.atOut.1, leg.device⟩ lower lowered
      (pull.with_ready atLower fun clock run => laws.pull clock run atLower)⟩
  | @drainFull out _ _ _ _ stack _ dev _ _ _ turn lower _ drain _ pull =>
    obtain ⟨_, _, leg⟩ := turned turn
    obtain ⟨_, _, lowered⟩ := (laws.lower lower leg.atOut.1).leg
    have atLower := lowered.atOut
    rw [List.append_assoc] at atLower
    obtain ⟨_, _, drained⟩ := (laws.drain
      (start := { out with ifaceState := { out.ifaceState with stack }, dev }) drain.run.1 atLower).leg
    have atDrain := drained.atOut
    rw [List.append_assoc] at atDrain
    exact ⟨_, _, _, _, .drainFull turn ⟨leg.atOut.1, leg.device⟩ lower lowered drain.run.1
      ⟨drained.atOut.1, drained.device⟩ (pull.with_ready atDrain.1 fun clock run => laws.pull clock run atDrain.1)⟩
  | @drained out _ _ _ _ stack _ dev _ _ _ turn lower _ drain pull =>
    obtain ⟨_, _, leg⟩ := turned turn
    obtain ⟨_, _, lowered⟩ := (laws.lower lower leg.atOut.1).leg
    have atLower := lowered.atOut
    rw [List.append_assoc] at atLower
    obtain ⟨_, _, drained⟩ := (laws.drain
      (start := { out with ifaceState := { out.ifaceState with stack }, dev }) drain.run.1 atLower).leg
    have atDrain := drained.atOut
    rw [List.append_assoc] at atDrain
    exact ⟨_, _, _, _, .drained turn ⟨leg.atOut.1, leg.device⟩ lower lowered drain.run.1
      ⟨⟨drained.atOut.1, drained.atOut.2 rfl⟩, drained.device⟩
      (pull.with_ready ⟨atDrain.1, atDrain.2 rfl⟩ fun clock run => ⟨laws.pull clock run atDrain.1, atDrain.2 rfl⟩)⟩

#print axioms ColdWildcardResolvingGuardedNativeLaws.unconditional
#print axioms ColdWildcardResolvingGuardedPull.with_ready
#print axioms coldWildcard_guarded_round_readiness

end StackGlue.Poll
