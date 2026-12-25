import StackProofs.Top.Glue.PollHistoryAssembly
import StackProofs.Top.Glue.PollLowerIdle

/-! Join the first native lower call from a staged poll prefix into stable egress history. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls
open StackDriven.Prepare (networkTakes transportsTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr

/-- The first lower call from `start` leads to `inv`. -/
abbrev LowerRecovers (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (inv : Point → Prop) (start : Point) : Prop :=
  ∀ answer stack dev,
    iface.egress.InterfaceOf.lower_step driver start.concrete.ifaceState.stack now
      start.concrete.dev = ok (answer, stack, dev) →
    ∃ control joined output,
      let post : Point := ⟨{ start.concrete with
        ifaceState := { start.concrete.ifaceState with stack }, dev }, control, joined⟩
      LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst start answer output post ∧ inv post

private theorem recovering_lower_drain_history
    {phaseReady : Option (State → Prop)}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp udpEmpty tcpIdle : Bool} {Q A Q' A' : Type}
    {base : Api Layers Q A} {api : Api Layers Q' A'} {initial : Layers}
    {inv : Point → Prop} {start : Point} {out : Stack R MB} {outDev : D}
    {before continues changed : Bool}
    (embed : ∀ {p q},
      PollReach tcp udp (chainScheduleApi (networkTakes R MB)
        (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst).LayerInst base) p q →
      PollReach tcp udp api p q)
    (spec : EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle api initial inv phaseReady)
    (recover : LowerRecovers driver now tcp udp inv start)
    (reach : PollReach tcp udp api initial start.joined)
    (run : LowerDrain driver now start.concrete.ifaceState.stack start.concrete.dev
      before out outDev continues changed) :
    ∃ final ops,
      final.concrete = { start.concrete with
        ifaceState := { start.concrete.ifaceState with stack := out }, dev := outDev } ∧
      PollReach tcp udp api initial final.joined ∧
      TxDeviceTrace driver now start.concrete.dev ops outDev ∧ inv final := by
  cases run with
  | idle step =>
    obtain ⟨control, joined, output, call, live⟩ := recover .Nothing _ _ step
    cases call with
    | idle lstep lprep lupper lpending ldev =>
      obtain ⟨ops, reached, tx, _⟩ :=
        (retryHandoff_of_scheduled_lower embed) reach (.idle lstep lprep lupper lpending ldev)
      exact ⟨_, ops, rfl, reached, tx, live⟩
  | blocked step =>
    obtain ⟨control, joined, output, call, live⟩ := recover .Full _ _ step
    have reached := lower_transmit_reaches reach call (fun crossed => by cases crossed)
    obtain ⟨ops, tx, _⟩ := lower_call_tx_trace call
    exact ⟨_, ops, rfl, reached, tx, live⟩
  | retry step =>
    exact (lower_step_not_retry driver now _ _ _ _ step).elim
  | @sent _ mid _ _ midDev _ _ _ _ step rest =>
    obtain ⟨control, joined, output, call, live⟩ := recover .Sent mid midDev step
    have reached := lower_transmit_reaches reach call (fun crossed => by cases crossed)
    obtain ⟨ops, tx, _⟩ := lower_call_tx_trace call
    let post : Point := ⟨{ start.concrete with
      ifaceState := { start.concrete.ifaceState with stack := mid }, dev := midDev }, control, joined⟩
    have drain := lower_drain_reaches_and_tx inv spec.lowerStep rest post rfl rfl reached tx live
    change LowerDrainHistory _ _ _ _ _ _ _ _ _ { start.concrete with
      ifaceState := { start.concrete.ifaceState with stack := out }, dev := outDev } at drain
    generalize same : ({ start.concrete with
      ifaceState := { start.concrete.ifaceState with stack := out }, dev := outDev } : State) =
      finalState at drain ⊢
    cases drain with
    | @blocked final ops done txDone liveDone =>
      have devEq : outDev = final.concrete.dev := congrArg EgressState.dev same
      exact ⟨final, ops, rfl, done, devEq.symm ▸ txDone, liveDone⟩
    | @idle pre final ops done txDone idle _ _ _ liveDone =>
      have devEq : outDev = final.concrete.dev := congrArg EgressState.dev same
      exact ⟨final, ops, rfl, done.append (embed (lower_idle_reaches .start idle)),
        devEq.symm ▸ txDone, liveDone⟩

/-- One phase of egress from a point whose first lower call leads to the stable invariant: its first drain in order,
then the stable scheduler. An idle lower step contributes its single scheduled prepare. -/
theorem recovering_phase_history
    {phaseReady : Option (State → Prop)}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp udpEmpty tcpIdle : Bool} {Q A Q' A' : Type}
    {base : Api Layers Q A} {api : Api Layers Q' A'} {initial : Layers}
    {inv : Point → Prop} {start : Point} {out : State} {before changed resume : Bool}
    (embed : ∀ {p q},
      PollReach tcp udp (chainScheduleApi (networkTakes R MB)
        (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst).LayerInst base) p q →
      PollReach tcp udp api p q)
    (spec : EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle api initial inv phaseReady)
    (recover : LowerRecovers driver now tcp udp inv start)
    (reach : PollReach tcp udp api initial start.joined)
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start.concrete before out changed resume)
    (firstReady : ∀ {stack : Stack R MB} {dev : D} {marked : Bool},
      LowerDrain driver now start.concrete.ifaceState.stack start.concrete.dev before stack dev true marked →
      evidenceOk phaseReady
        { start.concrete with ifaceState := { start.concrete.ifaceState with stack }, dev }) :
    ∃ final ops, final.concrete = out ∧ PollReach tcp udp api initial final.joined ∧
      TxDeviceTrace driver now start.concrete.dev ops out.dev ∧ inv final := by
  obtain ⟨_, _, run, settled, -⟩ := run
  refine spec.settled settled ?_
  cases run with
  | full lower ended =>
    obtain ⟨_, ops, same, drained, sent, live⟩ := recovering_lower_drain_history embed spec recover reach lower
    obtain ⟨final, atEnd, reached, kept⟩ := spec.expired same drained live ended
    exact ⟨final, ops, atEnd, reached, sent, kept⟩
  | ready lower turns =>
    obtain ⟨post, ops, same, reached, sent, live⟩ := recovering_lower_drain_history embed spec recover reach lower
    refine until_run_history spec turns ?_ (firstReady lower)
    rw [← same]
    exact .exact reached (by rw [congrArg EgressState.dev same]; exact sent) live

/-- Recover the stable invariant at the first native lower step, and again behind every pull phase of the phases
taken again. -/
theorem egress_loop_history_of_recovering_lower
    {phaseReady : Option (State → Prop)}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp udpEmpty : Bool} {Q A Q' A' : Type}
    {base : Api Layers Q A} {api : Api Layers Q' A'} {initial : Layers}
    {inv : Point → Prop} {start : Point} {out : State} {before changed : Bool}
    (embed : ∀ {p q},
      PollReach tcp udp (chainScheduleApi (networkTakes R MB)
        (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst).LayerInst base) p q →
      PollReach tcp udp api p q)
    (stable : ∀ udpEmpty tcpIdle,
      EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle api initial inv phaseReady)
    (recover : LowerRecovers driver now tcp udp inv start)
    (pull : PullEnters tcp udp api initial start.concrete.ifaceState.cx inv (LowerRecovers driver now tcp udp inv))
    (reach : PollReach tcp udp api initial start.joined)
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start.concrete out before changed)
    (firstReady : ∀ {first : State} {stack : Stack R MB} {dev : D} {before marked : Bool},
      LowerDrain driver now first.ifaceState.stack first.dev before stack dev true marked →
      evidenceOk phaseReady { first with ifaceState := { first.ifaceState with stack }, dev } :=
          by intros; trivial) :
    ∃ final ops, final.concrete = out ∧ PollReach tcp udp api initial final.joined ∧
      TxDeviceTrace driver now start.concrete.dev ops out.dev ∧ inv final :=
  egress_loop_history_of_phases pull
    (fun recover reached ran => recovering_phase_history embed (stable _ _) recover reached ran firstReady)
    reach recover run

end StackGlue.Poll
