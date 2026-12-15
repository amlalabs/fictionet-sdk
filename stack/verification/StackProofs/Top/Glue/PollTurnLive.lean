import StackProofs.Top.Glue.PollTxTrace

/-! The scheduler uses per-step matches only at live states. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp : Bool}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Outcome" => iface.Went × iface.InterfaceOf R MB × D ×
  sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The exact result of one visited transport step lifts on live inputs. -/
def LiveTurnStep
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (inv : Point → Prop) (step : State → Result Outcome) : Prop :=
  ∀ (before : Point) (after : State) (went : iface.Went), before.related → inv before →
    step before.concrete = ok (went, after.toTuple) →
    ∃ control joined ops,
      TurnStepJoined driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went ops
        after.ifaceState after.dev after.sockets control joined ∧ inv ⟨after, control, joined⟩

private theorem tcp_live_leg
    (inv : Point → Prop)
    (step : LiveTurnStep driver now tcp udp inv
      (fun s => iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s.ifaceState now s.dev s.sockets))
    (wake : ∀ (point : Point) tick, inv point →
      fictionet_layer_tcp.Tcp.single_row_idle_wake tcp.fictionet_layer_tcpmemoryMemoryInst
        point.concrete.sockets.tcp.host = ok tick → tick ≠ 0#u64 →
      inv { point with concrete := { point.concrete with sockets := { point.concrete.sockets with
        tcp := { point.concrete.sockets.tcp with due_at := tick } } } })
    (done : ∀ (point : Point) changed after, inv point →
      sockets.tcp.TcpSockets.egress_done tcp point.concrete.sockets.tcp changed = ok after →
      inv { point with concrete := { point.concrete with
        sockets := { point.concrete.sockets with tcp := after } } })
    (eligible udpMay : Bool) :
    LiftsLeg (fun p => p.related ∧ inv p) (nativeTcpLeg driver now tcp udp isIp eligible udpMay)
      (IfEligible eligible (TcpLeg driver now tcp udp isIp udpMay)) := by
  rintro ⟨⟨s, dev, set⟩, control, joined⟩ changed went state dev' sockets marked ⟨related, live⟩ returned
  cases eligible with
  | false =>
    have eq := Library.ok_inj returned
    cases eq
    exact ⟨control, joined, [], ⟨rfl, rfl, rfl, related⟩, related, live⟩
  | true =>
    obtain ⟨mid, sent, written, run, swept, eq, _⟩ := tcp_turn_to_run returned
    obtain ⟨c, j, ops, trace, kept⟩ := tcp_turn_run_lift_live run
      (fun s dev set c j => inv ⟨⟨s, dev, set⟩, c, j⟩)
      (fun rel live returned => step ⟨⟨_, _, _⟩, _, _⟩ ⟨_, _, _⟩ _ rel live returned)
      (fun s dev set c j tick live read nz => wake ⟨⟨s, dev, set⟩, c, j⟩ tick live read nz)
      related live
    refine ⟨c, j, ops, ⟨mid, sent, written, trace, swept, eq⟩, ?_⟩
    subst sockets
    exact ⟨(tcp_turn_of_trace (changed := changed) trace swept).2.1,
      done ⟨⟨state, dev', mid⟩, c, j⟩ _ _ kept swept⟩

private theorem udp_live_leg
    (inv : Point → Prop)
    (step : LiveTurnStep driver now tcp udp inv
      (fun s => iface.egress.InterfaceOf.udp_step isIp driver tcp udp s.ifaceState now s.dev s.sockets))
    (eligible tcpDue : Bool) :
    LiftsLeg (fun p => p.related ∧ inv p) (nativeUdpLeg driver now tcp udp isIp eligible tcpDue)
      (IfEligible eligible (UdpLeg driver now tcp udp isIp tcpDue)) := by
  rintro ⟨⟨s, dev, set⟩, control, joined⟩ changed went state dev' sockets marked ⟨related, live⟩ returned
  cases eligible with
  | false =>
    have eq := Library.ok_inj returned
    cases eq
    exact ⟨control, joined, [], ⟨rfl, rfl, rfl, related⟩, related, live⟩
  | true =>
    obtain ⟨sent, run, _⟩ := udp_turn_to_run returned
    obtain ⟨c, j, ops, trace, kept⟩ := udp_turn_run_lift_live run
      (fun s dev set c j => inv ⟨⟨s, dev, set⟩, c, j⟩)
      (fun rel live returned => step ⟨⟨_, _, _⟩, _, _⟩ ⟨_, _, _⟩ _ rel live returned)
      related live
    exact ⟨c, j, ops, ⟨sent, trace⟩, udp_turn_trace_related trace, kept⟩

/-- Lift each executed transport step in order, including an idle primary leg
followed by a fallback. Keep the returned live state and the actual TX calls. -/
theorem turn_to_live_order
    (inv : Point → Prop)
    (tcpStep : LiveTurnStep driver now tcp udp inv
      (fun s => iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s.ifaceState now s.dev s.sockets))
    (udpStep : LiveTurnStep driver now tcp udp inv
      (fun s => iface.egress.InterfaceOf.udp_step isIp driver tcp udp s.ifaceState now s.dev s.sockets))
    (wake : ∀ (point : Point) tick, inv point →
      fictionet_layer_tcp.Tcp.single_row_idle_wake tcp.fictionet_layer_tcpmemoryMemoryInst
        point.concrete.sockets.tcp.host = ok tick → tick ≠ 0#u64 →
      inv { point with concrete := { point.concrete with sockets := { point.concrete.sockets with
        tcp := { point.concrete.sockets.tcp with due_at := tick } } } })
    (done : ∀ (point : Point) changed after, inv point →
      sockets.tcp.TcpSockets.egress_done tcp point.concrete.sockets.tcp changed = ok after →
      inv { point with concrete := { point.concrete with
        sockets := { point.concrete.sockets with tcp := after } } })
    {before : Point} {after : State} {tcpDue udpMay changed marked : Bool} {went : iface.Went}
    (related : before.related) (live : inv before)
    (returned : iface.egress.InterfaceOf.turn isIp driver tcp udp before.concrete.ifaceState now
      before.concrete.dev before.concrete.sockets (tcpDue, udpMay) changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    ∃ control joined ops,
      let out : Point := ⟨after, control, joined⟩
      TurnOrder driver now tcp udp isIp tcpDue udpMay before went ops out ∧
      out.related ∧ inv out ∧ TxDeviceTrace driver now before.concrete.dev ops after.dev := by
  obtain ⟨c, j, ops, order, related, kept⟩ := turn_to_order (fun p => p.related ∧ inv p)
    (tcp_live_leg inv tcpStep wake done) (udp_live_leg inv udpStep) ⟨related, live⟩ returned
  exact ⟨c, j, ops, order, related, kept, turn_order_tx_trace order⟩

/-- Extract the exact TCP-only writeback when its prepare is empty.
The other half is still eligible for the fallback. -/
theorem tcp_idle_step_to_joined
    {before : Point} {after : State} {went : iface.Went}
    {next : fictionet_layer_tcp.Tcp TM B G C O}
    (related : before.related)
    (idle : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      tcp.fictionet_layer_tcpmemoryMemoryInst before.concrete.sockets.tcp.host
      before.concrete.ifaceState.stack.last_now = ok (none, next))
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp before.concrete.ifaceState
      now before.concrete.dev before.concrete.sockets = ok (went, after.toTuple)) :
    ∃ joined, TurnStepJoined driver tcp udp now before.concrete.ifaceState before.concrete.dev
      before.concrete.sockets before.control before.joined went [] after.ifaceState after.dev after.sockets
      before.control joined := by
  have ran := tcp_step_nothing_eq driver tcp udp isIp _ before.concrete.sockets now before.concrete.dev next idle
  cases after
  have eq := Library.ok_inj (ran.symm.trans returned)
  cases eq
  exact ⟨_, .nothingHalf related (.inl ⟨idle, rfl⟩)
    (Related.frame related (fun j => { j with upper := { j.upper with first := next } }) rfl)⟩

/-- Extract the exact UDP-only writeback when its prepare is empty. -/
theorem udp_idle_step_to_joined
    {before : Point} {after : State} {went : iface.Went}
    {next : fictionet_layer_udp.Udp UM U P Rows Addr}
    (related : before.related)
    (idle : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      udp.fictionet_layer_udpmemoryMemoryInst before.concrete.sockets.udp.udp
      before.concrete.ifaceState.stack.last_now = ok (none, next))
    (returned : iface.egress.InterfaceOf.udp_step isIp driver tcp udp before.concrete.ifaceState
      now before.concrete.dev before.concrete.sockets = ok (went, after.toTuple)) :
    ∃ joined, TurnStepJoined driver tcp udp now before.concrete.ifaceState before.concrete.dev
      before.concrete.sockets before.control before.joined went [] after.ifaceState after.dev after.sockets
      before.control joined := by
  have ran := udp_step_nothing_eq driver tcp udp isIp _ before.concrete.sockets now before.concrete.dev next idle
  cases after
  have eq := Library.ok_inj (ran.symm.trans returned)
  cases eq
  exact ⟨_, .nothingHalf related (.inr ⟨idle, rfl⟩)
    (Related.frame related (fun j => { j with upper := { j.upper with second := next } }) rfl)⟩

#print axioms tcp_idle_step_to_joined
#print axioms udp_idle_step_to_joined

#print axioms turn_to_live_order

end StackGlue.Poll
