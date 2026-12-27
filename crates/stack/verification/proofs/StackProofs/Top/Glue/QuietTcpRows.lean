import StackProofs.Top.Accept.TcpNamesKept
import StackProofs.Top.Glue.LoopQuiet
import StackProofs.Top.Glue.PollEndWakeTcp
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpPollEgress

/-! # TCP rows after the quiet point of a poll -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {isIp : Bool} {now : time.Instant} {mid out : p.State}

private theorem quiet_tcp_polled {asked marked : Bool} {answer : Bool × Bool}
    (settled : (EgressEnd.quiet asked).settle p.tcp p.udp mid marked = ok (answer, out)) :
    EgressTcpPolled p.tcp mid.ifaceState mid.sockets out.ifaceState out.sockets := by
  rcases EgressEnd.settle_ran settled with ⟨turn, _⟩ | ⟨impossible, _⟩
  · cases turn with
    | turn => exact .of_tcp rfl rfl
    | told _ _ told => exact ⟨rfl, fun _ => socket_unblocked_tcp_polled p.storage.tcpLayer.rows told⟩
  · cases impossible

/-- The resumed egress uses the same clock for its TCP calls. -/
theorem LoopAfter.tcp_polled (run : LoopAfter p isIp now mid out) :
    EgressTcpPolled p.tcp mid.ifaceState mid.sockets out.ifaceState out.sockets := by
  cases run with
  | ends settled => exact quiet_tcp_polled settled
  | again settled rest =>
    exact (quiet_tcp_polled settled).trans
      (resume_egress_tcp_polled p.storage.tcpLayer.rows p.storage.tcpEntries rest.ran)

/-- A resumed egress and its sweep preserve the names of the rows present at the quiet point. -/
theorem LoopAfter.name_kept (run : LoopAfter p isIp now mid out)
    {m : PublicModel p} (reached : PublicReached p mid m)
    {swept : Bool} {after : p.Sockets}
    (sweep : sockets.upper.SocketSet.end_egress_poll p.tcp p.udp out.sockets out.ifaceState.stack.last_now = ok (swept, after))
    {nm : TcpName} (named : tcpNameId nm ∈ names (toHostLog (TcpLayerTopJoin.project m.tcpLog))) :
    TcpTop.NameKept p.tcp.fictionet_layer_tcpmemoryMemoryInst mid.sockets.tcp.host after.tcp.host nm := by
  have ⟨numbered, _, counted⟩ := TcpTop.named_number reached.tcp.1 named
  have loop := run.tcp_polled
  exact (TcpTablePolled.ended p.storage.tcpLayer.rows p.storage.tcpEntries (loop.clock ▸ reached.lower.maxTime)
    (loop.tcp reached.lower.maxTime) sweep).name_kept numbered counted

private theorem tcp_turn_calls {before after : p.State} {udpMay changed marked : Bool} {went : iface.Went}
    (run : iface.egress.InterfaceOf.tcp_turn isIp p.driver p.tcp p.udp before.ifaceState now before.dev before.sockets
      udpMay changed = ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    ∃ ready, TcpEgressCalls p.tcp.fictionet_layer_tcpmemoryMemoryInst before.ifaceState.stack.last_now
      before.sockets.tcp.host false after.sockets.tcp.host ready := by
  have calls {s s' : p.Iface} {dev dev' : p.D} {set set' : p.Sockets} {sent finalSent : Bool} {went : iface.Went}
      (steps : TcpTurnRun isIp p.driver p.tcp p.udp now udpMay s dev set sent s' dev' set' finalSent went) :
      ∃ ready, TcpEgressCalls p.tcp.fictionet_layer_tcpmemoryMemoryInst s.stack.last_now set.tcp.host false set'.tcp.host ready := by
    induction steps with
    | stop _ step | sentYield step _ _ | sentIdle step _ _ _ | sentYieldWake step _ _ _ _ =>
      exact (tcp_step_calls isIp p.driver p.tcp p.udp step).1
    | sentMore step _ _ _ ih | sentMoreWake step _ _ _ _ _ ih =>
      have clock := (tcp_step_keeps_udp isIp p.driver p.tcp p.udp step).2
      obtain ⟨before, called⟩ := (tcp_step_calls isIp p.driver p.tcp p.udp step).1
      obtain ⟨_, rest⟩ := ih
      obtain ⟨after, rest⟩ := (clock ▸ rest).after_prepare before
      exact ⟨after, called.trans rest⟩
  obtain ⟨_, _, _, steps, done, out, -⟩ := tcp_turn_to_run run
  rw [out, (public_egress_done (p := p) done).1]
  exact calls steps

/-- A turn of the transports changes TCP's host only through its egress calls. -/
theorem turn_tcp_egress_calls {before after : p.State} {due waits changed marked : Bool} {went : iface.Went}
    (run : iface.egress.InterfaceOf.turn isIp p.driver p.tcp p.udp before.ifaceState now before.dev before.sockets
      (due, waits) changed = ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    ∃ ready, TcpEgressCalls p.tcp.fictionet_layer_tcpmemoryMemoryInst before.ifaceState.stack.last_now
      before.sockets.tcp.host false after.sockets.tcp.host ready := by
  cases due with
  | false =>
    rw [turn_tcp_skipped_eq before waits changed] at run
    cases waits with
    | false => cases after; cases Library.ok_inj run; exact ⟨_, .nil⟩
    | true => rw [udp_turn_keeps_tcp isIp p.driver p.tcp p.udp run]; exact ⟨_, .nil⟩
  | true =>
    cases first : before.ifaceState.stack.turn with
    | First =>
      rw [turn_tcp_first_eq _ _ _ _ _ _ _ _ _ _ _ first] at run
      obtain ⟨⟨one, face, dev, set, _⟩, ran, rest⟩ := Library.bind_ok_inv run
      have calls := tcp_turn_calls (before := before) (after := ⟨face, dev, set⟩) ran
      cases one with
      | Sent | Retry | Full => cases after; cases Library.ok_inj rest; exact calls
      | Nothing =>
        cases waits with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at rest
          cases after; cases Library.ok_inj rest; exact calls
        | true =>
          simp only [↓reduceIte] at rest
          rw [udp_turn_keeps_tcp isIp p.driver p.tcp p.udp rest]
          exact calls
    | Second =>
      rw [turn_udp_first_eq _ _ _ _ _ _ _ _ _ _ _ first] at run
      obtain ⟨⟨one, face, dev, set, _⟩, ran, rest⟩ := Library.bind_ok_inv run
      have ⟨same, clock⟩ : set.tcp = before.sockets.tcp ∧ face.stack.last_now = before.ifaceState.stack.last_now := by
        cases waits with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at ran; cases Library.ok_inj ran; exact ⟨rfl, rfl⟩
        | true =>
          simp only [↓reduceIte] at ran
          exact udp_turn_frame (s := before) (s' := ⟨face, dev, set⟩) ran
      cases one with
      | Sent | Retry | Full => cases after; cases Library.ok_inj rest; rw [same]; exact ⟨_, .nil⟩
      | Nothing =>
        simp only [↓reduceIte] at rest
        have calls := tcp_turn_calls (before := ⟨face, dev, set⟩) (after := after) rest
        change ∃ ready, TcpEgressCalls _ face.stack.last_now set.tcp.host false _ ready at calls
        rwa [clock, same] at calls

/-- Lift preservation of the TCP host at a fixed clock through the egress loop. -/
theorem LoopCarries.of_tcp_host {tick : U64} {Q : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O → Prop}
    (egress : ∀ {s out : p.State} {due waits before marked : Bool} {went : iface.Went},
      PublicTurnState p isIp s → s.ifaceState.stack.last_now = tick → Q s.sockets.tcp.host →
      iface.egress.InterfaceOf.turn isIp p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets (due, waits) before =
        ok (went, out.ifaceState, out.dev, out.sockets, marked) → Q out.sockets.tcp.host)
    (pulled : ∀ {s : p.State} {quiet : Bool} {face : p.Iface} {set : p.Sockets},
      PublicLoopState p isIp s → s.ifaceState.stack.last_now = tick → Q s.sockets.tcp.host →
      iface.InterfaceOf.pull_phase p.tcp p.udp s.ifaceState s.sockets = ok (quiet, face, set) → Q set.tcp.host)
    (unblocked : ∀ {before after : p.Sockets}, Q before.tcp.host →
      (socketUpper p.tcp p.udp).unblocked before = ok after → Q after.tcp.host)
    (held : ∀ {a b}, Q a →
      fictionet_layer_tcp.Tcp.held_text_waits p.tcp.fictionet_layer_tcpmemoryMemoryInst a tick = ok b → Q b)
    (timers : ∀ {a b}, Q a →
      fictionet_layer_tcp.Tcp.run_timers p.tcp.fictionet_layer_tcpmemoryMemoryInst a tick = ok b → Q b) :
    LoopCarries p isIp now (fun _ state => state.ifaceState.stack.last_now = tick ∧ Q state.sockets.tcp.host)
      (fun _ state => state.ifaceState.stack.last_now = tick ∧ Q state.sockets.tcp.host) := by
  let atClock (s : p.State) := s.ifaceState.stack.last_now = tick ∧ Q s.sockets.tcp.host
  have udp {s : p.State} {set : p.Sockets} (kept : atClock s) (ran : udpPulled p.udp s = ok set) :
      atClock (s.withSockets set) := by
    obtain ⟨_, _, _, _, _, rfl⟩ := udpPulled_ran ran
    exact kept
  have settlement : SettleKeeps p.tcp p.udp atClock := {
    lookups turn kept := by
      cases turn with
      | turn => exact kept
      | told _ _ told => exact ⟨kept.1, unblocked kept.2 told⟩
    textWaits ran kept := ⟨kept.1, held kept.2 (kept.1 ▸ ran)⟩
    runTimers ran kept := ⟨kept.1, timers kept.2 (kept.1 ▸ ran)⟩ }
  refine
    { phase := fun _ _ =>
        { lower := fun _ kept ran => ⟨(lower_step_keeps_last_now ran).trans kept.1, kept.2⟩
          drained := fun _ kept ran => ⟨(lower_drain_keeps_last_now ran).trans kept.1, kept.2⟩
          pull := udp
          pullTurn := udp
          quiet := fun kept reads => by
            cases egress_round_reads_sockets reads
            exact kept
          turn := fun {s after set _ _ _ _ _} here kept reads ran => by
            have marks := egress_round_reads_sockets reads
            have changed : atClock after :=
              ⟨(turn_polled p.storage.tcpLayer.rows ran).clock.trans kept.1,
                egress (s := s.withSockets set) (out := after) here kept.1 (by rw [marks]; exact kept.2) ran⟩
            exact ⟨changed, fun _ => changed⟩
          expire := fun kept _ => kept }
      ended := fun kept ran => EgressEnd.settle_keeps settlement ran kept
      again := fun here kept ran => ⟨(pull_phase_keeps_due ran).2.1.trans kept.1,
        pulled here kept.1 kept.2 ran⟩ }

end StackGlue.Poll
