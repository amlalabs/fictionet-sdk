import StackProofs.Effect.Sockets.EndEgressPoll
import StackProofs.Effect.Sockets.FinishPoll
import StackProofs.Top.Glue.LoopBegun
import StackProofs.Top.Glue.PollNetTraceIpPollsRan
import StackProofs.Top.Glue.PollNetTraceWriteProducerMedium
import StackProofs.Top.Glue.PollPublicPollJoinCalls
import StackProofs.Top.Glue.PollReceivePrepBootstrap
import StackProofs.Top.Glue.PollRefusedLoop
import StackProofs.Top.Glue.TurnKept

/-! # What a poll keeps

One walk through the polls, for a fact of the stack and its sockets. `Entered` holds once the clock and the routes
are set; the sockets may still lack the stack's latest configuration. `Synced` holds once they have it, and `Held` from
the first pull to the end of the poll. A turn of the transports starts where the layers below have nothing more to send
(`Rest`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- What it does to a fact that the sockets get the stack's configuration, and permits to send from 0.0.0.0. -/
structure PrepareKept (p : PublicProfile) (Before After : stackOn! p.link p.ip → p.Sockets → Prop) : Prop where
  /-- The sockets have the stack's configuration. -/
  current : ∀ {a ss}, Before a ss → ss.config_gen = a.config_gen ∨ facade.needs_config_sync ss.config_gen a.config_gen = ok false →
    After a ss
  sync : ∀ {s : p.Iface} {ss after}, Before s.stack ss → iface.InterfaceOf.sync_sockets_slow p.link.mem p.ip.mem p.tcp p.udp s ss = ok after →
    After s.stack after
  refresh : ∀ {a ss after active}, After a ss → sockets.upper.SocketSet.refresh_ipv4_bootstrap p.tcp p.udp ss = ok (active, after) →
    After a after

/-- What each part of a poll that sends nothing does to a fact. -/
structure IntakeKept (p : PublicProfile) (Entered Synced Held : stackOn! p.link p.ip → p.Sockets → Prop) : Prop where
  first : PrepareKept p Entered Synced
  /-- A poll for a host that acquires its address prepares the sockets once more. -/
  again : PrepareKept p Held Held
  synced : ∀ {a ss}, Held a ss → Synced a ss
  pull : ∀ {s s' : p.Iface} {ss after quiet}, Synced s.stack ss →
    iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp s ss = ok (quiet, s', after) → Held s'.stack after
  acquiring : ∀ {a b ss active}, Held a ss → Stack.set_acquiring4 p.link.mem p.ip.mem a active = ok b → Held b ss
  frame : ∀ {a b ss after octets}, Held a ss → Stack.deliver_frame p.link.mem p.ip.mem (socketUpper p.tcp p.udp) a ss octets = ok (b, after) →
    Held b after
  /-- Where TCP is asked for no more, its text waits. -/
  textWaits : ∀ {a ss host}, Held a ss →
    fictionet_layer_tcp.Tcp.held_text_waits p.tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host a.last_now = ok host →
    Held a { ss with tcp := { ss.tcp with host } }
  /-- The end of the poll. UDP's table counts the rows in use then. -/
  finish : ∀ {a ss after swept n}, Held a ss → UdpSocketOccupiedTable p.udp after.udp n →
    sockets.upper.SocketSet.finish_egress_poll p.tcp p.udp ss = ok (swept, after) → Held a after
  /-- The table around TCP may change. -/
  table : ∀ {a ss} {next : p.TcpTable}, Held a ss → next.host = ss.tcp.host → Held a { ss with tcp := next }
  /-- The mark that something changed may change. -/
  mark : ∀ {a ss} {arrived : Bool}, Held a ss → Held a { ss with arrived_changed := arrived }

/-- What each part of a phase of the egress loop does to a fact. A step below the transports is made at a state that public
calls reach. -/
structure PhaseKept (p : PublicProfile) (medium : fictionet_layer_link.Medium) (Rest : stackOn! p.link p.ip → Prop)
    (Held : p.State → Prop) : Prop extends TurnKept p Rest Held where
  lower : ∀ {s : p.Iface} {m : PublicModel p} {ss stack dev dev' went now}, m.base.medium = medium → PublicLowerReached p s m →
    Held ⟨s, dev, ss⟩ →
    iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver s.stack now dev = ok (went, stack, dev') → Held
        ⟨{ s with stack }, dev', ss⟩
  /-- What IP owes the host itself is settled. -/
  inside : ∀ {isIp} {before after : p.State}, PublicLoopState p isIp before → Held before →
    PhaseSettles p.tcp p.udp before after → Held after
  /-- UDP hands up its reports. -/
  pulled : ∀ {s : p.State} {set}, Held s → udpPulled p.udp s = ok set → Held (s.withSockets set)

/-- What each part of a poll does to a fact. -/
structure PollKept (p : PublicProfile) (medium : fictionet_layer_link.Medium) (Rest : stackOn! p.link p.ip → Prop)
    (Entered Synced Held : stackOn! p.link p.ip → p.Sockets → Prop) : Prop
    extends IntakeKept p Entered Synced Held, PhaseKept p medium Rest fun s => Held s.ifaceState.stack s.sockets where
  withTcp := fun held same => table held same
  /-- At the end of a phase the lookups have their turn. -/
  lookups : ∀ {s next : p.State}, LookupsTurn p.tcp p.udp s next → Held s.ifaceState.stack s.sockets →
    Held next.ifaceState.stack next.sockets
  /-- At a full device TCP's timers run, at a state that public calls reach. -/
  runTimers : ∀ {s : p.State} {isIp host}, PublicLoopState p isIp s → Held s.ifaceState.stack s.sockets →
    fictionet_layer_tcp.Tcp.run_timers p.tcp.fictionet_layer_tcpmemoryMemoryInst s.sockets.tcp.host
      s.ifaceState.stack.last_now = ok host →
    Held s.ifaceState.stack { s.sockets with tcp := { s.sockets.tcp with host } }
  /-- At the end of a poll that sends, TCP hands up its reports. -/
  reported : ∀ {a ss after}, Held a ss → sockets.upper.SocketSet.pull_tcp p.tcp p.udp ss a.last_now = ok after →
    Held a after

private theorem PrepareKept.prepare {p : PublicProfile} {Before After : stackOn! p.link p.ip → p.Sockets → Prop}
    (kept : PrepareKept p Before After) {s : p.Iface} {ss after : p.Sockets} {active : Bool} (before : Before s.stack ss)
    (run : iface.InterfaceOf.prepare_sockets_bootstrap p.link.mem p.ip.mem p.tcp p.udp s ss = ok (active, after)) : After s.stack after := by
  unfold iface.InterfaceOf.prepare_sockets_bootstrap at run
  obtain ⟨_, gen, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj gen
  obtain ⟨needs, read, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, synced, run⟩ := Library.bind_ok_inv run
  refine kept.refresh ?_ run
  cases needs with
  | false => cases Library.ok_inj synced; exact kept.current before (.inr read)
  | true => exact kept.sync before synced

namespace IntakeKept

variable {p : PublicProfile} {Entered Synced Held : stackOn! p.link p.ip → p.Sockets → Prop}
  (kept : IntakeKept p Entered Synced Held)

include kept

private theorem entry {s : p.Iface} {ss first : p.Sockets} {acquiring : Bool} (entered : Entered s.stack ss)
    (entry : EntrySockets p s ss acquiring first) : Synced s.stack first := by
  cases entry with
  | matched same => exact kept.first.current entered (.inl same)
  | regular _ _ sync => exact kept.first.sync entered sync
  | acquiring _ _ prepare => exact kept.first.prepare entered prepare

private theorem received {isIp acquiring received : Bool} {s s' : p.Iface} {now : fictionet_core.Time} {dev dev' : p.D}
    {ss after : p.Sockets} (held : Held s.stack ss) (kind : acquiring = false → isIp = isIpMediumBool s.stack.link.medium)
    (ran : iface.ingress.InterfaceOf.receive_frames isIp acquiring p.link.mem p.ip.mem p.driver p.tcp p.udp s now dev ss =
      ok (received, s', dev', after)) : Held s'.stack after := by
  have loop : ∀ {s0 d0 b0 rec0 res}, ReceiveLoopRun isIp acquiring p.driver p.tcp p.udp now s0 d0 b0 rec0 res →
      (acquiring = false → isIp = isIpMediumBool s0.stack.link.medium) → Held s0.stack b0 → Held res.2.1.stack res.2.2.2 := by
    intro s0 d0 b0 rec0 res run
    induction run with
    | stop _ => exact fun _ => id
    | step _ delivered _ _ ih =>
      intro kind held
      rw [deliver_branch_eq _ _ _ _ _ _ _ fun plain =>
        have is := medium_of_isIpMediumBool (kind plain); ⟨is.1, is.2.1⟩] at delivered
      exact ih (by rwa [(deliver_frame_keeps_fields _ delivered).2.2]) (kept.frame held delivered)
  exact loop ((receive_frames_loop_iff isIp acquiring p.driver p.tcp p.udp now s dev ss false _).mp ran) kind held

/-- **`tell_ip_addrs`.** -/
theorem tell_ip_addrs {s next : p.Iface} {ss told : p.Sockets}
    (entered : Entered s.stack (clockedSockets ss s.stack.last_now s.clockMicros))
    (ran : iface.InterfaceOf.tell_ip_addrs p.link.mem p.ip.mem p.tcp p.udp s ss = ok (next, told)) : Held next.stack told := by
  obtain ⟨_, _, sync, pull⟩ := tell_ip_addrs_ran ran
  refine kept.pull ?_ pull
  unfold iface.InterfaceOf.sync_sockets at sync
  obtain ⟨_, gen, sync⟩ := Library.bind_ok_inv sync
  cases Library.ok_inj gen
  obtain ⟨needs, read, sync⟩ := Library.bind_ok_inv sync
  cases needs with
  | false => cases Library.ok_inj sync; exact kept.first.current entered (.inr read)
  | true => exact kept.first.sync entered sync

variable {before after : p.State} {timestamp : fictionet_core.Time}
  (entered : ∀ {eff timed cfg}, iface.InterfaceOf.advance_time p.link.mem p.ip.mem before.ifaceState timestamp = ok (eff, timed) →
    (if timed.changed then iface.InterfaceOf.routes_due p.link.mem p.ip.mem timed else ok timed) = ok cfg →
    Entered cfg.stack (clockedSockets before.sockets timed.stack.last_now timed.clockMicros))

include entered

/-- **`poll_ingress_single`.** -/
theorem poll_ingress_single {n : Usize} (table : UdpSocketOccupiedTable p.udp after.sockets.udp n)
    {answer : iface.PollIngressSingleResult}
    (ran : iface.ingress.InterfaceOf.poll_ingress_single p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) : Held after.ifaceState.stack after.sockets := by
  obtain ⟨_, _, _, _, _, asked, _, advance, routes, entry, _, receive⟩ := ingress_single_run_iff.1 ran
  have clocked := entered advance routes
  have first : Held asked.ifaceState.stack asked.sockets := by
    cases entry with
    | matched same pull => exact kept.pull (kept.entry clocked (.matched same)) pull
    | regular other boot sync pull => exact kept.pull (kept.entry clocked (.regular other boot sync)) pull
    | acquiring other boot prepare pull again =>
      exact kept.again.prepare (kept.pull (kept.entry clocked (.acquiring other boot prepare)) pull) again
  have finished {a : stackOn! p.link p.ip} {ss last : p.Sockets} {swept : Bool} (held : Held a ss)
      (table : UdpSocketOccupiedTable p.udp last.udp n)
      (finish : sockets.upper.SocketSet.finish_poll p.tcp p.udp ss a.last_now = ok (swept, last)) : Held a last := by
    obtain ⟨host, waits, sweep⟩ := StackEffect.socketSet_finish_poll_iff.mp finish
    have waited := kept.table (next := { ss.tcp with host, now := a.last_now }) (kept.textWaits held waits) rfl
    exact kept.finish waited table sweep
  cases receive with
  | empty _ _ finish => exact kept.mark (finished first table finish)
  | @frame _ _ _ opened delivered closed _ _ _ _ _ _ _ _ _ _ enter deliver leave _ pull finish _ =>
    refine finished (kept.pull (s := { asked.ifaceState with stack := closed }) (kept.synced ?_) pull) table finish
    have into : Held opened asked.sockets := by
      split at enter
      · exact kept.acquiring first enter
      · cases Library.ok_inj enter; exact first
    split at leave
    · exact kept.acquiring (kept.frame into deliver) leave
    · cases Library.ok_inj leave; exact kept.frame into deliver

/-- **A poll that sends** comes to its egress loop. -/
theorem loop_begun {isIp udpEmpty received : Bool} {now : fictionet_core.Time} {start : p.State}
    (begun : LoopBegun p before timestamp isIp udpEmpty received now start) : Held start.ifaceState.stack start.sockets := by
  cases begun with
  | poll entry =>
    obtain ⟨_, _, _, _, _, _, advance, routes, first, receive, _⟩ := poll_before_egress_steps entry
    have held := kept.entry (entered advance routes) first
    cases receive with
    | regular asks firstPull _ frames _ pull =>
      refine kept.pull (kept.synced (kept.received (kept.pull held firstPull) (fun _ => ?_) frames)) pull
      rw [pull_phase_keeps_medium _ _ firstPull]
      exact Library.ok_inj (asks.symm.trans (stack_is_ip_medium_spec _).1)
    | acquiring firstPull _ prepare enter frames _ leave lastPull =>
      exact kept.pull (kept.synced (kept.acquiring (kept.received (acquiring := true)
        (kept.acquiring (kept.again.prepare (kept.pull held firstPull) prepare) enter) nofun frames) leave)) lastPull
  | egress run =>
    have clocked := entered run.advance run.routes
    cases run.entered with
    | matched same pull => exact kept.pull (kept.entry clocked (.matched same)) pull
    | regular other boot sync pull => exact kept.pull (kept.entry clocked (.regular other boot sync)) pull
    | acquiring other boot test sync refresh pull prepare =>
      exact kept.again.prepare (kept.pull (kept.entry clocked (.acquiring other boot (prepared_of_parts test sync refresh)))
        pull) prepare

#print axioms loop_begun
#print axioms poll_ingress_single
#print axioms tell_ip_addrs

end IntakeKept

private theorem isIpMediumBool_inj {a b : fictionet_layer_link.Medium} (same : isIpMediumBool a = isIpMediumBool b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases same

/-- **A phase of the loop** keeps the fact, and `Rest` holds where a turn of the transports starts. -/
theorem PhaseKept.loop {p : PublicProfile} {Rest : stackOn! p.link p.ip → Prop} {Held : p.State → Prop}
    {medium : fictionet_layer_link.Medium} (kept : PhaseKept p medium Rest Held) {isIp udpEmpty tcpIdle : Bool}
    {now : fictionet_core.Time} (kind : isIp = isIpMediumBool medium) :
    LoopKept p isIp udpEmpty tcpIdle now Held (fun s => Held s ∧ Rest s.ifaceState.stack) := by
  have lower {s : p.Iface} {dev dev' : p.D} {set : p.Sockets} {stack : stackOn! p.link p.ip} {went : iface.Went}
      (here : PublicLowerState p isIp ⟨s, dev, set⟩) (held : Held ⟨s, dev, set⟩)
      (step : iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver s.stack now dev = ok (went, stack, dev')) :
      Held ⟨{ s with stack }, dev', set⟩ :=
    have ⟨⟨_, at_, _, same⟩, _⟩ := here
    kept.lower (isIpMediumBool_inj (same.symm.trans kind)) at_.lower held step
  have laws := public_poll_step_laws p
  exact {
    lower := lower
    drained := fun {s _ _ _ _} here held drain =>
      ⟨LowerDrain.keeps laws (Between := Held) lower drain here held,
        drained_rests kept.rest laws (s := s.ifaceState) drain rfl here⟩
    pull := kept.pulled
    pullTurn := fun {s _} held run => ⟨kept.pulled (s := s) held.1 run, held.2⟩
    quiet := fun held reads => egress_round_reads_sockets reads ▸ kept.withTcp held.1 rfl
    turn := fun here held reads turn =>
      have got := kept.turn here held.2 (egress_round_reads_sockets reads ▸ kept.withTcp held.1 rfl) turn
      ⟨got.1, fun sent => ⟨got.1, got.2 sent⟩⟩
    inside := kept.inside }

namespace PollKept

variable {p : PublicProfile} {Rest : stackOn! p.link p.ip → Prop} {Entered Synced Held : stackOn! p.link p.ip → p.Sockets → Prop}
  {medium : fictionet_layer_link.Medium} (kept : PollKept p medium Rest Entered Synced Held)

include kept

/-- **The egress loop** keeps the fact. -/
theorem carries {isIp : Bool} {now : fictionet_core.Time} (kind : isIp = isIpMediumBool medium) :
    LoopCarries p isIp now (fun _ s => Held s.ifaceState.stack s.sockets)
      (fun _ s => Held s.ifaceState.stack s.sockets ∧ Rest s.ifaceState.stack) where
  again := fun _ held pull => kept.pull (kept.synced held) pull
  ended := fun here held run =>
    have laws := public_poll_step_laws p
    (EgressEnd.settle_keeps (Holds := fun s => PublicLoopState p isIp s ∧ Held s.ifaceState.stack s.sockets) {
      lookups := fun turned held => ⟨held.1.step (laws.lookups turned), kept.lookups turned held.2⟩
      textWaits := fun waits held => ⟨held.1.step (laws.textWaits waits), kept.textWaits held.2 waits⟩
      runTimers := fun {s host} timers held => ⟨held.1.step (laws.runTimers timers),
        kept.table (ss := { s.sockets with tcp := { s.sockets.tcp with host } }) (kept.runTimers held.1 held.2 timers) rfl⟩ }
      run ⟨here, held⟩).2
  phase := fun _ _ => kept.toPhaseKept.loop kind

private theorem looped {isIp udpEmpty before changed swept : Bool} {now : fictionet_core.Time} {start mid : p.State}
    {after : p.Sockets} (held : Held start.ifaceState.stack start.sockets) (here : PublicLoopState p isIp start)
    (kind : isIp = isIpMediumBool medium) (run : EgressLoopRun p.driver now p.tcp p.udp isIp udpEmpty start mid before changed)
    (finish : sockets.upper.SocketSet.end_egress_poll p.tcp p.udp mid.sockets mid.ifaceState.stack.last_now =
      ok (swept, after)) {n : Usize} (table : UdpSocketOccupiedTable p.udp after.udp n) : Held mid.ifaceState.stack after := by
  have ⟨_, answered, _⟩ := egress_loop_answered run
  have held := (answered.keeps (public_poll_step_laws p) here (kept.carries kind) fun _ _ => held).2
  obtain ⟨_, held, sweep⟩ := StackEffect.socketSet_end_egress_poll_keeps finish held (kept.reported held)
  exact kept.finish held table sweep

variable {before after : p.State} {m : PublicModel p} {timestamp : fictionet_core.Time}
  (entered : ∀ {eff timed cfg}, iface.InterfaceOf.advance_time p.link.mem p.ip.mem before.ifaceState timestamp = ok (eff, timed) →
    (if timed.changed then iface.InterfaceOf.routes_due p.link.mem p.ip.mem timed else ok timed) = ok cfg →
    Entered cfg.stack (clockedSockets before.sockets timed.stack.last_now timed.clockMicros))
  {n : Usize} (table : UdpSocketOccupiedTable p.udp after.sockets.udp n)

include entered table

/-- **`poll`.** -/
theorem poll (is : m.base.medium = medium) (reached : PublicReached p before m) {answer : iface.PollResult}
    (ran : iface.InterfaceOf.poll p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple)) : Held after.ifaceState.stack after.sockets := by
  obtain ⟨_, _, _, _, entry, loop, finish, _, same, _⟩ :=
    (public_poll_run_iff p.driver p.tcp p.udp before after timestamp answer).1 ran
  have begun := LoopBegun.poll entry
  have ⟨kind, here⟩ := begun.public_ reached
  rw [← same]
  exact kept.looped (kept.loop_begun entered begun) here (is ▸ kind) loop finish table

/-- **`poll_egress`.** -/
theorem poll_egress (is : m.base.medium = medium) (reached : PublicReached p before m) {answer : iface.PollResult}
    (ran : iface.egress.InterfaceOf.poll_egress p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) : Held after.ifaceState.stack after.sockets := by
  obtain ⟨_, _, _, _, _, _, _, _, _, run⟩ := (standalone_egress_run_iff p.driver p.tcp p.udp).mp ran
  have begun := LoopBegun.egress run
  have ⟨kind, here⟩ := begun.public_ reached
  rw [run.final]
  exact (kept.looped (kept.loop_begun entered begun) here (is ▸ kind) run.loop run.sweep (run.final ▸ table) :)

#print axioms poll
#print axioms poll_egress

end PollKept

end StackGlue.Poll
