import StackProofs.Top.Accept.Clocked
import StackProofs.Top.Accept.CountsFrom
import StackProofs.Top.Accept.TcpClockKept
import StackProofs.Top.Glue.LoopBegun
import StackProofs.Top.Glue.PollAsksPoll
import StackProofs.Top.Glue.PollEndWakeSweep
import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollPublicPollJoinLaws
import StackProofs.Top.Glue.PollPublicPollJoinCalls
import StackProofs.Top.Glue.PollPublicReachedSettingsPolls
import StackProofs.Top.Glue.PollPublicTcpClock
import StackProofs.Top.Glue.PollSetIpAddrsClock
import StackProofs.Top.Glue.PollToldIdle
import TcpLayer.Top.Wake.Far

/-! # The deadline TCP saved, between two public calls

`TcpDueKept`: at the time of the TCP table, which the clock of the stack has reached, the saved deadline
`due_at` is over or TCP has nothing to do before it. A new network has it (`TcpDueKept.start`), and every public
call keeps it (`TcpDueKept.step`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

open TcpLayerTopJoin (SettleSized settleWith)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {m n : PublicModel p} {timestamp : fictionet_core.Time}

/-- The deadline TCP saved is worth something at the time of its table. That time and TCP's own clock are not past the
stack's. -/
structure TcpDueKept (state : p.State) : Prop where
  covers : TcpDueCovers p state.sockets.tcp state.sockets.tcp.now
  behind : state.sockets.tcp.now.val ≤ state.ifaceState.stack.last_now.val
  clock : state.sockets.tcp.host.clock.val ≤ state.ifaceState.stack.last_now.val

private theorem covers_later {table : p.TcpTable} {clock next : U64} (covers : TcpDueCovers p table clock)
    (upTo : clock.val ≤ next.val) : TcpDueCovers p table next := covers.imp_left upTo.trans'

/-- A new network has nothing to do for TCP, at any time. -/
theorem TcpDueKept.start (start : PublicNetStart p after) (reached : PublicReached p after m) : TcpDueKept after := by
  have made := socket_set_new_fields start.socketsNew
  obtain ⟨idle, clock⟩ := new_tcp_idle start reached
  refine ⟨.inr ?_, by rw [made.tcpNow]; exact Nat.zero_le _, by rw [clock]; exact Nat.zero_le _⟩
  rw [made.tcpDueAt, ← TcpLayerTop.far_eq]
  exact idle

/-- An end of a poll that keeps the deadline of the table, and a host idle until it, keeps the cover. -/
private theorem covers_kept {ss next : p.Sockets} {clock : U64}
    (kept : ∀ {I : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O → Prop},
      (∀ {a next up time}, I a → TcpTop.pull p.tcp.fictionet_layer_tcpmemoryMemoryInst a time = ok (up, next) → I next) →
      (∀ {a next at_ did memoryOf sizes}, I a → SettleSized p.tcp.fictionet_layer_tcpmemoryMemoryInst memoryOf sizes →
        settleWith p.tcp.fictionet_layer_tcpmemoryMemoryInst memoryOf a at_ sizes = ok (did, next) → I next) →
      I ss.tcp.host → I next.tcp.host ∧ next.tcp.due_at = ss.tcp.due_at)
    (covers : TcpDueCovers p ss.tcp clock) : TcpDueCovers p next.tcp clock := by
  unfold TcpDueCovers at *
  rw [(kept (I := fun _ => True) (fun _ _ => trivial) (fun _ _ _ => trivial) trivial).2]
  exact covers.imp_right fun idle => (kept (I := (TcpTop.IdleUntil _ · ss.tcp.due_at))
    (fun idle pull => idle.pull p.storage.tcpLayer pull) (fun idle _ settle => idle.settle p.storage.tcpLayer settle) idle).1

private theorem finish_covers {ss next : p.Sockets} {swept : Bool} {now clock : U64}
    (run : sockets.upper.SocketSet.finish_poll p.tcp p.udp ss now = ok (swept, next))
    (covers : TcpDueCovers p ss.tcp clock) : TcpDueCovers p next.tcp clock :=
  let ⟨_, waits, sweep⟩ := StackEffect.socketSet_finish_poll_iff.mp run
  covers_kept (fun pull settle held => let ⟨held, due, _⟩ := finish_egress_poll_keeps p.storage.tcpMemory pull settle sweep held; ⟨held, due⟩)
    (covers.imp_right fun idle => idle.held_text_waits p.storage.tcpLayer waits)

/-- The loop of a sending poll and its sweep. -/
private theorem loop_covers {start mid : p.State} {next : p.Sockets} {now : fictionet_core.Time}
    {isIp udpEmpty received changed swept : Bool}
    (loop : EgressLoopRun p.driver now p.tcp p.udp isIp udpEmpty start mid received changed)
    (sweep : sockets.upper.SocketSet.end_egress_poll p.tcp p.udp mid.sockets mid.ifaceState.stack.last_now = ok (swept, next))
    (here : PublicLoopState p isIp start) (begins : TcpBegins p start) :
    TcpDueCovers p next.tcp mid.ifaceState.stack.last_now :=
  let ⟨_, answered, _⟩ := egress_loop_answered loop
  covers_kept (fun pull settle held =>
      let ⟨held, due, _⟩ := end_egress_poll_keeps p.storage.tcpMemory (fun _ => pull) settle sweep held; ⟨held, due⟩)
    (egress_loop_tcp_covers (public_poll_step_laws p) answered here begins)

/-- No call takes the clock of the stack back: it goes with that of the interface. -/
theorem last_now_later (reached : PublicReached p before m) (there : PublicReached p after n)
    (call : PublicCall p before after) :
    before.ifaceState.stack.last_now.val ≤ after.ifaceState.stack.last_now.val := by
  have later : before.ifaceState.now.micros.val ≤ after.ifaceState.now.micros.val := by
    rw [StackAcceptJoin.now_after reached call]
    split <;> first | exact le_max_left _ _ | exact le_rfl
  rw [StackAcceptJoin.last_now_eq_msOf reached.lower.timeRead,
    StackAcceptJoin.last_now_eq_msOf there.lower.timeRead]
  unfold msOf
  omega

/-- After a poll the table has the time of the stack. -/
private theorem TcpDueKept.of_poll (clock : after.sockets.tcp.now = after.ifaceState.stack.last_now)
    (within : after.sockets.tcp.host.clock.val ≤ after.ifaceState.stack.last_now.val)
    (covers : TcpDueCovers p after.sockets.tcp after.ifaceState.stack.last_now) : TcpDueKept after :=
  ⟨by rw [clock]; exact covers, clock ▸ le_rfl, within⟩

/-- **The deadline holds where a poll starts its egress loop**, at a clock that did not go back. -/
theorem TcpDueKept.at_begun (kept : TcpDueKept before) {isIp udpEmpty received : Bool} {now : fictionet_core.Time} {start : p.State}
    (begun : LoopBegun p before timestamp isIp udpEmpty received now start) (reached : PublicReached p before m)
    (later : before.ifaceState.stack.last_now.val ≤ start.ifaceState.stack.last_now.val) :
    TcpBegins p start := by
  refine ⟨covers_later (clock := before.sockets.tcp.now) ?_ (kept.behind.trans later), begun.tcp_clock reached kept.clock later⟩
  cases begun with
  | poll entry => exact (tcp_due_covers_frame _).before_egress entry kept.covers
  | egress run =>
    exact (tcp_due_covers_frame _).egress_entry run.entered
      ((tcp_due_covers_frame _).clocked _ _ kept.covers)

/-- `poll` starts its loop at a public state, and the deadline holds there. -/
theorem TcpDueKept.at_loop (kept : TcpDueKept before) (reached : PublicReached p before m)
    (there : PublicReached p after n) {answer : iface.PollResult}
    (ran : iface.InterfaceOf.poll p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple))
    {input : PollEgressInput p.link p.ip p.D p.TM p.UM p.TE p.UE p.B p.G p.C p.O p.U p.P p.Rows p.Addr} {mid : p.State}
    {changed : Bool} (entry : pollBeforeEgress p.driver p.tcp p.udp before timestamp = ok input)
    (loop : EgressLoopRun p.driver input.now p.tcp p.udp input.isIp input.udpEmpty input.state mid input.received
      changed) (same : mid.withSockets after.sockets = after) :
    PublicLoopState p input.isIp input.state ∧ TcpBegins p input.state := by
  have later := last_now_later reached there (.poll _ _ _ ran)
  have begun := LoopBegun.poll entry
  have ⟨_, here⟩ := begun.public_ reached
  have ⟨⟨_, start, _⟩, _⟩ := here
  rw [← same] at later
  exact ⟨here, kept.at_begun begun reached (later.trans_eq (congrArg _ (egress_loop_keeps_ready loop start.lower.ready).last_now))⟩

/-- `poll_egress` starts its loop at a public state, and the deadline holds there. -/
theorem TcpDueKept.at_egress_loop (kept : TcpDueKept before) (reached : PublicReached p before m)
    (there : PublicReached p after n) {answer : iface.PollResult} {eff : fictionet_core.Time} {timed cfg : p.Iface}
    {synced : p.Sockets} {isIp changed swept : Bool} {entry mid : p.State}
    (run : StandaloneEgressRun p.driver p.tcp p.udp timestamp before eff timed cfg synced isIp entry mid changed swept
      answer after) :
    PublicLoopState p isIp entry ∧ TcpBegins p entry := by
  have later := last_now_later reached there
    (.pollEgress _ _ _ ((standalone_egress_run_iff p.driver p.tcp p.udp).mpr ⟨_, _, _, _, _, _, _, _, _, run⟩))
  have begun := LoopBegun.egress run
  have ⟨_, here⟩ := begun.public_ reached
  have ⟨⟨_, start, _⟩, _⟩ := here
  rw [run.final] at later
  exact ⟨here, kept.at_begun begun reached (later.trans_eq (congrArg _ (egress_loop_keeps_ready run.loop start.lower.ready).last_now))⟩

/-- **`poll`.** -/
theorem TcpDueKept.poll (kept : TcpDueKept before) (reached : PublicReached p before m)
    (there : PublicReached p after n) {answer : iface.PollResult}
    (ran : iface.InterfaceOf.poll p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple))
    (within : after.sockets.tcp.host.clock.val ≤ after.ifaceState.stack.last_now.val) : TcpDueKept after := by
  obtain ⟨_, _, _, _, _, _, _, _, _, entry, loop, _, sweep, _, same, _⟩ := poll_answered ran 0#usize
  obtain ⟨here, begins⟩ := kept.at_loop reached there ran entry loop same
  refine .of_poll (reached.poll_sets_tcp_clock ran) within ?_
  have covers := loop_covers loop sweep here begins
  rwa [← congrArg (·.ifaceState) same]

/-- **`poll_egress`.** -/
theorem TcpDueKept.poll_egress (kept : TcpDueKept before) (reached : PublicReached p before m)
    (there : PublicReached p after n) {answer : iface.PollResult}
    (ran : iface.egress.InterfaceOf.poll_egress p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple))
    (within : after.sockets.tcp.host.clock.val ≤ after.ifaceState.stack.last_now.val) : TcpDueKept after := by
  obtain ⟨_, _, _, _, _, _, _, _, _, run⟩ := (standalone_egress_run_iff p.driver p.tcp p.udp).mp ran
  obtain ⟨here, begins⟩ := kept.at_egress_loop reached there run
  refine .of_poll (reached.poll_egress_sets_tcp_clock ran) within ?_
  have covers := loop_covers run.loop run.sweep here begins
  rwa [congrArg (·.ifaceState) run.final]

/-- **`poll_ingress_single`.** -/
theorem TcpDueKept.poll_ingress_single (kept : TcpDueKept before) (reached : PublicReached p before m)
    (there : PublicReached p after n) {answer : iface.PollIngressSingleResult}
    (ran : iface.ingress.InterfaceOf.poll_ingress_single p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple))
    (within : after.sockets.tcp.host.clock.val ≤ after.ifaceState.stack.last_now.val) : TcpDueKept after := by
  have later := last_now_later reached there (.pollIngressSingle _ _ _ ran)
  exact .of_poll (reached.poll_ingress_single_sets_tcp_clock ran) within (covers_later
    ((tcp_due_covers_frame _).poll_ingress_single finish_covers ran kept.covers) (kept.behind.trans later))

/-- **What the sockets hear of new addresses**, at a clock that did not go back. -/
theorem TcpDueKept.tell_ip_addrs (kept : TcpDueKept before) (reached : PublicReached p before m) {next : p.Iface}
    {nextSockets : p.Sockets} (later : before.ifaceState.stack.last_now.val ≤ next.stack.last_now.val)
    (ran : iface.InterfaceOf.tell_ip_addrs p.link.mem p.ip.mem p.tcp p.udp before.ifaceState before.sockets =
      ok (next, nextSockets)) (within : nextSockets.tcp.host.clock.val ≤ next.stack.last_now.val) : TcpDueKept ((before.withIface next).withSockets nextSockets) := by
  refine .of_poll (reached.tell_ip_addrs_sets_tcp_clock ran) within (covers_later ?_ (kept.behind.trans later))
  obtain ⟨_, _, told, pull⟩ := tell_ip_addrs_ran ran
  exact (tcp_due_covers_frame _).pull_phase pull ((tcp_due_covers_frame _).sync_sockets told
    ((tcp_due_covers_frame _).clocked _ _ kept.covers))

/-- A call that leaves the clock of TCP marks the table due, or leaves TCP as idle as it was. -/
private theorem TcpDueKept.unclocked (kept : TcpDueKept before) (reached : PublicReached p before m)
    (there : PublicReached p after n) (call : PublicCall p before after) (other : setsTcpClock (shownBy call) = false)
    (within : after.sockets.tcp.host.clock.val ≤ after.ifaceState.stack.last_now.val) : TcpDueKept after := by
  have table := StackAcceptJoin.tcpTable_kept call other
  refine ⟨?_, by rw [table.clock]; exact kept.behind.trans (last_now_later reached there call), within⟩
  rw [table.clock]
  rcases table.2 with due | ⟨due, idle⟩
  · exact .inl (by rw [due]; exact Nat.zero_le _)
  · have covers := kept.covers
    unfold TcpDueCovers at *
    rw [due]
    exact covers.imp_right (idle p.storage.tcpLayer p.storage.tcpMemory _)

/-- **Every public call** keeps the deadline, where it leaves TCP's clock no later than the stack's. -/
theorem TcpDueKept.step (kept : TcpDueKept before) (reached : PublicReached p before m)
    (there : PublicReached p after n) (call : PublicCall p before after)
    (within : after.sockets.tcp.host.clock.val ≤ after.ifaceState.stack.last_now.val) : TcpDueKept after := by
  have later := last_now_later reached there call
  cases other : setsTcpClock (shownBy call) with
  | false => exact kept.unclocked reached there call other within
  | true =>
    cases call with
    | poll _ _ _ ran => exact kept.poll reached there ran within
    | pollEgress _ _ _ ran => exact kept.poll_egress reached there ran within
    | pollIngressSingle _ _ _ ran => exact kept.poll_ingress_single reached there ran within
    | setIpAddrs _ answer _ _ ran =>
      obtain rfl : answer = true := other
      obtain ⟨given, gives, tells⟩ := StackEffect.set_ip_addrs_taken ran
      obtain ⟨_, taken⟩ := reached.given gives
      have clock := congrArg (·.val) (reached.give_ip_addrs_clock gives)
      have kept : TcpDueKept (before.withIface given) := ⟨kept.covers, kept.behind.trans_eq clock.symm, kept.clock.trans_eq clock.symm⟩
      exact kept.tell_ip_addrs taken (clock.trans_le later) tells within
    | _ => cases other

end StackAccept
