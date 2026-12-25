import StackProofs.Top.Accept.Clocked
import StackProofs.Top.Accept.CountsFrom
import StackProofs.Top.Accept.TcpClockKept
import StackProofs.Top.Glue.PollAsksPoll
import StackProofs.Top.Glue.PollEndWakeSweep
import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollPublicPollJoinLaws
import StackProofs.Top.Glue.PollPublicPollJoinCalls
import StackProofs.Top.Glue.PollPublicReachedSettingsPolls
import StackProofs.Top.Glue.PollPublicTcpClock
import TcpLayer.Top.Wake.Far

/-! # The deadline TCP saved, between two public calls

`TcpDueKept`: at the time of the TCP table, which the clock of the stack has reached, the saved deadline
`due_at` is over or TCP has nothing to do before it. A new network has it (`TcpDueKept.start`), and every public
call keeps it (`TcpDueKept.step`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {m n : PublicModel p} {timestamp : time.Instant}

/-- The deadline TCP saved is worth something at the time of its table, which is not past the stack's. -/
structure TcpDueKept (state : p.State) : Prop where
  covers : TcpDueCovers p state.sockets.tcp state.sockets.tcp.now
  behind : state.sockets.tcp.now.val ≤ state.ifaceState.stack.last_now.val

private theorem covers_later {table : p.TcpTable} {clock next : U64} (covers : TcpDueCovers p table clock)
    (upTo : clock.val ≤ next.val) : TcpDueCovers p table next := covers.imp_left upTo.trans'

/-- A new network has nothing to do for TCP, at any time. -/
theorem TcpDueKept.start (start : PublicNetStart p after) (reached : PublicReached p after m) : TcpDueKept after := by
  have made := socket_set_new_fields start.socketsNew
  have synced : after.sockets.tcp.host = start.tcpHost := made.tcpHostEq
  obtain ⟨_, _, _, _, owed, mask, _, count, counted, rows⟩ :=
    tcp_new_initial_fields (tcp := p.tcp) p.storage.tcpLayer.rows start.tcpNew start.installed rfl
  refine ⟨.inr ?_, by rw [made.tcpNow]; exact Nat.zero_le _⟩
  have idle := TcpTop.TcpRel.idle_until (wake := after.sockets.tcp.due_at) reached.tcp.1
    (by rw [synced]; exact owed) (by rw [synced]; exact mask) fun i row ⟨n, some_, inside, read⟩ => by
      rw [synced] at some_ read
      obtain rfl := Library.ok_inj (counted.symm.trans some_)
      obtain ⟨owes, far⟩ := rows i row inside read
      exact ⟨owes, by rw [far, TcpLayerTop.far_eq, made.tcpDueAt]⟩
  exact idle.frame (rows := fun _ row slot => .inr ⟨row, slot, rfl, rfl, rfl⟩)

/-- What a poll writes to the table outside its loop keeps the deadline: it marks the table due, or gives the
host no work. -/
private theorem tcp_due_covers_frame (clock : U64) : TcpPhaseFrame p.tcp fun table => TcpDueCovers p table clock where
  same covers _ host due := by unfold TcpDueCovers at *; rw [host, due]; exact covers
  marked _ _ due := .inl (by rw [due]; exact Nat.zero_le _)
  learned covers run := by
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact covers.imp_right fun idle => idle.frame (rows := fun _ row slot => .inr ⟨row, slot, rfl, rfl, rfl⟩)
  failed covers run := covers.imp_right fun idle => idle.failed_v6 p.storage.tcpLayer run
  reports {a _ _ _} run covers := by
    have taken := StackEffect.tcpSockets_pull_reports_taken run
    have due := (StackEffect.reports_taken_keep (I := fun _ => True) (fun _ _ => trivial) taken trivial).2.1
    unfold TcpDueCovers at *
    rw [due]
    exact covers.imp_right fun idle => (StackEffect.reports_taken_keep (I := (TcpTop.IdleUntil _ · a.due_at))
      (fun idle pull => idle.pull p.storage.tcpLayer pull) taken idle).1

private theorem sweep_covers {ss next : p.Sockets} {swept : Bool} {clock : U64}
    (run : sockets.upper.SocketSet.finish_egress_poll p.tcp p.udp ss = ok (swept, next))
    (covers : TcpDueCovers p ss.tcp clock) : TcpDueCovers p next.tcp clock := by
  have due := (finish_egress_poll_keeps (I := fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial) run trivial).2.1
  unfold TcpDueCovers at *
  rw [due]
  exact covers.imp_right fun idle => (finish_egress_poll_keeps (I := (TcpTop.IdleUntil _ · ss.tcp.due_at))
    (fun idle pull => idle.pull p.storage.tcpLayer pull) (fun idle settle => idle.settle p.storage.tcpLayer settle)
    run idle).1

/-- The loop of a sending poll and its sweep. -/
private theorem loop_covers {start mid : p.State} {next : p.Sockets} {now : time.Instant}
    {isIp udpEmpty received changed swept : Bool}
    (loop : EgressLoopRun p.driver now p.tcp p.udp isIp udpEmpty start mid received changed)
    (sweep : sockets.upper.SocketSet.finish_egress_poll p.tcp p.udp mid.sockets = ok (swept, next))
    (here : PublicLoopState p isIp start)
    (covers : TcpDueCovers p start.sockets.tcp start.ifaceState.stack.last_now) :
    TcpDueCovers p next.tcp mid.ifaceState.stack.last_now :=
  let ⟨_, answered, _⟩ := egress_loop_answered loop
  sweep_covers sweep (egress_loop_tcp_covers (public_poll_step_laws p) answered here covers)

/-- No call takes the clock of the stack back: it goes with that of the interface. -/
private theorem last_now_later (reached : PublicReached p before m) (there : PublicReached p after n)
    (call : PublicCall p before after) :
    before.ifaceState.stack.last_now.val ≤ after.ifaceState.stack.last_now.val := by
  have later : before.ifaceState.now.micros.val ≤ after.ifaceState.now.micros.val := by
    rw [StackAcceptJoin.now_after reached call]
    split <;> first | exact le_max_left _ _ | exact le_rfl
  rw [StackAcceptJoin.last_now_eq_msOf reached.lower.maxTime reached.lower.timeRead,
    StackAcceptJoin.last_now_eq_msOf there.lower.maxTime there.lower.timeRead]
  unfold msOf
  omega

/-- After a poll the table has the time of the stack. -/
private theorem TcpDueKept.of_poll (clock : after.sockets.tcp.now = after.ifaceState.stack.last_now)
    (covers : TcpDueCovers p after.sockets.tcp after.ifaceState.stack.last_now) : TcpDueKept after :=
  ⟨by rw [clock]; exact covers, clock ▸ le_rfl⟩

/-- `poll` starts its loop at a public state, and the deadline holds there. -/
theorem TcpDueKept.at_loop (kept : TcpDueKept before) (reached : PublicReached p before m)
    (there : PublicReached p after n) {answer : iface.PollResult}
    (ran : iface.InterfaceOf.poll p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple))
    {input : PollEgressInput p.R p.MB p.D p.TM p.UM p.TE p.UE p.B p.G p.C p.O p.U p.P p.Rows p.Addr} {mid : p.State}
    {changed : Bool} (entry : pollBeforeEgress p.driver p.tcp p.udp before timestamp = ok input)
    (loop : EgressLoopRun p.driver input.now p.tcp p.udp input.isIp input.udpEmpty input.state mid input.received
      changed) (same : mid.withSockets after.sockets = after) :
    PublicLoopState p input.isIp input.state ∧
      TcpDueCovers p input.state.sockets.tcp input.state.ifaceState.stack.last_now := by
  have later := last_now_later reached there (.poll _ _ _ ran)
  obtain ⟨_, _, _, _, saw, synced, _⟩ := public_poll_before_egress_ran (public_poll_step_laws p) entry reached
  obtain ⟨medium, isIp, _⟩ := pollBeforeEgress_medium_and_isIp entry
  rw [← same] at later
  rw [← (egress_loop_keeps_ready loop saw.there.lower.ready).2.2]
  exact ⟨⟨_, saw.there, synced, by rw [isIp, ← medium, saw.there.lower.medium]⟩,
    covers_later ((tcp_due_covers_frame _).before_egress entry kept.covers) (kept.behind.trans later)⟩

/-- `poll_egress` starts its loop at a public state, and the deadline holds there. -/
theorem TcpDueKept.at_egress_loop (kept : TcpDueKept before) (reached : PublicReached p before m)
    (there : PublicReached p after n) {answer : iface.PollResult} {eff : time.Instant} {timed cfg : p.Iface}
    {synced : p.Sockets} {isIp changed swept : Bool} {entry mid : p.State}
    (run : StandaloneEgressRun p.driver p.tcp p.udp timestamp before eff timed cfg synced isIp entry mid changed swept
      answer after) :
    PublicLoopState p isIp entry ∧ TcpDueCovers p entry.sockets.tcp entry.ifaceState.stack.last_now := by
  have later := last_now_later reached there
    (.pollEgress _ _ _ ((standalone_egress_run_iff p.driver p.tcp p.udp).mpr ⟨_, _, _, _, _, _, _, _, _, run⟩))
  obtain ⟨_, _, _, _, saw, settled, _⟩ := public_standalone_egress_entered (public_poll_step_laws p) reached run
  rw [run.final] at later
  rw [← (egress_loop_keeps_ready run.loop saw.there.lower.ready).2.2]
  exact ⟨⟨_, saw.there, settled, by rw [public_is_ip_medium run.medium, saw.there.lower.medium]⟩,
    covers_later ((tcp_due_covers_frame _).egress_entry run.entered
      ((tcp_due_covers_frame _).same kept.covers ⟨rfl, rfl, rfl⟩ rfl rfl)) (kept.behind.trans later)⟩

/-- **`poll`.** -/
theorem TcpDueKept.poll (kept : TcpDueKept before) (reached : PublicReached p before m)
    (there : PublicReached p after n) {answer : iface.PollResult}
    (ran : iface.InterfaceOf.poll p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple)) : TcpDueKept after := by
  obtain ⟨_, _, _, _, _, _, _, _, _, entry, loop, _, sweep, same, _⟩ := poll_answered ran 0#usize
  obtain ⟨here, covers⟩ := kept.at_loop reached there ran entry loop same
  refine .of_poll (reached.poll_sets_tcp_clock ran) ?_
  have covers := loop_covers loop sweep here covers
  rwa [← congrArg (·.ifaceState) same]

/-- **`poll_egress`.** -/
theorem TcpDueKept.poll_egress (kept : TcpDueKept before) (reached : PublicReached p before m)
    (there : PublicReached p after n) {answer : iface.PollResult}
    (ran : iface.egress.InterfaceOf.poll_egress p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) : TcpDueKept after := by
  obtain ⟨_, _, _, _, _, _, _, _, _, run⟩ := (standalone_egress_run_iff p.driver p.tcp p.udp).mp ran
  obtain ⟨here, covers⟩ := kept.at_egress_loop reached there run
  refine .of_poll (reached.poll_egress_sets_tcp_clock ran) ?_
  have covers := loop_covers run.loop run.sweep here covers
  rwa [congrArg (·.ifaceState) run.final]

/-- **`poll_ingress_single`.** -/
theorem TcpDueKept.poll_ingress_single (kept : TcpDueKept before) (reached : PublicReached p before m)
    (there : PublicReached p after n) {answer : iface.PollIngressSingleResult}
    (ran : iface.ingress.InterfaceOf.poll_ingress_single p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) : TcpDueKept after := by
  have later := last_now_later reached there (.pollIngressSingle _ _ _ ran)
  exact .of_poll (reached.poll_ingress_single_sets_tcp_clock ran) (covers_later
    ((tcp_due_covers_frame _).poll_ingress_single sweep_covers ran kept.covers) (kept.behind.trans later))

/-- **`poll_maintenance`.** -/
theorem TcpDueKept.poll_maintenance (kept : TcpDueKept before) (reached : PublicReached p before m) {next : p.Iface}
    {nextSockets : p.Sockets} (there : PublicReached p ((before.withIface next).withSockets nextSockets) n)
    (ran : iface.InterfaceOf.poll_maintenance p.tcp p.udp before.ifaceState timestamp before.sockets =
      ok (next, nextSockets)) : TcpDueKept ((before.withIface next).withSockets nextSockets) := by
  have later := last_now_later reached there (.pollMaintenance _ _ _ ran)
  refine .of_poll (reached.poll_maintenance_sets_tcp_clock ran) (covers_later ?_ (kept.behind.trans later))
  obtain ⟨_, _, _, _, _, -, -, told, pull⟩ := poll_maintenance_ran ran
  exact (tcp_due_covers_frame _).pull_phase pull ((tcp_due_covers_frame _).sync_sockets told
    ((tcp_due_covers_frame _).same kept.covers ⟨rfl, rfl, rfl⟩ rfl rfl))

/-- A call that does not poll marks the table due, or leaves TCP as idle as it was. -/
private theorem TcpDueKept.no_poll (kept : TcpDueKept before) (reached : PublicReached p before m)
    (there : PublicReached p after n) (call : PublicCall p before after) (other : polls (shownBy call) = false) :
    TcpDueKept after := by
  have table := StackAcceptJoin.tcpTable_kept call other
  refine ⟨?_, by rw [table.clock]; exact kept.behind.trans (last_now_later reached there call)⟩
  rw [table.clock]
  rcases table.2 with due | ⟨due, idle⟩
  · exact .inl (by rw [due]; exact Nat.zero_le _)
  · have covers := kept.covers
    unfold TcpDueCovers at *
    rw [due]
    exact covers.imp_right (idle p.storage.tcpLayer _)

/-- **Every public call** keeps the deadline. -/
theorem TcpDueKept.step (kept : TcpDueKept before) (reached : PublicReached p before m)
    (there : PublicReached p after n) (call : PublicCall p before after) : TcpDueKept after := by
  cases other : polls (shownBy call) with
  | false => exact kept.no_poll reached there call other
  | true =>
    cases call with
    | poll _ _ _ ran => exact kept.poll reached there ran
    | pollEgress _ _ _ ran => exact kept.poll_egress reached there ran
    | pollIngressSingle _ _ _ ran => exact kept.poll_ingress_single reached there ran
    | pollMaintenance _ _ _ ran => exact kept.poll_maintenance reached there ran
    | _ => cases other

end StackAccept
