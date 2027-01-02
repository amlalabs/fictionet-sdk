import StackProofs.Top.Glue.AfterQuiet
import StackProofs.Top.Glue.OwedKept
import StackProofs.Top.Glue.PathsWaitKept
import StackProofs.Top.Glue.QuietTcpRows
import StackProofs.Top.Glue.TcpAnswered
import TcpLayer.Top.Calls.OfferedSince

/-! # What TCP owes after a quiet point

A poll goes on from the state `mid` where nothing more could go. From there TCP owes only what it owed at `mid`, and segments put
off at `mid` or since (`TcpTop.OwedFromPutOff`). The walk goes beside two others: the layers below stay as they are (`Settles`), and
what was put off waits (`PathsWait`). So whatever TCP offers was put off at `mid`, and the layers below put it off again. None of it
stays inside the host, and the host sends TCP nothing but errors. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {mid : p.State} {P : fictionet_proto_tcp.segment.Network → U8 → Prop}

local notation "Mem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

/-- At `mid` TCP has offered all that it owes, and the layers below put it off: the segments of `P`, and the resets. -/
structure AllPutOff (mid : p.State) (P : fictionet_proto_tcp.segment.Network → U8 → Prop) : Prop where
  offered : mid.sockets.tcp.host.owed_len.val ≤ (TcpEffect.chosenOwed mid.sockets.tcp.host).val
  segments : ∀ {network tos}, P network tos → PutOffBelow mid.ifaceState.stack none network
  resets : ∀ {owed}, TcpLayerNoHangs.PutOffReset Mem mid.sockets.tcp.host owed → PutOffBelow mid.ifaceState.stack (some owed)
      owed.ends.network

/-- What holds from `mid` on. -/
structure OwedSince (mid : p.State) (P : fictionet_proto_tcp.segment.Network → U8 → Prop) (a : stackOn! p.link p.ip)
    (ss : p.Sockets) :
    Prop where
  settled : Settles mid.ifaceState.stack a
  paths : WaitsInStep (PathsWait p) a ss
  owed : TcpTop.OwedFromPutOff Mem mid.ifaceState.stack.last_now.val P mid.sockets.tcp.host ss.tcp.host

namespace OwedSince

variable {a : stackOn! p.link p.ip} {ss : p.Sockets}

/-- What `host` owes since `mid`. -/
local notation "Owed" => TcpTop.OwedFromPutOff Mem mid.ifaceState.stack.last_now.val P mid.sockets.tcp.host

private theorem by_now (settled : Settles mid.ifaceState.stack a) :
    Machines.callTime a.last_now ≤ mid.ifaceState.stack.last_now.val :=
  (Nat.min_le_left _ _).trans_eq (congrArg UScalar.val settled.clock)

/-- **One step of TCP.** What it offers does not stay inside the host. A reset that goes, or is refused, stands behind all those
that were put off at `mid`. -/
private theorem tcp_step (start : AllPutOff mid P) {s after : p.State} {isIp : Bool} {now : fictionet_core.Time} {went : iface.Went}
    {finds : Prop} {t : Nat} {Q : Option fictionet_layer_tcp.Owed → fictionet_proto_tcp.segment.Network → U8 → Prop}
    (here : PublicTurnState p isIp s finds) (settled : Settles mid.ifaceState.stack s.ifaceState.stack)
    (put : SegmentsPutOff p t Q s.sockets) (owed : Owed s.sockets.tcp.host)
    (ran : iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple)) :
    Owed after.sockets.tcp.host := by
  have by_ := by_now settled
  have laws := p.storage.tcpLayer
  have offered {unit ready} (prepare : (tcpLayer Mem).prepare s.sockets.tcp.host s.ifaceState.stack.last_now = ok
      (some unit, ready)) :
      ∃ who network tos, TcpTop.AsksFor who network tos unit.requested ∧ StaysOut s.ifaceState.stack network ∧
        (¬ ReplyWaitsBelow s.ifaceState.stack unit.requested → ready.prepared = .Reset →
          mid.sockets.tcp.host.owed_len.val ≤ (TcpEffect.chosenOwed ready).val) := by
    obtain ⟨kept, idle⟩ := owed.of_prepare laws by_ prepare
    obtain ⟨⟨_, _, _, _, _, _, rel⟩, who, network, tos, offers, asks⟩ := here.tcp_offers prepare
      (TcpTop.PutOffOnly.prepare laws put prepare)
    obtain ⟨⟨_, there, turn⟩, -⟩ := id here
    refine ⟨who, network, tos, asks, ?_⟩
    obtain ⟨past, _, put⟩ | ⟨owed, is, rfl, put⟩ := kept.offered idle rel.toRel start.offered offers
    · exact ⟨((start.segments put).kept settled turn.ready.lowerAt here.routes_now ⟨_, _, there.lower.called⟩).out, fun _ => past⟩
    · have below := (start.resets put).kept settled turn.ready.lowerAt here.routes_now ⟨_, _, there.lower.called⟩
      obtain ⟨_, again, waits⟩ := below.waits owed rfl
      exact ⟨below.out, fun free => absurd ((asks.reset owed is).unique again ▸ waits) free⟩
  obtain ⟨⟨_, there, turn⟩, -⟩ := id here
  obtain answered | ⟨_, _, _, prepare, found, -⟩ := tcp_step_answers (fun ip => by
    have medium := turn.medium
    rw [← there.lower.medium, ip] at medium
    cases is : s.ifaceState.stack.link.medium with
    | Ip => rfl
    | Ethernet => rw [is] at medium; cases medium) ran
  · cases answered with
    | offered prepare => exact (owed.of_prepare laws by_ prepare).1
    | wrote prepare free emit =>
      obtain ⟨kept, idle⟩ := owed.of_prepare laws by_ prepare
      obtain ⟨_, _, _, _, _, past⟩ := offered prepare
      exact kept.of_emit laws idle (past free) by_ emit
    | refused prepare free unsent =>
      obtain ⟨kept, idle⟩ := owed.of_prepare laws by_ prepare
      obtain ⟨_, _, _, _, _, past⟩ := offered prepare
      exact kept.of_unsent laws idle (past free) by_ unsent
    | @putOff _ _ _ hop prepare named deferred =>
      obtain ⟨kept, idle⟩ := owed.of_prepare laws by_ prepare
      cases hop with
      | none => cases Library.ok_inj named; exact kept.of_deferred laws idle by_ deferred
      | some =>
        exact (kept.of_waiting_for_v6 laws named).of_deferred laws (idle.of_waiting_for_v6 laws named) by_ deferred
  · obtain ⟨_, _, _, asks, out, _⟩ := offered prepare
    exact (((stays_out_iff asks).mp out).no_header asks.protocol found).elim

/-- What each part of a phase does. -/
theorem phase (start : AllPutOff mid P) (medium : fictionet_layer_link.Medium) : PhaseKept p medium fun s =>
    OwedSince mid P s.ifaceState.stack s.sockets :=
  let below := Settles.phase (mid := mid.ifaceState.stack) medium
  let paths := ((PathsWait.kept p).polls medium).toPhaseKept
  { tcp := fun here held ran => ⟨below.tcp here held.settled ran, paths.tcp here held.paths ran, tcp_step start here
      held.settled (held.paths.waits _ le_rfl) held.owed ran⟩
    udp := fun here held ran => ⟨below.udp here held.settled ran, paths.udp here held.paths ran,
        udp_step_keeps_owed here (fun _ => trivial) ran (by_now held.settled) held.owed⟩
    withTcp := fun held same => ⟨held.settled, paths.withTcp held.paths same, by rw [same]; exact held.owed⟩
    lower := fun medium reached held ran => ⟨below.lower medium reached held.settled ran, paths.lower medium reached held.paths ran,
        held.owed⟩
    inside := fun here held settles => ⟨below.inside here held.settled settles, paths.inside here held.paths settles,
        inside_keeps_owed here settles (by_now held.settled) held.owed⟩
    clocks := fun here held clocked => ⟨below.clocks here held.settled clocked, paths.clocks here held.paths clocked, by
      cases clocked
      exact held.owed⟩
    gave := fun held => ⟨below.gave held.settled, paths.gave held.paths, held.owed⟩ }

/-- What the end of a phase does. -/
private theorem phase_ends {isIp : Bool} :
    SettleKeeps p.tcp p.udp fun s => PublicLoopState p isIp s ∧ OwedSince mid P s.ifaceState.stack s.sockets :=
  have paths := (PathsWait.kept p).polls .Ethernet
  have laws := p.storage.tcpLayer
  public_settle_keeps (public_poll_step_laws p)
    (place := fun taken held => ⟨held.settled.place taken, paths.place taken held.paths, held.owed⟩)
    (lookups := fun turn held => ⟨held.settled.lookups turn, paths.lookups turn held.paths, by
      cases turn with
      | turn => exact held.owed
      | told _ _ _ above => exact unblocked_keeps_owed above held.owed⟩)
    (textWaits := fun waits held =>
      ⟨held.settled, paths.textWaits held.paths waits, held.owed.of_held_text_waits laws (by_now held.settled) waits⟩)
    (runTimers := fun here timers held =>
      ⟨held.settled, (paths.ends.runTimers timers ⟨here, held.paths⟩).2, held.owed.of_run_timers laws (by_now held.settled) timers⟩)

/-- The one walk: phases, the turn of the lookups between them, and the pulls. -/
private theorem carries (start : AllPutOff mid P) {medium : fictionet_layer_link.Medium} {isIp : Bool} {now : fictionet_core.Time}
    (kind : isIp = isIpMediumBool medium) :
    LoopCarries p isIp now (fun _ s => OwedSince mid P s.ifaceState.stack s.sockets)
      (fun _ s => OwedSince mid P s.ifaceState.stack s.sockets) :=
  let below := Settles.carries (mid := mid.ifaceState.stack) (now := now) kind
  let paths := ((PathsWait.kept p).polls medium).carries (now := now) kind
  { phase := fun _ _ => (phase start medium).loop kind
    ended := fun here held run => (EgressEnd.settle_keeps phase_ends run ⟨here, held⟩).2
    again := fun here held run => ⟨below.again here held.settled run, paths.again here held.paths run,
      pull_phase_keeps_owed (by_now held.settled) run held.owed⟩ }

/-- **To the end of the poll.** -/
theorem ends (start : AllPutOff mid P) {m : PublicModel p} {isIp : Bool} {now : fictionet_core.Time} {out : p.State}
    (run : LoopAfter p isIp now mid out) (here : PublicLoopState p isIp mid) (reached : PublicReached p mid m)
    (tableClock : mid.sockets.tcp.now = mid.ifaceState.stack.last_now)
    (held : OwedSince mid P mid.ifaceState.stack mid.sockets) {swept : Bool} {after : p.Sockets}
    (sweep : sockets.upper.SocketSet.end_egress_poll p.tcp p.udp out.sockets out.ifaceState.stack.last_now = ok (swept, after)) :
    TcpTop.OwedFromPutOff Mem mid.ifaceState.stack.last_now.val P mid.sockets.tcp.host after.tcp.host := by
  have ⟨⟨_, _, _, kind⟩, _⟩ := here
  have clock := (run.tcp_polled.tcp reached.lower.maxTime).clock tableClock
  exact end_poll_keeps_owed (by rw [run.tcp_polled.clock]; exact by_now held.settled)
      (by rw [clock]; exact by_now held.settled) sweep
    (run.keeps (public_poll_step_laws p) (carries start kind) (tcpIdle := false) here held).2.owed

#print axioms ends

end OwedSince

end StackGlue.Poll
