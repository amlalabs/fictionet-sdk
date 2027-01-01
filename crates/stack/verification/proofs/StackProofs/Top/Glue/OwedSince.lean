import StackProofs.Effect.Sockets.ReportsTaken
import StackProofs.Top.Glue.AfterQuiet
import StackProofs.Top.Glue.PathsWaitKept
import StackProofs.Top.Glue.QuietTcpRows
import StackProofs.Top.Glue.TcpAnswered
import TcpLayer.Top.Calls.EmptyOwedKept
import TcpLayer.Top.Calls.OfferedSince
import TcpLayer.Top.Calls.OwedAtError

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

private theorem by_now (held : OwedSince mid P a ss) : Machines.callTime a.last_now ≤ mid.ifaceState.stack.last_now.val :=
  (Nat.min_le_left _ _).trans_eq (congrArg UScalar.val held.settled.clock)

/-- **One step of TCP.** What it offers does not stay inside the host. A reset that goes, or is refused, stands behind all those
that were put off at `mid`. -/
private theorem tcp_step (start : AllPutOff mid P) {s after : p.State} {isIp : Bool} {now : fictionet_core.Time} {went : iface.Went}
    (here : PublicTurnState p isIp s) (rest : LowerRest s.ifaceState.stack) (held : OwedSince mid P s.ifaceState.stack s.sockets)
    (ran : iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple)) :
    TcpTop.OwedFromPutOff Mem mid.ifaceState.stack.last_now.val P mid.sockets.tcp.host after.sockets.tcp.host := by
  have laws := p.storage.tcpLayer
  have offered {unit ready} (prepare : (tcpLayer Mem).prepare s.sockets.tcp.host s.ifaceState.stack.last_now = ok
      (some unit, ready)) :
      ∃ who network tos, TcpTop.AsksFor who network tos unit.requested ∧ StaysOut s.ifaceState.stack network ∧
        (¬ ReplyWaitsBelow s.ifaceState.stack unit.requested → ready.prepared = .Reset →
          mid.sockets.tcp.host.owed_len.val ≤ (TcpEffect.chosenOwed ready).val) := by
    obtain ⟨kept, idle⟩ := held.owed.of_prepare laws held.by_now prepare
    obtain ⟨⟨_, _, _, _, _, _, rel⟩, who, network, tos, offers, asks⟩ := here.tcp_offers prepare
      (TcpTop.PutOffOnly.prepare laws (held.paths.waits _ le_rfl) prepare)
    obtain ⟨_, there, turn⟩ := id here
    have called := there.lower.called
    refine ⟨who, network, tos, asks, ?_⟩
    obtain ⟨past, _, put⟩ | ⟨owed, is, rfl, put⟩ := kept.offered idle rel.toRel start.offered offers
    · exact ⟨((start.segments put).kept held.settled turn.ready.lowerAt rest.2.routesNow ⟨_, _, called⟩).out, fun _ => past⟩
    · have below := (start.resets put).kept held.settled turn.ready.lowerAt rest.2.routesNow ⟨_, _, called⟩
      obtain ⟨_, again, waits⟩ := below.waits owed rfl
      exact ⟨below.out, fun free => absurd ((asks.reset owed is).unique again ▸ waits) free⟩
  obtain ⟨_, _, turn⟩ := id here
  obtain answered | ⟨_, _, _, prepare, found⟩ := tcp_step_answers (fun ip => by
    have medium := turn.medium
    rw [← turn.ready.lowerAt.medium, ip] at medium
    cases is : s.ifaceState.stack.link.medium with
    | Ip => rfl
    | Ethernet => rw [show (unlimitedStack s.ifaceState.stack).link.medium = _ from is] at medium; cases medium) ran
  · cases answered with
    | offered prepare => exact (held.owed.of_prepare laws held.by_now prepare).1
    | wrote prepare free emit =>
      obtain ⟨kept, idle⟩ := held.owed.of_prepare laws held.by_now prepare
      obtain ⟨_, _, _, _, _, past⟩ := offered prepare
      exact kept.of_emit laws idle (past free) held.by_now emit
    | refused prepare free unsent =>
      obtain ⟨kept, idle⟩ := held.owed.of_prepare laws held.by_now prepare
      obtain ⟨_, _, _, _, _, past⟩ := offered prepare
      exact kept.of_unsent laws idle (past free) held.by_now unsent
    | @putOff _ _ _ hop prepare named deferred =>
      obtain ⟨kept, idle⟩ := held.owed.of_prepare laws held.by_now prepare
      cases hop with
      | none => cases Library.ok_inj named; exact kept.of_deferred laws idle held.by_now deferred
      | some =>
        exact (kept.of_waiting_for_v6 laws named).of_deferred laws (idle.of_waiting_for_v6 laws named) held.by_now deferred
  · obtain ⟨_, _, _, asks, out, _⟩ := offered prepare
    exact (((stays_out_iff asks).mp out).no_header asks.protocol found).elim

private theorem heard {now : U64} {errsOnly : Prop} {after : p.Sockets} {t : Nat} {start : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C
    p.O}
    (hears : HearsErrors (socketUpper p.tcp p.udp) now errsOnly ss after) (by_ : Machines.callTime now ≤ t) :
    TcpTop.OwedFromPutOff Mem t P start ss.tcp.host → TcpTop.OwedFromPutOff Mem t P start after.tcp.host :=
  hears.keeps (fun _ => fun kept run => kept.of_unblocked p.storage.tcpLayer run)
    (fun kept quiet run => kept.of_error p.storage.tcpLayer by_ quiet run) (fun kept run => kept.of_learned run)

/-- What each part of a phase does. -/
theorem phase (start : AllPutOff mid P) (medium : fictionet_layer_link.Medium) : PhaseKept p medium LowerRest fun s => OwedSince mid
    P s.ifaceState.stack s.sockets :=
  let below := Settles.phase (mid := mid.ifaceState.stack) medium
  let paths := ((PathsWait.kept p).polls medium).toPhaseKept
  { rest := lower_rest_kept
    tcp := fun here rest held ran => ⟨below.tcp here rest held.settled ran, paths.tcp here rest held.paths ran, tcp_step start here
        rest held ran⟩
    udp := fun here rest held ran => ⟨below.udp here rest held.settled ran, paths.udp here rest held.paths ran, by
      obtain ⟨_, at_, turn⟩ := id here
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, native⟩ :=
        (public_poll_step_laws p).udpStep (turn.medium.trans (congrArg _ turn.ready.lowerAt.medium.symm)) ran _ at_ turn.synced
            turn.ready
      obtain ⟨_, same, hears⟩ := native.hears rfl
      exact heard hears held.by_now (by rw [same]; exact held.owed)⟩
    withTcp := fun held same => ⟨held.settled, paths.withTcp held.paths same, by rw [same]; exact held.owed⟩
    lower := fun medium reached held ran => ⟨below.lower medium reached held.settled ran, paths.lower medium reached held.paths ran,
        held.owed⟩
    inside := fun here held settles => ⟨below.inside here held.settled settles, paths.inside here held.paths settles, by
      obtain ⟨_, at_, synced, _⟩ := id here
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hears, _⟩ := (public_poll_step_laws p).inside settles _ at_ synced
      exact heard hears held.by_now held.owed⟩
    pulled := fun held run => ⟨held.settled, paths.pulled held.paths run, by
      obtain ⟨_, _, _, -, -, rfl⟩ := udpPulled_ran run
      exact held.owed⟩ }

private theorem unblocked {before after : p.Sockets} {t : Nat} {start : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O}
    (told : (socketUpper p.tcp p.udp).unblocked before = ok after) (kept : TcpTop.OwedFromPutOff Mem t P start before.tcp.host) :
    TcpTop.OwedFromPutOff Mem t P start after.tcp.host := by
  obtain ⟨_, _, clears, _, rfl⟩ := StackEffect.socket_unblocked_ran told
  exact kept.of_unblocked p.storage.tcpLayer clears

/-- The pull at the start of a phase that is taken again. -/
private theorem pull {s : p.State} {face : p.Iface} {set : p.Sockets} {quiet : Bool}
    (held : OwedSince mid P s.ifaceState.stack s.sockets)
    (ran : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp s.ifaceState s.sockets = ok (quiet, face, set)) :
    TcpTop.OwedFromPutOff Mem mid.ifaceState.stack.last_now.val P mid.sockets.tcp.host set.tcp.host := by
  have laws := p.storage.tcpLayer
  let Holds (table : p.TcpTable) := TcpTop.OwedFromPutOff Mem mid.ifaceState.stack.last_now.val P mid.sockets.tcp.host table.host
  refine TcpPhaseFrame.pull_phase_of (I := Holds) ran held.owed unblocked (fun failed kept => ?_) (fun ran kept => ?_) fun ran
      kept => ?_
  · obtain ⟨_, ran, shape⟩ := TcpPhaseFrame.failed_v6_host failed
    rw [shape]
    exact kept.of_failed_v6 laws (now := s.ifaceState.stack.last_now) ran
  · refine TcpPhaseFrame.pull_transports_of (I := Holds) ran kept (fun pulled kept => ?_) fun kept _ host _ => ?_
    · exact (StackEffect.reports_taken_keep (fun kept ran => kept.of_pull laws held.by_now ran)
        (StackEffect.tcpSockets_pull_reports_taken pulled) kept).1
    · dsimp only [Holds] at kept ⊢
      rwa [host]
  · obtain ⟨_, _, _, _, sync⟩ := sync_sockets_slow_iff.mp ran
    exact unblocked sync.unblocked (TcpTop.OwedFromPutOff.at_mtu.mpr kept)

/-- The one walk: phases, the turn of the lookups between them, and the pulls. -/
private theorem carries (start : AllPutOff mid P) {medium : fictionet_layer_link.Medium} {isIp : Bool} {now : fictionet_core.Time}
    (kind : isIp = isIpMediumBool medium) :
    LoopCarries p isIp now (fun _ s => OwedSince mid P s.ifaceState.stack s.sockets)
      (fun _ s => OwedSince mid P s.ifaceState.stack s.sockets ∧ LowerRest s.ifaceState.stack) :=
  let below := Settles.carries (mid := mid.ifaceState.stack) (now := now) kind
  let paths := ((PathsWait.kept p).polls medium).carries (now := now) kind
  { phase := fun _ _ => (phase start medium).loop kind
    ended := fun {tcpIdle _ _ _ _ _} here held run => ⟨below.ended (tcpIdle := tcpIdle) here held.settled run,
      paths.ended (tcpIdle := tcpIdle) here held.paths run,
      (EgressEnd.settle_keeps (Holds := fun s => Machines.callTime s.ifaceState.stack.last_now ≤ mid.ifaceState.stack.last_now.val ∧
          TcpTop.OwedFromPutOff Mem mid.ifaceState.stack.last_now.val P mid.sockets.tcp.host s.sockets.tcp.host) {
        lookups := fun turn kept => by
          cases turn with
          | turn => exact kept
          | told _ _ told => exact ⟨kept.1, unblocked told kept.2⟩
        textWaits := fun ran kept => ⟨kept.1, kept.2.of_held_text_waits p.storage.tcpLayer kept.1 ran⟩
        runTimers := fun ran kept => ⟨kept.1, kept.2.of_run_timers p.storage.tcpLayer kept.1 ran⟩ } run ⟨held.by_now, held.owed⟩).2⟩
    again := fun here held run => ⟨below.again here held.settled run, paths.again here held.paths run, pull held run⟩ }

/-- **To the end of the poll.** -/
theorem ends (start : AllPutOff mid P) {m : PublicModel p} {isIp : Bool} {now : fictionet_core.Time} {out : p.State}
    (run : LoopAfter p isIp now mid out) (here : PublicLoopState p isIp mid) (reached : PublicReached p mid m)
    (tableClock : mid.sockets.tcp.now = mid.ifaceState.stack.last_now)
    (held : OwedSince mid P mid.ifaceState.stack mid.sockets) {swept : Bool} {after : p.Sockets}
    (sweep : sockets.upper.SocketSet.end_egress_poll p.tcp p.udp out.sockets out.ifaceState.stack.last_now = ok (swept, after)) :
    TcpTop.OwedFromPutOff Mem mid.ifaceState.stack.last_now.val P mid.sockets.tcp.host after.tcp.host := by
  have ⟨_, _, _, kind⟩ := here
  have clock := (run.tcp_polled.tcp reached.lower.maxTime).clock tableClock
  exact (end_egress_poll_keeps (I := TcpTop.OwedFromPutOff Mem mid.ifaceState.stack.last_now.val P mid.sockets.tcp.host)
    p.storage.tcpMemory (fun at_ kept ran => kept.of_pull p.storage.tcpLayer ((at_.elim (·.trans run.tcp_polled.clock) (·.trans clock)) ▸ held.by_now)
        ran)
    (fun kept _ ran => kept.of_settle p.storage.tcpLayer ran) sweep
    (run.keeps (public_poll_step_laws p) (carries start kind) (tcpIdle := false) here held).2.owed).1

#print axioms ends

end OwedSince

end StackGlue.Poll
