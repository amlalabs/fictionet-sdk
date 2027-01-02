import StackProofs.Effect.Sockets.PullTransports
import StackProofs.Top.Glue.InsideRouted
import StackProofs.Top.Glue.PollEndRestLink
import StackProofs.Top.Glue.PollEndWakeIp
import StackProofs.Top.Glue.PollKept
import StackProofs.Top.Glue.PollRoutesClock
import StackProofs.Top.Glue.PollStackConfigGen
import StackProofs.Top.Glue.PollUdpSourceCacheEgress
import StackProofs.Top.Glue.PollUntold
import StackProofs.Top.Glue.SocketsInStep

/-! # What a transport put off waits, through a poll

`Waits a ss` says of the datagrams a transport put off why they wait, in the stack `a`. It outlasts what the stack does
untold (`Untold`), and holds in every stack once the transports are told to go on, since nothing is put off then. So a
poll keeps it where the sockets are in step with the stack (`WaitsKept.polls`). Until the first pull a transport may say less (`Before`): what it
put off at an earlier time goes there. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- Link and IP have nothing more to send, and wait for times still to come. -/
def LowerRest {im : IpMemory} (a : stackOn! lm im) : Prop := LinkLayerForm.NoneDue a.link a.last_now ∧ IpRest a

/-- What the calls of a poll up to its first pull do to a fact. -/
structure WaitsCarried (p : PublicProfile) (Waits : stackOn! p.link p.ip → p.Sockets → Prop) : Prop where
  untold : ∀ {a b ss}, Waits a ss → Untold a b → Waits b ss
  told : ∀ {a ss after}, Waits a ss → (socketUpper p.tcp p.udp).unblocked ss = ok after → ∀ b, Waits b after
  failed : ∀ {a ss mid after now hop}, Waits a ss → (socketUpper p.tcp p.udp).failed_v6 ss now hop = ok mid →
    (socketUpper p.tcp p.udp).unblocked mid = ok after → ∀ b, Waits b after
  sync : ∀ {a ss after} {s : p.Iface}, Waits a ss → iface.InterfaceOf.sync_sockets_slow p.link.mem p.ip.mem p.tcp p.udp s ss = ok after →
    ∀ b, Waits b after
  /-- The count of the configuration may change, and the mark that something changed. -/
  marks : ∀ {a ss} {gen : U64} {arrived : Bool}, Waits a ss → Waits a { ss with config_gen := gen, arrived_changed := arrived }
  /-- The table around TCP may change. -/
  table : ∀ {a ss} {next : p.TcpTable}, Waits a ss → next.host = ss.tcp.host → Waits a { ss with tcp := next }
  /-- The host may give the sockets its clock. -/
  clock : ∀ {a ss now micros}, Waits a ss → Waits a (clockedSockets ss now micros)

/-- What the calls of a poll that sends nothing do to it. -/
structure WaitsIntake (p : PublicProfile) (Before Waits : stackOn! p.link p.ip → p.Sockets → Prop) : Prop extends WaitsCarried p Waits where
  first : WaitsCarried p Before
  before : ∀ {a ss}, Waits a ss → Before a ss
  arrive : ∀ {a ss after now record answer}, Waits a ss →
    (socketUpper p.tcp p.udp).arrive ss now record = ok (answer, after) → Waits a after
  learned : ∀ {a ss after lesson}, Waits a ss → (socketUpper p.tcp p.udp).too_big_taken ss = ok (lesson, after) →
    Waits a after
  pull : ∀ {a ss after}, Before a ss →
    sockets.upper.SocketSet.pull_transports p.tcp p.udp ss a.last_now = ok after → Waits a after
  textWaits : ∀ {a ss host}, Waits a ss →
    fictionet_layer_tcp.Tcp.held_text_waits p.tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host a.last_now = ok host →
    Waits a { ss with tcp := { ss.tcp with host } }
  /-- The end of the poll. UDP's table counts the rows in use then. -/
  finish : ∀ {a ss after swept n}, Waits a ss → UdpSocketOccupiedTable p.udp after.udp n →
    sockets.upper.SocketSet.finish_egress_poll p.tcp p.udp ss = ok (swept, after) → Waits a after

/-- What each call of a poll does to it. -/
structure WaitsKept (p : PublicProfile) (Before Waits : stackOn! p.link p.ip → p.Sockets → Prop) : Prop
    extends WaitsIntake p Before Waits where
  runTimers : ∀ {s : p.State} {isIp host}, PublicLoopState p isIp s → Waits s.ifaceState.stack s.sockets →
    fictionet_layer_tcp.Tcp.run_timers p.tcp.fictionet_layer_tcpmemoryMemoryInst s.sockets.tcp.host
      s.ifaceState.stack.last_now = ok host →
    Waits s.ifaceState.stack { s.sockets with tcp := { s.sockets.tcp with host } }
  /-- At the end of a poll that sends, TCP hands up its reports. -/
  reported : ∀ {a ss after}, Waits a ss → sockets.upper.SocketSet.pull_tcp p.tcp p.udp ss a.last_now = ok after →
    Waits a after
  /-- A step whose segment did not stay inside the host. -/
  tcp : ∀ {s after : p.State} {isIp now went}, PublicTurnState p isIp s → Waits s.ifaceState.stack s.sockets →
    iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple) →
    ¬(went = .Sent ∧ StackEffect.Iface.TcpStayed p.tcp p.udp s.ifaceState s.sockets .Sent after.ifaceState after.sockets) →
    Waits after.ifaceState.stack after.sockets
  /-- The segment that stays inside is written. -/
  tcp_wrote : ∀ {s : p.State} {isIp unit host room last out}, PublicTurnState p isIp s → Waits s.ifaceState.stack s.sockets →
    (tcpLayer p.tcp.fictionet_layer_tcpmemoryMemoryInst).prepare s.sockets.tcp.host s.ifaceState.stack.last_now = ok
        (some unit, host) →
    (tcpLayer p.tcp.fictionet_layer_tcpmemoryMemoryInst).emit host s.ifaceState.stack.last_now room = ok (last, out) →
    Waits s.ifaceState.stack { s.sockets with tcp := { s.sockets.tcp with host := last } }
  /-- A step whose datagram did not stay inside the host. -/
  udp : ∀ {s after : p.State} {isIp now went}, PublicTurnState p isIp s → Waits s.ifaceState.stack s.sockets →
    iface.egress.InterfaceOf.udp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple) →
    ¬(went = .Sent ∧ StackEffect.Iface.UdpStayed p.tcp p.udp s.ifaceState s.sockets .Sent after.ifaceState after.sockets) →
    Waits after.ifaceState.stack after.sockets
  /-- The datagram that stays inside is written. -/
  udp_wrote : ∀ {s : p.State} {isIp unit host room last out}, PublicTurnState p isIp s → Waits s.ifaceState.stack s.sockets →
    (udpLayer p.udp.fictionet_layer_udpmemoryMemoryInst).prepare s.sockets.udp.udp s.ifaceState.stack.last_now = ok
        (some unit, host) →
    (udpLayer p.udp.fictionet_layer_udpmemoryMemoryInst).emit host s.ifaceState.stack.last_now room = ok (last, out) →
    Waits s.ifaceState.stack { s.sockets with udp := { s.sockets.udp with udp := last } }

variable {p : PublicProfile} {Before Waits : stackOn! p.link p.ip → p.Sockets → Prop} {a b : stackOn! p.link p.ip} {ss after : p.Sockets}

/-- The fact holds, and the sockets are in step with the stack. -/
structure WaitsInStep (Waits : stackOn! p.link p.ip → p.Sockets → Prop) (a : stackOn! p.link p.ip) (ss : p.Sockets) : Prop
    extends SocketsInStep a ss where
  waits : Waits a ss

/-- The clock and the routes are set: the fact holds, or the sockets are about to be told of the routes. -/
structure WaitsEntered (Waits : stackOn! p.link p.ip → p.Sockets → Prop) (a : stackOn! p.link p.ip) (ss : p.Sockets) : Prop where
  marked : StackConfigGenMarked a.config_gen
  held : ∃ before, Waits before ss
  now_ : Waits a ss ∨ facade.needs_config_sync ss.config_gen a.config_gen = ok true

theorem lower_rest_kept {isIp now} : RestKept p isIp now LowerRest :=
  have link := link_none_due_kept (public_poll_step_laws p)
  have ip := ip_rest_kept
  { lower := fun here run => ⟨link.lower here run, ip.lower here run⟩
    tcp := fun rest on run => ⟨link.tcp rest.1 on run, ip.tcp rest.2 on run⟩
    udp := fun rest on run => ⟨link.udp rest.1 on run, ip.udp rest.2 on run⟩
    lookups := fun rest => rest }

section carried

variable (kept : WaitsCarried p Waits)

include kept

/-- Link hands its notices to IP, and the transports are told after each. -/
private theorem WaitsCarried.drained {link ip u out} {s : stackOn! p.link p.ip}
    (run : StackEffect.DrainRun (socketUpper p.tcp p.udp) s.last_now link ip u out) (waits : Waits { s with link, ip } u) :
    Waits { s with link := out.1, ip := out.2.1 } out.2.2 ∧ out.2.2.config_gen = u.config_gen := by
  induction run with
  | stop pull => exact ⟨kept.untold waits ⟨.pull pull, .refl _, rfl, id, rfl, fun held => (held.pull pull).1⟩, rfl⟩
  | taken _ told _ ih =>
    have ⟨last, count⟩ := ih (kept.told waits told _)
    exact ⟨last, count.trans (unblocked_keeps_config_gen told)⟩
  | @up _ _ _ _ _ _ _ _ _ failure _ _ _ _ handed told _ ih =>
    cases failure with
    | none =>
      cases Library.ok_inj handed
      have ⟨last, count⟩ := ih (kept.told waits told _)
      exact ⟨last, count.trans (unblocked_keeps_config_gen told)⟩
    | some =>
      have ⟨last, count⟩ := ih (kept.failed waits handed told _)
      exact ⟨last, count.trans ((unblocked_keeps_config_gen told).trans (failed_v6_keeps_config_gen handed))⟩

private theorem WaitsCarried.notices (held : WaitsInStep Waits a ss) (run : PullPhaseNotices p.tcp p.udp a ss b after) :
    WaitsInStep Waits b after := by
  cases run with
  | idle => exact held
  | drained _ loop deadline =>
    have ⟨waits, count⟩ := kept.drained (s := a) loop held.waits
    rw [StackEffect.sync_link_due_eq] at deadline
    split at deadline <;> cases Library.ok_inj deadline <;>
      exact ⟨held.same rfl count, kept.untold waits (.copy rfl rfl rfl rfl)⟩

private theorem WaitsCarried.refresh {active : Bool} (held : WaitsInStep Waits a ss)
    (run : sockets.upper.SocketSet.refresh_ipv4_bootstrap p.tcp p.udp ss = ok (active, after)) : WaitsInStep Waits a after := by
  refine ⟨held.toSocketsInStep.refresh run, ?_⟩
  unfold sockets.upper.SocketSet.refresh_ipv4_bootstrap at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).2
  exact kept.marks held.waits

end carried

namespace WaitsIntake

variable (kept : WaitsIntake p Before Waits)

include kept

theorem calls (waits : Waits a ss) {tick : U64} (run : ReceiveUpperRun (socketUpper p.tcp p.udp) tick ss after) : Waits a
    after := by
  induction run with
  | same => exact waits
  | unblock run => exact kept.told waits run _
  | arrive run => exact kept.arrive waits run
  | learn run => exact kept.learned waits run
  | trans _ _ first next => exact next (first waits)

private theorem heard (waits : Waits a ss) {tick : U64} (hears : Untold.Heard (socketUpper p.tcp p.udp) tick ss after
    (Untold a b)) :
    Waits b after := by
  obtain ⟨_, ⟨rfl, untold⟩ | ⟨_, before, told⟩, last⟩ := hears
  · exact kept.untold (kept.calls waits last) untold
  · exact kept.calls (kept.told (kept.calls waits before) told _) last

private theorem pull_phase {s s' : p.Iface} {quiet : Bool} (held : WaitsInStep Before s.stack ss)
    (run : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp s ss = ok (quiet, s', after)) : WaitsInStep Waits s'.stack after := by
  obtain ⟨_, _, _, _, _, calls⟩ := pull_phase_calls run
  have heard := kept.first.notices held calls.notices
  have waits := kept.untold (kept.pull heard.waits calls.reports) (.sync6 calls.copy)
  have ⟨marked, still⟩ := sync6_counts calls.copy heard.marked
  rw [calls.returned]
  cases calls.sync with
  | same => exact ⟨heard.same (still rfl) (pull_transports_keeps_config_gen calls.reports), waits⟩
  | current needs => exact ⟨⟨marked, needs⟩, waits⟩
  | synced _ sync => exact ⟨.sync marked sync, kept.sync waits sync _⟩

/-- **A poll that sends nothing keeps the fact**, and leaves the sockets in step. -/
theorem intake : IntakeKept p (WaitsEntered Before) (WaitsInStep Before) (WaitsInStep Waits) where
  table held same := ⟨held.same rfl rfl, kept.table held.waits same⟩
  mark held := ⟨held.same rfl rfl, kept.marks held.waits⟩
  first := {
    current := fun entered same => by
      have inStep : SocketsInStep _ _ := same.elim (.equal entered.marked) fun has => ⟨entered.marked, has⟩
      exact ⟨inStep, entered.now_.resolve_right fun needs => nomatch Library.ok_inj (inStep.has.symm.trans needs)⟩
    sync := fun entered run => entered.held.elim fun _ waits => ⟨.sync entered.marked run, kept.first.sync waits run _⟩
    refresh := kept.first.refresh }
  again := {
    current := fun held _ => held
    sync := fun held run => ⟨.sync held.marked run, kept.sync held.waits run _⟩
    refresh := kept.refresh }
  synced held := { held with waits := kept.before held.waits }
  pull := kept.pull_phase
  acquiring held run := ⟨held.same (set_acquiring4_keeps_config_gen run) rfl, kept.untold held.waits (.set_acquiring4 run)⟩
  frame held run := ⟨held.same (deliver_frame_keeps_config_gen _ run).1 (deliver_frame_upper_run run).keeps_config_gen,
    kept.heard held.waits (Untold.deliver_frame run)⟩
  textWaits held run := ⟨held.same rfl rfl, kept.textWaits held.waits run⟩
  finish held table run := ⟨held.same rfl (finish_egress_poll_keeps_config_gen run), kept.finish held.waits table run⟩

end WaitsIntake

/-- **A poll keeps the fact**, and leaves the sockets in step. -/
theorem WaitsKept.polls (kept : WaitsKept p Before Waits) (medium : fictionet_layer_link.Medium) :
    PollKept p medium (WaitsEntered Before) (WaitsInStep Before) (WaitsInStep Waits) where
  toIntakeKept := kept.intake
  tcp {s after _ _ went} here held ran := by
    refine ⟨held.same (TurnLimit.tcp_step_unlimited _ _ _ ran).2.2 (tcp_step_keeps_config_gen ran), ?_⟩
    by_cases inside : went = .Sent ∧
        StackEffect.Iface.TcpStayed p.tcp p.udp s.ifaceState s.sockets .Sent after.ifaceState after.sockets
    · obtain ⟨_, _, _, _, _, offered, wrote, hears, untold⟩ := Untold.tcp_stayed inside.2 (here.tcp_routed (fun _ => trivial) ran)
      exact kept.untold (kept.calls (kept.tcp_wrote here held.waits offered wrote) hears) untold
    · exact kept.tcp here held.waits ran inside
  udp {s after _ _ went} here held ran := by
    refine ⟨held.same (TurnLimit.udp_step_unlimited _ _ _ ran).2.2 (udp_step_keeps_config_gen ran), ?_⟩
    by_cases inside : went = .Sent ∧
        StackEffect.Iface.UdpStayed p.tcp p.udp s.ifaceState s.sockets .Sent after.ifaceState after.sockets
    · obtain ⟨_, _, _, _, _, offered, wrote, hears, untold⟩ := Untold.udp_stayed inside.2 (here.udp_routed (fun _ => trivial) ran)
      exact kept.untold (kept.calls (kept.udp_wrote here held.waits offered wrote) hears) untold
    · exact kept.udp here held.waits ran inside
  lower _ reached held run :=
    ⟨held.same (lower_step_keeps_config_gen run) rfl, kept.untold held.waits (.lower_step reached run)⟩
  inside := fun here held settled =>
    have ⟨call⟩ := settled
    have settles := StackEffect.Tx.SettlesInside.of_due call
    ⟨held.same (by rw [settles.beside]) settles.heard.keeps_config_gen,
      kept.untold (kept.calls held.waits settles.heard) (.settles_inside settles (here.inside_routed ⟨call⟩))⟩
  clocks {_ before _} _ held clocked := by
    have untold := Untold.clocked clocked
    cases clocked
    exact ⟨held.same rfl rfl,
      kept.untold (kept.table (next := { before.sockets.tcp with now := before.ifaceState.stack.last_now }) held.waits rfl) untold⟩
  gave held := ⟨held.same rfl rfl, kept.untold held.waits (.copy rfl rfl rfl rfl)⟩
  begun held := ⟨held.same rfl rfl, kept.untold held.waits (.copy rfl rfl rfl rfl)⟩
  place taken held := ⟨held.same (by rw [taken.frame]) rfl, kept.untold held.waits (.place taken)⟩
  lookups turned held := by
    cases turned with
    | turn _ stays =>
      exact ⟨held.same rfl rfl, kept.untold held.waits
        ⟨.refl _, .refl _, rfl, fun off => stays.elim (fun same => (congrArg StackEffect.Tx.putOff same).trans off) (absurd off ·.1), rfl, id⟩⟩
    | told _ _ _ told => exact ⟨held.same rfl (unblocked_keeps_config_gen told), kept.told held.waits told _⟩
  runTimers here held run := ⟨held.same rfl rfl, kept.runTimers here held.waits run⟩
  reported held run := ⟨held.same rfl (by obtain ⟨_, _, _, rfl⟩ := StackEffect.socketSet_pull_tcp_iff.mp run; rfl),
    kept.reported held.waits run⟩

#print axioms WaitsIntake.intake
#print axioms WaitsKept.polls

end StackGlue.Poll
