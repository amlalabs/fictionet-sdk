import IpLayer.Top.UnreachableRedirect4
import LinkLayer.Top.CalledTables
import StackProofs.Top.Glue.InsideRouted
import StackProofs.Top.Glue.PollLinkAtClock
import StackProofs.Top.Glue.PollNetTraceLinkStage
import StackProofs.Top.Glue.QuietAt
import StackProofs.Top.Glue.Settles

/-! # What stays after the state where nothing more could go

From there the lookups put off have their turn, and what they let go is sent. The clock of the stack does not move, no lookup
of Link ends, and IP hears of no change of a route. So IP picks the next hops it picked, and a frame that waited for a lookup
goes on waiting (`QuietAt.after_quiet`). The sending side is walked once, for Link, IP and the clock together. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open IpLayerTop LinkLayerForm LinkLayerTop LinkLayerState

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {p : PublicProfile} {start : p.link.State}

/-- What Link hands up to IP is that an IPv6 address is unreachable, which changes no routing. -/
private theorem drained {im : IpMemory} {V : Type} {upper : Upper V} {now : U64} {link link' : p.link.State}
    {ip ip' : StackEffect.StackIp im} {u u' : V}
    (run : StackEffect.DrainRun upper now link ip u (link', ip', u')) (kept : LinkSettled now start link) :
    routing ip'.host = routing ip.host := by
  generalize same : (link', ip', u') = out at run
  induction run with
  | stop => cases same; rfl
  | taken pull _ _ next => exact next (kept.pull pull).1 same
  | up pull done read _ _ _ next =>
    obtain ⟨kept, told⟩ := kept.pull pull
    obtain ⟨_, _, rfl⟩ := told _ rfl
    unfold deliver_link_up_notice at done
    obtain ⟨⟨answer, _⟩, arrived, done⟩ := Library.bind_ok_inv done
    cases answer <;> cases Library.ok_inj done
    exact ((next kept same).trans (take_failed_v6_routing read)).trans (arrive_unreachable6_routing arrived)

variable {mid : stackOn! p.link p.ip}

/-- What leaves Link, the clock and the routing as they are keeps all of it. -/
private theorem Settles.of_routing {a b : stackOn! p.link p.ip} (held : Settles mid a) (link : b.link = a.link)
    (clock : b.last_now = a.last_now) (routed : routing b.ip.host = routing a.ip.host) : Settles mid b where
  link := by rw [link, clock]; exact held.link
  hops := held.hops.trans (keeps_routed StackDriven.ipMem_laws routed)
  six := (congrArg (·.2.2.2.2.2.1) routed).trans held.six
  clock := clock.trans held.clock

/-- A step of TCP. -/
private theorem Settles.tcp_step {s after : p.State} {isIp : Bool} {now : fictionet_core.Time} {went : iface.Went} {finds : Prop}
    (here : PublicTurnState p isIp s finds) (goes : went = .Sent → finds) (held : Settles mid s.ifaceState.stack)
    (ran : iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple)) : Settles mid after.ifaceState.stack := by
  refine (Untold.tcp_step here.1.choose_spec.1.lower.ready ran).elim (·.settles held) fun ⟨_, stayed⟩ => ?_
  obtain ⟨link, -, clock⟩ := stayed.link
  exact held.of_routing link clock (here.tcp_routed goes ran)

/-- A step of UDP. -/
private theorem Settles.udp_step {s after : p.State} {isIp : Bool} {now : fictionet_core.Time} {went : iface.Went} {finds : Prop}
    (here : PublicTurnState p isIp s finds) (goes : went = .Sent → finds) (held : Settles mid s.ifaceState.stack)
    (ran : iface.egress.InterfaceOf.udp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple)) : Settles mid after.ifaceState.stack := by
  refine (Untold.udp_step here.1.choose_spec.1.lower.ready ran).elim (·.settles held) fun ⟨_, stayed⟩ => ?_
  obtain ⟨link, -, clock⟩ := stayed.link
  exact held.of_routing link clock (here.udp_routed goes ran)

/-- What each part of a phase does. A fact that reads `Settles mid` at every step is walked beside it. -/
theorem Settles.phase (medium : fictionet_layer_link.Medium) : PhaseKept p medium fun s => Settles mid s.ifaceState.stack where
  tcp here held ran := held.tcp_step here (fun _ => trivial) ran
  udp here held ran := held.udp_step here (fun _ => trivial) ran
  withTcp held _ := held
  lower _ reached held ran := (Untold.lower_step reached ran).settles held
  inside here held settles :=
    have ⟨call⟩ := settles
    (Untold.settles_inside (.of_due call) (here.inside_routed ⟨call⟩)).settles held
  clocks _ held clocked := (Untold.clocked clocked).settles held
  gave {s} held := (Untold.copy (a := s.ifaceState.stack) (b := s.gaveBetween.ifaceState.stack) rfl rfl rfl rfl).settles held

/-- What a turn of the lookups does. -/
theorem Settles.lookups {s next : p.State} (turn : LookupsTurn p.tcp p.udp s next)
    (held : Settles mid s.ifaceState.stack) : Settles mid next.ifaceState.stack := by
  obtain ⟨_, _, same, told⟩ := turn.iface
  rw [same]
  have ip : routing _ = routing _ := told.elim (congrArg (routing ·.host)) fun told => by rw [unblocked_shape told]
  exact held.of_routing rfl rfl ip

/-- What a lookup put off does that takes its place. -/
theorem Settles.place {s stack : stackOn! p.link p.ip} (taken : StackEffect.Tx.PlaceTaken s stack) (held : Settles mid s) :
    Settles mid stack := (Untold.place taken).settles held

/-- What the end of a phase does. -/
theorem Settles.ends {isIp : Bool} :
    SettleKeeps p.tcp p.udp fun s => PublicLoopState p isIp s ∧ Settles mid s.ifaceState.stack :=
  public_settle_keeps (public_poll_step_laws p) Settles.place Settles.lookups (fun _ => id) fun _ _ => id

/-- The one walk: phases, the turn of the lookups between them, and the pulls. -/
theorem Settles.carries {medium : fictionet_layer_link.Medium} {isIp : Bool} {now : fictionet_core.Time}
    (kind : isIp = isIpMediumBool medium) :
    LoopCarries p isIp now (fun _ s => Settles mid s.ifaceState.stack)
      (fun _ s => Settles mid s.ifaceState.stack) where
  phase _ _ := (Settles.phase medium).loop kind
  ended here held run := (EgressEnd.settle_keeps Settles.ends run ⟨here, held⟩).2
  again _ held pulled := by
    obtain ⟨_, _, maintained⟩ := pull_phase_maintained pulled
    obtain ⟨_, _, _, pull, _, ip, clock⟩ := maintenance_now_pulls maintained
    have link := pull_phase_keeps_link (Kept := fun now => LinkSettled now mid.link) (fun kept ran => (kept.pull ran).1) pulled held.link
    rcases pull_drains pull with ⟨_, drain⟩ | ⟨rfl, -⟩
    · obtain ⟨same, _, run⟩ := drain_link_up_drains drain
      have routes := ip ▸ drained run held.link
      exact ⟨link, held.hops.trans (keeps_routed StackDriven.ipMem_laws routes), (congrArg (·.2.2.2.2.2.1) routes).trans held.six,
        (clock.trans same).trans held.clock⟩
    · exact ⟨link, ip ▸ held.hops, ip ▸ held.six, clock.trans held.clock⟩

variable {m next : PublicModel p} {seen received quiet rest : List (PublicObservation p)} {begun mid after : p.State}
  {mb mm : PublicModel p}

/-- **Where nothing more could go** Link is settled, so what follows can be measured from there. -/
theorem QuietAt.settles (at_ : QuietAt m next seen begun mid after mb mm received quiet rest) :
    Settles mid.ifaceState.stack mid.ifaceState.stack := by
  obtain ⟨_, _, _, _, _, ⟨-, rests⟩, -⟩ := at_.after_ran
  have reached := (Nat.min_le_left _ (U64.max - 1)).trans at_.lower.1.1
  obtain ⟨_, settled⟩ := rests.settled reached
  have related := at_.reached.lower.link_at_clock
  rw [LinkEffect.advancedLink_at (s := mid.ifaceState.stack.link) reached] at related
  exact .start (settled.here fun ether =>
    .of_limited (related.ethernet (related.medium.symm.trans ((LinkLayerTop.limited_medium ..).trans ether))))

/-- **From there to the end of the poll** the clock is the same, IP picks the same next hops, and what waited for a lookup
waits. -/
theorem QuietAt.after_quiet (at_ : QuietAt m next seen begun mid after mb mm received quiet rest) :
    Settles mid.ifaceState.stack after.ifaceState.stack := by
  obtain ⟨_, _, _, _, _, here, run, -, face, -⟩ := at_.after_ran
  have ⟨⟨_, _, _, kind⟩, _⟩ := here
  rw [face]
  exact (run.keeps (public_poll_step_laws p) (Settles.carries kind) (tcpIdle := false) here at_.settles).2

#print axioms QuietAt.settles
#print axioms QuietAt.after_quiet

end StackGlue.Poll
