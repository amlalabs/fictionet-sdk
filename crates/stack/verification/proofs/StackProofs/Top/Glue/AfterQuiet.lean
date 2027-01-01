import IpLayer.Top.UnreachableRedirect4
import LinkLayer.Top.CalledTables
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

/-- What each part of a phase does. A fact that reads `Settles mid` at every step is walked beside it. -/
theorem Settles.phase (medium : fictionet_layer_link.Medium) : PhaseKept p medium LowerRest fun s => Settles mid s.ifaceState.stack
    where
  rest := lower_rest_kept
  tcp := fun ⟨_, at_, turn⟩ _ held ran =>
    (Untold.tcp_step at_.lower.ready ran).elim (·.settles held) fun ⟨_, stayed⟩ => by
      obtain ⟨link, -, clock⟩ := stayed.link
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, native⟩ :=
        (public_poll_step_laws p).tcpStep (turn.medium.trans (congrArg _ turn.ready.lowerAt.medium.symm)) ran _ at_ turn.synced
            turn.ready
      exact held.of_routing link clock native.routed
  udp := fun ⟨_, at_, turn⟩ _ held ran =>
    (Untold.udp_step at_.lower.ready ran).elim (·.settles held) fun ⟨_, stayed⟩ => by
      obtain ⟨link, -, clock⟩ := stayed.link
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, native⟩ :=
        (public_poll_step_laws p).udpStep (turn.medium.trans (congrArg _ turn.ready.lowerAt.medium.symm)) ran _ at_ turn.synced
            turn.ready
      exact held.of_routing link clock native.routed
  withTcp held _ := held
  lower _ reached held ran := (Untold.lower_step reached ran).settles held
  inside := fun ⟨_, at_, synced, _⟩ held settles => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, routed, -⟩ := (public_poll_step_laws p).inside settles _ at_ synced
    obtain ⟨call⟩ := settles
    exact held.of_routing (by rw [(StackEffect.Tx.SettlesInside.of_due call).beside])
        (by rw [(StackEffect.Tx.SettlesInside.of_due call).beside]) routed
  pulled held _ := held

/-- The one walk: phases, the turn of the lookups between them, and the pulls. -/
theorem Settles.carries {medium : fictionet_layer_link.Medium} {isIp : Bool} {now : fictionet_core.Time}
    (kind : isIp = isIpMediumBool medium) :
    LoopCarries p isIp now (fun _ s => Settles mid s.ifaceState.stack)
      (fun _ s => Settles mid s.ifaceState.stack ∧ LowerRest s.ifaceState.stack) where
  phase _ _ := (Settles.phase medium).loop kind
  ended _ held run := by
    obtain ⟨_, _, same, told⟩ := EgressEnd.settle_iface run
    rw [same]
    have ip : routing _ = routing _ := told.elim (congrArg (routing ·.host)) fun told => by rw [unblocked_shape told]
    exact held.of_routing rfl rfl ip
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

/-- **Where nothing more could go**, Link is in order with nothing due, so what follows can be measured from there. -/
theorem QuietAt.settles (at_ : QuietAt m next seen begun mid after mb mm received quiet rest) :
    Settles mid.ifaceState.stack mid.ifaceState.stack :=
  .start at_.reached.lower at_.lower.1 (by rw [(StackEffect.of_owes_nothing at_.owes).2]; rfl)

/-- **From there to the end of the poll** the clock is the same, IP picks the same next hops, and what waited for a lookup
waits. -/
theorem QuietAt.after_quiet (at_ : QuietAt m next seen begun mid after mb mm received quiet rest) :
    Settles mid.ifaceState.stack after.ifaceState.stack := by
  obtain ⟨_, _, _, _, _, here, run, -, face, -⟩ := at_.after_ran
  have ⟨_, _, _, kind⟩ := here
  rw [face]
  exact (run.keeps (public_poll_step_laws p) (Settles.carries kind) (tcpIdle := false) here at_.settles).2

#print axioms QuietAt.settles
#print axioms QuietAt.after_quiet

end StackGlue.Poll
