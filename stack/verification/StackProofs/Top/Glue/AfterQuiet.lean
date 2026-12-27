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
open IpLayerTop LinkLayerForm LinkLayerTop LinkLayerState
open StackDriven.Prepare (linkTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {start : ArrayLink}

/-- What Link hands up to IP is that an IPv6 address is unreachable, which changes no routing. -/
private theorem drained {R MB : Usize} {V : Type} {upper : Upper V} {now : U64} {link link' : ArrayLink}
    {ip ip' : StackEffect.StackIp R MB} {u u' : V}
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

variable {mid : Stack p.R p.MB}

/-- What each part of a phase does. A fact that reads `Settles mid` at every step is walked beside it. -/
theorem Settles.phase (medium : fictionet_layer_link.Medium) : PhaseKept p medium LowerRest fun s _ => Settles mid s where
  rest := lower_rest_kept
  tcp := fun ⟨_, at_, _⟩ _ held ran => (Untold.tcp_step at_.lower.ready ran).settles held
  udp := fun ⟨_, at_, _⟩ _ held ran => (Untold.udp_step at_.lower.ready ran).settles held
  table held _ := held
  lower _ reached held ran := (Untold.lower_step reached ran).settles held
  expire held ran := (Untold.expire ran).settles held
  pulled held _ := held

/-- The one walk: phases, the turn of the lookups between them, and the pulls. -/
theorem Settles.carries {medium : fictionet_layer_link.Medium} {isIp : Bool} {now : time.Instant}
    (kind : isIp = isIpMediumBool medium) :
    LoopCarries p isIp now (fun _ s => Settles mid s.ifaceState.stack)
      (fun _ s => Settles mid s.ifaceState.stack ∧ LowerRest s.ifaceState.stack) where
  phase _ _ := (Settles.phase medium).loop kind
  ended held run := by
    obtain ⟨_, _, same, told⟩ := EgressEnd.settle_iface run
    rw [same]
    have ip : routing _ = routing _ := told.elim (congrArg (routing ·.host)) fun told => by rw [unblocked_shape told]
    exact ⟨held.link, held.hops.trans (keeps_routed StackDriven.ipMem_laws ip), (congrArg (·.2.2.2.2.2.1) ip).trans held.six,
      held.clock⟩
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

/-- Where Link's clock is the stack's, an Ethernet link that public calls reach is in order. -/
private theorem reached_ethernet {i : p.Iface} {m : PublicModel p} (reached : PublicLowerReached p i m)
    (now_ : i.stack.last_now.val ≤ i.stack.link.now.val) (medium : i.stack.link.medium = .Ethernet) :
    EthernetAt i.stack.link := by
  obtain ⟨target, staged⟩ := reached.lower.staged reached.unlimited_ready reached.maxTime
  have early := staged.targetTime
  rw [(callTime_eq_val_of_le_max_instant reached.maxTime).2.1] at early
  have related : LinkRelated m.base (unlimitedStack i.stack).link := ⟨_, _, m.base.linkClock.to_rel staged.link
    (UScalar.eq_of_val_eq (Nat.le_antisymm (m.base.linkClock.clock_le staged.link) (early.trans now_)))⟩
  exact related.ethernet (related.medium.symm.trans medium)

variable {m next : PublicModel p} {seen received quiet rest : List (PublicObservation p)} {begun mid after : p.State}
  {mb mm : PublicModel p}

/-- **Where nothing more could go**, Link is in order with nothing due, so what follows can be measured from there. -/
theorem QuietAt.settles (at_ : QuietAt m next seen begun mid after mb mm received quiet rest) :
    Settles mid.ifaceState.stack mid.ifaceState.stack := by
  have lower := at_.reached.lower
  have none_ := at_.lower.1
  have reached := none_.1
  have owes : mid.ifaceState.stack.link.owed_up_len.val = 0 := by
    have := (Bool.or_eq_false_iff.mp at_.owes).2
    simpa using this
  have room : 8 < mid.ifaceState.stack.link.upward_notices.val := by rw [lower.called.notices_val]; decide
  refine ⟨?_, .refl _, rfl, rfl⟩
  cases medium : mid.ifaceState.stack.link.medium with
  | Ip => exact .of_bare (lower.bare_link medium).quiet medium lower.called room ((Nat.min_le_left ..).trans reached) none_.idle owes
  | Ethernet =>
    exact .of_start (reached_ethernet lower reached medium) room ((Nat.min_le_left ..).trans reached)
      (at_.clock.1 ▸ at_.places.tests) none_.idle owes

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
