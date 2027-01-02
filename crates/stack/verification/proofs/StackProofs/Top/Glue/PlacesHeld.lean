import LinkLayer.Top.Called.NeverDeferred
import LinkLayer.Top.ClockBound
import LinkLayer.Top.PlacesKept
import StackProofs.Top.Glue.LinkSettledSends
import StackProofs.Top.Glue.LoopQuiet
import StackProofs.Top.Glue.LookupsStayPutOff
import StackProofs.Top.Glue.PollLowerCrossed
import StackProofs.Top.Glue.PollPublicLinkPrepared
import StackProofs.Top.Glue.PollPublicReachedSettingsLinkPolls
import StackProofs.Top.Glue.PollReturnsPullLeft
import StackProofs.Top.Glue.PollUdpSourceCacheEgress
import StackProofs.Top.Glue.PutOffWaits
import StackProofs.Top.Glue.WaitsKept

/-! # A known neighbor keeps its place until the lookups have their turn

Before the lookups have their turn the stack asks Link only for a hop whose lookup takes no known neighbor's place, and
only where no timer of Link is over. So every neighbor with a link address at the start of the loop has it where the loop
first has nothing more to send (`places_carried`). And IP puts no message off for such a neighbor (`NonePutOff`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open IpLayerTop LinkLayerForm LinkLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {p : PublicProfile} {b : PublicBase p} {start : p.link.State} {clock : U64}

/-- IP waits for no IPv6 hop with a link address at `start`. -/
def NonePutOff {im : IpMemory} (start : lm.State) (ip : StackEffect.StackIp im) : Prop :=
  ∀ t (hop : Std.Array U8 16#usize), PutOff ip t (IpLayerWire.addrOf (.V6 hop)) →
    ¬ Resolved6 start (core.num.U128.from_be_bytes hop)

private theorem NonePutOff.kept {im : IpMemory} {i i' : StackEffect.StackIp im} (none_ : NonePutOff start i)
    (kept : PutOffKept i i') : NonePutOff start i' := fun t _ put => none_ t _ ((kept.same put t).mp put)

private theorem NonePutOff.keeper {im : IpMemory} : IpKeeper (im := im) (NonePutOff start) :=
  putOffKeeper (fun kept none_ => none_.kept kept) fun idle _ _ put => (idle.not_put_off.1 put).elim

/-- The lookups do not have their turn, and at the clock `clock` Link kept the places it had at `start`. -/
structure PlacesHeld (start : p.link.State) (clock : U64) (a : stackOn! p.link p.ip) : Prop where
  turn : a.lookups ≠ .Now
  link : a.last_now = clock ∧ PlacesKept a.last_now start a.link
  ip : NonePutOff start a.ip

/-- What a transport does to send. -/
private theorem sends : LinkSendLeads True (fun now link => (∃ first, LinkSettled now first link) ∧ now = clock ∧ PlacesKept now start link)
    (fun now link => now = clock ∧ PlacesKept now start link) where
  none := And.right
  want before unknown ran := ⟨before.2.1, before.2.2.want before.1.choose_spec.timers_leave (unknown trivial) ran⟩
  send_to before ran := ⟨before.1.imp fun _ kept => settled_sends.send_to kept ran, before.2.1, before.2.2.send_to ran⟩
  wrap_resolved before ran := ⟨before.1.imp fun _ kept => settled_sends.wrap_resolved kept ran, before.2.1,
    LinkLayerArp.wrap_resolved_preserves PlacesKept.keeper before.2.2 ran⟩

/-- Preparing the next frame of Link or IP. -/
private theorem prepared {s mid : stackOn! p.link p.ip} {plan : Option tx.LowerStep} {linkCrossed : List PollLinkEv}
    {ipCrossed : List IpLayerTop.IpEv} {there : p.link.State} (turn : s.lookups ≠ .Now)
    (held : PlacesKept s.last_now start s.link) (none_ : NonePutOff start s.ip) (related : LinkRelated b there)
    (same : p.link.takes.LayerInst.prepare s.link s.last_now = p.link.takes.LayerInst.prepare there s.last_now)
    (called : LinkCalled .DEFAULT False s.link) (behind : s.link.now ≤ s.last_now) (early : s.last_now.val < U64.max / 2)
    (ran : ColdWildcardLowerPrepared s mid plan linkCrossed ipCrossed) :
    PlacesKept s.last_now start mid.link ∧ NonePutOff start mid.ip := by
  have prepare {a b : p.link.State} {o} (kept : PlacesKept s.last_now start a)
      (run : p.link.takes.LayerInst.prepare a s.last_now = ok (o, b)) : PlacesKept s.last_now start b :=
    LinkLayerArp.prepare_preserves PlacesKept.keeper kept run
  cases ran with
  | idle link ip => exact ⟨prepare held link, none_.kept (.prepare StackDriven.ipMem_laws ip)⟩
  | link link ip => exact ⟨prepare held link, ip ▸ none_⟩
  | ip link ip now_ _ => exact ⟨(prepare held link).header now_, none_.kept (.prepare StackDriven.ipMem_laws ip)⟩
  | @refused _ _ _ _ why _ link ip never dropped again =>
    exact ⟨prepare ((prepare held link).header never) again,
      (none_.kept (.prepare StackDriven.ipMem_laws ip)).kept (.unsent (now := s.last_now) (why := why) dropped)⟩
  | deferred link ip later wanted again kept _ _ spares =>
    have headed := (prepare held link).header later
    refine ⟨prepare ?_ again, fun t _ put => ?_⟩
    swap
    · exact (prepare held link).later (addrOf_inj ((deferred_for_put_off (t := t) StackDriven.ipMem_laws ip kept).2.mp put).1) later
    rcases wanted with wanted | ⟨rfl, -⟩
    · rcases spares turn with rfl | unknown
      · exact headed
      have due := (related.none_due early (LinkLayerTop.ClockBound.prepare behind le_rfl link) (same ▸ link)
        (called.prepare link).never_deferred).header later
      have still := LinkEffect.advancedLink_at ((Nat.min_le_left ..).trans due.1)
      exact headed.want (still.symm ▸ .of_early due.2.2.1.2) unknown (want_of_want_retry _ wanted)
    · exact headed

/-- **A step below the transports.** -/
private theorem lower {i : p.Iface} {m : PublicModel p} {stack : stackOn! p.link p.ip} {now : fictionet_core.Time} {dev dev' : p.D}
    {went : iface.Went} (held : PlacesHeld start clock i.stack) (reached : PublicLowerReached p i m)
    (run : iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver i.stack now dev = ok (went, stack, dev')) :
    PlacesHeld start clock stack := by
  obtain ⟨_, staged⟩ := reached.lower.staged reached.unlimited_ready reached.maxTime
  obtain ⟨_, _, _, crossed⟩ := lower_step_crossed reached run
  obtain ⟨_, related, same⟩ := staged.prepared
  have prepared {mid plan linkCrossed ipCrossed}
      (ran : ColdWildcardLowerPrepared (unlimitedStack i.stack) mid plan linkCrossed ipCrossed) :
      PlacesKept i.stack.last_now start mid.link ∧ NonePutOff start mid.ip :=
    prepared (s := unlimitedStack i.stack) held.turn (PlacesKept.any_limit.mpr held.link.2) held.ip related same
      (reached.called.set_receive_limit (LinkLayerTop.set_receive_limit_eq p.link.mem _ _))
      reached.ready.any_limit.linkClock (stack_time_half reached.maxTime) ran
  suffices PlacesKept i.stack.last_now start (unlimitedStack stack).link ∧ NonePutOff start stack.ip from
    have clock := lower_step_keeps_last_now run
    ⟨(lower_step_lookups_left run).not_now held.turn, ⟨clock.trans held.link.1,
      clock ▸ PlacesKept.any_limit.mp this.1⟩, this.2⟩
  cases crossed with
  | nothing ran | full ran => exact prepared ran
  | link ran _ _ _ emitted _ progress =>
    have ⟨link, ip⟩ := prepared ran
    exact ⟨LinkLayerArp.emit_preserves PlacesKept.keeper link emitted, ip.kept (.lower_progress progress)⟩
  | ip ran _ _ _ emitted _ wrapped =>
    have ⟨link, ip⟩ := prepared ran
    exact ⟨LinkLayerArp.wrap_preserves PlacesKept.keeper link wrapped, ip.kept (.emit emitted)⟩

/-- What each part of a phase does. -/
private theorem places_kept (medium : fictionet_layer_link.Medium) :
    PhaseKept p medium fun s => PlacesHeld start clock s.ifaceState.stack where
  tcp here held ran := ⟨(tcp_step_lookups_left ran).not_now held.turn,
    tcp_step_leads_link sends (fun _ => held.turn) ran ⟨⟨_, here.link_settled⟩, held.link⟩,
    (tcp_step_keeps_ip_property NonePutOff.keeper.toIpSendKeeper _ _ _ _ ran).1 held.ip⟩
  udp here held ran := ⟨(udp_step_lookups_left ran).not_now held.turn,
    udp_step_leads_link sends (fun _ => held.turn) ran ⟨⟨_, here.link_settled⟩, held.link⟩,
    (udp_step_keeps_ip_property NonePutOff.keeper.toIpSendKeeper _ _ _ _ ran).1 held.ip⟩
  withTcp held _ := held
  lower _ reached held ran := lower held reached ran
  inside := fun _ held ⟨call⟩ => by
    have settles := StackEffect.Tx.SettlesInside.of_due call
    have ip := NonePutOff.keeper.toIpQuietKeeper.settles settles held.ip
    rw [settles.beside]
    exact ⟨held.turn, held.link, ip⟩
  clocks _ held clocked := by
    obtain ⟨linked, _, _⟩ := clocked
    exact ⟨held.turn, ⟨held.link.1, (PlacesKept.keeper.start held.link.2 linked).holds⟩, held.ip.kept (.host _)⟩
  gave held := ⟨held.turn, held.link, held.ip⟩

/-- **The loop keeps the places** up to where it first has nothing more to send. -/
theorem places_carried (medium : fictionet_layer_link.Medium) {isIp : Bool} {now : fictionet_core.Time}
    (kind : isIp = isIpMediumBool medium) :
    QuietCarries p isIp now (fun _ s => PlacesHeld start clock s.ifaceState.stack)
      (fun _ s => PlacesHeld start clock s.ifaceState.stack) where
  phase _ _ := (places_kept medium).loop kind
  whole _ := id
  again _ held pulled := ⟨pull_phase_keeps_lookups pulled ▸ held.turn,
    pull_phase_keeps_link (Kept := fun now link => now = clock ∧ PlacesKept now start link)
      (fun kept ran => ⟨kept.1, kept.2.pull ran⟩) pulled held.link,
    (pull_phase_keeps_ip_property NonePutOff.keeper.toIpPullKeeper _ _ pulled).1 held.ip⟩

#print axioms places_carried

end StackGlue.Poll
