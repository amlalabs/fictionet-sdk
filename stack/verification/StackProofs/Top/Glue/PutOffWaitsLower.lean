import LinkLayer.Top.Called.NeverDeferred
import LinkLayer.Top.LooksUp6
import LinkLayer.Top.WaitsAfterPrepare
import LinkLayer.Top.ClockBound
import StackProofs.Top.Glue.PollLowerCrossed
import StackProofs.Top.Glue.PollPublicLinkPrepared
import StackProofs.Top.Glue.PollUdpSourceCacheEgress
import StackProofs.Top.Glue.PutOffWaits

/-! # What IP put off, Link still waits for: a step below the transports

The one place where a wait starts. IP offers its first message, Link has to look the hop up first, and IP keeps the
message until the time Link named or, where it named none, until Link's wake or its progress. Or the stack puts the
lookup off, and Link does not hear of the hop before the lookups have their turn. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerTop IpLayerTop
open StackDriven.Prepare (linkTakes ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll.PutOffWaits

variable {p : PublicProfile} {b : PublicBase p} {s mid : Stack p.R p.MB} {plan : Option tx.LowerStep}
  {linkCrossed : List PollLinkEv} {ipCrossed : List IpEv}

/-- A new wait: Link had nothing to do, and IP put its message off to `retry`. -/
private theorem start {there link headed waiting next : StackDriven.LinkState}
    {ip offered after : StackDriven.IpState p.R p.MB} {now : U64}
    {unit : layer.Header (fictionet_interface_packets.Frame U32)} {first retry : layer.Retry} {o}
    (related : LinkRelated b there) (idle : linkTakes.LayerInst.prepare there now = ok (none, link))
    (called : LinkCalled .DEFAULT False link) (clock : link.now = now) (low : now.val < U64.max / 2)
    (ready : (ipTakes p.R p.MB).LayerInst.prepare ip now = ok (some unit, offered))
    (later : linkTakes.LayerInst.header link unit.requested = ok (.Later, headed))
    (wanted : linkTakes.LayerInst.want_retry headed now unit.requested = ok (some first, waiting))
    (again : linkTakes.LayerInst.prepare waiting now = ok (o, next))
    (kept : (ipTakes p.R p.MB).LayerInst.deferred_for offered now retry = ok after)
    (chosen : retry = first ∨
      first = .OnLowerProgress ∧ ∃ wake, linkTakes.LayerInst.wake next = ok wake ∧ retry = .At wake) :
    PutOffWaits b.medium next after := by
  have put {t hop} := deferred_for_put_off (t := t) (hop := hop) StackDriven.ipMem_laws ready kept
  have linkRelated := related.prepare idle
  have medium := linkRelated.medium.symm.trans (later_ethernet later)
  have headed := (linkRelated.header later).ethernet medium
  have never := called.never_deferred
  subst clock
  have rests := (related.ethernet medium).idle idle (by simp [never]) low
  refine ⟨(put (t := link.now) (hop := [])).1, fun _ => medium, fun hop t waits => ?_, fun waits => ?_, fun hop t small waits => ?_⟩
  all_goals obtain ⟨to_, until_⟩ := put.2.mp waits
  · obtain ⟨timed, untimed⟩ := asked_waits called never rests low le_rfl (addrOf_inj to_) later wanted again headed
      (((linkRelated.header later).want (want_of_want_retry _ wanted)).ethernet medium)
    rcases chosen with rfl | ⟨is, wake, wakes, rfl⟩
    · cases retry with
      | At w => exact .inl (timed w rfl t (until_ w rfl))
      | OnLowerProgress => exact .inr ⟨(untimed rfl).1, fun _ => put.2.mpr ⟨to_, nofun⟩⟩
    · exact .inl ((untimed is).2 wake wakes t (until_ wake rfl))
  · exact no_group6 (later_no_group (addrOf_inj to_) later)
  · obtain ⟨timed, untimed⟩ := called.asked_waits6 never rests (addrOf_inj to_) later wanted again headed
    rcases chosen with rfl | ⟨is, wake, wakes, rfl⟩
    · cases retry with
      | At w => exact .inl (timed w rfl t (until_ w rfl))
      | OnLowerProgress => exact (untimed rfl).1.symm.imp (· t small) (⟨·, fun _ => put.2.mpr ⟨to_, nofun⟩⟩)
    · exact .inl ((untimed is).2 wake wakes t (until_ wake rfl))

/-- Preparing the next frame of Link or IP. -/
private theorem prepared {there : StackDriven.LinkState} (held : PutOffWaits b.medium s.link s.ip)
    (related : LinkRelated b there)
    (same : linkTakes.LayerInst.prepare s.link s.last_now = linkTakes.LayerInst.prepare there s.last_now)
    (called : LinkCalled .DEFAULT False s.link) (clock : s.link.now ≤ s.last_now) (low : s.last_now.val < U64.max / 2)
    (ran : ColdWildcardLowerPrepared s mid plan linkCrossed ipCrossed) :
    PutOffHeld b.medium mid := by
  cases ran with
  | idle link ip => exact .inr <| (held.ip (.prepare StackDriven.ipMem_laws ip)).link (.prepare link)
  | link link ip =>
    refine .inr ?_
    rw [ip]
    exact held.link (.prepare link)
  | ip link ip now_ _ =>
    exact .inr <| ((held.ip (.prepare StackDriven.ipMem_laws ip)).link (.prepare link)).link (.header now_)
  | @refused _ _ _ _ why _ link ip refused dropped again =>
    have offered := held.ip (.prepare StackDriven.ipMem_laws ip)
    exact .inr <| (((offered.ip (.unsent (now := s.last_now) (why := why) dropped)).link (.prepare link)).link
      (.header refused)).link (.prepare again)
  | deferred link ip later wanted again kept _ chosen =>
    rcases wanted with wanted | ⟨-, -, off⟩
    case inr => exact .inl off
    refine .inr <| start related (same ▸ link) (called.prepare link) ?_ low ip later wanted again kept chosen
    have least := prepare_now_ge link
    have most := LinkLayerTop.ClockBound.prepare clock le_rfl link
    exact UScalar.eq_of_val_eq (by omega)

/-- **A step below the transports keeps the wait**, or puts a lookup off. -/
theorem _root_.StackGlue.Poll.PutOffHeld.lower_step {i : p.Iface} {m : PublicModel p} {stack : Stack p.R p.MB}
    {now : time.Instant} {dev dev' : p.D} {went : iface.Went} (held : PutOffHeld m.base.medium i.stack)
    (reached : PublicLowerReached p i m)
    (run : iface.egress.InterfaceOf.lower_step p.driver i.stack now dev = ok (went, stack, dev')) :
    PutOffHeld m.base.medium stack := by
  rcases held with off | held
  · exact .inl (lower_step_lookups_stay_put_off run off)
  obtain ⟨_, staged⟩ := reached.lower.staged reached.unlimited_ready reached.maxTime
  obtain ⟨_, _, _, crossed⟩ := lower_step_crossed reached run
  obtain ⟨_, related, same⟩ := staged.prepared
  have free := set_receive_limit_eq StackEffect.Tx.linkMem i.stack.link core.num.Usize.MAX
  have prepared {mid plan linkCrossed ipCrossed}
      (ran : ColdWildcardLowerPrepared (unlimitedStack i.stack) mid plan linkCrossed ipCrossed) :
      PutOffHeld m.base.medium mid :=
    prepared (s := unlimitedStack i.stack) (held.link (.set_receive_limit free)) related same
      (reached.called.set_receive_limit free) reached.ready.linkClock (stack_time_half reached.maxTime) ran
  suffices PutOffHeld m.base.medium (unlimitedStack stack) from
    this.imp_right (·.link (.set_receive_limit
      (set_receive_limit_eq StackEffect.Tx.linkMem _ stack.link.receive_limit)))
  cases crossed with
  | nothing ran | full ran => exact prepared ran
  | link ran _ _ _ emitted _ progress _ _ same =>
    exact (prepared ran).imp same.trans fun held =>
      (held.link (.emit emitted)).timed (.lower_progress progress) (lower_progress_put_off progress) id
        fun _ => id
  | ip ran _ _ _ emitted _ wrapped _ _ _ _ same =>
    exact (prepared ran).imp same.trans fun held => (held.ip (.emit emitted)).link (.wrap wrapped)

end StackGlue.Poll.PutOffWaits
