import LinkLayer.Top.AsksAgain6
import LinkLayer.Top.Called.NeverDeferred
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
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll.PutOffWaits

variable {p : PublicProfile} {b : PublicBase p} {s mid : stackOn! p.link p.ip} {plan : Option tx.LowerStep}
  {linkCrossed : List PollLinkEv} {ipCrossed : List IpEv}

/-- A new wait: Link had nothing to do, and IP put its message off to `retry`. Link was asked, or the lookup is put off. -/
private theorem start {there link headed waiting next : p.link.State}
    {ip offered after : StackDriven.IpState p.ip} {now : U64}
    {unit : layer.Header (fictionet_interface_packets.Frame U32)} {first retry : layer.Retry} {o} {off : Prop}
    (related : LinkRelated b there) (idle : p.link.takes.LayerInst.prepare there now = ok (none, link))
    (called : LinkCalled .DEFAULT False link) (clock : link.now = now) (low : now.val < U64.max / 2)
    (ready : (ipTakes p.ip).LayerInst.prepare ip now = ok (some unit, offered))
    (later : p.link.takes.LayerInst.header link unit.requested = ok (.Later, headed))
    (wanted : p.link.takes.LayerInst.want_retry headed now unit.requested = ok (some first, waiting) ∨ waiting = headed ∧ off)
    (again : p.link.takes.LayerInst.prepare waiting now = ok (o, next))
    (kept : (ipTakes p.ip).LayerInst.deferred_for offered now retry = ok after)
    (chosen : retry = first ∨
      first = .OnLowerProgress ∧ ∃ wake, p.link.takes.LayerInst.wake next = ok wake ∧ retry = .At wake) :
    PutOffWaits b.medium next after off := by
  have put {t hop} := deferred_for_put_off (t := t) (hop := hop) StackDriven.ipMem_laws ready kept
  have linkRelated := related.prepare idle
  have medium := linkRelated.medium.symm.trans (later_ethernet later)
  have headed := (linkRelated.header later).ethernet medium
  have never := called.never_deferred
  subst clock
  have rests := (related.ethernet medium).idle idle (by simp [never]) low
  refine ⟨(put (t := link.now) (hop := [])).1, fun _ => medium, fun turn hop t waits => ?_, fun waits => ?_, fun waits => ?_,
    fun turn hop t small waits => ?_, fun waits => ?_⟩
  all_goals obtain ⟨to_, until_⟩ := put.2.mp waits
  · have wanted := wanted.resolve_right (turn ·.2)
    obtain ⟨timed, untimed⟩ := asked_waits called never rests low le_rfl (addrOf_inj to_) later wanted again headed
      (((linkRelated.header later).want (want_of_want_retry _ wanted)).ethernet medium)
    rcases chosen with rfl | ⟨is, wake, wakes, rfl⟩
    · cases retry with
      | At w => exact .inl (timed w rfl t (until_ w rfl))
      | OnLowerProgress => exact .inr ⟨(untimed rfl).1, fun _ => put.2.mpr ⟨to_, nofun⟩⟩
    · exact .inl ((untimed is).2 wake wakes t (until_ wake rfl))
  · exact later_no_group4 (linkRelated.ethernet medium) (addrOf_inj to_) later
  · exact no_group6 (later_no_group (addrOf_inj to_) later)
  · have wanted := wanted.resolve_right (turn ·.2)
    obtain ⟨timed, untimed⟩ := called.asked_waits6 never rests (addrOf_inj to_) later wanted again headed
    rcases chosen with rfl | ⟨is, wake, wakes, rfl⟩
    · cases retry with
      | At w => exact .inl (timed w rfl t (until_ w rfl))
      | OnLowerProgress => exact (untimed rfl).1.symm.imp (· t small) (⟨·, fun _ => put.2.mpr ⟨to_, nofun⟩⟩)
    · exact .inl ((untimed is).2 wake wakes t (until_ wake rfl))
  · refine ((LookupsKept.header later).trans (.trans ?_ (.prepare again))).learns.unresolved
      (later_unresolved (linkRelated.ethernet medium) (addrOf_inj to_) later)
    rcases wanted with wanted | ⟨rfl, -⟩
    · exact .want (want_of_want_retry _ wanted)
    · exact .refl _

/-- Preparing the next frame of Link or IP. A lookup is put off before, or then. -/
private theorem prepared {there : p.link.State} {off : Prop} (held : PutOffWaits b.medium s.link s.ip off)
    (related : LinkRelated b there)
    (same : p.link.takes.LayerInst.prepare s.link s.last_now = p.link.takes.LayerInst.prepare there s.last_now)
    (called : LinkCalled .DEFAULT False s.link) (clock : s.link.now ≤ s.last_now) (low : s.last_now.val < U64.max / 2)
    (ran : ColdWildcardLowerPrepared s mid plan linkCrossed ipCrossed) :
    PutOffWaits b.medium mid.link mid.ip (off ∨ StackEffect.Tx.putOff mid.lookups) := by
  replace held := held.mono (off' := off ∨ StackEffect.Tx.putOff mid.lookups) .inl
  cases ran with
  | idle link ip => exact (held.ip (.prepare StackDriven.ipMem_laws ip)).link (.prepare link)
  | link link ip =>
    rw [ip]
    exact held.link (.prepare link)
  | ip link ip now_ _ =>
    exact ((held.ip (.prepare StackDriven.ipMem_laws ip)).link (.prepare link)).link (.header now_)
  | @refused _ _ _ _ why _ link ip refused dropped again =>
    have offered := held.ip (.prepare StackDriven.ipMem_laws ip)
    exact (((offered.ip (.unsent (now := s.last_now) (why := why) dropped)).link (.prepare link)).link
      (.header refused)).link (.prepare again)
  | deferred link ip later wanted again kept _ chosen =>
    refine start related (same ▸ link) (called.prepare link) ?_ low ip later (wanted.imp_right fun off => ⟨off.1, .inr off.2.2⟩)
      again kept chosen
    have least := prepare_now_ge link
    have most := LinkLayerTop.ClockBound.prepare clock le_rfl link
    exact UScalar.eq_of_val_eq (by omega)

/-- **A step below the transports keeps the wait**, or puts a lookup off. -/
theorem lower_step {i : p.Iface} {m : PublicModel p} {stack : stackOn! p.link p.ip}
    {now : fictionet_core.Time} {dev dev' : p.D} {went : iface.Went} (held : PutOffHeld m.base.medium i.stack)
    (reached : PublicLowerReached p i m)
    (run : iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver i.stack now dev = ok (went, stack, dev')) :
    PutOffHeld m.base.medium stack := by
  have stays := (lower_step_lookups_left run).put_off
  obtain ⟨_, staged⟩ := reached.lower.staged reached.unlimited_ready reached.maxTime
  obtain ⟨_, _, _, crossed⟩ := lower_step_crossed reached run
  obtain ⟨_, related, same⟩ := staged.prepared
  have free := set_receive_limit_eq p.link.mem i.stack.link core.num.Usize.MAX
  have prepared {mid plan linkCrossed ipCrossed}
      (ran : ColdWildcardLowerPrepared (unlimitedStack i.stack) mid plan linkCrossed ipCrossed) :
      PutOffWaits m.base.medium mid.link mid.ip (StackEffect.Tx.putOff i.stack.lookups ∨ StackEffect.Tx.putOff mid.lookups) :=
    prepared (s := unlimitedStack i.stack) (held.link (.set_receive_limit free)) related same
      (reached.called.set_receive_limit free) reached.ready.any_limit.linkClock (stack_time_half reached.maxTime) ran
  suffices PutOffHeld m.base.medium (unlimitedStack stack) from
    this.link (.set_receive_limit (set_receive_limit_back _ _ (receive_limit_eq p.link.mem stack.link)))
  cases crossed with
  | nothing ran | full ran => exact (prepared ran).mono (·.elim stays id)
  | link ran _ _ _ emitted _ progress _ _ same =>
    exact (((prepared ran).link (.emit emitted)).timed (.lower_progress progress) (lower_progress_put_off progress) id
      (fun _ => id) (.refl _)).mono (·.elim stays (congrArg StackEffect.Tx.putOff same).trans)
  | ip ran _ _ _ emitted _ wrapped _ _ _ _ same =>
    exact (((prepared ran).ip (.emit emitted)).link (.wrap wrapped)).mono (·.elim stays (congrArg StackEffect.Tx.putOff same).trans)

end StackGlue.Poll.PutOffWaits
