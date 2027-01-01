import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerDrain
import StackProofs.Top.Glue.PollUdpColdWildcardManyStagedLink

/-! # The first lower step when Link's clock is still behind

After `Stack.configure` the native Link can lag the time its history has
reached. `prepare_lower` moves the clock first, so the first lower step, with
any answer, returns the ordinary relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls IpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D : Type} {driver : device.Device D} {now : fictionet_core.Time}
variable {E : Type} {linkBase : lm.State} {mtu : U32} {pack : LinkBundlePack linkBase mtu E}
variable {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : StartSix}
variable {ctor : FictionetSpec.Ip.Host.Whole.State → Prop}

/-- Only the first call of a preparation reads the Link state it starts from. -/
theorem ColdWildcardLowerPrepared.of_link_prepare_eq {s mid : stackOn! lm im} {link : lm.State}
    (same : lm.takes.LayerInst.prepare s.link s.last_now = lm.takes.LayerInst.prepare link s.last_now)
    {plan : Option tx.LowerStep} {linkCrossed : List PollLinkEv} {ipCrossed : List IpEv}
    (prepared : ColdWildcardLowerPrepared { s with link } mid plan linkCrossed ipCrossed) :
    ColdWildcardLowerPrepared s mid plan linkCrossed ipCrossed := by
  cases prepared with
  | idle linkIdle ipIdle => exact .idle (same.trans linkIdle) ipIdle
  | link linkReady ipSame => exact .link (same.trans linkReady) ipSame
  | ip linkIdle ipReady resolved size => exact .ip (same.trans linkIdle) ipReady resolved size
  | refused linkIdle ipReady never dropped again =>
    exact .refused (same.trans linkIdle) ipReady never dropped again
  | deferred linkIdle ipReady later wanted again kept after chosen spares =>
    exact .deferred (same.trans linkIdle) ipReady later wanted again kept after chosen spares

theorem ColdWildcardLowerCrossed.of_link_prepare_eq {s out : stackOn! lm im} {link : lm.State}
    (same : lm.takes.LayerInst.prepare s.link s.last_now = lm.takes.LayerInst.prepare link s.last_now)
    {dev dev' : D} {went : iface.Went} {linkCrossed : List PollLinkEv} {ipCrossed : List IpEv}
    {frames : List (List U8)}
    (crossed : ColdWildcardLowerCrossed driver now { s with link } out dev dev' went linkCrossed ipCrossed frames) :
    ColdWildcardLowerCrossed driver now s out dev dev' went linkCrossed ipCrossed frames := by
  cases crossed with
  | nothing prepared => exact .nothing (prepared.of_link_prepare_eq same)
  | full prepared length transmit unavailable =>
    exact .full (prepared.of_link_prepare_eq same) length transmit unavailable
  | link prepared transmit enough part emitted wireLength progress written send lookups =>
    exact .link (prepared.of_link_prepare_eq same) transmit enough part emitted wireLength progress written send lookups
  | ip prepared transmit enough part emitted framedIs wrapped wireLength carries written send lookups =>
    exact .ip (prepared.of_link_prepare_eq same) transmit enough part emitted framedIs wrapped wireLength
      carries written send lookups

theorem lower_step_of_prepare_lower_eq {before : stackOn! lm im} {link : lm.State} {dev : D}
    (same : tx.Stack.prepare_lower lm.mem im.mem before = tx.Stack.prepare_lower lm.mem im.mem { before with link }) :
    iface.egress.InterfaceOf.lower_step lm.mem im.mem driver { before with link } now dev =
      iface.egress.InterfaceOf.lower_step lm.mem im.mem driver before now dev := by
  unfold iface.egress.InterfaceOf.lower_step
  rw [same]

/-- One returned lower step from the staged Link state. The native calls are
those on the actual stack, not on the one moved to the target. -/
theorem coldWildcardStaged_lower_step_of_run {laws : LinkStagedClockLaws lm im pack.Rel₁}
    {before after : stackOn! lm im} {dev dev' : D} {went : iface.Went} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (staged : ColdWildcardStagedLower pack laws cfg e4 g4 g6 six ctor before target ll lh il ih)
    (ready : LowerStackReady before)
    (run : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver before now dev = ok (went, after, dev')) :
    ∃ le lhe ie ihe frames,
      ColdWildcardLowerCrossed driver now before after dev dev' went lhe ihe frames ∧
      ColdWildcardLowerReturn pack cfg e4 g4 g6 six ctor before after ll lh il ih le lhe ie ihe := by
  obtain ⟨_, due, arpDue, _⟩ := laws.atTarget_fields staged.link
  have reached : target.val ≤ before.last_now.val :=
    staged.targetTime.trans (by rw [Machines.callNow_val]; exact Nat.min_le_left _ _)
  have moved : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver
      { before with link := laws.atTarget before.link target } now dev = ok (went, after, dev') :=
    (lower_step_of_prepare_lower_eq (laws.prepare_lower_bridge staged.link staged.targetTime)).trans run
  obtain ⟨le, lhe, ie, ihe, frames, crossed, returned⟩ := coldWildcardMany_lower_step_of_run
    (before := { before with link := laws.atTarget before.link target })
    ⟨laws.at_target staged.link, staged.ip, staged.clock⟩
    ⟨by dsimp only; rw [due, arpDue]; exact ready.linkDue,
      by dsimp only; rw [laws.atTarget_clock staged.link]; exact reached, ready.ipClock⟩ moved
  exact ⟨le, lhe, ie, ihe, frames,
    crossed.of_link_prepare_eq (laws.prepare_bridge staged.link staged.targetTime),
    { returned with }⟩

/-- Every returned lower drain from the staged Link state. -/
theorem coldWildcardStaged_lower_drain_of_run {laws : LinkStagedClockLaws lm im pack.Rel₁}
    {before after : stackOn! lm im} {dev dev' : D} {changed continues marked : Bool} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (staged : ColdWildcardStagedLower pack laws cfg e4 g4 g6 six ctor before target ll lh il ih)
    (ready : LowerStackReady before)
    (run : LowerDrain driver now before dev changed after dev' continues marked) :
    ∃ le lhe ie ihe frames,
      ColdWildcardLowerSteps driver now before dev after dev' continues lhe ihe frames ∧
      ColdWildcardLowerReturn pack cfg e4 g4 g6 six ctor before after ll lh il ih le lhe ie ihe ∧
      marked = (changed || !frames.isEmpty) ∧
      (continues = true → IpLast6FreshAtPollClock after) := by
  cases run with
  | idle step =>
    obtain ⟨le, lhe, ie, ihe, frames, crossed, returned⟩ := coldWildcardStaged_lower_step_of_run staged ready step
    refine ⟨le, lhe, ie, ihe, frames, .nothing crossed, returned, ?_,
      fun _ => (lower_step_nothing_last6_fresh staged.clock step).2⟩
    cases crossed
    simp
  | retry step => exact (lower_step_ne_retry step rfl).elim
  | blocked step =>
    obtain ⟨le, lhe, ie, ihe, frames, crossed, returned⟩ := coldWildcardStaged_lower_step_of_run staged ready step
    refine ⟨le, lhe, ie, ihe, frames, .full crossed, returned, ?_, fun no => by cases no⟩
    cases crossed
    simp
  | sent step rest =>
    obtain ⟨le, lhe, ie, ihe, frames, crossed, returned⟩ := coldWildcardStaged_lower_step_of_run staged ready step
    obtain ⟨le', lhe', ie', ihe', frames', steps, after, marked, fresh⟩ :=
      coldWildcardMany_lower_drain_of_run returned.lower returned.ready rest
    refine ⟨_, _, _, _, _, .sent crossed steps, returned.trans after, ?_, fresh⟩
    rw [marked]
    cases crossed <;> simp
  | dropped step _ rest =>
    obtain ⟨le, lhe, ie, ihe, frames, crossed, returned⟩ := coldWildcardStaged_lower_step_of_run staged ready step
    obtain ⟨le', lhe', ie', ihe', frames', steps, after, marked, fresh⟩ :=
      coldWildcardMany_lower_drain_of_run returned.lower returned.ready rest
    refine ⟨_, _, _, _, _, .dropped crossed steps, returned.trans after, ?_, fresh⟩
    rw [marked]
    cases crossed
    simp

#print axioms coldWildcardStaged_lower_step_of_run
#print axioms coldWildcardStaged_lower_drain_of_run

end StackGlue.Poll
