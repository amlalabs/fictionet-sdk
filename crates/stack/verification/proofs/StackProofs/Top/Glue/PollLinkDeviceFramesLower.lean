import StackProofs.Top.Glue.PollLinkDeviceFramesSend
import StackProofs.Top.Glue.PollEgressPhase
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerStaged

/-! # Device writes in the exact native lower Link history

Lane 134 exposes each lower step's actual buffer lease, final send call,
and accompanying Link and IP crossings. This module turns those same
receipts into the public device trace. It preserves the reached Link
history for each step and each finite drain.
-/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D : Type} {driver : device.Device D} {now : fictionet_core.Time}

private theorem ColdWildcardLowerPrepared.no_device_frames
    {s out : stackOn! lm im} {plan : Option tx.LowerStep}
    {lh : List PollLinkEv} {ih : List IpEv}
    (prepared : ColdWildcardLowerPrepared s out plan lh ih) :
    linkDeviceFrames lh = [] := by
  cases prepared <;> rfl

private theorem lower_sent_device_trace
    {dev dev' : D} {len : Usize} {buf bytes wire : Slice U8} {back : Option (Slice U8) → D}
    {lh : List PollLinkEv}
    (transmit : driver.transmit dev now len = ok (some buf, back))
    (enough : len.val ≤ buf.length)
    (wireLength : wire.length = len.val)
    (written : bytes.val = wire.val ++ buf.val.drop len.val)
    (send : driver.send (back (some bytes)) = ok dev')
    (link : linkDeviceFrames lh = [.transmitted wire.val]) :
    LinkDeviceTransmitTrace driver now dev dev' lh [.throughLink ⟨dev, len, buf, wire, bytes, dev'⟩] := by
  have fits : wire.length ≤ buf.length := wireLength ▸ enough
  have writeback : bytes = grantWriteback buf wire := by
    apply Slice.ext
    rw [grantWriteback_val fits, wireLength]
    exact written
  refine ⟨.sent transmit ?_ (UScalar.eq_of_val_eq wireLength) writeback send (.nil _), link⟩
  change len.val ≤ buf.len.val
  simpa only [Slice.len_val] using enough

/-- The native lower-step crossing and the device trace describe the same
successful writes. A denied loan is retained on the device trace alone. -/
theorem ColdWildcardLowerCrossed.link_device_transmit
    {s out : stackOn! lm im} {dev dev' : D} {went : iface.Went}
    {lh : List PollLinkEv} {ih : List IpEv} {frames : List (List U8)}
    (crossed : ColdWildcardLowerCrossed driver now s out dev dev' went lh ih frames) :
    ∃ ops, LinkDeviceTransmitTrace driver now dev dev' lh ops ∧
      ops.map (fun op => op.operation.emitted.val) = frames := by
  cases crossed with
  | nothing preparation => exact ⟨[], ⟨.nil _, preparation.no_device_frames⟩, rfl⟩
  | full preparation _ transmit unavailable =>
    exact ⟨[], ⟨.denied transmit unavailable (.nil _), preparation.no_device_frames⟩, rfl⟩
  | @link linkCrossed ipCrossed mid len buf bytes body wire back dev' preparation transmit enough
      part emitted length progress written sent =>
    refine ⟨_, lower_sent_device_trace transmit enough length written sent ?_, rfl⟩
    rw [linkDeviceFrames_append, preparation.no_device_frames]
    rfl
  | @ip mid plan buf bytes body packet framed wire back dev' preparation transmit enough part
      emitted framedIs wrapped length carries written sent =>
    let padded := wire.val ++ List.replicate (plan.frame_len.val - plan.total.val) (0#u8)
    have fit := preparation.ip_plan_ordered.2
    have wireLen : wire.val.length = plan.total.val := length
    have paddedLength : padded.length = plan.frame_len.val := by
      simp only [padded, List.length_append, List.length_replicate, wireLen]
      omega
    let paddedWire := Slice.from padded (by rw [paddedLength]; scalar_tac)
    have bytesEq : paddedWire.val = padded := by simp only [paddedWire, Slice.from_val]
    have size : paddedWire.length = plan.frame_len.val := by
      change paddedWire.val.length = _
      rw [bytesEq, paddedLength]
    have wrote : bytes.val = paddedWire.val ++ buf.val.drop plan.frame_len.val := by
      rw [bytesEq]
      exact written
    refine ⟨_, lower_sent_device_trace transmit enough size wrote sent ?_, ?_⟩
    · rw [bytesEq]
      rfl
    · change [paddedWire.val] = [padded]
      rw [bytesEq]

/-- The actual native lower-step sequence keeps the wire projections in the
same order as the grants, sends, and chronological Link crossings. -/
theorem ColdWildcardLowerSteps.link_device_transmit
    {s out : stackOn! lm im} {dev dev' : D} {continues : Bool}
    {lh : List PollLinkEv} {ih : List IpEv} {frames : List (List U8)}
    (steps : ColdWildcardLowerSteps driver now s dev out dev' continues lh ih frames) :
    ∃ ops, LinkDeviceTransmitTrace driver now dev dev' lh ops ∧
      ops.map (fun op => op.operation.emitted.val) = frames := by
  induction steps with
  | nothing step | full step => exact step.link_device_transmit
  | sent step _ ih | dropped step _ ih =>
    obtain ⟨firstOps, first, firstFrames⟩ := step.link_device_transmit
    obtain ⟨restOps, rest, restFrames⟩ := ih
    exact ⟨firstOps ++ restOps, first.append rest, by rw [List.map_append, firstFrames, restFrames]⟩

variable {E : Type} {linkBase : lm.State} {mtu : U32} {pack : LinkBundlePack linkBase mtu E}
variable {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}

theorem coldWildcardMany_lower_step_device_transmit {before after : stackOn! lm im} {dev dev' : D} {went : iface.Went}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (lower : ColdWildcardIngressLower pack cfg e4 g4 g6 six ctor before ll lh il ih)
    (ready : LowerStackReady before)
    (run : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver before now dev = ok (went, after, dev')) :
    ∃ le lhe ie ihe frames ops,
      ColdWildcardLowerCrossed driver now before after dev dev' went lhe ihe frames ∧
      ColdWildcardLowerReturn pack cfg e4 g4 g6 six ctor before after ll lh il ih le lhe ie ihe ∧
      LinkDeviceTransmitTrace driver now dev dev' lhe ops ∧
      ops.map (fun op => op.operation.emitted.val) = frames := by
  obtain ⟨le, lhe, ie, ihe, frames, crossed, reached⟩ := coldWildcardMany_lower_step_of_run lower ready run
  obtain ⟨ops, trace, exactFrames⟩ := crossed.link_device_transmit
  exact ⟨le, lhe, ie, ihe, frames, ops, crossed, reached, trace, exactFrames⟩

theorem coldWildcardStaged_lower_step_device_transmit {laws : LinkStagedClockLaws lm im pack.Rel₁}
    {before after : stackOn! lm im} {dev dev' : D} {went : iface.Went} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (staged : ColdWildcardStagedLower pack laws cfg e4 g4 g6 six ctor before target ll lh il ih)
    (ready : LowerStackReady before)
    (run : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver before now dev = ok (went, after, dev')) :
    ∃ le lhe ie ihe frames ops,
      ColdWildcardLowerCrossed driver now before after dev dev' went lhe ihe frames ∧
      ColdWildcardLowerReturn pack cfg e4 g4 g6 six ctor before after ll lh il ih le lhe ie ihe ∧
      LinkDeviceTransmitTrace driver now dev dev' lhe ops ∧
      ops.map (fun op => op.operation.emitted.val) = frames := by
  obtain ⟨le, lhe, ie, ihe, frames, crossed, reached⟩ := coldWildcardStaged_lower_step_of_run staged ready run
  obtain ⟨ops, trace, exactFrames⟩ := crossed.link_device_transmit
  exact ⟨le, lhe, ie, ihe, frames, ops, crossed, reached, trace, exactFrames⟩

theorem coldWildcardMany_lower_drain_device_transmit {before after : stackOn! lm im} {dev dev' : D}
    {changed continues marked : Bool}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (lower : ColdWildcardIngressLower pack cfg e4 g4 g6 six ctor before ll lh il ih)
    (ready : LowerStackReady before)
    (run : LowerDrain driver now before dev changed after dev' continues marked) :
    ∃ le lhe ie ihe frames ops,
      ColdWildcardLowerSteps driver now before dev after dev' continues lhe ihe frames ∧
      ColdWildcardLowerReturn pack cfg e4 g4 g6 six ctor before after ll lh il ih le lhe ie ihe ∧
      marked = (changed || !frames.isEmpty) ∧
      (continues = true → IpLast6FreshAtPollClock after) ∧
      LinkDeviceTransmitTrace driver now dev dev' lhe ops ∧
      ops.map (fun op => op.operation.emitted.val) = frames := by
  obtain ⟨le, lhe, ie, ihe, frames, steps, reached, flag, fresh⟩ :=
    coldWildcardMany_lower_drain_of_run lower ready run
  obtain ⟨ops, trace, exactFrames⟩ := steps.link_device_transmit
  exact ⟨le, lhe, ie, ihe, frames, ops, steps, reached, flag, fresh, trace, exactFrames⟩

theorem coldWildcardStaged_lower_drain_device_transmit {laws : LinkStagedClockLaws lm im pack.Rel₁}
    {before after : stackOn! lm im} {dev dev' : D} {changed continues marked : Bool} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (staged : ColdWildcardStagedLower pack laws cfg e4 g4 g6 six ctor before target ll lh il ih)
    (ready : LowerStackReady before)
    (run : LowerDrain driver now before dev changed after dev' continues marked) :
    ∃ le lhe ie ihe frames ops,
      ColdWildcardLowerSteps driver now before dev after dev' continues lhe ihe frames ∧
      ColdWildcardLowerReturn pack cfg e4 g4 g6 six ctor before after ll lh il ih le lhe ie ihe ∧
      marked = (changed || !frames.isEmpty) ∧
      (continues = true → IpLast6FreshAtPollClock after) ∧
      LinkDeviceTransmitTrace driver now dev dev' lhe ops ∧
      ops.map (fun op => op.operation.emitted.val) = frames := by
  obtain ⟨le, lhe, ie, ihe, frames, steps, reached, flag, fresh⟩ :=
    coldWildcardStaged_lower_drain_of_run staged ready run
  obtain ⟨ops, trace, exactFrames⟩ := steps.link_device_transmit
  exact ⟨le, lhe, ie, ihe, frames, ops, steps, reached, flag, fresh, trace, exactFrames⟩

#print axioms ColdWildcardLowerCrossed.link_device_transmit
#print axioms ColdWildcardLowerSteps.link_device_transmit
#print axioms coldWildcardMany_lower_step_device_transmit
#print axioms coldWildcardStaged_lower_step_device_transmit
#print axioms coldWildcardMany_lower_drain_device_transmit
#print axioms coldWildcardStaged_lower_drain_device_transmit

end StackGlue.Poll
