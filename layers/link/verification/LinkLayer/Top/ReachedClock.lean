import LinkLayer.Effect.Entry.Sending
import LinkLayer.Effect.Pull
import LinkLayer.Effect.Told

/-! # A call does not see how far the link's clock was behind

A call that is told a time moves the link's clock there first. So it does the same on a link whose clock stood at any
time `clock` from the link's own up to the one told. `arrive` and `want` tell the link the time only on Ethernet, and
a `pull` with nothing to tell and no timer due leaves the clock. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop.ReachedClock

variable {s : ArrayLink} {clock now : U64} (behind : s.now.val ≤ clock.val)
  (reached : clock.val ≤ (Machines.callNow now).val)
include behind reached

theorem advance : Link.advance Mem s now = Link.advance Mem { s with now := clock } now :=
  advance_reached Mem behind reached

theorem prepare : linkLayer.prepare s now = linkLayer.prepare { s with now := clock } now := by
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now =
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem { s with now := clock } now
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
  rw [advance behind reached]

theorem arrive (ethernet : s.medium = .Ethernet) (below : fictionet_interface_frames.Wire (Slice U8)) :
    linkTakes.arrive s now below = linkTakes.arrive { s with now := clock } now below := by
  have same : Link.advance Mem { s with medium := .Ethernet } (Machines.callNow now) =
      Link.advance Mem { { s with now := clock } with medium := .Ethernet } (Machines.callNow now) :=
    advance (s := { s with medium := .Ethernet }) behind (by rw [Machines.callNow_callNow]; exact reached)
  change Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive Mem s now below =
    Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive Mem { s with now := clock } now below
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
  simp only [Machines.call_time_eq, bind_ok, ethernet, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, same]

theorem pull_busy (busy : ¬ Quiet s now) : linkTakes.pull s now = linkTakes.pull { s with now := clock } now := by
  refine (LinkEffect.pull_busy Mem busy).trans (.trans ?_ (LinkEffect.pull_busy Mem (s := { s with now := clock }) busy).symm)
  unfold Link.pull_owed
  rw [advance behind reached]

/-- A quiet `pull` does not even move the clock. -/
theorem pull : linkTakes.pull s now = ok (.Nothing, s) ∨ linkTakes.pull s now = linkTakes.pull { s with now := clock } now := by
  by_cases quiet : Quiet s now
  · exact .inl (pull_quiet Mem quiet)
  · exact .inr (pull_busy behind reached quiet)

theorem want (ethernet : s.medium = .Ethernet) (request : fictionet_interface_packets.Frame U32) :
    linkLayer.want s now request = linkLayer.want { s with now := clock } now request := by
  have same : advancedNow s.now now = advancedNow clock now :=
    congrArg (·.now) (Library.ok_inj ((advance_eq Mem s now).symm.trans ((advance behind reached).trans (advance_eq Mem _ now))))
  cases to_ : request.next_hop with
  | V4 _ => rw [LinkLayerArp.want_v4_eq ethernet to_, LinkLayerArp.want_v4_eq (s := { s with now := clock }) ethernet to_, same]
  | V6 _ => rw [LinkLayerArp.want_v6_eq ethernet to_, LinkLayerArp.want_v6_eq (s := { s with now := clock }) ethernet to_, same]

theorem call (request : fictionet_interface_packets.LinkCall) :
    Link.call Mem s now request = Link.call Mem { s with now := clock } now request := by
  unfold Link.call
  rw [advance behind reached]

end LinkLayerTop.ReachedClock
