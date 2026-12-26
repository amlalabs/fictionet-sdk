import LinkLayer.Effect.Arrive
import LinkLayer.Effect.Entry.Sending
import LinkLayer.Effect.Told

/-! # A call does not see how far the link's clock was behind

A call that is told a time moves the link's clock there first. So it does the same on a link whose clock stood at any
time `clock` from the link's own up to the one told. `arrive` and `want` tell the link the time only on Ethernet. -/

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

theorem arrive (ethernet : s.medium = .Ethernet) {below : fictionet_interface_frames.Wire (Slice U8)} {answer}
    (ran : linkTakes.arrive { s with now := clock } now below = ok answer) : linkTakes.arrive s now below = ok answer := by
  have same {time : U64} (is : fictionet_core.layer.call_time now = ok time) :
      Link.advance Mem { s with medium := .Ethernet } time =
        Link.advance Mem { { s with now := clock } with medium := .Ethernet } time := by
    rw [Machines.call_time_eq, ok.injEq] at is
    subst is
    exact advance (s := { s with medium := .Ethernet }) behind (by rw [Machines.callNow_callNow]; exact reached)
  apply (arrive_effect Mem s now below answer).mpr
  cases (arrive_effect Mem { s with now := clock } now below answer).mp ran with
  | overLimitIp _ bare _ | ip _ bare _ _ => rw [ethernet] at bare; cases bare
  | overLimitEth time _ moved over => exact .overLimitEth time ethernet ((same time).trans moved) over
  | fast4 time _ moved fits fast data => exact .fast4 time ethernet ((same time).trans moved) fits fast data
  | short time _ moved fits fast short run =>
    exact .short time ethernet ((same time).trans moved) fits fast short run
  | eth time _ moved fits run fast long => exact .eth time ethernet ((same time).trans moved) fits run fast long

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
