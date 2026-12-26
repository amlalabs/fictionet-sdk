import StackProofs.Top.Glue.PollPublicLinkStationAddressReachedWrites
import LinkLayer.Effect.Entry.Deferred
import LinkLayer.Effect.HeaderFrame
import LinkLayer.Effect.Refused
import LinkLayer.Effect.SetReceiveLimit
import LinkLayer.Top.Broadcasts
import LinkLayer.Top.WantRetry

/-! # Any call of the Link keeps the reached station address -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerArp LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

local notation "native_arrive" =>
  Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive Mem
local notation "native_pull" =>
  Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem
local notation "native_refused" =>
  Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.refused Mem
local notation "native_prepare" => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem
local notation "native_emit" => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem
local notation "native_unsent" => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem
local notation "native_deferred" => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred Mem
local notation "native_unblocked" => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unblocked Mem
local notation "native_header" => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem
local notation "native_wrap" => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem
local notation "native_want" => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem
local notation "native_want_retry" => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry Mem

/-- One call of the Link that returned, and the frame it wrote. A buffer the call left as it was
holds no new frame. -/
inductive StationLinkCall (link : ArrayLink) : ArrayLink → List (Slice U8) → Prop
  | advance {now after} (ran : Link.advance Mem link now = ok after) : StationLinkCall link after []
  | arrive {now frame answer after} (ran : native_arrive link now frame = ok (answer, after)) : StationLinkCall link after []
  | pull {now answer after} (ran : native_pull link now = ok (answer, after)) : StationLinkCall link after []
  | refused {now why after} (ran : native_refused link now why = ok after) : StationLinkCall link after []
  | prepare {now answer after} (ran : native_prepare link now = ok (answer, after)) : StationLinkCall link after []
  | unsent {now why after} (ran : native_unsent link now why = ok after) : StationLinkCall link after []
  | deferred {now after} (ran : native_deferred link now = ok after) : StationLinkCall link after []
  | unblocked {after} (ran : native_unblocked link = ok after) : StationLinkCall link after []
  | want {now request after} (ran : native_want link now request = ok after) : StationLinkCall link after []
  | want_retry {now request answer after} (ran : native_want_retry link now request = ok (answer, after)) : StationLinkCall link after []
  | header {request answer after} (ran : native_header link request = ok (answer, after)) : StationLinkCall link after []
  | send_to {request answer after} (ran : Link.send_to Mem link request = ok (answer, after)) : StationLinkCall link after []
  | call {now request answer after} (ran : Link.call Mem link now request = ok (answer, after)) : StationLinkCall link after []
  | address4 {request after} (ran : Link.address4 Mem link request = ok after) : StationLinkCall link after []
  | request {now request after} (ran : discovery.Link.request Mem link now request = ok after) : StationLinkCall link after []
  | broadcasts {addresses after} (ran : Link.set_ipv4_broadcasts Mem link addresses = ok after) : StationLinkCall link after []
  | receive_limit {limit after} (ran : Link.set_receive_limit Mem link limit = ok after) : StationLinkCall link after []
  | learn {address neighbour now insert announced merged after}
      (ran : Link.learn Mem link address neighbour now insert announced = ok (merged, after)) : StationLinkCall link after []
  | emit {now before octets after} (ran : native_emit link now before = ok (after, octets)) :
      StationLinkCall link after (if octets.val = before.val then [] else [octets])
  | wrap {now request before octets after} (ran : native_wrap link now request before = ok (after, octets)) :
      StationLinkCall link after (if octets.val = before.val then [] else [octets])
  | wrap_resolved {now request neighbour before octets after}
      (ran : Link.wrap_resolved Mem link now request neighbour before = ok (after, octets)) :
      StationLinkCall link after (if octets.val = before.val then [] else [octets])

/-- No call changes the address or turns the clock back. -/
theorem StationLinkCall.later {link after : ArrayLink} {written : List (Slice U8)}
    (ran : StationLinkCall link after written) : StationLater link after := by
  have keeper := stationKeeper link
  have start := StationLater.refl link
  have headed {request answer} (ran : native_header link request = ok (answer, after)) : StationLater link after := by
    rw [header_frame Mem ran]; exact start
  cases ran with
  | advance ran => exact keeper.step start (advance_step_kept ran)
  | arrive ran => exact arrive_preserves keeper start ran
  | pull ran => exact pull_preserves keeper start ran
  | refused ran => rw [refused_eq, ok.injEq] at ran; exact ran ▸ start
  | prepare ran => exact prepare_preserves keeper.sending start ran
  | unsent ran => exact unsent_preserves keeper.sending start ran
  | deferred ran => exact deferred_preserves keeper start ran
  | unblocked ran => exact unblocked_preserves keeper start ran
  | want ran => exact want_preserves keeper.sending start ran
  | want_retry ran => exact want_preserves keeper.sending start (want_of_want_retry Mem ran)
  | header ran => exact headed ran
  | send_to ran => exact headed (header_of_send_to Mem _ _ _ _ ran).choose_spec
  | call ran => exact call_preserves keeper start ran
  | address4 ran => exact keeper.step start (address4_step_kept ran) id
  | request ran => exact keeper.step start (request_step_kept ran)
  | broadcasts ran => rw [set_ipv4_broadcasts_frame ran]; exact start
  | receive_limit ran =>
    have kept := set_receive_limit_keeps_parts Mem ran
    exact ⟨kept.address, by rw [kept.now]⟩
  | learn ran => rw [((learn_effect Mem _ _ _ _ _ _ _ _).mp ran).frame]; exact start
  | emit ran => exact emit_preserves keeper.sending start ran
  | wrap ran => exact wrap_preserves keeper.sending start ran
  | wrap_resolved ran => exact wrap_resolved_preserves keeper.sending start ran

/-- Every frame a call writes has the address set now. -/
theorem StationLinkCall.source {link after : ArrayLink} {written : List (Slice U8)}
    (ran : StationLinkCall link after written) :
    ∀ octets ∈ written, frameSource octets = link.address.val := by
  have one : ∀ {before octets : Slice U8}, octets = before ∨ frameSource octets = link.address.val →
      ∀ o ∈ (if octets.val = before.val then [] else [octets]), frameSource o = link.address.val := by
    intro before octets wrote o held
    split at held
    · cases held
    · rename_i changed
      cases List.mem_singleton.mp held
      exact wrote.resolve_left fun same => changed (congrArg _ same)
  cases ran with
  | emit ran => exact one (emit_station ran)
  | wrap ran => exact one (wrap_station ran)
  | wrap_resolved ran => exact one (wrap_resolved_frame ran)
  | _ => intro _ held; cases held

/-- Any call keeps the setting. A frame it writes has the address set now. -/
theorem StationAddressReached.call {changes : List StationAddressChange} {frames : List StationFrame}
    {link after : ArrayLink} {written : List (Slice U8)} (reached : StationAddressReached changes frames link)
    (ran : StationLinkCall link after written) :
    StationAddressReached changes (frames ++ written.map fun octets => ⟨changes.length - 1, octets⟩) after := by
  have wrote : ∀ (octets : List (Slice U8)) (seen : List StationFrame),
      StationAddressReached changes seen link → (∀ o ∈ octets, frameSource o = link.address.val) →
      StationAddressReached changes (seen ++ octets.map fun o => ⟨changes.length - 1, o⟩) link := by
    intro octets
    induction octets with
    | nil => intro seen held _; simpa using held
    | cons head tail ih =>
      intro seen held each
      have next := ih _ (held.write (each head (by simp))) fun o inTail => each o (by simp [inTail])
      simpa using next
  exact (wrote written frames reached ran.source).step ran.later

end StackGlue.Poll
