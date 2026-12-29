import LinkLayer.Effect.EmitFrame
import LinkLayer.Effect.Wrap
import LinkLayer.Effect.WrapResolved
import LinkLayer.Top.StationKept

/-! # What a call that writes leaves of the buffer

`emit`, `wrap` and `wrap_resolved` keep the length of the buffer they are given. What they write in it is a frame from
the link's own address. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The buffer `out` after a call of `link` that writes: as long as before, and either as it was or a frame from the
link's own address. -/
structure Written (link : lm.State) (out frame : Slice U8) : Prop where
  length : frame.length = out.length
  source : frame = out ∨ (frame.val.drop 6).take 6 = link.address.val

namespace Written

variable {link after : lm.State} {now : U64} {request : fictionet_interface_packets.Frame U32}
  {mac : Std.Array U8 6#usize} {out frame : Slice U8}

theorem emit (ran : lm.layer.emit link now out = ok (after, frame)) : Written link out frame := by
  cases emit_frame ran with
  | arp framed => exact ⟨framed.length, .inr framed.source⟩
  | discovery framed => exact ⟨framed.length, .inr framed.source⟩
  | nothing same => exact ⟨congrArg _ same, .inl same⟩

/-- On Ethernet `wrap_resolved` always writes a frame. -/
theorem resolved_ethernet (ethernet : link.medium = .Ethernet)
    (ran : Link.wrap_resolved lm.mem link now request mac out = ok (after, frame)) :
    frame.length = out.length ∧ (frame.val.drop 6).take 6 = link.address.val := by
  have same := (StationLater.wrap_resolved ran).address
  cases wrap_resolved_to_run lm.mem ran with
  | bare ip => rw [ethernet] at ip; cases ip
  | v4 _ _ _ write => exact ⟨(write_header_framed write).length, (write_header_framed write).source⟩
  | v6 _ _ _ _ write =>
    exact ⟨(write_header_framed write).length, (write_header_framed write).source.trans (congrArg (·.val) same)⟩

theorem wrap_resolved (ran : Link.wrap_resolved lm.mem link now request mac out = ok (after, frame)) :
    Written link out frame := by
  cases medium : link.medium with
  | Ethernet => obtain ⟨length, source⟩ := resolved_ethernet medium ran; exact ⟨length, .inr source⟩
  | Ip =>
    cases wrap_resolved_to_run lm.mem ran with
    | bare _ => exact ⟨rfl, .inl rfl⟩
    | v4 ethernet | v6 ethernet => rw [medium] at ethernet; cases ethernet

theorem wrap (ran : lm.layer.wrap link now request out = ok (after, frame)) : Written link out frame := by
  cases wrap_to_run lm.mem ran with
  | bare _ | unknown _ _ => exact ⟨rfl, .inl rfl⟩
  | resolved _ asked wrote =>
    have own := (StationLater.destination_for_send asked).address
    exact ⟨(wrap_resolved wrote).length, own ▸ (wrap_resolved wrote).source⟩

end Written

end LinkLayerTop
