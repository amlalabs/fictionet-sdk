import LinkLayer.Effect.Header
import LinkLayer.Top.Constants
import LinkLayer.Inv.State.Memory

/-! # The length of the header the link puts before a datagram

14 octets on Ethernet and none on bare IP, for every link and every request.
This is the header of a datagram from the layer above. The frames `prepare`
offers are the link's own, and there the length is the whole frame's. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

/-- A header that `header` gives has 14 octets on Ethernet and none on bare IP. -/
theorem header_len {s s' : ArrayLink} {request : fictionet_interface_packets.Frame U32}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (ran : linkLayer.header s request = ok (.Now hd, s')) :
    hd.len.val = match s.medium with | .Ethernet => 14 | .Ip => 0 := by
  have run := (LinkEffect.header_effect Mem s request _).mp
    (LinkEffect.header_answer_of_ok Mem s s' request _ ran)
  cases run with
  | bare _ _ ip => rw [ip]; rfl
  | v4 _ eth _ send => cases send; rw [eth]; exact LinkConstants.header_val
  | v6 _ _ eth _ send => cases send; rw [eth]; exact LinkConstants.header_val

/-- The same for the header that `prepare_header` gives, which `header` and `send_to` answer from. -/
theorem prepare_header_len {s s' : ArrayLink} {request : fictionet_interface_packets.Frame U32}
    {hd : fictionet_core.layer.Header (Std.Array U8 6#usize)}
    (ran : Link.prepare_header Mem s request = ok (.Now hd, s')) :
    hd.len.val = match s.medium with | .Ethernet => 14 | .Ip => 0 :=
  header_len (LinkEffect.send_to_header_now Mem s s' request hd.len hd.least hd.requested ran).2

end LinkLayerTop
