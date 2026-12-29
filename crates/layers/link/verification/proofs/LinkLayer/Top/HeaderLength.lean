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

variable {lm : _root_.Link.Calls.LinkMemory}

/-- A header that `header` gives has 14 octets on Ethernet and none on bare IP. -/
theorem header_len {s s' : lm.State} {request : fictionet_interface_packets.Frame U32}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (ran : lm.layer.header s request = ok (.Now hd, s')) :
    hd.len.val = match s.medium with | .Ethernet => 14 | .Ip => 0 := by
  have run := (LinkEffect.header_effect lm.mem s request _).mp
    (LinkEffect.header_answer_of_ok lm.mem s s' request _ ran)
  cases run with
  | bare _ _ ip => rw [ip]; rfl
  | v4 _ eth _ send => cases send; rw [eth]; exact LinkConstants.header_val
  | v6 _ _ eth _ send => cases send; rw [eth]; exact LinkConstants.header_val

end LinkLayerTop
