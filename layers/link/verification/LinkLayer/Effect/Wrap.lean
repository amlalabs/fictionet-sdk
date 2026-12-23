import LinkLayer.Effect.DestinationForSend
import FictionetLayerLink.Groups.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_wrap

/-! # The layer's `wrap`

On a bare IP medium `wrap` writes nothing. On Ethernet it is `Link::wrap_resolved` with the destination
`Link::destination_for_send` answers. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

theorem wrap_bare {s : Link M A N O N6 R6 D6 Ow OU} (medium : s.medium = .Ip) (now : U64)
    (request : fictionet_interface_packets.Frame U32) (out : Slice U8) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap mem s now request out = ok (s, out) := by
  have same : { s with medium := .Ip } = s := by rw [← medium]
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
  simp only [medium, bind_ok, uncurry_apply_pair, ↓reduceIte, same]

/-- With the destination known, `wrap` is `wrap_resolved` to it. -/
theorem wrap_to_destination {s next : Link M A N O N6 R6 D6 Ow OU} (medium : s.medium = .Ethernet)
    {request : fictionet_interface_packets.Frame U32} {mac : Std.Array U8 6#usize}
    (chosen : Link.destination_for_send mem s request.next_hop = ok (some mac, next)) (now : U64) (out : Slice U8) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap mem s now request out =
      Link.wrap_resolved mem next now request mac out := by
  have same : { s with medium := .Ethernet } = s := by rw [← medium]
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
  simp only [medium, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, same, chosen]

end LinkEffect
