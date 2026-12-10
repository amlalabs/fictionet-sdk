import LinkLayer.Effect.Prepare
import LinkLayer.Effect.RequestHeader

/-! # The link's `prepare` asks no padding

Every header the link's `prepare` answers has `least = 0`: the head owed
frame, a Neighbor Discovery frame, and an ARP request
(`layers/link/src/lib.rs`, `Layer::prepare` and `Link::request_header`).
So the stack's `prepare_link` plans no zero tail. -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkDriven

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- The ARP step of `prepare` answers a header only of an ARP request, with
no padding. -/
theorem prepare_arp_least {now : U64} {t s' : Link M A N O N6 R6 D6 Ow OU}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (arp : LinkEffect.PrepareArp mem now t (some hd) s') : hd.least = 0#usize := by
  cases arp with
  | request _ hreq =>
    cases (LinkEffect.request_header_effect mem t _ _).mp hreq with
    | scanned _ _ scan =>
      obtain ⟨-, rfl, -⟩ := scan.ready_of_some
      rfl

/-- **The link's `prepare` asks no padding.** -/
theorem prepare_least_zero (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    {s' : Link M A N O N6 R6 D6 Ow OU}
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare mem s now =
      ok (some hd, s')) : hd.least = 0#usize := by
  cases (LinkEffect.prepare_effect mem s now (some hd) s').mp h with
  | owed => rfl
  | nd => rfl
  | due _ _ _ _ _ _ _ arp => exact prepare_arp_least mem arp
  | idle _ _ _ _ arp => exact prepare_arp_least mem arp

end LinkDriven
