import LinkLayer.Effect.Header
import LinkLayer.Inv.State.Memory

/-! # The size that Link names when it refuses a packet for an IPv4 hop

It is the MTU of the device, and the packet is longer. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

theorem header_most4 {link next : ArrayLink} {request : fictionet_interface_packets.Frame U32}
    (four : ∃ hop, request.next_hop = .V4 hop) {most : U32}
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem link request =
      ok (.Never (.TooLarge most), next)) : most = link.device_mtu ∧ link.device_mtu.val < request.bytes.val := by
  obtain ⟨hop, four⟩ := four
  cases (LinkEffect.header_effect Mem _ _ _).mp (LinkEffect.header_answer_of_ok Mem _ _ _ _ run) with
  | tooLarge _ big => rw [LinkEffect.sendMtu, four] at big; exact ⟨by rw [LinkEffect.sendMtu, four], big⟩
  | v4 _ _ _ send => cases send
  | v6 _ _ _ there => cases four.symm.trans there

end LinkLayerTop
