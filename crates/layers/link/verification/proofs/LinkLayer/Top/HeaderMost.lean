import LinkLayer.Effect.Header
import LinkLayer.Top.Form.Ethernet.Rel

/-! # The size that Link names when it refuses a packet for its size

It is the MTU for packets to that hop, and the packet is longer (`header_most`). Over IPv6 that is no less than the 1280 octets
that every IPv6 link must take (`mtu6_least`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open LinkLayerState LinkLayerForm

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

theorem header_most {link next : lm.State} {request : fictionet_interface_packets.Frame U32} {most : U32}
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header lm.mem link request =
      ok (.Never (.TooLarge most), next)) :
    ¬ LinkEffect.v6DisabledHop link request.next_hop ∧ most = LinkEffect.sendMtu link request.next_hop ∧
      (LinkEffect.sendMtu link request.next_hop).val < request.bytes.val := by
  cases (LinkEffect.header_effect lm.mem _ _ _).mp (LinkEffect.header_answer_of_ok lm.mem _ _ _ _ run) with
  | tooLarge enabled big => exact ⟨enabled, rfl, big⟩
  | v4 _ _ _ send | v6 _ _ _ _ send => cases send

theorem mtu6_least {c : _root_.Link.Calls.Config} {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkConfigRel c s l h) : 1280 ≤ s.nd.link_mtu.val := by
  obtain ⟨_, body⟩ := rel
  exact body.inv.mtu_bounds.1

end LinkLayerTop
