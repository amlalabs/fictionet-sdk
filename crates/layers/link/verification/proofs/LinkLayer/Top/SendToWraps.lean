import LinkLayer.Top.Form.DisabledV6.Rel
import LinkLayer.Top.Form.Ethernet.Meets
import LinkLayer.Top.SendTo

/-! # `send_to` and `wrap_resolved` are `header` and `wrap`

`send_to` answers what `header` does, with the destination in place of the lengths (`send_to_of_header`). On a link the
rules relate, `wrap_resolved` to that destination is `wrap`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {s planned : lm.State} {c₀ : _root_.Link.Calls.Config}
  {request : fictionet_interface_packets.Frame U32} {mac : Std.Array U8 6#usize}

namespace LinkLayerTop

theorem send_to_of_header {answer} (ran : lm.layer.header s request = ok (answer, planned)) :
    match answer with
    | .Now _ => ∃ mac, Link.send_to lm.mem s request = ok (.Now mac, planned)
    | .Later => Link.send_to lm.mem s request = ok (.Later, planned)
    | .Never why => Link.send_to lm.mem s request = ok (.Never why, planned) := by
  have sent := LinkEffect.send_to_of_header lm.mem ran
  cases answer with
  | Now _ => exact sent.imp fun _ => And.right
  | Later | Never _ => exact sent

end LinkLayerTop

namespace LinkLayerForm

private theorem wraps (ethernet : s.medium = .Ethernet) (coherent : LinkCoherent s)
    (sent : Link.send_to lm.mem s request = ok (.Now mac, planned)) (now : U64) (out : Slice U8) :
    Link.wrap_resolved lm.mem planned now request mac out = lm.layer.wrap planned now request out := by
  obtain ⟨_, chosen, kept⟩ :=
    ethernet_header_destination coherent ethernet (ethernet_send_to_prepared ethernet sent)
  exact (LinkEffect.wrap_to_destination lm.mem kept chosen now out).symm

theorem LinkConfigRel.wrap_resolved_eq {l h} (rel : LinkConfigRel c₀ s l h)
    (sent : Link.send_to lm.mem s request = ok (.Now mac, planned)) (now : U64) (out : Slice U8) :
    Link.wrap_resolved lm.mem planned now request mac out = lm.layer.wrap planned now request out :=
  let ⟨ethernet, coherent⟩ := linkConfigRel_linkCoherent rel
  wraps ethernet coherent sent now out

theorem DisabledV6EthConfigRel.wrap_resolved_eq {l h} (rel : DisabledV6EthConfigRel c₀ s l h)
    (sent : Link.send_to lm.mem s request = ok (.Now mac, planned)) (now : U64) (out : Slice U8) :
    Link.wrap_resolved lm.mem planned now request mac out = lm.layer.wrap planned now request out :=
  let ⟨ethernet, _, _, _, _, _, coherent, _⟩ := disabledV6EthConfigRel_readback rel
  wraps ethernet coherent sent now out

end LinkLayerForm
