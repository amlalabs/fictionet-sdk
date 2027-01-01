import LinkLayer.Effect.ReceiveLimit.ConfigureAddress4
import LinkLayer.Effect.ReceiveLimit.ConfigureBroadcasts
import LinkLayer.Effect.ReceiveLimit.ConfigureRequest
import LinkLayer.Top.ReceiveLimit

/-! # The calls that configure a link do not read the receive limit

With another limit set each returns, and leaves what setting that limit after it makes. -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory} {s s' other : lm.State} {limit : Usize}

theorem address4_any_receive_limit {request : fictionet_interface_packets.Address4Request}
    (set : Link.set_receive_limit lm.mem s limit = ok other) (ran : Link.address4 lm.mem s request = ok s') :
    ∃ other', Link.address4 lm.mem other request = ok other' ∧ Link.set_receive_limit lm.mem s' limit = ok other' := by
  cases Library.ok_inj ((LinkEffect.set_receive_limit_eq lm.mem s limit).symm.trans set)
  exact ⟨_, (LinkReceiveLimit.address4_kept lm.mem request ran).1 limit, LinkEffect.set_receive_limit_eq lm.mem s' limit⟩

theorem set_ipv4_broadcasts_any_receive_limit {addresses : Slice U32}
    (set : Link.set_receive_limit lm.mem s limit = ok other)
    (ran : Link.set_ipv4_broadcasts lm.mem s addresses = ok s') :
    ∃ other', Link.set_ipv4_broadcasts lm.mem other addresses = ok other' ∧
      Link.set_receive_limit lm.mem s' limit = ok other' := by
  cases Library.ok_inj ((LinkEffect.set_receive_limit_eq lm.mem s limit).symm.trans set)
  exact ⟨_, (LinkReceiveLimit.set_ipv4_broadcasts_kept lm.mem addresses ran).1 limit,
    LinkEffect.set_receive_limit_eq lm.mem s' limit⟩

theorem request_any_receive_limit {now : U64} {request : fictionet_interface_packets.AddressRequest}
    (set : Link.set_receive_limit lm.mem s limit = ok other)
    (ran : discovery.Link.request lm.mem s now request = ok s') :
    ∃ other', discovery.Link.request lm.mem other now request = ok other' ∧
      Link.set_receive_limit lm.mem s' limit = ok other' := by
  cases Library.ok_inj ((LinkEffect.set_receive_limit_eq lm.mem s limit).symm.trans set)
  exact ⟨_, (LinkReceiveLimit.request_kept lm.mem now request ran).1 limit, LinkEffect.set_receive_limit_eq lm.mem s' limit⟩

#print axioms address4_any_receive_limit
#print axioms set_ipv4_broadcasts_any_receive_limit
#print axioms request_any_receive_limit

end LinkLayerTop
