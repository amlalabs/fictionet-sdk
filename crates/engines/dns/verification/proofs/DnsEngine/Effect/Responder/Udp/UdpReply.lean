import FictionetEngineDns
import DnsEngine.Effect.Responder.Udp.Own

/-! # `responder::udp::udp_reply`, the one place proofs read it

`udp_reply` picks the endpoints of the reply to a UDP query from `remote` to
`local`: no reply when `remote` is a group address or `local`'s address is
not one of the server's (`own`), otherwise back to `remote` from `local`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses
open EndpointsProofs (isGroup)

set_option autoImplicit false

namespace DnsEffect.Responder.Udp

theorem udp_reply_eq (local_ remote : Endpoint) (addresses : Slice Address) :
    responder.udp.udp_reply local_ remote addresses =
      ok (if isGroup remote.address = false ∧ local_.address ∈ addresses.val
        then some { «local» := local_, remote } else none) := by
  simp only [responder.udp.udp_reply, EndpointsProofs.is_group_spec, own_eq, bind_ok]
  cases isGroup remote.address <;> by_cases own : local_.address ∈ addresses.val <;> simp [own]

end DnsEffect.Responder.Udp
