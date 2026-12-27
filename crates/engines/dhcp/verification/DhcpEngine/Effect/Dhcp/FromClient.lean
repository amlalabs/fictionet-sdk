import FictionetProtoDhcp.Groups.dhcp_Message
import FictionetProtoDhcp.Groups.dhcp_MessageType_from_client

/-! # `dhcp::MessageType::from_client`, the one place DHCP engine proofs read it

Form: one equation lemma (`from_client_eq`), since the call always answers.
`from_client` answers whether a client sends messages of a type
(`fromClientOf`). `from_client_eq` is the only DHCP engine proof that
unfolds it. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- Whether a client sends messages of type `k`. -/
def fromClientOf : dhcp.MessageType → Bool
  | .Discover | .Request | .Decline | .Release | .Inform => true
  | .Offer | .Ack | .Nak => false

/-- The effect lemma of `dhcp::MessageType::from_client`. -/
theorem from_client_eq (k : dhcp.MessageType) :
    dhcp.MessageType.from_client k = ok (fromClientOf k) := by
  unfold dhcp.MessageType.from_client
  cases k <;> rfl

end DhcpEffect
