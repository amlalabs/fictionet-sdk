import FictionetProtoDhcp.Groups.dhcp_Message

/-! # `dhcp::MessageType::from_client` and `dhcp::Message::direction_ok`,
the one place DHCP engine proofs read them

`from_client` answers whether a client sends messages of a type
(`fromClientOf`). `direction_ok` answers whether a message travels the way
its type says: a BOOTREQUEST ('op' 1) exactly when a client sends its type
(`direction_ok_true`). These are the only DHCP engine proofs that unfold
them. -/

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

/-- The effect lemma of `dhcp::Message::direction_ok`: it answers true
exactly for a BOOTREQUEST of a type clients send or a BOOTREPLY of any
other type. -/
theorem direction_ok_true (rd : dhcp.Message) :
    dhcp.Message.direction_ok rd = ok true ↔
      (rd.header.op = 1#u8 ↔ fromClientOf rd.kind = true) := by
  unfold dhcp.Message.direction_ok
  rw [from_client_eq, bind_ok, Result.ok.injEq]
  cases fromClientOf rd.kind <;> by_cases h1 : rd.header.op = 1#u8 <;> simp [h1]

end DhcpEffect
