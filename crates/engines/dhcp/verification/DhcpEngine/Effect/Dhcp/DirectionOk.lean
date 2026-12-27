import FictionetProtoDhcp.Groups.dhcp_Message
import DhcpEngine.Effect.Dhcp.FromClient
import FictionetProtoDhcp.Groups.dhcp_Message_direction_ok

/-! # `dhcp::Message::direction_ok`, the one place DHCP engine proofs read it

Form: one equation lemma (`direction_ok_eq`), since the call always answers.
`direction_ok` answers whether a message travels the way its type says: a
BOOTREQUEST ('op' 1) exactly when a client sends its type
(`direction_ok_true`, read from the equation). `direction_ok_eq` is the only
DHCP engine proof that unfolds it. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- The effect lemma of `dhcp::Message::direction_ok`, stated with
`from_client`'s answer. -/
theorem direction_ok_eq (rd : dhcp.Message) :
    dhcp.Message.direction_ok rd =
      ok (decide ((rd.header.op = 1#u8) = (fromClientOf rd.kind = true))) := by
  unfold dhcp.Message.direction_ok
  rw [from_client_eq, bind_ok]

/-- `direction_ok` answers true exactly for a BOOTREQUEST of a type clients
send or a BOOTREPLY of any other type. -/
theorem direction_ok_true (rd : dhcp.Message) :
    dhcp.Message.direction_ok rd = ok true ↔
      (rd.header.op = 1#u8 ↔ fromClientOf rd.kind = true) := by
  rw [direction_ok_eq, Result.ok.injEq]
  cases fromClientOf rd.kind <;> by_cases h1 : rd.header.op = 1#u8 <;> simp [h1]

end DhcpEffect
